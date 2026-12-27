import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522861) (lf 7231790286609372577804) (lf 57349)) (node (lf 10551960982613777399830) (lf 864790095440904244) (lf 1062957271447273528) (lf 10551960982613777399830)) (node (lf 35737953558569) (lf 864774696976515096) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990885) (lf 9371810775139363586092) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605864921497911300) (lf 3408215) (lf 78069084061710) (lf 79791760605864921497911300)) (node (lf 127005875298439) (lf 139648916504660) (lf 127005875298439) (lf 127005875298439)) (node (lf 1144019320927797406) (lf 819754091852234780) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15638012073) (lf 9371810779537410097204) (lf 15638012073) (lf 15638012073))) (node (node (lf 43432789794823) (lf 107212047859728) (lf 765703206855852070) (lf 43432789794823)) (node (lf 59926403915789) (lf 783705505637187600) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291179273090748661770) (lf 774706002963824670) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905641320629) (lf 927847081992372288) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46732801155093) (lf 136350381572124) (lf 1098981674178215972) (lf 46732801155093)) (node (lf 92487031301390908245950482) (lf 7379409281792660979736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023635) (lf 7379481348182792060968) (lf 2023635) (lf 2023635)) (node (lf 3219847) (lf 765699906710355976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3424567) (lf 738667310071709708) (lf 1597575)) (node (lf 12953329823) (lf 100066497560630) (lf 1099005865044639848) (lf 12953329823)) (node (lf 94298575369917379513745432) (lf 1143997876692221976) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 7047258149) (lf 7084360467899201519662) (lf 7047258149) (lf 7047258149))) (node (node (lf 6198790635083801870468) (lf 3211625) (lf 7231979438893234110478) (lf 6198790635083801870468)) (node (lf 57727112241161) (lf 9150269686876188377104) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 1144014369366392860) (lf 1613893) (lf 1613893)) (node (lf 13429720636300764741676) (lf 100061195747382) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113811198697607) (lf 756694357796782104) (lf 10738073648) (lf 113811198697607)) (node (lf 1433647) (lf 9150404794865009737744) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 810734799982854174) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114783987) (lf 1144027563506122828) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677910023) (lf 927831144039825438) (lf 1062952877293404198) (lf 1677910023)) (node (lf 64324987412517) (lf 9150341748868272947224) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564270233) (lf 864783493069537320) (lf 14564270233) (lf 14564270233)) (node (lf 3244301) (lf 846767998537875464) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 882782497342423052) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 927848738507571264) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 69823350956091) (lf 783718697226534940) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369543845) (lf 864786791067549742) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 3277173) (lf 9002749779680795328532) (lf 11476885643)) (node (lf 92919873962120) (lf 6198817656675055681552) (lf 92919873962120) (lf 92919873962120)) (node (lf 15503794375) (lf 109956800512028) (lf 15503794375) (lf 15503794375)) (node (lf 16040911023) (lf 9150512902146787754038) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 927831143637172248) (lf 107762877595716) (lf 44531361882121)) (node (lf 105015105904807) (lf 9150485859658302554128) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523156041) (lf 1144001175226892318) (lf 44535523156041) (lf 44535523156041)) (node (lf 113643491687329514818043960) (lf 855762000096509966) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10330428896601853558792) (lf 92369916166184) (lf 12616925232) (lf 10330428896601853558792)) (node (lf 134702859460757) (lf 7379481339386699038744) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728715) (lf 7379481350381815316524) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 801715504221143048) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79187223900077411688054791) (lf 3457357) (lf 1062926485121794060) (lf 79187223900077411688054791)) (node (lf 8412526040113556504708) (lf 10939433036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216607263) (lf 900814488306286620) (lf 69823216607263) (lf 69823216607263)) (node (lf 13282196222757368004648) (lf 9372062977818008420398) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 81000834017453136398098436) (lf 3359103) (lf 1062952876085444628) (lf 81000834017453136398098436)) (node (lf 129204361732267) (lf 9371702673355143708688) (lf 129204361732267) (lf 129204361732267)) (node (lf 99135754527523827993837576) (lf 756691602709479454) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852679219) (lf 139646433067066) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662154376) (lf 100066497314844) (lf 90165322580004) (lf 87970662154376)) (node (lf 35737416622121) (lf 819738698689249304) (lf 35737416622121) (lf 35737416622121)) (node (lf 729171) (lf 9150512888952648220702) (lf 729171) (lf 729171)) (node (lf 2089087) (lf 720652915320127496) (lf 2089087) (lf 2089087))) (node (node (lf 2080612379) (lf 107213927120940) (lf 103366038847538) (lf 2080612379)) (node (lf 105015642841255) (lf 7084369463003828371480) (lf 105015642841255) (lf 105015642841255)) (node (lf 778271) (lf 819749695282135084) (lf 778271) (lf 778271)) (node (lf 3195173) (lf 8560172030501967134728) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 90119) (lf 3211569) (lf 765699906978791436) (lf 90119)) (node (lf 88521357582479) (lf 98966985932852) (lf 1062953978281427006) (lf 88521357582479)) (node (lf 66524279136297) (lf 7600959361861928157208) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 9371846803936382615596) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 3359067) (lf 78070694674446) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 5829855753602429288464) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592305) (lf 98961147199516) (lf 4362592305) (lf 4362592305)) (node (lf 7449976939) (lf 9371846808334429126708) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 89619861962768) (lf 801734202898137130) (lf 87420906365067)) (node (lf 130303739125925) (lf 810727101656629264) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921869) (lf 6715398556030482104350) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355885498548) (lf 1144019866924777536) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 83418980840614172431630340) (lf 756694358199435294) (lf 103365233475622) (lf 83418980840614172431630340)) (node (lf 133602810945683) (lf 9150296712871999160344) (lf 133602810945683) (lf 133602810945683)) (node (lf 1108004269683425430) (lf 9371756729744811786280) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3293443) (lf 882793497022201864) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3227961) (lf 765688905688498188) (lf 1335443)) (node (lf 12953329809) (lf 109964249595962) (lf 9002893917958615629886) (lf 12953329809)) (node (lf 67623924949035) (lf 783713199668314140) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 9371756733043346669614) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793767399558) (lf 3342697) (lf 1098956382189256718) (lf 7379454317793767399558)) (node (lf 31338833158153) (lf 774698303697944592) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 113254932627484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 864791189114060854) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 878297595049787416) (lf 103366039699506) (lf 7600842263877932630150)) (node (lf 61026184060971) (lf 79169937948688) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806735) (lf 7084369466302363254814) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577781943) (lf 1117005965339295822) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 86867056287774) (lf 1098971775351783466) (lf 10268893331)) (node (lf 64325255864341) (lf 774702702684110872) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007709) (lf 9150485872852442087464) (lf 1007709) (lf 1007709)) (node (lf 3326223) (lf 765686706665242632) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 855787292689154060) (lf 11074084997)) (node (lf 99517413531813) (lf 107215269298240) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356146207) (lf 864783491727163420) (lf 35738356146207) (lf 35738356146207)) (node (lf 16040927463) (lf 9371810776238875213870) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559947) (lf 3424633) (lf 1098959680723877908) (lf 15944059559947)) (node (lf 127554691563656) (lf 711647909854298128) (lf 127554691563656) (lf 127554691563656)) (node (lf 8486430125394151096454) (lf 5637767196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773485231) (lf 900825483422728250) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10035389073414974177288) (lf 1116999920173121560) (lf 747687701855387684) (lf 10035389073414974177288)) (node (lf 131404458746027) (lf 1116971880478769168) (lf 131404458746027) (lf 131404458746027)) (node (lf 1513254010252492816) (lf 864777995511398430) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1121531563521933528) (lf 10738098232) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573028832560988168) (lf 810742501865848876) (lf 127550328602672) (lf 10330573028832560988168)) (node (lf 1098981675319574676) (lf 9150368770466037219352) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1663131) (lf 9150368781461153497132) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 855758700152291336) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3408207) (lf 765699907113009166) (lf 13355786375)) (node (lf 56628540203047) (lf 136352529055820) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691307167) (lf 1116987273641295900) (lf 106115691307167) (lf 106115691307167)) (node (lf 13282196222757233557544) (lf 9371765743541136310324) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 79174300680324) (lf 3473791) (lf 8560145015501272629268) (lf 79174300680324)) (node (lf 1053936882281627786) (lf 774698304637599760) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 7600815249972386922526) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880243) (lf 136347495596090) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 105557411520540) (lf 846774597486788644) (lf 10134659219)) (node (lf 35737416605713) (lf 83567984214040) (lf 35737416605713) (lf 35737416605713)) (node (lf 729111) (lf 9372062969021915398174) (lf 729111) (lf 729111)) (node (lf 115457101795695841518534718) (lf 7010393326728413020168) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671579283) (lf 95668450836526) (lf 1062952878098710578) (lf 10671579283)) (node (lf 105015642742935) (lf 9150404799263056248856) (lf 105015642742935) (lf 105015642742935)) (node (lf 14765719712) (lf 9371765739143089799212) (lf 14765719712) (lf 14765719712)) (node (lf 3162407) (lf 1098953083654373384) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 882793497290637324) (lf 1106053)) (node (lf 855771900802187414) (lf 1116991671687995444) (lf 1044942878306795588) (lf 855771900802187414)) (node (lf 66524816023605) (lf 927825091357147160) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925283) (lf 927836086876094508) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432581) (lf 3490139) (lf 1098956382189060110) (lf 84122371432581)) (node (lf 31338833174565) (lf 6641512492847125954576) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953567420) (lf 1144013269854748700) (lf 12953567420) (lf 12953567420)) (node (lf 16040960235) (lf 1144013269854945332) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938927759) (lf 107212048072720) (lf 93469226434602) (lf 96217938927759)) (node (lf 130304812884133) (lf 7600869285471334072336) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 783713202218582046) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 1144024264971223112) (lf 2023543) (lf 2023543))) (node (node (lf 83572884127876) (lf 810737553727979550) (lf 801731996895559718) (lf 83572884127876)) (node (lf 8929043885775664726162) (lf 6641584554839210524696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973385241) (lf 9371765736944066543656) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 6125057697579801018376) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3506491) (lf 103363488645132) (lf 872488965)) (node (lf 352291) (lf 13086916666) (lf 1098986069003206724) (lf 352291)) (node (lf 12886450356) (lf 864777994168942620) (lf 12886450356) (lf 12886450356)) (node (lf 16443580645) (lf 819750795330633774) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3309933) (lf 882793497827508244) (lf 2885787659)) (node (lf 57728186064937) (lf 79168729743376) (lf 57728186064937) (lf 57728186064937)) (node (lf 109964384813188) (lf 900825483422728220) (lf 109964384813188) (lf 109964384813188)) (node (lf 69826438094895) (lf 9371810780636921724982) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1187857) (lf 878301993096364056) (lf 129753110380600) (lf 1187857)) (node (lf 61027123601455) (lf 7379562399781945344016) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929432590) (lf 9150404802561591132190) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147497) (lf 630578720192692232) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282159251) (lf 1144021518340046878) (lf 103365502173226) (lf 12282159251)) (node (lf 103915996995749) (lf 7600833261072361553944) (lf 103915996995749) (lf 103915996995749)) (node (lf 679963) (lf 1144006672785178664) (lf 679963) (lf 679963)) (node (lf 3457297) (lf 8781415865796572561416) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 1062952875548573708) (lf 13221601413)) (node (lf 125906229469349) (lf 1144021520621748288) (lf 125906229469349) (lf 125906229469349)) (node (lf 34638576148511) (lf 92364614205468) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040911047) (lf 95663149383726) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 3219847) (lf 9002812830075578630164) (lf 42333143965709)) (node (lf 32438747488267) (lf 711647911599128592) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535120453641) (lf 1117005965339246620) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960233) (lf 1116998268757737530) (lf 16040960233) (lf 16040960233))) (node (node (lf 10035389090457605734408) (lf 107212987154460) (lf 8560036937906308562980) (lf 10035389090457605734408)) (node (lf 131403384938639) (lf 1116971880478834704) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 900806792530427934) (lf 1728707) (lf 1728707)) (node (lf 1040507) (lf 134151156957267) (lf 1040507) (lf 1040507))) (node (node (lf 88520954912905) (lf 878307491996762156) (lf 127555966140464) (lf 88520954912905)) (node (lf 34638441930803) (lf 7084360455804573614104) (lf 34638441930803) (lf 34638441930803)) (node (lf 6241820749) (lf 7084360466799689891884) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 855787292420718600) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3342673) (lf 87970460336142) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 139651063988300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833775) (lf 95661404307484) (lf 140200551833775) (lf 140200551833775)) (node (lf 136904835915977) (lf 927840484519788596) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 878285499884830736) (lf 1098959680724140052) (lf 1171471)) (node (lf 26941055131661) (lf 7600833256674315042832) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044953874296258756) (lf 6420241643651337650206) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7852679253) (lf 7600959383852160712768) (lf 7852679253) (lf 7852679253))) (node (node (lf 1220629) (lf 109962102112284) (lf 90165322645540) (lf 1220629)) (node (lf 11215841098488869093392) (lf 1143997876691763224) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 778263) (lf 774711498777133096) (lf 778263) (lf 778263)) (node (lf 140204511707326) (lf 639585917098639368) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1279038238836817932) (lf 927848737299611694) (lf 12617121848) (lf 1279038238836817932)) (node (lf 1107989974220161174) (lf 83567984459800) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876645) (lf 94563637608492) (lf 876645) (lf 876645)) (node (lf 3375401) (lf 639588116121894924) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 6272631652368769122316) (lf 1597573)) (node (lf 106113677910169) (lf 878307492667850806) (lf 129754989428816) (lf 106113677910169)) (node (lf 35737953443865) (lf 927825091759816728) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876069) (lf 1144008871808499756) (lf 1876069) (lf 1876069))) (node (node (lf 92919001391241) (lf 3162467) (lf 1044938477173276686) (lf 92919001391241)) (node (lf 26940786663433) (lf 7379382255796850196496) (lf 26940786663433) (lf 26940786663433)) (node (lf 614467) (lf 100060658843676) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 1144013269855010868) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955787) (lf 89620398440472) (lf 97867272699952) (lf 113810124955787)) (node (lf 1062952877763674276) (lf 7084369458605781860368) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344237589254090412032012) (lf 810734798238023710) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712130803) (lf 1144024264971288648) (lf 16712130803) (lf 16712130803))) (node (node (lf 98966248267908) (lf 900809546275553310) (lf 1044926379994841126) (lf 98966248267908)) (node (lf 31339638579237) (lf 7379454317788934766616) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777865) (lf 1144006672785031208) (lf 1777865) (lf 1777865)) (node (lf 3227913) (lf 738665111048454152) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 846774595876175884) (lf 1409392645)) (node (lf 1400995) (lf 900827140743299136) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 86867055984668) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 95663149236270) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3342703) (lf 6567779561946705330196) (lf 9597722763)) (node (lf 92919941079177) (lf 927820693310242832) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 1116998268757737500) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 100061195894838) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175854089) (lf 900809545872900120) (lf 127555966599272) (lf 26939175854089)) (node (lf 61027123585067) (lf 9150449830861283524624) (lf 61027123585067) (lf 61027123585067)) (node (lf 113813011087502) (lf 86866519343134) (lf 113813011087502) (lf 113813011087502)) (node (lf 8121131065) (lf 87970326142988) (lf 8121131065) (lf 8121131065))) (node (node (lf 6715326495144419672198) (lf 107213658472488) (lf 1098981674580869162) (lf 6715326495144419672198)) (node (lf 134702322573477) (lf 6641611576436974796824) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 6641611587432091074604) (lf 1810643) (lf 1810643)) (node (lf 3195157) (lf 882780298319101960) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3244363) (lf 855760900383555596) (lf 1105927)) (node (lf 6641602578041397330052) (lf 109964249694280) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705567) (lf 810742494416699420) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076870068535266164902) (lf 9150512897748741242926) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 1098959680723943444) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622626) (lf 6420223621556246741008) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729259970569) (lf 1144050653250650140) (lf 57729259970569) (lf 57729259970569)) (node (lf 1949932) (lf 1144024264971190330) (lf 1949932) (lf 1949932))) (node (node (lf 88520417976457) (lf 107213926793244) (lf 8707628904894762926116) (lf 88520417976457)) (node (lf 1071961176664260750) (lf 756688302966538264) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632900) (lf 86867056361502) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816747) (lf 116011228954686) (lf 17114816747) (lf 17114816747))) (node (node (lf 972865490711134356) (lf 107213927055404) (lf 882809985133166640) (lf 972865490711134356)) (node (lf 93694038668630720082395158) (lf 810731501447970840) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241755165) (lf 9371756731943835041836) (lf 6241755165) (lf 6241755165)) (node (lf 3473695) (lf 1062952875280138248) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926016521) (lf 3473749) (lf 765690005736996878) (lf 40134926016521)) (node (lf 100616656707719) (lf 1144027568137027662) (lf 100616656707719) (lf 100616656707719)) (node (lf 1144019871287656622) (lf 927837185984806940) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15638241449) (lf 864790089602433076) (lf 15638241449) (lf 15638241449))) (node (node (lf 43431850270727) (lf 774708755769425936) (lf 90170691289124) (lf 43431850270727)) (node (lf 59926403964941) (lf 6641611572038928285712) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874296258696) (lf 7084324430306089467934) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66528305913909) (lf 927847081589702720) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15944596496389) (lf 113260637044764) (lf 882808892064038948) (lf 15944596496389)) (node (lf 1466419) (lf 6641539518842936737816) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 7600833269868454576168) (lf 1777875) (lf 1777875)) (node (lf 1040449) (lf 846758102933078024) (lf 1040449) (lf 1040449))) (node (node (lf 10478164980977407000588) (lf 1144021519413788718) (lf 134153036005432) (lf 10478164980977407000588)) (node (lf 35737953558581) (lf 1143997876692008984) (lf 35737953558581) (lf 35737953558581)) (node (lf 942187) (lf 864785691555921964) (lf 942187) (lf 942187)) (node (lf 3309867) (lf 639588118269378572) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 666609716033650700) (lf 90117)) (node (lf 10551960982613777399822) (lf 900827139937992756) (lf 129749620490296) (lf 10551960982613777399822)) (node (lf 35737953558553) (lf 9150449835259330035736) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 7600959372857044434988) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 103363622862862) (lf 79791760605869319544422404)) (node (lf 6715398561535624495238) (lf 139646433132611) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581121) (lf 98959939239964) (lf 1581121) (lf 1581121)) (node (lf 136904835670185) (lf 900818886621462580) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43433863667727) (lf 864780748316999696) (lf 91270202916902) (lf 43433863667727)) (node (lf 11068532859376786292748) (lf 9150368766067990708240) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15772278987) (lf 9150359766565317345310) (lf 15772278987) (lf 15772278987)) (node (lf 136905641205941) (lf 9150512907644345892928) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46731190509573) (lf 136352529055772) (lf 9002866882067200196644) (lf 46731190509573)) (node (lf 92487031319405306755432466) (lf 711652309108768792) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023623) (lf 9371729708147047514152) (lf 2023623) (lf 2023623)) (node (lf 3227907) (lf 87970057420808) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3506487) (lf 8707601870102859120652) (lf 1204363)) (node (lf 106113677861009) (lf 107214598209590) (lf 1071986466303623276) (lf 106113677861009)) (node (lf 94300641436780481776877608) (lf 9372062965723380514840) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 7852630117) (lf 810743595539005486) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379382255801213173892) (lf 3228009) (lf 855761999895183374) (lf 7379382255801213173892)) (node (lf 31339370061861) (lf 9371630615761105649680) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 105557411708956) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726061) (lf 1116992771199549494) (lf 15906726061) (lf 15906726061))) (node (node (lf 113811198828687) (lf 774708756306296856) (lf 127554087092272) (lf 113811198828687)) (node (lf 26941189349415) (lf 9371765723749927010320) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 9150395795362336374814) (lf 1695823) (lf 1695823)) (node (lf 16577880247) (lf 136347495596108) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 927848736225869854) (lf 103365501911082) (lf 3691192343)) (node (lf 64324987412501) (lf 9371702677753190219800) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711884953) (lf 9150449844055423057960) (lf 16711884953) (lf 16711884953)) (node (lf 3293453) (lf 7010510420318724866056) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 76971183112204) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 105558753935395) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211759) (lf 810740295393411100) (lf 35738356211759) (lf 35738356211759)) (node (lf 7449944167) (lf 7600923345159537033262) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3252619) (lf 846770198366470164) (lf 13624500363)) (node (lf 127554691580068) (lf 6346391609265000529936) (lf 127554691580068) (lf 127554691580068)) (node (lf 13490512007) (lf 1117002666804314140) (lf 13490512007) (lf 13490512007)) (node (lf 17114718415) (lf 9371873831031705026614) (lf 17114718415) (lf 17114718415))) (node (node (lf 44533509398541) (lf 927848735823216664) (lf 129753110380624) (lf 44533509398541)) (node (lf 96218744414351) (lf 9371846788543219826704) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523155985) (lf 7379562407478526738462) (lf 44535523155985) (lf 44535523155985)) (node (lf 1121531563521933528) (lf 1098959680724262932) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573011789929414664) (lf 107213658685480) (lf 104457765847088) (lf 10330573011789929414664)) (node (lf 134702322458773) (lf 783709903146827800) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 783720898263105580) (lf 2056403) (lf 2056403)) (node (lf 3473689) (lf 846774595607740424) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 1098955282677628940) (lf 9597689991)) (node (lf 1368103) (lf 13086916684) (lf 1368103) (lf 1368103)) (node (lf 106115691372719) (lf 94563100622876) (lf 106115691372719) (lf 106115691372719)) (node (lf 13282128667113555558440) (lf 7084369478396991160372) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95117487743115) (lf 3383707) (lf 1071960075340202004) (lf 95117487743115)) (node (lf 783720904639398026) (lf 6420241635954756255760) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99135754527527676485877768) (lf 7084306415907579953182) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577896691) (lf 113255335444538) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 107214597963804) (lf 1044925280483147812) (lf 1204243)) (node (lf 26941189333009) (lf 83566776254488) (lf 26941189333009) (lf 26941189333009)) (node (lf 778329) (lf 9371873817837565493278) (lf 778329) (lf 778329)) (node (lf 8523833455) (lf 630578717843881992) (lf 8523833455) (lf 8523833455))) (node (node (lf 1946378259) (lf 1144008874291871788) (lf 855781789896474674) (lf 1946378259)) (node (lf 105015642841239) (lf 7379517368183718068248) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832836769) (lf 7600878308063751618604) (lf 14832836769) (lf 14832836769)) (node (lf 3227941) (lf 1044909887320621064) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 87970325856268) (lf 155655)) (node (lf 105014166282391) (lf 107214463991860) (lf 1071961177536184382) (lf 105014166282391)) (node (lf 66524279136281) (lf 900803493995544600) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 94563637755948) (lf 1892547) (lf 1892547))) (node (node (lf 92918464454791) (lf 3391835) (lf 103363622928398) (lf 92918464454791)) (node (lf 8486322024707295297670) (lf 6198790635077291409424) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 927840484519739420) (lf 4362543153) (lf 4362543153)) (node (lf 7315742763) (lf 927840484519936052) (lf 7315742763) (lf 7315742763))) (node (node (lf 96216999387275) (lf 107212048007184) (lf 93469226237994) (lf 96216999387275)) (node (lf 130304812884139) (lf 7084360451406527102992) (lf 130304812884139) (lf 130304812884139)) (node (lf 42336231399437) (lf 783713200473751582) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117027414004498612) (lf 9372062987713613070400) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 83418980840616371454885892) (lf 878294296917508126) (lf 855775192826642470) (lf 83418980840616371454885892)) (node (lf 133602945163411) (lf 9371657641756916432920) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777753) (lf 7084369471799921393704) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 87970057682952) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3277113) (lf 846770197829599244) (lf 1597587)) (node (lf 864779649745617040) (lf 10939367482) (lf 1098982770468323390) (lf 864779649745617040)) (node (lf 11585104751532957909018) (lf 810734797835190300) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852564517) (lf 819750793585803310) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793767399556) (lf 3178861) (lf 765699907515662356) (lf 7379454317793767399556)) (node (lf 57728185999397) (lf 783705503086903312) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943859833552900) (lf 5637619740) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 69826438324303) (lf 7600923349557583544374) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7600842271574581174410) (lf 810737553325326360) (lf 12617777208) (lf 7600842271574581174410)) (node (lf 26941189316623) (lf 79170474819600) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 7379517371482252951582) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372063017957968363702) (lf 1144027563506171982) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671562903) (lf 107212987596830) (lf 103365501976618) (lf 10671562903)) (node (lf 64324987297813) (lf 7084324427007554584600) (lf 64324987297813) (lf 64324987297813)) (node (lf 761883) (lf 9371846801737359360040) (lf 761883) (lf 761883)) (node (lf 3375377) (lf 846770197561163784) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 882808890453426188) (lf 13221568645)) (node (lf 95119098552453) (lf 1116998271643877440) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823350956079) (lf 900812289282998300) (lf 69823350956079) (lf 69823350956079)) (node (lf 16577798375) (lf 900815588623450158) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932939) (lf 3449251) (lf 801722101290909716) (lf 42333143932939)) (node (lf 1400875) (lf 7084261372214724771856) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 136347495530524) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 105558217064506) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 82209907429028706310520840) (lf 1144003925751349272) (lf 846768000416923684) (lf 82209907429028706310520840)) (node (lf 131403384971407) (lf 1143993478645645328) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513254010118275088) (lf 9150449838557864919070) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 136905708339416) (lf 14161281080) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10330573028832560971784) (lf 878300894926897196) (lf 104466221613104) (lf 10330573028832560971784)) (node (lf 1098977826827436180) (lf 9371729699350954491928) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056347) (lf 9371729710346070769708) (lf 2056347) (lf 2056347)) (node (lf 3440925) (lf 882780298319167496) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 87970460073998) (lf 11208351879)) (node (lf 56628540137479) (lf 139646433067043) (lf 56628540137479) (lf 56628540137479)) (node (lf 140200686117039) (lf 1144008871808172060) (lf 140200686117039) (lf 140200686117039)) (node (lf 16712016103) (lf 864790088797077556) (lf 16712016103) (lf 16712016103))) (node (node (lf 94567664820362) (lf 3506559) (lf 9002866873271107174420) (lf 94567664820362)) (node (lf 1053937981793255562) (lf 7084324422609508073488) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119310502109321) (lf 756691604454309918) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846315699) (lf 139646433132602) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 105564055535644) (lf 9002812838871671652388) (lf 10403094675)) (node (lf 35737416572945) (lf 927825091356753944) (lf 35737416572945) (lf 35737416572945)) (node (lf 680007) (lf 6420241649148895789096) (lf 680007) (lf 680007)) (node (lf 140204578824383) (lf 7231754255613330292744) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10671579275) (lf 107214061125678) (lf 1098981675117740082) (lf 10671579275)) (node (lf 135802505322663) (lf 9371765728147973521432) (lf 135802505322663) (lf 135802505322663)) (node (lf 1802400) (lf 864785690750566444) (lf 1802400) (lf 1802400)) (node (lf 3211559) (lf 5460875833932270125068) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 87970326118412) (lf 1138821)) (node (lf 855771900802187406) (lf 100066497347638) (lf 1062957276816310340) (lf 855771900802187406)) (node (lf 31339638497305) (lf 83568521478168) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990851) (lf 9150512896649229615148) (lf 1990851) (lf 1990851))) (node (node (lf 92918464454789) (lf 3539291) (lf 855787292823371790) (lf 92918464454789)) (node (lf 22542605918217) (lf 6715299469142098378768) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953567392) (lf 100059450884124) (lf 12953567392) (lf 12953567392)) (node (lf 15906726059) (lf 927840484922605620) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124972175) (lf 1116999919636250640) (lf 1044928582776586282) (lf 113810124972175)) (node (lf 130303739076749) (lf 810727103401459728) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 9150368773764572102686) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523817079) (lf 9150512912042392404040) (lf 8523817079) (lf 8523817079))) (node (node (lf 98966248267922) (lf 107212987383838) (lf 103365233541158) (lf 98966248267922)) (node (lf 1089970077883973778) (lf 6715371531134182948888) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8120901705) (lf 864783491727310888) (lf 8120901705) (lf 8120901705)) (node (lf 3457287) (lf 738665108900970504) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 855760899175481356) (lf 1409359877)) (node (lf 417827) (lf 136352529055802) (lf 417827) (lf 417827)) (node (lf 12886450348) (lf 900806791724777500) (lf 12886450348) (lf 12886450348)) (node (lf 15638241477) (lf 9150404811357684154414) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885804043) (lf 3162479) (lf 87970862989332) (lf 2885804043)) (node (lf 57727649128457) (lf 864770297587531792) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026930679425286276) (lf 105558217064476) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503584176538450182190) (lf 900819986133090358) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9346855575561) (lf 107212584730648) (lf 104466222415934) (lf 9346855575561)) (node (lf 61026184060943) (lf 864770298393133072) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644899552838074382) (lf 9371765731446508404766) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147449) (lf 103363220496392) (lf 8121147449) (lf 8121147449))) (node (node (lf 10671546503) (lf 774711505823563816) (lf 1044938479052324906) (lf 10671546503)) (node (lf 103915996995733) (lf 774702704428941336) (lf 103915996995733) (lf 103915996995733)) (node (lf 614427) (lf 1116985074618368040) (lf 614427) (lf 614427)) (node (lf 3490065) (lf 74770549178376) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 1071960074803331084) (lf 11074183301)) (node (lf 99517413499013) (lf 109964249628744) (lf 99517413499013) (lf 99517413499013)) (node (lf 69823216705591) (lf 1116985074618007580) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911015) (lf 1116988373153185838) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3375485) (lf 103364025581588) (lf 42334217707533)) (node (lf 58827831894059) (lf 9150296708473952649232) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259986953) (lf 1144027563506122780) (lf 57729259986953) (lf 57729259986953)) (node (lf 15973843176) (lf 1144019866924613690) (lf 15973843176) (lf 15973843176))) (node (node (lf 79724190736521) (lf 92369915805724) (lf 765702099828031524) (lf 79724190736521)) (node (lf 131404458745999) (lf 1143993478645710864) (lf 131404458745999) (lf 131404458745999)) (node (lf 1990867) (lf 9150485867354883948574) (lf 1990867) (lf 1990867)) (node (lf 1007675) (lf 5570494512) (lf 1007675) (lf 1007675))) (node (node (lf 119307817394313) (lf 900814494413422636) (lf 129754989428784) (lf 119307817394313)) (node (lf 31339772796967) (lf 7379508360984463310872) (lf 31339772796967) (lf 31339772796967)) (node (lf 761941) (lf 7379508371979579588652) (lf 761941) (lf 761941)) (node (lf 3359007) (lf 882808890184990728) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3375445) (lf 738668407435853838) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 113260637093966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551833759) (lf 864786790262095900) (lf 140200551833759) (lf 140200551833759)) (node (lf 136904835915945) (lf 98961684119604) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 17043571204107) (lf 89619861569552) (lf 9003056024455457079316) (lf 17043571204107)) (node (lf 59926672416811) (lf 774698306382430224) (lf 59926672416811) (lf 59926672416811)) (node (lf 972888033719779464) (lf 6641602572536254922782) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121131109) (lf 900825484228100160) (lf 8121131109) (lf 8121131109))) (node (node (lf 15944596496403) (lf 109964249595932) (lf 1044925280483213348) (lf 15944596496403)) (node (lf 11215908654132681342992) (lf 6198817661073102192664) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 581655) (lf 7084324435803647606824) (lf 581655) (lf 581655)) (node (lf 140204243271870) (lf 846754804398145544) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10478164980977407000588) (lf 95668451049518) (lf 127555966140472) (lf 10478164980977407000588)) (node (lf 1107986125593821334) (lf 927825091356999704) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876647) (lf 1116987273641410604) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 846754804666581004) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 738667307924226060) (lf 1138823)) (node (lf 10805829785) (lf 900827140072210486) (lf 130854501072976) (lf 10805829785)) (node (lf 66524816023593) (lf 9150512885654113337368) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315726437) (lf 9372062976718496792620) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 3309923) (lf 1062952875682791438) (lf 110511187435657)) (node (lf 57727649128487) (lf 684626313297985552) (lf 57727649128487) (lf 57727649128487)) (node (lf 1614019) (lf 927841584031383580) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 9372062981116543303732) (lf 1941613) (lf 1941613))) (node (node (lf 113811198697611) (lf 107212584484888) (lf 10737877040) (lf 113811198697611)) (node (lf 1062944631225090188) (lf 7379517363785671557136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827885064449117683724) (lf 7084360459103108497438) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114800375) (lf 9372062992111659581512) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 900827138461597726) (lf 855787294433984550) (lf 1237015)) (node (lf 31339638579221) (lf 756688305382555672) (lf 31339638579221) (lf 31339638579221)) (node (lf 2040025) (lf 7379562412976084877352) (lf 2040025) (lf 2040025)) (node (lf 3293449) (lf 8560027915313891016712) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 801717704855011340) (lf 2483134469)) (node (lf 1466531) (lf 105564055633984) (lf 1466531) (lf 1466531)) (node (lf 35738356244535) (lf 1116979577059786780) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906676901) (lf 1116988373153038382) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3482023) (lf 738671706507608084) (lf 11476770955)) (node (lf 128104447402149) (lf 79170474573840) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302198343) (lf 1144019866924613660) (lf 5302198343) (lf 5302198343)) (node (lf 16040943791) (lf 1116992771199696950) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898505) (lf 900827138058944536) (lf 129754989854828) (lf 44531361898505)) (node (lf 61026049810447) (lf 9371810759746200797200) (lf 61026049810447) (lf 61026049810447)) (node (lf 130855776895118) (lf 927828389891883038) (lf 130855776895118) (lf 130855776895118)) (node (lf 66528306077753) (lf 103363488931852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1253401) (lf 864783498371137576) (lf 9002866885365735079978) (lf 1253401)) (node (lf 134702322573461) (lf 6715398552731947221016) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810635) (lf 6715398563727063498796) (lf 1810635) (lf 1810635)) (node (lf 3277077) (lf 74772159791112) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3342667) (lf 9002866868873060663308) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 1117002671837872200) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 34638307647519) (lf 819749693805658140) (lf 34638307647519) (lf 34638307647519)) (node (lf 1908841) (lf 9371873826633658515502) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 855787293226024980) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 7084306408210998558736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 6346436652957855711262) (lf 57729796874249) (lf 57729796874249)) (node (lf 1949928) (lf 113254932774970) (lf 1949928) (lf 1949928))) (node (node (lf 79724123619464) (lf 95668450738204) (lf 90163711967268) (lf 79724123619464)) (node (lf 1071961176664227982) (lf 774702701744455704) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762089264516544363790356) (lf 1116979577060163614) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139654823035114) (lf 12617146448) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 972861642219094152) (lf 927836092177694764) (lf 1044939574134423600) (lf 972861642219094152)) (node (lf 93696104730989123407855654) (lf 9150395792063801491480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761885) (lf 819749694074175532) (lf 761885) (lf 761885)) (node (lf 3490079) (lf 855758701360300040) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926082057) (lf 3490133) (lf 846770197963816974) (lf 40134926082057)) (node (lf 127005875314855) (lf 136350381572180) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019871287656606) (lf 95663149137948) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 136904835899561) (lf 7600923348458071916596) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 25840603766799) (lf 878296495001272336) (lf 90170691354660) (lf 25840603766799)) (node (lf 26941055082509) (lf 7084333429808762830864) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296242312) (lf 7379472335485979164702) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7852564565) (lf 105558754033728) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139004497941) (lf 113262784528412) (lf 103365099520036) (lf 29139004497941)) (node (lf 32439284441139) (lf 6715326495137909162008) (lf 32439284441139) (lf 32439284441139)) (node (lf 1777863) (lf 774711500521963560) (lf 1777863) (lf 1777863)) (node (lf 991297) (lf 7231790284410349322248) (lf 991297) (lf 991297))) (node (node (lf 1279072873654419468) (lf 878301994975412276) (lf 882809985133166648) (lf 1279072873654419468)) (node (lf 31339772813353) (lf 7379562404179991855128) (lf 31339772813353) (lf 31339772813353)) (node (lf 106994141370981130044981282) (lf 7600923344060025405484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326251) (lf 8559928838321111941132) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 738678309214519308) (lf 155653)) (node (lf 10551960982613777367054) (lf 107214463926324) (lf 882809993186279486) (lf 10551960982613777367054)) (node (lf 66524816023607) (lf 9371810764144247308312) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 900814489111822380) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209030) (lf 3473751) (lf 855761998687109134) (lf 79791760605869320014209030)) (node (lf 8486322024707362447522) (lf 139651063988308) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356228145) (lf 864790088797028380) (lf 35738356228145) (lf 35738356228145)) (node (lf 9150634525732254580904) (lf 900818887158333492) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81604190059559036492267526) (lf 878307490117713936) (lf 91270202982438) (lf 81604190059559036492267526)) (node (lf 103915460059301) (lf 9371729694952907980816) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 9371720695450234617886) (lf 13893197963) (lf 13893197963)) (node (lf 136355885498596) (lf 9371873836529263165504) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 46732801187861) (lf 139648916504604) (lf 846770199574429734) (lf 46732801187861)) (node (lf 100617462112403) (lf 7600770210677578252312) (lf 100617462112403) (lf 100617462112403)) (node (lf 1630359) (lf 6715425583125804515368) (lf 1630359) (lf 1630359)) (node (lf 3252619) (lf 87970057486344) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3178809) (lf 747674507715854348) (lf 1335435)) (node (lf 10805780625) (lf 105564055535674) (lf 1099008064067895404) (lf 10805780625)) (node (lf 94300641436780481642561560) (lf 756691601501437980) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 7315693637) (lf 810743596075876398) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454313395251101828) (lf 3260777) (lf 8707718964792682594318) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 711647907975233552) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412128261) (lf 109955995090972) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676909) (lf 1144014369366425654) (lf 15906676909) (lf 15906676909))) (node (node (lf 6420178585566483398790) (lf 878296495538143256) (lf 129753110380592) (lf 6420178585566483398790)) (node (lf 34637904994347) (lf 864770297587777552) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523139655) (lf 9371756724247253647390) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114783975) (lf 139646433132620) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080563207) (lf 86867056025630) (lf 855777391849898026) (lf 2080563207)) (node (lf 31339638464533) (lf 6420241640352802766872) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 9371810772940340330536) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 747672310303211528) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 1044912086343680012) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 105564055699520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356211743) (lf 819747494782369820) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047274535) (lf 864786791604420654) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 103364025516052) (lf 7453250302387237781643)) (node (lf 1044928033423917192) (lf 6641539514444890226704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503843527) (lf 1144024264971190300) (lf 15503843527) (lf 15503843527)) (node (lf 17114718383) (lf 1116992771199762486) (lf 17114718383) (lf 17114718383))) (node (node (lf 44533509398537) (lf 89620398899224) (lf 134151156957264) (lf 44533509398537)) (node (lf 131403384971431) (lf 927820693310636048) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523123217) (lf 864777994974527518) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905708437736) (lf 116009618112550) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10330573028832560988180) (lf 783720904101576748) (lf 107756703383600) (lf 10330573028832560988180)) (node (lf 846776247694688404) (lf 7600842268271616311320) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728667) (lf 7600842279266732589100) (lf 1728667) (lf 1728667)) (node (lf 3522841) (lf 801715505831755784) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3539277) (lf 846758103335731214) (lf 10134560903)) (node (lf 30239724216359) (lf 136347495530531) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691372703) (lf 927836086473162780) (lf 106115691372703) (lf 106115691372703)) (node (lf 108807751456828358694338600) (lf 819754093865517108) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 95117487743109) (lf 3408255) (lf 1098981673104474132) (lf 95117487743109)) (node (lf 1053937981860438178) (lf 6641602564839673528336) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 99135754527527676485861384) (lf 7379454321087469649950) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846332147) (lf 1117005965339246650) (lf 16846332147) (lf 16846332147))) (node (node (lf 1543675923) (lf 10939219996) (lf 1062939679261065252) (lf 1543675923)) (node (lf 35737416622097) (lf 864774695634042904) (lf 35737416622097) (lf 35737416622097)) (node (lf 729159) (lf 1116979577060229150) (lf 729159) (lf 729159)) (node (lf 8523800639) (lf 630578718380752904) (lf 8523800639) (lf 8523800639))) (node (node (lf 3959660571) (lf 1144021519279570988) (lf 1098976173398360114) (lf 3959660571)) (node (lf 135802505322675) (lf 819738700165857304) (lf 135802505322675) (lf 135802505322675)) (node (lf 1802456) (lf 819749695819005996) (lf 1802456) (lf 1802456)) (node (lf 3309861) (lf 1062924286098538504) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3309873) (lf 87970325921804) (lf 548875)) (node (lf 105014166282383) (lf 1116991671687872547) (lf 1098982775300456510) (lf 105014166282383)) (node (lf 35737953542185) (lf 9150485864056349065240) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990891) (lf 1116987273641558060) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370119) (lf 3440987) (lf 855761998687174670) (lf 110511187370119)) (node (lf 1384489) (lf 6346364587667236257808) (lf 1384489) (lf 1384489)) (node (lf 1441187619047669808) (lf 98961684070428) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449960491) (lf 98961684267060) (lf 7449960491) (lf 7449960491))) (node (node (lf 113809185431691) (lf 927848735286345744) (lf 103365502828586) (lf 113809185431691)) (node (lf 130303739125901) (lf 7379508356586416799760) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710733) (lf 7084333437505344225310) (lf 59928551710733) (lf 59928551710733)) (node (lf 134706416615604) (lf 109956800544840) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516071190675) (lf 774708756708950046) (lf 91264834207782) (lf 99516071190675)) (node (lf 819754100241744018) (lf 6346436649659320827928) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5973385289) (lf 7379517376979811090472) (lf 5973385289) (lf 5973385289)) (node (lf 3326211) (lf 1062937482117349384) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7010528436916257636364) (lf 7158066364012550996100)) (node (lf 303139) (lf 13086851130) (lf 9003056047545201262654) (lf 303139)) (node (lf 11585104751532957843482) (lf 819741997224149020) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6778560549) (lf 7084369475098456277038) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3195245) (lf 87970862727188) (lf 1138699)) (node (lf 57727112224777) (lf 810727101253779472) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907571875973) (lf 136347495383068) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438291535) (lf 864791189650931766) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7600842271574581174406) (lf 878300893584719896) (lf 107762877497400) (lf 7600842271574581174406)) (node (lf 61026184060967) (lf 1116971880478621712) (lf 61026184060967) (lf 61026184060967)) (node (lf 100948774286038799349235726) (lf 819741998700740638) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2039929) (lf 9372062995410194464846) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 1116999920575774750) (lf 855787294702420010) (lf 12282175639)) (node (lf 11363716797751741530132) (lf 7379472332187444281368) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 778315) (lf 92364614500392) (lf 778315) (lf 778315)) (node (lf 3408145) (lf 7010528434717234380808) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 103363488907276) (lf 10000375941)) (node (lf 125905692598437) (lf 1116999922857476160) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956063) (lf 92364077334556) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638257863) (lf 9150485876150976970798) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559941) (lf 3539321) (lf 846774596413046804) (lf 15944059559941)) (node (lf 32438747504683) (lf 7379409277394614468624) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259987013) (lf 139646433067036) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773255855) (lf 927847081589604410) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10035389090457605750796) (lf 1144021517937393688) (lf 7010510435711887654948) (lf 10035389090457605750796)) (node (lf 105015105872015) (lf 927820693713305616) (lf 105015105872015) (lf 105015105872015)) (node (lf 696403) (lf 9371810767442782191646) (lf 696403) (lf 696403)) (node (lf 136905574121688) (lf 12617777235) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 88520954929301) (lf 107213926907948) (lf 107764756545584) (lf 88520954929301)) (node (lf 1098981675319459988) (lf 6715425574329711493144) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1126020867216195738) (lf 6715425585324827770924) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3473693) (lf 74772159856648) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 87970460139534) (lf 13355835527)) (node (lf 88858040197222780681601030) (lf 139648916504652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200686117023) (lf 810743593928343580) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638257865) (lf 900818886352912436) (lf 15638257865) (lf 15638257865))) (node (node (lf 94567463469188) (lf 3539327) (lf 882786896194338836) (lf 94567463469188)) (node (lf 1417261) (lf 7379472327789397770256) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 9150341752166807830558) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224480056519836713138) (lf 1144050653250650170) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 105557613084700) (lf 103365099323428) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 83568521084952) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 974931) (lf 6641602578033813061672) (lf 974931) (lf 974931)) (node (lf 140204511772910) (lf 630578719991365640) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 86871821664394) (lf 864786796906020910) (lf 104466221613112) (lf 86871821664394)) (node (lf 855784546461073558) (lf 864774695634288664) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1769632) (lf 900814488306401324) (lf 1769632) (lf 1769632)) (node (lf 3309863) (lf 720654015100207116) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 1062937482385784844) (lf 1204357)) (node (lf 855771900802154638) (lf 107214597996598) (lf 1071964476071067716) (lf 855771900802154638)) (node (lf 66524279119913) (lf 1116976278525280280) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990819) (lf 9371873825534146887724) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370117) (lf 3318163) (lf 882808890587643918) (lf 110511187370117)) (node (lf 57727112241189) (lf 684626312090026000) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953551008) (lf 864791188308672540) (lf 12953551008) (lf 12953551008)) (node (lf 16040943787) (lf 9150512901047276126260) (lf 16040943787) (lf 16040943787))) (node (node (lf 113811198713999) (lf 1144003925214478352) (lf 1062942981286101034) (lf 113811198713999)) (node (lf 130304812884109) (lf 9150395787665754980368) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 9371729702649489375262) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147447) (lf 9371873840927309676616) (lf 8121147447) (lf 8121147447))) (node (node (lf 810731505810817156) (lf 864780749256523806) (lf 855775192826708006) (lf 810731505810817156)) (node (lf 1089971177395601554) (lf 756688304174596120) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973286937) (lf 92364614352936) (lf 5973286937) (lf 5973286937)) (node (lf 3178761) (lf 738665109437841416) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 76971183046668) (lf 2483101701)) (node (lf 1351843) (lf 139651063988282) (lf 1351843) (lf 1351843)) (node (lf 12685050028) (lf 86866519113756) (lf 12685050028) (lf 12685050028)) (node (lf 15638241445) (lf 9371765740242601426990) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033287691) (lf 3211631) (lf 1062937482922655764) (lf 5033287691)) (node (lf 57728185999369) (lf 900799095143366672) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026930679425286276) (lf 927847081589604380) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503516619794991923246) (lf 9150485880549023481910) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 26939175854093) (lf 864780748853870616) (lf 107764757299268) (lf 26939175854093)) (node (lf 25841409253391) (lf 7600923328666862616592) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 864777994169171998) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440295481) (lf 116011094310920) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282224791) (lf 878296496611885096) (lf 1062952877561839658) (lf 12282224791)) (node (lf 134702859460787) (lf 9150359763266782461976) (lf 134702859460787) (lf 134702859460787)) (node (lf 1007643) (lf 1144006672785244200) (lf 1007643) (lf 1007643)) (node (lf 3522833) (lf 103363220209672) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 1098981672567603212) (lf 13221666949)) (node (lf 125906229502117) (lf 927851487487967304) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576082975) (lf 1144006672784883740) (lf 34638576082975) (lf 34638576082975)) (node (lf 16577781927) (lf 1144009971320061998) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217805837) (lf 3391869) (lf 882786895388934164) (lf 42334217805837)) (node (lf 58827831861259) (lf 9371657637358869921808) (lf 58827831861259) (lf 58827831861259)) (node (lf 57729796874309) (lf 136347495596060) (lf 57729796874309) (lf 57729796874309)) (node (lf 15973843176) (lf 109956800512058) (lf 15973843176) (lf 15973843176))) (node (node (lf 88520417992845) (lf 107213658325020) (lf 846770199440212004) (lf 88520417992845)) (node (lf 1071961176664260774) (lf 9372062961325334003728) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728659) (lf 9371846796239801221150) (lf 1728659) (lf 1728659)) (node (lf 8523833403) (lf 130849266360368) (lf 8523833403) (lf 8523833403))) (node (node (lf 720660063086346376) (lf 900827139401121836) (lf 130854501072944) (lf 720660063086346376)) (node (lf 34638441930791) (lf 810731500911099928) (lf 34638441930791) (lf 34638441930791)) (node (lf 6241820701) (lf 810742496027377708) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 103363220471816) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 747675607227482126) (lf 22541666230281)) (node (lf 100617059377319) (lf 113262784577614) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551768223) (lf 900815587817930780) (lf 140200551768223) (lf 140200551768223)) (node (lf 16712016101) (lf 1116991671687921716) (lf 16712016101) (lf 16712016101))) (node (node (lf 43431850270731) (lf 107212047613968) (lf 747687708834709540) (lf 43431850270731)) (node (lf 24741897609229) (lf 9150359758868735950864) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044945627757707400) (lf 6715389548831227346974) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8121131093) (lf 9150485886046581620800) (lf 8121131093) (lf 8121131093))) (node (node (lf 46730922074131) (lf 10939367452) (lf 1098968476816965668) (lf 46730922074131)) (node (lf 11215908654132681310224) (lf 6346391613663047041048) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 974871) (lf 7379472340983537303592) (lf 974871) (lf 974871)) (node (lf 1148555360443678910) (lf 639585919246123016) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1279072873654468628) (lf 107214061338670) (lf 129754989428792) (lf 1279072873654468628)) (node (lf 1107989974220062870) (lf 83568521330712) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942183) (lf 1144008871808286764) (lf 942183) (lf 942183)) (node (lf 3195179) (lf 7010402336126691033100) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 846766899294666764) (lf 1204359)) (node (lf 106113677910161) (lf 107214598144054) (lf 134153036005456) (lf 106113677910161)) (node (lf 66524816023577) (lf 9371873814539030609944) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852597349) (lf 6715425586424339398702) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261177481) (lf 3342691) (lf 1071960074937548814) (lf 110512261177481)) (node (lf 31338833174537) (lf 7600743184681767469072) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 100061195714588) (lf 1630403) (lf 1630403)) (node (lf 7315693645) (lf 864791188308705334) (lf 7315693645) (lf 7315693645))) (node (node (lf 96217938911367) (lf 734173610880778264) (lf 12617777200) (lf 96217938911367)) (node (lf 1062952877763674252) (lf 819734302119346192) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947084) (lf 7379508364282998194206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712130791) (lf 113255335444556) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910035) (lf 89620801486878) (lf 882808892198256678) (lf 1677910035)) (node (lf 64325255864371) (lf 7600815246673852039192) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777817) (lf 864783492532666408) (lf 1777817) (lf 1777817)) (node (lf 3326217) (lf 747672308155727880) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 103363488710668) (lf 4630618117)) (node (lf 1351717) (lf 107215269232704) (lf 1351717) (lf 1351717)) (node (lf 35738356244527) (lf 1144001175226662940) (lf 35738356244527) (lf 35738356244527)) (node (lf 16443547845) (lf 1144009971319914542) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403045515) (lf 3178869) (lf 846766899831537684) (lf 10403045515)) (node (lf 128104447402121) (lf 1116971880478375952) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302181895) (lf 109956263641116) (lf 5302181895) (lf 5302181895)) (node (lf 17114718439) (lf 1144014369366573110) (lf 17114718439) (lf 17114718439))) (node (node (lf 44533509398543) (lf 89620398833688) (lf 130854501482606) (lf 44533509398543)) (node (lf 61026049777679) (lf 900799095412162576) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855776862350) (lf 86867056214046) (lf 130855776862350) (lf 130855776862350)) (node (lf 8121032761) (lf 103363489030156) (lf 8121032761) (lf 8121032761))) (node (node (lf 31337759301641) (lf 878307491728326696) (lf 9003083058147849257002) (lf 31337759301641)) (node (lf 103915996881045) (lf 783709901938868248) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 783720897055146028) (lf 2056413) (lf 2056413)) (node (lf 3375385) (lf 1044909887320358920) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 882782498147827724) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 1144024269602144328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216672815) (lf 94561892663324) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500509225) (lf 1116988373153251374) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000834017453136398098442) (lf 3506557) (lf 882808890990297108) (lf 81000834017453136398098442)) (node (lf 90068884532266470469812234) (lf 756683907336044560) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877828) (lf 6420223629252828135454) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1933544) (lf 5637767226) (lf 1933544) (lf 1933544))) (node (node (lf 87970662170764) (lf 98966985670684) (lf 103365099257892) (lf 87970662170764)) (node (lf 35737416622125) (lf 783709901133414424) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632852) (lf 1144001175227039774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958573) (lf 104459175329854) (lf 958573) (lf 958573))) (node (node (lf 972865490711134344) (lf 927848737165393964) (lf 1098982770468175920) (lf 972865490711134344)) (node (lf 93696104730989123407855638) (lf 9371756720948718764056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 7084369473998944649260) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 8781505937789120135176) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79790579942186610048679940) (lf 3539285) (lf 7010528438015769264142) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 136352529055828) (lf 100617059360903) (lf 100617059360903)) (node (lf 1144019871287591070) (lf 1116988373152940060) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 16712016073) (lf 864790090139303988) (lf 16712016073) (lf 16712016073))) (node (node (lf 43432789811215) (lf 878297594512916496) (lf 103365100175396) (lf 43432789811215)) (node (lf 59926672416805) (lf 7379481334988652527632) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 774706002426953758) (lf 1663051) (lf 1663051)) (node (lf 7852433461) (lf 1116998268757835840) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 10939432988) (lf 1044938478649671716) (lf 46731190542357)) (node (lf 63225878470707) (lf 711652307900809240) (lf 63225878470707) (lf 63225878470707)) (node (lf 2023641) (lf 9150359772062875484200) (lf 2023641) (lf 2023641)) (node (lf 211114689232960) (lf 666607517010395144) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 1302559) (lf 98966985719860) (lf 104458973855800) (lf 1302559)) (node (lf 31339772813337) (lf 864774696439644184) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892581) (lf 864785692092792876) (lf 1892581) (lf 1892581)) (node (lf 3375405) (lf 720657313635139596) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 747685508469276684) (lf 286725)) (node (lf 86441664369572064459407374) (lf 927848737702264884) (lf 104466221760574) (lf 86441664369572064459407374)) (node (lf 31339772715033) (lf 900803493458673688) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 9150485875051465343020) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869320014209028) (lf 3539287) (lf 882783596853985294) (lf 79791760605869320014209028)) (node (lf 8486285992611741450374) (lf 684626310076760080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592313) (lf 900818886352863260) (lf 4362592313) (lf 4362592313)) (node (lf 1925227) (lf 9150485879449511854132) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723237347941498886) (lf 900827137522073616) (lf 93469226172458) (lf 81605370723237347941498886)) (node (lf 95119232770189) (lf 6715425569931664982032) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 6641611579735509680158) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117027414004498612) (lf 1116998268757901376) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 83417800140907063963435012) (lf 139651063988252) (lf 91263223595046) (lf 83417800140907063963435012)) (node (lf 133602945179827) (lf 711652309645639704) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023575) (lf 7084360464600666636328) (lf 2023575) (lf 2023575)) (node (lf 3285391) (lf 103364831543304) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3211577) (lf 846767998806310924) (lf 1597579)) (node (lf 12953329817) (lf 107215269134394) (lf 882809985938522174) (lf 12953329817)) (node (lf 34638576115755) (lf 774706000279355420) (lf 34638576115755) (lf 34638576115755)) (node (lf 7315693605) (lf 9150395804158429397038) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793297612932) (lf 3309929) (lf 9002866869972572291086) (lf 7379454317793297612932)) (node (lf 57727649128485) (lf 756683904920027152) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681079912863791333380) (lf 5100748828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307833233580) (lf 7379562420672666271798) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7600770206283894702214) (lf 783715955561054232) (lf 134151156957232) (lf 7600770206283894702214)) (node (lf 26941189349391) (lf 900799095143612432) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806795) (lf 819741997492781086) (lf 61028331806795) (lf 61028331806795)) (node (lf 17114783927) (lf 1144050653250650188) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691241495) (lf 89620801552414) (lf 1062942977795948586) (lf 3691241495)) (node (lf 64325255864357) (lf 6715389545532692463640) (lf 64325255864357) (lf 64325255864357)) (node (lf 761931) (lf 900812290088566824) (lf 761931) (lf 761931)) (node (lf 3293455) (lf 8560036922513145774088) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 1062926485121597452) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 105558753960000) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823350956087) (lf 92362869375004) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449927719) (lf 9150449847353957941294) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3408249) (lf 855765297221992468) (lf 1155085)) (node (lf 127554691580040) (lf 6715326490739862650896) (lf 127554691580040) (lf 127554691580040)) (node (lf 13893165191) (lf 113254932774940) (lf 13893165191) (lf 13893165191)) (node (lf 16040714415) (lf 1144014369366638646) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035244958226898321416) (lf 107212584943640) (lf 747687701318516772) (lf 10035244958226898321416)) (node (lf 105015105904783) (lf 79170474967056) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535388905489) (lf 7600923336363444011038) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905708437720) (lf 14161281072) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 84628054252196339615170568) (lf 878297596391964716) (lf 5369167920) (lf 84628054252196339615170568)) (node (lf 1098981675319574692) (lf 783709903683698712) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056395) (lf 783720898799976492) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 103363220275208) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 9002677718788222386190) (lf 11208302727)) (node (lf 30239724199943) (lf 136347495530563) (lf 30239724199943) (lf 30239724199943)) (node (lf 140200686117047) (lf 94563637493788) (lf 140200686117047) (lf 140200686117047)) (node (lf 13282196222757367775272) (lf 9150404814656219037748) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 774698310208405636) (lf 3441023) (lf 7231979442191768993812) (lf 774698310208405636)) (node (lf 8633859947400709554314) (lf 6715389541134645952528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 756691603917439006) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662515) (lf 1144027563506122810) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 13086703644) (lf 801730897383931940) (lf 3422724115)) (node (lf 26941055115281) (lf 900803493189877784) (lf 26941055115281) (lf 26941055115281)) (node (lf 974937) (lf 1144001175227105310) (lf 974937) (lf 974937)) (node (lf 8523735103) (lf 846753704886501384) (lf 8523735103) (lf 8523735103))) (node (node (lf 3959676955) (lf 878301994572759086) (lf 855787295239290930) (lf 3959676955)) (node (lf 100617327796375) (lf 819738700702728216) (lf 100617327796375) (lf 100617327796375)) (node (lf 14765719712) (lf 9150404810258172526636) (lf 14765719712) (lf 14765719712)) (node (lf 3326245) (lf 1071931485487497224) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 103364831576076) (lf 77978150488493595035746308)) (node (lf 720663361889681550) (lf 1116991674574110772) (lf 107764756643908) (lf 720663361889681550)) (node (lf 35737953542169) (lf 9371846792941266337816) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925315) (lf 1144008871808434220) (lf 1925315) (lf 1925315))) (node (node (lf 110512261111943) (lf 3473755) (lf 78070694739982) (lf 110512261111943)) (node (lf 26940786663461) (lf 6420151563962208682000) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691421857) (lf 1116991671687872540) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181262891) (lf 1116991671688069172) (lf 7181262891) (lf 7181262891))) (node (node (lf 96216999387271) (lf 89619862028304) (lf 882798996190953514) (lf 96216999387271)) (node (lf 103915460010125) (lf 810727102864588816) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 783713201681711134) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355885383860) (lf 1117002666804346952) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 99516071190661) (lf 878296495940796446) (lf 1044926379994775590) (lf 99516071190661)) (node (lf 1089971177462849698) (lf 6420223625954293252120) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 8120901717) (lf 9150404808059149271080) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 1098966279136378888) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3391803) (lf 8707628891700623392780) (lf 1089541)) (node (lf 319523) (lf 113262784528442) (lf 9003083069142965534782) (lf 319523)) (node (lf 106115557138605) (lf 86865311154204) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906709733) (lf 819750794793762862) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3244397) (lf 103364831641620) (lf 1006739467)) (node (lf 31339370061833) (lf 819734300642738192) (lf 31339370061833) (lf 31339370061833)) (node (lf 125357748953282) (lf 139646432919580) (lf 125357748953282) (lf 125357748953282)) (node (lf 61029808201775) (lf 9150449851752004452406) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 7600842271574514024582) (lf 819744752580083736) (lf 10738073656) (lf 7600842271574514024582)) (node (lf 34637904994319) (lf 1143993478645497872) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 819741999237611550) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147509) (lf 1144050653250650196) (lf 8121147509) (lf 8121147509))) (node (node (lf 10671546515) (lf 1144003926154002462) (lf 882808892466692138) (lf 10671546515)) (node (lf 11363716797751741415444) (lf 774702703892070424) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 680011) (lf 1116985074618302504) (lf 680011) (lf 680011)) (node (lf 3440913) (lf 765686708812726280) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074117765) (lf 3375433) (lf 1044938477039058956) (lf 11074117765)) (node (lf 99517145063557) (lf 1144019869408149568) (lf 99517145063557) (lf 99517145063557)) (node (lf 34638576148527) (lf 927833887449874460) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638257831) (lf 9371846805035894243374) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957921293) (lf 3187075) (lf 7010564470111323176980) (lf 24740957921293)) (node (lf 58827831877675) (lf 711647911062257680) (lf 58827831877675) (lf 58827831877675)) (node (lf 40136939708425) (lf 113255335444508) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372022478413690945710) (lf 105558753935418) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10035389090457605750792) (lf 89620801110044) (lf 747687703466000420) (lf 10035389090457605750792)) (node (lf 131404458746023) (lf 9150512881256066826256) (lf 131404458746023) (lf 131404458746023)) (node (lf 942163) (lf 900806791993557022) (lf 942163) (lf 942163)) (node (lf 2056315) (lf 10738098256) (lf 2056315) (lf 2056315))) (node (node (lf 88520954929289) (lf 864785697394393132) (lf 12617121840) (lf 88520954929289)) (node (lf 1499191) (lf 810731499703140376) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 810742494819418156) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 1044909887320424456) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 103364831592462) (lf 11208417415)) (node (lf 88859811120685952419553314) (lf 139646433067075) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015642808479) (lf 819750793317302300) (lf 105015642808479) (lf 105015642808479)) (node (lf 15638257833) (lf 98961147248692) (lf 15638257833) (lf 15638257833))) (node (node (lf 94567664820356) (lf 3244417) (lf 9002893894868871446548) (lf 94567664820356)) (node (lf 26941055131685) (lf 774698305845559312) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906121) (lf 9371702681051725103134) (lf 128107668906121) (lf 128107668906121)) (node (lf 2007157) (lf 900825483691229248) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 107215269134364) (lf 855774093315080228) (lf 7748434236364146507923)) (node (lf 11215908654132681343016) (lf 1116976278524887064) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 679959) (lf 6715389554328785485864) (lf 679959) (lf 679959)) (node (lf 140204511772862) (lf 720654014831771656) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 15944730714125) (lf 878307492130979886) (lf 107764756545592) (lf 15944730714125)) (node (lf 1107989974220161190) (lf 900803493190123544) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 843877) (lf 927836086473277484) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 6051171644292049518604) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 1098966279404814348) (lf 1335429)) (node (lf 855771350710796430) (lf 864791194952532022) (lf 127555966140496) (lf 855771350710796430)) (node (lf 66524279119897) (lf 1143997876692156440) (lf 66524279119897) (lf 66524279119897)) (node (lf 8929278100447367282850) (lf 1116987273641623596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111941) (lf 3514795) (lf 103363623125006) (lf 110512261111941)) (node (lf 31339370061863) (lf 7084234350616960499728) (lf 31339370061863) (lf 31339370061863)) (node (lf 565315) (lf 900819985864507420) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 1116991671688134708) (lf 16846250155) (lf 16846250155))) (node (node (lf 96217938911371) (lf 1144021517400522768) (lf 1098971778305130538) (lf 96217938911371)) (node (lf 846771849111306380) (lf 9371756716550672252944) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947140) (lf 6715425577628246376478) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523800631) (lf 1117002666804412488) (lf 8523800631) (lf 8523800631))) (node (node (lf 98966046916740) (lf 878307491057238046) (lf 91264834273318) (lf 98966046916740)) (node (lf 1482805) (lf 7084306412609045069848) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 1116985074618155048) (lf 8120901657) (lf 8120901657)) (node (lf 3211529) (lf 846766899026231304) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 1062926485121531916) (lf 4630585349)) (node (lf 1368227) (lf 900825489529700416) (lf 1368227) (lf 1368227)) (node (lf 105565801316524) (lf 927828389891653660) (lf 105565801316524) (lf 105565801316524)) (node (lf 16443613413) (lf 864786790262194222) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033517067) (lf 3285391) (lf 1098966279941685268) (lf 5033517067)) (node (lf 89464347790445215167578120) (lf 79169937702928) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 125357547602052) (lf 105558753935388) (lf 125357547602052) (lf 125357547602052)) (node (lf 17114718443) (lf 9371846809433940754486) (lf 17114718443) (lf 17114718443))) (node (node (lf 44531361898509) (lf 878307490654584856) (lf 12617777232) (lf 44531361898509)) (node (lf 61026049810471) (lf 864770298930003984) (lf 61026049810471) (lf 61026049810471)) (node (lf 130855776895174) (lf 900806791725006878) (lf 130855776895174) (lf 130855776895174)) (node (lf 8121131113) (lf 116007604191240) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282159239) (lf 92369915953192) (lf 1071960076816597034) (lf 12282159239)) (node (lf 99517816152213) (lf 9371720692151699734552) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608356753915930) (lf 9372062974519473537064) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178773) (lf 855758700152225800) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3539273) (lf 7231979437793722482700) (lf 13221798021)) (node (lf 125905692565637) (lf 109962102210632) (lf 125905692565637) (lf 125905692565637)) (node (lf 69823216705583) (lf 783720896249823260) (lf 69823216705583) (lf 69823216705583)) (node (lf 15503777959) (lf 927837186387722286) (lf 15503777959) (lf 15503777959))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 81369229623316) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 6346436645261274316816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 139646433132572) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973843176) (lf 1117002666804314170) (lf 15973843176) (lf 15973843176))) (node (node (lf 88520417992841) (lf 94568939094044) (lf 7010528450110397169700) (lf 88520417992841)) (node (lf 1071952929991475342) (lf 711652306021744664) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 927828389892030494) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816755) (lf 5570691128) (lf 17114816755) (lf 17114816755))) (node (node (lf 7969714099905612644488) (lf 94568939356204) (lf 134153036005424) (lf 7969714099905612644488)) (node (lf 34638307680295) (lf 7600869289869380583448) (lf 34638307680295) (lf 34638307680295)) (node (lf 761933) (lf 810742496564248620) (lf 761933) (lf 761933)) (node (lf 3440927) (lf 1044938476770623496) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 846767998940528654) (lf 40133852274697)) (node (lf 127005338443943) (lf 1117005970372755534) (lf 127005338443943) (lf 127005338443943)) (node (lf 864796144030826654) (lf 95662612267036) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638241481) (lf 7379562419573154644020) (lf 15638241481) (lf 15638241481))) (node (node (lf 17043571204103) (lf 878288798419763216) (lf 765702107344224292) (lf 17043571204103)) (node (lf 59926403964965) (lf 9371720687753653223440) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 774706001218994206) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121131061) (lf 9371846814931498893376) (lf 8121131061) (lf 8121131061))) (node (node (lf 46731190509587) (lf 13086851100) (lf 855787294299766820) (lf 46731190509587)) (node (lf 11215908654132547092496) (lf 6420178589958019465240) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 103367511432038938879508502) (lf 774711499985092648) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1040505) (lf 666607515399782408) (lf 1040505) (lf 1040505))) (node (node (lf 1279072873654468620) (lf 1116999921649516590) (lf 130854501072952) (lf 1279072873654468620)) (node (lf 9076653868811560468630) (lf 1116976278525132824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843843) (lf 7379562415175108132908) (lf 843843) (lf 843843)) (node (lf 3244331) (lf 7231763265011608305676) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 7010501415318493364236) (lf 1335431)) (node (lf 10805829777) (lf 927848737836482614) (lf 1062977068025610344) (lf 10805829777)) (node (lf 66524279021593) (lf 1116976278525345816) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258181) (lf 810743594331045934) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261243017) (lf 3178857) (lf 1098981672701820942) (lf 110512261243017)) (node (lf 57728185999399) (lf 684626313834856464) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 1116992771199516700) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 900819985864540214) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955783) (lf 878288798956634136) (lf 107762877497392) (lf 113810124955783)) (node (lf 1062952877763625100) (lf 819734302656217104) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939107644646129676) (lf 810734799445983262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712130743) (lf 1117005965339246668) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080579607) (lf 107212987531294) (lf 1044938478783889446) (lf 2080579607)) (node (lf 29140480991253) (lf 756688305919426584) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885001) (lf 7600923341861002149928) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 747672308692598792) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 855760899175546892) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 927847087293972544) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356244511) (lf 774711497837576220) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443547813) (lf 7379562416274619760686) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3195253) (lf 7010501419716539875348) (lf 11476787339)) (node (lf 128104447385737) (lf 1143993478645252112) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 927851479636181020) (lf 13893181639) (lf 13893181639)) (node (lf 16040911055) (lf 927841584434233398) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175837705) (lf 107212584878104) (lf 134153036365940) (lf 26939175837705)) (node (lf 91277957943850287122137102) (lf 900799095949033488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071970524325265550) (lf 1116979577060016158) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8120901689) (lf 116007872626700) (lf 8120901689) (lf 8120901689))) (node (node (lf 31337759285257) (lf 107213658619944) (lf 103366038798384) (lf 31337759285257)) (node (lf 134702859460773) (lf 7084333434206809341976) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810587) (lf 7084333445201925619756) (lf 1810587) (lf 1810587)) (node (lf 3408153) (lf 1071931485487235080) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 1044912086343876620) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 113262784528460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216672799) (lf 864785690750451740) (lf 69823216672799) (lf 69823216672799)) (node (lf 13282196222757368004680) (lf 1144009971320127534) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 81000834017453136196747268) (lf 3539325) (lf 103364025778196) (lf 81000834017453136196747268)) (node (lf 96218878664843) (lf 756683907872915472) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135164195684672269221896) (lf 6715371534432717832222) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990771) (lf 136347495530554) (lf 1990771) (lf 1990771))) (node (node (lf 87970662170760) (lf 107214463729692) (lf 855774093315014692) (lf 87970662170760)) (node (lf 26941189365777) (lf 810731499300290584) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974708232082422267924) (lf 927828390294700062) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1711434936395595868) (lf 5239505895649074839560) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 972865490711117960) (lf 94568939421740) (lf 1099009158747635760) (lf 972865490711117960)) (node (lf 93696104730989123407757334) (lf 819738698957897752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1040479) (lf 7379517379178834346028) (lf 1040479) (lf 1040479)) (node (lf 3178789) (lf 882780299124572168) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 7231889366900686536718) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 139646433132579) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371810785588483047582) (lf 1144009971319816220) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16712016041) (lf 9150449850652492824628) (lf 16712016041) (lf 16712016041))) (node (node (lf 43433863553039) (lf 878301992559493136) (lf 1062939682751217700) (lf 43433863553039)) (node (lf 59926672416781) (lf 783705505100316688) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 7600833264370896437278) (lf 5302231115) (lf 5302231115)) (node (lf 112434528969722038816768052) (lf 1144019866924712000) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46730922074117) (lf 13086916636) (lf 1062952877159186468) (lf 46730922074117)) (node (lf 92487031319406406334308386) (lf 7084261376612771282968) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1777815) (lf 9371720700947792756776) (lf 1777815) (lf 1777815)) (node (lf 3187075) (lf 747685508200841224) (lf 3187075) (lf 3187075))) (node (node (lf 10551960965571011592206) (lf 107214463778868) (lf 107757508788280) (lf 10551960965571011592206)) (node (lf 66524279136309) (lf 7600923333064909127704) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925349) (lf 9150449846254446313516) (lf 1925349) (lf 1925349)) (node (lf 3506477) (lf 846758103201513484) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p39239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c7f480df1eda00e418292a51fbe125c3148557108612ac12b85151fca18ec34986a684af3db418292a51fbe1e7c7f4862925360ef47be8039092e155c06f83b11f8a3f3442184ab02ce1b847dd82351f5e095c455863b04ba004416b877f0f6e201c45e818903161bfc068841f083a0db216bc0b125360ef47be83b11f8a059c3cf8fe90dc208cc7e680df1f7608d43f9880f05ae0b6c1c092c70d1a0f4c7ed8fe71f4a194c1a782869087059c3708233108621243bf8787101e1eec46092d3a5ce0e02455cfdf1eda1e2c7f24305a5360ec47e2879f1fd208cc182831104a609547d782571fca1a2c058862305b61fcc3bf88ab25a61454977cfdf25d3126c25b52e78dfe102c0c452d38d423f9294dc79f1fd2037c4588fdf0c524a6c31d8fe5259e3db428a8dd5060a3ebc12b878aa59f08d4027830f04b11e2e3458231016214543c5529b8f3e3fa44588fdf0c52125c11a825b04be0c141878311005e014c7d782571eda3f947be823101621a2c28a855705b612ac3f988cf10851e7e11a863f0f3e3f541df830504b54a660358286a51f234440448af86423eec11a832d0656211e7f38f750f4702fc926479f8c7e08d43cf825b077e3f523cfcfd51f5e4b4c7f2868b04ae08c41df830f11623db47ef80b10a2a18943c5d28f05b5095e7d78fbb24ea0c9c12b806b1ee9095e7d78fbb046a0c8493a8329050e194c7f340dfa5321e8c17682571fd24b4c06f4257872e4a6411a825704be014c7be804f1eda00bc00a87a305da22c47ef8497253618a41d18fc51faa0e34182831125be3ebc7f2878b0162145416d92b70f3d095e3d192890f460bb494c863b25e23ebc7f2863f1fd21e2c12b86190bfa0e5c4588fdf092e4a6c11a803d0162145435088ab115e1dfc3c287f3108e0b6c255832124ea155c1438f7d003a065a3d1d299072e3eec11a825b04b218ec0278fe525de1e8a94cc397046a4b3c7e692e91f8a4a647f483a925cd4a3611a928ca5ef4b4c7f252cfa5360bb496b8faf1faa0c3c7b680b106223f947e692cf25eb0aec36e52cf9f5e1a2c93a82db0fe61dfc40392cea5e7233c3f4529b84623ebc96b82331f8a0e5c11a929b25cf3df4029816d25cd4bc696b87a2a5df0bfc7b652d386223f52944cf6d061e3f52458c23500ae190412f47a381be3fa41cb823504b2014c9698f7c8f173f941cb8fbb046a1a1c344868b1fce3ebc96b92a504b23f7c009804f05ce3db41a585152511037e7f28397046a18fc12d825f005e013c02b80531eda3f7c7be80df0d164bba06fcfe50c4a145424b86a1115e22c43c2878b108e1e8c255818501be02c4977d2d71f5d4a5e11a82610c823f7c31d8fe51f763db428a9297251122763fd878f8bf61e3c44e52ed809e0982975c2ed1f7608d400980bb04c23db431d82ff1fc94ba61cb823507360e747be8fe900a618fc1304651893a01b429a865109914b9e130860107254b963f992e38efe4b86403836ea5a30bb49688fbaa5bf3ebc7dd9275064a0f847ed52cba5963f6a96ec36f25b71fa44678806a5b306dc1fa52d7860a3f5294dc235072e4a6a96ac04f1eda004c7dd823505fe4ae47f252d387523f32968c2d705b23db434583131fc94b3e1468fbb24ea4b36245836e85af02c417882d6a53308d494c52cb890a0dba964c8d10fe94b1e21392c59f8a0ec47ea52c385ce1a547f352c1919e209295fc23507624a3295ec55725773f7c25ac49b00ae190425a52b98d260ba295bc8cf0fe54ad63f592b391a22042005c233001601641c083cf051113ee119829f07a613ec958c00b07014abe2bf83f4a55b22543d152ab8f424aa64618846a54f1b9c1c952a5846a015c320825ca5471cf47e652a187a63f3294fc8af253b230c3f1529b9f9a0e6c1d48fc51fd24a6631f86e7072600541305297817e196c4eb82610bfe18ec173834b0dad1e7e3cf884301be061425552958c761b5a949c32b065a3dd47f380bf25231a54173528f8d421fcc46788aaa51b0e341c780150c020982945c2bb077e3f8c7f4861d0c861982944cf6d1eea056c09a8aeea50f08c402f833504e14a163d5928391c61f4a096c5770fae232c441412b8256006c09652818dce0ee43854fdd8836101420e8b929f7f102420f8be09f632c5437e8b509f5b017432282709f533ea47d68fb706723efa7d6c329064a3f727d4cfa91f620cc47d6527f8dce18c4382527d817e1a4c175527b8ca649e634886cea4ef1db42e3853690ab22ec42a52759f4a3eec1918faea4e7166c2f452718dd208ec1f28394a4df07ac016526d8982130c14544fb8c8a09ca27ac4fb0af613d2935c49b0c7a12da934c32101f64992933c5a103b549965bb80ff1709498e2d081dc8cd3235c43a46678cd217bc33352618baa156c92fc1f324bb21dc46587caa4b713fc28c5259844e30c292bc59924a249562dd85e4a4a712fc29e5251897e14e2375c6eb0725493e7ce8fb3053e3ef2926c69505d5492e2f08597033e107410292498392491e3e988e30f7949163ed889711d5077e0f2842a83ab077c2bf81d4a48706bc0f48216a4830d44145523f8bc207842d2523d86f60f7291dc37b0759169622292368ac715342b185a50ab948e691d92391d5e0ff473f523b98062fa41fc8bdaa473103c2018e66a46f069c1005235845a090a919c04d01d1) (ReplayFast.packedGroup 6 0x1fcc3fa877f0f02201c3f5826d00b2017c7ba92cb015a1e8c93a800504ae0a3406f8fbb06a63874245836d1c4204c423281249b7f3e943238fe70be6095c7e687a324ea3ebc1188005051a037c7dd8dbf009e093c7b68ae51b7202c41a982db1fb61fcc24292e29b7f17d412b82c70c6a1e8c93a8fa51f5e08c414680df046a09846df8fd507624a6c7e28f7d2562059c00492929b7f3f3411a8257058e18d413092dd1f4902b600982351b7e095c163863504c202b496252a19fce0d4c7ba40ad9b7e02b43d192751f4a3ebc118800501be4a843f587810fea204416d85f90d163f547f2863b25363df47e6816707a60e02950c0ad25621e8c93a92a0a5631e8c93a8fa51f5e08c40028257051a037c2f985f505b61fd43fb87810f0a3f343f58813256136fe05687a324ea3e947d7823104ae0a3406f8dbf1f8a4b9c3fa87f70f021e143f5881325de17d47e692b187a64ac413652ef8f4649d40568dbf1f8a4b9c3fa87810fd64a867d28faf0462095c14692a104dd4b9e3d18faf0462001416d92d78d164bda6dfcfd504ae36fc05680230f4649d47d28faf046200141468fbb06223f9434582db0fe61fd43bf8781100e1fac96183cf04de09b47e6864700be3f9c7ba835325954b0e12b8249046a0e326dfcfcd04ae36fc05687a324ea3e947d78231000a0a3406f92c31f8a0f4c7ea83111fca1a2c16d87f50fee1e043c287eb102609bc13685f525614b0e6df92c31faa095c12480ad00461e8c93a8fa51f5e08c4002828d046a0c447f2868b05b61fd43c087eb04de0f3c1c652c3815a1e8c93a8faf046200142f982db256b1fcc3bf88071f76122c0028257252f0a341b78fba9b7f1e8c93a8dbea5270e0495a826c9b7f3f343d18faf000a037c6dc8dbd258e3f6c7dd848b1b7e3f54457c48f1f151e8e12b828d01be3eec11a8fcd25ae4a4c1289297090a3f547ed929b077e0ec47be8fe91f8a059c370823325863e9445783d3070220443c087eb04de09b4323805f1fce3dd41a487a2a5873f347dd9297090a3f6c96b8257046a0aec1a092e705c94a5e96b80051f7608d494b8fdb25863e941a092ef017602fc7b6815b1eea04d457183331fce1a5417252efa52e3f6c9618fa50682095c15d92d7046a4bba961d2931f9a4b0c96ec3d325894b0e94b8fdb25ae00147dd92c3017602fc7b6815b1eea04d41958ae315d6118c57352c3845e4a5c7ed8fcd000a095c1468fbb25860c841a38f7525ba22aa961d2d7046a0b8a94bd2c30efe1fa496b8fcd000a095c1468fbb25e202ec05f8f6d02b63dd409a832f15c6001c7d282bb252d4bc6961877f0fd24bc496b823505d14bc67e68257051a3eec34986951fce1b5c19882bb1f4a08bc1ea864704dd4b0e96b800504ae0a347dd8235100e4bc41b7832106624b0a978c00504ae0a347dd80bb017e3db47ba832f257304d41b65293a5ae08d494992f10c6a09840278ae5068e4ae47ed4ae59eda001406f8fbb1eea056c09a8ae4a573095c97882bb1f4a4a4c1908fcd000a0a347dd848525714bc69498257058e4a5e1a286daa5274b5c12b823525263e9415d8fe3252e4bbe17392e78d261a5436b5297a5ae001494b52d59eda3f9424d8fdf0a2a281295cc36f25b6001a455c321000e017c7ed88ab04e14a5e00980bb252d4a4e00280df1f7608d49498db8a51708bc190826f04e20f5c02f8fdb068e3dd2002cfbb000a18ec7f282f31f5e17fc176823505fe3db405d82e8800b00147ea48bf9eda3ebc7f280bb257122ae32383491fcd001e190822f07aa09bc136864700be3f9c1a58f74800b0bb47dd823525363df44558005000e00bc01c82611eda4a2c7f282f3117e3eba945c0ef02624b5245fc3bf1fd20ec47e286e11f9a095c14680df1f7608d405d80e702620b8c19092d306ea201c3bf880f07020f441e98fdb06823e92455c2ed25363df47dd823511563f9417f82f31eda3ebc02780bb04c2039c09883b11f8a059c1df8fe90dc208cc7e680bb04ae0a3406f8fbb046a22fc17486951fce0b8c19092d306ea201c405877f0f0a203c451838107a61bd49458fa4917f3f9431180bb04ae0a3406f8fbb046a0b8c19088bf06ea4b4e2418432917f059c3708233100e20243bf8781101e1ee445f92d291570bb44558f6d25ce4b5694d8f7d009e08d413083bf1fd24b5407680bb01723ebc7ba83bf1fd20ec47e286e11f9a095c14680df0d4e1a447f392ef1fc60b1c30e873b0dfe4a2c45f88d111414bbe7dd832704ae0a3415d8fa50c8e122c94392eba5b60dd2973c2ed11563db4098804f01dd4b562ab92ee8c53125c3148557095522ae176929b1efa3eec11a82f11f5e1a4c4558fe9077e4bac174529b846a014c1de826091570bb47dd82f11f5e08d434988ab04c20ec47e28fcd0dc20ba405f8f75026a059c7c582330d26095c14680df1f7608d417284330642120c24783751fb6201c1e888c18efe203c1c048ab9f760bc47d782ed046a004c17442579f7608d412b82ed115609740278f6d05e24b547d748ab84ae0bb47dd863b1fca0bfc1798f6d1f5e013c05d80ec8f6f233c407479f83921e463c887c484af095c7ea430580e2162216bc849116e230212bc79f1fd23eec11a929b077a3df47e68257009e0c3c12e92a50c6a3f7c7f18557056235ea12bd29b1f9a0ec47e283bd1efa)) (q (ReplayFast.packedGroup 6 0x228c7e680051f323eec151836c9b731a4c05d830d05d122f646083211f9a3eec24288a3000a3e6415182ef117923067e68fbb090a228c0028f9905460cbc7d782ef064a22f2197cfcd1f76121445180051f320a8c1978ae51eea230405d8f6d06db0bec09a837f108e0db2460c8a31f9a00147cc8fbb054608ec4604ae591463f340028f991f760a8c11d80bf11830b8c17688bd8f020dfa423d28f0fc10cbe7dd823b06620cbc42348b58c9e22d21bfcfd51f9a00147cc8fbb054622f41bf477f8be217cc3458fe51f9a00147cc8fbb05461b447f1873d0cc1030606085cc81df08ec3bf40eb81d6004c07748bf8b46076a1bfc0051f3208b41bf823e917b00147cc822d076a0ecc7f48f7d0c5600fc12248b580d60a2a451cfcd000a3e641d283a71efa3fa41ddc23b077517de34685f690973f9c7ba87f58d1a0cec05982da8fd7017c19a822d0fd609c42f785f30482212c45147eb845a1fa43f588cf11a21f7c3fa82410be2228a457c57b0afa49da1ddc16d07764a9a456c4230fc2234441348a381660cd416d45f7866e191c2fb4899892e1454255484ba56e1f7a408c0110249203e44a884a8f47130c016478b892e155c25447878ec211e23c2c23b0c0e1834145801d07291e063f0928f06dd0c4611d832106221dfe00d8023051618241ca4311864208ec3bf828b003a01ac1ca8f750c1a0c9c188477f8642181c32982eb1fce0ca47d745f9847600147cc82ed05f60bbc17e88be86ff00147cc802f007e3df40b6819686230bac7d742dd9f760b661518fcc85ab1a8c30b4257800a3e6406fc3991f9902b60388288801b015493540059faa0b5412b800d0492092c12680ad05763f8c3d18faf000a037c188830f1fca3db496a861b0f1612dc7ef42d5801a095c05682bb1fc63f343d18faf000a0a3406f82d5079e0b6416e82d31faa0c441878fe51eda186c1bf8423104e20ac3c08787115a229435086670a2a132c95d437f84ae02b415d92a31fc50b763d18faf001a4b5c16c87a305aa4b7c7e283cf04ae0034124824d015a0aec7f18fcd1f5e08c4002828d01be17e41898f6d01620b743f987f70efe1e14412881308460dfc396873b0dbe1c1c7f445f984ae4bd405642d99f76122c7e6400d815a1e8c7d7800501be08d4006868b0d1a3f947f3863b05b209840278ae506a236e41698dce85b300343d18faf1f760b6416985f885b302b43d18faf001a1a347f385f304ae0aec7f18fcd000a3f541d883bf1f8a3fa445a873b07a22042006cfd504ae02b415d8fe3001a190c7f38fcd0f463ebc1188005051a037c7dd82d9101e36e41a783511fb63dd424280b325ca0b6a407c2d91f9a1e8c7d78fbb064a22bc7ed42d9801a17d42f78257015a0aec7f18fcd0f463ebc118828d01be0ec41de83bf1f8a3df47f481670e760b6416a83cf0702203c3bf889f117a228c33342d984ae02b47e682bb1fc60efc7f4873b07623f1400686431fce001416c88119fb60d3c6e487458e8a15f43a642d984ae3f343d18faf0462001414680df1f76121496383d105b2108c96087f2801b1e8c7d78fbb1faa20447ed832511320ec40068fc49133095c0568fcd1f7620447ed87a31f5e0c9400280df1b7209d46e683d1251a3f12408cfd5015a3f347dd88111f8a226416a83cf116a22be24588ae916b1e8c7d7823101be0ef41df8f7d1fd2059c37088c1116922be00280df115e374244cc0ad1faa20447e282570576001406f8235001a36e41a6834f15ca013c94a8260801b095c05682bb1fc61e8c7d78231000a0ef41df8f7d1fd21b8430e88b50efe1fcc44c82db001a17ea45ac257015a3f3415d8fe30e76187414680df113e22f433288a38dfe132c95e481187c24afa403c8c311450b5605687a31f5e3eec11a82d48bf30c947ed8257015a0aec3d18faf1f7608d41908329064e3f9c7ba865300d60a2c1f586dd000a2734056865304ae094415d8fe31f9a08d434886170e7a37cc380874485ab0ca41938fe71eea194c035924084d7148c09340ad8f4649d47d28faf0462095c1468fcd058e18d4056826b1f8a0f4c13787eb0f021fd44088fd505aa1e8c7d78231000a037c11a929b1efa059c1c085f90dc20b6c7f480b1077e4bb47b642d58f463ebc94492e684d7095c1468fcd1f4a09ac7ed83d51f7612143d18faf046249d4056826f0fd21dfc00292e084d7095c16386350f4649d400280df046a09ac16a8fd5076236e41308353009e2b9216acfe71f761e8c93a8fcd04ae0b54002828d1f5e3e94056868d25c617de11887e90fe609c4004c00905b50b562458fba84d702b43d192751f4a3ebc118800504ae0a341358fe70d1a0b541378271250e0f3c0048f7505b61fcc3fa877f0f02201c45a929309063e2c106847b0ec21aca16ac7a31f5e3f9c3468231000a1fac3c087f5252d09ae3d192751f5e08c413592d10bee0b5495845f784ae1e8c93a8faf046209ac163800505b61a2c3688fe484d73f343d19275256902b67e687a324ea3e947d782310be617dc6df80ad079e0f4c1358fc525621fdc3c287831faa0c3c9618f6d02c605b4058800f00723df2958c7a31f5e08c40029297a5120b6a949c2570f4649d40029296815b36fc3d18faf015a4a260589288815b095c6df82491f4a191c7f385f31f9a1e8c93a8faf046200141468fbb05b6) (q (ReplayFast.packedGroup 6 0x21b645d886ca58301dc0e4523d82fa07126dfc0d1202935fe38a83ff247935de0d18d73881635be2ea817d19b71bd44594ad7875a35f43bd8d72916b161c10847d386f6077a3e4c71f0e8d0eb69608d7f0bbe0eb461f88b51b7e2e343e4859b045208843a38ad719b61c7c0f08d6f08be48dc3e988e30f8e4b342ed81f301a235da966c17d1af53f960bd81f49aeb15cc0e147c99b7e2e3461f92c11afe177c1d687c919b607842cd85e90e8e35ec2e7871f0a9a05f42c88d770ea235bc22f92370fa61f5447188d70f8e21cc44581f31fca156a3f4c07703851f266df8b8d116a30fc9608d7f0bbe0eb42cd85e90e8e1d146bd85cf0e221c7c2a687e90b2235bc6b881a303ca07d43e487cb11ae232c3df888110ee070c2bb855b099e35d2965c63504b536fe2d18dbf11691f7642087dca58f44ac89f83a721f922d66b992c11169208646588208f83232c3e052c58dfa22ca961c71d0e32185a960c3ad257f1c6c2cd8746a57b11b410885cb0edd35d633e8d74a5771d643ab8616a56f008c07646ed8aa61d5c376433b8676475295ac1e503e9373e0fa8d798d661efa6b5c1e1033e17dc10049b5a48e0712451c19f1ba11fae23a80ab8d8a1dca054c0a9002202aa3c3c6750f0d0eb61d68b8d0b4626cc1d68b8d1b9e35cc94a88a31afe1c6c3f5876d136a35e410d82250d8a336c56b8d6b025603f41b290829adb196c3a549b591461b0c6bf46cb8d921b2c30b43ad9af60eb40be8c3e875b228c6bf859b0e360eb43b689b38b7a17921d6c5d30dde16442a6855d10f6225c40c88a31afe373c6b9871b136626d435e86b7256235b420788b3075a066c0cf81a306f2336c6b7847307e14ac638087030c2d373e94a8dcf0442336a6e7cc3f1af6178494a86ef1b9d4a8e0be884b8a9a212a950c74b252f18c438652958b3617b2949c37b23cd4a4635b928f8d7a185a946c5a303b14a2e1fe83dca51311946e6c1b504211e062d18780914735ec61f8d710bb637345c681e50dde1534451527783d604241074dcd8dde35ec3bc8d7324ee373466d52778b4608642f648b38b2215344595275912e20f2935c71f1fd3167c33e874a9fcf1a4c1734fe58a1616da470c8e311c1373e0f085d50a9a08a46e7822715ae2e342c8819f0aba21d443b88d711961f543df87cb03fe070c7e6c13303e51fae3f58d7a9f8b079c3a985e1034e0dec228842b105e235c3ea82009efb12fc27c48d591ae23526e8c5e1087e079c10047eb8a9a1bbc61f85d50fd6166c6e78dcd19b608846e88b8d0b2215743f981e51ae13dd60688f6180ee3d826e8c1ab03b20f0421a4dcd987e373c2cd85d50a9a07843f9855d0b2237326e7c59b02fa37365c68dbf844e17b26dcc4e515cb21d4460c8d710a11fa60b8817d171a168c3f448bd919621da45ac7791afd1fae3f58d7f0ef235ca459c55d038a22ae43a88d70f7d1fae61f8d7103ca17542a686ef086a1c0438187eb171a228e2c8817d109715743f9c87711961f2c0fa47eb8e3626cc4da85a30f0e1d2a3f4c219035607623f1c6490ed91e1e38d866b0c2e1d643c2c6b70ed91e060d681d88eff225c3ed46b391ae1f2232bc7d311c620da32ac1ad0e4e0fc22fcc1e1247e17de0fa85f38fa6238c3e342438086090a2f8c0bb068a4a421eac0810fd2233c3ca437f8cae19542c4436d8e4e1dba056c2370cae02b2004c0051f323eec00482ef05fa0bec7d78fe51eda0c4611c8db884af013407640df85c2185a004c2571f76037c7ed8321000a3e647e682a3090a1e040044257800e095c7e242dd8176039a16cc5ef0be21aca137c7e111a220241b84241800a0b647cc40df81be03be00282dd1f31037e0038fc5000a3e6411680df1f4a0d041a7834d1f763ebc7f38f7505de1fd43fb88c30fc603ba06fc0071f8a00147cc826f01be09047d780051f3200243f587df1eea233c1a985f71fcd09be1208faf000a3e641778fba8483001c7e280051f3208e41a48fbb1fce191c94587e9119e1f7c12082fb05fa3db46dc8fe48483001c7e280051f3203be06f8009800a3e64116823f048200bc021862b1fbe49ac7f44007800a3e641168fcd1f760a8c45185f906fe1f7c46787e901de3e9418880071fb600247d7834711563dd2004c0071fb60c440778fa5114617e41bf87df119e3f340028f991f760a8c2fb87eb2541001e188832101de3e9445185f906fe1f7c46787f30fd23f340028f991f760a8c11683d5000e09bc1368faf0be60022188c0ef0bf2228c1bf8fcd000a3e647dd82a3062249d43f088d110124b32197c59f0e8d0c461888f7501de3e9445185f906fe1f7c46788b30fd23f340028f991f760a8c11d822d065e02fc7ed82eb249a1a1c7f3832d0c8e2b9413786b309060f3c3c3431181de3e9445185f906fe1f7c46787e91f9a00147cc8fbb054608ec116832b0fd6017c7d782710c8e3f9c92680bb1eda122c1b640ef914617e41bf87e111a222843ef88cf0fe63eec11d80051f3208b445e8fdb07c20c44425878501de22d41758f751f5e02cc3fa82db0efe3f9a425c8bd1fb6228c2fc837f0fbe233c3f980051f3208b41a0834f069a212c7d748b580d622d416482828bf317e47dd48bd9f9a3eec24288a3000a3e64151823b045a230419088bd1f5e0d0c7ba836d1eda36e47f2862705fa0dbc423824086db) (ReplayFast.packedGroup 6 0x17846b548b78baa4a8a421c39d1085002e11b800a91531534930489b8e2e4c3a44cc5db1fc9225e0119270848718b412148958c4a2262449c41b1f7d22461508fac911f086c92c42038bc2080a136c22f04d9210611b9240870308cc1c0438384660e0a138c22f04e10b6e11882da894f125c25344a9892e12a2255c4970955157e2a6855e848f08b4123452d8bba14b22aec54d0ab915662a68558840f178410341ff8bc207fa102c5e104091da62ef87688a67177429945318bba14c2295c5dd0a5514be2ee852e848b08b4122423f845a08fa400c841100120ce42088329037210440d4885912e22123d9c8970f651f3e44b87ce8f07230c3c1479991861e62414c8c31051211646888448f7323443dc47e191a21f82030c8bb00c1218645d88608f6322ec3d8485991962162441c8cb1191220646b888090bf235c42f483591c6220a416c8e310591e3641a878c911b20d445c488b906a22a2438c83510e1213641a884c8f4f22543d3479b912a1e6a415c8b710551eee45b87ba8f4b233c3d245fb913617ea2dbc8930b6d222644785b6910f22342db4885912216da441c8890b6d220644585b68aef22142bb485b910e15da42cc8830aed1e4e44085768a032164280478d90b61402030c79300c1003e3c6800e8f071e0c0074273845e09ca9c4c1a7040317841005387835608422d2c5e10b494e162d19348a70708a42f54629808218a23fac2310fe94a6611b92988be308e42f8527d847249f2940c63f25014a9e11d92a6a4db08dc93646eb84761baa926c2392499098611a826084bf08d412f44af893612ba0b7c55502dd096e11a825a84bb08d412e4259846a0962144c23705110a2e11b828a85c708e41714287846e0a1a142c23705090a0e11b82828963126c25844b3893612ca264c49d09910bae11c82ea85cb08e417242e984720ba2173c23905cd3e660028f98872708ec1c9439584760e521c8c23b07210e3611d838c871f08ec1c746ed8e421bb29c0c4a309bd4dfe34d86d2a6fb07fc2d9852ca6f7011c053801d03294de633e87429b9b11cc6e6537783460f7a3f1c7250fc54dd625f8588a6e70ea41d5916ca4ef49dc67c49d1905e1f524e7c71b0fd51d3620381a31165156e4e7855b096f167c4e8867d0e9a1d2c2c184f109f218f402584b69adb167c2f648758e361d2a2adc9cf0b36156a429c5db2569156e6fe8df7139e0eb44298bab02fa176c2ad84a31bf1156e03d858d0a9a156c43a88d710a21efc0e081c3080e15cc6ee84e10e3e35b243bc6fd264d218e44b886290a70eb46fb89cf1bfa176c2f6821b044a33e457581e100f237e4251854701a2214c465936e90a716342a6885310ee13942ac865b26e31bbc3a2536f8bb61f2c0fb536d8976496c26f88c19182217a9b5c1ad03b54da638d87470e961c043c353418dde1d1a978cae509b9273e4e78bab1bfe37ac0f292ef1bf94bb62cb86f520be4bb43a0505f8b2e176c97849cf8b3a4da46ff89cf13a20eb42f285bd1bf210cc2f6822515d603ac068904d20be150c9a08dfaa0bf37e46fe89d11bee1974251854720be417431984aea64f176c99353699bfe1ddc70053679b9e07029b2c21b03b14d8e2f0819f04014d862ea817d25694b2e11a92caa6bf37442ca807b24914d763e081c8a6b7232c42953598a9a05f495a925d0ab54d5e03d841926a949d606890308fb71f6c93a848ca497040c92547c58f8a137c42088568fa321043e853558baa05f40e08d7925694d4e03d8aeca6731b1c99c53518d52196c36d534f85320f7a9a6c4752479493e200924e9027230c409534b8f961f040e053498e3e1d2a9a3c75508a61f4a9a2c0d120254d0e10f85eaa6831b0c25f876d0a6e140c96a86770db54cfe25184e4a67b11cc1b6533b90ce213a99cc12324a54cde2a6855aa66b03440fb533382fa22ca998c6b310714cbe25d84e2a65b219c3d552f98bb24be2425c5d510954cae2d18746a65308d41e35327830a212a992c71b0e8d4c8e0c281f4a6270f1c98983c8a6431f5c41083dea63f20543c4c00f112a1e2298ec62f0c2d4c6e0cf81c4a6330a3c88d5317818e056a98ac075039148de2f0845f246d4c4e029825ca623178422d92368f5b1acc3d6487b912e21ea3dac8410f69219e47188669fcf01d403c8bac839708e47f341c1839615a40e0530f88ba2e32986c21b0bd14c2e2da85a903e94c263e0883aa60f15a42b383dea60b15342c781850df217542ae530381a2150c0a653018cba164c03c84bb0a8a138a927c3610886123291ec6c50ee13ede2bf85870e8d35f67db918b0526457a6bdc361238135c62c8923c987f463c15a924e900b21044024b8d84ca0f7a56bc8e9100722ec40143ef82fa07d21d6c3ef075a35f456b8227187e2e346b881e525de35ea97fc05102b54bf62ed817b1fca35e40e252f18a9a05f497852fb83ca3f9297cc0d103e50fbe61f8d7103ca0fbc2f652f78f8e07da1f7c3ad1afa16746bd92ef17190fb61f6858707dd4bd62ea817d033e22ca978c6f50ab94bbe2ed85970dea4a8a6e6c5bf1b994bb633488c6a5cf079c972c3dd25c710ac970c81f105f235c41752df8a9a128c2ac481d91c620722f4c59d0bd11b2636492d4a5bb02e401652d7897621fe471887f0aed4b5639087250c2d4b462cc85e4907f210441f52cd91d2)))) (q (q (ReplayFast.packedGroup 6 0x51ae9e18530a8c71bd42c88c271552518c62e54698eee31aaa31c7150816067c22893e50fae220c3e088210e8249dc98a83df0cb601cc1d68263058d12de2e985910b36318c25b8c5b0e3e3fa43a3874b18c21bbc32d80770946151c27244b78ba616442a6819f28c612dc62c9467830251961fe88b2a8c7166c631819f0bc225644ab936918d61c5c3a8845f18ba156c0f387d50fae1dfc440885911d613f427f84b90ed2319435485368e171b9c385546188c61242a2fc1c303920e6c215545d87fa071298ac41f2629516e40e87bca8b31b1c29d5457a5221db26dec19f1b79515602592e8a8a7127c2e654518c7e1c12a27c10303fd13362668740a89b01e40a7544b83360fc2a1ac4612869512638d8fe8a88f1b0c29b467b8cf61d12950c727287e4a849925445a7ca2ea26ded363040a079c07d8dbca887128c9075441a86e4f946de8def08d61b343b9543f8e3e4c94233874b0ede1dcc381943d8c924aea492c27d0059248e49289230e362ea49f28ba708ce50ee3b78773264a1d2c3ac8757287319243188616a86f116ca1ac0fb040950ce0f3943188aa080aa17c04f04c14f7613a82c2a7ab4a0c2ad4dff8c6e1a4430b4dfd84ea0b1a6fcd2ab094d37ae07e8deb0a5d37de341874a99f303f40a44c5f81fa07fa575c46725761dba2adc1e727b912de37e8c58837b06f42ce85ed037a317c2ad821b19f207846fc822515d603446fe84b71bee163425185d926de22f49ea8558896f06f41128aeb18be37e4068821b19f207842ce855b013e1a0427a84f91bfa12dc25093f11bfe05c42c788a8a85b128c0c288a8a8571db43b786a908725056a0a8530a46f078491b542981e2083aa13c1e1040150962648588a84703f492054218ab24e6c290541f8ba2496c9cd8558a83b0344a0dc4a32021506641a885ca82f1d4c41a541590de1f7410154138e12504637e818521c9503e3e3928310ce4f9e9f381fea81b128c82e540ba506080aa04c63d095d501e34084f8a80b02e40735403897e14daa00c4ff10694ffe02884b0a7fb03f410153fb89764c3a9fcc5a327ef19fc3a553f5822e0474016484180d62102461c4bb11854fce38d876ca7e315ec2c281da8f1b1e3400753ef8cf6185a9f6c64125d14fae1e2927f07994fa60d581dca7cf15cc29653e588a2079c9c44deb8b6607fa0dec1bd1bf92eae03382c2837b317c5d5817d037a37ac6ff41bd837a4a529f1c6b303e54f860d1840b1ae14f7e23982109b73128c2e88db9266d4f7622c9362a7b71bbc2ae53d980a212ca9ebc7c127554f5637786f51bfe4f4e33f8744a7a312ec07e93d12755496692c855ca7a34d6c27153cf830249649e6c5d303021bf42ae535da6ba4eaa32cc27b0e5219629e5c51d279321843e6537da6fa07029e3c06301454f160cf88c381fa230a9e1c86d0fb14f060788148a77f16cc28c4e01915607026eec57710aa138a0dec1bd15d62eac62f822b1bf203ac0688dfd02fa4efc25b8dff0eee377470053bf9bfa37e40de8aeb175637dc03b854709463db4801905d008e12c26eec5db25a216f46fe933d02fa1bd46ee81a3081622ca9dec6172777140c35c85369bd7417c43e87d11bd54ee62a684f909ea12e425087930cd215629dbc04701454ed6304870489cb1394572cae50ab105be0d8816ea7571f5c43588c2a4ef068c20581c8a48312ec2964dfb809612c2471c6370e9106f66fc81bd11c649045d58dfd276a37dc2a08dfb252a37fc62f905f10e64a0c9d5815f02ba01cc049938b01da066c0cf9276a76b0274340816102be13d402893b3817203b2920c21f19f2317c0f08bab033e37f49d992411bfd4ece471867f0db61b743a286370d221a9a467c1b7119d4e9e9d38872a483417c9c593ad10e601cc941924103fd4ec62cd85e4a75f15ec2f253ad8bb605f492f905ea75703c40898cf92753067c0f081fea74f4a0c0ff53a5a59a14aa9d1c4a3266e145c9cdc86110f14bc62e884a325e24cda460c4dd1182145a859c1af005906f60de8dfd273642cc94a8dff1bf21bd48a2800d2282128c6fb93a18b3217b29cfc073038505be1c2816ea73b18f4259470f8dde1a6c3af47098e1e1804384539b975605f462f4847a46a211c1bb539989fe14b29cbc5b30a594e560d7816ea7272b9426f539190fe21ca9c7c65305153f962ec817d1ae2128c7f2538d8f1217ea6bac68109e906f662f8d751bfe2eac0de821f19f2067c6fe938b8b2e05f482f92599156070a0decbab00e64e2c0df81bd24b237f296cc27507e909e613c92d8a4b3317c10f8cf903c2176c6ba8dff1756417c439887d25061f4492c538b98be2eac6ba8dff1bfa176c0be86f51166067c10f8cf8a6fb1ce42ae531780ae1904130530f89fe14aa951c3b705760fca938c5830e953f9645593369aeb49c462f8bab1bfa05f42ea859111c637e47f2809d1bee128c99b887910fa21543c88d7509bd49c66fe80731fca37e2930c5830e913f9662f8bab02fa17542c888e31fca4cdc439887d25061f4410f8cf903c2067c92cc1ff03e6490607893169fcb12842518fbf1bed37ae4298dea9f7f1a0c27a4fad8c6612ba128c251049e4ba26b5c4bf09e1238e2ad8c5e91af01a42c448d18c6e18e43a1858309e1233e0d8802c9197145c29588c990ce2172461c5dd26f922ee2d193689173) (q (ReplayFast.packedGroup 6 0x842a52c37b1a7d4e560f493949aff11440d38d7f03ce208c3bf820690334c140c28818a947198c04094a18f36229aa4fc0bb293b0114074549b89fe14baa3ecd7f28fa4f92a36c18128d9501e2cc9406a933068c0cf8d16a11b068c84650b3836642caa4bc111042552560688ffca9271bf473349b582fa16440f089b4a923128c068941ea91f163c2c98c0aa91b1ddc5b8548b8346067c616548988d2044410a48b5916a179c2be857f2579521e18f927d062d22d62df85bd08da22d4236876ea5db1c549765485813a166427c4ddd8bba12ec6ee457790aa15da999c5d503464ccaa41c1e126c552062cb807724ed35fe0d38d7ea8ff20cc42d4fe783023f9aa3ec77f104551ee081946ba8d6081a875c6fd21d550862e884a3284151e622a8bba9aff11446bf546d8ba622caa32c451136b069c4da9388a4774a743d04819903248ea466c8cd28da51948d1546d85de0bec815546585ea40c2466d15d119a4552a2ec2ef05fa46d2a22c2f723a52336178901c918b014c2b1c63f04c1134e22d844f08ba3502266c54d099a21cc43e866910fe1e4446381c709a61d022afc19f136a4d8a267c05525d113362a685630abe133c0e387bd0f2221fc46684cc899f133c26c887f118a1d02325c64d0c961622a20c5d10a3a4e6c2ae54158c760c4c13053db834607129a9c4a3266d4d262e985d71e454b8622f84611c611c4e38987151d8d12de07e84b6a59316449e6869f258b22f446c875ea11b067c6984fe78ba651927b2c4a3283d3d0618681ca903321ec40c4df197f21ddc5fb4ddb83460dec2298717268e4b841ee4d73a59220224c7c1e50bb607da25bcfed1ede04fc83540cd837a12dc066822104522ecc4c78de51ae6162c2ca85971c0a385c33e93489ae72ecc680819f1ae6385c5748d010bc22bcc39384671be21dbc3b985bd0d8a1b0c9688dc70256384470280fb08aa3d0425d85452756423439988589ae72ecc579859b0e3e3fa43a58e0b01d6381433f80d100ee151c0548f6c99ef19f47f487450b061c0c27c8cdba8aa13c24c7c2211a0208a4579898f1be12ba63bb8e18931f176c0f093e50faa1acc0fb80d11c15248e1fe92fc91f305eca2e40cd896e06f41148221019a2dd40f08a8d0baa23e45d38923176e263c3bb8bb4931f166c6fa871f0dde3fa43a58baf175a196c33f84a30a8e16341d68fe709c9248e393846717521dbc3b985bd0d521b1436192d1174a2ec45d680fb08aa12ec2a2941491f3175447c8bb50dea248a4c6c777176d248e38a858f034e17842a694450faa1f5c334888310b2156425c84a112462eb42cc84f10cb61a043a084090759248e2518bae91f3069c0f085e10baa15342cd8baf01a223e45db875108be48dc38b87d50fae1dfc44088eb09fa13fc3b48bb10d5214dc25c84bf10b216345d648f983c2248c413c7d50d6607da066c1bd044208a406684b68e9b067c2ad87d70e721f046b844239b9e070a066c1bd104e1d3447c80cd0eee340a066c59127b6263437a819f03c20f3c2c8817d0baa1bec43b898f0faa1f5c35986690f8207cc99b8d71038603340688422931f156c6f9498d8dea2bd247cc59102fa166c6fa871f0dde3fa43a5865b0cfe0eb447c8ac319fa33ec03a85471b7123e62c8817d0baa067c47d935324b11d362ef859102fa17542a6898d0b3623e4377855d10e6263c67a8ac303461c5c3a6925910fe0eb403980770972501c67d498f82fa17542c8855d10e64a0c47d923715cd26360be85d5131a336c681498d82fa17540cf898d11f651b4459498d82fa175437a94791bcd23e607588f919ea2b0c67e80d10e8a19fc33e83ad0152101c03a8f6491f305f42ea88b908be11646ed482782fa17544138cf715d237d437788f91a0a26344c78fcc91f323ec47c4cf799e605f482f887d28e233da679c1e125dd2ba670d8d030e4e119c6f987730d8a22e422a8dc8904f35cca20859b104e51ec3778ae91a0a26344c7936895d305f42ea88fb15d1209e0be85d5104e33d4a328cf2904f05f42ea819f104e4b126b9c17d0baa35cc66dccdb19e935ce6b993a715cd35ce0cf8d72a88305f42ea8de72882340aa3dc5910b361d14992867f0cfa383c6828de9075a38240cf84071fc951e622f88b8a8ef1f3c4184199883e01d40e04193833200540c95475881633d2a39c59f0cfa13c2a32c1a30dfa5192a38c7d110a5336e0d1840b19b5518e0be85d508b622e2a1ec64f05154b16a3192c51bb14f6e0f088b6a543491c9f24fcd8e4e119c3b787570b364a826fac59b0f9123ee0cf81e10b2205f42ea92590aba21cc43e92830fa23f340ff48f995ea067c0f0859102fa17542cd871f0e8e1d2c377863124b21574439887d25061f449b181ff1bea07cc21c81330ede1dcc47c88fb28794e8e2c693a29b7b1acc0fa48278b2205f42ea871b104e4f6c3a34ae995ce36f457453a7833e07849d6905f271604cc9d354419b7a37ca413c87310fa4a0c3e8885319ee376c57481e1033e07fc07e9440884701d403b8423094e2114413546f817e00b2a36cae708162bd2a31cdd907fa37a26fac8531be936f622888b8896f06f4114822116b612dc6334c5d8d8e1b6a25bcc27155212dc634946318b631743bb8c6b08ce1c9c3b787730b7a1aa436286c325a2315c6328c6108aa03ec2a284bb1b7a) (ReplayFast.packedGroup 6 0x12742a88588ab73038c072802c84a3094416455b7847608dc1f955b5a39a475c2ab90c4ab3f10fcacf55b389f213ccad8c63325d156be0318045014956b62a685d111012b964be897f0059258e4b189610059021e2c985d709461bd4042cae509b900060428001010d56ae3639402ab53079ca0b52d988e21c9c0d692d8ab4f0f341e286e707295696220843b194117262f3857b0afe14e42e4820ea6a717449a9559f88761104699551f846e547aa7ec29b29f951b637e946ca66b176499a53cf8b224f3a47cc1a311f14c562cb93149b7316346dc52f18b1a4bc2468c62f11a154be2cb959eaa37111ca8d54f388c254baa22c42f092143ae1d490eaa86f0bbca225277834e50da280c59724ed126624c8500a9d301bca79548f817653a2a44c597291d4f7e10e9488a79b06d49ef42438b224f32116c22d0485225601e8894916b088445a48c587862312a5ac53d0a76131ca5a55a38e4a1c8495d92910ee1232e27f88caab430f341e286e70e09567e38a840b0e8156762a8849d0b461c6c2c449e7887a10ec4f3559ba3ea40f428a91eeab3347d491283a722fd565e21784948eb71c6c8d445cd8eb61732acac58d0b2629f27cdd0b921b20e648604f919f223e6a27bc4f724c5564e33f82c6ab2305f47ff53d5a7aa21caac7c54711c55636a768318a003034480055858e4e56129fec45927f9562e24d849d0136168427954438a82510aa23c49f093a511aa39c49b093a51caac4c1e5116d561e2d18551093a1c7cac2c1ad0b114a360d5928cab0706d41fa558184920b22abfc59f1bed55f60c285d50bf155ee2d19324aaf328f42518a4894bb29c452e84a31509043608685050a7155de35988d526161d7aabac6a90cb61b52ab9c0cf01a233f29f7c67327dd22de2c888b6a877166c38d943aaae355c46e280fb15e155c608180fd15c553fe05f869529fd55be028956d8c724ba2ab5c6c10d76185aab4c3f308f5559e6d186f51b4155960088013025d558e78586b11e053d0605d8f40a9f7017ca7d4891845e2242ab0c01701d9536602794d8aabf02ec171555da5621d22aadc6352ab3013c12e55578c9e0a12aaac1e726c5554e31a82bf2aa3012412e553d857a54f23dcc7b90f2d553e040879b0fc955361e18746aa9751841445549880e26d2aa3c64f05115516033806306ad249616f8924aa87079497755419a92128c6a15517aa2e3532a9fc4591d3954f6327953b80ce0a22345c68b05b554e601d824682df06340b75537a5d213c2a9ac64f0ca61b6aa99c4611da554c672180fd15f554be226845f1c5954b672487771c8d54ae02380a4aa3f193ca8f552980ce0a1aa93c067050554963278286aa47016c0405521a48a1da291dc44d088e110469340d7a476035aa8fc2870042185aa8ec4591b49546e22f84531a6954663bc8c54aa170174a85551788a23b4aa8ac653050d544e2258449087a3502a88c05d04e5190e3218662aa1f04c4074550d889a3662a85c64704e1542605f924caa0f1d2c3a3866b256154163cc880aaa07198c917c88b0fdd477e0318126a37b194c94c51bb80d604ba8d4c5a30e9543ae1d2918086630cc48ee91a90672477a1edc18521d50cc6198922f065246ea198c325066246f21ecc3db0aea0f62955c59f0b46029a06cc03d094e4aac06c5501807648d2a7ec05f29f953fe1a582e6a9fb1914a7dc32b06e24b6c1384ddb87fa376aa4bc469292d53e63a984510bb607849c487d50d6620bc46a81f7085a0be43af54f794c6298401654f58b3a089c0ec5497843a525aa79c5870eda1dbc329834f07d20a2aa61c04502a6530aa78c6bf098a14da67cc54319f150862ae925d25f1238e2c6942082d718bc47140bd82d602f401654efa062457418091d2a9db0b9417580bb063d53ae025863309da12caa74c307009e03b2a52c41507fe105c5c94f9ba94a45cc8a8829d1f355296a52829105523e9aa52cfcf052646627c9c017004a039a7c8cf93054e0a6c1598f909f273e4c15682951f393e4ea528f92a9cf02ec408c81101d1539600a80e8a9c745f482782fb23a153861e6816d0729206ea70881b20560bdc80e481b85f2206aa70d05122fe0bd48da54df8026008c0c854dd802200740c854db804e006407654d98c760972a6bc73d2079535639e91aa82a303440a854d38c7e096aa68d4d101aa033c59443af8df20ebaa68cab101a6329aa67d17b209a0bec8e754cd81aa033c58e481b860245521d7d305030a21f440d83aea9971a5417254a58542451a8f2cc8f195a0dec64f516b9a46529469851678046065a85cd16723ca45ac1d490b8a3cb0e9c1d290d0a2cf479486583ab22cd532602681969083005c00c92d48b57176406a81f883f7194c42041f183e216ac0fd54c78d023df22d7c5af10b1047e08f81190059531602894c3817203a2a60c0bb01d152fe16691b4a97b1f6443687d70bc203f425d88590b5e14b29f1d3e30fa952ee37386370e0d52e600880e8a96f03442a38148a96b141401653a58a7a14ec2c285c9042d49be88e83230859084e35884bb09fe4e943b441b3a94e085410981b324dd52ce96a87728127024c045802ca82b013ca0a54b18db61a9494854af817204a2364c76f0d921dc23f3c88b0fcd52b634086da89ef15fc2c284f6a95702746ba54a993a210aaa53c1e9035e))) (q (ReplayFast.packedGroup 6 0x5c2e0be855ea8a351441e4561187da18243919610ae1305f445c570783ce10fc10155d183361614ae84a17942e5c160d6871f2b6d5c0e39396cf8d9a11c43b94ec39e2a3b0c33e93849dcf3b9c22c843f1e093b9e766844d1dcd567e43392832d9d51361b5944c9bd703f49418867272e10e43b986a91bd548eeacf923a8b93087c2e448d18b3e234291ec46b24794d4e2c69352ab5f054cad7560f8d32583a266c595099950862ea942099ef167c67b55778bb655daa5ec5452979084e2a082129247068c49148c38a8a230a272c58d09c93f962c88fe4a85b1634a164aeb8e4e2baa92cc59124b14db62a0936cae031c6cb1053dd877237f6373870c84f3118c9ee8dfd04f2012405152718af649c2b7fc6fd1dd15bf607e80fb1cb15bee222844d1d8d5a8e07e96a30a5d5be6224836501f60cfab7bc6c527e55bd618e960b062d407617f901cade71c743a54da795be01dc6d3427784ee0b1ab78c6370e193fe67fc813f21115b8608196e09137101c44d56ed80ea5bb2b77c67d09e95bb620381c88bf71bc437d85faadd70084013849d024a14e2b74c6750e894e5e433928301fa08141018573272d5b9e0cf8204acbb59745e883ff17c15b960ac84f4adc716141fa56db8cee5b6a16ec04f05b95b862248204adbf115474e56dd86c6053ab6dc66d0c2d514e2a89452a8a351441e255cb8476572ab6cc2bf0db95b5e3dd884886d30da41b583acadab1a0427856d381e25162b68c84511415b3e07e8deb9bd615cc298543183ce50c2b66c07326d55b2e39384670ee55b2627f93e781fa4f9ab63c65b2a5d50c607d9430ad8b131429e56c388b607849c45245a48a081ab60c6ed25215afe0be855cad7b031c0b056bb9d9e1144756450b8a1656b2ad1d5a30edd5ae6b5c8b97082a2f42b5cc417083e361ab5bc16d00a6065a715c4451c555ad62bd8538a5b7190425952a3858e4a8c160426d86e24b6c13656b3911a1fbaa86c43f2a191076208841b083a2e42b58c1a7088a0812b57c23b046e0fdaacfc44d2b3d542e14c950aad5b4a0c6e856ab9922060466b56a9822a1b1c29e48258d023122210c82508415a9e25d854109bd4c860358288971b069c22d8b8ca623069c22d931104ca4c82b52c04d03215a8e43787dd03fd5a862de969f8ede1db43628476ad3b160c2be963b8d0258eab4dcf4f110d5a6622a8e48ad2f13fcad4569588ce124ab49c19f249207fa128c09d0d020944a55569193a210b2998d33103ed5a3e06884a311515a360f088a8ad1700d412256898bb203540fb5285a50a053ab28d65104055a1e1b2814e9c5711247154885910a20c29fec1e727f95a160788202ad07033c0fb568199821504667567f80d60492b1cc4a32c724feab3ec8af0d8616ec2de85370b061db29fdc54127f559ee13a872708e20fd2b3cc103214d595e3629656a817502c41b5677833e51b2a07c0fd09fe503c0fb567598820dac555567382f642dab38c0d127964cd2b37c405082210745e6553f88be54fab1cd6392cd159b62519668acd71ed443e566189fe5982b34c58f0ba21562a63c09f298d0b7618382dcaccf18e42575665820650aab31c54324b515be07e84ff0bae17840f3843f0ea6080cb2587d50ade2202b30c5430a59508e2a384ff284516062c0876cacbf166425f84f28f4712743d156298dee58a2b2ec4170816398ab2dc4b9280d336e25f859919b63df2b2cc6390c5e13c2b2bc72708e21dd2b2ac72708e202aab29c27505815946942814ca73f05c49cf48af8d8622bc2f2564b8bc2592ab27cef724a23c12b26c7270ed9592e27f80fd0a86570c0ff856b2c9322043ea56478ea21d4c76956458d8a0d5ab21c4ff2b59590613a95bcac7f0f3431b95a0ac7b0b2c18b563b813a13e2b1cc86d10f122264368888ac6f13fc43388350ad64c3ab1ac07b039158ce352863f063558c602795eeac5f45b48f0839f21a558b614584c50ca614fab15c37f05111736309860f093e1732b14c6f51d31589e0d683f4ac4b0d04161562380c60492b10c46b0155587e5cf8079153d4fb602b93ecac3b1a4c175561b896212bc25a804b0c660b22443c859110d5866029825eac2f09241e654e1a9c20f1ab0ac16d0725584e2fe872a85070a0c142806f06fd5846143806f07e1583e06182ea8b4f1a4c1744521846a08e418b451b8a36169c290560d84920c5ab05c63b04bd582607e852cac0f018c05056059842128c607560388ce0db27c6cf8d226158062ff860d0e093e3685a81bf1f1957fe1f683f503620e4aafec63d00a24ba2afdc19f18bd57e63938772ab531784ad455f78d6203fca4d44c3898613e2afac69305c957ce31d8260abe322f444355ef8c7e097aaf6c6370e0957ae3eb87c126294a869509314abd31b1caf3c1150a7557962a384bb2b85578e31e84f0abc318e431986d4abbf196c9bf55dd80924f1a5d5cbab0591576e22a9554abab09d4aea55d988ce1242957c57d255d2eae5d580a2924b0d6c4928358abaf01cc9e055d58d8e0d6aae9c69f01a61472ae8c1ff01e214fa267c639099d573e3688f90ab9b18fc38355cb846a0f12ae4c0fb0405571e166842cab3f111421f8ea4a47748ecacf8d40ab8b004400981249efb16647be55c389fe03f40ff93c30a5957063378679257556fe37b86f51cf956f612482c0ab77) (q (ReplayFast.packedGroup 6 0x500a59bc1e110ee2c4c595c5692d5a1f1a589c5d526452c062d1871b0356086c2f485b90b7a16fc2c493f30ca2083a568c21b0dfd12a6019861d09b2155c25496d10cc92aee19686b48e6b164c2a2935b0f824cbc39a92c090b712ec2cb8ddd10b61cf43c892c0953f1c7c1f8475b8d3e414213cc657166e09e43ad842f092a2c045a98b2b0cae2cdc1108ad108b2089c54f95550faa235441786b3157607943aa82790eb610bc2ed898f10a6077c21680c702e22c4a58fc1e5131e10b4063963c9603195c59b82790eb610bc59588b515a22c042de9603163e11445a68495044e2d1a5a6c657166e09e4a22875a9603195c59b82790eb610bc5a68b0116a311ac2484b4d8cae2cdc3ad8279288a195c59b88b515a22cac22a9741168f2a7c32b8b3708ce2c7c5958753116a2b440f382790eb610bc9f28abb0faa176c45c86b3105e23540b8898f085a10ac0638b1385960de4579c31d0e1e0f2256fc6ef0ebd244625d947a8eb71d6c55d490f88aa576c4e897628eb72bcc5a380d50d3e03ac2ed8b2b0cae2cdc3ad8b510eee2d4c45a8ad103ce1d4cb4487c70fa24a0c46f93e50ebe2c7c39c873708ce57e482286d1208d1d6e57982791656195c59b8911121e166c55d929504422b443ad8b53257e50fc37794f9163d1d6e32b8b37252a089c54f822115a22cac55d81e515e6156cbaf87d484f3195c59b875b169a49acb3c846304f21c7c0d685a326564fe41fa83f1254e0eec13e8015014a076a13ccabb0cae2cdc9358b13153e064c0bd827915be369c05484131eed09e6935871f0cfe09e2b3cc75b169a195c59b976b15a21194b3c576b96022d343ad871f16262cac22a976b153e06b42d1932b23524fe433586750e1a1b9c1f9828700220074033819703b55dae55d97658bb65c7ab3cc71f1bea166c3a5867f0cea1c343739610969b1d6c5898b2b0cae2cdc5a8976515a21c2437b877716a6119cafc96550d862c045a6812b08aa59e2bb4d6032ecf16f4ba057658cae2cdc45a877716a51d6ebb2875b15a2195c59b82190dfd1d6e58f8b2b08a2069c0f397651626195c59b8abb28fa08045a887d50eb620bc9a38b52aecb2c7c5898b2b2eca3f145685765963e2a7c5898b2b1576195c59b8ddb116a2d4abb1c1e52b8d4a7e3a995c683bf1d4c0ef46578cae2b442f08b2b03ce1d4c3bc877b16a62d4494f86a90d8a1b0c5a38b01169a175c08184ff2e0e5d863ea87d9110221b42b58532a7df09249f782c2ae2b1784435886f10b21f74b8a46578cae1dec5a840bd8436167405e9712aaf7086c2ce8dcd0bcd195e32b877916a5557603882868caf24444878657167f11cca1d46578b362444487865726d22c4a32bc71b16562aec0f28b1f0fd62c0421d875307f255ec32b87c706c2226456f970f153d195e38d859b0cae26cc3b74657963e1c6c2cd8911121e10e42468b2b106e1d4c433929f0d861af435b86a9168e2d349fd957b167e2c4c33e955c840b110c2468657040955ee41687d315754a7e487891115d646462cd887495d71e1c3ab93f2817b02f4108475b8b462444487875b2af618c48c88b1f287e2bac304870ca3230f3c3ad957b0c622cac2d18911121e1c6c45d970f0f0e5c043358b132e362b7c94f86e723222c020b2c3530db5040621f84ff0bb207842f088350b6e22043e387dd106621a40fb92b52e0e374421693fb0072032c0b281010fea1e243fc575f968e1accb44575d8b361c6c3a1575b8c5e1d12bacc3430c9e4a62b0fd61f1b4f369c03d8075167d587eb0f8c0aaeaf143c26b84a68dff16742f642d78aae1e2c16b86fe884f44cc213910caeab193c94fc0ad051201bc2c44247a53e091aba9c77b15795d4600d8013014947ae184955287570eac85e9181074645a21d5c3ab219a0e8487243ab87560e7c8f5574f826e402aba6c01b00260282ba5d74b007e010c86e574ba17a01048bc551187a65442ba4c29104895316a6294c309e55d1e2e58216a74b11d4366812327495d1622688b8a7b7100c9ed42058206069c1025743844a17a2960c595258120a636386d883d307a4107449990521262ba0c2270bd138067009352adaf06047008242ad93219c94181e12d9112ae187955a83130624b6b84aa830f059c0c3573f803a008c09456f5802602fcb7a573d817e0baab9dc2c90586019c1455511a5e61edca8885f507014af6b05831d04b1077610c81ab0e364af205ec1dd03b2018c02380bcae730124b9bc63504bd5cd605f82e2ae671b9c1c7561983ce069c228820687870f0cb0c5731a60a0614b97c87d0fa207c2a77c0630146407600981288ae753bc80e44e38ad215cc27153d5843e4e823a6c5910baa1d349ea96beae5b47ac8c0839923f146461fd826506f64642b95d1f507a647a2b84c5d32e115ca6207946cae4f099419f57258a6e14ec2638124a2e702bc06d427180be0cac138515ba2b645cc14d9148a17742ec1d19174a9df5c94a7782fb20a15c9618082fd206140768bf901d29dd5c8e1bf9424acdf120cb3792388d2f1a5c1725721aad61b52b8fc17b11715c7627f854301fe14bc9969302ac0b581460b571b8aa61c32b8cc4792e255c5e38a84091719172608985c9043e16ec2df85390b0a083ab8ac5b1040d5c4e0d5821b04295c463549638ae1f1c6c9fc570d8ef206f234cc69905cd) (ReplayFast.packedGroup 6 0x13de17690f9201641ac02494048957189433142d784b20bcc88e40418082189431482d7101e17d4453865e84b71cec3128037056a5b4434f84a684b3442c27d910f0c4a12ac26597a721ee1a6c176878b108a445c886861b04b2096c02980490c6a42ac7c084f722260ea415a81bf1721211617697a30c7e186c12e804f20111e2e88697a721ee13ec88786250956132c30d828d0d360bb4bca9793009e5e5c88b942f0c6a444c39d866711422114314884d215518a6020878a8c3718a41de8041215513ee25584cb2f4e43dc176864100ae4a94130828d072e442c5cc8f812aa60ae488991010c361914331910d113e5e5c1d892f30f6e445c88486e109f52e6688597a721ee015c1768b99222e5e5c8864b99af4e43dc02b82ed0c824a9414684ab09961a6c5cc910105765e5488997930e764434333929b114e42ac3cd8033037e5e925ccd7a721ee015c176864104c20e5c952828d0956132c02e8b99215600cc0df80830f2a41a488483b1221941a60b3951097335e9c87b82ed0c824a6c8864629877a0efc85591170c521e2a421c05d0c8a0a841394629877e445c2ab83b12212210c88544aba0d23e04bd390f70d360bb4bca91072f26013c886862909564a9412c9113221e0ef426c82b32156442c0ea81bf173118a617697a721ee1a6cbca9793009e443431497a9877a21360cb802304ad18a6bd390f720d23e048558629096a443a314c033051a0bb4bd390f70d365e54bc9804f221a5e5c88b86230aae18a4426879d221606fc42197a5221213641d891130c6a50ba314c2ed2f4e43dc34d97952f26013c8869797222e1a7c3145069af4e43dc34d82ed0092554c889861b2f2a441cbc9910d2f2e445cbd4828d0572440488586450e76198444f92f304e241a4a02c15328095ea617680492f2e445caa99113254a0964887839707620ef488490ab22161b84020873b05ae135488857a785fa0bdc88357a58106000402d8131280a41a2bd1c2ed0c7e50bcbca9792a013402480757a18a22050459e522f8c1a1c32332d22f0cc95e66bcc80d301aa2a1abccca9b019e2da2802d005019e034c6655009a2760be488650059692035455e484990924024177900490930bec17890f68f770bc4886418b85da18ec3534039af3a5e64883900b05ea43e49f682ed223a0bd487c863b253642b401c86a72f42449c88f855704f2033c069862910921eec0c58e8d0752446a0c5c3970762062c0b39118af4318341df870cada35b44333579f8c1a1a9abcec2ed01d55e6e26580a2af330bb4bca80eb2f255e5e1df8562af2b5e5417f82f9220d5e5688a82f122495e4e805901505e64022984d30909195e462cc9255280537de2cf871f1bed5e3e88190f905263e0abc1d78326a55e369e685cb26795e2e2ea817d087e22e2b5ed6bd24b55e26069869f0a355e1e23584929b93069c38b845f1b915e1625d85450a61574e27f95d2a66f05f499b578390e6219c9fd5781845249cabbfc5d52d7d4d2e0bd934b03e150860be8591284133e606896c90f5633e2bbec04501465dee00d80e883e717540be81f2aef3166cbbbc2210bd95dd63588768aee717640689662aee301dc9aa576fa506509abb6c2250dfd5dae26584a30a8e404c9ff91409ecb164c37a8f64aebf03ecb93c46104055b3603988bead5b16e42c4540f83c203442a1940ead175b243e35679a86217cc4c755c9889257223d9c7b3107927464e8929eac7b13fcad48872ab7f18cc3a1547b8b0613caa2ec4570d621d543b451c38b3e13e28b7d16f232a0a3c8e140bd835602f21e1c63f07850fb611d823707d9511657586d28eeb11d409187750b8e172c29f8585042d16be3ec886d0fae178425d81030b5e14caa1fc71f0b464e143a386311bf9498e04f9262a86f0d8cb935275ab3a29428a9c41902fa01ec7004fbf887202ac6784fb1888a10fc7514e2badfe39d26ddcdc31b75372e228961903ce52a26e4d4bd040d371e37e8f229b8b348c6e1c6f70dfa3592684c5d72ba533c66788dc31a4e10f46844dc38876110c685407f909a1e7403f4dbb8dea3482678c43f1c552e965d290f898af0be48a94ba5a20e0bd48054ae39f621bd413c49c7ab7e3c1c37e8e7e8c5718acb4549c5846e08e41ab49b59c6e34342288e2c86d305c4b6641c5838a2e944da8dcb1b8a089c0de8c57044a2b8c4e389c50ef6372445d970f086e370c075836924e926d66e282272e19071662b943f1b92166c6e281c5043e33c40f089b51b761c7c3a386ef1f7d26d6a1b81bd1b8a071410f8cf1080611144da8dc69b83173c2f241c5a86e50fc6e481bb1b8a08ac0e281a31b8236ea7dfc8b71b8d37060de859b0bca16f499e87791b9507165719437037a50fc6e4859b0bca371c2e7859102fa370c06881f10f961f0445e81c503864d4c99b841900e637042508fbf075950de0dd94371b8950fe0dd8dc526e650de24180cca6e71dec0de4dc5a6e6371c6e193a11b821ddc6e586f52cda21cc43385eb0b7a17b42be876d0d521b0c9fd8dc4a6e74a546e453238d2e532c3b65155a2aa5174a1b91a2a2ab45748bf82f322a9492603a8591249255520f5c1eb041d488600a839496a71cf45a95045a1a64dcc8fc4ddda3f20e8c8694da79b4e0e741d391689b4f45b41d091e096a71ce49104b4d8a8e128c2724b478d72))))) (q (q (q (ReplayFast.packedGroup 6 0x40c5d68ba92c3212ec3eb88590a9a2eca573c48318b21cfc39c873d174e377c6f18ae7270637842e780851bc9402606688af915e16f42f6857d0ed938566f1840b176137b62eb80849bb313fc2ee8103034e37647028ded0bae15343a98e1183ce37a6b2496189bb312ecb8a93fa9bab069ca354bb7844e03324edc9db13c7089c37f49db916a2edc36186a909061d841d68c5913b60334249843908ce278c4eb49db97661d841d68e170906316445a86c30ec20eb439e873f08162b9cb0185bd13b52b9e4eb8ddf1bc62b9c0cf80771ba715149e84bb78d5222d43b083ad04524e84249843908ce17b4361859d13ae278c70b8bb3081637924f1c9e3176a2eb45d78bb113cb1bd4b1c49e3ae1231a42058c5a93bf1bbc47d49db819a17aa4ebcd0328ea2dd24e4c237046a0b0a4accbb119fe5c2470843ef8baa0fba4abc5d901a2078441385a4886f10e4b8443ad886e272495f859b0e361d2c318895912ae19f4254867f0f0e4da46318c6118ca0eb4a6985530a82374a4e9c01f004a049c4e249c9886e31aa460c20d025510de4609197037a166c70789d713b221d49b48aeb0cfe10dc6ea86c52a0523068cb859b0bb227244e98e1511821bbc4ed874b0b061c4438f8e1913be38244f0c4f1238618f4a2a49df8a9a37a42ee85d90a8212ec2c684a3283e1564068887315ee21fc8839295043e068c80449db8bb2465c4e489d31c2a2304377865b0cfa38240428e18918313fc3a2865b0cfa382470c85410976163425180850eba23024e9c59b232e27248b089e313ca274c3a287470cea27524e9d197139238644e58e090946166c8b081bd13c62794377940913a627543a5865b0cfe0eb48a98bb7220e2e6457b49d58b061c649de49d3a32e06f42cd86750e061d2c21b8dd90e3e47bc1fc8de89397166c33e87451ad618f466d49c98952166c38d874b257e276c4ea944913a615044e4870113c2277c3c349c98b361c6c3a5867f075a4afc31881bd086e5c6ca6989cb1ba6009400b8611139203b49ce94e89397183c24d89cb29b653a6353840d2b35374e8b0871b2576453ca748305860a5c8a4eac9db257e166c38d874b0cb61bbc2ec80850cfa274e2cd871b0e9606f44ea89d326d22bac33f86c5086e374ca81c3ad038a35ee2068d7a810b16342518541097602124edc59b0e361d2c95f81bd13b627749b48aeb0cfe3fa43628437075a380c0e294091c22128c1b091cca8a7100c999544382fa01dc9a9966b02a1502e0689678a80b078445b51978906465c8e3c2272529465e0669294a31b06ac68251718e324caa88cc5d32231458638e866b0e95453e8a791c7232e0a3c8b8514fa31a458414b914ea31b0a44151918ca6131c7438c8dff8dba37fc36d52fd9af2070a44dc1a3113518a61fe8628a5cf3ecc7cf828f1f294b962348492a5c70e4c1f852db817248ca969c4592e3d206637c83ff10314b3e20181a325674d846bc8d70a5371a6c36e5293804200ac0dc95baa50f4c2496051238d7a1b6a88fd199054e461a88cc58d0ab9445e38d8aeb2351444e22d9764a21f4624841833523454426251936c8abf079c2af405580aa12c2883c225252944060c08e0098b303349d0466583c21644b85462988be1c5c0d187550c510b5e33282d718b142b60d196ec913b22743fa43d9a5c60f62411c8230efe5862855c027005607b4a29500b83c221da804cba7034e2dd27c0c07b02fa36e26ebc6310e0a319e3048684973301e44534b918ef631a25a6c0d1104d229e2e88b4c914b01d49b3466582f61992450d40b0919227e3bb8e14909b01d441548458eee2bda415c1e72d250966bb6877b176a09646f947a98ef6384a3c5c7790ef6386a39dc77b1a051b862ec940e8ccb05f46eb465f82f6436a319c43b252518a61bd92e68c4707840cf92fc8c37596436e44fb83c2157a27bc6b12f0512ae2b392e4895322bc36183b18b7a4fca16bc18102f6319a12dc4cb2cce510a12cce172f1631a20b3d725025500e6bd3825905e600e487c40838c664f6201cc03904b20bcc88f82d704b20bcc176864100ae4a9494d82612f2e0a341cb83b12236449c85691192242059c89182bf05763e0c88181bf006641a402e87950106132c96d416782ce1b84311828d0e76096c7c182b9220619141e9866107024acc450425b8e76136c0df8667114a20ac9698424831306fc019808280ff191c29481070d6a22343d4403984b20bccbd3803921f1010602d80370c4a135cbab813b00fd00e601c825905e6448c02082d704b20be4179869b2f260bb431a929b006e1894027942f2f2e0e5c1d8911b215a449c88c81bf0aae059c34f8188808300e412c82f300823e0c176955322450106bd3825905e643e201cc03909aa0964179912080730b5c12c82f905e65e9c176803921f2402c02792cf2f2e0e5c1de9127215a446c39d804080730b5c12c97a7007200bc01b828d0c4a0be417982ed21f23e0cbcb82b909ee449c881911b0e761914332928680730b5c12c82f905e65e9c17680390c8a43e48059103009e0ae4bcb911b1f06096c8934039851a0b5c12c82f905e65e9c176803921f2402c27b804f1f065e5c88d91270e7612a4bd490ac80730a3427d8259250e12ac453879b051a096417997a721f2440c01c82b90262548c7c144ab851a12aa27dc6252a05) (ReplayFast.packedGroup 6 0x874232846908da172462d8cf503464a549d08e611cb217b47268e530bbe1c5c72e858b16e933d694a8e3298b717245da821d08ca11a42368c5b0eee38d262dc59703461c549d087771cb6397c7278e550bba2dd62a084bb0a9a1744251879310fe217c4278b74976b11b4234976d179608743bb929517912ece994931297631ddc71d4baf8eee31fa5d6c7771cbd08be11786470f1d2b0e25d84a300f62b0a5d3cf970532452a5c8c2c1287a0b2257ac67f0db92bc643693fa95df52f49f24ae980ee22ba573c2912391263638f8530913f004c1304845a7da0b123c5c1a306f64a2a298c59b27ed10de2a18cf884b3217428e41c5809a4adc0c84085838a096439680850f1606f45778e0918b2089c9d041c584b21cb404281c5086e06ec3c580cc886f071412c872d010a1e2c57882270379071629881c5086e132c5788ae915ea075409880d101d640420e2c4370a62096439680850f1606f40e2889f131a21142e4849308721ddc70c97091a09263609880eb0a8e4d12298c259010a51a226fc0770b26067c9e8873d1751071625d82590b260214574898d1722151403b84df109e2144941886710be4f1457381bd174e2eb497281c501fe14c429686b109fe383a5d6cc272ee633f25d3c259010a08843bb8d049723021412c872d0f1609642c98ae9010a2bbc6358af71c3217544c6933710f2218442a81bb019a10dc2a08b75ad4e01ccb5e4aed8bb213fc25d817d2f064bc49d186a92bbd263612c808515da263457ac2590eee0214bb68af695db10dc57482590b260214576817115e216745778c6b0bb20344bb9936d10ba01cc43381db28464632578c259010a2632576c545086e2ba425d82590b2602145778c6b15da3862577c77704b12bb697880d10e6e507a574c259010a2ba4251843695cf096439680850f1510de12c80850eee383a1d6c17d0baa164c1d6932f0e7a1cdc0e088ab2d7d0eb642888570cd21e449be4259810a09641d6843704421e2c0de4ac38baa16549c9933689ef3db46fd905c886f09645688259075a02143c581bd04b20eb45da8e17010a386c62c92e51c0e38340e2843715ea17246348e1302fa13da21bc259075a385c6f98c6904b20eb40f28436951b087c94a43ad875a1de4bbc81bc93c31d4439fc71708ba084a12cc73f04b1275e2c6895981fa3722461d4bd10b216c462f48af881e44023b1c5d903c2177c27f85432b86317cb51856b0faa1d8c44047e983c25a2c97c47a98b3619f47f487450b06278239fd1972e1a0eb239dc71f27ed096668182591c2d1cc62ca87e884b302143c58c69037a096457a81e1086e278c5da4437837616440be8c591c0e5a3c7064259810a386cbb68c69176a09640de80cd086e124a12cc5d502fa5d12042c761075a02140de82590d8a071439f87312eda275c4ac8c691c2e1ea439d84492e111ea63b083ad010a06f439f873112b231a4bb689d71c2e05f412c86a92cfa1ea49ea8e072f0622ba39fc085037a1d841d682590d8a07141b2967d0f5203fc35488af0a86526c43787b526062e4212cc761075a230c96885eb0bca15f42ce877304b2256439f8e0684b3230c3b083ad010a06f49a182590e75276e23995f893af02140de8761075a1dec5da48c38b7a1db43b8857d118525660429372918722bc21c8761075a02140de967d0f5217b446180eb0e62150c04281bd0ef622bc0428761075a31a406884332099230e04281bd0ec20eb4bb6821f0e761dec6348e172e122ed2457c085037a1d841d6877b1c191cfe3b083ad010a06f4b3e87a904561cc423a820d0a8a071421980ff212d1cc604281bd0ec20eb43bd8af4810b1cc404286c313b6089c457473193ae120c3988229044e3164576473191861cfc45a93a11c0a33ec37a85ed18c24bd42ce8bac810b25644eb88c3116a02145618229270617b467e85bd0afa34043b686f52e2102164f18959090603342f084bb1186164c4eb8ae7151a09e4577819f0a9a174437a80852cda1cc49c84ae79186164c265873f270617b424997870b7a15f421c8467038a1db408186a915e22b9c62d8c630e2a3762578cbaf13ca2eca573c1e10976067c332946b0a82382a4acc9d7116a2bc411485ed092631942ce843912b1275e461873f116a04c44f189db15ce164c5ba86c5038a04ac5d3957113ae2ec403b969303c231924ebc13113c6276c5ba86c5116a1cfc57381c50256275c5d3ccff0a8a03fc8474b7593c6276c57388c3116a5b2c5d38cff19ea2dd42ee84bb0e2a068c2c98d0119fa153437a8bb790fe21ccb364ba7ad96278c4ed8ae70e7e2e9c4ebc0fd13c6276c098873f116a120c4eb4ba981fa151425d819f27ae4b025d3cbb11bc637bc0cf93e5248e4b024edc48313b52b9e45a848313c6316467d81310e7e380c07e89d7819a41b4bc3812a9187278c3b083ad13ae2bd445a8d030e7e120c62c8bb51c0e067c96087bd2506219c4618e1313b71b0c80449d7916a1d841d68d030e7e08a49d085ed1c1a381c634859d1c2e275c5da41d580aa37ec0ea49d7833e3f9239fc48313b61cfc5db88b50ec20eb46818df303ce1d4c2f096cb1bce22bcbc38e171c1a4d2470981c50a9a13fc0818de88e7f120c39f81c508d62edc249473f93b6278c39f87332d9622d42418761075a31644eb85e120122b9c70a81a70816)) (q (ReplayFast.packedGroup 6 0x27760f395fa93b305f4542498b87fa0dec86543a193ba42e41ce83a1217524a647085758aea1da22d2cde122be455c178901e83db16940ee81ed1252262c883890493170064013898b132e06ac10d896f24ea07943aa8a551479262eac38a1901fa58643ec886d0faa079c3a98a3d09fe150c2eb89e69253278c0f6c5a503ba07b44c589292ef226aa494c1dd03da16944c589d9125200640158191004e4a54110822912a203a447b817d0a860344801492989fe166c2ee89471236247c0f288b5044237a43a9894d126256b438b88e528ba4b9449449d994c624fc0ee81ed0b4a262c52f8019005606442c8859b0032009c4cf8977121603a41108de903ca05f47fe8a1d1246033c50289d9085e42ba4c5c997147a29242a6893712de05f42ea81e50bba13fc546890525f2505c3e341ed8b4a07740f6898a9af313fc0f385dd0ba256b44df87d50ab6245a511c4ff03ce17744a388f1129a56b43ea93fc83db288c52f81ed128e23c448d85cd8ba6503a0f6ca5f0056009c0fe81ed09fe079c2a88d790ea617342e79473137e241c13c8a798a8229e26bcc1fd0b3626cc5174a5f84524a52517c59b0e36580c9494a238bba079c27f893714461f542ad93632bb6294421c89ef0e3602aa511c7532b5a29224dfc19f2c95262e2d281dd1316079c00c802b004e008449f819f18be25dc3ea94f70bb605f46de498ba52a28f4114890a8b4b166c5178a23131607742d289bf25261c6c3bc894c937f079c21f890d03361de44a694732caa24fc49d892909fe12ec2a081030a5a4f0c10345a5945e288c0ee95870b4a441c50e856f11fd16965178a2303ba16940d381e728e6297c52980fd18be15143bc87d914e21ec4b87944d137d16963a981e70bba13fc6bc95ad0faa16926bcc56f220e09e253cc5d70a9a128c2c695a914ef217443985170eba1562520c40106d61232517c98b03ba28bc50d8a4114eb1de44c34a419436086c3bc8a4094bf441c4854a558262177427f85d9266a034407487c71e7220d2520c49b0032009c5469473122e29c40748a5d01a24042517ca8d28e6246c478893f1276251c0f2933509461f344309772944707744c5891f28e6441c4cf899b11ee25442ec80d103ca07dc3e688612ee6128c4d54a1b835656724c5c1dd1436262a50fc37b2199286e2cd8de9151a51cc4b18a1f14b24b3c50d4a1f9446068c2018a1e9447288c47f8baf1439287e0f280190056009c01092b304f253dc503d3351af24b024b1c0190056009c010896315ca23d44bb897313e3068c2018591258201dc25187c313872154b53498b83761de44e189b10e36166c10c9293033626344c5841912a24acc4d549c383ba1de44e149e78bba22042b596089387166c45187d503ce1d4c0dd85dd003200ac013802113ce2b9454285db0e364a4ca7b9655131a13fc4fa89c3110210641b08f5293cf228c3ee81e70ea617742a6978b0ba616dc27f89769347100c959497b8dde4afa4a1c37b0876478a486c71f043107764bd81dd1482281c4a187790ef629e453b8de50e36166c10c819b14aa1f1c3599283107228bc6e889a3151a379c3f5890d143e279c4f883650806123252ac853145d281e5038a7903ba1de45204a0783ba290450381ab2b3a1dec53b4a0783ba290424e85510b3a561450f89a3088a281c53b959d220e297a503c1dd0ef629020eeca2f14aa287c4bd85db03ba268c2288a0713c6250a503cde5117107760ee8a770eee281a52ac1dd14ee154424e8a550b3a561453a4a5594aa250a53ac77714f129564bd8a7503ba29dc37a94050eee268c503c8b514f1277685c8f9b07360e7c8ba42198b3656ea100c2bf2e7107761008a1f03ba180c309870d1be908060ee80190c2600ac30181970402250ca7a870d1f6d080653a81dd1fce281a0eeca7512f607744d182011bea561c3779405128508060ee89a3145e287c228897b14ea5c244a18201121a088c94a420183ba268c5178a1f08a225ec53a97091286069c0f282010faa1acc4c780cf13ba10bc6f941dd92f628bc0f28a750032184c0158603151a24347018a1f072a07744a1819102fa068c45b88530dde1f2c3a283c907961f04217825d0e621a0c52a41dd945e25ec546890d1c06287c0f28a750baa077410c928d14f205c4229959713ba033c0fc87c7105a4a7c97289f09c071c7c2cd8de69be7089c24a4def80f63dda6f4c71f1bcf06d4add4de38b1a21da52fca5f1bc624326f2c17d14e9378e0cd897b284e1f5435981e1266937866f082fb05ea46926f0d03305de40b26efc0fd1cb5376621780849b93165c20b86229b0303540678b4a85ab1a9416a46898ef6398203fc68900fd18ae1d3862a9763166c3a1446d8c7e4f72234c4ff106a1f1c99a42598bba13fc41a8258843b11a42368221043a38f42f6859b17613416ae783189a0748cc18b4d01817252e4a574cff98ea31dc2518c7a99fb1b8cb09870499f7065c008901c843b2b4410e4bad8976128c27f96a7267614b2582c8610a3115de25d85772d4d0876110821d08d211b45d68b050eee4a545814bad84424e84234846d2ef233e45d68c7d1c9a394c72e8baf83ca165425180d102fa22a25d6cbaf03ca4bbc5d64cf997961ddc5e44cf599ea2e3c03b8d8099eb01d403c8bc098b720b40ef4bb58e8a1c3c36a421d976a) (q (ReplayFast.packedGroup 6 0x258c61f82b1055e3e9a4b1c9471f3e461c1599198928f251c4b1829905363f3a4b1c9471f660a848e44947852e0a7c14e8fbc927f251c49f915b052e0a7c8b14947928e447c15182ab231d251e8a491470562454249fc28f052a2b9a49dc5ff245d24ce37b8dc6925b450c28a9140921b150cae94907901a0dca1a5c34b2a1124066a486f51a9521fe64e8be71cca064c3bac17b21a516a6366877489570dec22881e7034e0ff4b8f84fb0b5212aa28cc1030892080a1d6c24927d508660b9878283bb163c2a685dd09762eda0dcc59d0455049e0dc81270a3206e4396812703ba184c3018219145228c45168705075914663bd8a2687271c540d1887e8433166424d8019093a00849d08dbd09e608a411380a08373049c1c981b9132507be9fd886910be176427f85dd09465e0cad681ef0a3107b611493a08373241c0f6812703ba289c0dc8a3512ce086451885d5126616442a681e10bba1d44516887709fe26fc4ff85b712021f4411495972d12273210cc96703c21774ac38751142a28c451684ff2b5a1f5491b41b983da049c4838a270726471c38d821912ce00ac01081b9126628bc6fa85bd14621bbcbc088fb1201241e0f6812703ba241c486958703361de44998a3528e659544c68a2d145227ac4dc84bb0a821654081841900f64d7248fc5910baa1f54334897b2d7d241e09389071429242e0f08202920f0e4c0f68127120e1de451a49078b361c6c949896703c248fc2ed87d50d6607dc883893b120123fe3bc89f88caf117c38b9521246d0e4e496891f03da049c00c802b0b3637a41c9821b0322195c3bc89330b3637a409381dd0032009c010947301d2258c47f89cf146224ec09489eb02fa03fc7f548ff893629c452e89d92001195e47f865711e223d44858403034651cc7f28906872724b448f81ed0ef2049c00c802701d228d45168a1b28e60e4c499493b92ce0344516492d923e07b424d8019004e0084a3980e9125a241451e8a3912de034449d821b126e028c03b95791ed524ee4828a3d01a2126cabc9010925b049c4b382210032009c0749473024e126c516890114525074518491f951a07b247ec3652e3923de33f93708e9b10e4a1344b782fa4f6a187c19f03c2513a0f6ca33024f07b40938983135a077453e89e31c262522109c6a92d95049e4d689e3135a07b40ee86130c06049c187822927424e0c2df85cf0bda1c142bf84b70426267c45a85cd8eee29c2109c2290b9a26ac52c88b527be4a241088753150a27d438984390425173627f85dd0a9a0eb44b9875320be0794af843ad89360eb225bc49b127e24ec4a383ad8a821bd42519230861f049c4d681dd0bba2954187891b123e24fc49d88f103ca176445a84ff129a1d544a3854d09463782187ca550032009c0748127135a077418783930442254447b899b175e26aa1c9c0190042028c24d802b004e06441c9897315ca23d425180771f110e4e1c982791eea29621c9c49b02fa42c47fe84a301a2241a187c97714a6242c03b8545075a298a093c9ad03ba07f40f38127045229541c990ab0b9e173447e819f03ce12dc3a6830f12e51d360f392ee8b9b246c49f940f11e10e4e1c9891b127e251c2e688f087271d3c1c981e70e9a23f64bb92ef14c51d360f385dd09fe12dcad685d10faa26fc50195db2caa23f21c9ca05072635e425bc97f04f2296403b8436872725dc538874d14c50c3eaf288f4824f0c3c00c802b03224e840fe81dd0936009c0108393024e028c25b88f511e2242c4838279094605f48584393861e26b49d09489003200ac0c881fd03da077430980270c0600840ae81610e0a04bc053849308c605941ca82bf07960e844de89fa861f006401589ad032207b4309860329b61c145ba830f085e0e4c24983a10872257c496970914152dd624a89ac9447067c9244a05944624fa501d3e51262277447f49bd8e2a069ca3e85dd141628145ba8a02935b26b43bd89bc94ab126c00c849d004216646de8e04935b07b40ee89bd1bce38544a4898303ca0064013958b122629a44d687530436295270ac1ed03ba29f44c18e138ba61d4c2a685dd03ca4d843e3883509fe29a2214c4291069382e0da967a9c0f100c9604de7937a07b40ee8de71c0e382a4d6ca69122615bc4d64e0b8ef6260a703ce072eda382c7098e150ef629f270ac1e525de29a2709c77b1291382ebb6877b0bb256544a48a7d1c13128c9ac4e0783ca177400c8027004203a43bd8a69122613fc2ec80d1266a503c3e38753135a295441a821b0146252403b8f309be71764b384de7937a07b43bd8a5a943b1a6c9e549bd83da077400c860b0c0600845268a1d137a379c4828df31472029434285450cba01e47f14df39be6379c50e849b00321274010859915a2381605084f29c071ddc5284df3932e379c48281dd12de1b8451e484d8b2e107c4264de7943a26f40f68a4d1bce5db449b841f132e24dc0cf8a4d12de35bc5244de7937a293424d80190c16180c010976d27aa24dc51c8685014e55e432e807b1fc1287650e890503da077424d94ab147228f4526849b0c26180c2a08a492af21c1437a92309bcb1f5c7a488589bc35064bb94dbd893612746de4a1d83da077424d849d143a36f62cc96d4943b25bc51e80d10a86293451c8f6514912866239933d036a5d1a4f3c0ff2db9) (ReplayFast.packedGroup 6 0x10fc70f4211842219fc49042118eae1e1a0fdc1fb074608421fbc6310e950e8e38d8fe30c624afa108c1fb0eae1c3495f41fb83f6120c218875707460844b0a91e723da0e741cc920d2b9a45da108c2110ef612141fb83a303f6120c21890db0e1206149068655044a1baa242c3a30ef607ec2418431090a1c2490644858dfa1212319d28f296512160c98a350cbe307a1d1c77b03f6120c31984850e0e0e8c66a8d652eca307a1d1c4310eae11cc1c7923923c20e8c80f47078422086c10882250ef60fdc24286331aca1bae13c967d1e521b8449944858eae121438386310c6e1dac36a4485890610c4242465584363592319c48308621bf43848485a3f2122c8eb43f7995a086c112967d18762af4668856f19950f5e429947703bd08462de85ea83f707ec3938439042206d4b5783d707e21bac015943a87af07ec24184310e120fdc36283d709090fde21c95f887af1bdc37e96ff087a3972108c1fb0422120c4c684310e12121437b8dc3087e5bfa108c2110dfa402424184310e121212108c3f70dd610e40fd82110eae18cc921872707ad0fde10881fb08720fdc319ccab087e30e21fbc5cb036a0fdc10b42118422120c2188633087e285432a817b17e918ce3198781142a120c1088431170e2f7e20790d2942b08440c947818872172c0fd81b5042e120c218875707ee585432ac48921890fde39383f68c6708440bd8b870872172c0fd81b5042e1c9c3ab83d79fc257fa108c1fb0e4e10e424184310eae08441eb86330f02195438490e5142a086c3bd8d64942b061410d887f8ef630ea242d1f9090a475a32ac43903f650fc32a47818eae10e439383d7035a1bbc3c085a30e92076c10083a68f03086c6e14633887207ec21f87810c661bdcb7f47818e4e06b4b579587287518ce21f8757087207ec39383d7090610c438490e50c6606143bd8cac8c671dec77443d7835a58541f8421183f610e4241843107ae18cc10884490ef638ec96c8d97081a44aa108c43903f618cc1eb82108c671d5c3c096150ca908462e593cd04210f5e2e581fb279a120c2188757087e0f5cb0a87810e12370c89f43d783f606b4393843907e107ee21c848308621d5c2e5838f142a07ec31983d710fe3efc9c38bde9f7f59bc8954ddd8dee1bf4762487f87ae120c2188757071e10e40fd8633142a21fc10d8bdf8ef634c243fc3d7090610c43ab838f087207ec319966f0e1221fc37e91f887af120c2188757071e10e40fd8633087a1c6c1eb8bdf015631ba5efc5bd03ca2f7c37e8de3116e4b445f14bdf8e3602ac718477583ca2c4c97d8be687af168c38d87570e964a5c3a342118ef634fa0fdc1fb17be28541088c2f1a7a1bf42de83d71fce2df41128ac92cfa4b4469d8d371a7216342a2949087af16f42f3421197be110c1fc8757071e10e424184310b9616f41eb82110356064c93987091bba47821ebc3f9090610c410d819307ae32ac3ba8bf487af064c24184310dfa3f9c5b18bbd030a43944e7870883f72f7c1fc8757071e120c21881fb07ae47820fdc57f0b9610e47df821709062f7c1fc84310afa10e43b981fb23253efe2be8fbe97bf324c241843108722854693901d17be05ec207901f8326434a80ec5cb203306ac10d8210942b111421f8a13142a10e43bd943b1f6140262de93b0a003014cb9b4feb8b7a17a27f1c59b0e950fde1fb8fe186a257e27e7c317119b23340424fbd863245540424fb3881a0dac8e0478b849a03a418b456791f2159c3c54fa7887a0d948e546a1866e10b2313c5a30f91091e31382470d413e7e1a39734910b1d4c0f2888508593e6e1a1973486130c2404245518472154c2a8869326393e2614d8270902b4ab440a4f75826a53f27b5c5530aa250e27a9c2d501993d26329834f05153ce615c95288b03170c2c04f3184aa021272dc249010939669798e149cab055cb0342718c8a09c2727c04b2ad938ce31082950c8a198a70dc4cb01513856196950a9c27016c09c80809c0b0b5418d4de7863602126f0c4cb0961371e1a388c080bf04dc02f4add89ae144456e868116790be68e9903105f2468a6decdbd05f60bfc17891589b7b36f481182ef205d36f617982fd2031206e17688c50782206a5d2cba51dfd369e2c692de9af3151ca064c9d8b7614da61fc54720b92ede26b97a0974b1dec7934b75817e04925a3c5471fbd2b9e7838a5d8eee3c2252cc77916a9294e3bb8efe867b410c19e9046874f411487590bd074e439251ac6fd19a928ce6d3972c867b143c820407f88ee593423e405f80be0cf4057807e93ef05b40c8484990922e924f7c4af281256fa47fc9f711fe27bc1148a3291ff049cb3e88fe946708844ec49f98dea59b24fbc1272cfa27e494a877713ed28c60e8977b276d26d667889b4945f02e4b7a490d8bae2432516c591266d28a639393228d170bcc345462b855218aa50dc5912efd282e2818b46940b0d2492649d9893e276234cc31329b1030e06186989407511c0934925938a24924fdc5dd2c6d27d62a195c293d717449d149d9add6049a20ec41d2d712736226953e937b17cc99a49b98e3a193c8d449ad83ce50c422a89d0933f0784b41499b97ba05f464849938ae6259e18f808486a30d448de468b864e02cc3454963af1e259c4b190f492cf0a6414b92e692c70a8c8824947928e)))) (q (q (ReplayFast.packedGroup 6 0x311420d8c9e9147167c38d937890334f4c984874a8fa7086c9464781830a2c4c3bad25d26a51dae1dc95ee894f189401e84a68eb302fc09446cd8d9a04f40a28f6e8d9b3e0c09d906a8d9744847c5813f20251a2e3458b971fba2e82345c68b1b16102c6d1468b88063f746c746338c420ab491a45698d1a0cdc16d44ab9cba39345818c7d17925dc471d4427925a404a1d7c2bb06a10e861798139064e1a2c6b9837085af1d5c3ac86cb296508f689d875d227d084e213912884230b5436c41b78eae1d6431940ab820222d408082112e0202ac3ab81b7071e27f4366821303ca064c11e82d702f643341bd84ab2eca226422a87cb1c6222f412142d785ae2e1c5bd8185143d0b5eb8081e50bb63f145f38bbb0eea21dc22a82a78f8e15a4bb7423d842227f411e8a030eae24aa11ec10104225c0450180ab036e1b3410981e50bb61d5c3a7823d0f025c2445c9363141238943ea87870d6620bc0fb842d253e031c16582d729620c7211eca0303ca1d5c4c883a11a4108460db89fd0202084c3668193047902ae08084350eae06dc1c789fd0d9a084c0f285db01561d3c0c9823d2e02280c1d782a710322e1c5bd8b77042206141bd844f0fa6433c416876b114520660f2817b131612ae69786fd116d0a9eb8082a702f612acbb28455124238c2153d70103ca0844153845128f10a9eb8082ed0eae176c3a2870d0c321a9431e863f0daa1dac7e28be7177606142fb90c721d2439c85f82a70086211a1ecc2a7108d08463ab874f0f0e0844493892f07f60dec1ec43af94061d5c1d78819125724ac3c3874512561d5c38685fd1bfd2066b80878114061d5c0f2874f2aaa5c243ea8a090d6620bc3c381f7085a031c16587452c661c323c0c45108aa38721d7ca0303ca1d5c4c88d2116f20e863c387450dde22da11ec5bd0e1208f41d08d171a422de4691840b0dea05f486c43a187420ebc7338e9708a25c221d7c1e525de39949f287d727064b443e0827929023a121d0c1e517b62f645e6858f27064b44b3e81a70e2a2a445e98bd7297a317a11ec757071e1c243c083a1047a206450a8a0f0dee51f44988be7030a0ebca52873d2b8243ca50ac1e502f637242558ec51bba22da507cbe9183e0dec0c286fd21a120663848dc3141e2e245c3881916f5283e0bd90d121b2105c8b54781846a0e843c041b78202119c1f681b68f0324ac507899119e628220dbc1012d961af4b2a8a0308ce1c9c3ab8781036e285408096cb0eae4a4423384912b8210d435286dc942b0a1caff478194061e02508c5bd25a11e062de92d10f0127fe22a97088f0304042de93830202119c393875725c61c9c08084670eae57fcb6592910d7a59544fe801d002a0a1c3c084911756093421a484d81f62132452c17b082622921ecc44f04ca0f624fec5bd2e8204022fbc1e50bee50c24efc5a322c127763e79334820340240804655830a05ec60041018d9a084c0f280ab0b7a04044ee85e50b1621dc600819302f619524eece7f17a24bbc73e42138d9a176c05585bd042659f476689dd261a5d0c69a8b25281e3b2a4eec21301561b3473589dd1da216f49688ec917da372420b8d3526862c9403b96d71d9d27760558213144e1d5c51287872321084e804821292431bf4a0242138d9a277c2ed89dd037605ec49084171b92165c2de88b527064b44b3e8ac91a6e34ec03b85dd0a8a12ec9b381c10b6216cc3de839310ce349c109852a93bb16f4bb389dd25a207845f78de317e9277e2de89df2e822f3a4efce7313be39d436685bd0dea22d49c18d1911f62c224efc9ff13fa1b343ab871b0f0e46a45e78e730b7a22d4bc0975d1a32277c5844a0d891e50ea4eec8b516f924865fb88b51a7e078444c87cb117a090c77448a391a62ed23c0d6552b820a1a366c8a30d9a16f445a974116ae2d7c5b1892116de1e047e28b6092431b3445185bd2e822d8c5af88b516ae51f45b096cb0d5259549c192d12cfa2d745438b6716d649a4bc2886f0fba50c2451c0ab0d9a04045b246cda0121b323c0c7571bea0e8c38646cd81561d5c3668c8312ba257c6428c8f116a30ac451872708ce1e0420f95ff188609d463684550e12323437a873d2b8248b23c0c0ab0d9a32142de878091471b340558c85191e16f4640840b0f0322d461592d12cfa4e0c6438c8b17522ab2366c781116a1b346568cab185e105cb3b46cd8e1206ec0c987810d9a228c3758c389147105c2de819f270651b413c92d12cfa33045d48cce8d9b1e042de8cd518760604121887310fa4a0c3c886cd27062af2366c19f13ba576c3988cd118fa330c36697908f0302ac0dd81930caa1c1e0c08cb68dd7105c0c086f921b1197e2098dee87ef0fdc3e446558e1210c44e390e483f7005405240ab815604062de859d0bc902ae3bd81fb0b7a02ac9d88c8e8157402405581fb0906399c91c8e7517b6068c9598e96815707ec24184310b961c9c8048101279a11cc3bd821f162a19540558e268cab3e9c73a4101a01207ec08084858ef6323a080c655090a402439381fb0ef6348c08087d51216228c5ed8feb044a2c54a1880fd1c4e5b3c74a41018e9e07944178a0d142216f474b854d2caa389cb3e92d12b8e3a3c74a81011d0d195680481fb0cbd121639381fb0872195405584848cbf1dec73a4655889210f468c44859a0e) (q (ReplayFast.packedGroup 6 0x28546b28d2f1aa2068c205871509761504443cf57110d285621c8a152aaa1f543ec86b310da5a249fd80852b2e3a12873c54313f5438e6b393e51d8d434669e86e11dc5433e75f93e51abd432e0f081e51a79431e3bb92d31d2d42fe6b38ec72d86397a678c07727812bce3a981e50bb2156c22c8cf10faa22e41bc86b3105e23540b8898f2d1210b40638085059610bc57950bba15a516c44d50ab8156580a792c1e52d112bbe0d3871515dd3c763a287190e193c3607e84bb0a8a50aa77dcf190eee3c5a76ece991d8e3c642ca89229d73102498841b7836e568a746c69727e5394622984591a5d250ea1f89429bcb36cc1b08e5c9b5b004c1754d59acf2395a664cec527ca359262dc1e52d05316623981b72679304e2279762967f10bc9374b1f81564fca531c9a7135622ea530d43f07e114fe29f8126843305e410c48f9833e1124a1347358246049a249cd2f11f23482233c4671ab22b442338d591826124c77d88b504423c943bb92951e45124e2338d5914c629843bc877b1e4a3c8c59f87791e4a119c6ac877b1e463b744e78e51087a42ec13c83650b3633245318a611d72100c2468c5b217d119e2338c132156278c77d44678e6a09e48558efb0452067c2f08493274210e47868595163e3c8c3bb8f252cfa119c6648f1d1d72509c25d840b0e2a379258fd0ab1df61cd452f827891331d4c58f4735833e06ec8558efb14c6298439a8f1d2cfa3c9444c8f0d00ee1ddc791859b252a4ec466485cf18b2394423094352eca1f5474686b3133e03342178dad103319fc40c4dad826236b40548f5386c63ed262cc7351e3a42acb3e8f2511323c343bb8f23276216eca788cc903c2173c94a859b00ee16540dd8a6314c21b1ca2c8c5d0db214dc078867f0b065a4c9d48dad0faa104c3a386b31d1a1c044cf8f5291331cd478e967d1e4a1d44bc88cc90d52195c75c877724d63c8a39ad0ab1df6067c0dd80fd0e6a3c3496885cf199207849d487d50fae1acc3e08899133e3a3462c842f19ee3c8c2cb93151b5a1a0412486dd2b024e7cb1f473581fa067c2f0859500ee151425d93ab218e3c8c39a88c2a18f067c2ca854500ee4f4432d80fd0b361d2c6648711297a4ea226fc54509bd42ee8558a8d1ab1316e1bd843b18b620da855c7791e4a42ac60990bb199142fe9b48e8ca15742ac3bd8f2319920784883827914c62984b3e970f11763c746d68e8d141e03f41b5840d0872228285dd0bb087e3b7285dd7651d1a298c530877b1e4642e62cd9368a1571de479250759e4a41d494a8f2ea0eb3d4485c85ea9ea313fc79584fd0bd64e8478c85ed0af614e429b80f106961b1c72f8f510a12151c4c782790f8e172494190749ea31cb489b9111059a3864855842f1ea142e679292951e5e42ec85c8e18a1774a54797859703ca1d4c2ed869f01aa5a243e587cd0fa21f0443088df0a3a147c3af93a10e723c642a384d704f207242e4819f1acd42e6792872d2156565c7a8c1bb0e123a640c996729e9b3d347a8842f0e1142c62178f4ca15716ecb14842f03ca1d4c2ed8739092a08a411082791ace26fc06893352cf2067c79587cb1cbe1f04ad592c11e311cbe7928cd70b9e16fc38992891ace37240f08e991dd61d4c39795971c311cbe34f96890fa21cbc46f875ea0eb4ea46b343eb869a4a621f4c3e907d60c12836c59d043606ac0eb50478d7e5b12383c04f2e6d195632a870716c90cd68d5833521154116289833ca0830c8c1939074883b107491c50379bba5322149c2931f6940be8c091d705f6415280dd01b22f51cae371872a98cf1804633427185360cac9758270a05b004400d80eca053017432294a2a04746dc199907a9cdf127c737501f8b7616fc062501d9cca0d5280dd1b105de473a804d0fd221a0bbc88e4feb893a127c29b812685f30be40424fe18d8219b436d4d978176365a7eecfbf0a6d3f162bd92609f7f53fc36380c30a711d360cf8a1b10e61244941874c9f4f2f6c33e8bd29edf17446d34e739cca1b62738c6d90c921b72737c49d0a72049a736ce6f1ce237b47364e678ece438a732c6c7024e55aa726c01700520644ae54e31804a5582714c5dd2c8538968eb905505e246e26ffc15b1bdf0d2c36c42f985f237bc6ff82f120a137fe8da8def85fe0bcc8154ddd804600540764dc3865646126dec01d0022065a6b9c1850baa497c98241b3a7ea06ca69dc0391ae634ec8924d97808a03b26b9c039222934ee17790fe9a333894636817d17710bd66de82f498af06140bd8c20913f0b9417185ff113d0c0622c970885ef1c7c7db83f485eb0bd417b830118ad0bde80d82f7205133ee22c8e2899e31d540f384592952156a621c5a317eb1bbc3e44bcf8c961a125dac01322cd2a7e0d68a9e9753079cb4893e49613051409c8ff8946b17f49da4a2780ee339250fc37f2a510f0e01194e4873b44ac8948399073a0e6c89f90fd078642ba507c71b01561dba504c9bd246d20ce94f883310f927f62de876c93ef1a7c3af49b5885e2d424c8c8d30ebd1ba629b85390d5203c49228768871f0e3cb9986e92655262eb9f8cfa85eb36f48b291a705ea40da3e7c0d10f9e218c9df933492870c141f94931a6621232497cfb11a6210ec69f492d87f2250a495c19313ee0f1a493ccf1136a249c227845b1a69249eb6f8d289243) (ReplayFast.packedGroup 6 0x1f043ea88d5105e1acc22481e10bb65d943a981df253e263c4298e97085a0de470b80c702e20b2c16784191b66092418d870f07950b3e72e967d1e52040c46a819f089229f453d88a11bca092418d826707ba1a6c56f96c084d305cc06d80b084cf1a9433c86dc843302c400781731dd239743bc8f2f2cfa3ca40f285db0ea6086413c836501fe119c99a87ad26050866b3e8f290bba087c2f6934327aa15fc2df8f1708ce083c25d84ff0a8203c42968f4f111105e603b8545029d05ce3bd80b081e710f42258eea8163003c0778f07016203bc7228ecf0eee3c246008d492bb61f5c41087d5105e1acc22a81e10bc2291c52185db1b921d4c4c7885303be10b40bc817305a60b44b3e8f01020603cc1e784670fb221b43ea88d50fba13fc2db856b0a9e14b429983810a261abc40b878f0ebd03ce7678d49033e39145238a431492291423b8ead036e1c541be86190816113c1ef826704d24e32058c0ef1d9e079450a967d1e02003c7228f071802176c3a980b104f203fc0798ead036a11cc4ed933d0d521adc2de85cb25a2085c779973d29de01dc2a2978510de1ed47d78fdb064a053a079d67d1e0207940d187150816113c2338543266a1f1c40e882d13f61a841ef40b181de3b3c3a9967d1e0217747838c010b2e087c9a193d51b9a3bcc2338ead097613fc2a081a30e2a03ca007c00f04321b14b3e9655024e02c460f8f291dd23b140f281a3080610ec1678d6519921f543eb92830bb61d4c359882f0f8220dc5d4842b131e12341bc82f11c2e0f7646a85dd14f61b6c36c869b0c5e1a8c3af846725aa1bbc27f876d0dda2204ae096db0ac236ccb1a8f16859f5954762840303463ba40f2934d0b7a4b449a18f1704f2281c2334219801e02c406dc7791e5d02c63bd800f81de3c1c50a96551d5a1fac6a496bb01de3b3c600840b03461c546a493e50fae20841ee837d07be1f04280805d11061f54359859709f605cc0bc81e52cfa3c043628a4714860c842ed8753131e2ea40588219001e1e243d087f710161fb444887410de6036c4df846681b702c40778ecf0ea617745238321059e036c2b4837309fe3d5444042cf85da0b3c1788433045e47523f5d34d0fd616f42be85e4942b03bc573478f8de61e3a4e5c0ff2f0926a63cf88568447088c37f497f8cfe0924b9d4911a9820c62077c9e301dd227668886e11cad03be077889d044222d466b929512212276077889d195524463bb8cd4913b03bc61c81e70ea6119c2eb8b6d033e244413c89bf199e59f466b87770ab633543eb87c11396166c13c80ef16da25f44bf8467198201dc2a392c110323144054889d1f7524460778c3903ce2db40cf846704524e0c52f93a10bda16f466a8cc10afa1ddc66b967d247a1dbc3b68ccf2d0231ec21c86a9122126962a190a2913b0a8c7cc48878b362062389d26d058d090635286770db903de008977a81df03bc11088b501ee3bac3bb92951dd103de11088b501ee30843bb9295183d03de23380f72ef21ddc3a982212742119c78b824104f2151c03b93452efa3e2a120c22127423c5c2e493431e5216fc94494971d8a1cfc72e40f78ea6079411093a1116a176483a8f191e56177427f854101ee2a3493982790b7e4cd46f992890f8e1a7c76e88352162021207bc221274222d478c90751e56150427f85dd09761d4c0f285d91e5e03dc13c93351be61f1c34f875d106a3d3404240f784424e8445a8f190b2a4d0c2df92890e263b1c0d180f38816221a077d0cb08ce03cc07b8a5f04f2090469e80ef14123a82077ca5f04f2119c935898d1daa3654b0f80a90a8e03ba120c46714be09e40688241170e2824b3c8be7178e49ac4c68c0b2c3e02a4397c547001109062338a5f04f203443a893350f8e1f3494188e10f62156c4d289a90e5e357c9d885bb048239446978ddb0e2e34843b48cf70d52354429d854719e1090652f827924d626346a8961f015233ac2a3824102a11cbe99a87cd10c21f1c433882d0ea2177c2ec84ff0a86439c48686ab0d5a37cc41a87670d3a15ac2a7842d113a598207bc7770bb23ba460f8d6515e6431a079d0cb08ce28543978a5f04f22cfc241872d0efa23bc52f827908ce4cd43e387cb25061f046ac8d6714fe2a0c871819f275249ac07b80f31e3208643984d5988ce297c13c93350f8e4a0c3a9967d024e35648678a731f99356699a87c70bb213fc4df854321ce37cc4d386a90d36511250ad0cb1a7a3bacb3e90d11dc609e41149383274217b42de8ed50afa48f425d85412cca38e2397c72f04f2285459fcb8718421b84b3e8c18942b034499a87c70f964a0c3e08a151ace3cbc871819f0dc259e4aaa93a9262a3cac72f843901e257546da4a15a66a1f1c94180d10ea659f450a90cf1abe59546ac4a15a66a1f2c44187c70bb213fc4df854321ce37cc6b286a90d361d74b6586d52d8e34ba397c22927064e842de85ed0afa1cbc5c38c21181659f4b1096030ede1db460c8bc717ce10e4354890f897615040818dd48e5f08a42f6858b27424e0c3a985d9121e359c83a8efb1e5e17840cf8f2b097615047a8872f2d35243e11485ed0b1615f49c185bd27421d4cb3e96212c061dbc3b684390d52285479490cf1abe3afc72b8dc90faa1f5c0cf840b0e2a243c749882f1042021459f83de942b1d4c2ec85dd09fe))) (q (ReplayFast.packedGroup 6 0x5462a3807902a1082e55185710f9622f43d48c170baa303c38788f71b4d068603081a10ef226342cd87a90e3e1bcc105934101a205f4b978a1a834301843bc87a902fa1e3c37793d303421bce3798ee08f1f514c45b81e51d491dd60c2874f8eea07c23a0c7a9181d1c3e5d18c171546175460796050152151c03c87cf107a493c0048bca84172d0c8a98ae08343068406881f10f961f0445e820b26a63ada0d0cb2303422d0a379cdb126ae3c422fcc40308022e8a2e5c37f07e516a64ab8e908ae307949b09335182d121e1a082c083eb07842ea81f50f961f042c888b9090e4c6a293cb1715aa10fc21544e1962e2c8cabe8ad4896f12e4270437f8b120dfcaae44ab830a266a234c7f326a509ee13d82c287af1c5c2ef9237034e04b2105c591096d06860d184031fc9040638f81ad14c10186080967d2eda06841058061015612ac1eb81e108d22c4c39396570f8e1dbc2939283087215c21ebc3d715a515c6ae48ae30855149e1058b371c7511a6abe820b00c23ec4a49842a8343082c03085d50a9a39d40f28469162a59f474a81a11d1d12f624687b326050df625d854110ce4e6216dc6810db90b66055933c80c30404030957b0b3a1c9c0d6820b0baa153416c96552cfa0f5cb7e85e103c20b6c21f97070faa1f64359882f0f62200c95a933502e23c7c72981db0ea6077c1b2807311020de40a783f30a4e098cb7c42db9dca1b8476f42d982020184bb6957b04160b640f2965515a62d245818753043259f45a742d9aeda2cb2117c0f125065c1a030c101041617542a680611d4607943a9967d2eda3b04590819d1d75018623484ab00c208bc10589572cfa0f5a117c20b15a62cb40f0923f0ea659f43ea8e29169d0186105892f0ec2120c2ea854d1ab62d2476f85e103c248fc2fc967d0ea61f543ec817703063c7c5d488810d6620bc07e80b70d1e316c0fb81df010a0df4030812b08ee394c1b2908480c303f40d38a6514ce0e5c19082db0fee1fec94e878300c2228420083d31b5e08fc124915f20e60d348a34061897a223407e8143027e51ac03082d9045d12ae568810088d35db408043df8b1a5a3a1ebc5d50a9a34fc6b08d5b046707940d0c753033b17742344179897615049784101841604040bc8b8917ee16a4b2a8bc903ca1d4cb3e8c1b043230520bcc20b02022fdc2d4875308e659545e4967d0de657e460d8aa10d520d94b8e8c14820316a4105817907be1c3c3e387cb250622f450d81010e823712080c1790b52120c080965682f316a4105967d2caa05e42ea854d0e1e1f1c94187411a7e35840f287530bba20d427f8d5a82f3082cb3e85a92caa5e3410f89db0d524cf42de92d108e606d42e5821701e205e43a7839702fa1c9c1e7819d090e0fc41bc83d682f305e471d419d82fa16442ea854d095605e40f2936126b24acc9aa843d116e1f1c24b8571033a068401b83d70de220b441a8233070210b405b931e82f32cb476b8ee506ca5e1499681788e835e2c47c8e3a8e1f05f42ea936103ea078469f46af843e5e322d4c20b0b522fa43578b89247e1f540f0967d18362fdc3a98e2918291abe1058bf703ca59f460d85dd0baa15343a986af0de759f460d821f26864f542f685bd181a15f460a876d0a821aa40f746af954211a460a45a98d5e082c846892f2e1216a2357c20b0baa1534b3e86f30d5e3a8c76081e526c21f1c2ee8753106a13fc75d46af82fa16440d1840327b64acc3e08e3b1076110c2468365165a4f5435746f382fa164410586c508ea4d341d185bd02224b443578ea316423aec75a81e52d1d1abe0be85910346100c9ed92b30f7e3b7c76b866926a516a669889a31a7d161e2ea8d71115628b22b5c1851a31085639384732b0506ce23a8215294e049c0d9421588ea16a4091858704290c2e18595f48677420c19d91a287471dcc3b885872e8d082e1d1820a89530114ba880e88747120c56883a302024fcc35b84a90e3615acb4f46a187a636121d1c4a9024e5db438d88bb2352009400b823504720ec41d1461981fe50da18cc3190e0e0c722b5cfe923524cac2d181ad2e0a3dac4a1454f863258c418e43a381d20bd46f3420b841615ac30c8a0f087212a42cd92bf10ea1bbc32d842b1f4e2f5c6f68bd4841715ac30c84830415097eb1d94ab013a49b4422420b82024fcc35e86b70d8a1aa450784a90b361c6c3d48531257e0e8c43a83b1252a5c6c2a78a8d041610c42c484c90022006c12f80e905d6563417c454f96f22e045c2854f170518662b5819302fa120c254859b0f524afc43a86ef0cb6286c43e87d126c239b42188bde8ad7166c38d856b0bca16f43b784390c32247ca41456b8ad6186625481270b361ea495f887526d21bbc32d8941127a37b449c456b8c320b3c2b543b18da20ec49d846198952049c2cd871b0a624afc9b4856b0dde273c50d88b710fa079441f89b713d2493c509456b8952049c2cd871b0f5214c49b489991312454c4ce45698476005c014823503220f2a2a7c1852f0510ae0f0842a89f753b47de442b96260a9c99343df8906040499e43dd80e62e42192c837249d0b4e2df820e85a307842ea81f51656212a167c59b04d31c6c0da84731bd25abca1d42198a3205ce71487d4816311d498685bf2031003e0b98ee9001e02c460f82191aca09a472e88f90fae) (q (ReplayFast.packedGroup 6 0x3b1c19291130faa3a64359968922c225fc70c42058a4e124c270859b0bca16f46e084672cfa111450193f30d521adc35e82050f52078425e8be718162f1c4878c18840b4ac400f8237004a08e4510894514e627cc09784030206081482090788a4f166c3e484e10b364f4c9928325a17e397c7638db525060c92249c4e10b3617942de84671356269c5c38d671a221c6cb3e93f30ede357c35486b70d7a10e427f93252562064c690840f02f6149c41c8493091a1cec1b08cea8a4f1bbc23386b32aee07c428990d6892734bc690840f10721efc434881f091a124c9838565065614ca270c7790b3613842f285bd2dee359c610859b0e7636d420c819f0f523c649af8eea89c31de42cd85e50b7a5bdc2dd8dc108ce359c5428a8118423b1c0f096fb247e255cb8f87d504f23a6435995e92d123cac70c84ff09c21c0c380956b0db61b6433582d489c30784763923f0faa5bec6108403250620dc24687d710421f040cf85e127a636d47758753110215842b6934f039112f60f093632e3e1f647428af11d25111621f84451d410b3e5318d668343150492040f3a5624f4a03fc6f300c22a3413c85db08ce03440d0807f059e26343bc8e5f18423bac3a08db501e6079420c893080ff119c241877909c210c425e967d163e1aa403f44bd8326120c23c8e990e1e315c86d407f80fe306447e8bc680ff03442ed84bd03ca1d4c4c787c70f96207487387c11d2601fc75f44e18b361384b3e81270a4e25149b44527acfa049c23380d10bb6166c25e898f0f961f042938a2126d1149e0f2846701a2100c0d1843b12624b041b287a91c9512f67718ea11c7203fc2018365088612f20d0c2790bb6166c4e785030a4e06d44c6846f0ace1de46108eeb1d3206846da4567931a1c7c2cd87a90e8e0fc41fa961f01520ed479a83048a4f273c27082788a07048c92a945889c3119c06887791d8e308477584030346263c3e587c125821382272c07500ee36ac4c68eb689c31ea478c42d180ea10640e442338d6218620d0c1e5114901fe21d856680c31de4168806100fe5db411981a10baa120c6b48b551cc22e940f08b4d2b9111b6bb194771e4911a62ea846885a31de416882338ef22b44270807f00c22d540d08e6106ca3bb421e85d50a9a120c611859126b24d8425086b31072123420c8db708da16643408d6b046513869ea821f2eda17b42c5877908db01fc03085d509063bb46118ba51c123c6a0d0c77900fe11b40bb81a10b3a5db403084831dda35a45aa8ba5087e1b8499a8f2d0f8e4a0c2f282030b765b4a236cad1034108ce7768b55174a08cc79641a188da1de4270807f00c217542a684831dda308c5aa81e526c21f1c5d28baf03411386215846d8ef20b42215c1112686087c2df85ed0afe083a168c07f00c23bb4611978b1ad10ade16985e6848f16342a08bac845f151c2c6933e8417151ca2141a58a82453a0d0cf1b26723cb43a981838bba50020bbc1e103ca34fa064c5a1298d02de27e86e880ff1de403f81a100c202dc06491070f52263431393850dde196c3e781e50a4e05dc21f842b1d1236245cc8e9082ef34946ae87811aa9032688387a9071e138406485a903c21eca064c48308f63504692892d1a6502de03f806103421ea488385a322c217e4105898d035a189c37793850cb61f3c168817103b65d4403981770306561cb82871f2a0e0f3c0f085e10baa15343a980b701922d0c2b793351d861f1c28186b92e4a08bca2c40c98baa15342518da709ca21cc43e88350fa214240fb40b78ea610fc34381e10bc229bc5358b4b1b6203244c787c7105a20d40d280b7085903265a5836b14d629bc3a986870dde07841cb80c71b02032470786a3034a1fc4469875f048e0adc13183f308da0ed418f41a58bc24a0c41a8dd12e0e069407e878c8f9f366476c8ee117322cba105c48308f648ec3e781e10bc21ea42ea854d0ea61fac105923f0faa4a0c3598881106e07dc3f989570a122b8420091fc8fe72d2c5208db08fd71ea42ea853127a61c6437787030fd61fcc4c787c70f964a0c45e923f1b4e3ada3f9c67f1b02034457b8917122a25fc16a97208fd71c6433f8ebd14e229b4a7c92c31c1e25fc35197208f9f3a947708957165d17e63d491071a82357456a8d5503ca034499a85f90f9a33bc3d885708f673af475b87811cd116a6abe85a8841707846c88ebd16463adc10593348f5b4b0ca8345f99aba1ea46aa84a30b1a441c56a85470b4645844d889af0cfe4f4c93886ef2562507c9dd8d62865f1c7438c82d480ff1de403f41f5a8125ba4257407f865e0684030848303ea252c4a68bf9166e2f742fc871f131a166c3d485e52a0e305c3a58747181e16e42dd85bd0cb61bbc6f68c1d252a4eec35c822b0b0a579c03f837f86fe0fd22fcc1f517f21d4c21f81e10bc217542a6848308f62fac91f87a90faa305c60786b30cd222046d3898f0a121bbc8fe93d30bf10cbe03081a10f5a1de438f8d411716079445b86ef065e35549ab898d19dd1eb60d080610ef235045c592cf1a6507d60be81f48f4305f43a7478f81a21d3a387c70f1d4a10f471a474186d60d946c1470f888610ec71e41a183421bce10d92948ae30dac0a8420b86d61eb40a841a1951a01840d08779151a2fe460b8aa30ae21f343d8820b17d626345d1836b0e82) (ReplayFast.packedGroup 6 0x19446b442187a6159c2104af795ee443a67bc29b052e47ca67ac1592275017e02f908a852729bc149915c95b3017456c4cf18c7e1d12675c29d23e93326813903d053a3d9a660c65517a12a3e72082651d51247e34f891e942b01ac3ac47e799ea285454747738ee6484426d8fd28ee7135426b8fd6866b0cd48c943a5874a45a41cd90bc874b0e641d290cc855b0ab48be8f97056a45b2156c2ad05520aac7eb42ada3e60ab47e346978afa51ea330c6450c4219843f395008b031a5c3b842838b0257e43b9857d050532de66587771999315e3bd8ae78ef2336252ccae70ef6296240bc8172061308609d9082983f57bc6d6854e983b2dc403b8cc49833074c0e78588981708d411c8fbc97cf08d43d64bdf8036004c0534bd9aa3231225c3cb872cea0d941b08aa6979729f45594af38eee2afa55dcaf315752f1e65c8cb5196232cc2d48bad935e58e25cfcfbd0d2a2e7a5d3cc530eee31525cfc6c509f52e1e6398c4906c62aca361c2390d852d367de869509f52cfe17682e4966f067cb944b2b9dce351a590c5471b7128160c090ae8d871b0c0938a05036d2bde57b907b064641da57bc3271b852bce0a2813f20992bc632486350d092b9e59d87771671191e3238fd5027a3dca56fc2c30ca65cea070c8cf07e503763bd8cb28007037400180e095b300c4040447188e257e2535c0bf14d50b4e10d82d295773d9c0a18004950b2a047b381351ee52a0e65c877719750be618e82f8950304e409f8ff294ff10248454a7d8ef22afa53dca7b1fae0abc8f94a7b85660ac47e34a73a0460ca4193909c94e30bf490f4a6f974e0a941478fa094db132c259464389b2190a535c3432cfd191e0a28139212d061e0df81868c8700dc30f8e132942190a06cce152d66191a057c0af01b1299e01e81430a2237e407040d9826e1354288861f01b1299663b8cc7020630d2531cab5094609e2530caa716b201dc6254a578cd23dba523cc7718f2150463a445388ea1b141d1444788a6569465784471925114e6518cbb08a63252520c0ff1969113e2278a4118e210ec637444f994631cc2278c94936326c4521ca43087a112c6574a4398e2110463f4a41887a110c64942d383560b4a518d5e9022a1b1c29e8a2d8b764eba513ca9717f601e45cb4a07940e2e0403c8b7294432e0c2a38b80942b2bf403d8ad894272a3c0818a9c940f01d451349fba4ca2a224fac9f52a6203ec0818b3493eb2b2c6a380ff1a1927cea468b6e93d327a455c8103155527a607d80fd18f1275661a8c33094630e24e5c4a31599270666684a319890306349960f01820baa4d3c9a71946116465d49b7957e034c66649b198e6328c22b8cba935f32e437a85a893572e0c5c384a31701269e226843f195d268e27f89429337266c77f843f1dc1267e5a484a31681266e22684591d9526260f3964892af3ff48088557202d2536aa08d449297300437a8c02927b167449e49459d9e1bd476849438bc222043ea886927cd24f60d593649263018456580d11a8924b601c913a923f035482849178eee2b4a21ac2ed08692456300979e921f1b8478048fda2fe0e648f448f99cf2128c73b48f780c2033c06a8b3291ab1a7c47148b99b3a1b846cf48a581f6377a450c6e11e0522762058d169123224456d807b1661224603b80751b3522260be878e91071d443a98eec90b703fc0d0484581a2367241fc249058920f61268084907302acb2b481f824e044c73748179f6a04cc8414803a9ae413a3f9c24905851fc65f184a317c91fae2ea85d908cd0fb63708466817b11bc1f680bc8fd312842fc47db9bf60154836473582fa11a205ed7130e6a02f23e7c0d11af11ece35282552b1915c62a2857085a70b4c98645198a32040c06dc0db0fb11e3603b807917291e062a187e88e830114518472983c227d2323c64715751c3e2938dc48d933faca5a43f78e3e0fda2b3c39b0acd18ce2a196c88c3300d431944a78a2a129a2fcc5d5145916a60778cb68b431af435b86c3024e185a2b8c5dd10b515b638e89d48727165c1c941ef8a8207ba2b3c29d20d1158620592ec8a7f15047b245278e5a36ea270c5db133d124e39485830e464ef206dc86d034101feb8a81a080c31dec030807f01b6119c762800f092609e44ab8ad11ac912f6390969e893f5bf424ecd1301fe358206dc06100fe1274b2a80da893b01fc0308f23093a01fc030800f1aca55ec06d449d80c201fc72e81e1092609e44de95c88927018403f976d001d111635889ca834313fc0d042d788ea1b1408883a2859f099c0424205893a127c29f41a585ae1b2203fc06100fe1de40d282050f52166c39d910704f2119c16781e1266a1f1c3e692830f625724222967d2caa2272222cdb50ae23c62167c59b0e76441c13c8483059e33ac69084311f6508163bc81a5220e09e423382051ace0b3c222967d01564fcc6888d5f0d5223f2222cd67059e0c9605596f6840b255c3708ec72cfa3afa0d2c77909c2166c24982050e7606946108e5f1b6a112447c836108321f6a0d2c59b090617942de8527040a1cec38f849309c2370450193f30ede10e40d284310d5259f423387a9097a2f645cf8d7b178d069635e86b72cfa166c39d84670e061c0495887a910ea547c11a8a731382069452b42058926078427084670b36081461090bf1cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24cc0be8591201642dc1108d5a87a31e2446e80ef1b9221ec217888311520f449d080850d3e12942ef85ad1dda36cc6c444a5826203ac06884a5181a151c251905d2cce4182252c0d10a9a05f4a4a8dbf0f1e07c42678ed70f8e40440f288350a0e4d121e8c78910f6237421788a901de12941e88c231dda2ebc78d43d191ba1e2443d842f115208840bb93350f8e220c077854d1b92177c41a84a50f122374077887b085e22a424180cd0d3e220c6e4822102ee4cd43e888df0ebe1bec3e588bd091e034409880eb07a23794606854720b112963c488dd01de21ec21788a90906033434f88831b9208840bb93350fa2237c3af86fb0f9622f42a687c703064a0c247813101d612946118d691e5a4ea40789256894b15340bb81830bbe20d427e80d107a22fdc5c48c1b2cf256ac5e443d181a20e5c0be85f9094a141c8019043206a41641d983bd06ce40ec810824507a222b2454c13101d603bc7938c151dbe38340be859103ca0c0480288b71152356c37784a10442255ca6e93a11e1e4edc7b048dd8f12278c46e49dd8e12405c80a86fd2cce506c74348dd90f61e240778cd916de237464781930e121bf40c0824310e64a0c65690b70442156c61d48dd8f1203bc43d8ccb026210bc0758c69200a23749d08cc3137f01dc2a384a309ed237643d8ccb0f1210bc6348131200a03ac6568cd90ea23724110848f187637cc0f389bf135a334463e86c72f2241642a38cc290f71e244f18dd310f61fac00780d10eee3a8446e8bdd1ae607945fc48dd81a23a8437a8789085e021434f8df10ea607943af89dd11b921ee3c480ef0f12374c3bb887b0e12392a43dc5d1085e32bc63586f50ea61a7c3af88d311ba4a0c431887b121a27e46698cc52f22495c9d086c701e2088463f94331879374e65b84670eee305caa18ee08f13374c3c48e991e161d442ef8cb91dfa1764783854d15a2352c37081e11e064cd450487c70f9a3abc94188350f625d7c27e8e471e0e3bf42ce95ab28b23bd4078878f06d252da3c4cdd31d321ddc7848eff0f122b446a647899976167437081e10bca16ec78280d1266a1f2c3e688bd0f6227e43c48ef72c9e01cc04f95ab01e2051c6d283631c913c5e0f08a089ba73a646e98f0b1da21d546018efd1972079499a87c70f961f343e888bd0f623c5c77a8baf1b693c5e65c85df180636d406885d90a9a17e42db81830942141c78192572bae597a77dc77717493bae0f281829dc7165403b85472701374e74c8ee31d321ddc5418eff01a23a846da412d8bc2069c38a812d27c9138e393936b1bd601cc42784e31ba53ba60f38ca2918712ec2c985e1034e1c5446193aa9dc71ddc6024edd801e33521c9c4bb07253b566da800f18ad3b1e3bd8a829d8b1dec3bb8d4c9d872b147f38ac69d8316d43af4ebfa47627323b3d59f0ece4e5a75bc7c90dde50140774eb58dde5622752c777171539a60f0819f1cd137e66fc80ee9d4305f47504ea381de08843bb8cf315a93a860f887cb117a417a62cc777187915c620181a308764a1a133c12719622d944b58ab3196a01dc1338c9503461c542b8426798b2276c50c821504ce0d42744c1a31d113a660308c569b93174c6e44e9780ce029a74ac75508593a4e0688eca937b26f49f24e898b2205f497e81f09d0b05f47844e759d52101c6ce4e6d8b2205f40e14e698b220fbc0be92fc9ccf28ec03089749cc335240308c389cbf01846174e5d964a01845584e579a8601846194e519662018455a4e4b99222dc471dc1930dd538e607e8d289c6b3c2c1808ed09c33597491c48938376224c2038eae83ff03c40f0890b03fe10e4a2543cb8c0a18543828568800f001400383ca9c2f3cdc00380090b95383e2c8817d25fa214a704c1e11a6937e655e8b5515a60c045964df399b232b422c8c3a8a5712e42954de988b2115c6864de7817e0d0c8dd4d9399c654746c949cd939a545c75849cd939a379a6f2cde51711373e6028d4d1ae3067c0f085d502fa373c6b84de7aa3634a26f2cc2308b22fda6efc71526ed376e1c383f09bab1dec5b74dd18dea119a6dcc21b1b711e2637a96691ede1284b2f8ef68d5b174488445fb8f121ab42fd4dcda28a449c0a28f8e9b93175c2334dc5827a050c7af4dc382823fc26e0ccb313f232c26ddc8930d1536e62ce93e89b6f113461445e78bce161464e4db5801e16a26d9cf1b0a8e3c9a6d8cb391dea151c77e4dad98fa33643588cd09b4f558c723461989b6553c30c4d9989961a1219cd20724360ce48d84d8385e246ba3b9c7731b0536162fe8d849b2b18ec18986a69b23019c9c285a322c20a226c4c1e51be5361630386a6873f3e5c7bc839f1f8505ae2bd858302d53466ae592b08ad734642b5818116b9360e90b8fd509b2483a6b3c0a92c0e167c02584f09abf357c6accd591acd35ee18982c283d30bc482641af835e07a26afcd5f1fe535e63178a729acf420c09b91ce9acb399c86d4d5fa06204f48264d59828604d484b4d5194062baa69ed57f014534be1fe807c98433ffc825855720a92aee55d8fb5206205048e74a73a5aa3082537c6372eb50a4e1498a6f23110cee539833a94f729ec8e891c1056a3ed246bc64711ae3ed240bca85102d348633f82c29a2f0564a4e4d11837e4382610d5c10ed9235e61091ce8acf2bec0308aaa80cb) (ReplayFast.packedGroup 6 0x1504997884f2506156c76744b78bb6018450d940502fa22dc45e8d451cae25342da88d90e9e43b4289875e88df08ac94a43f183f21c7c2cd8747076a1c7c0da83f108de166c4c685cb0b7217921e8c1f90b360f4425b8ccd0bae26144c38cbb220e2a345b88c3d19ae067c2c8888718aa10643568ca10f5233144e0807b0aee072466987c1146220ec9278c7e8d5b164438f926b0e8e33144e086ef00f61ab42ac44b783f20f443bc896b12de32cc8838a8d16ca30c42d4819f0b2212dc64a87a91962128c4438c49080e01ec3cf857718e621565188cb48f3f101c03d889b28b6072225bc59b131a312425b8c85082651b225bc71f0b2225ac4b7926b2a0e1d1c3a58cb10dde196c2518f6f00f637b443c8cb510aa12dc9dd46ad8f3e21f20c3c033030d11e62c686ac87b72dc460e80751bee31521e8cbcb08f20f440fc859b07b62dc45688c3d0f52331466b8547138210c44d388d487b72f2c23c83d103f2166c3bc8b6507b607f421889a70b521ea465885470946235634e847b03ea489a1edcc31111e4e841ed84308d3b189c0d6869d07825b32465c6ef1bd922a62a38543197d15de2ca89a92d4d15d60f3817288f32f2c0dd83d103f2166c2ba85a9197615342c885df0f5232c42a3807709461a7464a84470e2e068c2bb8cb5252a20c4115850308f120c67ed8dfb244d1a7638f874b0e8e16b632d86ef114d15d63bc81bb195e335c3d48cc5183a15d465081a3080615c4960836b0f7e315433493d30dde3dba2baccd7138206ec2cd871f131a27bc62a80a908323f2a28fc7a903f1133e0dd807514c10f6e169893d1b72018c1e093d32a550f4665983938ef23332103c0d511a907e634e89dd099e0f44077822903da0e4c11182070e12064c0fc8c0d17b6128c0c286fd0b5907e626789dd07a2088c10381930e1208a434e80ef0a9a1fac0f6839302fa0f6c25184ab26a621cc43e87d10a3e220c0fc85df1e861bf474d451f83ca05dc2e48ee483f31fac0fc8835018e14240b08dfb21d90f6e077854d1e363a1c3a886fd048650144398d530b923c4c7758ed6840f27741e882290bda15ec9c185bb04461a7426780ef0a9a1fac0f68393085e021406a83db18462fdc606875103ca128c4e88c1b0b9257a429b8539171237945e486a901e25d8c418882f0efe23942ba820687b703540be83db094623749a985b310f2218434f851e87b705f42a68f1b1dae1d440f283010b56354c3e385c907b51a761c98f2713ba133c1e880ef04521d441119383182a17b42df857f0d3a3a3c37e8243280a21cc6ad88e10b924f7c9448f1f1ca63aec76f871728b91a7607781ed1e1e16342ef854d045210bc76f80850602356c2e493df25123c7c7298ebb09761c5c0d183d9a8fe304a1e8c3d104f227dc1c983d116aa133c4ee93a107b21bfc55043d996922d0425187510bb201840dd817d0bf222f446c88a90e122b8c46581930ebe43bc34e93ed1f5a12c486490c121e600bc1ec48a9885e2cb404281e5115127de4ee839307a2089c1108df9154127761c984cf00c23c1c267806107260f4459c8efd2eda300c4fb89dd1de927de0be806113ee17242158f031b4e5e0a4fbc46903c2352a4eec393099e01841e88b3927aa38d46a5495783c211a23c4c06102fa3302255c54109465e0c87686a91f5a599c36943938f125db43bb84cf12ae1e243f580ef045207b437a839313ba27e425188bd11b229e44fb870909562cba4fbc42f1be202143a989f694f3255c267878901de07b43bb83930fd627744fc88bd11b2128c37a822902fa29e4042842f0e122cbe0c985ac94f31a7c76088dc93bb03bc37a854d03da303c82f940510e635542e48f151db21d4c775439381de1bd42a682291e22305c82f9405270621cc6ae85bf0b924a247908ebd0bba0e4a4e8c5410306217492d478987a209e426783d10eee255c4e893a10dfe2d2c5a189f910fa1f44551817d0f121c2471d8b168f1310bc5978789010927463bb8957099e0f441138ea31545255e267806107a23bec52c976d1b6a1ddc60286f520be50144398d4d10ce17249ea821f26863c1477b85ed0b7e06842bf94289267064c38486ea91bb128c454c17d0bf249742d5478983ca16aa267c3d1099e1e2445448cb96922a8458a8ae304f217443a892c8915b12ec46548a9957a323c6658c57150607b41148cc319aa1c2411184a30dfa2dbc0c981810b591e2676383d115e608a40f684cf01de1c243bb89c12c52088c0c98b712d5616b687793ff1bf60582267c3d1099e16b42178abd199632b463481ed0452175c34f8cc319aa128c3c48c3b1be6079c111938316de17b42dd819f0af621ec66885392bd203c463e89d1040d21ee27f8a788f13172466885410976232c2158dac8b5b133c62b8cb8899f0f447638483085e2bcc0f68dc90b521bd465b8777010a1a7c6578cc50ea64b144fc44a596b6309c63284df18c10f6e0c18f1287a31e244f1878911ba03bc6e4887b07a2064c38484a501a20f6c26785ad17ee2f6c37e81e5030a07e43e593a1117a446460645ad82fa42dca4a875d062a42d2267c4a501a203bc09880eb010a4e8434f89dc87b723743c4887b07a21294384819301de08842478177266a1f2c45e84cf17b637941ed44cf82ee50841218e2b0e1e0c0474d44a58e12064c0778c151d1e)) (q (ReplayFast.packedGroup 6 0x4cd43e588bd0a8e0344098859b0f1e50b47b781710dde1f249e98bcd01522e4c03c800687ef02dc11381ff077e02d41de824301de151c241878f094606145bc842f16fa033479293c92f11090e05b81ff077e02d444480ee83ff07e494a80b5077e147c1de80b703f2166c113848f084a090c5c081e10dc2282499a8c0917c61f1c3e4871f07ee1cec94185e50e1a16ec373961103fe5162121c1f90b3602dc05a83bf0a3e090c0f08a09266a1f2c45e80ef143639a437780750f924f4c6c64243877e109405b80b501a2147c1de8d1d02f607c43e588bd048603ba212c0b7091e089c1df80b501a21764098851f0bbe0ef40fc859b085e03ac07781f50a9a10945c08bef131e11643e3905708d2141c82c44258b2205f40f887cb0f8222f450d86ef0f924f4c21283b506023a7a212cd2b215a339205ac1f9252a133c05b80ef016e123c1138131077e177c1de81f909061cb42a685d50b1a16c45c1900b03c22f542178bf101d6033422c979909c240fc81987c706ce4a0c4168469084a242c9fe8e950d1e02d424c45b1877a07e42cd80771cd216c469c45b583e2497412145b19cd2079470788b703461bbc3e48d2c899f147c0fc80b7099e471c60344cf877e147c1de8d4f03f202dc2cd80ef076a23ec5fa8eb2877f0efc0fc80b714be133c8e38a86899f07e426792948b4b2ae443d8ab0899f07e405b83bf077a297c552819f0a3e2ad42ca859b0ea2133c5568ab108b2079c314855b155e1f543eb873b105e1f04553807b28bd133e05b848f03f20efc1de8aa5156e147c55a842f156203ac55480ef03ea11640f3855b09461f548ec9057105e0bc474a43bf83f24a540fc80b7044e0efc2478b690a3e2d9c2a383bd16ae03bc0fa84a3244e11645b143bf816e089c28f81f9077e16940cf85b10262166c07781f5099e01dc2a384a3279e25744af88190a35133e098859b12e625c464393cf1032133a2d8c5a5077e02dc24782270262147c0fc84830b3610bc07580cd01de034c4df813112e625c4652881908b202a42678f688b4b0efc05b82270262147c1de81f90b3625444a78c3300ee151c18d881913aa146e0548fde89fb03bc0c9818109550efe28f83bd016e32f461a8077033e0efc64493cf01dd0efe0fc80b70a3e32f42ca83bd186a123c098859b085e329c0758c6308b2079caaa87d50fae20bc3e08e95059616941df87c927a632648568c4c88d31d4c23444f790f216cc58244b7921a2324a4d446f981202145f784ff059a2212234c1e510690fc62678a6100f22d9a1e8cab5194a318465f869f01a60d7c166890d0606200443243bd83f2166cbbb80b68707497499a40b788620f4403080b71dfe07e42cd8f0907060ef43d48ef707e25db459d43f180c235340f0869d266a3ac43e381a725062734a1343bd80c235340f0859b180a373c742940508d21bbc77b87470e8a1c7c3418eb1080e36921c1c3d100c202dc77f81f9151a2cec7848ad1180a05f43c7851f1ded0c6e7d696670db907064878278816f10c41e881f90636070456891070f520e0c05b83bd0ea207842a685df00c20fc438b81a708be282491b8e510faa1f5c2c68e292b5a216459a84fd09721ba21f8c1e100c22c6475380d1266a128c2a387cb0f9a22f443083c19ede1d7428d43bda20e1ea41c180b70bb601848838acb0f52395c2a38931129a1e3c0b883bd0dde3dbc43c88bd10c24efc9b743bda20e2b2c3d48e570a8e25349e98fb719c622fc03c84a909ed02de2a685df0bb601845998eef1d5235142c687510e2e48dc0d381e108be0f5c3ea94bd0972220405b8ef883830c6c1e881f9038201842cd85e50b761ea41de8b7f17c22ff45fd8c010ea2078491b858d0a9a195c3ea83d70d5238a425c853717fd0ef603083bd1cc23bcc5228ead1492067c91b8595110e1f5c6d087c1080e58d21dec06102fa0ef41e081a3076a26544cb8e571fca101c4438ce28783018469489571d4d0ef60308ea91a8a0ed622f970887070184730827908ce3c5c75641c186360f4403081f90b362a3428f81c117f624d449b8c01152e2ff4251858d01a2151c1c1867f27a61bbc381874b283e15b45ff438397f62ff454b85471802128c0548b9700f23db49ff8fde83832a34030859b0382119c13c8ead1de60e0c6d0867f27a61d2c33f8061148a292498443838b2a068c38b85df00c242b485d87bd0f7e39143598503266a3c042d892d68383070437781e3943621f43e8817d00c222dc0f881e51d2639720e0c17d072e01849e980a911221d147d681e307660ef4030889102fa07041c1878f1c022b6c2038b18870701847288ea701a23a220e0c17d0bb601847548e7526663f047ca86f10df607020f1cf771ef639d42518ea7080e366a0e0d3670382078c0f287bf07061acc3db81f10fbe23dca9c431b83f2166c38f874b0e8e1c041da83bf07820fc4bb681ad2e0a561c9b58a9f07e60af403389b9050e0d04219926b05aa12a418d43f183f20f441f8871f0b361d1c23783b50dde1d2c32d80610bca49ac4c685b90b7612dc49a893716fe30045fe8bfb2a0e07847b78ded10e62ffc9418a310d7257442e544b78b361c7c93589ef0bca16e43a383c108de26341da86ef0e96196c03084b708ce29247308a451de63684a83807b0b6a3c0451893bb0b0a172a2dac59500c2) (q (ReplayFast.packedGroup 6 0x2d40b7877b195a335463e8cd10ea6079c10c416f98e632d45b28ca30b52576c3a98574819b4b442de80072cfa049cb2a86c52dee10ccb4f86d904821c8435187050ad24b52034c0072cfa049c05b80b502de0c044f480690b3646449b4867f11e625c44be897912a601e41234069816e001cb3e830113d207f4095816f016a01a4217848f01d6033413342e5894a2aa2066c227090659f4093831b01de03341e581b70bfe0b9425190871fee0bc483f426787a231d20c7c1e70a3101a605b81fd04561674003967d060227a40b780b50bca01a40c7826680d316f42dc859d000e59f439381ad2c9a561418286bd09920fcc03483b327e10c06003967d024e02dc0fe86c5060246444e98aea860305bc05b81fd06010c2e05a80b7000e59f40c7c77b031d0c0600386c52cfa049c1808227091e0f2c36d86d90c5e06da180c0070d8a59f4093822b086616742f289d30db61b642de87e30d4a1a8c539868484cf32e45598c95196232d445488c282df001ca2492d10b7a001c2cc967d016e07f405a81f9025608441158433012a5a7c23b89270ee205bc4f490a52146143c289875d21423fd4afe90a6831f32b455e856f19a105be35b85830d4a1b444209536812b4b442df85bd0b721664003967d024e1c9c0d6964d2b0a05bcadb86b7012a1e8c0c78267203e0c5436e426786161b720c7d5b70d025b6c1c385ca812b06b40c7809503b5084696885bd000e1664b3e8127044e123c1e5876f036e160c33b861a83f34b442de80072cfa049c91e96570d8a10ccb4f87250e42274c10840b7816e4a5405b80b5000e59f49d081f9187230ec61b8c3313aa174437a84ff0a8227e46f6963910f2196c354886126fe145a0fcd3a1000e59f405a88b503f24d0c2f685bd0afa0c6c3b686a904ce2f1a134cb6f16da2dac4f28b6684cf1dec66a8cd11986090e2518541228107e600388b52f1a4e84b3e80b515a207e465c8b65192a16a44d78cb51962068c38a81dc83f33754003978d274259f405a877b157a327c66a8cd113e2330a05bc0b7043e253c4a88007217202dc10f822910fe30c205bc00703f202dc1218c3112a2253c5064243800e166c45a896f12d64da205bc00703f2166c05b821b0486120c00391910b36273cb3e867f0cfa049c5c39369123223cc4b889610ae22592121c59b04d2001a0fcc0b5000e175c121888f03f230c46178aa5187610bc3a98c270d3e59f461b890d10c2236c3af86f501dd07e605a85d7000e22d42198ab316ca32e42cb81f9192a1c540d183010b7a178c2d489af0a9a59f49a68cb518e6113c13385dd06fa01cc03a882527710df607f8543081614043de87c3103a219c3d88ddf29360cb40a74301916a2d9464a81a31972102c55988b516ca59f49688cb5196201dc2bb84a31b69090e241843310fe02d4003821b0ef62af46568b6f03f2327c20181a3087659f41218cd10b7a4d3466a8c7d0b220d9407f8571091a330c41b883b10ce1f04b3081c9215a12e4039940718a5090e0d184032cfa4b446688cc300ee15dc10ac4a319a907e6003967d024e085499e89db1432595411b865300d6285494c8757295e092470240b792a2253c9b440b5800e25d44bb90b9016a332c0fc93a1197a001c05b8c350ef632cc65384670b1e15349c1967d0b7a331cb0184bb025a32620fcc0b5000e02dc61a877b196610bc55b8c63194e26b463b80ddaf0e001a05bc8b501b902d6003897512ee02dc05a822901b902d600380b503f222d4113848f12ea25dc55b8c3516d250ec66584df2cfa331a0fcc00712ea25dc06e80b7a172332a05ac007016a22d42178ab7197a30d46538c63135a31dc508923c816b001c05a91910cfa32f205accb30ef6332a003c1f9252a0c0405a83bd03f202dc2cd822704520df4003824315aa2a8c58b81e10b2a188c491841316461cec5704243844e08a41df83db01a217640f081f70f9a21843e588bd0a8e090c07743db81a2089c2cd8b8b1a4a01dc9a583fd082634cc39d8cee877f357460b8b4b1d2207842ed819f00ee16540bd8422800f0df426580b7091e08a41138301016a0ef40fc8483085e03ac06680ef03ea36041df84a30e9e415c0be8aa317162fe40f08451000d0efe1be80b70452089c18080b5182e16c45a5437d816e08a41138301016a0ef40fc80ef0f5235546078b431db25c24734845109c90c060fc9295016a07e405b83bd187a089c1148b71157e067c1808c9101de2dc47f393cf07b63282180c0b503f202dc1148abf199a10bc63580eb01de034c3d48cc503ea270461f40b583f24a541df837d016a02dc113822907ee10940f083011522378c0774301877e10941fb80b706020f04077442587ee02dc1148227077e0df418080b50a3e0ef40fc859b158a2a240bd80ef15122b142518ec3032607d439d90d508262b021fbc0b70452089c1be83bf0602176405a851f077a2b3454c8b0d25a62c9a1e0c1e10e690df60fc9295016e07e4077851f03ea10bc18080b5077e0ef4241859b044e08a424780eb019a03541be81e12d121f1c94192370782128c46e905708b22a521e0ca991d6e2c6a1becacd0f422a22180c0b5016e07e452f83bf077a2b3c59480ef0602471c54d424389460f020ffc37d10b902d60fc929503fe0efc05a851f03f202dc11383f703c2282412180ef000f) (ReplayFast.packedGroup 6 0x249c23b85830e42429c38286772bc504b6233806900c2001cb3e8ef92eda2ccc01c81bd1d9616740f0858f0dea212c0b8812d1dde2bbc2a28ea90e4e06b42718f0d0cb619742e18d9d060a1fca096c58f0a9a01a403080072cfa3be4bb68b3301fa00e40de8ecb0ea617840fe85db03f23904095809508aa3aa423b812d1c22149485142678bb659f4030800f0a9a163c1338cf317fe2fb437a84ff0ea656a40f1426783c20184103d2ef17f9071e03480610bb6001cb3e8207038e5db45688d471a6a24c473081e509fe17742a6846925ed071e03480611b6a081c03480610bb6001cb3e854d0b1e071c5ff894b17da177427f875308d2078e3e3887311a615643af8515131d071e2a6820700d201842ed80072cfa071c6a38d3520be177427f846910e5071e034817d0b1e018401c81bd000e59f40f19343043e1abc2f693d50b7a15f43b686a920be21f43c882670816068c2b081c70cb601cc36e831502c1099e75597831d4d078e03486f503c5081e03480611a8a081c108cad117f9081e03480611d960794977846682ef35c4a0297092926116c1fe8e26807300e421a40dd837624ca01cc0072cfa00e413380ef040e03742cd9191252a0864992865b0cfa089c49c88cb12810376034817703c2081c06e826701de153401c80d50bb2001cb3e821113c62fdc60d830b181905de103800704ce22d40bb92950432089c48e417781ba099c03480ef0a9a001c45a803901aa1764b3e8d3f02ee08446b08d5306171d4c34f854104b1081e06e826700d203bc2a680390bb2001cb3e817d040e0784a0283c10b561bbc3e392bf04223b5cb4b8f12840f099c0778007116a00e4b3e82070b36464410c93250cb619f44cc88cb1341081e06e826700d203bc00388b5007205dc10888dd1aa50376133806901de00e4003872d0422037418589e303c217842a680d505da59f41039383045216f42f6923d0afa1dbc21c83b30a7e27e45f9883317890ece2ec846f1781081e06a86f507662a746048547040d0ece29f86e115310c2e07780dd116a0354b3e89e3170a14fc5c0421184224e82180c06111422ce217ac06900c2265410c8d4a838301840e042698a8612da06ec0d51d4100e6034800704ce22d4077803901ba03ac13482f514be242410c42f5982a5db45a4426984ce00e4134800700d203bc45a80dd01d613844d687c725064f9417a92952e02089c5e142f5982a5da475d4269800e59f40938edf145642e2075c1e12cfa501437783ef0f8e4afc9418edf1e3e0c3c9f28e532caa3aea06ec0072cfa049c6ad899d217100e6133806901de1534003967d0b1e09a407585e1007203743a982f527065db40f685bd1822301cb01923d09762f945e18715034e0f6217ac5e12cfa2a6c5a282272d2a4e84bc38b1d167a2bfc38a81a709760f6206ecbf12eda2ca201cc06904ce03bc13480eb03c2163c37a872d0bb60bb4003967d019e138442587c70f961f440b89283117a237c2ac82f50ea653e4b3c875f0602037401c8a291c5d0c060038211044e1fc4b2a8bc285eb2fc476d94f50336317a075c267000e22d4176967d00d22e0c6ab82272eda5e1c0758acf1a1e04acab980ff06be3fc2134c007116a01a437a905f02fa501443e94711a71099e17684328433001c0e2d67d024e42e205bc0b71d1d05be7f38d2c816f3a0c68f8b0f17aa137c7454069816e05bc034800714be5db445a80ab2c0607b407781c503261c24114967d0bda15f43b686a9043209a45b442198dd6332c66184fd19a107166478c8919022d7c64394990dea1c540ee967d191502de0348007016e05bc0e281d51579071600380b702de01a40559603116a59f491e81c503ab283c2479294838b30ec6568c9f23ca1d4cb7e8dca816f01a400380ab02de22d4b0180b715622ab4552947d155d02de034800702de22d40559603038a59f491e812b0432099c0ea80b713d235fa05bc0ab247a59f445a872d186e30a437b854301fe02da172c6691ede03ba0eac06902de001c45a80ab2c060714b3e923d0432099c095872d185e075465442679856320c64585e113d2175c3a984ff1c2215340774219815648f445a967d0256580c3968c2d1902326c0eac6f713d2150c05b41c59912329c61a947d193105be0348430816f1c2485440b589461744456406980d202dc9d080b5000e59f494a976d0bda17ac2be85bd0eda1aa436286b70d7a09a40b7842f01de580ca6581d50dba021434f8219038a3e34aa98d3a84330584aa982f483ab1aa436886a70c765cec142893f18a6312c4f28c4e82df01a494a80b72eda05ba05bc069016e07f405a80072cfa4e8494a83010b520c2c21780eb04325e1c0ea89e90256099c2518ff7010a034c2d24219816a02dc003967d00d24e8494a83010b520b9410c8cac85cb02d403493a1000e59f405b83010b524a5418583b3115210bc0fe82e50dea1a7c06988e301ba099a1d9c5a515690c2e2e8854d197232d4651963d1b810c060349295061509064908401080a314a066d4cb0b0101a605a80072cfa049c0348229044a03340b7859b0e3646449b489ef0cfe007c00b897112fa25e44a98919014e128c2a0807b1fbd05be06680b7000e02d4b3e816f195a335410cccc310f633420b7c77b196232d4651887b0b5103360039449016e07f406680072cfa)))) (q (q (ReplayFast.packedGroup 6 0x458414280a9128e196c9c487d726b609945e08bc30fce08ba132d161050a0d8c1329188880f068c2038d6f072247021fec9b508d102561e2809507fa089c1108519000e1ea40548df50dde5184292855b00ea001c2cd87a90e3e1d2c32d8df50dde51842b88c7518ee229c0774571800e3d4a2adcb6316ba2d5c5b48b6728620d8c07d854700f24a12292ca87154a2afc55b8ab51562156c17287d48a330f14110822707fa02543d485190152166c8b085250ae22d8464c8c9700ea1cba2b8c0070f5214642b88b6916ce15d62a3855d80f20022292c0a9050a15d42ae8c2d0a4a31bc5b08c99192e067c07d943500ea151c942455d800e15742b8c0750ad3101c7e3455d96ba2d9c1b1826500f23e7228cca87154a2afc5578ab52916101c03d859503921ef4941855b15610ff61e380950e36166c3a592bf078a0884113800716a24a4c2c081478f0e0ec49b4860d183e563204ac3c507fa001c1138221092210e44f9856928c2157455e8cad19b231f461d888300ea177c1b185192bb603ec0f387d50fb21ec40778147012a1424665455d8aba2bcc62c85710c8515a64f98569157a32b464f8c3b080e288c07745698aba2bcc62c85710ad115d62ba8ca087fb0f1c0038b51078a08841138629077e10e42db967d118219841fe8c9f18fa127c203836321010ff6a4593150f7a4a0c40e9555185a0ff46144661995a31c4617841f06c603ec84045b796c62dbc5b08b5d0b6e2d5a2c3c1a3080e55242c389cb159d0e461c88d128c8731fc61e8cd9109a32ba2bacb7118fe30f42ba840708b649dc3eb87c110424c1c856462995622a945578aab157a079c2fb4623833e1f5c3e08e6c8c3703c416945f78e2a3ae22e1cd3f0eee35022dbd71701f6208a2d9c5d520be1bd43a992c48b632a6454e8ded15350a9e43b82a716250ff613283fc8b572fac3bb8be88b4b068c38a86f503b91606012801701d214822bbcbf72e2e2ef22bacc7f04ca32822b8c55b033e57aa2b4cabf19422dc40d392a08ac332b42aec777195d149e5528abd156251f45564525955e0d8c637451f8eee348a28cc19f00ea0d8c07d814f0f561ebc94187c1286a4c5466c44fd89fa14060778193282513f65ee877717b51396676877719dd138e48b8ad489c32e843bb8ba2899f2e2c3bb8b88899303f4461419982fa066225bc5910ab90eee03a814887230d8c569438195461ddc550431f872228ca18ed173102a0e0213ec3bb254e07ec0ed425585fe473a06fc31f063a095406f41fb803a07ea129c2d5000e09541298e650c2e0814170901d063a09f496e44ab8092011c1c144a58e060e0a24ec07913cd1266bc1957502f108ce1198ad7086905461b18150891f244418f448d8c1228d4211446f809e03a2234c0ab2479110626b8eee886b1c5c22e97748867001c2ff87b28863033c0f8442f8bb611a2212c2950cc1108e00394e0880b001cad34401800e2eca05ac54101690ff62058dde87ef106444943efacde38621edc06114850f66159864287a3001cb0b43cd800e58321e5c0071c990f260ac8740878f001caec43c5800e12521dfc00709210ef60778e6087670d0c50a43ad800e0f221c1c00707990c5e00383c6862b001c1e2430b800e572a182c14115b90c0e00383ac840b081449242a1854240a2180c00728a10bd6003963e859b001c9f54267800e5682119c45d0465090603082408433001c12983cd009a0c5a066ca2908ee03320f6d32b0e8a19d42b641d5987a01846a641c78e46376a0e0c4411bd106f6381867a82ef46548a682a91f4505be2288ba8825b1b4443a40eba9963a3206ec2cd0d3e034c18187fd0ffe20b4431929f0b66342204ac54d0ba62202034c5bd1e1900e64bd9404800f02544f180dd02de001c03480390156025491e9603116a59f4077819301d607b40968177182a2f6c60d8c0d030a12aa096c1ed1ab6348c6b08b8909fa354a075c0690072064c04a80ef01ba05bc00380ab247a580c45a967d01d604b40bb8aa10dc2306a096cd23030a04b20b7c09500720754003412d82561c24569870f093a419a075c09500d203bc3f580dd000e00e4055923d2c0622d409680eb17aa2f0c54d81850bee2fc2096cd1f02de2e0a06ec00700d200e404a812d0e5a02ac91e9603116a59f407781930e1206f411481ed063617b42be876d0d5203740f08cf30dea07040c28d7321e2144487741c197ae58e45e940dd8e5a1c240c9852701ba2e14b1c8b80837b163c0de8cf320162a443708bd6837b04ac39687090326149c06e89fb16f2061483340dd8e5a05f406e889d21b104b600380690072025445a80ef0b1e04b4679900b17a904b63968d1f01ba2e0a04ac431007300e46ec80072cfa01a403080952322086432d867d1cce28dc5128a3f148a12ec25185410b1a07943a98e2910a2137204ac06900c2176c003967d012a3bf47818ed10bba13fc0de82f506025db409641bd80d2018404a8efd000e59f478184ff0bba3b442ed8ad1025b300c76e875303ca15342db87d107dd025603480072cfa071c133976d025a07040038069038e0184133812d2eda07842ed967d012a06f47788b3503f30e0c4fc41bd8a9a018427f86e1164a2cc4ad4887313f102560038069038e018401c81bd04ce1bd4bb6859d03fa59f496881f90b7a27d409580952d3e) (q (ReplayFast.packedGroup 6 0x57f41c1439189ce13ac2c443899da201846564381940201844ae436f937601844a9435399c60184612427798e632ec2308c3084cb15ccaaf9154849b068c3cf4015802a092611483c483e719a435981f30a1617e211fc1e127c6520a10cc623290505be339827682cb2b04553874d151502568e0873d23a1023e03b8b46803b01dc1174015802a001c04a801d04920f14248898d044e518404796010866099ca6f82eb1a05023e1c1831712560f941f183e1008e4a8a00ec0ef002a001c04a83c5078e12444c68227044210e4047850109fa0074b84851e811f064c384826513e61bf40c090e4803b3a6c69293a7162d005604a808f0492001cacb8491044e08841e58165002a5374a6f801d090205bc3d493b682df0924160834124660f3200ec00716a21c6c5c8957f276d00562cd8381037a565c1108227000e12441248315080a0e2401180150056185c00e848105c203a41e6401d802a00740038b510e3634f45c84165812a001c2488439011e565c110822701de05945a8816f02e20864377823f049a1d3450d887d0fa2214c2e1424d87fa133a11fc5d313e6522c2b084b7116621cc94195551876102c6164219849224ac10c8047090d05be124840504ce0c0c01180152c4a1e2a0b2c09504921234acb82272e760c0ca6e8b91028f1a049db40b78bc22624aaa408f811e166c04a8007092a088424880b7090219fc29882e50c0605ba05bc095011e1c6c298408f812a001c24a8221092202dc24083210872089c14682ed090603bc3848193028e09941d6808f2c3656d41b7880b253a0594125823f06a64f1c36c8313157508fe2618d5e82cb5d2c11f90bd22f2155c8c0408f800e1a042cc86dd011e1b6c0b28d5f1e9235ea0a3c007049902de0038b51012a124421c84950442089c0778709032659f44608391028e0eb4203961b016e56d40688c2109875df43234407800e1a0436e86db1abe0c4c56f43ad95225c245624147828e30ac5af8c81191e31b407d840b0dea42421c8c1930e1203bc28086fd028e439484f856b030249a21c0c6732de50b9678e874a849b1c240778501049a27cc3bb8fe7193d09961268777191d023e04784c2849b392c66c416f8e3219fc4e4832f2e421b54126834f058505463a88768829f0e0c0b68316828f149c5574095828e05440a78147012a0f140038227044205bc6fa86ef01de09945b9958919c109963a68a8b171e2e54a058b9a82df001c2488439028e0f141108227029e0f1c04a816e829f051c0a7815188c60efa0a7c147078e025462a8aa7078a3104113822116b230940cf8ba7286a1ea46fa87d5189a312c37782e4828f02541e28007044e08842488439029e05441e28095044e08840a78147000e124421c816f0f5209940d180ef02fa5c245608ce719ca4d4c455873084cb2dcc5d18a8b1e2e2e6a0b7c4e502de13820a3c007092210e40a38151972605bc66f4147800e16045a88a03028e59f4095815104ca2b046748cdd19da03fc205908a84cb001c248843902df5c240774151acfa2dcc5458b9d0dc22e6a0a7c007092210e41e28221044e02545538c4516b230940d1815118aa2e9c3a887a90b3631340548a61189645842a380090a8e311438b8c41050a50d407d87d90fba1ec4476814f0ed20cb47d24151984a2d644aa8aa7000e1604b3e8b51188e04ac4f4814718a6165c205882b210205148474147800e1c6c2cd92bf028e1d2a04ac00702de51841e380ef092210e41e28221044e0254132817d2e120e043d48df50dde286c43c887d0f621f444298d391592342c0a88d368703001c27180750702170caa183911f690e06003974d293a588c6af426582de0f1c0039461078a0884113809504ca2a247528b890f5202a40fa851884cb0f1c00394610442089c132859b0f5237d438f874b01521bbc32d80ef07020eb42038bc317821f9c453440786c659e47da80d100f2301a1d6cbf117de1e34453438195362a6407781f5094647348f782af1fa5099600383811be233e407d83632cf2420c06395c5290e395455d422f8baa05f450d9259125221ca0b7c3c50442089c0038095092210e4117816f01de001cb8483ad0f5202a4132865b14f50eb607784e300ea156c29285c282df001c24883c5044208bc2408439044e02540b78a891d4a2e243d480a91442281c004416f87fa1ea4054816f15262f942ba8be282df1ea4054859b22c2078400393890faa1acc417816f075a263c44c80c715750eb65f88bef0f1a1cba0b7c1e127121f5441786b311e22a8c54a8751268e214c4c781df152205bc0b880c706f20eb468c82cb0d460be21fec1e10b560e049c487d50d664cd460b8777182908be003849108720f141108227012a0ff411780ef000e5c24203859b0f5221d4054865b04c9101e203855b9a4e550c698422f87fa0f1400384912cfa23041108227012a59f41fe8007092210e42ad859b0f524afc43a80a90dde502432d80ef045e16c22adc0070ab615a45c48b7b13f629fa2b4c0070ad22eec1b180fb210515a60f0800727121f543eb86b3104215dc6ac898e8ab72a4c5448aa1142629fa292c1a31c1e03ba132c17d04ca01d4b8485691a5a2c8469542658b0e2c7458d83c1158d08be132822f0a332ddc4d58a0706c63ee2117c1e1045d09965dd8be30fe20d8c03c8fb8845f) (ReplayFast.packedGroup 6 0x3afc1c78120828f35f40bb829722dd04868f691e7239645dc8cd828f032d000e091841d07ea169c1a18347022a0484363800306221bfc16082c3028e0b32188c01504561bdc35281d10599000e00a967d1d7e001c89980152cfa3afc146822b01921b6418d87090622000c74c89c6883b0fd417086c7047210742f38723068e0d0cb7186588007416c8ee91832452000c9154659868e0d0c36385370b764abc2f244c5a09248148bb8003240d1076262841c8bcf0b5415586790dad1076337865887eb00540918343068e04543638239083a1b643f2822b0a4a124c95785e707e91f9629284932c4d107620e85a70d8e3174bc88c671bae108a20ec0152cfa048c75f8347022a1b1c62e86d9002a0c44bc88525095e1a14a7885bb0bca167420e80a90fc9169e05f86c70b4e1b623f2d03f1f9247f45db91fa8b4f169c18447358c761cd23f1c53d145a14ea3efc37f161200123e6c06118ed0dfe5848dc481bf192406f41ad835a1c7c2d1837e881f0184208840f16dd1f2e2b6815c8f9318c45e74425a3b640cc8af842523151f0e26580a68f7b09e459884a316651ede197874a8007050c01d862d0a2208b442387e500c24ab400147b389aa187c53347ad827a04dc7b1474982761d223d1cff9028a370a3d0c6d109d50f1e0e083c681af035c91a479fa242404c09a90708f1b354436d478b8bba5d823c3c06116e102d635480b48e9f1a4c293474da7f602d4434875d14ad10c60be8a1b24ba10c2261c45519f5126627f89eb0d36126213ec727035a00a4b8785a30986595443a86b70c4e3fa47b5827d0b951d265848ff9026640d23a0d209235a0bcc8e542e78d2a0b9a39ac6350dad1b3e34a86ce8e63472c82482f123591cbe30f84d905411c3e37892788e1b067c92c42ed90520b8a010c2ed0041049e1768914810b049c04245818b02021237dd4870109123e24780848def56f4042425384a6021200ac01501091bc61768d84886710cc04240cd85da0332075c2ed01d51bae1768d968d7b0bb47c946ad85da5542353c2ed2ab11a963f980848d4720fc04243d187a20212350c97f01090f361e68084865f0cbc04241cb85da072a18cc3190109153e2a780848d3b0bb49d9468f85da40da341c2ed1bb919ee1768e308cef0bb4816466185da3efa323c2ed1fb9190e176889e8c530bb47cf461785da3e6a2d3c2ed0b4d0c0e18180848c27341404242d585aa0212307c2ed2595182e17693168c070bb4a6945f185da50ba24dc49b0109173651780848b870bb4b9a40c385da030a2b1c2ed0ac516deb2080848b630bb4af945ab85da57d2102c2050109119623280848b0f0bb4aa9457785da556a2b8c2ed299515b617694fe8ad70bb4462425785da095a2b4c2ed0be1158617692a486270c4c042424b84960212130c2ed04c10c1e1838084861b0c3404242e185c2021216fc2df01090976176825c85c70bb4171455b8d460212293c2ed0d4d03b617680ec85d30bb417442e785da0b9a292c6a50109038e071808481cb03940424521ad5a17921afc755016d006600c808481bb0d7c06e41eb83d600b228fc4e10e91146671295b518420bc48618557235d142e557837b15610bfeada8c2105fe438490985572449140690c917b05fa473a122d54f048913f689d90fd05fa447206fc6950555006600c80de823f006408f42538032094a0f6c01903d913ae00c8d7889cf006468c44e580322f9a070c01901c1138e00c87ac81e7006407944938032124a197c019065d138600c92c2836f00640db41a58032069216ac01905a9024e00c8092899f00642b644c38032445a25bc0192165126e00c93ee891b0064b90448780325b6a240c01928ad119600c95b8889700644674415803222ea203c01926d1100600c92b087f7006496a43ab80324aea155c0190c2d00b600c802c852b0aac14a9024873345f453891d086830d041434265802a0994042438187f61054757420b9a8a018461a41c183825a646a6419787321a82093c01922c20b52014c1270702001c11a8029002e08ec0cb820b07550ff60938a4f00c226121f2c239046a1484466420b8c2a18143864127800e023e00a80850c2208e411a86050d4e4552015c019047251ba013cc6d00c23882010c4230802488412e40198032049cb3e844a8033009c0038613011e180c382860f00325db46da86f5149a005411486a7047900660138021024e3fac36388ff011e27645688a55003236d437a8a4d1226296c4a48015010a0d7c1054027804e049cb3e808f0b9a29a2013c0070c26023c3018705024e183cb3e8027002a0214353869f2449009e0478e03149900860478dd114d1006604780190056009c01089830dea2b921b6c43906da249a047c08f140639bc40f80f1220e297c2258a3d126e29444cb896f1492177c0f093a90ea2039e0f987d481471184b84408f87ca0ff400c802128e6028c20380e7024e126cb3e844b147228f4abc808e8897018453a43e581ce0f92203c0e707fa24dc030891a87cb23d4030890481cf049c1f289d9077e183c00a802705ce0064073808507fa182c301802108ca0a2c7379473041a028cac9825d1091101600382f887fb4a5410d89d9024e0f963638fea87c73b3c76484a31d950f1e1e38d0b1c7a113471b43c7878e1124a9943c79a82112c69a43ada7da))) (q (ReplayFast.packedGroup 6 0x139a09cc5430946179c09f813903fe496a091c1230c0904ce43c89c310f22184439886709461744b3181330341191e2518cce8c0b1b1c3f140db81b65b9a2f3c247026a11e2042c67f037a4f4c38089c9010a123224fc49f169e2b4c0818b028a6b0b5400c44eb8c0a08d4308852722a9133e3348739143512c63bb8ef4884b3bc40308cbe883b0d2436c43f7948231ca1f8c00f19550c46098812500c20fc2117c0491575085e34582411b760fdc60142099dea0184661416b89d61b6a092c891144d0076064816b063659f40038125252a166c9d8821b0b7616fc0c982090b0a160c25f89ef05ce1954188853b042e1aa421c90df003a1ef486e401d8caa109437e801d19622fec77b875120ca04ec117401d8a8e32cc77f8bfd0ea20072188c4bf041a14d486f841d0622109623385471de510766b28b3a86230c44659854719610c466b28eff0f1e3bda173c193190a2c2c73e8e791cee23e43c4854721d908260648125252a4ec42dd85b90b3608e4323853904121624267832f052b19d436e4125819205ac18d967d000e2b44092416b8006005411082e6824b064c38489c7083a03ec32a90e481f71ddc73f40c9863659f40b580c914ba032418d85a908ce04940b5823f01920a5418d80032cfa3c1c9c28e451a923c2413c8ef308fe4b8407d80d108490a5618d87a91e0d032611f859d02d6049418d8003062212c47be8cdb01921ea46b5949f011a17f46d182871672352c77e8cb91c8e4fb45ba80d101f63fbc14a8ffa89630c4411f816b024a0c6c001967d09623bf46a28cb31dfe39049d881e10ea211849c285bb0bce3aa2258c31102d6049418d967d047212c40ea8cbb16763c2c77b81e101a24ec4a1685bb1d0253c4938874527761002258c311047e05ac092831b00061d442588afb15962acc59c846103c24ec49c285bb1632179e9388717034e1ba2258c311047e05ac092831b000659f42588c311a1a352c4988d43129a151c9c2847f1a5211742f344b1862208fc0b581250636000cb3e84b11c8e31cc71f80d10a8e128c9c2847f29e6179e91393ff20b112c61888dc9047e05ac092831b000659f407d84610bce32e4658854709464e1423f90a3244e571425845e788c203ec0f080d1104e242a2d3c4010e8910962a390a329ce4162188c16b0636000cb3e87771c92075465d8eff16760344b3c8ed28057018c015423f82d60c6c001967d04564a546da83111e162ce46a58efd1972391c6018dc908c203440be823e86230c4418d816b04564a5409280032cfa10942d385e7037217b432cc5bb2d69179e1158425017e29ac40896231efa1b2c4a381768b4f169c05f8a6b2c461a8c38489c71b99169e247949f0ae71e7c2b98fed028641aa2b9c13d2e9d123e366912120e204e47c544258eee2cea188c16b0456000c173c0c30c8e07ee2bd85ec82d704940018007002a030c32380ef0af6131c25f85ed16ea089c29d869505ce004ca6f84b12f3a1b74293863b02d618dca71902f0e6e401461041258006049400a80c30c8e131c5ba85710a7504960018007024a07ec18880bf2b8a123c368857286230c442128538883b32ec78494111d010c462c2812503f6001c188848f0026259ca4e857b009a17b40ed822a871f3bd41bfc7771ded0c4636887e283f704840cb4125824a18d416e967d04720c441bf804904020e3c0fd925715e107ee92981fb0d910dfe31a82dd063659f40028acb156607841bf8a59071f08e42cd87e30d2a138a1bfc8b11616597c5988de304f10c4633f82bf14b2001618880050fbe1072092c003017e049218dc31b00060e3c05f837f024b049403693bb2e7915ce0b384258b7606e62f281b90bd50dfe2d3857300060c6cbb6837f24fa4ec42dc86750472133c2cd8425063659f400389670db21a5429a84e50b12066c030877916e2335cb948c90872701841c945a780060c6c05f81cb05d915ce001831b017e15cc2b681cb0da515ce2b983090db915ce21280030636131600386fa8837106c20c8b6e884b0c6c001838f017e20440aa967d252a3a621aec06110fd0c6e001831b0186494429c857b0b061de4b3e8061000e31fc1ae877b19b227bc66b89c123990c6e1c780032cfa0fd418d8e98883b1eb47b843f580c2544c6db8c7e86374ec42dd83f5097e0c6c94a872d098e160c1c78483000659f4003841d0ae60a344c6867f15ea11fcb1683091e821314212457380c21de463f8b7118aa335c20c83611382471220ec061090608949fc8b870ef2075463f8ccd157e331407d85472111092e125896687eb14e42dd93b106fd0e3e2e480032cfa0dfc94a821b083a08341c7857307b601843bc8ccd19ae307466289c107e915ce0308a7c883b0dfc9d885bb29e24a5410d859b0b920184b3e82390a76494429c86950b0629f44f780610ef22dc46668cd7183a33144e088af0a8e32447ef80f301510fd62a38830871f4ec42dd94030cfa12fc66d8f7d0ada0b3c6b3437facfa3a621a1c31100121eb41bf8f7080071b1c00187e286231d243d142cd9fb23ed417e8f9682ef366c2a38d9c800704542d38003032e1a4c36381770c5e31720cbc0072f3a15ca0bbc5270db1048634981018c5e149a001c5a702460d0c1a381150d8e59f40038239002a0b8400192950b3608ac36c8d210a4a138c08080150456) (q (ReplayFast.packedGroup 6 0x16342a6826b0bbe13fc2a08305085e2c92182c5d714ed0b9e135876114b109ae00a830505ce001c04a802f2f3a4014135430593c60ba600a8007005e5e74bcc875b15350b9e173822107890b9e0038015005e5e743d482e704f207d41748ab70d3e298c90942e9802a078445b83b50dde1d746fa94cd20a10b9ebce8aa5123e2b3a135c75b1691088e0778ece843b521411541f7853e36ba0b6c2bb0aed03660778c0100c22db2069c047005900be1e281f702da00bc06c8229000e00541df8439012a401411082270f525e6407780d3019e0354b848ace81a73f3c25a821d01a632f4bcc8ab700ee088c7da85870db5088e17881351f56577483d40d381a6298a10ecd83239903660fb816d000e3f3c31d807d002900be00a82e9005e01f63488526805f001c0fb83c5005e0b9c1148095002a1b6ca5680ef0cfe161c9f68abb133e412a017c1f7078a05b4173801502ca0ba412e86ad0de2001c01785270d0e004c008954b20a60c841aa8357043a409c8188f6701b208a4135402f80220a1c8159053204e40f4664802f066e40c47ff8f671c2a06fc02e87ed171e08843cd82232b8a2a0403e42e98c760b9e0b681f7047f001c7e7422f94de149a0b6c015078a089c34985270c6e18ec003818b29be07ca0a7c18b029e05b4519802683d346c40f491ce83ef0054124979c83170e0c1d3802680430ba42ff860d0041059631d805304b905364528d6301fe345204ac0950789040609395ec81f71a4c0c5409584520054bce82270e5a001c24880fb0d360534235846302023f3c04a858727da03bc0b286ef0ad64a04117823f0fd607dcac88df083ef15347e781e503ee2aec8158f3d2096413481c95890f8e2a6c2838428847f5e7481e8fcf0b0e08fc55d8aae847f102c2048a8716d22d64ac7868116cd08bebce8fcf0b0e5e64a689589157608bc557840b23810596003979d0dea3892080c0070922053439680fb002a0d2434981010db5053639680fb002a16ac077872d01f608a400a979d0442089c0038fcf27da0254368858702ca5e6411791cf238247340a68fb4845f0bc48d591af23623eac157830482cb3f3c00a80950b0e2aec81e90312096414c815904d1ece1ce415784d7065205943408afc829b107c1824095812a200c17894d5236503ee11480152f3a001c17c8491083a089c2418229002a5e74003899327da36d417c80fb2c020bfca6f82e281f72cfc00a403996a647cc39b91f8804f009c1e2802701f6001c01c8131002a5e740a68fcf044e088411f8dc71abd053601c8131004e0054bce80fb000e053411785b083e71a4c302414d844e00540c980ef0c1604c4bce822105f20bfc11f85631b8e012400240fb877e009e07d81f3004e00e42428e79190a034494a814d0436346cb3c8e6a829b00e42428e79026203ec3d48e770a8e39f464280d103261e2417393ff200503ee2428c85090a115468d81f3004e00e407d8e7b01fe39e42a180d10c6610dc3d5885d00e60534bb983630942361c73e8d7511f11156242803903e6009c07d8e7b01fe39fc00387771d020b6422a82d307de422a22ac48501f639ec01c8e7903e604c464280d10a860f5e0038d01209903ee242967d01f63a020f9c485190a00e40988e7901a207ccb3e81230d8e3a0468d81b92f2239f40f085bb1cee15342c683df0f1214dc9b784b90eee22f41eb8e7f1ede310c73141f3890a39ec2428e790072150c64280071cfa1b8468d8ad103261e2486f4039890a11a401c8d1b08be32142e48a8d2eda4f5473c8e7d1cf61c244e381930f1239dc2a090f0807311a424280391d0203ec234848500723a042f98bd11cfa164464287890a9a067c0f081931cf217843a881f301ce1efc3b287a903ea39b43c98e7711f213448764039890a11a473e85f317a2321401c848508d239acb3e8e7b0be62f4473e8591190a1e240f08e7f08aa009c41c8e6307de519222ac30f08aa1f5426786648be75db422f40e783c2039ca4144698492117e24280071616005422f8ac504422c3c556979d04f24e8406a8b0d09461a7c82896672095117e2428b0b000e1b2c22f9461160d117e2428b0b0d9611a458b8aad161e078400a845f13c62a44a4185f32d111b2e58784851616009c00a8aad2f3a0354365967d162e03bc23087772e122c548e38a908d97009c0fe8007162204ac0818ff2839702fc0e544c38d362642013c02715f212141248e20804f130c00a80268987130c364c1312f39130e6368e2301a6001c01384c31772089c80744c3804e387c71185d901a6001c62d900f0f8e08849418d0727ca520c70e90ab0985121603086cb155a1b24055848518565db4b3e8b5f191632240cf8c8d0ba213fc2c8877b191e5bdc9f9859b18da1aa408196e10e9a1f543ec8c870cd221b433e88a30a661bbc25c8559094213c2365c6c900c259f46458c8900c21214615856f19051b260308779192112163648061151a1212364c061155a1de464880ab269a31b4b3e8c8b1912150c1b286a5800e473a323c0610906191c212427787ea09da24ec545093913262a284c8849b16541264673a57a3f3a13dc67304f50e6e01b872e830f0e6c0c3468b82aa4b6a06fc23901bd0f2e1e580288c0b0ba400a430b861600a211dc23b0dce0aaa272c60109c9179e2a189a289cf176c44241ff800e) (ReplayFast.packedGroup 6 0x384a173c00721c2010c316802102625db490c865509ae09120f9c00704c23ef2077c1552275023e67a89928043001c0f38015049203bc04a808f2f3a414480294d10f5200840fa87030e02484c0f989b705ce0ccc1df848d05f2474c4c985870c522a12199c007002a33fc19994be83e7001c00a81f305ce3602199c0070ae2170c911909b0666474a275c6c50ae1134603083e31671118e0038462899f001ca67449f864a3c0a026c0070ad601347e78693093d0136026979d01da5db4a6f449f8c6e149a0a7c007029d0b76003913884bb001c4964167800e4022061c0c3017e15b40b3419593ea1dec24f418b800e28cc16e402180421d1206bc00709f9008600380d70cfe15dc0c5814f04ba001c33f80d70aee3ef405d818b009a0084003814f03160c7c8b8819484bb189cb5240d788d6001c31a867f04ba004c17c860f1bea008201dc03b01ad0b6616c8e631b0e102473f431788020e1c18b4495806a18621bdc0610ef2335c5b88b3703a90bfe373812c845f0dec09382ff000e08bc7e796f10d1e120a117c22f06f51246883819286f70bfc0038fbd132611dc026837a88ef02ec076437b85fe001c241893b0dba39c433a823b02590bfe17f860f0c061d1217fc59b0cfe0b9431f93d284c315b436c422f8d2608ba077c0ef0789089ebce801483e7033c82840ef844e064c23b849106f6005413080130be2182c077800703e60dec00a8261002624ec30241f3802a07cc17f449186f6005423b85f1000e00bc17c4477844e064c003818b044e064c1bd80071bfa04b21bdc37b000e11dc31f80150c16092404a8495044e03bcbce9005032630821bdc37b08ef00bc23b4483800e062a23bc0150492065a235c00713250eae378852707561e12234c3452a29108614682bb0b0e46fc8e09189218a10847da4463a01e1eec88e445f876e5ada22ac7cb0dad10a619e8511208a480220ec6a90a550f5602e83d51085105620a81e51c1110567748c3088230264a4e440fa4ce07642748c18881b103c65c841716c90dae66a80611e0d092e072824a827301841b58c4d1896314462785d70271101e4228ada87ff3bf40308cca87f72a3c6ce43df81a217641ef9353094613da1fcd39b0bf10ed615c953a84f30a9c5928279019a2ce42c78ab30dea0ed21f4c1a328cd047e08f925087c72acc3968b2504f2163c37a8a59076b09e42a687530bb60794b3e8b33166a078e0c181e287631b7457886d885d3364ca868352824b0c4409282e91ca2018403d8a60862b426c2879094825b04b418a8026874b3bbc2a18ef087073c1459d85431dfd0e0638f8fe286f718d4678431f829e0c7c01343258a862e943bc8efc80bf47c481e91f723ea017c8c9430b8eee368a180c3fb0ed90bae03080cd2a3105de0bb8ada85c7168c27142dd862e009a16cc2d9081a10441fc8d8e85b30e046d183ff1b150a9e1738b3a84fb0b9c59d8061157d0996132892f1a9611447574265925e3b420f3c02f04fa079c003826484fb001c5a841e7800e2d4413e801504925e7439080cd000e0f14113849105f20b8c321889703cd09f612480152f3a22d4b3e96210256033404a849f002a001c8028ff283cf537c18041819c723aaa096c3a52c5d03ae34a86911f79033600383b1064a033400a802f14be0ed2066c3b1004e03ac38d859b000e51244f780cd04f209f416c8b01264a0ba40c997330302433486e850b00c21ef2066c71b0b3651244f783b1163e1adc3548a0f08720c94b3e80072eda2a3494a812d0bca1cec2dc85cf07d2079c22f82a705ba425467f8af7019a0bac0718bdf02b50b7616e920f233a291c19591cc854f0554ab2973d0ce5079e0c9802700c2195486e894d07c6079cb8f82a701b109f61d88325141e03ac23b827d004e001c174822b0326281413c42dd80c229944ea8cff0206191a0e2d0dd21be14447ff412d8e362a34b5093b081d751246e480eb0706018438d859b13de59f40038ca919563294653813909464732075c71b2892166c4f7967d000e03ac45a8b01025a009c58f82d90326195435493250dde5ccc86e90cd07c6117c1bd81e517c23ab4a108ea8825b512407588b51602071449a8e67146e2914444896a81d704c438d859b025a0b7400a9621005e4c94075979d10360c2c20342dd800e4a541158415047213ac2c0412d8b362c7c0968325026259f420e89f5163e1aa409580270e3651242cd89ef0e5a1d84214845505ba118c0c9805327f25cdc3a54463800e1df447792a908be419484d8ff3212a061444a445f996a32cc2d4874d196111561928b1f0d6e10f600384fa8853001c7de841d02621c6c003929504564fe417c96310e0e5d7220ec3250262001c00a802f076b03acbce82f88763166c00383b5082a21d411a823907623ef21dac3cb080d0e0ea24967d0e36166c003841d076a0e0a20ec59b13665bda1dac061026237244f783b506ca10f48e591cd1182420c07f8647198d0ed667f8c7718f231d463d813923990e0e030871b0b36001c6b689ef223a44d41b28cfe85d30ba454b8061150d0cde59c80611579036e23080da85cf0b9c3d4826b0ef20b9c55982790a9a2ccc00385df16621ef419b8b35070621cc43e87d11cba263c217850d0a12483cb339218870716345598b330bae240c2fc8559152e07b637781ec866f))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc1c64055800e015202bc007004e59f406681e706961c2436186ed00462ed41c68a19032a015684f90650752422a021c0070db25e7427582f8807b00dc00381e7019a59f401e80430256065402a8f7300ae41dc14c908280af001c02b85bd007a59f409581e7019a065402a8f730086016484c95572a4a593400d80f7249a0be202cc007056a422a021c35300862b6c45c8c4880af079c01e81b880ab001c01e967d00ae5d448ef84a903ce01542ce80cd000206e437f80371bf616e40e781d1143e065484a908b212e419483b8ff30a2a119c2ab909f0f92426439e829f09aa36a202bc1e7007a01542ce967d019a4b449d085b9039e074401b81950256001c50f808d2116425c02b90770e4e0e44207831521321cf40fb4057800e422c000962b20ee090416c83fb0a260c541d68ff280ab08ac9d080a8807b001c06681e7006e00f41698a19042e422c02a8fc72e9a549ca4e903d00be47c49268137066a159a02ac00723e204ec13c84d12ea5010e030803f8ef6314a01ec0072cfa00dc68080cd03ce0be41d9875900c600fc6dc803c807f0d2c4ed403d800e085c81e919323823f1c5c3829900c2101a01bc6c50db1008677c8b331dfa351477784df17f900060108055006e000413c4037800e474c90c814320a204f484d814529863f6201ac0071f7900ce2bb8306806318c411d4001800e474c00380331fb200d4909803f006e125c0188237000204c401e909b02b6016c021952506421b641a78345241246d47de8489046202cc2bb837308ca202c0b187828087001c7ec805b2426486426b8037243e13d436b82b32a2a384c190834f068a1b143ca9209236a36ac3d280b305ce1134082403d800e00cc018800106a21b5c077803c807f001c018806b213601640198fd9006a484c01b80010262486426b91d302b6057c114821f0cee00fc15791f4807f02041a9879d0f3621c4406854902060dc201ac6dd006a0144ad84035800e00cc0188001006a487c01ec00705f25d640ad4035800e196c0188001006a426c1a886d6806b00cc078815a8067001c019803100ce08dc000813124321b5c32794eb2a4a54f490983cf064e41444c982f90a2200f402487350b0e08041a0975905c20aac1028397070a426c36f8163063a47a2019c0070062019c0009515068a33d417c4031800e46840188fd919ea001c8d080311fb200cc90994eb243e474c14d8645000204c44c9856129f6092a019c007234200cc003921f00623f6400091d3053600d484d815302ae414417c845524321ecc288801500c2367201ac0070536187c3228f890fde222c33184d5243100ce00391a100623f64098803322fe474c7de8993051e054c84d86eb065609bc1164033800e46840188fd90002474c0198cf520a100ce0038587002a4864288800723ea0a5c2458d9c8063001c6758007000204c4018803f099600cc9098fad243e136c90c4033800e07ca018c00700ba00dc01a80330062484c8bf90e120a222c42b083b7291e47d48f491b523a60f4c191826c807f001c02e8001026202043ce888b007e487c1cd8e3305420f54909917f0c3a015c912876b2e5500fe003813100ba02043cd880d0f3a21c400092190a9600fc9f686352426144482886a7291e474c8da832306e100fe003813100425db402e80810f2e1f843ca92f3000245fc8fa862b244a18c401f82eb0f52366a01fc00723ea45fc1389749042e17bc1e782728003001c098828d000245fc4c9803f243e19fc33c868127b24864909862d0086023c7ec84d7015e055484d805b048a09c6003839723ea566438588fc815f001c89d408f800e0004047403f800e00044c98cf5000e196c01f909b0002264c7de80bb23a63f6416280af0ad2488c1ec921304af014407640af800e00fc84d805b000245fc1468131092a486201fc007000203bc4c94001800e000412b921e8003001c0578fd9000200fc17c905123a60a340988681057612d48d092132432056c26b856d15b2488c72c879484af001c0578001007e0be432d82c70c2e056a057c007000200fc17c905123a604c404e82b9057e12d48d0921f242602bc138909b0ada1b5a057c00700c244ec0ab909b015e4862000c007007e41448e980011fb20ae415f91a1243e3dd4125d09b02ae44ea000c0071cb6009c41e824b007e41448e9828d026201541bb880b100e1e648fa8001243e1a0415d84b52342484c56c81f389ae4862000c1f30002105c3334055800e095c8e9403f800e474c02a8257007d0c9e0038cf480ab015436e42e7864e0cca12bc48b23e9015600391d323ea122c00386810106484c8fa85871fb2486434184d704925db45fd96a51a2100fe003803f291e46d48e9828d02620ddc72d880b004e1e6402a8681057e0aec0418fd9234247d4909832300ba00dc697826c80ab001c8e98131051a0ddc4058799100e00fc72d802701c620f4027921f00aa3f640f986670002105c8fa41f3800e132c26c84b3242501560038d17227500fe00391d3051a04c48bf8257243e18840f98847008600d401f92131fb2438404e805483e7001c12b921f1f7a264c05d91d30dd603b40f98fd9058a014484d856924260f649114257800e3ef44c980bb22fe474c14681310cf21a049ec92130c5a010c42386eb04ae3f640f9909b00b60b9a199c3752a0a) (q (ReplayFast.packedGroup 6 0x366c0bb83de83e305f43e381f083db05f41ef4177802a05da0e6c015007e0184124825d1b36101c5cb8adb03160dbc0e68ce3002a07840308d9d0bb21b843bb8d9f1b4636842c684a326de22f40f68558839b005401f8061172e062c10d81cc84bb005401f806103161ea41854249802a00fc030818b1b3a073400a803f00c236840c587510ec2177c10f822519c62e5c17480e6839b00543bb92951b45062e00a803f00c2062c6cd8d9d1b4a03346d1967d1b3e0734203853f1b41073600a803f00c236940c58d9b1b3a59f46cf85412eda2e5c5768da08317005401f80611b4a005403080cd1b464e84b3e8d9f1b42559c2c781cd03161a6c01e41cd802a01846d0976d27aa2e5ca028ce2831700540308d9d09fe101c56d86e10a86338ca20821b02fa2e5a09cc1a31c0d00fe00a8c492a32005462480cd007d03be35281f709ae0eca02dc045009211aa026c04d0d0608fa026c127072a0134093839503150136026812c80a7108c18f402f80be0f840174009849219ac33a867d00a600a4004846b047e1a4c2a884e10556166c00192950e8e0bfc0c98dbd039a5092004c2490272014c004805b0cfa009c0778295002a0184779818504b90a5600a867d01de016c03080cd004e097432a976d054e03dc254807900860e7ca1f954684bb0dd419582a3063903be5da84912465016e00a80610cfa031c0138d9b1b3a1dd46d040098272002400a80cd17b100260048249019a03bc02d839281df19f406687791989016e12480090cfa04e402d84a90aea015202dc0cd004e2a348838196801308bc00a8249196600242d1867d196204e462480cd01de12a4071805a81df00542ba976d054d016e68b85ec80130054124867d196204e4624866b0cea014c066802700522d94209807b045e002401a82e1055603bc0b14009802a19f46588c4916ca01ec368805b0aea0024153854110a9016e02d80451d2d092611786dd005206fe1978fe2827308bc2cd867f059e0b92092c015019a009c54681970ca9014e2cd8053040233c409b405380a608bc01481250cfe20f424687190a610496029822f024a04e425983190e8904e6029822f00520b8414a84e0824b166c029822f02720c1c6ff8124827312cc18c874280a708bc292859b00a604de10082e480a708bc1898053220e049627b805480a7005409b960b00a608bc9f696ef0626033401381250272065c32a82f9038a110419a4197802a0dea09cc01504d60f0c18a82710caa14441c94125802a166c546850300aa049418a81f70272195209bc22f00520cbc29840ef840219f4013937b05fe0e9a02dc30d2b5e0d5a020c32b030e07dc0df83b3008212f406c40418656061c0fb81bf0496055409b86a500b6010426b80010626505434c839707720a3421082c700c203ba082c1050001030e8ff92030a2a0cf200ac249002900be026818a802b00bc06181970029089e3a2874b0e3a1002110c69904b9030e113802f077e00541e28221080a1b7402a80c30b0e00121dfc3bf044e00bc20283490daa0efc113802f080a0d1c00a858709b20152003c0070ee51086003842085ff001c17f4519800e302a18fc007063d04b6003812c8a27001c5a641e9800e07a20e2c007038903ae00380ea8a1f001c46b42cd800e0b32286c0070a69142e00385188a13001c3984501800e1402283c0070e8113f600385808733001c1cc43e5800e0f9200cc007003100e600380388673001c19c44fb800e33da27bc007157513ae0038d5e855b001c15644d9800e205a19dc00706750e7e003839e89a3001c61044bd800e56d218cc007063112ce003854e892f001c8174495800e4b1a1cec007073912260039410847b001c11e4473800e406a232c0070c25084e003821288ab001c57b425b800e096a1d3c007074d113600385cc8837001ca714417800e3892207c0071eb50fee0038f3a87c7001c8cf43db800e41521ecc00724390f56003904887a7001c82543cf800e47ba1e3c00724090f0e0038fd2876f001c8d743b3800e47321d6c00723390ea6003920e8737001c84b4391800e48521c6c00724150dde003913c86eb001c85e4373800e45e21b8c0071f2d0d4e003916c86a3001c7ff4337800e439219ac00721b90cce00391288657001c8624327800e481a191c00721b50c7600390d2862b001c7bc42f9800e437a175c0071e690b9e0038f3285b3001c7ac42c7800e46fa15ac0071fa10ace00391d08543001c8f94293800e47e2147c007231109f6003915c84e7001c8264271800e3d9a137c007201d09b6003917a84d7001c7ea4255800e464a125c007223909160038f868463001c8f84229800e44aa102c007206107de0038fb483e7001c84941e7800e46b20ebc0072361073e003910c832b001c7d54189800e41ba0c3c0072381058e0038fc68277001c8f64137800e420a082c00704aa4132077c1870f720622057c007226d02562ce81d6811f0f6c1e3408180d632e420f8b6480d7018420d405f800e0f84096405d949601844c040598eae12f202bd5ed0dca1b8cb4f405580aa015c01781e70002005434f826b1695015e13e80cd066d01563bd809507c5010e0038292807b001c01e8b9f0db100f600386d9006e00f4b3e80cd03ce08d4021883d1cb616840db802700ae0be468083c30e1253243768055032a) (ReplayFast.packedGroup 6 0x7740cd8b39071232e40f28095034a352c103819d2e063abc4de8086840f00540ee8cb903362ce40d28d4b0dc2021a0d2c01503ba32e42ed819b16720e2404a93a5033a021c2a184ff01a200f20cdc01503ba066cbb68c02833700540ee8cb9012a069421c82d70336352a0d2c01503ba32e402e80950712081c1128c03034a0824000875d2b120daa104c01503ba025416b8d4b197218bc31d836b2e1239a41328073055a594c01f4207812a07749d0802083bb005404a967d033a021c27f838900c2595464f843b03ba2dbc3a985d7040e015416b8c3b06d6153405b4207802a0e2403080952caa327c21d967d033a021c2a1856f187611d419341dd802a018404a83892cfa5db4043819d016201542b78c3a833b005466880611e05025600a80951d3232e42ed838903ca1d4c043812308563c0c1538325081e067204ac01507123a647858d4b08b200546a58cb9012a2ce4bb68c0303375c241b54095802a021c6a583891972079409893350dc206e43e38f030b764a0cb429458810f00541ff4069927e00fa01ec98f143a00f2010c0152cfa0774066818b010a00840438055045602540f08069002a167402a87eb019a066c1b58467099210dc3c083691d59066e00a80550a8a03341088efd09923aa439386f51d9637ac3a984c30079025600a967d019a0252043c0152cfa0774066818b010a5db4007819b1a8a021c6a3419b802a5db406681e10336021c1038efc810f0054bb680cd03f205f4601854109761bd404341f98a8212620cdc0152cfa3be41e08bfe80430054b3e81dd019a062c04280212eda17b4007857d0bd616f43b6876f0d5210e40cd81f92e122ffa0fcc01503c217b42be85eb0b7a1dbc21c876d0d8a1aa42c5976d019a07e477e8bfd1c82067c9b18d710e6616ba0fcc0150bda15f42f585bd0eda1aa4bb680cd04125e0c0be8c02833700546a58d451a8e2404b1c4021802a59f40ee80cd0316021401080959a9635144988d470a7e3522010c01500aa59f40ee80cd010a078401080699e063be40fc8f008043005402a81dd0fd6033404280211e0e084477e4021810a12ec0ee805503c21fac0c584c909be008421b87290f020844039819b02e2025406c4021802a0154b3e80cd010a008475485e90e4e01a2108c0d10c66128c42e966283bb077404242098bda27942be85eb0d5227f20eec015196616a4b3e8cb50a8212ec0668cb9135e021e04393512c71062e00a820903ba07942ed967d03160334042875304223c0c77e836b042b150427f854d0b1a128c0c183048423005410881dd04121d4c0f2818b010a085475484672af6081a10ac0150bb659f40668ad1001e15344fc887310fa060c3e88eab266a1abc13c4211802a0774104875303ca176cb3e818b019a02141088ad1001e153437a89f910e619a445e8183118e23645ff952f0ebe196c94d4211802a59f42338ef90dea177410a821083bb0054b3e818b019a02146598cb504ba325400a8cb90e2a26bc2d48f6f03ba21cc0d1886716ca186c0d0425d802a062cb3e8cb51966033465c80852af6276c3548bad1b6908f616481d10905082600a823d1cba03341c4820919460054042967d1d963b34068853f1d9d096e03c803e847b021410480150b923b342ee8ca3019a0e2410f976d2f1a36d44a28bed1d3a08560be81a30e2a102c2664209802a03343bd838883171dec0668061031659f4668418b8316021403084bb157a151401e8ccb0d3613fc1048869261e216c0d086a918fa03c423a83a28413175c42f82150a2d062e03086af193e5db40308b6f080602142e48cd1043e332c66a818b0412096c00042098d3608f20c5c085094650241e740858316033400a80850ef608220c5c18b010a0184662418b8ef2021600a825d1ca20214bb68bfa810b0054779801504ba39440428d43043e062c94a838e83170054658854d1dde097472880851a8617240c584ff0bba0334104905f10e610bc7644085802a3bcc00a8085196227fc764425d802a0a5477b84b1002a09746a182c70de62fea163c0151de632c41638e77030a04c40dd8193059e3a9c4c6831101520c52167c015058e39dc7f38ef2858f0054779808504ba350c14a8ef719622b445fd85910b360c848b082c71d4e42ec6cd93d30d421bbc21842c7802a32c412e8d4315a22fec7798df51d6a3b2214ac0151dde59f40c584ff074a04c46588ec9007a1a6c6c4425d802a32c40f0808504ba3bd40668ef72ebe1f5435993351ddd097600a87771dee32c4b3e8eef0dc2062a042c0151c7e00541638bfb1962021477b80cd04123b24aa18ef2810b0054777825d1a86048c0c584ff19620b1c2158b3101a2176c3bb87511dea166c0048ec903ca263c14a87c7010a060c18880a905cd0b1e00a825d15a2350a12ec015058e394412e8ef5019a3bdc3a88cb10bc25db45fd8eef1de6039c22c8ec8858f005412e8ef503fa32c451b813100123bbc06886e103161b1c62e92950db219d433f822b05c600fc2ad83672f3a081212ec01506fe0054396825d196259f4bb6818b1dde1b8459842958eaa177c0f28c5b2f3a1f1c1fd883484bb00546588bfb03c208249778ef2849319fc0e6ce5b0591062e00a842482ef01cc04e81c9083200fe00a803f00c2062c3bb8da3049236740e68da102fa1ea400a806115b6))) (q (ReplayFast.packedGroup 6 0x16eca7880070da25e443f1862f01921a14091822f0922064c226800915a25c92091c0070da21f8c049868b0b7614dc2c185e3023e553411f411f800e1b443f1800324f9032600386d10fc6024c345967d01921724bb68115032649f4086c015047e023c2848e5a8193001c36887e301261a2c04a80c100aa043456880c901d9043600a8055000e1b443f180930d16025406085e30456140c93e80ed89ee08fa060c0070da216ec29b84c701265e443f1815701da03040e893b681830afc060848281db001c36887e32986024c0ab85bb0a6e131cbc880a50152012456880c9047d030633f82bf24fe04b204ac0070da2024cbc887e30c5e17942bd859d27760254031815701524edc33782bf090608ec0964095802a17942bd809502465aa40dc4095802a001c36885e50af614dc2e385792cfa030404a85c9011e001c9d886d12f220214b33967d01de0e340f3832903b9025600385e50af21b442bd85370b8e03049d89791010a599cb3e805501de077419c81451f51024e2f685eb0af6327200ec237046a00e2003c01d1efa599c003808480733e44162803e803b007401c81ed046a0c4c34c979d0d06024c0ac81fb021900e602285252f3a05642f680ed0af6043200ec095026e156c2928e4f19b6021401c81fd0152005411f831b0db61afc1f280552cfa007406480f3023e36d454187cf037d07f62ce86ff0bca07442dd8483025a53c411d4039826e149466d809500aa59f411a86db0d7e0b542a981fd0dfe13ac3288c190e321c8c395803900b907f60248055278e13aa0dfc01514a504de09b807d80fa1b6a09bc6db0c6e18ec09b4095812a18ec31b85250db604de11f841b092e198439b8fc500b90256bb6967d037e1b6c348813700c2025474c41378db61afc2e4976d046a0aac039967d03ea166c2728136837f1724bb680732cfa07f40ab87e307ca08fc348831b0a4e06fc0fa41c5802a07145fe420788c208620fac0151b6a07d402e41fd802a1724bb6967d252a017411f831b1b6a07d60fa8777197630140cf938a83eb005476241ed83da054c0ac85ed0cb217aa0f6ccdb2f3a156c62e86db0d7e07b437f84a909fa0f2456f823d055604b41c08387297507b666d977c83bb0054a9687790d110726a6e84828347112c0e3419d83c217da04dc09b010902d634d80b483171dac1f94177800e054627a80848147005465480611d9902563d480150ef2033466b8ccd0b362dc44c29295010a270404a85c90a062afc03b854715d21214051820d136220c2051c59b0bca16eca7887e30a721ae42c180f313de146a04ac0150ef2033466b89c10b3617942dd9295045657a413b847d03ea0f1a043c09f01090176043819d00ba0184b3e8ae6810f01740308ae7002a05dc0a886a9012a01740308c7d014611240818087293621bc3ee96e716de5db455e9431071105de00a836b02a21aa404a805d00c231f40518449020607f4291808709fe150c2a08abd010a5db42cc8b6f033e1644b7387d70fb21f0443681770a6612e427995b32aca4bfa0a8c015012a01740308c7d0146040c04384ff06d617440a88085097615040d084a30b1a21a4435885f26b6145caef84dc82a3021c04a805d00c231f4051810325a216f43b6964d0e22327cb5887d710420544b4e803f04822e320a8c09500ba018463e80a3020607f42918abd0256053e2a1839a8147148c04a805d00c231f461d80a30d5236b40c593a125a2053c10f85bd157a1dc407f820d0735028e02e80611876028c00a814f010e025402e806118fa1de466c93a1034a086c10f8c9f06d62dbc55e844303463f9c2c8840306ca03fc242949b04d221ac43787c1100a0b440e4833f007e01cc13186810d45053e043805d00c2150c2a08abd27aa0212051c18b15cd017600a805d16725db400a814f18060544051819d00ba2ce465c809506d607746d380870e9a021412893d5138e50146a541dd802a017459c80951c8e32e43578d4b13fe0e220a8c03f010e005460180a3033a017459c80951c8e32e40a8821f1a96078418787d506d6066e359817d261638a20a8c0150146067465c836b274202142a08ac2829f00547578087029e054400a805d1672066c9ea8d4a833700547578c03012a391c65c946306d5054600a805d1672089400a8eaf010e4e840a7c0150146067404a8e47010a00844f08f0a8147005408f8d4b00ba2ce404a8e4719725db4601836b2cfa028c785411f802a01742e48b3880bb005404a8e471972021c068805d1a9659e41c4405d802a32e404380d10bb204c40a7811f033a13fc02e803d0711017600a80951c8e047c0ce80ff029e017475780871e16369c22e8717293621b44748150823f00540cd821b1806077400a805d1d5e0254723967d1e1611740cd8cb9010e0344098811e829f005402e8eaf033632e404380d10262025472385431b620674b3e8f0b08ba047e25f859924ae0834a6283d480bb00540cd821b180601740da81a503ba166496885b90b7607b424f8a0b26ea1c8c24984871ad612b4320863d029e047a0f6c01503ba0dac2cc8cb9010e034409881ed097e495ca62827283db005465c80d1012a391c0ce8da701fe526c43381f083bb005465c8087026202146d881ed06d506960c592d10b7a4cf20cdc01519720dac9d08087010a0344bb54095802a) (q (ReplayFast.packedGroup 6 0xdca0a2c07d0286020c341976d2d4a5bbc080848282875e7403e408380fa5e7436c807d028600d4041856900860514a55803e828b02ec12b4143810601f40a082db0ac105060bb94ab0aed020e000807d010a020c02784b501de0bcc23b81270329020e042807d059a14040a084db01060e620a0c2cd00020a3c0774127876e135c0eb407d80fa10140a0826102b501f603e8143047e18ec0a083e5024e5db49f68145010a19f434086970e0a05941d5850b1da905160f480ef028a135c13882f1032905161e982f1076d01f60a1823f0c7601f20a1c1210282056c2b686da828301540a181450d4a05041024145828a04fc139414383ee09ac0a1827081f703ec184422182ba15cc02a41678442059a13ec7cd0411061e0c3829f03ee0aa413e429f855e0a8c1b8418782c60d4c1528186853706ac09d428f8a020bf426b837284b713ec1f1425585620a7c147422d8542061c14d825483d70f3c11884d50541071635282b309aa0eca0cbc17d0e1904ee0d781ea826b085c1144125819a017208dc599010904369688084807704d4116862d0fc200ec4048061257103a61688061186d037e33d83e481872da403082a68183334c03082e88173017400180610ef20d741fa8cd316e2492c63f40938852030a003cdb50a9a0b9413185dd09fe139a002c777047a09e41b781d502fa128cb4640038126000c0608007000a1ae421e40a58eee017204ac05504b60212049c005000e00d2002c0a500aa02540498007000a37bc20240a5812a024c003976d014a2bd4202815b063602fc1768e5b004e1c241b5819306ea0cda052d76d012a02e4042809327da001c01f84050dba1b641d8831b0c6a037c35c859b09ca009c80081250cbe071204ac0950b7603a429c84c7014903a603180a5809202e400396d9014e5db405240b9812602542dd800724a20434a014093812a4fb42dd809324a2530cb2f4093812a16ec02780b90126530c29c857b01d205642f640e9812a16ec02780b90126001cb6c84a88173516408d811501d1024e02780b90b92065c34e8155252a001cb3e80930dfe17b436e83b1075e396c10c808f255e0e7c09d41978172523c04a85bb0a765db429c85850af61ae42e494f10b72001cb3e86dd0432023c28383c1004e064c0cb837506450f0611a863507860aaa05cc04f01d202e41e043c389ca396c5e743c18a1e015204ac095000e1b7200ac0152a59016600a8058811f00540474081802a020202bc01500ad0efe00a8a828773005420a43a7802a10321c1c0150705087600a821c830300540c043a5802a0fda10bc015042d082e00a820a874700544d741c1802a07021b6c01506d9075600a81d48743005475f439f802a0fba1cbc01516550e5600a8944871f00544fa438d802a113a1c4c015088d0dfe00a899a86f700544d34375802a19521b7c01517490dae00a89c686d30054b8c4365802a285a1a5c0151dcd0cfe00a969e867b0054b234339802a28fa19ac01512d50cc600a89ec84570054115432b802a24d2193c0151d610c9600a8efe863f005477c431d802a351218cc0151d510c5600a8a3a8623005465a430b802a3c0217fc0151cf50ba600a8f0485cf005472142e5802a2ffa168c0151a8d0b3e00a8eaa858f005478442c5802a300215fc0151d590ad600a8a44854f00545fe4295802a2f8213cc015180909de00a8ca284d3005474e4265802a3b2a131c01517d9097600a8c9484a300546594241802a2d9211ec015197508ee00a896c845f00544b44219802a11f2106c0151c6d082600a8e4083fb005472241fb802a38b20f9c015177d07b600a8c7283cf005461841db802a34a20e8c0151a9106fe00a8d34837300546864137802a3532096c01516fd048e00a847e823f005423d4119802a3922064c0151da502569d892d101920464282809500aa047c15f846f0009047e31a868515e2193429e4095802a032496884b5010a025431a93b1000e59f42e490470d0a0a3415f815b291e11f404780ef00020ad40f383a103e504669d785388193001c06085eb01920554086c34b0809032606085e50b3a17ac0038015045604641a5846f0809030600386d8812b20a4003c0070182048a003c015000e1b443f180c9022a000c0498095041a047c11f868b024616ec08685368247005400386d10fc6024c0648115012a08340dc411f802a001c36887e3019204540498095041a06e400a80070da21f8c0648095069a024c106967d0b7614dc2c28583023e117cab4411f802a001c36885bb0a6e024c3f18095041a032408a810da7e208aa076c1f706e20bbc0ca40c9802a025400386d101261f8c106967d08f9025600a80070da25e4404296672cfa02542dd94f10a6e131c06080c9024603b408f810d0cfe00fc143812d00aa1724092808f0645047e00a8123000e1b4404980950bc616ec28195e90455043600a800701da1c2436887e32cfa49f474c81dd138e0cc2076c007023e19fc064809501821b443f1862f2cfa099c18180fb0576093c1aa869d01da04342e48054823f005406480950182001c36885bb0a6e160ca7880930bc65e4404296670fc618bcb3e8685007e1d1c0ff811f0ab603bc1b380550b9204540aa808f0a1104b6077804306ce0c4c27b41238192025406080070da216ec29b85850126178c0ed40c9812a) (ReplayFast.packedGroup 6 0xc94a976d27420b4c18f8d0100aa0c2c38487db13160344268409f87a200fa010c061013e036402e80210eee03bcbb6800f04f2417c10e8873010a4a0c9ea830f03a903be04f852300aa03fc068854307360c841eb40db80c2075413c841f25e9008601e81a500c2008404f80db00aa150c1908523025601841c7839a81b7036402e809f09fe176401e832100c203bcbb692d101b60ee42de800f06da593410197090d521e2c3a9826281df036402e810301b70184bb683b9025a4bbc1de40d981de00f438f80cd0b36027c030976d151a49ac0428df50e961bbc32d8ded077a0b1c06c810301b503be04f803d00aa03fc068898d007e0d8c93580550a860254042814b265a068204fc03d00c203bc04f8021064a1ddc1c0805c813f027c02a976d0186119c01e93d50416040c9d487d50cd249ac07b40ef813e0154233976d018603bc9ea820b02064ea43ea867d0cd203de82f805c81df119cbb680c3007a01840428021064a1ddc02e898d151a00fc105807b040d027e0308523013e0c9401e80ef010a111443787b50eee01744c6849d007d03be0308523013e0c9401e926b0149027e098803d064201840d2812b04160994b3c80c709d500f61908061007a03dc29185dd2eda015407f80ef0042033402e8ad10256053c18c820b08ce069c93b871503c217dc2a6858f0fae00fc42c809f2cb503be190803d01ee148cbb6805500c203bc10d83691a02176c0fb8319064e075c0ce41f7807a03bc10d81ab01ee5db402a806103ee0c943a88435046623a401f886d088a498c04241f7807a1674077821b0bb60c8407b85232eda0da468081ab00aa018406881c9058e07dc0ebc1d710d107de2a180ff10b6598404284b91ada3cfc02e85890dea33f483141d78a86034427f885f2cc61474250869b084d07263a8819d259a10d2077c321007a03dc291976d00aa04ac0778321007a03dc291976d0256048c02a80610392116c0eb83250d621d4432b41d781fe26920e4c03d01ee5db402a81e101fe018418c83270bb213fc35887510f165c9a077c321024603fc077820b09a6269207bc0f7010a00f40308003063e4e84bb6821b00aa03a40689679014503de07b81c9000603020e4c4cb03ad026604c805481ef00f407b8149aeda015207bc0610ec2000c18f854701a204c401e84cb064203dc10d83691a020c2c3ed941a81ef01843b08003063e034409882cf08ba1d44190812b071e03a409181e12d86195c7fa96510fb20ca4bce80f706c61ec483e803f02920c1c1ee403d80c200f400181f703920ba4167845d045a021418587510bbe0184001831f1112039c02a80e903df2a3405241c983ee00f403081ef06320c9438b845d0ea21ac43b488e911d621b43bf830f04161ddc0e4805c83df07dc01e800300c2176427f81ef064e08740428599058e518c0ea93d500aa0e0c06880ff044e076c0f8803f0942219c34084f10972598210ec0610a822bb416341ef80c21d44358821d045a02140f782be845b1ddc3d4805c843b1d440fb83210e7e10d404288e711d21664410886d11360674052803f00aa19f412f41f7807a000c030829504f2030c17287510e7e0214030800305ca1ac406187510cae10d409688e927aa21b402a819d8a8657da01ec06103ee000c06182e50bb213fc0ce805501a2150c01e8262833b07dc030802127420a54066805d0642087c10e812d033a00fa0fbc0cd00ba0184007905f02fa21f43c887d103ee214c134422787761eac3d788670f8214b42b290ac83932a3402a87a903910896a6e8266843b1a0404e8713043907de0dd806100ba4f846da41dda72a04ba0adc15b00a9076e06883f92cc5075e030802083931114042419584ea396c0b6849b04f60c5a0c5c22500a9061e02c82d482db0b8401740e18e460124011838b01c10596116825504b60aca03fc4bb00fd02a693580a90cfe4f4c3808e5b04f62eac16a805a828b00242d18745044e1c0c0a1c60d0ab61232075cf310a4a00d2053c60d0d261232026c009047e0134017803501d6149405381418b36138a075d79d047d029e35e84fc809b08fc01a804d00ba029c075965505ae01640a0877b0041050601a86d1005e08fc3408487007e08dc4e28153008503ae01a823f009a029c0638e992eda10ac6da8005010a1a049d0803f02b2061a002c05d0b1e3a6400240a780ba031c36d86c51d325db4215956f1b6a163c05380050109029eb7293a0809b00bc11f80350012013404288d10cfa3f842cf80a70802147a053c01d02b24a52026c02f047e00d4265804d0c5e19fc368803f014e03ac11b804281d700d4368866b0cfe18bc004802f0802354417182ab062e03ac0e4828881d70d5c1aa8111023d029e004804502a655144e282e3014d013611f84cb001200bc36d86c1024e0114034823701e6364474b402f8c2200d4306860705aa00bc0268034805f0504075823f29860d5c1ac8035005e156a0a0d653030e00fa093c2c9055a00fa077cc2d00c2076a034c2c300d103b611a87450b4e0a040c5408384d20184649407d98f20184173404f86fe082a020c07d010655bc0a1808300fa000c34181770da25db4b5280ed009e1a640b68141291e010434e867f08aa0d5c0ee802100c2122c523823081db020c0bb862f028a02143a780ef01da11cc09384d705de)))) (q (q (ReplayFast.packedGroup 6 0x8240108250801700fc00c800b00560a64157910480570064005802b220500660058065003202cc0198035047e1b442f686ff0bd64a542be857f298616f42df805d0ef61db410781f480670a34059804900661a6411080630bda1bfc3e181de806702cc31a828d1ce217b494a8d9903bd00660058019006601967c18f7f052e3e12019c019051a02cc0058963006601948819007027e0152032c29900570a7488d4019801600640159105003200ac98c90fa8057002c0159103054643d2015c297052243e200cc00b005600647a28f47052e3d2a015c28d016647ac31a81df0b36366432486d880330a3405980330092080400c8065006200ac1104065851a1f0c0318220803302cc100828d0066161c02491eb0472002c0eb822100c600ac01880a100ce05a4325806500ba02fc10b808100d6107c0708021003207ca05fd11b226244b4806912f0c4a299c25380610042203c483406781660804024828d006608840158031017e47ac11c80670362081c09a406781660804018822100c607bc14685870c6a002c325858900ca04d40708385092600640ee4065840e02ca018c18d03520762017c0650f85002e059802f00620a3400582010b0e193ca948067009254f411b803323d60d0416f81a30031002e14680b3005e00c406b864f2a52002c0e740d78402161c32795292a7a08dc1c3838507c2094a018c199049500be12580b30c9e035c01a862f046e0a3409081072a5200bc155953d027a002c0188387092a009a09ed10b054643da090c0b301ae00d4317828d0c9e08dc1f593212532053c01783e700620aac24a81c7004d035e059828d2eb2088409080d7068a0c3436c4121851a02ccbac864f2a52041e247815e81af02cc09080d6816705ec125400b829e0d341a7832102ce092c0c1827f073a0ccc0c4837701661a343fa87f70ff21fec40987a7111a0ddc0578529027a1ad408385f50015060e1258183033309141578228830754f40bdc2dd056208a20a7c213010503260fb81c08147012c6f040838006028c0ce814f0a8613fc04180c902f6088c3bc82771112076c068811b094207c44338183040e02920c1c6db083a08720a7c0030146067427f808301921d442ef817b0ef209dc2ec82230a9a05f40fc811b0bda087c0a783b9033e56b40c187bf10e639b482f807304c20172041c19904aa087c0bd81bb019a0fc402e8003034a067405185ed0106169408d425582f606ec06683f100ba053c37a82550ef609da12ad40502f5083638483368333033402e817b03760954010820d04ca0fc482f887d0f224f840cc80831c1600fa132c255019a053c030817b03760fc41ca88fa82f705ec13280c9041a008412ac25504ed05ee0bd819d04ce099406480cd00ba59540588059006e57b411186f507b109960ce826504cf05ec0a4854304d109960ce82670ec209ac08f83a11eba000c3a880a30ef20992135cad102f509a600180a284cf05ec3bc8277004208340018751033a028c111854d017a09960bd82770bb205240a783b90bcd098e9f684a525d1088e1118caa84c3033406482610ef209da130c26104470184111426184c209dc0a4817b02fa17542a680cd0192177c0018751252a0674051821f09fe07e41dc8835040e21cc3f48150818b0b7c062420d98e2018410641ab811202440d581110275098606687790191097e32e825ba52a01720e0c1c10439095e04295b10431095606682338ef60172098c1312f35028609880a0825304c4094422b8262386a0b0c131045504ae098812a80ab058402a415d82ba01520afc15f00a9027604e80548137026c02a415582aa015208ac11500a904460888054843f087c02a408b811601520a9c15300a9043e08780548227044c02a410982120152071c0e300a90396072805482b3056402a408981120152048c09100a9042e085805482af055c02a403b85f600ea10ac5d3042904ce2c6813283b717640ed40a78472029a0a1c611028508462ec82108463185418b416782ce118a116c77b0649089e26584ae810b13e4042421d89e2021210cc4f30109082e3408084840f19f4042409d813a021204bc0970109080e336808483ef19c404241ef89d202120efc4ef0109075e2768084811b023404241c1898202120dfc59f010906b614a806116c106761328061194d05ee131806116c5053e72f81be82970b940308b6a825b0c940308ccc82071e1c13c40f7864e018465040c98192018465740e98656018448c40e7866201844ad40d98c1a139204ac45906bd006628c8018807b0e042d68df480430364190809501ee086403081c1004200f400180c101ce0b64052898d0359039e06c802101ee000c0608755012a03a42f08061063e0c840e082e501ce0c2a07bc0d903ca008403080cd00ba03dc00182e525de0c2a07bc00301b20254010806101d25db418f940b00a903660018021014502560108003012a028a054c05d0eee030204ac021000600f40d280c103de0084001803d034a03043aa845700c203dc0f2831f067203640da832100aa4cd423687c7105a077c3bb837900ba166c38f898d015249ac04a82eb0b9503de0108003007a55ec10d80c101df4a5405240d98006008401e80d90d5e07bc06040d980c2008406c82e500aa018417f817b063e03442da830a81b3008419080610436) (q (ReplayFast.packedGroup 6 0x14018800b03160034039815907ca001c015803a800f002c0ac8045080a0b2c23580151e620f9403980310a46062c006806100ba003c1dc802d25de001c3bb8439036e09e2022c69b00e61fac01885dd0016062c006804500ba003c2a686f5005a13fc0418753085e2642022c00d0016062c0188073007605641f28005005500ee0108061037207cc10481fd03c2067c0cd87bf1cd9005600280310a46002c0c5800d0082056406f8015019a081c36e86db00561c3a002c0310016062c0068005008201cc0ac802d01aa1504139400580620084030803b0412001432d86dd0db602d40fe4005801600c4002818b00c2008401d81f3041215047c081fc80770014146800b0316003401d85db008a1b4402680cd08e2015c02e800f042e1bd4149404d8062002c0c5800d00c2020c1dc833d009a13fc2a08215081e0b140e88095058d0136030831d0186119c0279708808b00ec292855b000a002c0c5828d009a003436d86c50d82399402284010e322ec2026c01f002e1f0c00e404580ba003c3bb86f501b500ee28c8005051a002c36e8e710db21aec021846b02b200ea021cf311b320aac2cd80d8807700d41a28042800b002c0068061007e396c01d80c702b201540228005006a020c1dc82cb0ea6263c3e3882d085a00dc1d04005807e396c02a816d001600ec063803103160034186804d001e017403080050a7e0c54362816a80ab00fc010806100aa07f201dc03f1cb600ec0ad823f0062148c0068de7058100ee23580310016062c006807302ae393c010802d0a821a94139839b04da0ea4065803a80ab00c4030802104121504005818b03e6003425d817d094605e402a865b00e6073202ac02100c206e40f9819f0b2a1f140e140318016062c030803100060b92018c03100c2000c04080a8808b01042db40318016062c066805d00620784977800e80630034030800305a1002e006802100c21fac00581b9041207f4018807300420184001929500ce017437a819703e6026404d803f04be37b2018c06100420034005820903fa4a5402e8055018e010407180e50006019c0af853f025e046c03682568017002c063800d252a1bfc2f685eb001e15f408d85bd000a595419f400b801a002c020929501be0574087810b002a16740488030802b01740208073005a003c06a869f0dea000408083da8017015400a809d001500b6030831d018639a4233401580aa01cc0ae80f100ca003400a80b300c200b4233830b0a8202ba016c061005a011431193a8808b01841538243029500b61688247063900560518de101ca0152006c00d005a0054049804501ca031c06280bf043e4a5428c805d096e0224088813b02be022c0d581348113000c01080610111024e006821f005a011400a802100c2034c0fd8209252a11ac02e8e5b27da00fc204809281a704440ae40c5808a087c08480e302b900b6006802d017f087c022802100c207f415a811102be02fc0d5859b001d00b6006821f005a096a05fc21f02ba0adc07180e5096d00b6006821f00420184016815f00aa044408980c701130824033853f00b7046c2f6402d8d361ddc006821f00420184039802d02ba03c408881130412019c1238083013616cc0f9402d8e5a003410f8153035e0114186831301ca038c010852500b600b411b80e72c8a0ff202dc0890449011610f804101be016c0ae8677008a04ec2bf85ec80b7087c94a805d00b60404020802100c204440a981cb03fa1bd420b405b81be0104030800100b61a7c00c81b30eee04b2006cad1001a017400a802100c2003c05f81f31aee07ea05fc00f0a9a1fac02e800300c2020c0f287532a860a9c0a587770a86034412c82790d3600da053c5fd0c02143204bc025002e543c1f2400d800600540308081001a0104124803f012e029c05ec207003a00aa053c5450ab9025e0018061010200840f9820903fa076c25184a1040e0542006c59b22c202f42c18719001a19fc9e981bd0dde0f2c1558097017e050c0538e650d9208fcaa2824f026102fe010806103e61a8421881fc812f025c974821c801b02f42c1859b0456081c3a2821d0096003413140bd8b3614c43a5822b040d005605e80150e3e02fc06285310456081c1c040c5818a005205fc0150e3e166c0da80610a62000c01f8081070202fc062c21f252902fe103871f00f2151470b4015817a018400a965500ba1ddc13c800f2a86020a00ac02100c2069400a40bd8042018410d957b017a03bc08c40b38132002a050c5550b821714062802c806300c4016408d8c761ab2040c08d019a0202046c0470b46062c2f6408180d6052c2cd85ed0616087c16883972e1101ae023814b00ce0ce4015830b11120c7a023c0670012011c168806706720334174830b063e00ac0598081014200f478b8180808f019c19c821b1b7201ac3e9804705360234059c30b02e21e3c18f408180ce03343e980a101020c7a050c07300f2010401f8e5b07a205bc0b681fe81030b44a5b87ab25060d2c485406b8b36086c08e81171b721f4c01880d2805700242cd82070dba1b6c34886c108021d0c7e2802b09c1019e010807c80c74a540314065822a0572031c0af00ba17ac00185ed0b7a15f408d877b0eee00cc01080630eda1b1413e854100f9018e116854105d100ce1288541062100ae31c821c8033) (ReplayFast.packedGroup 6 0x8c009819100bd00a60938017a7da05dc014809d0092001411a86dd002e582a014c00502ae08d40148017802e182479c8e5b02ca00fa014c6dd061201249f680272c16026415c81eb08aa022c0668028803b13140ad4017805a001c0398159080a08fc16a8e5b27da00fc0179123006e005c0e28361003900de0c5821f017100be89193ed1cb6156c01787b7011d00be017803b001a00fc024857d0afe074c3e18045049a016c0768090805f005c047402d800e10cc36d86950556194c03483091ce100a6006801d8ef20132003c00500120104014801d000e39940758f31068a00e2003c007000a00a436a80410ab6056c6ca8126800f0014014801d008200240aa850d0d82001c0bb402980120014020802902aa0f9428686c10cd619bc101818b007e0174048804b00f60252014c0290a321b444e24029805200b43628090805b0014020802d0c9e0d6c1ab80930db100b6002804105aa1b62014c005008219ac33a867f007e00a411b8235047211944e2402985aa39ca004c0830012087c0c58027000a01040178029005a1dec396808b008a002c036859706ea157a004c00900b900be30485fd005200bc39280ab090100be0048090800b056401b800507ca0024017866b040e19d433f80530db2015c2ad8693011a08fa02bc00905c6100415584ab04621f0c07d954480a719ac1f286bb0da2100404b8404805f002436d87450d761b04200400582b20f9401b8157001200140298405079a0cbc01786d11fc5014e01b815907ca002400280a705c20502002c15907ca00dc04f809b0056000c0028779025a1504060402f800e0f94197823f06ae551402483b5015a02849558017183200ba01bc09102ae087cb2a86c5006e016436d80572a7a014c07d9644813f1b143c6409b83d2133c07d8104812f0d141a482f6812b1dec02240518d9e49ec202404b819a11c410b8162806b046c10c4017837e0322003d5e127da005c00382270055001e0038090802f08e401a4007abc2001c00b92e8800f57849f6816d0096001c4d983008097014402581b727da11ac11f8093861a0d1c1a1815a806b00d4ab7823e80db01b4005409180ba1ddc74c803a8067013c2a18066800b0014019408f800a0efa045c005074d022600283a4810f00141d14081800a0e3203cc005071101b6002837a80d7001419a4067800a0c42032c005199d01860028b5c80b7001412e4055800a335a027c00504a101360028c7e808f00142d44045800a090201dc005047900c6002823a804300141174015800a31ea007c0051851003600281ec801700140f3400794da046a002c00b002a001c0018005004e008403080310e120204004800f03fa05240c280d10dc20d440dc8bb51b7a04a4169400b802a001c00280270062002c1ed80d102920032005c005004e0084030836b0dfa002a018c00500c200640968009014900560038005004e0184066805d06d61c241ed80150292034400c84670162163c805831c802b00140668709004e00360c984890019001e002802700c2001c0c98375001a003c02e86f90419003e0068005004e0084030800903e616440079295043e402c0dc400f80c2008400280090412000c040802706ea064c2a182f8801b00140108061001e002e00481fc800f031c0a48003000a009c010806115a2001cb98805d00120052003c061077a0fb41854005800e001436480cf04e6003400285470a8a002a006c00700820014067800d0d9208141b3803f04de021c0b04007800e00ec002809700060114015805d000601143bb86db0d8a00c2022c005001a008403080148077001c0018005012e00340108061040e080c02e8777006200b400ac015037100c6002800d00c20ba419286e1026d00b6b2a8187006d005610486e100cd001e002800d00c2001c0e8858d00060b4418e854501a2128ca0f84790f1e1bbc03c8171013d001e00a805d000e00fc32e800500f200340108061005a1bd45cc800b0412151426493010632213cb2a804f272d00b6001806108ce10dc1854007802a0174003800500c2000c018802d02e200ec2338781061500ee2c981e10dea212a018c00300c20b140618211029500b672d830305ea0b2423580350176104200ac007006200b400a8e5b007606540b681ad13be03ca01dc02100c226340fd4015800e00c401680050042018401f8079002a07f40fd803d003100b6030836501d1005600a803f005a001403c803a805b001403c8061086e00b201dc005000e018415384670b1a0514005865b0a8a4cbc3b3884e802b033400a812c80630334002803103c20184005846713ae0c92018c1a7000a018400a8763005b000c0354015819a0014003806104f20b1c1088003008d001e0028007001a06ec0b08061000600540408543015d00560038005001a06ec0b0800301a2018405780150a860784168401580ba06ec9d6800e800f001400681bb02c2016c003805d000a0034030800b09be0c72005c06100060c7a003c0070b2a001400680cd00c20c5418e8019064a0784005831912b2000c040400b800a01dc00681bb02c206541158244800f018400c8061062a00aa002c00b03160014007854d00ba163c3f58031001a018404183b90ea61bd497781e3054d0016005818b001a008403080cd000a06e40f981fd011e5c22002c005017a))) (q (ReplayFast.packedGroup 5 0x1a007c009019a01742c98005009e000c03380010106595402d8715001e0114058800b01fa069c228807e801f0024066805d00060014033800109be001c00580f108a5002600280310042013c0018067000200ec00480f101fa03d407c800b05a6011400785950bae011c25181f90e9a04cc2ac817f02ea1aac2fd400f800200140018009011201ac01580908013001401d806b009e000c0338001000e0244103802b001a07241c0805a800f000c0028067009e13fc000803303420024023400584661de40018001019a03040028103000e03c407e82d303a9001e00380cd0ef204b400080030182150c27f81a100aa002643384a30b1a0c12003c0cd0ef20014081812d0002000c060854307fa081c0158ad1270a04ac0a683f50246428a002c779019a04b400080030182150c27f83fd0b360014103802b009a015407f8591000e21bc43387b5060a5a1c250807302a1001e000854309fe598429784b90d52021410e8e4f0da500163bc80cd00aa000403b80030ef2033406084bb025a3b8c42b803d0f2204e407b400180c6020c000804102b20014003846b0b5608fa003c0010082056400281570b0e001c20286f1011a3ce404c8455043e000c00740078b5615c436b40018026062c10f80030002001c00d800f0012007c0128239025e0cea004c0130316087c003800100361b64001800f0ea6156c00e8011003200540048227002e128c032818f0779005e1c883ad065a0eca004c207021a02442de8300800f000410f8011002600140048007002e05b430480910cfe08c401f8079023e051a000c21f002608d40008009000e005c72d86090c1a010c1038090800308d4001821f0316004c000855b0da203ec3a9800f0032005411a8003067655943bd805d0cd6081c33f80432e6d006600c877b0726354402e40018026000c10f818b001e000400c877b024a0e4a000c7530006000400ac04500160ee4033804702e6576a000c0030cb61de43bd805d0002081c066875d018237b402a400f9b921d4c13e800d00fa0054030800f09fe153421f80b6803b17fc29286350879004600980110012001c2a9821f002e024433f87190b361c046fa9754802f595402c40118026005c009864f003a0a1c037807100220a14a94818b2b6200d4011871f0b361482011c64f0046366436c86350a25008e327828729ba0a1436883130122017c141401d846e004c33f801d0ab61e84048401d80260aec36c801b8da2144a00bc64f002e4a64a94815a802f0aec15e801c8027005c0148159000a0f9411f846b2c3a149400d86db004654d414584690132004c0db800300a1008e00b80688027) (q (ReplayFast.packedGroup 2 0x16f42e780470a9a0034041934d0ea60ee44a1800a801b001c08d85ed001203340028087008e04342e7805d009e000c033800100660034007804502c2069402d83e9004e020c040837d01ba01cc03a803f04161a8c36d808500e24e3a007c001000a000c044803315a204ac1cd400780060014000800f0112) (ReplayFast.packedGroup 0 0x1000600140198067009e13fc0048007021a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39239 : (runProg 6 (evenMask 217) (s39239,get4 s39239 0) p39239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 54] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h88 h92 h93 h102 h104 h106 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3534,Z6910,(R u1 Z3 1)⟩,⟨(R Z747 u16 16),Z4430,(R Z7750 u92 92),(R Z747 u16 16)⟩,⟨Z1418,(R Z5015 u106 106),Z1418,Z1418⟩,⟨(R u113 Z2508 113),Z5472,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z164,Z3718,(R (R Z7108 u88 88) u92 92),Z164⟩,⟨Z982,(R Z4690 u106 106),Z982,Z982⟩,⟨(R Z1624 u93 93),(R Z5115 u78 78),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u120 Z2673 120),Z5616,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z318,(R Z4008 u93 93),(R Z7307 u16 16),Z318⟩,⟨Z1114,(R Z4820 u106 106),Z1114,Z1114⟩,⟨Z1913,(R Z5216 u106 106),Z1913,Z1913⟩,⟨Z2976,(R Z5768 u106 106),Z2976,Z2976⟩⟩,⟨⟨Z475,(R Z4178 u78 78),(R Z7459 u30 30),Z475⟩,⟨Z1278,Z4928,Z1278,Z1278⟩,⟨(R u107 Z2233 107),Z5331,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3320,(R Z6766 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R Z6940 u104 104),(R u65 Z27 65)⟩,⟨(R u112 Z813 112),(R Z4490 u106 106),(R Z7789 u30 30),(R u112 Z813 112)⟩,⟨Z1434,(R Z5046 u106 106),Z1434,Z1434⟩,⟨(R u49 Z2526 49),Z5511,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z188,Z3794,Z7145,Z188⟩,⟨Z999,Z4748,Z999,Z999⟩,⟨Z1731,(R Z5137 u78 78),Z1731,Z1731⟩,⟨(R Z2757 u56 56),(R (R Z5657 u93 93) u106 106),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z345,Z4058,(R (R (R Z7337 u16 16) u88 88) u104 104),Z345⟩,⟨Z1148,Z4846,Z1148,Z1148⟩,⟨Z1969,(R Z5241 u106 106),Z1969,Z1969⟩,⟨(R u107 Z3037 107),(R Z5822 u102 102),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z521 43),Z4226,(R Z7535 u30 30),(R u43 Z521 43)⟩,⟨Z1316,Z4949,Z1316,Z1316⟩,⟨(R u107 Z2277 107),(R Z5376 u106 106),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3375,(R Z6797 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z6994 u92 92),(R u1 Z44 1)⟩,⟨Z905,Z4564,Z905,Z905⟩,⟨Z1576,(R Z5074 u78 78),Z1576,Z1576⟩,⟨(R u113 Z2558 113),(R Z5543 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,Z7200,(R u65 Z237 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4768,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u107 Z1818 107),(R (R Z5159 u78 78) u106 106),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2820 120),Z5690,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z366,Z4094,(R (R Z7377 u16 16) u104 104),Z366⟩,⟨Z1185,Z4873,Z1185,Z1185⟩,⟨Z2050,(R Z5267 u93 93),Z2050,Z2050⟩,⟨Z3076,Z6137,Z3076,Z3076⟩⟩,⟨⟨(R Z586 u16 16),(R Z4290 u106 106),(R (R (R Z7643 u30 30) u88 88) u92 92),(R Z586 u16 16)⟩,⟨Z1352,Z4970,Z1352,Z1352⟩,⟨(R u109 Z2322 109),Z5422,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,(R Z6829 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z113,Z3675,(R Z7023 u104 104),Z113⟩,⟨Z934,(R (R Z4626 u102 102) u106 106),Z934,Z934⟩,⟨Z1592,(R Z5093 u78 78),Z1592,Z1592⟩,⟨(R Z2650 u56 56),Z5585,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z273,Z3880,(R Z7261 u30 30),Z273⟩,⟨Z1072,Z4798,Z1072,Z1072⟩,⟨Z1861,(R Z5197 u93 93),Z1861,Z1861⟩,⟨(R u49 Z2902 49),(R (R Z5731 u93 93) u102 102),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4142 u78 78),(R (R Z7428 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1206,(R Z4909 u78 78),Z1206,Z1206⟩,⟨(R u43 Z2210 43),Z5295,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3211,(R Z6715 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z622 45),(R Z4348 u106 106),(R (R Z7688 u30 30) u92 92),(R u45 Z622 45)⟩,⟨Z1397,Z4992,Z1397,Z1397⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5446 u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3489,Z6864,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3546,(R Z6919 u16 16),(R u1 Z8 1)⟩,⟨Z755,(R Z4446 u106 106),(R Z7772 u30 30),Z755⟩,⟨Z1422,Z5022,Z1422,Z1422⟩,⟨(R u113 Z2512 113),Z5480,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z172,Z3733,(R (R Z7112 u88 88) u104 104),Z172⟩,⟨Z986,Z4734,Z986,Z986⟩,⟨(R u64 Z1634 64),(R (R Z5119 u78 78) u102 102),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2682 49),Z5624,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,(R Z4018 u102 102),(R Z7321 u16 16),Z328⟩,⟨Z1128,(R Z4827 u93 93),Z1128,Z1128⟩,⟨Z1947,Z5223,Z1947,Z1947⟩,⟨(R (R Z2995 u106 106) u126 126),(R Z5778 u106 106),(R (R Z2995 u106 106) u126 126),(R (R Z2995 u106 106) u126 126)⟩⟩,⟨⟨Z483,Z4190,(R (R Z7503 u30 30) u88 88),Z483⟩,⟨Z1290,Z4934,Z1290,Z1290⟩,⟨(R (R u107 Z2241 107) u111 111),Z5351,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3325,(R Z6772 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3583,(R Z6959 u88 88),(R u65 Z31 65)⟩,⟨(R u112 Z823 112),(R Z4520 u93 93),Z7801,(R u112 Z823 112)⟩,⟨Z1484,(R Z5059 u78 78),Z1484,Z1484⟩,⟨(R u49 Z2530 49),Z5520,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z192,Z3800,(R Z7161 u104 104),Z192⟩,⟨Z1003,(R Z4753 u78 78),Z1003,Z1003⟩,⟨Z1755,(R (R Z5141 u78 78) u93 93),Z1755,Z1755⟩,⟨Z2787,(R Z5664 u102 102),Z2787,Z2787⟩⟩,⟨⟨Z349,Z4068,(R (R Z7344 u16 16) u30 30),Z349⟩,⟨Z1152,(R (R Z4851 u93 93) u102 102),Z1152,Z1152⟩,⟨Z2006,Z5248,Z2006,Z2006⟩,⟨(R u107 Z3045 107),(R Z5840 u106 106),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4231 u106 106),(R Z7576 u88 88),(R u107 Z542 107)⟩,⟨Z1323,(R Z4955 u93 93),Z1323,Z1323⟩,⟨(R u45 Z2300 45),Z5387,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3390,(R Z6806 u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R Z7001 u30 30),(R u65 Z64 65)⟩,⟨Z920,(R Z4568 u106 106),Z920,Z920⟩,⟨Z1580,(R Z5078 u78 78),Z1580,Z1580⟩,⟨(R u113 Z2602 113),Z5550,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z249,Z3860,(R Z7236 u88 88),Z249⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4773 u93 93),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1833,(R (R (R Z5166 u78 78) u102 102) u106 106),Z1833,Z1833⟩,⟨Z2828,(R Z5708 u93 93),Z2828,Z2828⟩⟩,⟨⟨(R Z375 u16 16),Z4112,(R Z7401 u92 92),(R Z375 u16 16)⟩,⟨Z1189,(R Z4880 u102 102),Z1189,Z1189⟩,⟨(R (R Z2074 u48 48) u56 56),(R Z5271 u106 106),(R (R Z2074 u48 48) u56 56),(R (R Z2074 u48 48) u56 56)⟩,⟨(R Z3102 u92 92),(R (R Z6253 u16 16) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z590 u16 16),Z4318,(R (R Z7647 u88 88) u92 92),(R Z590 u16 16)⟩,⟨(R Z1356 u92 92),Z4976,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2326 109),Z5428,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R Z6840 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3682,(R Z7055 u16 16),(R u65 Z118 65)⟩,⟨Z954,(R Z4640 u102 102),Z954,Z954⟩,⟨Z1606,(R Z5099 u78 78),Z1606,Z1606⟩,⟨(R Z2654 u56 56),Z5597,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3884,Z7267,(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1093 u93 93),(R Z4802 u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1873,Z5201,Z1873,Z1873⟩,⟨(R u113 Z2934 113),(R (R Z5740 u93 93) u106 106),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4149 u78 78),(R Z7435 u30 30),(R u65 Z434 65)⟩,⟨Z1215,(R (R Z4913 u78 78) u102 102),Z1215,Z1215⟩,⟨(R u43 Z2214 43),Z5311,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3237,Z6723,Z3237,Z3237⟩⟩,⟨⟨(R u109 Z657 109),(R Z4378 u93 93),(R Z7701 u30 30),(R u109 Z657 109)⟩,⟨Z1403,Z4999,Z1403,Z1403⟩,⟨(R (R u112 (R Z2484 u111 111) 112) u128 128),Z5453,(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (R u112 (R Z2484 u111 111) 112) u128 128)⟩,⟨Z3498,(R Z6872 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R Z6925 u16 16),(R u65 Z19 65)⟩,⟨(R Z773 u111 111),Z4459,(R Z7777 u30 30),(R Z773 u111 111)⟩,⟨Z1426,(R Z5029 u102 102),Z1426,Z1426⟩,⟨(R u113 Z2517 113),(R Z5488 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z178,Z3739,(R Z7135 u92 92),Z178⟩,⟨Z991,Z4738,Z991,Z991⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5126 u78 78),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2708 113),(R Z5631 u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z334,(R Z4028 u106 106),(R (R Z7326 u16 16) u104 104),Z334⟩,⟨Z1139,Z4831,Z1139,Z1139⟩,⟨Z1956,(R Z5229 u106 106),Z1956,Z1956⟩,⟨Z2999,(R Z5795 u102 102),Z2999,Z2999⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4202,(R Z7512 u92 92),(R (R Z507 u78 78) u106 106)⟩,⟨Z1304,Z4939,Z1304,Z1304⟩,⟨(R u43 Z2246 43),Z5362,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3339,Z6779,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R (R Z6973 u30 30) u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4532 u93 93) u106 106),(R Z7821 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R Z5063 u78 78),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2550 113),(R Z5526 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R Z7181 u16 16),(R u1 Z200 1)⟩,⟨Z1007,(R (R Z4757 u78 78) u93 93),Z1007,Z1007⟩,⟨(R (R Z1779 u102 102) u106 106),(R Z5148 u78 78),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2807,Z5671,Z2807,Z2807⟩⟩,⟨⟨Z353,Z4076,(R (R Z7358 u16 16) u92 92),Z353⟩,⟨Z1157,Z4859,Z1157,Z1157⟩,⟨Z2021,Z5255,Z2021,Z2021⟩,⟨(R u64 Z3057 64),Z5953,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4252,(R (R Z7599 u30 30) u104 104),(R u107 Z554 107)⟩,⟨Z1338,Z4959,Z1338,Z1338⟩,⟨(R u45 Z2308 45),(R Z5396 u102 102),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3395,Z6815,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,(R Z7005 u30 30),(R u65 Z68 65)⟩,⟨Z924,Z4588,Z924,Z924⟩,⟨Z1584,(R (R Z5082 u78 78) u106 106),Z1584,Z1584⟩,⟨(R u113 Z2613 113),(R (R Z5560 u102 102) u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z262,Z3868,Z7246,Z262⟩,⟨Z1056,(R Z4778 u106 106),Z1056,Z1056⟩,⟨Z1844,(R Z5175 u78 78),Z1844,Z1844⟩,⟨(R u120 Z2867 120),(R Z5714 u93 93),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4124 u78 78),Z7406,(R Z379 u16 16)⟩,⟨Z1193,(R Z4891 u106 106),Z1193,Z1193⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5279 u106 106),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6285 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z602,Z4332,(R (R Z7655 u30 30) u88 88),Z602⟩,⟨Z1361,Z4981,Z1361,Z1361⟩,⟨(R u45 Z2334 45),Z5433,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3458,(R Z6848 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3696,(R (R Z7062 u16 16) u104 104),(R u65 Z130 65)⟩,⟨Z959,(R Z4648 u102 102),Z959,Z959⟩,⟨Z1616,(R (R Z5104 u78 78) u93 93),Z1616,Z1616⟩,⟨Z2662,(R Z5601 u93 93),Z2662,Z2662⟩⟩,⟨⟨Z300,Z3976,(R Z7281 u104 104),Z300⟩,⟨Z1098,Z4806,Z1098,Z1098⟩,⟨(R Z1884 u104 104),Z5208,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u62 Z2952 62),Z5754,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z459,(R Z4154 u78 78),(R (R Z7447 u92 92) u104 104),Z459⟩,⟨(R Z1224 u56 56),(R Z4920 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u43 Z2221 43),(R Z5316 u93 93),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z6736 u88 88),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4396,(R (R (R Z7735 u30 30) u92 92) u104 104),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1409 u92 92),(R (R Z5004 u93 93) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2491 49),(R (R Z5458 u93 93) u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3508,(R Z6889 u88 88),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,Z6933,(R u65 Z23 65)⟩,⟨Z809,Z4476,(R (R Z7783 u30 30) u104 104),Z809⟩,⟨Z1430,(R Z5036 u106 106),Z1430,Z1430⟩,⟨Z2522,(R Z5498 u106 106),Z2522,Z2522⟩⟩,⟨⟨Z184,Z3765,(R Z7140 u30 30),Z184⟩,⟨Z995,Z4742,Z995,Z995⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5130 u78 78) u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2726 113),(R Z5642 u106 106),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z341,(R Z4050 u78 78),(R (R Z7332 u16 16) u88 88),Z341⟩,⟨(R Z1143 u88 88),Z4839,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1965,(R Z5236 u93 93),Z1965,Z1965⟩,⟨(R u107 Z3028 107),(R Z5806 u106 106),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4218,(R Z7526 u92 92),(R (R Z511 u78 78) u106 106)⟩,⟨Z1309,Z4943,Z1309,Z1309⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z5372 u93 93),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3353,(R Z6787 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z6983 u30 30),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4556,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,(R (R Z5067 u78 78) u106 106),Z1572,Z1572⟩,⟨(R u113 Z2554 113),(R (R Z5536 u93 93) u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3825,Z7191,(R u65 Z221 65)⟩,⟨Z1018,(R Z4761 u78 78),Z1018,Z1018⟩,⟨Z1784,(R Z5154 u78 78),Z1784,Z1784⟩,⟨(R u120 Z2816 120),(R (R Z5681 u102 102) u106 106),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z359,Z4086,(R (R Z7365 u16 16) u30 30),Z359⟩,⟨Z1163,Z4865,Z1163,Z1163⟩,⟨(R (R Z2044 u104 104) u111 111),(R (R Z5260 u93 93) u102 102),(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨(R u64 Z3065 64),(R Z6037 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z559,(R Z4272 u93 93),(R Z7603 u30 30),Z559⟩,⟨Z1342,Z4966,Z1342,Z1342⟩,⟨(R u109 Z2314 109),Z5418,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3413,(R Z6822 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3665,(R Z7010 u104 104),Z88⟩,⟨Z930,(R Z4600 u106 106),Z930,Z930⟩,⟨Z1588,(R Z5089 u78 78),Z1588,Z1588⟩,⟨Z2626,Z5569,Z2626,Z2626⟩⟩,⟨⟨Z269,Z3876,(R Z7255 u92 92),Z269⟩,⟨Z1064,Z4785,Z1064,Z1064⟩,⟨Z1853,(R Z5191 u78 78),Z1853,Z1853⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z5724 u93 93),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z390,(R Z4132 u78 78),Z7419,Z390⟩,⟨(R Z1198 u88 88),(R Z4905 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2176,(R (R Z5286 u102 102) u106 106),Z2176,Z2176⟩,⟨(R u109 Z3145 109),(R Z6570 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4340 u102 102),(R Z7660 u88 88),(R Z614 u92 92)⟩,⟨Z1381,(R Z4985 u106 106),Z1381,Z1381⟩,⟨(R u45 Z2338 45),Z5442,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3464,(R Z6852 u30 30),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z160,Z3712,(R Z7097 u92 92),Z160⟩,⟨Z970,Z4672,Z970,Z970⟩,⟨(R Z1620 u93 93),(R Z5108 u78 78),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u120 Z2667 120),(R Z5609 u102 102),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z307,Z3990,(R (R Z7295 u16 16) u88 88),Z307⟩,⟨Z1105,Z4813,Z1105,Z1105⟩,⟨(R Z1888 u104 104),Z5212,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2962,(R Z5761 u102 102),Z2962,Z2962⟩⟩,⟨⟨Z470,(R Z4162 u78 78),(R Z7454 u30 30),Z470⟩,⟨Z1254,Z4924,Z1254,Z1254⟩,⟨(R u107 Z2226 107),Z5320,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6755 u30 30),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z696 u30 30),Z4420,(R (R Z7739 u30 30) u92 92),(R Z696 u30 30)⟩,⟨Z1414,(R Z5011 u93 93),Z1414,Z1414⟩,⟨(R u49 Z2499 49),(R Z5465 u102 102),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3524,(R Z6895 u104 104),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R Z6911 u104 104),(R u1 Z4 1)⟩,⟨(R Z748 u16 16),Z4436,(R (R Z7755 u92 92) u104 104),(R Z748 u16 16)⟩,⟨Z1419,Z5018,Z1419,Z1419⟩,⟨(R u113 Z2509 113),Z5474,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z165,Z3719,(R (R Z7109 u30 30) u88 88),Z165⟩,⟨Z983,(R Z4691 u106 106),Z983,Z983⟩,⟨Z1625,(R (R Z5116 u78 78) u93 93),Z1625,Z1625⟩,⟨Z2674,(R Z5617 u102 102),Z2674,Z2674⟩⟩,⟨⟨Z320,Z4010,(R (R Z7308 u16 16) u88 88),Z320⟩,⟨(R Z1119 u30 30),Z4823,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u109 Z1930 109),Z5219,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2987,Z5771,Z2987,Z2987⟩⟩,⟨⟨Z477,(R Z4180 u78 78),Z7466,Z477⟩,⟨Z1279,(R Z4929 u102 102),Z1279,Z1279⟩,⟨(R u107 Z2238 107),Z5339,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3321,(R (R Z6767 u16 16) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,Z6942,(R u65 Z28 65)⟩,⟨Z820,(R Z4492 u106 106),(R Z7791 u30 30),Z820⟩,⟨Z1435,Z5055,Z1435,Z1435⟩,⟨(R u49 Z2527 49),(R Z5513 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z189,Z3795,(R Z7146 u104 104),Z189⟩,⟨Z1000,Z4750,Z1000,Z1000⟩,⟨Z1742,(R (R Z5138 u78 78) u93 93),Z1742,Z1742⟩,⟨(R u120 Z2764 120),(R Z5660 u93 93),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z346,Z4062,(R (R Z7338 u16 16) u88 88),Z346⟩,⟨Z1149,Z4848,Z1149,Z1149⟩,⟨Z1996,Z5244,Z1996,Z1996⟩,⟨(R u107 Z3041 107),(R (R Z5825 u102 102) u106 106),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4228,(R (R Z7569 u30 30) u88 88),(R u43 Z522 43)⟩,⟨Z1317,Z4951,Z1317,Z1317⟩,⟨(R u107 Z2278 107),Z5379,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3378,Z6798,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R (R Z6995 u92 92) u104 104),(R u1 Z45 1)⟩,⟨Z906,(R Z4565 u106 106),Z906,Z906⟩,⟨Z1577,(R Z5075 u78 78),Z1577,Z1577⟩,⟨(R u49 Z2576 49),Z5544,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R Z7218 u30 30),(R u65 Z239 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4769,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u107 Z1819 107),(R Z5162 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2821 120),Z5692,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z369,Z4096,(R (R Z7384 u16 16) u104 104),Z369⟩,⟨Z1186,Z4875,Z1186,Z1186⟩,⟨Z2053,Z5268,Z2053,Z2053⟩,⟨(R Z3099 u128 128),Z6227,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4292 u106 106),(R (R Z7644 u88 88) u92 92),(R Z587 u16 16)⟩,⟨Z1353,(R Z4971 u102 102),Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R Z5423 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3436,(R Z6830 u30 30),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R Z7025 u104 104),(R u65 Z115 65)⟩,⟨Z936,(R (R Z4628 u102 102) u106 106),Z936,Z936⟩,⟨Z1603,(R (R Z5094 u78 78) u102 102),Z1603,Z1603⟩,⟨(R Z2651 u56 56),Z5588,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z276,Z3881,(R Z7262 u30 30),Z276⟩,⟨(R Z1089 u93 93),Z4799,(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1862,Z5198,Z1862,Z1862⟩,⟨(R u113 Z2921 113),(R (R Z5732 u93 93) u106 106),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,(R Z4144 u78 78),(R Z7429 u88 88),Z406⟩,⟨Z1207,(R (R Z4910 u78 78) u93 93),Z1207,Z1207⟩,⟨(R u43 Z2211 43),Z5297,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u64 Z3213 64),(R Z6719 u88 88),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R u45 Z625 45),Z4366,(R Z7689 u92 92),(R u45 Z625 45)⟩,⟨Z1398,Z4993,Z1398,Z1398⟩,⟨(R u112 Z2474 112),Z5447,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3491,(R Z6869 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R (R Z6920 u16 16) u88 88),(R u1 Z9 1)⟩,⟨Z756,(R Z4448 u106 106),(R Z7773 u30 30),Z756⟩,⟨Z1423,(R Z5023 u106 106),Z1423,Z1423⟩,⟨(R u113 Z2513 113),(R (R Z5482 u102 102) u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z173,Z3735,(R (R Z7128 u30 30) u92 92),Z173⟩,⟨Z988,Z4735,Z988,Z988⟩,⟨(R u64 Z1643 64),(R Z5120 u78 78),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2688 49),(R Z5625 u102 102),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z329,(R Z4020 u102 102),(R (R Z7322 u16 16) u92 92),Z329⟩,⟨Z1130,Z4828,Z1130,Z1130⟩,⟨Z1950,(R Z5224 u93 93),Z1950,Z1950⟩,⟨(R Z2996 u106 106),Z5787,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z484,Z4192,(R Z7504 u88 88),Z484⟩,⟨Z1296,Z4936,Z1296,Z1296⟩,⟨Z2242,Z5353,Z2242,Z2242⟩,⟨Z3326,(R (R Z6773 u16 16) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R Z6962 u30 30),(R u65 Z32 65)⟩,⟨(R Z824 u78 78),(R (R Z4522 u93 93) u102 102),(R Z7806 u104 104),(R Z824 u78 78)⟩,⟨(R Z1489 u30 30),(R Z5060 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2531 49),(R Z5521 u93 93),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z193,Z3810,(R Z7175 u16 16),Z193⟩,⟨Z1004,(R Z4754 u78 78),Z1004,Z1004⟩,⟨Z1756,(R (R (R Z5142 u78 78) u93 93) u106 106),Z1756,Z1756⟩,⟨Z2801,Z5665,Z2801,Z2801⟩⟩,⟨⟨Z350,Z4070,(R (R (R Z7353 u16 16) u30 30) u92 92),Z350⟩,⟨Z1154,(R (R Z4853 u93 93) u106 106),Z1154,Z1154⟩,⟨Z2017,Z5249,Z2017,Z2017⟩,⟨Z3047,(R Z5842 u106 106),Z3047,Z3047⟩⟩,⟨⟨(R u107 Z545 107),(R Z4232 u106 106),(R (R Z7588 u30 30) u92 92),(R u107 Z545 107)⟩,⟨Z1327,Z4956,Z1327,Z1327⟩,⟨(R u45 Z2301 45),Z5389,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3392,(R Z6809 u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R Z7002 u30 30),(R u65 Z65 65)⟩,⟨Z921,Z4578,Z921,Z921⟩,⟨Z1581,(R Z5079 u78 78),Z1581,Z1581⟩,⟨(R u113 Z2603 113),(R Z5553 u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z256,Z3861,(R Z7238 u92 92),Z256⟩,⟨Z1042,Z4774,Z1042,Z1042⟩,⟨Z1837,(R (R Z5169 u78 78) u102 102),Z1837,Z1837⟩,⟨Z2831,(R (R Z5709 u93 93) u102 102),Z2831,Z2831⟩⟩,⟨⟨Z376,Z4118,(R Z7402 u30 30),Z376⟩,⟨Z1190,(R Z4882 u102 102),Z1190,Z1190⟩,⟨(R (R Z2075 u48 48) u56 56),Z5274,(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z6254 u16 16) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4320,(R (R Z7652 u30 30) u88 88),(R Z591 u16 16)⟩,⟨(R Z1357 u92 92),Z4978,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2327 109),Z5430,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3454,(R Z6841 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R (R Z7056 u16 16) u88 88),(R u65 Z126 65)⟩,⟨Z956,(R Z4645 u102 102),Z956,Z956⟩,⟨Z1607,(R Z5101 u78 78),Z1607,Z1607⟩,⟨(R u120 Z2659 120),(R Z5598 u93 93),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3885,Z7270,(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1094 u93 93),Z4803,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1878,(R Z5202 u106 106),Z1878,Z1878⟩,⟨(R u113 Z2937 113),(R (R Z5742 u93 93) u106 106),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4150 u78 78),Z7442,(R u65 Z437 65)⟩,⟨Z1218,(R Z4914 u78 78),Z1218,Z1218⟩,⟨(R u43 Z2216 43),Z5313,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3252,Z6724,Z3252,Z3252⟩⟩,⟨⟨(R u109 Z659 109),(R Z4380 u93 93),(R Z7703 u30 30),(R u109 Z659 109)⟩,⟨Z1404,Z5001,Z1404,Z1404⟩,⟨(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),(R Z5454 u93 93),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128)⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,(R (R Z6926 u16 16) u104 104),(R u65 Z20 65)⟩,⟨(R Z774 u111 111),(R Z4470 u93 93),(R Z7778 u30 30),(R Z774 u111 111)⟩,⟨Z1427,(R (R Z5030 u102 102) u106 106),Z1427,Z1427⟩,⟨(R u113 Z2518 113),Z5491,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z179,Z3741,(R Z7137 u30 30),Z179⟩,⟨Z992,Z4739,Z992,Z992⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R Z5127 u78 78) u93 93),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2714 113),(R Z5632 u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z335,Z4040,(R Z7327 u16 16),Z335⟩,⟨Z1140,(R Z4832 u106 106),Z1140,Z1140⟩,⟨Z1959,Z5232,Z1959,Z1959⟩,⟨(R u43 Z3005 43),Z5799,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4212 u93 93),(R (R Z7522 u30 30) u92 92),(R (R Z508 u78 78) u106 106)⟩,⟨(R Z1305 u93 93),Z4940,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2250 43),(R Z5363 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3345,(R Z6781 u88 88),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R Z6974 u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4544 u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R Z5064 u78 78),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2551 113),Z5529,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3818,(R (R Z7182 u16 16) u104 104),(R u1 Z206 1)⟩,⟨Z1008,(R Z4758 u78 78),Z1008,Z1008⟩,⟨(R Z1780 u102 102),(R (R Z5149 u78 78) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2809 u56 56),(R Z5672 u102 102),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z354,(R Z4080 u93 93),(R (R Z7362 u16 16) u30 30),Z354⟩,⟨Z1158,(R Z4860 u102 102),Z1158,Z1158⟩,⟨Z2022,Z5257,Z2022,Z2022⟩,⟨(R u64 Z3059 64),(R Z5993 u30 30),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4254,(R Z7600 u30 30),(R u107 Z556 107)⟩,⟨Z1339,(R Z4960 u106 106),Z1339,Z1339⟩,⟨(R u45 Z2310 45),(R Z5405 u106 106),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3397,(R (R Z6819 u88 88) u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R Z7006 u30 30),(R u65 Z69 65)⟩,⟨Z926,(R Z4592 u102 102),Z926,Z926⟩,⟨Z1585,(R Z5085 u78 78),Z1585,Z1585⟩,⟨(R u113 Z2614 113),(R Z5563 u102 102),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z3873,(R (R Z7248 u30 30) u92 92),Z263⟩,⟨Z1057,Z4781,Z1057,Z1057⟩,⟨Z1847,(R Z5177 u78 78),Z1847,Z1847⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z5716 u93 93),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z380,(R Z4126 u78 78),(R Z7411 u88 88),Z380⟩,⟨Z1194,(R Z4893 u106 106),Z1194,Z1194⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5282,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z6453 u88 88) u92 92),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z609,Z4334,(R (R Z7656 u30 30) u88 88),Z609⟩,⟨Z1362,Z4982,Z1362,Z1362⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5434,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3460,(R Z6849 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3707,(R Z7070 u88 88),Z141⟩,⟨Z960,(R Z4650 u106 106),Z960,Z960⟩,⟨Z1617,(R Z5105 u78 78),Z1617,Z1617⟩,⟨Z2663,(R (R Z5602 u93 93) u106 106),Z2663,Z2663⟩⟩,⟨⟨Z302,(R Z3978 u78 78),Z7285,Z302⟩,⟨Z1099,(R Z4807 u106 106),Z1099,Z1099⟩,⟨(R Z1885 u104 104),Z5209,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u62 Z2957 62),(R Z5755 u106 106),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨Z460,(R Z4156 u78 78),(R Z7448 u92 92),Z460⟩,⟨(R Z1225 u56 56),Z4921,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u43 Z2223 43),Z5317,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z6739 u30 30),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4398 u106 106),(R (R Z7736 u30 30) u92 92),(R Z693 u16 16)⟩,⟨(R Z1410 u92 92),(R Z5005 u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2495 49),(R Z5461 u93 93),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3517,(R Z6892 u30 30),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,(R Z6934 u88 88),(R u65 Z24 65)⟩,⟨(R u112 Z810 112),Z4480,(R (R Z7784 u30 30) u104 104),(R u112 Z810 112)⟩,⟨Z1431,Z5039,Z1431,Z1431⟩,⟨(R u49 Z2523 49),Z5507,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,Z3773,(R Z7141 u30 30),Z185⟩,⟨Z996,(R Z4743 u102 102),Z996,Z996⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5131 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2734,Z5651,Z2734,Z2734⟩⟩,⟨⟨Z342,(R Z4052 u78 78),(R (R (R Z7333 u16 16) u88 88) u92 92),Z342⟩,⟨(R Z1144 u88 88),Z4840,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1966,Z5237,Z1966,Z1966⟩,⟨(R u107 Z3031 107),Z5815,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z512,Z4220,(R Z7531 u30 30),Z512⟩,⟨Z1310,(R Z4944 u102 102),Z1310,Z1310⟩,⟨(R u112 (R u107 Z2274 107) 112),Z5373,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3357,Z6788,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R Z6986 u104 104),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4558 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1573,(R Z5070 u78 78),Z1573,Z1573⟩,⟨(R u113 Z2555 113),(R Z5539 u93 93),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z7192 u92 92),(R u65 Z226 65)⟩,⟨Z1019,(R (R Z4762 u78 78) u106 106),Z1019,Z1019⟩,⟨(R u43 Z1789 43),(R Z5156 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2817 120),(R Z5684 u102 102),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z360,Z4088,(R (R Z7366 u16 16) u30 30),Z360⟩,⟨Z1164,Z4867,Z1164,Z1164⟩,⟨(R (R Z2046 u104 104) u111 111),(R Z5261 u93 93),(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨Z3067,(R Z6065 u30 30),Z3067,Z3067⟩⟩,⟨⟨Z565,Z4274,Z7610,Z565⟩,⟨Z1343,Z4967,Z1343,Z1343⟩,⟨(R u109 Z2315 109),Z5419,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3417,(R (R Z6823 u88 88) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,Z7014,(R u1 Z89 1)⟩,⟨Z931,Z4612,Z931,Z931⟩,⟨Z1589,(R Z5090 u78 78),Z1589,Z1589⟩,⟨Z2628,Z5571,Z2628,Z2628⟩⟩,⟨⟨Z270,Z3877,(R Z7257 u30 30),Z270⟩,⟨Z1065,Z4789,Z1065,Z1065⟩,⟨Z1856,Z5193,Z1856,Z1856⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R Z5725 u93 93) u102 102),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4134 u78 78),(R (R Z7424 u88 88) u92 92),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1199 u88 88),(R Z4906 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2177,(R Z5289 u102 102),Z2177,Z2177⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R Z6577 u30 30) u104 104),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z615 u92 92),Z4342,(R Z7662 u88 88),(R Z615 u92 92)⟩,⟨Z1382,Z4988,Z1382,Z1382⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5443 u93 93),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3465,(R Z6857 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z161,Z3713,(R Z7098 u30 30),Z161⟩,⟨Z971,(R Z4682 u106 106),Z971,Z971⟩,⟨(R Z1621 u93 93),(R (R Z5109 u78 78) u106 106),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2669,Z5610,Z2669,Z2669⟩⟩,⟨⟨Z308,Z3992,(R (R Z7297 u16 16) u92 92),Z308⟩,⟨Z1107,Z4816,Z1107,Z1107⟩,⟨(R Z1889 u104 104),Z5213,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u62 Z2963 62),(R (R Z5762 u102 102) u106 106),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z471,(R Z4164 u78 78),(R (R Z7455 u30 30) u104 104),Z471⟩,⟨Z1255,Z4925,Z1255,Z1255⟩,⟨(R u107 Z2228 107),(R Z5321 u106 106),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6757,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4424,(R Z7741 u92 92),(R (R Z697 u16 16) u30 30)⟩,⟨Z1415,Z5012,Z1415,Z1415⟩,⟨(R u49 Z2505 49),Z5466,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3525,Z6896,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,(R Z6917 u16 16),(R u1 Z5 1)⟩,⟨(R Z749 u16 16),(R Z4440 u102 102),(R Z7769 u30 30),(R Z749 u16 16)⟩,⟨Z1420,Z5020,Z1420,Z1420⟩,⟨(R u113 Z2510 113),(R Z5475 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z166,Z3721,(R Z7110 u88 88),Z166⟩,⟨Z984,(R Z4692 u106 106),Z984,Z984⟩,⟨Z1630,(R Z5117 u78 78),Z1630,Z1630⟩,⟨Z2678,(R Z5619 u106 106),Z2678,Z2678⟩⟩,⟨⟨Z321,Z4012,(R (R Z7310 u16 16) u92 92),Z321⟩,⟨Z1126,Z4825,Z1126,Z1126⟩,⟨(R u109 Z1931 109),Z5221,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2993 u106 106) u126 126),Z5773,(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨Z478,(R Z4186 u78 78),(R Z7492 u30 30),Z478⟩,⟨Z1283,Z4930,Z1283,Z1283⟩,⟨(R u107 Z2239 107),Z5340,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3322,(R (R Z6769 u16 16) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,(R Z6949 u92 92),(R u65 Z29 65)⟩,⟨(R u112 Z821 112),(R Z4514 u93 93),(R Z7792 u30 30),(R u112 Z821 112)⟩,⟨Z1439,(R Z5057 u78 78),Z1439,Z1439⟩,⟨(R u49 Z2528 49),(R Z5515 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z190,Z3797,Z7148,Z190⟩,⟨Z1001,(R Z4751 u78 78),Z1001,Z1001⟩,⟨Z1749,(R (R Z5139 u78 78) u93 93),Z1749,Z1749⟩,⟨(R u120 Z2773 120),(R Z5662 u93 93),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z347,Z4064,(R (R Z7339 u16 16) u88 88),Z347⟩,⟨Z1150,(R Z4849 u93 93),Z1150,Z1150⟩,⟨Z1997,Z5246,Z1997,Z1997⟩,⟨(R u107 Z3042 107),(R (R Z5827 u102 102) u106 106),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4229 u106 106),(R Z7570 u88 88),(R u43 Z530 43)⟩,⟨Z1321,Z4952,Z1321,Z1321⟩,⟨(R u45 Z2297 45),Z5381,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3382,(R Z6800 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R Z6996 u92 92),(R u65 Z62 65)⟩,⟨Z907,(R Z4566 u106 106),Z907,Z907⟩,⟨Z1578,(R Z5076 u78 78),Z1578,Z1578⟩,⟨(R u49 Z2579 49),(R Z5545 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z3858,(R (R Z7229 u30 30) u88 88),Z244⟩,⟨(R Z1038 u88 88),Z4771,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u107 Z1827 107),(R Z5164 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2822 120),(R Z5695 u106 106),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z372,(R Z4098 u106 106),(R (R Z7386 u16 16) u104 104),Z372⟩,⟨Z1187,(R Z4876 u102 102),Z1187,Z1187⟩,⟨Z2056,(R Z5269 u102 102),Z2056,Z2056⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6238 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4314,(R (R Z7645 u88 88) u92 92),(R Z588 u16 16)⟩,⟨(R Z1354 u92 92),Z4972,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2324 109),Z5424,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3439,(R Z6833 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3679,(R Z7044 u30 30),(R u65 Z116 65)⟩,⟨Z941,(R Z4637 u102 102),Z941,Z941⟩,⟨Z1604,(R Z5095 u78 78),Z1604,Z1604⟩,⟨Z2652,(R Z5592 u106 106),Z2652,Z2652⟩⟩,⟨⟨Z285,Z3882,(R Z7263 u30 30),Z285⟩,⟨(R Z1090 u93 93),Z4800,(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1863,Z5199,Z1863,Z1863⟩,⟨(R u113 Z2924 113),(R Z5735 u93 93),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4146 u78 78) u93 93),(R Z7430 u88 88),(R u1 Z408 1)⟩,⟨Z1209,(R Z4911 u78 78),Z1209,Z1209⟩,⟨(R u43 Z2212 43),(R Z5300 u106 106),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 Z3218 64),(R Z6721 u92 92),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4368,(R Z7695 u92 92),(R u45 Z628 45)⟩,⟨Z1399,(R Z4994 u102 102),Z1399,Z1399⟩,⟨(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R Z5448 u106 106),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128)⟩,⟨Z3495,(R Z6870 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,(R (R Z6922 u16 16) u92 92),(R u1 Z14 1)⟩,⟨Z758,Z4457,(R Z7774 u30 30),Z758⟩,⟨Z1424,Z5026,Z1424,Z1424⟩,⟨(R u113 Z2515 113),(R Z5485 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z176,Z3737,(R Z7129 u92 92),Z176⟩,⟨Z989,Z4736,Z989,Z989⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5121 u78 78) u106 106),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2694 49),(R (R Z5626 u102 102) u106 106),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z330,Z4024,(R (R Z7323 u16 16) u30 30),Z330⟩,⟨Z1131,Z4829,Z1131,Z1131⟩,⟨Z1953,Z5225,Z1953,Z1953⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z5790 u102 102) u106 106),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z488,Z4194,(R (R Z7506 u88 88) u104 104),Z488⟩,⟨(R Z1301 u93 93),Z4937,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2244 43),Z5354,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3327,(R Z6775 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z6963,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4524 u93 93) u102 102),Z7810,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1490 u30 30),(R Z5061 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2532 49),Z5522,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z3811,(R (R Z7176 u16 16) u88 88),Z194⟩,⟨Z1005,(R Z4755 u78 78),Z1005,Z1005⟩,⟨Z1773,(R (R Z5145 u78 78) u93 93),Z1773,Z1773⟩,⟨Z2804,(R Z5666 u106 106),Z2804,Z2804⟩⟩,⟨⟨Z351,Z4072,(R (R Z7355 u16 16) u92 92),Z351⟩,⟨Z1155,(R Z4856 u93 93),Z1155,Z1155⟩,⟨Z2018,(R Z5250 u102 102),Z2018,Z2018⟩,⟨Z3052,Z5851,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z548 107),Z4244,(R Z7597 u30 30),(R u107 Z548 107)⟩,⟨(R Z1330 u30 30),Z4957,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2303 45),(R (R Z5391 u102 102) u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3393,Z6810,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R (R Z7003 u30 30) u104 104),(R u65 Z66 65)⟩,⟨Z922,Z4580,Z922,Z922⟩,⟨Z1582,(R (R Z5080 u78 78) u102 102),Z1582,Z1582⟩,⟨(R u113 Z2604 113),Z5556,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z258,Z3864,(R Z7239 u30 30),Z258⟩,⟨Z1044,Z4775,Z1044,Z1044⟩,⟨Z1840,(R (R Z5171 u78 78) u102 102),Z1840,Z1840⟩,⟨Z2833,(R Z5710 u93 93),Z2833,Z2833⟩⟩,⟨⟨(R Z377 u16 16),Z4120,Z7403,(R Z377 u16 16)⟩,⟨Z1191,(R Z4883 u106 106),Z1191,Z1191⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5276,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z6257 u16 16) u30 30),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z592,(R Z4328 u93 93),(R (R Z7653 u30 30) u88 88),Z592⟩,⟨(R Z1359 u92 92),Z4979,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R u109 Z2328 109) u111 111),Z5431,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3455,(R (R Z6842 u92 92) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R (R Z7058 u16 16) u92 92),(R u65 Z127 65)⟩,⟨Z957,(R Z4646 u102 102),Z957,Z957⟩,⟨Z1608,(R Z5102 u78 78),Z1608,Z1608⟩,⟨(R u120 Z2660 120),(R Z5599 u93 93),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3886,(R Z7272 u104 104),(R (R Z298 u78 78) u102 102)⟩,⟨Z1095,Z4804,Z1095,Z1095⟩,⟨Z1879,Z5205,Z1879,Z1879⟩,⟨Z2942,(R Z5751 u93 93),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),(R Z4151 u78 78),(R (R Z7444 u30 30) u92 92),(R u65 Z440 65)⟩,⟨Z1222,(R (R Z4915 u78 78) u106 106),Z1222,Z1222⟩,⟨(R u43 Z2217 43),Z5314,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6725 u104 104),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4382,(R (R Z7733 u30 30) u92 92),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1407 u92 92),(R Z5002 u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),(R Z5455 u93 93),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128)⟩,⟨Z3505,(R Z6885 u16 16),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R Z6928 u16 16),(R u65 Z21 65)⟩,⟨(R Z775 u111 111),(R Z4472 u93 93),(R Z7779 u30 30),(R Z775 u111 111)⟩,⟨Z1428,(R Z5033 u102 102),Z1428,Z1428⟩,⟨(R u113 Z2519 113),Z5493,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z182,Z3756,(R Z7138 u30 30),Z182⟩,⟨Z993,(R Z4740 u93 93),Z993,Z993⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5128 u78 78),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2720 113),Z5635,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z336,Z4046,(R Z7328 u16 16),Z336⟩,⟨Z1141,Z4835,Z1141,Z1141⟩,⟨Z1962,Z5234,Z1962,Z1962⟩,⟨(R u43 Z3009 43),Z5801,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z509 u106 106),Z4214,(R Z7523 u92 92),(R Z509 u106 106)⟩,⟨(R Z1306 u93 93),(R Z4941 u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2251 43),(R (R Z5367 u93 93) u106 106),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3351,(R Z6783 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R (R Z6976 u88 88) u104 104),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4552 u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R Z5065 u78 78) u102 102),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2552 113),Z5531,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3820,(R Z7184 u16 16),(R u1 Z207 1)⟩,⟨Z1009,(R Z4759 u78 78),Z1009,Z1009⟩,⟨(R Z1781 u106 106),(R Z5150 u78 78),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R Z2810 u56 56),Z5677,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z356,Z4082,(R (R Z7363 u16 16) u30 30),Z356⟩,⟨Z1160,Z4861,Z1160,Z1160⟩,⟨Z2041,(R Z5258 u93 93),Z2041,Z2041⟩,⟨Z3061,(R Z5994 u30 30),Z3061,Z3061⟩⟩,⟨⟨(R u107 Z557 107),Z4256,(R Z7601 u30 30),(R u107 Z557 107)⟩,⟨Z1340,Z4963,Z1340,Z1340⟩,⟨(R u45 Z2311 45),(R Z5407 u106 106),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3399,(R (R Z6820 u30 30) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R Z7007 u30 30),(R u65 Z70 65)⟩,⟨Z927,Z4596,Z927,Z927⟩,⟨Z1586,(R Z5087 u78 78),Z1586,Z1586⟩,⟨(R u113 Z2616 113),(R Z5565 u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z267,Z3874,(R Z7250 u92 92),Z267⟩,⟨Z1062,Z4783,Z1062,Z1062⟩,⟨Z1849,(R (R Z5180 u78 78) u106 106),Z1849,Z1849⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z5719 u93 93) u106 106),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z381,(R Z4128 u78 78),(R Z7414 u30 30),Z381⟩,⟨(R Z1196 u88 88),Z4902,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5284,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u45 Z3121 45),(R Z6481 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z612 u92 92),Z4336,(R (R Z7657 u30 30) u88 88),(R Z612 u92 92)⟩,⟨Z1365,(R Z4983 u102 102),Z1365,Z1365⟩,⟨(R u45 Z2336 45),(R Z5435 u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3462,(R (R Z6850 u30 30) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z158,Z3708,(R Z7085 u92 92),Z158⟩,⟨Z967,(R Z4652 u106 106),Z967,Z967⟩,⟨Z1618,(R Z5106 u78 78),Z1618,Z1618⟩,⟨(R u120 Z2665 120),(R Z5605 u93 93),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z304,(R Z3980 u78 78),(R Z7293 u16 16),Z304⟩,⟨Z1101,Z4810,Z1101,Z1101⟩,⟨(R Z1886 u104 104),Z5210,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u62 Z2958 62),Z5758,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z463,(R (R Z4158 u78 78) u102 102),(R Z7451 u92 92),Z463⟩,⟨(R Z1226 u56 56),Z4922,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u43 Z2224 43),Z5318,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3263 u111 111),(R Z6742 u104 104),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4400 u106 106),(R (R Z7737 u30 30) u92 92),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1411 u92 92),(R (R Z5006 u93 93) u106 106),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2496 49),(R Z5463 u93 93),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3519,Z6893,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z6937 u30 30),(R u65 Z25 65)⟩,⟨Z811,(R Z4484 u102 102),(R (R Z7785 u30 30) u104 104),Z811⟩,⟨Z1432,Z5041,Z1432,Z1432⟩,⟨(R u49 Z2524 49),Z5509,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z186,Z3774,(R Z7142 u30 30),Z186⟩,⟨Z997,Z4744,Z997,Z997⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5132 u78 78) u106 106),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u62 Z2751 62),(R Z5653 u93 93),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z343,Z4054,(R (R (R Z7334 u16 16) u30 30) u88 88),Z343⟩,⟨(R Z1145 u88 88),(R Z4841 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,Z5238,Z1967,Z1967⟩,⟨(R u107 Z3033 107),(R (R Z5817 u102 102) u106 106),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4222 u102 102),(R Z7532 u30 30),(R u43 Z516 43)⟩,⟨Z1311,Z4945,Z1311,Z1311⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z5374 u102 102),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3359,(R Z6794 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R (R Z6992 u30 30) u92 92),(R u1 Z42 1)⟩,⟨Z883,(R Z4560 u102 102),Z883,Z883⟩,⟨Z1574,(R Z5072 u78 78),Z1574,Z1574⟩,⟨(R u113 Z2556 113),(R Z5541 u93 93),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3842,(R Z7193 u30 30),(R u65 Z231 65)⟩,⟨Z1025,(R Z4765 u78 78),Z1025,Z1025⟩,⟨(R u43 Z1802 43),(R (R Z5157 u78 78) u102 102),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u120 Z2818 120),(R Z5686 u102 102),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z363,(R Z4090 u102 102),(R (R Z7367 u16 16) u30 30),Z363⟩,⟨Z1167,(R Z4868 u102 102),Z1167,Z1167⟩,⟨(R (R Z2047 u104 104) u111 111),(R (R Z5262 u93 93) u106 106),(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨(R u64 Z3070 64),(R Z6067 u30 30),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z573,Z4276,Z7630,Z573⟩,⟨Z1350,(R Z4968 u93 93),Z1350,Z1350⟩,⟨(R u109 Z2316 109),(R Z5420 u93 93),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3432,(R Z6824 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R Z7016 u104 104),(R u1 Z91 1)⟩,⟨Z932,Z4620,Z932,Z932⟩,⟨Z1590,(R (R Z5091 u78 78) u93 93),Z1590,Z1590⟩,⟨Z2648,(R Z5574 u106 106),Z2648,Z2648⟩⟩,⟨⟨Z271,Z3878,(R Z7258 u30 30),Z271⟩,⟨Z1067,(R Z4791 u102 102),Z1067,Z1067⟩,⟨Z1858,Z5194,Z1858,Z1858⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R (R Z5726 u93 93) u102 102) u106 106),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4138 u78 78),(R (R Z7425 u30 30) u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1203,(R Z4907 u78 78),Z1203,Z1203⟩,⟨Z2178,(R Z5291 u102 102),Z2178,Z2178⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z6605 u104 104),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R Z616 u92 92),Z4344,(R Z7665 u88 88),(R Z616 u92 92)⟩,⟨Z1383,Z4990,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5444,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3467,Z6860,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z162,Z3715,Z7099,Z162⟩,⟨Z979,(R Z4684 u106 106),Z979,Z979⟩,⟨(R Z1622 u93 93),(R Z5112 u78 78),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u120 Z2671 120),(R Z5611 u106 106),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z309,Z3996,(R (R Z7298 u16 16) u30 30),Z309⟩,⟨Z1108,Z4817,Z1108,Z1108⟩,⟨Z1890,(R Z5214 u102 102),Z1890,Z1890⟩,⟨(R u62 Z2965 62),(R Z5765 u102 102),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z472,(R (R Z4166 u78 78) u106 106),(R Z7456 u30 30),Z472⟩,⟨Z1267,(R Z4926 u93 93),Z1267,Z1267⟩,⟨(R u107 Z2229 107),Z5324,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R (R Z3289 u48 48) u56 56) 64),(R Z6758 u104 104),(R u64 (R (R Z3289 u48 48) u56 56) 64),(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩⟩,⟨⟨Z724,(R Z4426 u93 93),(R (R Z7742 u92 92) u104 104),Z724⟩,⟨Z1416,(R Z5013 u102 102),Z1416,Z1416⟩,⟨(R u113 Z2506 113),(R Z5467 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3527,(R Z6901 u16 16),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R Z6918 u16 16),(R u1 Z6 1)⟩,⟨Z750,Z4444,(R (R Z7770 u30 30) u104 104),Z750⟩,⟨Z1421,(R Z5021 u102 102),Z1421,Z1421⟩,⟨(R u113 Z2511 113),Z5478,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z167,Z3724,(R Z7111 u88 88),Z167⟩,⟨Z985,(R Z4733 u78 78),Z985,Z985⟩,⟨(R u64 Z1632 64),(R Z5118 u78 78),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2681,Z5622,Z2681,Z2681⟩⟩,⟨⟨Z323,Z4016,(R (R Z7320 u16 16) u88 88),Z323⟩,⟨Z1127,Z4826,Z1127,Z1127⟩,⟨Z1944,Z5222,Z1944,Z1944⟩,⟨(R Z2994 u126 126),(R Z5776 u106 106),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z480,(R Z4188 u78 78),(R (R Z7502 u88 88) u92 92),Z480⟩,⟨Z1284,(R Z4931 u106 106),Z1284,Z1284⟩,⟨(R u107 Z2240 107),Z5342,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3324,(R (R Z6770 u16 16) u30 30),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3582,(R Z6950 u30 30),(R u65 Z30 65)⟩,⟨(R u112 Z822 112),(R Z4516 u93 93),(R Z7797 u104 104),(R u112 Z822 112)⟩,⟨Z1477,(R Z5058 u78 78),Z1477,Z1477⟩,⟨(R u49 Z2529 49),Z5518,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z191,Z3799,Z7150,Z191⟩,⟨Z1002,(R Z4752 u78 78),Z1002,Z1002⟩,⟨Z1754,(R (R (R Z5140 u78 78) u93 93) u102 102),Z1754,Z1754⟩,⟨(R (R Z2785 u102 102) u126 126),Z5663,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z348,Z4066,(R (R Z7341 u16 16) u88 88),Z348⟩,⟨Z1151,(R Z4850 u93 93),Z1151,Z1151⟩,⟨Z1999,(R Z5247 u93 93),Z1999,Z1999⟩,⟨(R u107 Z3044 107),(R Z5836 u102 102),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4230 u106 106),(R Z7574 u88 88),(R u43 Z531 43)⟩,⟨Z1322,Z4954,Z1322,Z1322⟩,⟨(R u45 Z2299 45),(R Z5384 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3388,Z6801,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z6997 u92 92),(R u65 Z63 65)⟩,⟨Z908,(R Z4567 u106 106),Z908,Z908⟩,⟨Z1579,(R (R Z5077 u78 78) u93 93),Z1579,Z1579⟩,⟨(R u49 Z2588 49),Z5548,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3859,(R Z7230 u88 88),Z247⟩,⟨(R (R Z1040 u88 88) u92 92),Z4772,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u107 Z1828 107),(R (R Z5165 u78 78) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2823 120),(R Z5697 u106 106),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4100 u106 106),(R Z7399 u88 88),(R Z374 u16 16)⟩,⟨Z1188,(R (R Z4877 u102 102) u106 106),Z1188,Z1188⟩,⟨Z2062,Z5270,Z2062,Z2062⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z6246 u16 16) u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z589,Z4316,(R (R (R Z7646 u88 88) u92 92) u104 104),Z589⟩,⟨(R Z1355 u92 92),(R Z4973 u106 106),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2325 109),(R Z5425 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,(R (R Z6839 u30 30) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,Z7051,(R u65 Z117 65)⟩,⟨Z953,(R Z4639 u102 102),Z953,Z953⟩,⟨Z1605,(R (R Z5096 u78 78) u106 106),Z1605,Z1605⟩,⟨(R Z2653 u56 56),Z5595,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),Z3883,Z7265,(R Z294 u78 78)⟩,⟨Z1091,Z4801,Z1091,Z1091⟩,⟨Z1867,(R Z5200 u102 102),Z1867,Z1867⟩,⟨(R u113 Z2928 113),(R Z5737 u93 93),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4148 u78 78) u93 93),(R Z7434 u92 92),(R u1 Z414 1)⟩,⟨Z1213,(R Z4912 u78 78),Z1213,Z1213⟩,⟨(R u43 Z2213 43),(R Z5302 u106 106),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 Z3220 64),(R Z6722 u30 30),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4376,(R Z7697 u30 30),(R u45 Z634 45)⟩,⟨Z1400,(R Z4996 u106 106),Z1400,Z1400⟩,⟨(R u112 (R (R Z2483 u104 104) u111 111) 112),Z5451,(R u112 (R (R Z2483 u104 104) u111 111) 112),(R u112 (R (R Z2483 u104 104) u111 111) 112)⟩,⟨Z3496,(R Z6871 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R (R Z6923 u16 16) u30 30),(R u1 Z18 1)⟩,⟨(R Z772 u111 111),Z4458,(R (R Z7776 u30 30) u104 104),(R Z772 u111 111)⟩,⟨Z1425,Z5028,Z1425,Z1425⟩,⟨(R u113 Z2516 113),(R Z5487 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z177,Z3738,(R (R Z7131 u92 92) u104 104),Z177⟩,⟨Z990,Z4737,Z990,Z990⟩,⟨Z1654,(R Z5124 u78 78),Z1654,Z1654⟩,⟨(R u49 Z2700 49),(R Z5629 u102 102),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z332,(R Z4026 u106 106),(R Z7325 u16 16),Z332⟩,⟨Z1138,(R Z4830 u102 102),Z1138,Z1138⟩,⟨Z1955,(R Z5227 u102 102),Z1955,Z1955⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z5793 u102 102),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z499,Z4196,(R Z7507 u88 88),Z499⟩,⟨(R Z1302 u93 93),Z4938,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2245 43),Z5360,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3328,(R Z6777 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z6967,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4528 u93 93),Z7815,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1556,(R (R Z5062 u78 78) u93 93),Z1556,Z1556⟩,⟨(R u113 Z2549 113),(R Z5524 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R (R Z7179 u16 16) u30 30),(R u1 Z195 1)⟩,⟨Z1006,(R Z4756 u78 78),Z1006,Z1006⟩,⟨(R (R Z1778 u102 102) u106 106),(R (R Z5147 u78 78) u93 93),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨Z2806,Z5669,Z2806,Z2806⟩⟩,⟨⟨Z352,Z4074,(R (R (R Z7356 u16 16) u92 92) u104 104),Z352⟩,⟨Z1156,(R Z4858 u93 93),Z1156,Z1156⟩,⟨Z2020,(R Z5252 u106 106),Z2020,Z2020⟩,⟨(R u64 Z3053 64),(R Z5861 u106 106),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4250,(R Z7598 u30 30),(R u107 Z551 107)⟩,⟨(R Z1333 u30 30),(R Z4958 u102 102),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2306 45),(R Z5394 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3394,(R Z6812 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,(R Z7004 u30 30),(R u65 Z67 65)⟩,⟨Z923,Z4586,Z923,Z923⟩,⟨Z1583,(R Z5081 u78 78),Z1583,Z1583⟩,⟨(R u113 Z2605 113),Z5558,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z261,Z3866,Z7240,Z261⟩,⟨Z1051,(R Z4776 u102 102),Z1051,Z1051⟩,⟨Z1841,(R (R Z5172 u78 78) u106 106),Z1841,Z1841⟩,⟨Z2839,(R (R Z5711 u93 93) u106 106),Z2839,Z2839⟩⟩,⟨⟨(R Z378 u16 16),(R Z4122 u78 78),(R Z7405 u104 104),(R Z378 u16 16)⟩,⟨Z1192,Z4886,Z1192,Z1192⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5277 u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3105,(R (R Z6269 u16 16) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z596,Z4330,(R (R (R Z7654 u30 30) u88 88) u104 104),Z596⟩,⟨Z1360,(R Z4980 u93 93),Z1360,Z1360⟩,⟨Z2329,(R Z5432 u93 93),Z2329,Z2329⟩,⟨Z3456,(R Z6843 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R (R Z7059 u16 16) u30 30),(R u65 Z128 65)⟩,⟨Z958,(R Z4647 u102 102),Z958,Z958⟩,⟨Z1615,(R Z5103 u78 78),Z1615,Z1615⟩,⟨(R u120 Z2661 120),(R (R Z5600 u93 93) u102 102),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3889,Z7276,(R (R Z299 u78 78) u102 102)⟩,⟨Z1096,(R Z4805 u102 102),Z1096,Z1096⟩,⟨Z1883,Z5207,Z1883,Z1883⟩,⟨Z2946,(R Z5753 u102 102),Z2946,Z2946⟩⟩,⟨⟨Z455,(R Z4152 u78 78),(R Z7445 u92 92),Z455⟩,⟨(R Z1223 u56 56),(R Z4918 u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2218 43),Z5315,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z6732 u16 16),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z676,Z4384,(R (R Z7734 u30 30) u92 92),Z676⟩,⟨(R Z1408 u92 92),(R Z5003 u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2490 49),(R Z5457 u93 93),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3506,Z6886,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R Z6930 u16 16),(R u65 Z22 65)⟩,⟨(R Z776 u111 111),Z4474,(R (R Z7782 u30 30) u104 104),(R Z776 u111 111)⟩,⟨Z1429,(R Z5035 u102 102),Z1429,Z1429⟩,⟨(R u113 Z2521 113),(R Z5496 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z183,Z3763,(R (R Z7139 u30 30) u104 104),Z183⟩,⟨Z994,Z4741,Z994,Z994⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5129 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2725 113),(R Z5640 u106 106),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z340,Z4048,(R Z7330 u16 16),Z340⟩,⟨(R Z1142 u88 88),Z4837,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1964,Z5235,Z1964,Z1964⟩,⟨(R u43 Z3018 43),(R Z5804 u106 106),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4216,(R (R Z7525 u92 92) u104 104),(R (R Z510 u78 78) u106 106)⟩,⟨Z1307,Z4942,Z1307,Z1307⟩,⟨(R u43 Z2252 43),(R Z5370 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3352,(R Z6784 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z6978 u88 88),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4554,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z5066 u78 78),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2553 113),(R Z5532 u93 93),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R Z7186 u16 16),(R u1 Z213 1)⟩,⟨Z1012,(R (R Z4760 u78 78) u102 102),Z1012,Z1012⟩,⟨(R (R Z1782 u102 102) u106 106),(R (R Z5151 u78 78) u106 106),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R u120 Z2815 120),Z5679,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z357,Z4084,(R (R (R Z7364 u16 16) u30 30) u104 104),Z357⟩,⟨Z1161,(R Z4862 u106 106),Z1161,Z1161⟩,⟨(R (R Z2043 u104 104) u111 111),(R Z5259 u93 93),(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨(R u64 Z3063 64),(R Z6006 u104 104),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4270 u93 93),(R Z7602 u30 30),(R u107 Z558 107)⟩,⟨Z1341,Z4965,Z1341,Z1341⟩,⟨(R u45 Z2312 45),Z5416,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3412,(R Z6821 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3660,Z7009,(R u65 Z71 65)⟩,⟨Z928,(R Z4598 u106 106),Z928,Z928⟩,⟨Z1587,(R Z5088 u78 78),Z1587,Z1587⟩,⟨(R u113 Z2617 113),(R Z5566 u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z268,Z3875,(R (R Z7251 u92 92) u104 104),Z268⟩,⟨Z1063,Z4784,Z1063,Z1063⟩,⟨Z1850,(R (R Z5182 u78 78) u106 106),Z1850,Z1850⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z5722 u93 93),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z384,(R Z4130 u78 78),Z7415,Z384⟩,⟨(R Z1197 u88 88),(R Z4904 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2175,(R Z5285 u102 102),Z2175,Z2175⟩,⟨(R u109 Z3143 109),(R (R Z6545 u92 92) u104 104),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z613,(R Z4338 u102 102),(R (R Z7658 u30 30) u88 88),Z613⟩,⟨Z1371,Z4984,Z1371,Z1371⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5437 u106 106),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3463,(R Z6851 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z159,Z3710,(R Z7086 u30 30),Z159⟩,⟨Z969,Z4664,Z969,Z969⟩,⟨(R Z1619 u93 93),(R (R Z5107 u78 78) u102 102),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u120 Z2666 120),Z5608,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z305,Z3984,(R Z7294 u16 16),Z305⟩,⟨Z1102,Z4812,Z1102,Z1102⟩,⟨Z1887,(R Z5211 u93 93),Z1887,Z1887⟩,⟨(R u62 Z2959 62),Z5760,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z466,(R (R Z4160 u78 78) u102 102),(R Z7453 u30 30),Z466⟩,⟨(R Z1227 u56 56),Z4923,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2225 43),(R Z5319 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6754 u92 92),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4412,(R (R Z7738 u30 30) u92 92),(R (R Z695 u16 16) u30 30)⟩,⟨Z1412,(R Z5009 u93 93),Z1412,Z1412⟩,⟨(R u49 Z2497 49),Z5464,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3521,Z6894,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,Z6938,(R u65 Z26 65)⟩,⟨(R u112 Z812 112),Z4488,(R Z7787 u30 30),(R u112 Z812 112)⟩,⟨Z1433,(R Z5044 u106 106),Z1433,Z1433⟩,⟨(R u49 Z2525 49),(R Z5510 u93 93),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z187,Z3793,(R Z7143 u30 30),Z187⟩,⟨Z998,(R Z4745 u106 106),Z998,Z998⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5135 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u62 Z2754 62),(R Z5654 u93 93),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z344,Z4056,(R (R Z7336 u16 16) u88 88),Z344⟩,⟨(R Z1147 u88 88),(R Z4843 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1968,(R Z5239 u102 102),Z1968,Z1968⟩,⟨(R u107 Z3035 107),(R Z5820 u102 102),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4224 u102 102),(R Z7534 u30 30),(R u43 Z519 43)⟩,⟨Z1315,(R Z4946 u106 106),Z1315,Z1315⟩,⟨(R u107 Z2276 107),Z5375,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3372,(R Z6796 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z6993 u92 92),(R u1 Z43 1)⟩,⟨Z904,Z4562,Z904,Z904⟩,⟨Z1575,(R Z5073 u78 78),Z1575,Z1575⟩,⟨(R u113 Z2557 113),Z5542,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3843,Z7194,(R u65 Z232 65)⟩,⟨Z1031,(R Z4767 u78 78),Z1031,Z1031⟩,⟨(R u107 Z1815 107),(R Z5158 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2819 120),(R Z5687 u106 106),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z365,(R Z4092 u102 102),(R (R Z7368 u16 16) u30 30),Z365⟩,⟨Z1173,(R Z4870 u106 106),Z1173,Z1173⟩,⟨(R Z2048 u111 111),(R Z5265 u93 93),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 Z3071 64),(R Z6078 u104 104),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z579,(R Z4284 u102 102),(R (R Z7634 u30 30) u88 88),Z579⟩,⟨Z1351,Z4969,Z1351,Z1351⟩,⟨(R u109 Z2317 109),Z5421,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3433,(R Z6826 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R Z7022 u104 104),(R u1 Z100 1)⟩,⟨Z933,(R Z4624 u102 102),Z933,Z933⟩,⟨Z1591,(R Z5092 u78 78),Z1591,Z1591⟩,⟨(R Z2649 u56 56),(R Z5576 u106 106),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z272,Z3879,(R (R Z7259 u30 30) u104 104),Z272⟩,⟨Z1071,(R Z4793 u106 106),Z1071,Z1071⟩,⟨Z1859,Z5196,Z1859,Z1859⟩,⟨Z2893,(R (R Z5729 u93 93) u102 102),Z2893,Z2893⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4140 u78 78),(R Z7426 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1204,(R Z4908 u78 78),Z1204,Z1204⟩,⟨Z2179,(R Z5292 u106 106),Z2179,Z2179⟩,⟨(R u62 (R Z3183 u30 30) 62),Z6713,(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4346 u106 106),(R Z7685 u88 88),(R Z617 u92 92)⟩,⟨Z1385,(R Z4991 u93 93),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5445,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3488,(R Z6863 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z163,Z3716,Z7100,Z163⟩,⟨Z980,(R Z4689 u106 106),Z980,Z980⟩,⟨Z1623,(R Z5114 u78 78),Z1623,Z1623⟩,⟨(R u120 Z2672 120),Z5614,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z310,Z4004,(R Z7303 u16 16),Z310⟩,⟨Z1111,(R Z4818 u102 102),Z1111,Z1111⟩,⟨(R u45 Z1892 45),Z5215,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2970,(R Z5767 u102 102),Z2970,Z2970⟩⟩,⟨⟨Z474,(R (R Z4168 u78 78) u106 106),(R Z7457 u30 30),Z474⟩,⟨Z1276,Z4927,Z1276,Z1276⟩,⟨(R u107 Z2230 107),Z5326,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3318,(R Z6765 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R Z746 u16 16),(R Z4428 u93 93),(R (R Z7748 u92 92) u104 104),(R Z746 u16 16)⟩,⟨Z1417,Z5014,Z1417,Z1417⟩,⟨(R u113 Z2507 113),Z5470,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3533,(R Z6908 u30 30),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39239 ok39239)
