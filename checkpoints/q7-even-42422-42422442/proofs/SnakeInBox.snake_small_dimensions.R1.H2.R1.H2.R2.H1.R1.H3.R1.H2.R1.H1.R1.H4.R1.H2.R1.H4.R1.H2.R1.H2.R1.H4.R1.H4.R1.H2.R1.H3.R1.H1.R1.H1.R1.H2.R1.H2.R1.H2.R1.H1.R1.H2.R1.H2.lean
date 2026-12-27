import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s14074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 103364831543304) (lf 57349) (lf 57349)) (lf 64324987297813) (lf 1621353597059760200) (lf 837748703984304144)) (node (node (lf 7379454317793767399556) (lf 10738302996) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1614019) (lf 3326217) (lf 14227767324)) (node (node (lf 188435) (lf 846774597486788644) (lf 188435) (lf 188435)) (lf 61028331806735) (lf 3375457) (lf 92367433236520)) (node (lf 8412526037914533249156) (lf 1810643) (lf 107212987432990) (lf 112158642765900))) (node (node (node (lf 1409359877) (lf 103363220275208) (lf 1409359877) (lf 1409359877)) (lf 3825639465) (lf 69826438324303) (lf 711652310450946072)) (node (node (lf 42333143965709) (lf 90170691747876) (lf 42333143965709) (lf 42333143965709)) (lf 8412670172895966150788) (lf 3408159) (lf 116556688949276)) (node (node (lf 10268885128) (lf 103365502173226) (lf 10268885128) (lf 10268885128)) (lf 12396576851988690042896) (lf 3244397) (lf 13825065024)) (node (lf 57727112224777) (lf 6241820701) (lf 1597564) (lf 14161510420))) (node (node (node (lf 2617368583) (lf 103364831576076) (lf 2617368583) (lf 2617368583)) (lf 103916399648939) (lf 16443547861) (lf 810731502253277208)) (node (node (lf 113810124955787) (lf 93469226434602) (lf 113810124955787) (lf 113810124955787)) (lf 99135164195684672269221896) (lf 3309867) (lf 7379508364282998194206)) (node (node (lf 10551960982613777399830) (lf 12617351272) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 134154714497220) (lf 3441021) (lf 1032288)) (node (lf 59926403964941) (lf 843877) (lf 927853686511222860) (lf 122608164306980))) (node (node (node (lf 79791760605869320014209028) (lf 103364831592462) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 69823350956063) (lf 16846250171) (lf 86865713807388)) (node (node (lf 88520417976457) (lf 12617777232) (lf 88520417976457) (lf 88520417976457)) (lf 1679437) (lf 3293509) (lf 86869740879902)) (node (lf 303139) (lf 1630359) (lf 107212584779800) (lf 918836587021303866)) (node (lf 3959857203) (lf 7852597349) (lf 711647914417700880) (lf 14966816876)))) (node (node (node (node (lf 1138821) (lf 87970057912328) (lf 1138821) (lf 1138821)) (lf 103366241173668) (lf 1621353597059530792) (lf 927820696531877904)) (node (node (lf 2885804043) (lf 12616925204) (lf 2885804043) (lf 2885804043)) (lf 55531042054213) (lf 3375377) (lf 98960341893148)) (node (node (lf 10671562903) (lf 103365099716644) (lf 10671562903) (lf 10671562903)) (lf 999912930287337614) (lf 3490145) (lf 7527172396562072010796)) (node (lf 126455112851618) (lf 1827019) (lf 107212987940894) (lf 8456732768))) (node (node (node (lf 4630618117) (lf 103363220471816) (lf 4630618117) (lf 4630618117)) (lf 3825541145) (lf 111830139851395719213236274) (lf 756688304577249304)) (node (node (lf 112709673787525) (lf 91270202982438) (lf 112709673787525) (lf 112709673787525)) (lf 13893181639) (lf 3195173) (lf 92369580261406)) (node (node (lf 2080612379) (lf 103366039273522) (lf 2080612379) (lf 2080612379)) (lf 1745107) (lf 3342703) (lf 1032256)) (node (lf 11342766217) (lf 14832804045) (lf 107214464335924) (lf 122607493185586))) (node (node (node (lf 13355786375) (lf 87970326347788) (lf 13355786375) (lf 13355786375)) (lf 9224227824150620029082) (lf 2023543) (lf 837753101896597528)) (node (node (lf 927828394321764490) (lf 97867272749106) (lf 927828394321764490) (lf 927828394321764490)) (lf 110514207752328) (lf 3277113) (lf 810734802667208734)) (node (lf 88521357615247) (lf 729111) (lf 3383707) (lf 900818886352961588)) (node (lf 11611234445) (lf 1892581) (lf 13087260768) (lf 116009885696042))) (node (node (node (lf 110512261111943) (lf 846770197963816974) (lf 110512261111943) (lf 110512261111943)) (lf 12819316894) (lf 14093884496544902398014) (lf 86869740339228)) (node (node (lf 1204243) (lf 134153036365940) (lf 1204243) (lf 1204243)) (lf 44535388872717) (lf 3457357) (lf 11274813480)) (node (lf 1351843) (lf 5973385241) (lf 107212987154460) (lf 112158508154944)) (node (lf 837768498751226002) (lf 7315693637) (lf 7527028265980833103888) (lf 116011630952516)))) (node (node (node (node (lf 1204359) (lf 846766899026231304) (lf 1204359) (lf 1204359)) (lf 4228325427) (lf 7315742795) (lf 83567178907672)) (node (node (lf 13624254603) (lf 747687708834709540) (lf 13624254603) (lf 13624254603)) (lf 97926681115943859833552900) (lf 3293461) (lf 116553870213148)) (node (node (lf 1253401) (lf 90166933454884) (lf 1253401) (lf 1253401)) (lf 53331750412365) (lf 3228003) (lf 12080611380)) (node (lf 31338833174565) (lf 2056395) (lf 1335360) (lf 122606285062156))) (node (node (node (lf 9463472261) (lf 855758701360300040) (lf 9463472261) (lf 9463472261)) (lf 1531963) (lf 68727329415253) (lf 756688308737998872)) (node (node (lf 918828891648401546) (lf 91270203375654) (lf 918828891648401546) (lf 918828891648401546)) (lf 1646665) (lf 3326245) (lf 7600815249972386922526)) (node (node (lf 10671579275) (lf 134153036005432) (lf 10671579275) (lf 10671579275)) (lf 1744981) (lf 3277173) (lf 116561923440716)) (node (lf 10994736881380117200906) (lf 778271) (lf 109964249595968) (lf 122608298491966))) (node (node (node (lf 1122313) (lf 103363488907276) (lf 1122313) (lf 1122313)) (lf 12685099180) (lf 2023669) (lf 918817895189413912)) (node (node (lf 44531361898509) (lf 97867273175090) (lf 44531361898509) (lf 44531361898509)) (lf 5302231115) (lf 3375425) (lf 86867861569566)) (node (lf 8191210140627843104918) (lf 103367511432038938879508502) (lf 13086752803) (lf 98964368785460)) (node (lf 103915460010125) (lf 1925351) (lf 6862873421732043227152) (lf 950367284923760682))) (node (node (node (lf 92919001391241) (lf 90170691190804) (lf 92919001391241) (lf 92919001391241)) (lf 175926223028280) (lf 3285391) (lf 927833887449874460)) (node (node (lf 29139004497941) (lf 1098986071956291652) (lf 29139004497941) (lf 29139004497941)) (lf 100344827939107644646129676) (lf 3211601) (lf 837761897989619752)) (node (lf 1351717) (lf 761931) (lf 13086752796) (lf 116556688949312)) (node (lf 1482805) (lf 16443547813) (lf 116557896908816) (lf 720654014831771656)))) (node (node (node (node (lf 1597587) (lf 846767998537875464) (lf 1597587) (lf 1597587)) (lf 4228276247) (lf 15772246187) (lf 6641539518842936737816)) (node (node (lf 1155085) (lf 103365100175396) (lf 1155085) (lf 1155085)) (lf 125908377247941) (lf 3391773) (lf 109959619084316)) (node (node (lf 10330573028832560988180) (lf 103365233737766) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 53331750412305) (lf 3260777) (lf 12483264570)) (node (lf 57728185999399) (lf 6510321741) (lf 13691805772) (lf 1004407179904008204))) (node (node (node (lf 13221601413) (lf 738678309214519308) (lf 13221601413) (lf 13221601413)) (lf 11585104749883086422042) (lf 13724936101522781798452) (lf 10201563160)) (node (node (lf 43432789811215) (lf 93469226237994) (lf 43432789811215) (lf 43432789811215)) (lf 44535120437257) (lf 3326247) (lf 116558836432926)) (node (node (lf 10478164980977407000588) (lf 107764756873284) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 102762974726248130400632852) (lf 3187075) (lf 14227865684)) (node (lf 1053944578863022218) (lf 12986944728738600517712) (lf 954873085252239432) (lf 14966587500))) (node (node (node (lf 40134926082057) (lf 738678309348737038) (lf 40134926082057) (lf 40134926082057)) (lf 35738356244511) (lf 8389615723) (lf 83571340214296)) (node (node (lf 1225023080250851340) (lf 10738270264) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 15772262603) (lf 3547567) (lf 918821193858514974)) (node (lf 10805821592) (lf 1827015) (lf 107212048416784) (lf 927843783054721082)) (node (lf 1417361) (lf 1925315) (lf 79169132396560) (lf 122608298721342))) (node (node (node (lf 6198790635083801870468) (lf 10737877012) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 21475369016) (lf 3350935) (lf 524316)) (node (node (lf 83417800140907063963435012) (lf 846768000416923684) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 112713499443340) (lf 3424599) (lf 900812292772921384)) (node (lf 99517413531813) (lf 614427) (lf 13087014940) (lf 927851482723237960)) (node (lf 29140480991253) (lf 7047274535) (lf 810727106085814288) (lf 747685508200841224))))) (node (node (node (node (node (lf 90117) (lf 882793497022201864) (lf 90117) (lf 90117)) (lf 103915996995749) (lf 1621353597059760168) (lf 927820693310537744)) (node (node (lf 1138699) (lf 134151156957204) (lf 1138699) (lf 1138699)) (lf 1630403) (lf 3195149) (lf 786460)) (node (node (lf 253975) (lf 103365099323428) (lf 253975) (lf 253975)) (lf 100948774286038799349235726) (lf 3408225) (lf 92367433465896)) (node (lf 8412526040113556504708) (lf 1810635) (lf 900827138461597726) (lf 954876379156611150))) (node (node (node (lf 2483101701) (lf 74772159856648) (lf 2483101701) (lf 2483101701)) (lf 3825639449) (lf 69826438291535) (lf 711652312329994264)) (node (node (lf 42334217805837) (lf 90170691797028) (lf 42334217805837) (lf 42334217805837)) (lf 1630279) (lf 3473695) (lf 8322285596)) (node (node (lf 87971199107208) (lf 103365502402602) (lf 87971199107208) (lf 87971199107208)) (lf 696403) (lf 3309933) (lf 14227767360)) (node (lf 57728185999369) (lf 8389369933) (lf 1335422) (lf 116009483894820))) (node (node (node (lf 9597689991) (lf 882793497290637324) (lf 9597689991) (lf 9597689991)) (lf 138001394393267) (lf 16443547829) (lf 810731504132325400)) (node (node (lf 113810124955783) (lf 93469226631210) (lf 113810124955783) (lf 113810124955783)) (lf 110514274869385) (lf 3326251) (lf 7527082316872943042590)) (node (node (lf 10551960982613777399822) (lf 12617367660) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 729171) (lf 3506557) (lf 1032316)) (node (lf 59926403915789) (lf 876645) (lf 116561319788628) (lf 1004407181514620964))) (node (node (node (lf 84122371432583) (lf 1098966279539032078) (lf 84122371432583) (lf 84122371432583)) (lf 8523341883) (lf 1711436586065756252) (lf 900806791724777500)) (node (node (lf 9731940489) (lf 12617777256) (lf 9731940489) (lf 9731940489)) (lf 44535388921869) (lf 3342661) (lf 86869875097630)) (node (lf 319523) (lf 2023575) (lf 900827138058944536) (lf 102263037886522)) (node (lf 92487031319405306755432466) (lf 7047258181) (lf 92368640737296) (lf 134154580099188)))) (node (node (node (node (lf 1204357) (lf 1098966279136378888) (lf 1204357) (lf 1204357)) (lf 134153036538034) (lf 1621353596925313064) (lf 79173293703184)) (node (node (lf 9597722763) (lf 12617121812) (lf 9597722763) (lf 9597722763)) (lf 46734143692805) (lf 3522833) (lf 102258876825628)) (node (node (lf 10268893319) (lf 103365099749412) (lf 10268893319) (lf 10268893319)) (lf 122059683872910) (lf 3514795) (lf 918828890439909420)) (node (lf 1035920284480454790) (lf 2056415) (lf 900827139132686376) (lf 87970057707528))) (node (node (node (lf 2483200005) (lf 103363220668424) (lf 2483200005) (lf 2483200005)) (lf 35737953542185) (lf 16846332147) (lf 7379454317788934766616)) (node (node (lf 112711552868493) (lf 103365234393126) (lf 112711552868493) (lf 112711552868493)) (lf 13490512007) (lf 3227941) (lf 6641584558137745408030)) (node (node (lf 3959660571) (lf 12617121848) (lf 3959660571) (lf 3959660571)) (lf 1728707) (lf 3482023) (lf 112163608428616)) (node (lf 11342749833) (lf 794719) (lf 918841538850160698) (lf 14966587448))) (node (node (node (lf 11208351879) (lf 1098966279404814348) (lf 11208351879) (lf 11208351879)) (lf 9224227824150619963546) (lf 1040503) (lf 837753102030815256)) (node (node (lf 927828394321764486) (lf 882803394237464626) (lf 927828394321764486) (lf 927828394321764486)) (lf 13490503816) (lf 3359035) (lf 810734802801426462)) (node (lf 105014166282395) (lf 778263) (lf 3408255) (lf 918833285130879028)) (node (lf 12684992677) (lf 1925349) (lf 13087260796) (lf 116011094589482))) (node (node (node (lf 84122371432581) (lf 103363623321614) (lf 84122371432581) (lf 84122371432581)) (lf 1564858) (lf 3162371) (lf 11274616860)) (node (node (lf 3422724115) (lf 107762877595716) (lf 3422724115) (lf 3422724115)) (lf 59928820162573) (lf 3490125) (lf 116559507521576)) (node (lf 1368227) (lf 6510288969) (lf 1335324) (lf 112158642372672)) (node (lf 1089973376486105250) (lf 7315693605) (lf 7600815242275805528080) (lf 14160855120)))) (node (node (node (node (lf 1597575) (lf 738665111048454152) (lf 1597575) (lf 1597575)) (lf 3825623079) (lf 7315742763) (lf 83571205439512)) (node (node (lf 11476787339) (lf 765702107344224292) (lf 11476787339) (lf 11476787339)) (lf 117111747322053) (lf 3326229) (lf 6442975260)) (node (node (lf 31337759301653) (lf 103365233541158) (lf 31337759301653) (lf 31337759301653)) (lf 44535523155985) (lf 3309923) (lf 12080627764)) (node (lf 22542605918217) (lf 1663131) (lf 548928) (lf 116011094343692))) (node (node (node (lf 11074084997) (lf 74773770665992) (lf 11074084997) (lf 11074084997)) (lf 32439015923739) (lf 68727329415221) (lf 10201071640)) (node (node (lf 918828891447050372) (lf 91270203408422) (lf 918828891447050372) (lf 918828891447050372)) (lf 57729259987013) (lf 3162407) (lf 756691607138664478)) (node (node (lf 12550660251) (lf 104466221989950) (lf 12550660251) (lf 12550660251)) (lf 64327672045589) (lf 3309941) (lf 13691224140)) (node (lf 102815948431499) (lf 1827023) (lf 116561319460928) (lf 122608701145156))) (node (node (node (lf 22541666230281) (lf 103363489103884) (lf 22541666230281) (lf 22541666230281)) (lf 12685050028) (lf 2015476) (lf 918817895323631640)) (node (node (lf 44531361898505) (lf 12617777208) (lf 44531361898505) (lf 44531361898505)) (lf 7181295691) (lf 3408193) (lf 86869740617758)) (node (lf 8191210140627843104910) (lf 1728711) (lf 878288798419763216) (lf 98964503003188)) (node (lf 846771849111306380) (lf 1990887) (lf 684626316519211024) (lf 116009886089258))) (node (node (node (lf 110511187435657) (lf 91270202834964) (lf 110511187435657) (lf 110511187435657)) (lf 175926223028280) (lf 3293443) (lf 11543085084)) (node (node (lf 46731190542357) (lf 10738303080) (lf 46731190542357) (lf 46731190542357)) (lf 112713566560397) (lf 3391829) (lf 837761898123837480)) (node (lf 88255274378863047984037892) (lf 1007709) (lf 109964249595932) (lf 8456503360)) (node (lf 31339638579237) (lf 15369543845) (lf 9664692240) (lf 846754804398145544)))) (node (node (node (node (lf 7158066364012550996100) (lf 747672310303211528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 4228177943) (lf 137454725709994) (lf 7379409281792660979736)) (node (node (lf 15944059559947) (lf 855774099891798052) (lf 15944059559947) (lf 15944059559947)) (lf 8412670172896167502018) (lf 3490077) (lf 112158642372636)) (node (node (lf 10330573028832560988168) (lf 103365233934374) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 53331750395977) (lf 3309929) (lf 12483280954)) (node (lf 57727112241161) (lf 8389402717) (lf 13826023502) (lf 116007872856076))) (node (node (node (lf 13221798021) (lf 747685508469276684) (lf 13221798021) (lf 13221798021)) (lf 105016045559987) (lf 13724904574675183108148) (lf 10201579544)) (node (node (lf 9961593089371192508422) (lf 103365502828586) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 57730333745221) (lf 3162411) (lf 10603986974)) (node (node (lf 1279072873654468628) (lf 12617318480) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 1098999269653364932) (lf 3219847) (lf 14228095060)) (node (lf 1417261) (lf 1585320401457348696) (lf 109964250021960) (lf 14966587502))) (node (node (node (lf 79791760605864921497911300) (lf 747685508603494414) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 69823350956091) (lf 8389615675) (lf 83571340443672)) (node (node (lf 1225023080250834952) (lf 10738303032) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 13758980235) (lf 3178821) (lf 954849988864278558)) (node (lf 10805821584) (lf 2023647) (lf 107212584484888) (lf 954865381221597242)) (node (lf 1384593) (lf 1990851) (lf 927820693310242832) (lf 116011631607876))) (node (node (node (lf 7379382255801213173892) (lf 12617777172) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1597507) (lf 3178761) (lf 13422362652)) (node (node (lf 83418980840614172431630340) (lf 747687703466000420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 120960038027404) (lf 3359067) (lf 918826691282436136)) (node (lf 6641602578041397330052) (lf 1007643) (lf 13087244316) (lf 927851482857455688)) (node (lf 31339638464533) (lf 7449927719) (lf 810727106220032016) (lf 765699906710355976))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 87970057682952) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 134702322573477) (lf 13282128667113555558440) (lf 900799098767605776)) (node (node (lf 1006739467) (lf 103365099159572) (lf 1006739467) (lf 1006739467)) (lf 1663171) (lf 3293455) (lf 1015836)) (node (node (lf 188423) (lf 90166933258276) (lf 188423) (lf 188423)) (lf 100949364644900102929432590) (lf 3440993) (lf 11543248940)) (node (lf 10847144904496058220550) (lf 2056413) (lf 954870333990141982) (lf 116556554829908))) (node (node (node (lf 4630585349) (lf 74773770469384) (lf 4630585349) (lf 4630585349)) (lf 4362543145) (lf 1648378493627318350) (lf 711652312464211992)) (node (node (lf 81000833945388945089052676) (lf 765703206855852070) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 5302198343) (lf 3490079) (lf 8456503324)) (node (node (lf 10738671752) (lf 103365502418986) (lf 10738671752) (lf 10738671752)) (lf 680003) (lf 3342701) (lf 786496)) (node (lf 11342766245) (lf 6241755165) (lf 1597566) (lf 122606553661476))) (node (node (node (lf 10134560903) (lf 87970326118412) (lf 10134560903) (lf 10134560903)) (lf 105015911276715) (lf 16443416757) (lf 810731504266543128)) (node (node (lf 7600770206283894702214) (lf 93469226663978) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 13490503876) (lf 3162419) (lf 7822230222052832739358)) (node (node (lf 10551960982613777367054) (lf 134153036005484) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 729159) (lf 3539325) (lf 837768495059386420)) (node (lf 11611234469) (lf 942183) (lf 116561319805012) (lf 950352991003951142))) (node (node (node (lf 92919001325703) (lf 846766899428884494) (lf 92919001325703) (lf 92919001325703)) (lf 69823216705567) (lf 1711436586065690716) (lf 954849988058529820)) (node (node (lf 10805715085) (lf 12617777260) (lf 10805715085) (lf 10805715085)) (lf 59928551710733) (lf 3424585) (lf 86869875327006)) (node (lf 352291) (lf 1108007568218308758) (lf 107212585271320) (lf 954873077803057216)) (node (lf 102816485367955) (lf 7047258149) (lf 6641584550441164013584) (lf 122608298065982)))) (node (node (node (node (lf 1597573) (lf 6125057697579801018376) (lf 1597573) (lf 1597573)) (lf 134152566751396) (lf 1925227) (lf 79173293932560)) (node (node (lf 10403029131) (lf 12617351188) (lf 10403029131) (lf 10403029131)) (lf 97926681079912863791333380) (lf 3195157) (lf 109955995140124)) (node (node (lf 10671546515) (lf 103365099765796) (lf 10671546515) (lf 10671546515)) (lf 122059683840142) (lf 3539297) (lf 12080119860)) (node (lf 126455045701766) (lf 1826971) (lf 13087752250) (lf 87970057805832))) (node (node (node (lf 4630683653) (lf 103363220701192) (lf 4630683653) (lf 4630683653)) (lf 35737953542169) (lf 16443662515) (lf 7822176175558769311768)) (node (node (lf 774698310208405636) (lf 882796797167697958) (lf 774698310208405636) (lf 774698310208405636)) (lf 15503843527) (lf 3260709) (lf 7379454321087469649950)) (node (node (lf 3959676955) (lf 12617318456) (lf 3959676955) (lf 3959676955)) (lf 1990867) (lf 3424627) (lf 113263120072776)) (node (lf 92919873962120) (lf 778319) (lf 954870335869190202) (lf 14161510560))) (node (node (node (lf 13355835527) (lf 846766899294666764) (lf 13355835527) (lf 13355835527)) (lf 9224227823600260169882) (lf 2023667) (lf 900803496679899160)) (node (node (lf 1187857) (lf 97867272945714) (lf 1187857) (lf 1187857)) (lf 13490487432) (lf 3391803) (lf 900806791725056030)) (node (lf 105014166282383) (lf 581655) (lf 3506559) (lf 98964502741044)) (node (lf 11611185293) (lf 1990885) (lf 5829855753602429288464) (lf 122608164356138))) (node (node (node (lf 92919001325701) (lf 103363623354382) (lf 92919001325701) (lf 92919001325701)) (lf 12819316894) (lf 3227907) (lf 837761893560287260)) (node (node (lf 945853788618670227) (lf 107762877792324) (lf 945853788618670227) (lf 945853788618670227)) (lf 59928551661581) (lf 3359055) (lf 11275321384)) (node (lf 1400995) (lf 6510288921) (lf 1597468) (lf 113256140750912)) (node (lf 1089970077883973778) (lf 6778560549) (lf 756683910557270032) (lf 720652915320127496)))) (node (node (node (node (lf 1204363) (lf 738665112659066888) (lf 1204363) (lf 1204363)) (lf 4228325415) (lf 7449960491) (lf 83571339657240)) (node (node (lf 13624500363) (lf 801730904363253796) (lf 13624500363) (lf 13624500363)) (lf 125908377215173) (lf 3424537) (lf 8322023452)) (node (node (lf 31337759285257) (lf 91266444886054) (lf 31337759285257) (lf 31337759285257)) (lf 53331750412361) (lf 3178857) (lf 12482773050)) (node (lf 57727112241189) (lf 9224371956932425629850) (lf 1597504) (lf 122608164110348))) (node (node (node (lf 13221568645) (lf 846754804666581004) (lf 13221568645) (lf 13221568645)) (lf 11585104751532957909018) (lf 68727329300565) (lf 116558433779736)) (node (node (lf 918828891648401540) (lf 1098969579281874982) (lf 918828891648401540) (lf 918828891648401540)) (lf 40136939708425) (lf 3211559) (lf 102265185058846)) (node (node (lf 12550627475) (lf 107764756643908) (lf 12550627475) (lf 12550627475)) (lf 64327135043605) (lf 3252619) (lf 13691240524)) (node (lf 129205167038635) (lf 1826975) (lf 918844288233209928) (lf 14966587472))) (node (node (node (lf 40133852274697) (lf 103363489136652) (lf 40133852274697) (lf 40133852274697)) (lf 1564735) (lf 2056315) (lf 954846690329395224)) (node (node (lf 44531361882121) (lf 107762877497400) (lf 44531361882121) (lf 44531361882121)) (lf 5302214667) (lf 3506497) (lf 900806795214782494)) (node (lf 8191210140077751713934) (lf 2023635) (lf 13087408144) (lf 98964503232564)) (node (lf 11611218065) (lf 1892547) (lf 684626316653428752) (lf 116009886138410))) (node (node (node (lf 110512261177481) (lf 93469226123284) (lf 110512261177481) (lf 110512261177481)) (lf 21475369022) (lf 3318163) (lf 12080021532)) (node (node (lf 46731190509573) (lf 134151156957288) (lf 46731190509573) (lf 46731190509573)) (lf 121509793800333) (lf 3424597) (lf 92365419708456)) (node (lf 88255274414891845003001860) (lf 761883) (lf 116559171977244) (lf 8456732736)) (node (lf 31339638579221) (lf 1892455) (lf 9664708624) (lf 87970057191432)))) (node (node (node (node (lf 1089541) (lf 747672311913824264) (lf 1089541) (lf 1089541)) (lf 11437512784544570687510) (lf 68726792233005) (lf 7526983234382605828120)) (node (node (lf 15944059559941) (lf 882795697656070180) (lf 15944059559941) (lf 15944059559941)) (lf 8412634141899923931268) (lf 3522845) (lf 113256140750876)) (node (node (lf 88520954929289) (lf 103365233967142) (lf 88520954929289) (lf 88520954929289)) (lf 53331750395921) (lf 3342697) (lf 13422362688)) (node (lf 31338833158153) (lf 6510321693) (lf 1597536) (lf 14966587412))) (node (node (node (lf 1006706695) (lf 765699906978791436) (lf 1006706695) (lf 1006706695)) (lf 105016045559979) (lf 112434676543674628493180980) (lf 7379508360984463310872)) (node (node (lf 87420906365067) (lf 855777398426681386) (lf 87420906365067) (lf 87420906365067)) (lf 57729259970569) (lf 3195179) (lf 10604216350)) (node (node (lf 1279072873654468620) (lf 12617351248) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 120960574963908) (lf 3391869) (lf 14228111444)) (node (lf 24741897609229) (lf 1585320401457348688) (lf 109962102554696) (lf 950352990869733412))) (node (node (node (lf 79791760605869319544422404) (lf 765699907113009166) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 4362592287) (lf 8523833403) (lf 10603446300)) (node (node (lf 9731956877) (lf 10738319416) (lf 9731956877) (lf 9731956877)) (lf 15772278987) (lf 3195205) (lf 954849990743326750)) (node (lf 88521290481808) (lf 1826967) (lf 878288798956634136) (lf 900822188377571386)) (node (lf 11544101008) (lf 8929278100447367282850) (lf 6641539514444890226704) (lf 12617146448))) (node (node (node (lf 7379454313395251101828) (lf 107762877497364) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 565315) (lf 3211529) (lf 13690830876)) (node (node (lf 2080579607) (lf 747687705076613156) (lf 2080579607) (lf 2080579607)) (lf 990904631520952460) (lf 3391835) (lf 918826691416653864)) (node (lf 8412526040113757855906) (lf 104576584825608356753915930) (lf 13087260700) (lf 112158508318796)) (node (lf 64325255864357) (lf 15503777959) (lf 837748699823554576) (lf 801728703729385480))))) (node (node (node (node (node (lf 1106053) (lf 87970057879560) (lf 1106053) (lf 1106053)) (lf 134702859460773) (lf 13282128667113555558440) (lf 918813497277120528)) (node (node (lf 2885787659) (lf 103366038798356) (lf 2885787659) (lf 2885787659)) (lf 1613893) (lf 3326223) (lf 1032220)) (node (node (lf 10268893331) (lf 103365099520036) (lf 10268893331) (lf 10268893331)) (lf 122059683872966) (lf 3473761) (lf 11543756844)) (node (lf 92370185240710) (lf 1810587) (lf 107212987924510) (lf 116556689047636))) (node (node (node (lf 2483134469) (lf 882808890184990728) (lf 2483134469) (lf 2483134469)) (lf 4362543129) (lf 7852679219) (lf 6641584554839210524696)) (node (node (lf 112709673787531) (lf 801732003874881574) (lf 112709673787531) (lf 112709673787531)) (lf 6912794631) (lf 3522847) (lf 8456732700)) (node (node (lf 1269787) (lf 103366038847538) (lf 1269787) (lf 1269787)) (lf 942163) (lf 3285391) (lf 1015872)) (node (lf 92919941079177) (lf 8389369885) (lf 107214464319540) (lf 122606956314666))) (node (node (node (lf 11208302727) (lf 87970326315020) (lf 11208302727) (lf 11208302727)) (lf 138001528610995) (lf 1103514964915290292) (lf 837753097870065688)) (node (node (lf 927820697673220230) (lf 1098971778305130538) (lf 927820697673220230) (lf 927820697673220230)) (lf 110514207752328) (lf 3359031) (lf 810734800788160542)) (node (lf 88521357615255) (lf 974937) (lf 3359103) (lf 837768495193604148)) (node (lf 12684992683) (lf 106994141370981130044981282) (lf 13087244384) (lf 950357389318963242))) (node (node (node (lf 110511187370119) (lf 846767998940528654) (lf 110511187370119) (lf 110511187370119)) (lf 8523341855) (lf 14093884496544902529118) (lf 86867861291036)) (node (node (lf 10805715081) (lf 12617777262) (lf 10805715081) (lf 10805715081)) (lf 59928820162629) (lf 3391821) (lf 94569274638376)) (node (lf 417827) (lf 6510288981) (lf 107212585287704) (lf 109959619084352)) (node (lf 133603213615283) (lf 7852630117) (lf 6862945479326081286160) (lf 116011630723140)))) (node (node (node (node (lf 1138823) (lf 738665109437841416) (lf 1138823) (lf 1138823)) (lf 134153036538020) (lf 7449976939) (lf 810731499300290584)) (node (node (lf 11476770955) (lf 134153036005396) (lf 11476770955) (lf 11476770955)) (lf 97926681115941660810297348) (lf 3277077) (lf 112155286831132)) (node (node (lf 10671546503) (lf 1098981674178215972) (lf 10671546503) (lf 10671546503)) (lf 999912930287337614) (lf 3162467) (lf 12080382004)) (node (lf 1384489) (lf 1728715) (lf 524323) (lf 950352988990685192))) (node (node (node (lf 4630814725) (lf 103363220717576) (lf 4630814725) (lf 4630814725)) (lf 11511056563710483300376) (lf 2007157) (lf 756688308603781144)) (node (node (lf 7527046280383705464964) (lf 91270203179046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 13893165191) (lf 3309861) (lf 7527028273677414498334)) (node (node (lf 10671579283) (lf 12617351224) (lf 10671579283) (lf 10671579283)) (lf 1728659) (lf 3195253) (lf 116561655005256)) (node (lf 10994736873683535806474) (lf 1040479) (lf 107214866972730) (lf 14966816928))) (node (node (node (lf 13356032135) (lf 846770197829599244) (lf 13356032135) (lf 13356032135)) (lf 103916399665325) (lf 2023655) (lf 900803496814116888)) (node (node (lf 9346855575561) (lf 97867273142322) (lf 9346855575561) (lf 9346855575561)) (lf 1663051) (lf 3350935) (lf 954849988058808350)) (node (lf 8191075032088930599054) (lf 974871) (lf 3539327) (lf 900818889976905780)) (node (lf 12684992653) (lf 1876163) (lf 6641512492847125954576) (lf 1004407181917274154))) (node (node (node (lf 110511187370117) (lf 103363623370766) (lf 110511187370117) (lf 110511187370117)) (lf 1564830) (lf 3252619) (lf 92363272028188)) (node (node (lf 46731190509587) (lf 107762877825092) (lf 46731190509587) (lf 46731190509587)) (lf 100344237589254090412032012) (lf 3457359) (lf 810740298346299432)) (node (lf 1466531) (lf 5973286937) (lf 107214866432028) (lf 116556554731584)) (node (lf 8929061900174174208146) (lf 16443547845) (lf 9664200720) (lf 846753704886501384)))) (node (node (node (node (lf 1597579) (lf 747672308692598792) (lf 1597579) (lf 1597579)) (lf 4228325399) (lf 16846250155) (lf 6198817661073102192664)) (node (node (lf 7453250302387237781643) (lf 90170691354660) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 117111478853765) (lf 3375389) (lf 8456241180)) (node (node (lf 10330573011789929414664) (lf 1098969576328593446) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 44535523123217) (lf 3211625) (lf 12483035194)) (node (lf 31338833174537) (lf 6510321749) (lf 13423370312) (lf 950363984375562252))) (node (node (node (lf 11074117765) (lf 87970325626892) (lf 11074117765) (lf 11074117765)) (lf 11585104751532957843482) (lf 68727329169461) (lf 10201333784)) (node (node (lf 1171471) (lf 801734202898137130) (lf 1171471) (lf 1171471)) (lf 57729796874309) (lf 3309863) (lf 10603724830)) (node (node (lf 1279038238836817932) (lf 107764756840516) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 102762089264516544363790356) (lf 3449251) (lf 13825458254)) (node (lf 1053936882281627786) (lf 12986944728738600517712) (lf 927851487487967304) (lf 14966587496))) (node (node (node (lf 40134926016521) (lf 87970459844622) (lf 40134926016521) (lf 40134926016521)) (lf 4362592315) (lf 8523849851) (lf 83571205996568)) (node (node (lf 1224988445433233416) (lf 10738073656) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 13893214411) (lf 3522881) (lf 918821193724297246)) (node (lf 88521357598865) (lf 1728663) (lf 89619862372368) (lf 918836583665762362)) (node (lf 1417385) (lf 1990891) (lf 9663905808) (lf 1098994318964588586))) (node (node (node (lf 110512261243017) (lf 97867272699924) (lf 110512261243017) (lf 110512261243017)) (lf 175926223028280) (lf 3326211) (lf 12482723868)) (node (node (lf 46732801187861) (lf 747687701855387684) (lf 46732801187861) (lf 46732801187861)) (lf 120960038027460) (lf 3359063) (lf 92367432974376)) (node (lf 88255274414894044026257412) (lf 1007699) (lf 116561319460892) (lf 918844283602698312)) (node (lf 64325255864371) (lf 7449944167) (lf 7379508356586416799760) (lf 738678308946083848)))) (node (node (node (node (lf 872488965) (lf 801715505831755784) (lf 872488965) (lf 872488965)) (lf 4362543157) (lf 13429720636300764741676) (lf 7822131139562495524888)) (node (node (lf 24740957921293) (lf 90170691551268) (lf 24740957921293) (lf 24740957921293)) (lf 8412670170696942895236) (lf 3359007) (lf 116554675683356)) (node (node (lf 10738671766) (lf 91266445082662) (lf 10738671766) (lf 10738671766)) (lf 53331750363153) (lf 3178861) (lf 13690830912)) (node (lf 57728185999397) (lf 8389369941) (lf 1335420) (lf 116009885581332))) (node (node (node (lf 2617319431) (lf 87970325921804) (lf 2617319431) (lf 2617319431)) (lf 138001528627387) (lf 16443662549) (lf 7822230218754297856024)) (node (node (lf 113810124972175) (lf 882798996190953514) (lf 113810124972175) (lf 113810124972175)) (lf 57729796874249) (lf 3244331) (lf 10604232734)) (node (node (lf 1279072873654419468) (lf 12617367632) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 134155184283858) (lf 3416479) (lf 1015904)) (node (lf 59926403964965) (lf 1585320401457315920) (lf 109964250038344) (lf 116011094540324))) (node (node (node (lf 79791760605869320014209030) (lf 87970460139534) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 8523358271) (lf 16846315707) (lf 837756396002066460)) (node (node (lf 9731956873) (lf 107764757299268) (lf 9731956873) (lf 9731956873)) (lf 13893197963) (lf 3260741) (lf 954849990877544478)) (node (lf 10805772432) (lf 2023623) (lf 13087473688) (lf 918836586887086138)) (node (lf 1466419) (lf 7315726437) (lf 711647914283483152) (lf 14161510508))) (node (node (node (lf 7379454317793767399558) (lf 10738270228) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 614467) (lf 3293449) (lf 13825064988)) (node (node (lf 204823) (lf 846770199440212004) (lf 204823) (lf 204823)) (lf 120960037978252) (lf 3318163) (lf 927833888658145320)) (node (lf 8412490009117514285188) (lf 1827037) (lf 13087522846) (lf 112158642536524)) (node (lf 64325255864341) (lf 135255433986214) (lf 837748703850086416) (lf 87970057486344))))))
set_option maxRecDepth 524288 in
private def p14074 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd4223bc53f08ed139e29f84e686fb15241be44cb8a92132a267c4cf0a5113ee267851c89c7133c271448589fe121223fc4ff08fd132629384c8891f149c24743c78a720f1a235c53908d510a62968428878f143c1e344f98a260f1a1bec4fb06f911de27e837c86a313e41a8400588ee0012236c46d000905061d8814087730eac1dc433b87520cea4a6c3b1129920c61da896c902705944b2452582da20c20b5c16b0a4914460b78510897b081425e441782da105a0c1c169030506060b4818085370a0414d429f85020a7a076c32f01d905f60b4817c82ff05a40bf417b82d205ea0c6c16b0319062e0b5818a831305ac0c4418782d6061a19ec32906790a76140829c837305b40dc41b782da06da185c3b306150c1e1d98306861b0ecc186430f87660c3a0f4c1e9102507be0b781ee83db05bc0f6414f876a053a0a8c3b502a1054e1da815285ff071417f412f876a04ba0aac3b502a926de15482ca876f03fc1b683ab023626dc1db49cd88ae118c2178452840307fc1008902817b0ed405e44f5886e13d24c7c3ab045227322a1c3a712dd142e094895489d7150c28584ea89eb0c8c1d3846301ee13d2272c3ab131d0eee1d583ba89b314dc272449d89b212722a3c549075e151c23449e588ba0ebc131844b08d1278e1ce845d13c304ac132897992f2277e1a4834712ad277622e826303c102a6054801a866f0c8c19b49db814204f24ecc49909a5275e112827693ab03dc09d4473800a13fc23949d3873a04a4253c3b1094d2746130827292930ec413389488917136424544ed8a9213b24e7c37b06e604ea19dc329067525ae194896a939b03fc4dc49cb8212055c08f45098a12142c26a8278939303cc09d4975876225d24e3c54109a5255e1d78956931b0ebc4c649c185ae0e524b9c3ab0736115c4e0449b8936142c2a1495792ae0502124c385070e0922035c97304e9018e03580630035133629f84cc898f152426349c5854a13de2a484f706a1270e1bd899289af136426b44ef8a5613ba02ac055023525561d8826712a927062348999077526fe12b827283c307844a949bd865a0e524ddc055022d255622b89551291269e1b5831f0771263e1ce898e893f134426a85490a16127c28489a70281129e4c780fd0a1a050426c84a693730e741b6898f023226de28284958a6e12524dac44f089a0f724aac955132525d64ba81408a7b14fc29e84649367115c4d449b189a213542a4850b093e14240a08375077526a612f898b132925ce4b98546933b0ebc1ce89a8930f261c24f434186520d02252c4a5133a09d219fc32907520cfa4d7c329067d0cee149833a935b0ca419d49ab8a1614224d4c36d13420eea4b7c12b0275020609480fd12de050203fc07f000e02024d3c3490775269622d846292f30ebc4bc49878a9214024bcc3bb0a02152424f854712f125ee1d7898682630e9c4bd40bd826202f40a749a392962686139899f8a12267628584d49337115c4a58993133314044cbc5490a8d26561d7844b04be11a24c9c3af0896099c234497b84c225ea4c8c37508c5263e1b683ba931b11a44c5c5470a921344139498984c20ec44c3c39b12e225f429e83470a7e140c1dd49858896097c4be498392ba118a2a0c53f0a7913d62a084f506712606281894a92ff118c4ae894a89eb14dc27a440b86460d9c19c840b129525f61d7845712e211a429e853f0a9525ee1d7845712e214f429f84a10a9625e60a0834f08d125764ae853c893314fc24c497784ba253c4bac273093e25ce2a484d092e3115c231496f8276127c2a4849692db04240a8496b87520a4c19e44b380b612cc29c847a87fb113c1fe40b581ba02b2058c0b1001202d24b4c10904d1259620a8089035d20c604981b6903709f4176829089c313fc2704533832a206a155c2ab003514c613e8335051d0ff61fe8364890714ec241446b88d60012297c52f0a76145a262c53909890e461c882fa88eb11d429942a185020a82238c4270877137c2388531087507460b4803703a205ea292c04b031511e623c8524904714e4259481f82d200ec1f981808a3f147c20f44bd82d210b41f88183001607b225ac4b50a7612f20f4c96502d207a40d2881f02fe001c0c3481f83d206941e4816903110bfe0d2816905fe05fc1e4818885ff001c004818b07a206da0f4c81b12ca208c17f881f042a20c44148169040607a24b3c28100760fcc14e4491850200ec1f9829e88eb11d424842ff8426208a17cc2ff07060be24b2c1cb10510b6e16d82fa8a2310b40f744bb82d200ec1f9817e89571484237c53509550f362378511078d07ae25d85390a3d07a611d81e903d6002c1e6818292c7059402081848197152424f40c98192003c0654961807e0fe40c24959876625623ccc08f039202b23cbc7970f320d9220bc417036d117e230845f07b913ce09781550262006a205c503081314fc27943c188160f04204495f8932257629f850292b70b44177434b869e0d2c234430987660aa416b830892b30aa4186495788d22556252850b0a99254e095823489e3137429d84f092a30fdc20a8424825f04340978154929f0ec4094894c82a304cc0a8421d843e095c0f0821c929b09744a4494b87560d9c1cb83ba9293040c0a0494787320c7417743b786da0eda048c08d01220e520b9c16102e5) (ReplayFast.packedGroup 6 0x1eee4c687bb04e512e626784b88f8727d426a47bb89a612644e747b9930e253a3dbc3a70f6d01d61af80748f6f10743da849b08c904f65038a14826b09d44ec813c80c304d403046e7849e1b9a3dac3a5014604f23d9c25d13a51ec626b8274894b027c09e4141894a05023d5c353072915d622d857508c50b06160850489070e6c1dd42d185a2120a3d4c07702410e8e1d18a1c86270c4c4ad44eb88be0e52178c4eb05e1120e189830285570a0c155447d890611f2259c163007e12ca03ac075059507e6481892703f22222150c007015d06e601d82a0812b02540dc47a781720c0a3cec3d703711e5e02180788f2b1e5446d426d87e20734136479591020454404479187e20602157c2af061d15de4ae89a48aeb271c13a432b84c225d41bd898c81db0a0c195836480c3079408380ec80bf15d42bb801a8003017c00080608957070c2554709873a28d235ac3a513b5170607f8a04885307fc4874327864e10a2098c129026116de22b8994827f00cc09f43bf80520efa2cfc45704c225e216fc30d06160abc16f45098266053a283c2d1122913a60d5817e824728a4091426584ca129e2348403869e05021cbc39706220c6c2db43978b820c542da438d89d2141a1c4c281050601cc16342c585020a0c162437f872e28e44fe435d89ca0d6e4cc89e486b30dcc1bd84a685fb167c2d083dc84830d6c3ca402784821ebc01380e514a109363e681bf0fc1090601381f10482081c1268a550f561e943dc87b70f3a1eec1f5819f00560a461fb835882c7058c148429b87a206da136c03702fd09361ae83b504da047a0dec5091295009e12681bd049a009c1c4837f0f221eac3d78241040e111422182fd05f61e943db87bb0536067c1588a2e82cf109c0b3438b806605fa1adc7c103861f821acc403145a05d2126ca5101ce0d741da8a4484830d6c22941bd8f221ebc1ac87b1004e09440de82410f5208443d541bd871a0e2c3d3824d037a080c3d24359804e094411e87a703821ee217ec7b30f220e241ac837f0f6e0b143dc82fd0f6a0adc176870884db056c070812082c3011c0c54027876a1f64127826d037607c41ac835b06ba278c35a81c70396073c3e787c30f2e1f940438413004e06bc25f846f07d605824f1c3b50cf21c9439486b713c61c52523c04b030d1f6652487d9076a295c52386be94af099c12f86b68d6b0ed452b871b04c21ad252bc3b504b2096c35f49518602254252ac3b502b1294e02381868ecb0dac3b24a51876a056a527c39d06d628d2526c7150d6e099439449e1874e116c4f04185807e0612064c0cd0191292e020818494930ed41374a4784ba1ca20c2c3fb03092916090815893fb0d9c4fe4a4388960d9c4b94a41880a13ec25c490f83f6243a255c3eb148212ac20f4a2f87ee0f945178a41804e05ca51fc4e3090124561528315060523fe156830685330ea416b829905ed23f61b58315077120961b581e2903b0e7440ac9a10775065e40e890511fa065c40a481d904a06440ce881c904b20940c98914909f28fc47f884f037e213247fc1c111fd28fe42a890b037a248a51ec48b0a1928ee1f8817c91ff070c47f4a0f941e128251cc95f027904fe0d5817a826f04dc1ba813e946f030c060801a946b28041dd4a33870a0e1c12542df85be006a518c08b018d28be2028a2d89f612c2515c13302a528a61b082c8944f112c4b9440b886e102a19cc39706712896202805b144711fc28d4a2181fe284250fc0ff093d27764ee84cd0a9627924e2c3ad1389287620e846494370fc40c14a1986e60eea506ca0d0771046607f8118942f06d41ee4a1582560e9c09e4a1384ba040c1d88272942303c424f41eb883e07ac0d74a0581e22812507c499027928362a38500930312644c04a0b81e6127a002c4e300092826049801a89eb115c27a4a0792be1392502c2230231280e04781b69403252428049ff9356252a4fec397077127ee20c8095036d27e6096826508ba25e24fbc037030527d64d583ba93e7022c05642a985520c1a4f8c9ab07790196032810b024127be1b1811e93db0e4c17d454980720fbc14f43398a920ce228fc3c70a3d1046208837c93d701c409149e986c204824f3c44b0a7d0a861f982a08a3b042409144d985261472160c4d90581270e01a807a937302dc0aa44ef808601ea251c4ef094526c601a803105f1269e1bd84689293032c4cb89c312910b761ee82dd060d25fe099815492db10bc4d74965854a0c0a4b0c2d90729206e4cc83ba8a93102428183ba8a7f115c23445278a4e0b2229dc2d7060d14e61bc83028a6f09540aa453592ce083a296c47309f114ae1d389a48a5300ec1f981828a4f0d7c229451d85520b121dbc229076d012602483648a270a644d6450f873625fa24fc3ab13710ec61d589b081030ec404044718756127a0fbc1f708e113ce1da84f288170e5c20544ff8756269a27ec3a712e10efe1f4881a8523066c4b041438762050a0f1c3ab077d059e0b381e2830b058c0c241af82ca06ba0d8c16503610a3613e828c851f09f4147417784fa0a420b0c16102ed0c0e1d6830286730c8c19c43bd87560ef2234c3af08d105161d8814488cf0ebc2334305875a0c120bac16102e911b629a846c89bb14ec26e448d8a761232254c53b095113a629584e8885314dc21443518a6e)) (q (ReplayFast.packedGroup 6 0x1fb43f883eb806e02d209fc047113204fc0c781ab034a200447188ab077f0fe415e83e904d329040b1413f808e226451c8037037605ec13688e310f623a40f881bb027e05d601683e902ea10ec27083c502e3146c200413f85620af4004880082470fa401281a302460a3420e84390a5e0f02091c4e10a360f0203dc8b902e222fc1f4807b0562011c44981bb04d20efc46388bb027e05ec01988750ff6048c46181ff0346045431343bf837611ac1f8813f02fe00dc51c42699176063c0b888bf07d201ec1588047112604fc23589f1034a231c46187fb114a0fe44fe887482eb00b4298413f827e00b443a41719172011c44981bb097605c40d288a482e3011c449803b03760fcc0c18213116e080c45d407b808e224c0b881a5114a22e403d88bf007606ec1f9818302ea0a7c19f896682eb081410988b680f7011c44988c300f60f7c45d87fb057a009409f846b02e904fe1038875118e04fc2984171918601ec3fd8047112606ec25d88bf057a00941f4887502e228e441e87a7027e28ec0bac8c710ea1fec45c8125022a07fc31e413f840e231c19a813e82e312ec45f83e9006e09b40bd88c7066a14c445d813f840622dc0fb88b880f7011c44981bb11860f7c019813f09d206ac1f883f3118e22fc0048a39107a080c1df400981c60022023c1bf008e00ac43a40478f9a07c40b8847b037e12bc3fd81c3107a0fac3e781bb02ea12c427d88f3033e01ec1588047080901ee0718031109209a403d800f015909a60d488a501c600c4056808d0116084c10a88b7117a08ec4b4814f04d12126071803100130024056480985c20a320bac175033e230a023c3f507f2011c45247cd8376094c3e7479585c202c20b3c0eb02cd12be0df84af10e902d604580b4895f05c423d819d03f61f34257847f09c2045401581bf038620f41f581bb0f2a291401c880900ba000401e80cd13e62172404c1bf11820afc4614795939e230223dc897037e22e2235c1bb14760fc450d89f7031e007401d8033109220240d28a55118a22044778a3d0f2a22cc0b2808704fa00fc02e847b08d603ac25e88d094ab070443a88bf118622e445282bd0f4e045401f84e309020172424c18f106e212442187ed034a0fa4423883b107e0af41fc803f022a28fa528c481149313ec2024a3994722102522c8ef037e22fa479c8c3037e23ca3e7c7cf11c90efe43a88b711720cd40fb83be901320240e087fa89d300cc2744a3f880e288c02e4a3d91e60af44774a3991ca070445d4a35837602c2517c207143528461168a108283057c0ad810912fd04b60968140860b0a9418b8304943b0e9c50e40d9873a027c06c433781e60cda4e9c26113a50e8e3da837b074528b6222833e89fb0c5c4b24313874a028418944a38252128a24dc49b09f9125e24b8499132e140c2348347077528a608481570a1101b60368120943311144d740d981b20ef2509c33508c5281e0388120921f10bc487459f87c6167a47dca0711f6066c0c94a0782e206840c94975820e047a498c9a109c90d3e130812908ae26341a789749113039406e814e840322241008930940b087c4bb49d5874227524fec02107c20af419a828f13eb1e0c20349f1839604fa4f1c44708a5254e22d895293bf1f0c13a49db868e27d24ecc42f09f914ae29581df085e0832132c45704c91eee225825f0f75269e027818a88eb0e6c1b687c308e90d2e268834b08e2265c1a389a684cb089c4d441e383c6099428042c186d60a9416049cf85ce0ae4146443b866a10ec2984009801e002403e49c781d603ea4e0c0891026130605d8485098126f61f2817488eb089c4df4119844e046202ac36f00a910f60758335084e03ec23a843c89bf03ec26f81769333004400a80c68efb0e941d3877c81b328f406c498787c60af40008a3f051925f601e801f019e016a4bcc3df07f20afc202414586320512494c92f042624a21d8c45704c204a40a08275069e0ec24aec33d088d0206078808092b70e6418e83bc865b0ca4196844692af139428684d704b609d23d3c01f07be0bb42cfc2bd051915de12f854780d616da289c25d020604a40a04441868e25f2023c0470352062a138c21f04e1078e096845d13be078a0a2c39b0779050e0a28501028510662208512812b106404a44a38736167a216c2d908350dc61cd857709050d16216844684cb04b44cb80cb08ba09920a1c0b90632151c0f1837506e20d140a184a30f4d1ec63d8850c8a73252429c4927806a0a7c1f78452923f0c7c412454786320ef40a285008763151c268434b84c2134426a83b1132e26ac50c834a8f57115c29dc21f135114e628083bc8a4f115c23244f9885e25c20f6c32f065a07b2230c36d044e284a1acc0510a4d0abe16b82ae80a7014c23040fd86da03f4133844b146a0d641ba8956876f27c42a6405980b20eda230c22902350ece218843509f10d3623083b2828b13b406580b9028a050c1a6853887670ecc16b87ab0a75244638381790dd9243e1cd89709067019c09044df891e137a3f2c05102410c2e16b830a85330ca41d982d711fe0a621ffc3b313810ab615683fe8f07137428b477b876623fc3f244eb8ef625ac3c14299853213aa3f2c3dd08be26f23ecc2ad06190b0618a82c111f9064e41989110326247a3e7c1bf11751f3601183eb02e9) (q (ReplayFast.packedGroup 6 0x90c07f822714161612121c28107520cf20f1c59b03c6090c2ca42598ae60db41c4855a8487087412182650b49090e10e81b1047e05841c4883104aa1694513845713520dac112858a83c70a040ab81b1050a166c0f185710ac2090c281849905f20bdc04c83a9026e03cc2d941e38502166c0f182f8848713940fb41e382ae06c404c823f03c615ec132857c847f15940fb8567046714044cb85b683c713942818499026e03cc07881e3046628b413285c2846709942d341e381e2078c2d4422f873a272210ec3d907b60f541e782fc8423095c09a41ff874e150c24e8545134902ae05582f882ff05fc2ca41e3850203cc0bd85c483a30c54162857283830edc4f241b1836215e41d385c683630e6c0e8417f82fe095c2e485470b8d01ae03589e482c3055c0b0417f8b3607040bf81ff0b0e166c0e0817f03fe172c12c859b038205fc0ff81b103c507fe0ff8203820604b20ffc2570f620e6c47e81450b060e242a9412d84b204b20fbc8fd03ed05fe0bf855e83ef0b142b141c182fe166c0e0855f03ee143426b825704e907de4a5839b11fa0a040a281f70ab20e242df41f7821226142178341023e055c2f841c18b9627942a689ab038207461ce857a83830ef40d8c59b062a0b142dd417f8ada05fc2e589570b8d05fe13284750b9105f612f8a2682f711141a041778f9e22620bac12713710026207800882e30714274416781160a84518416389060d1c29f4161821227aa09fc9ff0a99044e1c982f6811302244ad40f98142256c4af813681d70dbc4dd40db87422722058c3a5014204a4507894c81230d7c22682dc8113257c35a4081870a106a03fc207147501ee263821c80a70db407f805280bb0ea414c4047874e020200ec2eb09550016023807b0382007441c88990376227c00280cd01c603743fb885901b600f420988a301120c0426081b0800b011c03d81c1003a20e4002889d007211ec44c87a50f4606ec05880ad05ea02441288243047e2254108889a803b001403d805d003a23ac0dd81c1108623b401b8a2f11e2235443e81ff00fe07440bf82030792232c075880302c2084c45640eb834603aa03fc8ed031e06ac0d2880300fe22b200ec05d00f6011c00e40eb857e0f0428a84c502ce036e1188250803b00ec0dd83f30306080c25d81a5003a235c4668213115d00760dd84bb034a0fcc01d81830406007446788d9042622c200ec1bb097606941f984e90076060c10181f1031e28bc0e0801d0a6221cc45a88a711520afc1e08115004203ac28a85170a32131424684c90422059c07d80f9045e08cc1998134803b063c03f87ff003a1ff203fc07f12f1017600281bb11be234c1f984bb09d2063c0d2880111c622ac01f88e1057e25e428d847f10f60454010805c815f0fdc134407f8a2a208c0b1400987f60c0405d8425099e121a002c005008e22840048005027e01ec0e08847037600dc51788f511b2009443f811503fe01fc467820304a501fe19a83e901d610f420e84de8013001409f807b0382002440381bb0066211c46c8a2f13e2038c47a820310fe02bc4674009808e2284002c005057a0ac403d81c1008e002443887f5106e06ac01980e300fd007610985308013011c0048005056e227a004c00505660aec15b82bd027e0a1c03d81c1037600242358171066a05c44f887ed024a1ffc3c6878b003a07fc0ba811302ee17c406d84530912112427b4177935a0ea40584175868218fa0b8c9f11015002600282bd056204fc03d81c10376081c0b8880b0012212a0b8c005057a0ac403d81c1037605c43ff883f001306ac019800882e304fc1018005056e0af4158807b0382211401b801d015e1ff40d5807f80fa01fc091c10b023d02be19a802d07d206ec0fb879502ed00760718804800b007409f807b02e207040dd8005024605ec4f8817d000e1fb41e4818b015e20ea091c1f1040e20dc0ba884a800b0fa4143827d02ca074413681f10406077407180dd024a0b9c166812301121ffc46b88791192009401e800483bb06ec0ee4005939e03ac00241238246220c4058115034618aa091c1750fea21dc213812285cf218c0ba885682e301ec0e08047037620e41df83c511460b9c1f4817105190f1601287f701c602c20b8c3f709c205c21dfc2e100f6011c0dd801d038220e41df8859078a033407187f7004a00f42cf84e30902016c0d18896878b06ec00e81dc877f03740ee40af83360efa00ec3e900f6070402381bb031e02bc00e80250a620fe41f588390fee038c4f983c510b10fae29883f9031e0fa40e081ab08720f165208962815f02bc1fc83c5027e01ec0e08047037614c41f581a5115220ec01b8a2f116a048c0ff887287d7011c03d81c1015e0fac1fc8531007a063c1f4847b080e273c44f440789c6120402e811510e10fae1fb88a307f206ec0d2883b07d6216a057c52f095e063c1f4807b038206ec31381a51076216c20380370116037428b80af09ba2022313c047031e0fa417389f505190b9e173889e8a5f063c29783e900f6070402381bb12c6189c28b851b09ba11fc14682e10a6200f402d80cd0c7a069405888388c7b02c441d4627831e0fa420345318a621fe40d287f68a6306a40d588908a5f0fa452044af831e0efc03d81c1008e06ec21c81ab1072216421dc03101c627ca21cc1bb0fee) (ReplayFast.packedGroup 6 0x1d0c1b384830a1a135c0a1437f80c2168c0a2810900da28dc18540d98e821d0c1b384830a1a135c06c814382861bb206cc3670906143426b8503093204242fa8737063203640eb870686970f041a58a288003288c000434b82ae0d2a1a8c45706fd026604c82f8854f11b41e68105054e0d42116c22d14410f061e083cf0c7216dc2a689ab129618da1e7c0ff04ca089c505873e878b089c112863086af252c28684d706ad0f0631d80f3044e03fc24f8740877f0d9c4ef43b986ca0ff44d343b78a261afa1d6c25b0e2d0e8e1a38710872f0d1c3a8439386421c4a1c4c2250d650dfe11289a886ef0d6c4a5436f84b6277a1b4c3a1086e110427a435784be09d21a3c0f7068d0d2e06f851c8693099430c4347843e1eea0bec6210c4a05f4311433d84be290a19cc94b0a06150427383a1067203e4189837b14250b9e26682e686730c74050837e866f260c24142e78a820b9a199c225043e1bba0ffc0f7086e07fa193c22512ed0c8607b840a861f095c17342fd940a1902173c52b12a508460958210846b1b6c11a878485bb15344d5895a84df09bc2a542c58a8212641d1423782561ed211ac50b0f0d04d604f8134825b0f9c11b8235082604b44e3426d80ee09b2160c25b04d10abe02182ae854304ac252416382c61a02100c4230401058e1508723073a058c39e873b04be112c4c28973085e0dac229872f06be01dc16541638e7a1bac12f822504e6134426a89971356058c39d42bb8dbe1b143d586dc854318d415086808153029c05442b386c6114a150c4e50a1a135c150872284ef097c11382768543089c13c427786da0a8413b83730f8501ee10f8257103a26fc1a4834700f613420f0c45b03c10a864ca822713150a660d088208523065440b428b88ae264c29e854a8513087c1118628800f001c00780b2850b00fc1fc8a2485070a14141830f001909f616b88fe8217042c419420187ce147a093c1270d51078612b81e1040209c2137c4cd12a5080e4aa8700824f040c093812912aa1bcc094895504061bda096c41f08f2124a093c66d025a19ba06cc39d094a09d406c812704dd09ee22c841108c909be05b853684db0484092810902b509a613a84d109aa265c4d58162840b08143c8426787d200a414642598126031a0b9c3e5034205ca11fc19b047d090e174872a847f007c259400b801601f2119c39d09fd08761b6822704ae207210cc3a708aa0e142a0896d08c5084e02583fd0315080626584d083db100c29f41cb88ba096c0d7c273131a276c26a407f80fe06bc3f541858dda099c354411585da1f6a03fc2e9030900860f687bd039607b43de8021022a01fc3e5411583da1ef401081a50f8a1f2410984bd0f8d00863eb87c904021e3c3cf802103da1ef41948357022a048410c818f034a1f143e9803f07f20f844fe87d109220ac451f421984021e3c08a81ed0f7a0ca425d87d1066a18b40d187d2840307b43de81cb03da1ef41aa84e903fb0fc422941cb83961f2a0fbc3e5032a0fe420241ed8f921e7c01581ed0faa1f4c1f2819f052107b60f881f303da1f1a0f1c28d09e20c820e8c3fb149612e421241b1860202ee52584b7090a02ea0a6c14d04dd06be17687e6830b0bac3f4417f840210a444281fd111d05ae20a8185096a06ba0a2c00d050a0a0c1834143844a09e20a0c261069504e60128986802f0d9c00b411986d20cda07ec39d0ef903b61d48418818b05ac1e88524817304a4252405f920a066c47b405586be0b2a00cc3a1013a03d409c401781e60ce2009c141145500362ce85a503a2003400980170b32166c225805506220e641d6805f06da03fc1dc8a0d0a020ddc27b82a50031017e02f836b06220e641dc850109da141c05b8a290abd017e2af83890b2d015612f859480330b142cb40178afe169400682c5072e005c2da83990a71005e162839714022092009c59b0aaa004c2d283190afe050c13085948027003410e85950b3605fc2aa801907360c641de85010a0a12544cb82810506004c11f836d002e03fc1138055023616fc02882c8802f0c641cd82330779004e09983b5021203b42248109002e004c063815504aa14fc2d24019873616ac0a285030932139c2a0856f0502028418986b5026e0dec231842f066a0d042d6400d81fa155407e800d0032056c2cd801900be004c07e8017018a0f540c680b910b503ae16285be817315fc18c885f042a050a02fc0b90afd00660e880fd0b36005c00981090032031c28440198b42169418c81b1077a140c2a08501132e0ed408480ed08920a0422b846904aa050405b82c5003226542d983a9121e26b200cc31906ce0c8c22b81b1077a14044cb84670846108423484ed0a0a0eb413d89950aa216c4152891509ee0b5410c8101020a00643f282c080330a2414584730a5a0ecc193400d8abe0b142cd824306da0c640d883b90a0a125428083ad001a006400b801301fe03ac02f857306460a9427b844b0af903ae07f836d01d603cc2dc81e300a903ae07f80eb023216c20f1c2270b6505160a285ae81fb03f40e8c17f0b1903f62cd81b103c603f40e8857d04ce112c2bd8457141a0dac12c40fd83c606c42cd82690b961c244a480fd06d614040fb83890b7509a60f1812912aa16920f1c1e30b121604225825f04d20e242c1836b12e6161a134c5690aba)))) (q (q (ReplayFast.packedGroup 6 0x58c04e865481e31ae411285e101e2095a03ac44513de114a023c0fd00d601d40238127026206bc0c24131835e04d2093c0fd00ea04c40934185830a128c10e418586660d3c39f413188a610bc098821c826b1d04389813512ee08ac0c2412780d601d407e8047024e25dc1ce894f043e032c28080eb07760dac3a741af86c6281a09ac39d025211c418a4127940a1d4a07ec06b00ea03f403581db0d7e0a5c35e839d0422115c10f81ae81fb1b1c37087ab0dc5011e07e8047024e128c4e98a050c85049e2308a050c89011e12e81e105fa011c0f840fd844a03f413687ab069103f6312822d0d9501d609a844500d601d4516817b01fa08d40ff80eb12ce083c1018127064e1c0c52786f8824f128c4a783270942049c37e82c50dcd080e07582030dca0e2436a825f06d62052159c41d01461edc50e837905e1080e35f85b708960d4412f854d12e61abc4d5836b077a1ab41888073136e1ac20ffc23503fe1cfc0948327040508d61598a0683ff0c3c3714075826a01ac11a81ff05a601d417187b3064e18ba171c4a3078a25da03ac07506ad0b4e15287b30cb6293c32642a589461ee41a541ff83fe1b94136c2770c4507fe0ed829704da089c0ff429784be1afa0bec61b06d605f2136c9311366189212bca2d0db108d603582250397072c0948977044e255432c42258c420a94371421d940a1c42108c6cb06a21aaa0f8c50b0ea5078650287508397027432b413581b201ac097c163046903ae03989e905950276113897680f72664097406b81d6027411280d9067a078409a806b026a01ec10e4135867a072c2228211021205ec51682570269072e19e844503e204240bd8a2d0396095e0eb87a904a214d2035c25f0aee01ac12f839d0e8a087c138821909aa1d7c4b589ab09fe1d7203dc2570bfe01ec2fc425784be289c1a887ab06d6179413685f6843b09dc2e789dd0ba104d612f8577026a27943af86f112b6267c4eb41cb84be0e7410e85ff039617b210ec39d075e115c51385b706a2125c1a1854b0bce17a450a812b03820b8c23b421184be09dc2bb806b0c9107c613b85770ba507861bf809c81d7027411280d9067a03ac1bf412d92b6028428182870a8227641a040eb826615dc075812d04be0e7419487110a76087c1388455043213544d584ff077a0c6439983a907fe25ac3bc412d82f628b4143812c826b15342a789ab09ae256c4eb86fa825b028439940eb8aee17ca04ec22501d60a5c3a081e1021217d406c809d0e3601ec389409d82220e740f8817b145a0a1c05087810ec2116c0958257026a1c2c10e830509a2134c1088575099612642a0809d12de04b4232421d82f21ea417387770a0608ca050c0a112b60224281837909ce251a0f0c22501d60a5c3a082d303c203c4516821c85a7183430084750ba90a8e516877e852f036416942199342256a075c0d9044a1cf407587410bea0c7405083a512b6140c24c84e70a821ad41bc837b05de0a1c1a0842f08c61d0a078c0a1074a256c07c85030932139c2a086b506f20dec4a38287068210bc22284630eaa03c432d40eb8e6a1cf43a0830302120a5c09983b5061202dc10c831f063203ac39b805d09b216f210cc3a901da0ca43a181450b460174167873706ca0a8c10c43098e7a28b41d480ed073a04cc0098255062a13544d584ff077a0c6427582d706120d342de85bf0ef50c56138871286071cd45168368852f0e741948133076a183430385570ab20a5c07683a900ba042451682cf0c120d942fd82a3043e0d1c05b8219062a0c0a10cc39d077a140410c8502868f04cc2ac855700ba1824009825504e613544d588fd060725ac30242cf889e26d422f8960843313b41818329059e08641ca42978c16181c2ea80ff142228b42fd4279852e0d02112c279068e0dba0e5c22503950dbe4e585770c710d5e2228452868f09e413b834685671114159434784f2099439f431b84be089c132899d0f09016618d805884f30d1c13c421d8efe1d8410e865284f3272c3a087350c761d0c2728503058a1c1c0eb84e50a1a135c1e28278852b0a541a0434781b20dbc16941e183c20e4c1ab80f1068d0e4e325807b0c8907863b1878903c21d4a1b7c9cb145a1d041b4c3690c7603c438943698c760d5e1138a1e86970e7427283bb06d6193a1a3c21d0e8d0cf60b1873885a7058c3c342d18fca035a06cc2d301b20f04168826107420ec41df873e85a30c3c4a58501132e097c4d182d1085e25ec35e42d18b6e0e2415982d0861f15dc370430593ae1bf2169c0d9076d0b46503815b023d0a9613286e083ff089430b41438386210206cc0d9028607fc152874312960b44281812b0932275438842d1868e1d12152c367090614044cb85b7072507fe39f81ff075a0da438741ff8ea607fc3b1414381b20e840a182a506ce0cf41b78718854b0dfc0a1416187020bea0a1c0d90e821d0c1b383c10742120c28684d70286120c281854109321404265818f02c217d438d82a112220c3a06cc0d906960a9419e83a2854b0e5c3d5870e84030c5c1528965060a0b44169820086971d041c9874281b30d2c1e080d906ae0dfe2bb873e81b303643a083cd00c2042403683a106fe25fc06180c10b460ce60a2801a81b303643a087430bea1cd419c873686ff0d9c12a89de81b303643a0837f079b) (q (ReplayFast.packedGroup 6 0x14c0eb86e8802f01d405180bf002e011c2728505092a03fc22281d706da00142c887290e4e1ba45168a2704521c7c12a811b00b226bc028871d049228cc13c81e50366027200bc0ab09ca141424a8503081214041b683ab008e1c8c00b842f01ad02ae023877101e6263c0ea86f68147011c05f8715008e028c055835d0ee902ae27285030a821404002839d008e116c09e8465145a1c7c1d582eb05ca1f740ff40a3808e036a03ac0f1008e1c1405f80a3008e1c9c22284e50a06011c16281450b2201d438f40a382c602fc07980470e0a13942818499026e028c38f84e50a06102424c80aa81e3011c38280bf0e2a139428184990a02265c0238237045e28b416f40d7808e1c8c07f844b01e603c40858117050e0d6438e409f8a1a122c2818499013e05040ba80d683ff0e9c17740a5819e02920e0c047044d061e002820a830b0014107416f800a094a0abc005041105460cd828482830e9c2524131948e061c087897e825f09840c2410b864603cc07884f7056a045a076c39d013103ae130814080f704ac1ce809901120d9c17e4005800a0a6c03d40999036279203dc0050e4d01d61948133076a0ea407682cf08a5001612e8075000a0a7203ac729000b01d41278005001b1c140238672800b001404c80050736142c4cd828b0d221074516868e800b0014151800c80eb001403a807b008e197c04cc26104d1003635b8005800a0a7439480058aee001422b839b00f6093c382817b050e0c0c1598678800b0034002807b02c619e4024894b0a1a122c22b8367060a10bc04c8255047625cc1068449040d0266084824f0e0a004c05b812e80f701d438a4005801a01d40af807b02c6093c382839b1296140c2a08527000a08f40a88363139901ee323875b0d1617f407984e501f2140c3ab849908120262006c07b0212055c28e89750b22003203dc67900ea01ec0b1824f0e0a252c28182c50e3e252c2818409093218cc055c0f3013303c409b8287013101ee1cd86470eb6094407984e50a0612642048541026e03c429382ed050e02ac3ab407580ea0a74394807585820e6c03a807b13f2198203dc31300ea08c41cd89cb0bb207fc0e08a27063e0c741b3868d0d1e25ac348407580f6278418980eb02b601d41bb82ba81d70c4c03d89e104622934513836b01d60aaa03dc3130212272c098837702c628641ab817b088a05bc13c829502160e0c1c28281136a0244118826b00f60c2420d4131862a28b40bd896702610c561bb816286270c4c14e872906270b04319836d06b6120a0c2c275028313440a080cb132e0dd41b984a6817b1dd402386a680c70614342400d817a0034031431186ce1d92187c453085e0dc2184c16d141213ca182c39b066d0c0e516871e82df05bc0b4820c845f08bc0b140db81b619e2117c12b045d0bf63b78a2d0ed1036e09584e50a06126406d872284ff09fc19282ee85e30d0419f828706261d5a177c45b02560df2113c227043e183a173c0470bdd0b8e36980470cd10b7e4f2876a840f081c22942dd8f561852169c0470ced0b4614e872885771b3c023866485571b340238662815302a417c42a5808e19f2151c0470cb90a7602386868537011c3424299808e19aa146c0470cf501661cc805883eb07d4146429783f624aa146c93b10520af449a4283808e1db20acc15911c906de0dd81b684e307344fb40498bde011c2eb4045808a0122070c0e111c902b60dd80ac82270e1c089426f9002210406a88e084db0e141c84267870e27b20aac10902a9054e0af815284bb1c940238682832b056c0bb418387e600ec0c081d70305064612e8195125a06444844265921a06fc49241f583ea24dc15f882683eb0adc15c882a83e707cc48081f5110907ce0f981fb110d06560ca825c84b3096449e419d833a242440881a312050676132819d033e20aa132c299125906560cc8195120506260c38189001e0a6a131c865037e21a212ec91b11f2067c489425b927a241c0e1885084b324840df890684af04741b2424b881e01aa11ac7e30fb60cd43d0402f87da00bc146878303ed08b6158829c84570afc05742258392280a10ec0e300621e62052c01f010a25f423e80a48433012c12c421194a225f2101c44b065507fe33c867704b61a1a0f8c9e504c609ba098c9e504c604c20f0c00511c9050e4728143113102e624d80b883a3011c39041cb8a161c9a094c45f025106be0238722830b011c393417d808e1c320b9c0470e4904d60238728817f011c319400d801a02fc141413185ce152a097c09f05a104a650b824a824f051416f40a7814e0b6a08cc02302e503f6176826681e30e8408c400980820022057c19b015d0246227809081b3014447d40b9874e02e204ec2ab059501ae18081d0808f011c03580d9013a144c35d82bb01e20e7407e86c90dca087c12f82710432135436b896b135613fc36a40fd81fa1eac35f40fd8d96097c096897b144e1b0c217836b06761b02078c5e10bbe1eac2ee409d80d6011c0ad80d9013a01d409740b185ba16da04ec09d016203f422281cb073a128c4e985390ba60b4c18e833b0ca102c604e82250162111413680b104ca08940be85cd067604b430e40b18636187a04ec0f101fa049c04e860d016228b43c0409d888a04a4152833b013a17540448652824f182c05882a281fb) (ReplayFast.packedGroup 6 0xafc0d083e5017210140888000814b0044038890b017a20b401180c1127a0b8406680cb10aa01840ed8941057e06841f28151025a247402380c5014a21b2065c011017a20b4038890b127a076c06e8943061621b44a0830103421bfc0098670817b004404ec0e711c901c60608011013a0b840668071105a076c0788939017225040888133027101c604e80bd00e202e205ec01101c2043205cc01102b1026600888e280b300440f04017888a10bc00b8059013202f41718695025e1a8a04cc11b0132199c352826108ae032a04cc0b906ce026205cc30508ae1a1a02cc0470bde0cf439380590da202e43b9405992960d9c28183050932016200bc0170d0a005c222842f022e046e34986970d22115c2874117802e111421781170d0e0e6c4c241178d3e1a941cf8984822b00440a14113802204f2081c01102ed03b60088a3880bf04540cb805f0522203a02fc1a100bd0086018808b0041036607181dc816f0614008813a81370f7c1154011816e02fc06c81130022026a06cc0b701b203b408180110182057441f88dd11b2236c45c88d7081e0f7c175808703d5040e0088129002e19e408b811b020504a600b81290d2504560cb819f022900460958017002104ae008805d808e04aa008c67900ba197412e89cb002219e408981450092058c26a89ab12b6247c0b2869b12d61a620b2c7ab0d09058e139825f0d0d051633c821f0225004633c81130d02087c0de400f801e00443ce81ee828309944a140818706020209fc15b028504f60af8142825b04b437a41158332068c40640fd80da01fe0f981f88043010c19c400586a60b2c00283f301ee001419481b9071e0e0400682fa800b00141a982c6800b01fc1f880f7027e01fc1f8800505621f6c3ef800d02e20fa43c9802105da03f420984e10a46107a03fc07f027a0d4c00682c901c628d203fc13f027a001419481410e62045403f879a822b04543c94141827e001411a413f86a60b2401981ab03020d540fe413d871e0e0417b413b82fe01b209bc92f0332247209ac26310d904ce4a0882d034624ba098c0cd146902a603d80a882170094085412780421f7c0df87be801725640058126825b004c337412b8e52072c35b412982261a8c3d586a482070b740894029856e00a41f182e903c5032e13a84d109a6032c4cb8541132207b202ec113043e040c02e829c8207044c10f8103008e080c352405387de249c196805282270014036410f838218441118688813b03040ed80f1013a043c0898888821f076c086c0f105f102760ed80f102d2043c086809c823709dc34341178d4e09dc309410b87c60af40a8410583760e2a080c1bb0311001e0dd800681ff06ec21d40c58376031207cc1bb02cd02d60dd80b481ef06ec27440f5837614a2079c1bb13f503c60dd84ba81df06ec20b400d839a0032076c1cf001903ae0e2800c81b7072400640d9838e0032061c179001903060ec800c817f075c00640b3837602ca05bc1bb02dd02ae0ea800c8153114c051c145136902860a284f2813f05141ee409d828a02a204dc221051102663508989057502460e684ba811325744d6407b8b22011c2b54075828a05b4504406d82fa19d2030c1d3109e003202ec0eb13a1014e161836480a30a0c34e402d85321ba200dc0d9032614cc0f4401987a6113c4f14017802605ca005c0110015004e0238591008e1ca405f8017008e01d40098019035e1c9c0998047028a0174096871e802701d405f8017008e00643938047073a1c8c066845703a20c641de870d0b1e164c2808503089613b44cb84990a82279c233846508c60954211842107ce10cc00983c7016e136c00d871d12d61c7c05080f9005a0a3a00dc91504020de40a04019866201ea00bc0bf002e272c09a8017021200641ab844502f6286451680d7052a1ea40c2828109760e0c1c289b50122006c0da841a8037014c02387570eb2256c1c682f0803301d4023872708ae04cc00b8061000a042402381450e460d9c4a5813f0896289c2338255002602dc00c87210186030400d806d024204c40288033013e055c0c2870503ce110c094844f0559006602387231296140c2a0839d0846108427c8319008e1c8c4a585030a8212642808367144e112c2c9858f073a00644b880470e46164c2c78005086a10c41e38515080224ea00cc4ed04aa0c8c02389c509fa0414080821704360de416a8019028211cc38283b303ae04c448b407b808e1c8c38683210e4d01d6023871500a701ec03a80bf00a604ac0448099008e25ac4ee876a8133011c4b5874a80f701d405f8053025625ac222818703be0224023876b03e21da203ac09d017e011c03a807b0ee901d6095839d0756116c044807502c603bc07a832306ce252c1b8830f0a02140c282842f086a10c422484cb04fe12642a0818705422854232827b03be026c20f82390a420594153405380a6036c05582e701460dac1198501132e011c1ce80990256022416f833f085e0dc44ee87748147011c051874881b702ac06bc44502f628b44b38184817f011c02985ee8157011c3948047062203b2051c9dd0ecd026604c874c813b04ac023807502c603dc3864075873a04ec4c0816280a7272c00bc017017e13941b6805280b30dec0a040538a0a12542e0401782fa005c05f807509ca141424a80470092))) (q (ReplayFast.packedGroup 6 0xc00b8060800700c401581dd031e012400080f3002e03a401b81c3006a000a01bc08501aa01d200bc18f034a005a01ac049002e02d402782bf006a03f41548218806b034c06a80368063002c51a802b83b600b40ed80f1019d005e06c80490022000400b81dd001606b44b389b705620b2c1b08121006200fc07c8035007a034c015403f8092057c06540318096016c04e803107be02ba01ec04901a6011c04d803c806b00fc048804b049600d201cc0e501c6030402c8011011e00e400580b280ab00a405282b70131014e16580fc80330a9438f4017817e00b2005c00b003200e40468053002e03c2029c00b0032023401c80ad0032038c0ed80cf00590066133800a802f076c056400b80aa076c00c83f301ea002c00b80a908a60b641af82fb0752124407b82ca8033015400580bd00c2076c05b80f307de0bec08980e10752042400b84510032014c032818d0359015600580f1005a01840ee80150202017a00ac0e70229002e17a800b002a029c02a80f101ca03bc081405583b6005600a80f507e603dc00b80f508a6015406b8490802b002c01c879900d202b405b8015011603ec0868021088a091c2884069801602dc21583ef002e111a005c03900d60d4c1978329000a036c005816d011e02dc0ee83390a9201a4165400b801601aa002c329000a1242005c0e5001501ae17982f5072a01ac01380f5007202e43cc80ba80e701cc07e401180220b3407e407780ee03f2088c2d7055203f2086c15502a5042e169871481fb0a3438e40d983b600b2035c0e500d5031606280d106020362008c01103e903ee008819481d3004412d40e1802204fa06ec0110321036e008812681b300440a040d180220962067c0110339032e008826e80ff004403f40c5802204d205ec011048102ee008824c817300443e040b58022214a052c01111bd0276008893e8123004441740878022239a042c01110990186008806080eb004440840718022222a035c0110f5d016e0088918809f0044428404b802220a2023c01110cd010600888aa807f004440c403d802221aa01bc011106900d600887f2806700444304031802224ea015c01110dd00a600888e0804700440bf402182ae004407e401f8022226200ec01111a5002e00887ac800f00444838011052d000e008882f10521fbc207801c800300444a180010042002c00181a503b9000e008891d002200a400f882d127a008c4a082bf005621b403580070786000c0a8402b802224f400f882d12820afc014802b047e2152015c01100160084014801f105a25040858939007602d2014c011003e20b4005893d00420354069885510da00dc05a401f80160084000802a8017004449e802100021f7c3f0803110aa002c00f80d5105a23940d58033029a1e5c4978933023a084c10a891c803f0044010801f105a008c00081ab0bc5007e008801f123a004401080eb0052248a00fc023004200040d285e2801700440188855127a008c010800110da021418080d1003e2474005882d007a27040758922801705a401981a7001500c60068020805706ac0ee40298022008c010800d02d6021c42a4023802200840c78029004a2154011886d007e034449e4029802200840c7802310da00a4416804110a900a600081dd0019009606c800c8047063c5238011026e2502010c011121624bc010819f128100860088021121622340158025004620b44978029008624f4000894107ca0fdc4de806d095a12c40c2848f09f6101415882b7127200d41f7829f138601d4198811101d203ea010c01112162234015807b004a008c416892f005224f4000806100620084074894107ca0fdc4de806d095a12c40c2848f09f6101415882b709de24e408883ef053e0cc407d4029802200a448540238022242c011893d12820f941fb81a1057e101428b84a9137a00a44974025802224f4008804710da009406d89231026130c26789511281011e0088047105a009443680d9031e06a449e891d00d6103420a804a808f0044012886d121600040278a35002221b4000893d0616034c1808603008e176a027c01101b6248c40984bf08de04644a040258022242c01280608083033c01fc001009100a60fd888c804b00440b6886d10aa0214000893d01a20c04012882d128200a449c8035125e067c003891d0352002e00585ea804b0044436893d10aa25041f283f703420afc108401f808202ea003c041036100060088001017a20b40038939127a0ae4166801f01ba090c42a401f802200940ed803f1286062c00380bd059a20b449c893d057221b43ec801e80970894491403f802202f44168007127224f415c8025009621b402782cd12860c3400fc3010e59001e00880bd105a00940ed8001019a007c4a080c101220374485886d127a008c0d083e5007a0afc02d848109f610141fa80070315007e0088941002200940ed801f10da030407880c500c1007e00880bd105a24f415f8855003e076c066803d018203c448581a107ca016c4a1848107ee2922012c011123a009404e882c804b0044012819b1281009600881db004a00fc4a082bf1279009600880250046007c49c890b0122215201fc011007e076c066805b090213ec4a0810b03ee054449c890b07c200ec4a282051251000600880a5017a20b4038890b127a03344a1894107ee) (q (ReplayFast.packedGroup 5 0x99c088801500a6001c0a7801102a90056001800b017e001417c835f06a600cc1dc801a8023000c005800500c2014c01080b70026114400a816104ad0036000800d0616097418c8016801b0004006806702210036001800b000a0184049800100a2001c02d804d00a5002e00180bf005a00340058a53019d002e00180bf005a003406e4003800201240058003002206ac0d4800105c2013c02080a5003e01540178098800700040058049002201dc17c800b00060152007c231001d00561188094802709140854005800a0be2004c44500bd001e049804300b5001600280070012001440f8007009e00f2004c0130039001e00a8005103e001c03b845306be014a003c005001200541f9803b006e0ea401f83d7000d0056002800900760fcc00a8037075210fc0034015800a207c03b8024800f003400382fb05b20052004c005103e0fcc01d822d00ee002403481208013001440f83f3007608b403b8124800b03ac00281b907e628642228081015100160008009009e03ac0618009001a009c065803b07e600140b4805d008a09b421680a2801300340b4803b005601b40118031008e0fcc0618027000a00d40848065023e028c00482d904da0e5201ac06d0046011c02c802b05b600d2036c1250242042402c800080570fcc01d83a9006e0094075838505ea0ea400083f3007600dc1c38383004e00140b48033085a01b4051809706ca041c015406d885a028c18383650212032201ac975007605a4091833880470fcc01d8a2d006d004e009810e800f01b41e983c9006a001c138802307a60f241d48088800f060c000827d00da001c0c1806d07a60f24011c447004500d6000827d00da0f2417c818300fe001c1a28022800f00d40288006805301640144051862e0142037c04f005101ae0098678807f0fcc054402b805600fa034c361023a014a01fc0310671004e009825c804b27a40294003807e04c40348049009e000c01280ff00ee034418580c500a30c7c0284069843a000a033c31f04b901960228365007200ca02fc3ef006d00e6066803880bb033403c405b819a031a02cc0cd02b5013e066815e809303340ee404780e6012201fc0e5009100f6055804880030004024401380260172012c1ab004900e6158807c806f0ac414f4035852603f2019c2c301f900c603380fc805701bc07e401580f6027a003c00700e100260a3814902960282000c0c1007200ac000801101ce03b2000c0c103b6033400a82ff0006000407380df020a0f2c0db8083010e00a40208009006500560608039002900ae060803903b603c400ac0150005005e0e8867e80070044018802b03ba) (ReplayFast.packedGroup 2 0x1ac12e800300c6000400c80b105a1000e0068003017e0004016802900de004402b804b136200e415780030016001403080bf04ce0be40008007136200e40aa8021016e004c004800e802300040068029000601bc08483b5001602fc016800500c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14074 : (runProg 6 (evenMask 217) (s14074,get4 s14074 0) p14074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h64 h74 h78 h87 h88 h92 h96 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have good : Claims4 f s14074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6770 u16 16) u30 30),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1327,(R (R Z2649 u56 56) u60 60),(R Z4858 u127 127)⟩,⟨⟨Z193,(R (R (R Z7184 u16 16) u74 74) u118 118),Z193,Z193⟩,(R u113 (R u65 Z1714 65) 113),Z3359,(R (R (R Z5109 u23 23) u78 78) u87 87)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z7435 u30 30),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,Z2006,Z3758,(R (R Z5411 u112 112) u127 127)⟩,⟨Z933,(R u109 Z2314 109),(R Z4216 u96 96),(R (R Z5837 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6839 u30 30) u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z1415 27),Z2801,(R Z4932 u112 112)⟩,⟨⟨Z262,(R (R Z7302 u16 16) u116 116),Z262,Z262⟩,Z1782,Z3462,(R (R Z5182 u78 78) u127 127)⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R (R Z7599 u30 30) u104 104),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,(R Z2072 u56 56),Z3813,(R (R (R Z5544 u23 23) u87 87) u96 96)⟩,⟨Z1005,(R u45 Z2336 45),(R (R (R Z4416 u23 23) u87 87) u126 126),(R (R Z6198 u30 30) u74 74)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6923 u16 16) u30 30),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1497,(R u124 Z2986 124),(R Z4986 u112 112)⟩,⟨⟨Z341,(R (R Z7326 u16 16) u104 104),Z341,Z341⟩,Z1859,Z3524,Z5238⟩,⟨⟨(R Z747 u16 16),(R (R (R Z7787 u30 30) u116 116) u118 118),(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z2205 u74 74) u108 108),Z3876,(R (R (R (R Z5580 u23 23) u87 87) u112 112) u127 127)⟩,⟨Z1105,(R u49 Z2490 49),Z4624,(R Z6316 u30 30)⟩⟩,⟨⟨⟨Z167,(R (R Z7059 u16 16) u30 30),Z167,Z167⟩,Z1582,(R u109 Z3151 109),(R (R Z5063 u78 78) u96 96)⟩,⟨⟨Z390,(R (R (R Z7364 u16 16) u30 30) u104 104),Z390,Z390⟩,Z1943,Z3639,(R (R Z5305 u112 112) u126 126)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u107 Z2239 107),(R Z4084 u96 96),(R Z5731 u127 127)⟩,⟨(R u27 Z1255 27),(R u49 Z2524 49),(R Z4783 u127 127),(R (R Z6588 u30 30) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6775 u16 16) u118 118),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1354 u74 74) u92 92),(R (R Z2653 u56 56) u60 60),(R Z4888 u127 127)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z7248 u30 30) u74 74) u92 92),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1745,Z3392,(R (R Z5117 u78 78) u96 96)⟩,⟨⟨(R u107 Z545 107),(R (R Z7456 u30 30) u116 116),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z2044 u104 104),Z3762,Z5473⟩,⟨(R (R Z984 u87 87) u91 91),(R u109 Z2319 109),(R Z4252 u127 127),(R (R (R Z5868 u112 112) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6850 u30 30) u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u27 Z1421 27),Z2916,(R Z4942 u96 96)⟩,⟨⟨Z286,(R (R Z7310 u16 16) u92 92),Z286,Z286⟩,(R u107 Z1815 107),Z3489,(R (R Z5194 u23 23) u87 87)⟩,⟨⟨(R u45 Z622 45),(R (R Z7701 u30 30) u118 118),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u109 (R u107 Z2129 107) 109),Z3825,(R (R (R (R Z5550 u23 23) u87 87) u96 96) u127 127)⟩,⟨(R u88 Z1021 88),(R u109 Z2360 109),(R Z4468 u127 127),(R Z6252 u16 16)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6928 u16 16) u118 118),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1515,Z2999,(R Z5010 u126 126)⟩,⟨⟨(R Z350 u87 87),(R (R Z7343 u16 16) u92 92),(R Z350 u87 87),(R Z350 u87 87)⟩,(R (R Z1887 u108 108) u116 116),Z3585,(R Z5245 u126 126)⟩,⟨Z752,(R u43 Z2214 43),Z3881,(R Z5608 u96 96)⟩,⟨(R u88 Z1124 88),(R u113 Z2506 113),(R (R Z4708 u112 112) u127 127),(R Z6410 u92 92)⟩⟩,⟨⟨⟨Z177,(R Z7098 u30 30),Z177,Z177⟩,(R (R (R Z1619 u87 87) u91 91) u96 96),(R Z3234 u64 64),(R (R Z5071 u78 78) u126 126)⟩,⟨⟨Z406,(R (R Z7368 u16 16) u30 30),Z406,Z406⟩,Z1956,Z3675,(R (R (R Z5330 u23 23) u87 87) u96 96)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u43 Z2246 43),(R Z4124 u78 78),(R (R Z5766 u96 96) u126 126)⟩,⟨(R Z1301 u91 91),(R u49 Z2528 49),Z4791,(R Z6638 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6784 u30 30),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1361 27),(R u49 Z2687 49),(R (R Z4911 u78 78) u96 96)⟩,⟨⟨(R u65 Z227 65),(R Z7293 u16 16),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1756,Z3418,(R (R Z5151 u78 78) u96 96)⟩,⟨⟨Z565,(R (R Z7474 u104 104) u116 116),Z565,Z565⟩,Z2051,Z3769,(R (R (R Z5519 u23 23) u87 87) u126 126)⟩,⟨Z991,(R u109 Z2325 109),(R (R (R Z4382 u23 23) u87 87) u96 96),(R Z6040 u16 16)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6857 u104 104),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1466,Z2952,(R Z4951 u127 127)⟩,⟨⟨(R Z297 u78 78),(R (R Z7315 u16 16) u116 116),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1837,Z3496,Z5201⟩,⟨⟨(R u109 Z659 109),(R (R Z7739 u30 30) u92 92),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2155,Z3847,(R (R Z5560 u23 23) u87 87)⟩,⟨(R Z1068 u23 23),(R u45 (R u43 Z2395 43) 45),(R Z4556 u96 96),(R Z6264 u16 16)⟩⟩,⟨⟨⟨Z141,(R (R Z7003 u30 30) u104 104),Z141,Z141⟩,(R (R (R Z1569 u78 78) u96 96) u126 126),(R u128 (R u124 Z3079 124) 128),(R Z5034 u126 126)⟩,⟨⟨Z357,(R (R Z7349 u16 16) u118 118),Z357,Z357⟩,(R u45 Z1892 45),Z3614,(R (R Z5272 u96 96) u112 112)⟩,⟨Z773,(R u43 Z2225 43),(R Z3934 u96 96),(R (R Z5645 u112 112) u126 126)⟩,⟨Z1138,(R u113 Z2511 113),Z4740,Z6422⟩⟩,⟨⟨⟨Z184,(R (R Z7173 u16 16) u74 74),Z184,Z184⟩,(R (R (R Z1646 u16 16) u24 24) u30 30),Z3324,(R Z5081 u78 78)⟩,⟨⟨Z471,(R Z7381 u16 16),Z471,Z471⟩,Z1968,Z3690,(R Z5371 u126 126)⟩,⟨Z883,(R u45 Z2299 45),(R (R Z4152 u78 78) u96 96),(R (R Z5778 u96 96) u127 127)⟩,⟨Z1307,(R u113 Z2557 113),(R (R Z4820 u23 23) u87 87),(R Z6732 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6797 u30 30),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z1372 27),(R u113 Z2726 113),Z4924⟩,⟨⟨Z247,(R (R Z7298 u16 16) u30 30),Z247,Z247⟩,Z1774,Z3452,(R (R Z5164 u78 78) u127 127)⟩,⟨⟨(R Z588 u16 16),(R (R Z7533 u30 30) u104 104),(R Z588 u16 16),(R Z588 u16 16)⟩,Z2058,Z3797,(R (R (R Z5540 u23 23) u87 87) u126 126)⟩,⟨Z998,(R u45 Z2331 45),(R (R Z4392 u23 23) u87 87),Z6072⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6917 u16 16),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1491 u30 30),(R Z2968 u60 60),(R (R (R Z4977 u23 23) u87 87) u126 126)⟩,⟨⟨Z309,(R (R Z7322 u16 16) u92 92),Z309,Z309⟩,Z1850,Z3506,(R (R Z5229 u23 23) u87 87)⟩,⟨⟨(R Z693 u16 16),(R (R Z7778 u30 30) u118 118),(R Z693 u16 16),(R Z693 u16 16)⟩,Z2178,Z3866,(R (R (R Z5572 u23 23) u87 87) u112 112)⟩,⟨(R Z1094 u87 87),(R Z2457 u16 16),Z4600,(R (R Z6280 u16 16) u118 118)⟩⟩,⟨⟨⟨Z161,(R Z7053 u16 16),Z161,Z161⟩,Z1575,(R u45 Z3113 45),(R (R Z5050 u112 112) u127 127)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z7357 u16 16) u92 92) u116 116),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u109 Z1924 109),Z3620,(R Z5291 u127 127)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R u107 Z2235 107),(R Z4048 u127 127),(R Z5710 u96 96)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R u113 Z2516 113),(R (R Z4758 u78 78) u96 96),(R Z6572 u30 30)⟩⟩,⟨⟨⟨Z188,(R (R (R Z7178 u16 16) u74 74) u92 92),Z188,Z188⟩,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z3328,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96)⟩,⟨⟨Z480,(R Z7402 u30 30),Z480,Z480⟩,(R (R Z1992 u104 104) u118 118),Z3719,(R Z5388 u126 126)⟩,⟨Z920,(R u45 Z2310 45),(R (R Z4172 u78 78) u112 112),(R Z5800 u126 126)⟩,⟨Z1315,(R u49 Z2579 49),(R Z4836 u126 126),(R Z6765 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6772 u16 16),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1338,(R (R Z2650 u56 56) u60 60),(R Z4861 u96 96)⟩,⟨⟨Z194,(R (R Z7186 u16 16) u74 74),Z194,Z194⟩,(R u113 (R u65 Z1720 65) 113),Z3373,(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z7444 u30 30) u92 92),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,Z2018,Z3759,(R (R Z5417 u126 126) u127 127)⟩,⟨Z934,(R u109 Z2315 109),Z4220,(R Z5842 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6842 u92 92) u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z1416 27),Z2804,(R Z4935 u126 126)⟩,⟨⟨Z267,(R (R Z7304 u16 16) u119 119),Z267,Z267⟩,Z1784,Z3464,(R (R (R Z5185 u78 78) u112 112) u126 126)⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z7601 u30 30) u118 118),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R u45 (R u43 Z2103 43) 45),Z3816,(R (R (R Z5545 u23 23) u87 87) u96 96)⟩,⟨Z1009,(R u45 Z2337 45),(R (R (R Z4418 u23 23) u87 87) u127 127),(R Z6234 u16 16)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6925 u16 16),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1499,(R u124 Z2987 124),(R Z4989 u126 126)⟩,⟨⟨Z344,(R (R Z7327 u16 16) u116 116),Z344,Z344⟩,Z1867,Z3525,Z5239⟩,⟨⟨(R Z748 u16 16),(R (R (R Z7791 u30 30) u118 118) u119 119),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u43 Z2210 43),Z3878,(R (R (R (R Z5586 u23 23) u87 87) u126 126) u127 127)⟩,⟨Z1114,(R u49 Z2491 49),(R Z4688 u126 126),Z6320⟩⟩,⟨⟨⟨Z172,(R Z7066 u16 16),Z172,Z172⟩,(R u27 Z1585 27),(R (R Z3181 u30 30) u64 64),(R Z5064 u78 78)⟩,⟨⟨(R u88 Z391 88),(R (R (R Z7365 u16 16) u30 30) u116 116),(R u88 Z391 88),(R u88 Z391 88)⟩,Z1947,Z3641,(R (R Z5306 u112 112) u127 127)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u107 Z2240 107),Z4088,(R (R Z5746 u112 112) u127 127)⟩,⟨Z1279,(R u49 Z2525 49),(R (R Z4785 u23 23) u87 87),(R Z6594 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6777 u16 16),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1356 u74 74) u92 92),(R (R Z2654 u56 56) u60 60),(R (R Z4897 u112 112) u127 127)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z7259 u30 30) u74 74) u104 104),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1746,Z3399,(R (R Z5138 u78 78) u96 96)⟩,⟨⟨(R u107 Z547 107),(R (R Z7457 u30 30) u118 118),(R u107 Z547 107),(R u107 Z547 107)⟩,(R (R Z2046 u104 104) u119 119),Z3763,(R Z5487 u127 127)⟩,⟨(R Z985 u87 87),(R u109 Z2320 109),Z4280,(R Z5965 u16 16)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6851 u30 30) u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1424,(R u113 Z2924 113),Z4943⟩,⟨⟨Z289,(R (R Z7311 u16 16) u30 30),Z289,Z289⟩,(R u107 Z1819 107),Z3491,Z5195⟩,⟨⟨(R u45 Z628 45),(R (R (R Z7735 u30 30) u92 92) u104 104),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u109 (R u107 Z2139 107) 109),Z3830,(R (R Z5551 u23 23) u87 87)⟩,⟨(R u88 Z1027 88),(R u45 (R u43 Z2383 43) 45),Z4524,(R (R Z6256 u16 16) u92 92)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6930 u16 16),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1516,(R u43 (R u27 Z3018 27) 43),(R Z5011 u127 127)⟩,⟨⟨(R Z351 u87 87),(R Z7346 u16 16),(R Z351 u87 87),(R Z351 u87 87)⟩,(R (R (R Z1888 u104 104) u108 108) u116 116),Z3589,(R Z5246 u127 127)⟩,⟨Z753,(R u43 Z2221 43),Z3882,(R Z5609 u96 96)⟩,⟨(R u88 Z1132 88),(R u113 Z2507 113),(R (R Z4732 u126 126) u127 127),(R Z6414 u30 30)⟩⟩,⟨⟨⟨Z178,(R (R Z7140 u30 30) u116 116),Z178,Z178⟩,(R (R (R (R Z1620 u87 87) u91 91) u96 96) u127 127),Z3317,(R (R (R Z5074 u23 23) u78 78) u87 87)⟩,⟨⟨(R u1 Z414 1),(R (R Z7377 u16 16) u104 104),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1959,Z3677,(R (R Z5334 u23 23) u87 87)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u43 Z2247 43),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z5767 u96 96) u127 127)⟩,⟨(R Z1302 u91 91),(R u49 Z2529 49),Z4792,(R (R Z6658 u104 104) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6787 u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z1362 27),(R u49 Z2688 49),(R (R Z4919 u78 78) u126 126)⟩,⟨⟨(R u65 Z232 65),(R Z7294 u16 16),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1768,Z3420,(R (R (R Z5152 u78 78) u96 96) u112 112)⟩,⟨⟨Z568,(R (R Z7522 u30 30) u92 92),Z568,Z568⟩,Z2053,Z3773,(R (R (R Z5520 u23 23) u87 87) u127 127)⟩,⟨Z992,(R u109 Z2326 109),(R (R (R Z4383 u23 23) u87 87) u96 96),(R Z6066 u30 30)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6869 u104 104) u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1483,Z2953,(R (R (R Z4969 u23 23) u87 87) u96 96)⟩,⟨⟨(R Z298 u78 78),(R (R Z7316 u16 16) u118 118),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1840,Z3498,(R Z5206 u126 126)⟩,⟨⟨(R u109 Z660 109),(R (R Z7772 u30 30) u118 118),(R u109 Z660 109),(R u109 Z660 109)⟩,Z2174,Z3848,(R (R (R Z5564 u23 23) u87 87) u126 126)⟩,⟨Z1076,(R u109 (R u107 Z2419 107) 109),(R Z4568 u96 96),(R Z6268 u16 16)⟩⟩,⟨⟨⟨Z158,(R (R Z7004 u30 30) u116 116),Z158,Z158⟩,(R (R (R Z1571 u78 78) u96 96) u126 126),(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124),(R Z5035 u127 127)⟩,⟨⟨Z360,(R (R (R Z7353 u16 16) u30 30) u92 92),Z360,Z360⟩,(R u45 Z1904 45),Z3615,(R (R Z5275 u96 96) u126 126)⟩,⟨Z774,(R u107 Z2232 107),Z3984,(R (R Z5646 u112 112) u127 127)⟩,⟨(R Z1146 u118 118),(R u113 Z2512 113),(R Z4749 u126 126),(R Z6430 u116 116)⟩⟩,⟨⟨⟨Z185,(R (R Z7174 u16 16) u74 74),Z185,Z185⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z3325,(R (R (R Z5088 u23 23) u78 78) u87 87)⟩,⟨⟨Z472,(R (R (R Z7388 u16 16) u116 116) u118 118),Z472,Z472⟩,Z1976,Z3708,(R Z5372 u127 127)⟩,⟨Z906,(R u45 Z2300 45),(R Z4156 u78 78),(R (R (R Z5782 u96 96) u112 112) u127 127)⟩,⟨Z1309,(R u113 Z2558 113),(R (R (R Z4824 u23 23) u87 87) u126 126),(R Z6739 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6800 u104 104),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u27 Z1377 27),(R (R Z2731 u118 118) u119 119),Z4928⟩,⟨⟨Z249,(R Z7299 u16 16),Z249,Z249⟩,Z1778,Z3456,(R (R Z5171 u78 78) u127 127)⟩,⟨⟨(R Z590 u16 16),(R (R Z7534 u30 30) u116 116),(R Z590 u16 16),(R Z590 u16 16)⟩,Z2060,Z3799,(R (R (R Z5541 u23 23) u87 87) u127 127)⟩,⟨Z999,(R u45 Z2332 45),(R (R Z4396 u23 23) u87 87),(R Z6086 u118 118)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6918 u16 16),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1493,(R Z2970 u60 60),(R (R (R Z4978 u23 23) u87 87) u127 127)⟩,⟨⟨(R Z323 u23 23),(R (R Z7323 u16 16) u30 30),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1851,Z3517,(R (R (R Z5230 u23 23) u87 87) u112 112)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z7782 u30 30) u104 104) u116 116),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R Z2202 u108 108),Z3868,(R (R (R Z5575 u23 23) u87 87) u126 126)⟩,⟨Z1095,(R (R Z2458 u16 16) u64 64),(R Z4616 u126 126),(R (R Z6284 u16 16) u119 119)⟩⟩,⟨⟨⟨Z164,(R Z7054 u16 16),Z164,Z164⟩,Z1576,(R u45 Z3115 45),(R (R Z5056 u126 126) u127 127)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z7358 u16 16) u92 92) u118 118),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u109 Z1925 109),Z3632,(R Z5298 u112 112)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R u107 Z2236 107),(R Z4052 u78 78),(R Z5711 u96 96)⟩,⟨(R u120 (R u88 Z1246 88) 120),(R u113 Z2518 113),(R Z4761 u78 78),(R Z6574 u30 30)⟩⟩,⟨⟨⟨Z189,(R (R (R Z7179 u16 16) u30 30) u74 74),Z189,Z189⟩,Z1678,Z3351,(R (R (R Z5106 u23 23) u78 78) u87 87)⟩,⟨⟨Z483,(R Z7405 u104 104),Z483,Z483⟩,(R (R Z1993 u104 104) u118 118),Z3733,(R Z5395 u126 126)⟩,⟨Z930,(R u45 Z2311 45),(R (R Z4184 u78 78) u126 126),(R Z5801 u127 127)⟩,⟨Z1321,(R u49 Z2588 49),(R Z4837 u127 127),(R Z6766 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6773 u16 16) u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1342,(R Z2651 u56 56),(R Z4875 u127 127)⟩,⟨⟨(R u1 Z195 1),(R (R Z7193 u30 30) u74 74),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u113 (R u65 Z1723 65) 113),Z3388,(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z7448 u92 92) u116 116),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,Z2021,Z3760,(R (R (R Z5421 u23 23) u87 87) u96 96)⟩,⟨(R Z959 u23 23),(R u109 Z2316 109),Z4232,(R (R Z5855 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6843 u92 92) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z1418 27),(R (R Z2810 u23 23) u56 56),(R Z4936 u127 127)⟩,⟨⟨Z269,(R Z7307 u16 16),Z269,Z269⟩,(R u43 Z1789 43),Z3465,(R (R (R Z5186 u78 78) u112 112) u127 127)⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R (R Z7602 u30 30) u119 119),(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,(R u45 (R u43 Z2113 43) 45),Z3817,(R (R (R (R Z5546 u23 23) u87 87) u96 96) u112 112)⟩,⟨(R u88 Z1016 88),(R u45 Z2338 45),(R (R (R Z4420 u23 23) u87 87) u127 127),(R Z6236 u16 16)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6926 u16 16) u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1503,(R u124 Z2988 124),(R Z4990 u127 127)⟩,⟨⟨Z348,(R (R Z7328 u16 16) u118 118),Z348,Z348⟩,(R (R (R Z1884 u104 104) u108 108) u116 116),Z3553,Z5241⟩,⟨⟨(R Z749 u16 16),(R (R Z7792 u30 30) u118 118),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u43 Z2212 43),Z3879,(R Z5606 u126 126)⟩,⟨(R u88 Z1122 88),(R u49 Z2496 49),(R Z4692 u127 127),Z6350⟩⟩,⟨⟨⟨Z175,(R Z7073 u30 30),Z175,Z175⟩,Z1588,(R (R Z3182 u30 30) u64 64),(R Z5067 u78 78)⟩,⟨⟨(R u88 Z393 88),(R (R (R Z7366 u16 16) u30 30) u118 118),(R u88 Z393 88),(R u88 Z393 88)⟩,Z1953,Z3654,(R (R Z5312 u126 126) u127 127)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R u107 Z2241 107) u108 108),(R Z4116 u126 126),(R Z5755 u96 96)⟩,⟨Z1286,(R u49 Z2526 49),Z4786,(R Z6616 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6779,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1357 u74 74) u92 92),Z2681,(R (R Z4903 u126 126) u127 127)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z7261 u30 30) u74 74) u118 118),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1754,Z3413,(R (R Z5148 u78 78) u96 96)⟩,⟨⟨(R u107 Z551 107),(R (R Z7458 u30 30) u119 119),(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R Z2047 u104 104) u119 119),Z3764,(R (R (R Z5511 u23 23) u87 87) u96 96)⟩,⟨(R (R Z988 u87 87) u91 91),(R u109 Z2321 109),(R (R Z4380 u23 23) u87 87),(R Z5967 u16 16)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6852 u30 30) u118 118),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1425,(R u113 Z2928 113),Z4946⟩,⟨⟨(R Z294 u78 78),(R Z7313 u16 16),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u107 Z1827 107),Z3493,Z5199⟩,⟨⟨(R u45 Z634 45),(R (R (R Z7736 u30 30) u92 92) u116 116),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u109 (R u107 Z2140 107) 109),Z3837,(R (R Z5552 u23 23) u87 87)⟩,⟨(R (R Z1039 u92 92) u116 116),(R u45 (R u43 Z2393 43) 45),Z4532,(R (R Z6258 u16 16) u30 30)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6937 u30 30),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1518,(R u124 (R u107 Z3028 107) 124),(R Z5027 u126 126)⟩,⟨⟨Z353,(R (R Z7347 u16 16) u104 104),Z353,Z353⟩,(R (R (R Z1889 u104 104) u108 108) u116 116),Z3591,(R Z5268 u96 96)⟩,⟨Z758,(R u43 Z2223 43),Z3885,(R (R Z5616 u96 96) u127 127)⟩,⟨(R u88 Z1133 88),(R u113 Z2508 113),Z4734,(R Z6416 u30 30)⟩⟩,⟨⟨⟨Z181,(R (R Z7141 u30 30) u118 118),Z181,Z181⟩,(R (R (R Z1622 u87 87) u96 96) u127 127),Z3321,(R Z5077 u78 78)⟩,⟨⟨(R Z455 u74 74),(R (R Z7378 u16 16) u116 116),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1962,Z3680,(R (R (R Z5339 u23 23) u87 87) u127 127)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u43 Z2249 43),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z5769 u96 96) u112 112)⟩,⟨(R Z1304 u91 91),(R u49 Z2532 49),(R Z4797 u126 126),(R Z6715 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6788 u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u27 Z1365 27),(R u49 Z2694 49),(R (R Z4920 u78 78) u127 127)⟩,⟨⟨(R u65 Z239 65),(R Z7296 u16 16),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1771,Z3434,(R (R (R Z5155 u78 78) u96 96) u126 126)⟩,⟨⟨Z579,(R (R Z7526 u92 92) u116 116),Z579,Z579⟩,Z2054,Z3793,(R (R (R Z5532 u23 23) u87 87) u96 96)⟩,⟨Z993,(R u109 Z2328 109),(R (R (R Z4384 u23 23) u87 87) u96 96),(R Z6068 u30 30)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6892 u30 30),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1489 u30 30),Z2963,(R (R Z4973 u23 23) u87 87)⟩,⟨⟨(R Z299 u78 78),(R Z7318 u16 16),(R Z299 u78 78),(R Z299 u78 78)⟩,Z1841,Z3500,(R (R Z5224 u23 23) u87 87)⟩,⟨⟨(R u109 Z663 109),(R (R Z7776 u30 30) u104 104),(R u109 Z663 109),(R u109 Z663 109)⟩,Z2175,Z3854,(R (R (R Z5565 u23 23) u87 87) u127 127)⟩,⟨Z1077,(R u109 (R u107 Z2421 107) 109),Z4592,(R (R Z6272 u16 16) u104 104)⟩⟩,⟨⟨⟨Z159,(R (R Z7005 u30 30) u118 118),Z159,Z159⟩,Z1572,Z3105,(R Z5042 u112 112)⟩,⟨⟨Z366,(R (R Z7355 u16 16) u92 92),Z366,Z366⟩,(R u45 Z1905 45),Z3618,(R Z5283 u126 126)⟩,⟨Z776,(R u107 Z2233 107),(R (R Z3996 u23 23) u87 87),(R (R Z5652 u126 126) u127 127)⟩,⟨(R u88 Z1239 88),(R u113 Z2513 113),(R Z4750 u127 127),(R Z6438 u119 119)⟩⟩,⟨⟨⟨Z186,(R (R Z7175 u16 16) u74 74),Z186,Z186⟩,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z3326,(R (R (R Z5102 u23 23) u78 78) u87 87)⟩,⟨⟨Z477,(R (R Z7390 u16 16) u116 116),Z477,Z477⟩,Z1987,Z3710,(R (R Z5377 u96 96) u112 112)⟩,⟨Z907,(R u45 Z2301 45),(R Z4166 u78 78),(R (R (R Z5788 u96 96) u126 126) u127 127)⟩,⟨Z1310,Z2575,(R (R (R Z4825 u23 23) u87 87) u127 127),(R (R Z6748 u16 16) u74 74)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6801 u116 116),Z35,Z35⟩,(R u27 Z1383 27),Z2754,Z4929⟩,⟨⟨Z258,(R Z7300 u16 16),Z258,Z258⟩,Z1780,Z3458,(R (R Z5173 u78 78) u112 112)⟩,⟨⟨Z596,(R (R Z7535 u30 30) u118 118),Z596,Z596⟩,Z2064,Z3800,(R (R (R Z5542 u23 23) u87 87) u96 96)⟩,⟨Z1003,(R u45 Z2333 45),(R (R (R Z4404 u23 23) u87 87) u112 112),(R (R Z6172 u16 16) u74 74)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6919 u16 16),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1494,Z2971,Z4982⟩,⟨⟨Z328,(R Z7324 u16 16),Z328,Z328⟩,Z1853,Z3519,(R (R (R Z5233 u23 23) u87 87) u126 126)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z7783 u30 30) u104 104) u118 118),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R (R Z2203 u74 74) u108 108),Z3874,(R (R (R Z5576 u23 23) u87 87) u127 127)⟩,⟨Z1101,(R (R Z2459 u16 16) u64 64),(R Z4618 u127 127),Z6298⟩⟩,⟨⟨⟨Z165,(R Z7055 u16 16),Z165,Z165⟩,(R u27 Z1578 27),(R u45 Z3121 45),(R (R (R Z5059 u23 23) u78 78) u87 87)⟩,⟨⟨(R u88 Z382 88),(R (R (R Z7359 u16 16) u92 92) u119 119),(R u88 Z382 88),(R u88 Z382 88)⟩,(R u109 Z1930 109),Z3633,(R Z5301 u126 126)⟩,⟨(R (R Z828 u96 96) u112 112),(R u107 Z2237 107),Z4056,(R Z5723 u126 126)⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R u113 Z2521 113),Z4771,(R (R Z6577 u30 30) u104 104)⟩⟩,⟨⟨⟨Z190,(R (R Z7181 u16 16) u74 74),Z190,Z190⟩,(R u49 (R u1 Z1688 1) 49),Z3352,(R (R (R Z5107 u23 23) u78 78) u87 87)⟩,⟨⟨(R u43 Z519 43),(R Z7406 u116 116),(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1994 u118 118),Z3735,(R Z5396 u127 127)⟩,⟨Z931,(R u45 Z2312 45),(R (R Z4188 u78 78) u127 127),(R (R Z5830 u112 112) u126 126)⟩,⟨Z1322,(R u113 Z2617 113),(R Z4849 u96 96),(R Z6768 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6774 u16 16) u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1351,(R Z2652 u60 60),(R Z4882 u127 127)⟩,⟨⟨(R u1 Z200 1),(R (R Z7239 u30 30) u74 74),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1731,Z3390,(R (R (R (R Z5114 u23 23) u78 78) u87 87) u127 127)⟩,⟨⟨(R u107 Z542 107),(R (R Z7455 u30 30) u104 104),(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R Z2043 u104 104) u119 119),Z3761,(R (R (R Z5430 u23 23) u87 87) u127 127)⟩,⟨(R (R Z983 u87 87) u91 91),(R u109 Z2317 109),(R Z4248 u126 126),(R (R Z5856 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6849 u30 30),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u27 Z1419 27),(R u49 Z2902 49),Z4939⟩,⟨⟨Z277,(R Z7309 u16 16),Z277,Z277⟩,(R u43 Z1804 43),Z3467,(R (R (R Z5192 u78 78) u126 126) u127 127)⟩,⟨⟨Z618,(R (R Z7688 u30 30) u92 92),Z618,Z618⟩,(R u45 (R u43 Z2114 43) 45),Z3823,(R (R (R (R Z5549 u23 23) u87 87) u96 96) u126 126)⟩,⟨Z1018,(R u45 Z2339 45),(R Z4464 u126 126),(R Z6244 u16 16)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6927 u16 16) u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1505,(R Z2997 u126 126),(R Z5002 u96 96)⟩,⟨⟨(R Z349 u87 87),(R Z7330 u16 16),(R Z349 u87 87),(R Z349 u87 87)⟩,(R (R Z1885 u104 104) u108 108),Z3572,(R Z5242 u112 112)⟩,⟨Z751,(R u43 Z2213 43),Z3880,(R Z5607 u127 127)⟩,⟨(R u88 Z1123 88),(R u49 Z2505 49),(R (R Z4704 u112 112) u126 126),Z6406⟩⟩,⟨⟨⟨Z176,(R Z7086 u30 30),Z176,Z176⟩,(R u27 Z1591 27),(R Z3232 u64 64),(R (R Z5068 u78 78) u112 112)⟩,⟨⟨(R u88 Z396 88),(R (R (R Z7367 u16 16) u30 30) u119 119),(R u88 Z396 88),(R u88 Z396 88)⟩,Z1955,Z3672,(R (R Z5313 u23 23) u87 87)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u43 Z2243 43),(R Z4120 u127 127),(R (R Z5760 u96 96) u127 127)⟩,⟨Z1287,(R u49 Z2527 49),Z4788,(R Z6630 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6783 u92 92),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1359 u74 74) u92 92),(R u49 Z2682 49),(R Z4908 u78 78)⟩,⟨⟨(R u65 Z226 65),(R (R Z7263 u30 30) u74 74),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1755,Z3417,(R (R Z5149 u78 78) u96 96)⟩,⟨⟨(R u107 Z556 107),(R Z7459 u30 30),(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z2048 u119 119),Z3765,(R (R (R Z5516 u23 23) u87 87) u112 112)⟩,⟨Z989,(R u109 Z2322 109),(R (R (R Z4381 u23 23) u87 87) u96 96),Z5978⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6853 u30 30) u119 119),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1439 u60 60),Z2946,(R Z4950 u126 126)⟩,⟨⟨Z296,(R (R Z7314 u16 16) u104 104),Z296,Z296⟩,(R u107 Z1828 107),Z3495,Z5200⟩,⟨⟨(R u109 Z657 109),(R (R (R Z7737 u30 30) u92 92) u118 118),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u109 (R u107 Z2141 107) 109),Z3843,(R (R Z5553 u23 23) u87 87)⟩,⟨(R Z1065 u23 23),(R u45 (R u43 Z2394 43) 45),(R Z4548 u126 126),(R (R Z6260 u16 16) u30 30)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6962 u30 30),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1550,(R u124 (R u107 Z3033 107) 124),(R Z5028 u127 127)⟩,⟨⟨Z354,(R (R Z7348 u16 16) u116 116),Z354,Z354⟩,Z1890,Z3613,(R Z5271 u96 96)⟩,⟨Z772,(R u43 Z2224 43),Z3886,(R Z5624 u127 127)⟩,⟨(R u88 Z1135 88),(R u113 Z2509 113),Z4738,Z6420⟩⟩,⟨⟨⟨Z182,(R (R Z7142 u30 30) u119 119),Z182,Z182⟩,(R (R (R (R Z1623 u87 87) u91 91) u96 96) u127 127),Z3322,(R (R Z5078 u78 78) u96 96)⟩,⟨⟨Z466,(R (R Z7379 u16 16) u118 118),Z466,Z466⟩,Z1965,Z3684,(R Z5347 u112 112)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u43 Z2251 43),(R Z4148 u78 78),(R (R Z5777 u96 96) u126 126)⟩,⟨Z1305,(R u113 Z2556 113),(R (R (R Z4816 u23 23) u87 87) u96 96),(R Z6722 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6796 u92 92),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u27 Z1366 27),(R u113 Z2725 113),Z4921⟩,⟨⟨Z244,(R (R Z7297 u16 16) u92 92),Z244,Z244⟩,Z1772,Z3451,(R (R (R Z5156 u78 78) u96 96) u127 127)⟩,⟨⟨(R Z587 u16 16),(R Z7529 u92 92),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2056,Z3794,(R (R (R Z5537 u23 23) u87 87) u112 112)⟩,⟨Z997,(R u45 Z2330 45),(R (R Z4388 u23 23) u87 87),Z6070⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6901 u16 16) u74 74),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1490 u30 30),Z2965,(R (R (R Z4974 u23 23) u87 87) u112 112)⟩,⟨⟨Z300,(R Z7321 u16 16),Z300,Z300⟩,Z1849,Z3505,(R (R (R Z5225 u23 23) u87 87) u96 96)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z7777 u30 30) u116 116),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z2177,Z3861,(R (R (R Z5571 u23 23) u87 87) u127 127)⟩,⟨(R Z1091 u87 87),(R Z2456 u64 64),Z4596,(R (R Z6276 u16 16) u116 116)⟩⟩,⟨⟨⟨Z160,(R (R Z7037 u16 16) u74 74),Z160,Z160⟩,(R u27 Z1573 27),(R u45 Z3108 45),(R (R Z5049 u112 112) u126 126)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z7356 u16 16) u92 92) u104 104),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R u109 Z1918 109),Z3619,(R Z5290 u126 126)⟩,⟨Z808,(R u107 Z2234 107),(R Z4046 u127 127),(R Z5709 u96 96)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R u113 Z2515 113),(R (R (R Z4754 u23 23) u78 78) u87 87),Z6442⟩⟩,⟨⟨⟨Z187,(R (R Z7177 u16 16) u74 74),Z187,Z187⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),Z3327,(R (R (R Z5104 u23 23) u78 78) u87 87)⟩,⟨⟨Z478,(R Z7401 u92 92),Z478,Z478⟩,(R (R Z1990 u104 104) u118 118),Z3716,(R (R Z5381 u96 96) u127 127)⟩,⟨Z908,(R u45 Z2307 45),(R Z4168 u78 78),(R Z5795 u127 127)⟩,⟨Z1311,(R u49 Z2576 49),Z4829,(R Z6764 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6833 u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z1414 27),(R Z2757 u56 56),Z4931⟩,⟨⟨Z261,(R (R Z7301 u16 16) u104 104),Z261,Z261⟩,Z1781,Z3460,(R (R Z5178 u78 78) u112 112)⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),(R (R Z7552 u104 104) u116 116),(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,Z2067,Z3810,(R (R (R Z5543 u23 23) u87 87) u96 96)⟩,⟨Z1004,(R u45 Z2335 45),(R (R (R Z4414 u23 23) u87 87) u126 126),(R Z6182 u74 74)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6922 u16 16) u92 92),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1496,(R u124 Z2975 124),Z4985⟩,⟨⟨Z335,(R Z7325 u16 16),Z335,Z335⟩,Z1856,Z3521,(R (R (R Z5234 u23 23) u87 87) u127 127)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z7784 u30 30) u104 104) u119 119),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R (R Z2204 u74 74) u108 108),Z3875,(R (R (R (R Z5579 u23 23) u87 87) u112 112) u126 126)⟩,⟨Z1102,(R (R Z2460 u16 16) u64 64),(R Z4620 u127 127),(R Z6314 u30 30)⟩⟩,⟨⟨⟨Z166,(R (R Z7058 u16 16) u92 92),Z166,Z166⟩,(R u27 Z1579 27),(R u109 Z3150 109),(R Z5062 u78 78)⟩,⟨⟨(R u88 Z385 88),(R (R Z7363 u16 16) u30 30),(R u88 Z385 88),(R u88 Z385 88)⟩,(R u109 Z1931 109),Z3637,(R Z5302 u127 127)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R u107 Z2238 107),(R (R Z4068 u23 23) u87 87),(R Z5730 u126 126)⟩,⟨Z1254,(R u49 Z2523 49),(R Z4782 u126 126),(R (R Z6586 u30 30) u118 118)⟩⟩,⟨⟨⟨Z192,(R (R (R Z7183 u16 16) u74 74) u116 116),Z192,Z192⟩,(R u49 (R u1 Z1697 1) 49),Z3357,(R (R (R Z5108 u23 23) u78 78) u87 87)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z7414 u30 30),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,(R (R Z1995 u104 104) u118 118),Z3756,(R Z5398 u112 112)⟩,⟨Z932,(R u109 Z2313 109),(R (R Z4200 u23 23) u87 87),(R (R Z5831 u112 112) u127 127)⟩,⟨Z1323,(R (R Z2626 u116 116) u119 119),(R Z4857 u126 126),(R (R Z6769 u16 16) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14074 ok14074)
