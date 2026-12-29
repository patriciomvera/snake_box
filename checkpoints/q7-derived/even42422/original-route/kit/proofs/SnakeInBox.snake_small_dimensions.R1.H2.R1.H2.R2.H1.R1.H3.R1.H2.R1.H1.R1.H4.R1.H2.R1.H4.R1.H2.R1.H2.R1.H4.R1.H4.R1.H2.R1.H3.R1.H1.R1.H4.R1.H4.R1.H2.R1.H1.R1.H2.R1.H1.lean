import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31695 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 219513) (lf 3589) (lf 3589)) (node (lf 16015909) (lf 53516328) (lf 16015909) (lf 16015909)) (node (lf 31867640517) (lf 58543142) (lf 31867640517) (lf 31867640517)) (node (lf 29678157) (lf 31714236436) (lf 29678157) (lf 29678157))) (node (node (lf 26883461764) (lf 52465699) (lf 26883461764) (lf 26883461764)) (node (lf 64309909) (lf 7190831030108218) (lf 64309909) (lf 64309909)) (node (lf 15725791765) (lf 6483563459385352) (lf 15725791765) (lf 15725791765)) (node (lf 64349875) (lf 8174203796737060) (lf 64349875) (lf 64349875))) (node (node (lf 55915157) (lf 7472851201331224) (lf 55915157) (lf 55915157)) (node (lf 17062196791) (lf 8459668263321664) (lf 17062196791) (lf 17062196791)) (node (lf 38427) (lf 6202226456402956) (lf 38427) (lf 38427)) (node (lf 13449173914926142) (lf 23936918576) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 29569922188) (lf 25811255326) (lf 29569922188) (lf 29569922188)) (node (lf 101959) (lf 8953903038656608) (lf 101959) (lf 101959)) (node (lf 27576869) (lf 27954028556) (lf 27576869) (lf 27576869)) (node (lf 220481) (lf 32797419576) (lf 220481) (lf 220481)))) (node (node (node (lf 18092549) (lf 39863832) (lf 18092549) (lf 18092549)) (node (lf 62743207) (lf 17486992433192) (lf 62743207) (lf 62743207)) (node (lf 6020685853350202382) (lf 16797529073712) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 12886153764588622) (lf 15965240741926) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 73231) (lf 6414433812757528) (lf 73231) (lf 73231)) (node (lf 6697699689188502) (lf 7895343110854714) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 36375) (lf 13490527963144) (lf 36375) (lf 36375)) (node (lf 17075377129684) (lf 13078728570916) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 41758343) (lf 7895888303269912) (lf 41758343) (lf 41758343)) (node (lf 50165407) (lf 8739907365280840) (lf 50165407) (lf 50165407)) (node (lf 8811378329097370) (lf 16239308101644) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 222127) (lf 46168112) (lf 222127) (lf 222127))) (node (node (lf 7824008685366414) (lf 8459663699918878) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 14112033289) (lf 14524542382092) (lf 14112033289) (lf 14112033289)) (node (lf 8601235784829092) (lf 8314800894396430) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 221517) (lf 60870716) (lf 221517) (lf 221517)))) (node (node (node (lf 69127) (lf 99880) (lf 69127) (lf 69127)) (node (lf 25129) (lf 7261199237939254) (lf 25129) (lf 25129)) (node (lf 15192072783) (lf 29985120316) (lf 15192072783) (lf 15192072783)) (node (lf 123505) (lf 13493755480120) (lf 123505) (lf 123505))) (node (node (lf 12852745) (lf 17062862802968) (lf 12852745) (lf 12852745)) (node (lf 16255308313) (lf 8741142436823098) (lf 16255308313) (lf 16255308313)) (node (lf 126615) (lf 6486037360566280) (lf 126615) (lf 126615)) (node (lf 8953906156129462) (lf 32792176676) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 24872563337) (lf 12803044298782) (lf 24872563337) (lf 24872563337)) (node (lf 21998972989488) (lf 8458432923343948) (lf 21998972989488) (lf 21998972989488)) (node (lf 114383) (lf 6486037897437196) (lf 114383) (lf 114383)) (node (lf 220441) (lf 8600953361059888) (lf 220441) (lf 220441))) (node (node (lf 59853444) (lf 15417615608872) (lf 59853444) (lf 59853444)) (node (lf 7614145052117128) (lf 14523470733332) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16270021223) (lf 25538624526) (lf 16270021223) (lf 16270021223)) (node (lf 217441) (lf 31189946436) (lf 217441) (lf 217441)))) (node (node (node (lf 70153) (lf 15419384053818) (lf 70153) (lf 70153)) (node (lf 48064147) (lf 8951011183467574) (lf 48064147) (lf 48064147)) (node (lf 32401366729) (lf 16248990390376) (lf 32401366729) (lf 32401366729)) (node (lf 32409246385) (lf 16244145182788) (lf 32409246385) (lf 32409246385))) (node (node (lf 47003283) (lf 7190414149841944) (lf 47003283) (lf 47003283)) (node (lf 50165427) (lf 7262025213843520) (lf 50165427) (lf 50165427)) (node (lf 56994457) (lf 35682312) (lf 56994457) (lf 56994457)) (node (lf 17144228196536) (lf 43546662) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 95899) (lf 8456777481874462) (lf 95899) (lf 95899)) (node (lf 100933) (lf 8742244632813646) (lf 100933) (lf 100933)) (node (lf 6381115388755739682) (lf 8316175015505932) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 199987) (lf 48265272) (lf 199987) (lf 199987))) (node (node (lf 14103629321) (lf 14594320924712) (lf 14103629321) (lf 14103629321)) (node (lf 14649955853) (lf 14523474927652) (lf 14649955853) (lf 14649955853)) (node (lf 17073763371208) (lf 23661142036) (lf 17073763371208) (lf 17073763371208)) (node (lf 205711) (lf 32004693096) (lf 205711) (lf 205711))))) (node (node (node (node (lf 75397) (lf 213919) (lf 75397) (lf 75397)) (node (lf 28604977) (lf 17070110579752) (lf 28604977) (lf 28604977)) (node (lf 8318658068976836) (lf 29976721456) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16524545476812) (lf 12666437398564) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 72331) (lf 16520374444110) (lf 72331) (lf 72331)) (node (lf 32795871380) (lf 8738943413551162) (lf 32795871380) (lf 32795871380)) (node (lf 32939281045) (lf 8313150821636104) (lf 32939281045) (lf 32939281045)) (node (lf 16271074901) (lf 6697147352768548) (lf 16271074901) (lf 16271074901))) (node (node (lf 55913093) (lf 26883428376) (lf 55913093) (lf 55913093)) (node (lf 50691771) (lf 8742242753765440) (lf 50691771) (lf 50691771)) (node (lf 113363) (lf 8313288797461516) (lf 113363) (lf 113363)) (node (lf 34290392767) (lf 7331017421516848) (lf 34290392767) (lf 34290392767))) (node (node (lf 10069194215795726) (lf 7895064474849310) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 54366919) (lf 34156379256) (lf 54366919) (lf 54366919)) (node (lf 30722597) (lf 8601223407130636) (lf 30722597) (lf 30722597)) (node (lf 202053) (lf 16793084132412) (lf 202053) (lf 202053)))) (node (node (node (lf 18106885) (lf 13426109218846) (lf 18106885) (lf 18106885)) (node (lf 97959) (lf 6768205708162102) (lf 97959) (lf 97959)) (node (lf 8389164252632262) (lf 16246163167282) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288819943) (lf 23664293936) (lf 34288819943) (lf 34288819943))) (node (node (lf 20725263) (lf 7892177451498520) (lf 20725263) (lf 20725263)) (node (lf 8668436978551958) (lf 8950874281383994) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 114393) (lf 6203737748031496) (lf 114393) (lf 114393)) (node (lf 31780455) (lf 43022372) (lf 31780455) (lf 31780455))) (node (node (lf 78361) (lf 8951419473799192) (lf 78361) (lf 78361)) (node (lf 66944695) (lf 8740319682144328) (lf 66944695) (lf 66944695)) (node (lf 24422989) (lf 6485213263710220) (lf 24422989) (lf 24422989)) (node (lf 215313) (lf 8598067143015472) (lf 215313) (lf 215313))) (node (node (lf 25946308249) (lf 8742238190362654) (lf 25946308249) (lf 25946308249)) (node (lf 5912387942937561096) (lf 14527763619852) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 29150759) (lf 7330463102296078) (lf 29150759) (lf 29150759)) (node (lf 216399) (lf 62446652) (lf 216399) (lf 216399)))) (node (node (node (lf 10231303) (lf 14044993460278) (lf 10231303) (lf 10231303)) (node (lf 57905) (lf 25817546806) (lf 57905) (lf 57905)) (node (lf 15187876425) (lf 32804497468) (lf 15187876425) (lf 15187876425)) (node (lf 15195755089) (lf 25543343164) (lf 15195755089) (lf 15195755089))) (node (node (lf 21240329) (lf 6767926803721240) (lf 21240329) (lf 21240329)) (node (lf 65368759) (lf 32261070906) (lf 65368759) (lf 65368759)) (node (lf 23374409) (lf 8174887233413128) (lf 23374409) (lf 23374409)) (node (lf 13237654830239832) (lf 8174891259944998) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 7610840062175368) (lf 14177439076382) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 25954181793) (lf 30118297676) (lf 25954181793) (lf 25954181793)) (node (lf 12391577405141072) (lf 7330462833860620) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 217375) (lf 31721576496) (lf 217375) (lf 217375))) (node (node (lf 60649127) (lf 13219120837672) (lf 60649127) (lf 60649127)) (node (lf 8177645701662856) (lf 28363014180) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16267907625) (lf 31712663566) (lf 16267907625) (lf 16267907625)) (node (lf 197987) (lf 8319482677219408) (lf 197987) (lf 197987)))) (node (node (node (lf 10760713) (lf 51213370) (lf 10760713) (lf 10760713)) (node (lf 25146779283) (lf 8951423500331062) (lf 25146779283) (lf 25146779283)) (node (lf 32405562061) (lf 16799283079276) (lf 32405562061) (lf 32405562061)) (node (lf 32408720081) (lf 16383194750032) (lf 32408720081) (lf 32408720081))) (node (node (lf 11415071237) (lf 8457051554477080) (lf 11415071237) (lf 11415071237)) (node (lf 65894067) (lf 27430787136) (lf 65894067) (lf 65894067)) (node (lf 65385161) (lf 7331836686534664) (lf 65385161) (lf 65385161)) (node (lf 33355371) (lf 8176265649489958) (lf 33355371) (lf 33355371))) (node (node (lf 49100435) (lf 6768202486936606) (lf 49100435) (lf 49100435)) (node (lf 5840189336935760900) (lf 8953900622737486) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 117443) (lf 14312462645260) (lf 117443) (lf 117443)) (node (lf 210231) (lf 7331843128985656) (lf 210231) (lf 210231))) (node (node (lf 7661177353) (lf 50364456) (lf 7661177353) (lf 7661177353)) (node (lf 14649952781) (lf 29973575716) (lf 14649952781) (lf 14649952781)) (node (lf 62773995) (lf 8386544833949716) (lf 62773995) (lf 62773995)) (node (lf 216433) (lf 32811575406) (lf 216433) (lf 216433))))) (node (node (node (node (lf 99975) (lf 215423) (lf 99975) (lf 99975)) (node (lf 28592653) (lf 17070915889192) (lf 28592653) (lf 28592653)) (node (lf 8318657665534092) (lf 14527773057072) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 31871060172) (lf 14315704852516) (lf 31871060172) (lf 31871060172))) (node (node (lf 104075) (lf 58820192) (lf 104075) (lf 104075)) (node (lf 8470687271) (lf 7261749530628154) (lf 8470687271) (lf 8470687271)) (node (lf 8599858840176788) (lf 6202225919532040) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 25579782195284) (lf 23665336356) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 8138259) (lf 8458288505067544) (lf 8138259) (lf 8138259)) (node (lf 25954184863) (lf 34141699136) (lf 25954184863) (lf 25954184863)) (node (lf 128735) (lf 8313701114325004) (lf 128735) (lf 128735)) (node (lf 17556546632894) (lf 24742228016) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 5155429569463331854) (lf 8950595645378590) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 54365831) (lf 55382024) (lf 54365831) (lf 54365831)) (node (lf 61196997) (lf 6484114020509710) (lf 61196997) (lf 61196997)) (node (lf 206151) (lf 16244131530812) (lf 206151) (lf 206151)))) (node (node (node (lf 51712645) (lf 16518888349726) (lf 51712645) (lf 51712645)) (node (lf 122559) (lf 7471893155181622) (lf 122559) (lf 122559)) (node (lf 8389164117101710) (lf 15349992946744) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 66970351) (lf 15966582919216) (lf 66970351) (lf 66970351))) (node (node (lf 41754247) (lf 12802238992408) (lf 41754247) (lf 41754247)) (node (lf 8739122713) (lf 8739905486232634) (lf 8739122713) (lf 8739122713)) (node (lf 108231) (lf 8314800089090056) (lf 108231) (lf 108231)) (node (lf 66974455) (lf 8177090014781476) (lf 66974455) (lf 66974455))) (node (node (lf 9857674860046344) (lf 8952244107526168) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 98881) (lf 30117249096) (lf 98881) (lf 98881)) (node (lf 58043085) (lf 8174063136557068) (lf 58043085) (lf 58043085)) (node (lf 198933) (lf 8317004481071152) (lf 198933) (lf 198933))) (node (node (lf 30249665177) (lf 8953894180286494) (lf 30249665177) (lf 30249665177)) (node (lf 28104298121) (lf 55384076) (lf 28104298121) (lf 28104298121)) (node (lf 61198023) (lf 12663458394126) (lf 61198023) (lf 61198023)) (node (lf 210263) (lf 8317830993846334) (lf 210263) (lf 210263)))) (node (node (node (lf 43848327) (lf 16518894641206) (lf 43848327) (lf 43848327)) (node (lf 29655601) (lf 26891292726) (lf 29655601) (lf 29655601)) (node (lf 15192072777) (lf 114236) (lf 15192072777) (lf 15192072777)) (node (lf 15195230769) (lf 31717382204) (lf 15195230769) (lf 15195230769))) (node (node (lf 18702438766600) (lf 7471614250740760) (lf 18702438766600) (lf 18702438766600)) (node (lf 50688665) (lf 34140126266) (lf 50688665) (lf 50688665)) (node (lf 31769177) (lf 8175436989231112) (lf 31769177) (lf 31769177)) (node (lf 33485083321) (lf 7331016079339558) (lf 33485083321) (lf 33485083321))) (node (node (lf 7612490269927560) (lf 17063668109342) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 25953923232) (lf 33339535436) (lf 25953923232) (lf 25953923232)) (node (lf 24202299617360) (lf 8597100238495756) (lf 24202299617360) (lf 24202299617360)) (node (lf 199973) (lf 31185227826) (lf 199973) (lf 199973))) (node (node (lf 7661178405) (lf 15418152481832) (lf 7661178405) (lf 7661178405)) (node (lf 20223499) (lf 55394364) (lf 20223499) (lf 20223499)) (node (lf 32407670473) (lf 22050523156) (lf 32407670473) (lf 32407670473)) (node (lf 199017) (lf 8390126299830352) (lf 199017) (lf 199017)))) (node (node (node (lf 4758337233296296964) (lf 14594751899712) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 48588437) (lf 8952248134058038) (lf 48588437) (lf 48588437)) (node (lf 16522794081484) (lf 62504558) (lf 16522794081484) (lf 16522794081484)) (node (lf 16593399697616) (lf 60899432) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 40184467) (lf 7050088977301528) (lf 40184467) (lf 40184467)) (node (lf 97855) (lf 8458431312731200) (lf 97855) (lf 97855)) (node (lf 47699) (lf 27952979976) (lf 47699) (lf 47699)) (node (lf 66975419) (lf 8317827772620838) (lf 66975419) (lf 66975419))) (node (node (lf 40708749) (lf 25005945886) (lf 40708749) (lf 40708749)) (node (lf 28641168005) (lf 32267886676) (lf 28641168005) (lf 28641168005)) (node (lf 124651) (lf 16786373244940) (lf 124651) (lf 124651)) (node (lf 210235) (lf 8317830188539960) (lf 210235) (lf 210235))) (node (node (lf 14107828777) (lf 14595394670632) (lf 14107828777) (lf 14107828777)) (node (lf 28105348749) (lf 16246159497252) (lf 28105348749) (lf 28105348749)) (node (lf 65920747) (lf 15962810120212) (lf 65920747) (lf 65920747)) (lf 205173)))) (node (node (node (node (lf 13351210519684) (lf 13424765463576) (lf 13351210519684) (lf 13351210519684)) (node (lf 90767) (lf 58769448) (lf 90767) (lf 90767)) (node (lf 6020685853485732934) (lf 16247773255728) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17074804303) (lf 12116950016038) (lf 17074804303) (lf 17074804303))) (node (node (lf 39437) (lf 66649123) (lf 39437) (lf 39437)) (node (lf 5588619561984085014) (lf 8739493169369146) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 45591) (lf 11291504691208) (lf 45591) (lf 45591)) (node (lf 33484557013) (lf 7331015810904100) (lf 33484557013) (lf 33484557013))) (node (node (lf 40185479) (lf 8458425944022040) (lf 40185479) (lf 40185479)) (node (lf 34276212383) (lf 8739769926326344) (lf 34276212383) (lf 34276212383)) (node (lf 108187) (lf 12665895284748) (lf 108187) (lf 108187)) (node (lf 205711) (lf 15966568216624) (lf 205711) (lf 205711))) (node (node (lf 7821947101064334) (lf 7895476791712798) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 14114132551) (lf 14522126453772) (lf 14114132551) (lf 14114132551)) (node (lf 62245541) (lf 14315163262990) (lf 62245541) (lf 62245541)) (node (lf 216393) (lf 16795500060732) (lf 216393) (lf 216393)))) (node (node (node (lf 43330181) (lf 26221245480) (lf 43330181) (lf 43330181)) (node (lf 62750351) (lf 25012237366) (lf 62750351) (lf 62750351)) (node (lf 21274189) (lf 58552376) (lf 21274189) (lf 21274189)) (node (lf 66969319) (lf 46219312) (lf 66969319) (lf 66969319))) (node (node (lf 14177456166022) (lf 14176633770008) (lf 14177456166022) (lf 14177456166022)) (node (lf 16255315481) (lf 8458842824288314) (lf 16255315481) (lf 16255315481)) (node (lf 126687) (lf 11425702497288) (lf 126687) (lf 126687)) (node (lf 64874167) (lf 31181557796) (lf 64874167) (lf 64874167))) (node (node (lf 21649239689) (lf 33325903896) (lf 21649239689) (lf 21649239689)) (node (lf 8740172337) (lf 33338486856) (lf 8740172337) (lf 8740172337)) (node (lf 48719) (lf 6485350702664716) (lf 48719) (lf 48719)) (node (lf 213273) (lf 8388197859500080) (lf 213273) (lf 213273))) (node (node (lf 26147) (lf 13768341875752) (lf 26147) (lf 26147)) (node (lf 29180138121) (lf 15349176627214) (lf 29180138121) (lf 29180138121)) (node (lf 64868007) (lf 24733315086) (lf 64868007) (lf 64868007)) (node (lf 207763) (lf 31188373566) (lf 207763) (lf 207763)))) (node (node (node (lf 52240007) (lf 17480967322678) (lf 52240007) (lf 52240007)) (node (lf 10770410849977362) (lf 7895480012938294) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 28105874121) (lf 58555454) (lf 28105874121) (lf 28105874121)) (node (lf 12955629020815408) (lf 15968461967422) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 13380115) (lf 24467500056) (lf 13380115) (lf 13380115)) (node (lf 17068248624280) (lf 7895069038252096) (lf 17068248624280) (lf 17068248624280)) (node (lf 31765017) (lf 13487288907784) (lf 31765017) (lf 31765017)) (node (lf 17144231350488) (lf 13078997006374) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 15482395) (lf 6767927609027614) (lf 15482395) (lf 15482395)) (node (lf 36419) (lf 28508203086) (lf 36419) (lf 36419)) (node (lf 15491736383648) (lf 12663189958668) (lf 15491736383648) (lf 15491736383648)) (node (lf 207143) (lf 15967641958456) (lf 207143) (lf 207143))) (node (node (lf 6587436553) (lf 17479744648232) (lf 6587436553) (lf 6587436553)) (node (lf 61710027) (lf 31730778220) (lf 61710027) (lf 61710027)) (node (lf 33481411273) (lf 6486038971179028) (lf 33481411273) (lf 33481411273)) (node (lf 200045) (lf 31998401616) (lf 200045) (lf 200045)))) (node (node (node (lf 13764332424324) (lf 17480969944128) (lf 13764332424324) (lf 13764332424324)) (node (lf 64317077) (lf 33333768246) (lf 64317077) (lf 64317077)) (node (lf 109267) (lf 11013942417416) (lf 109267) (lf 109267)) (node (lf 16593398636720) (lf 6203878945082404) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 40184453) (lf 8738938850148376) (lf 40184453) (lf 40184453)) (node (lf 8740695583) (lf 7895893671979072) (lf 8740695583) (lf 8740695583)) (node (lf 42571) (lf 31979527176) (lf 42571) (lf 42571)) (node (lf 130687) (lf 31718955046) (lf 130687) (lf 130687))) (node (node (lf 58010253) (lf 7261196016713758) (lf 58010253) (lf 58010253)) (node (lf 7473132551373956) (lf 8742247048732768) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 117349) (lf 25538100236) (lf 117349) (lf 117349)) (node (lf 213313) (lf 31186800696) (lf 213313) (lf 213313))) (node (node (lf 5335924988247820296) (lf 17481623703592) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 31864494789) (lf 15348109172774) (lf 31864494789) (lf 31864494789)) (node (lf 120523) (lf 25540197396) (lf 120523) (lf 120523)) (lf 213369))))) (node (node (node (node (node (lf 4650039322884967428) (lf 221561) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 12864013) (lf 17482160576552) (lf 12864013) (lf 12864013)) (node (lf 29715958413) (lf 14524551819312) (lf 29715958413) (lf 29715958413)) (node (lf 12814822679300172) (lf 31982672916) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 9364131710244875) (lf 52465731) (lf 9364131710244875) (lf 9364131710244875)) (node (lf 24742807700) (lf 7261199774810170) (lf 24742807700) (lf 24742807700)) (node (lf 6128983214411523140) (lf 9638996088840) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65922739) (lf 22323153956) (lf 65922739) (lf 65922739))) (node (node (lf 76421) (lf 7895063669542936) (lf 76421) (lf 76421)) (node (lf 17062196767) (lf 8741143242129472) (lf 17062196767) (lf 17062196767)) (node (lf 63003) (lf 6483701435210764) (lf 63003) (lf 63003)) (node (lf 13449173378055230) (lf 12668021796912) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 29568346252) (lf 8950045889560606) (lf 29568346252) (lf 29568346252)) (node (lf 20746823) (lf 34150087776) (lf 20746823) (lf 20746823)) (node (lf 28625477) (lf 8319473550413836) (lf 28625477) (lf 28625477)) (node (lf 222127) (lf 13494536666172) (lf 222127) (lf 222127)))) (node (node (node (lf 9705989) (lf 39880216) (lf 9705989) (lf 9705989)) (node (lf 50160271) (lf 65073192) (lf 50160271) (lf 50160271)) (node (lf 28105873039) (lf 55402544) (lf 28105873039) (lf 28105873039)) (node (lf 34288819947) (lf 43597862) (lf 34288819947) (lf 34288819947))) (node (node (lf 8134155) (lf 6766277536267288) (lf 8134155) (lf 8134155)) (node (lf 8668436978558118) (lf 8458293068470330) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 60951) (lf 15964429144072) (lf 60951) (lf 60951)) (node (lf 126583) (lf 14315683870756) (lf 126583) (lf 126583))) (node (node (lf 48053911) (lf 8458838260885528) (lf 48053911) (lf 48053911)) (node (lf 66944699) (lf 27701320776) (lf 66944699) (lf 66944699)) (node (lf 113245) (lf 42014732) (lf 113245) (lf 113245)) (node (lf 208137) (lf 7331429738380336) (lf 208137) (lf 208137))) (node (node (lf 42286745) (lf 8741138678726686) (lf 42286745) (lf 42286745)) (node (lf 14114132489) (lf 28356671500) (lf 14114132489) (lf 14114132489)) (node (lf 29151847) (lf 22048950286) (lf 29151847) (lf 29151847)) (node (lf 210255) (lf 16386939738172) (lf 210255) (lf 210255)))) (node (node (node (lf 3936775) (lf 34142485544) (lf 3936775) (lf 3936775)) (node (lf 29647401) (lf 7472305472045110) (lf 29647401) (lf 29647401)) (node (lf 25469519) (lf 31193878588) (lf 25469519) (lf 25469519)) (node (lf 15195757161) (lf 15967656661048) (lf 15195757161) (lf 15195757161))) (node (node (lf 21241353) (lf 39866392) (lf 21241353) (lf 21241353)) (node (lf 10985779033828392) (lf 30113579066) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 8670640303869078) (lf 12112897269768) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 127609) (lf 6486041387098150) (lf 127609) (lf 127609))) (node (node (lf 29167530633) (lf 13215362732062) (lf 29167530633) (lf 29167530633)) (node (lf 21998972465200) (lf 27702369356) (lf 21998972465200) (lf 21998972465200)) (node (lf 130783) (lf 12113434140684) (lf 130783) (lf 130783)) (node (lf 210207) (lf 31184703536) (lf 210207) (lf 210207))) (node (node (lf 10351220159693830) (lf 16517131430952) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 8177095005538440) (lf 15348104454164) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16270021193) (lf 26343933966) (lf 16270021193) (lf 16270021193)) (node (lf 218465) (lf 31726819396) (lf 218465) (lf 218465)))) (node (node (node (lf 6558215) (lf 16518895689786) (lf 6558215) (lf 6558215)) (node (lf 63794867) (lf 7895892329801782) (lf 63794867) (lf 63794867)) (node (lf 32405562063) (lf 60925544) (lf 32405562063) (lf 32405562063)) (node (lf 32409244369) (lf 51462212) (lf 32409244369) (lf 32409244369))) (node (node (lf 7400970914441363) (lf 7260782894543896) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 50165403) (lf 7895343916161088) (lf 50165403) (lf 50165403)) (node (lf 59093705) (lf 6909211901459464) (lf 59093705) (lf 59093705)) (node (lf 17143959761080) (lf 6909215927991334) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 41760403) (lf 8738252460682270) (lf 41760403) (lf 41760403)) (node (lf 11428729413) (lf 32266313806) (lf 11428729413) (lf 11428729413)) (node (lf 118501) (lf 24732790796) (lf 118501) (lf 118501)) (node (lf 205107) (lf 6909218343910456) (lf 205107) (lf 205107))) (node (node (lf 7663276581) (lf 15418957791272) (lf 7663276581) (lf 7663276581)) (node (lf 14651005509) (lf 15348108648484) (lf 14651005509) (lf 14651005509)) (node (lf 17074703682760) (lf 12664263700500) (lf 17074703682760) (lf 17074703682760)) (node (lf 207215) (lf 32810002536) (lf 207215) (lf 207215))))) (node (node (node (node (lf 99973) (lf 210303) (lf 99973) (lf 99973)) (node (lf 28598797) (lf 54041640) (lf 28598797) (lf 28598797)) (node (lf 7754883078391948) (lf 15349990849584) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 32274502884) (lf 22053681188) (lf 32274502884) (lf 32274502884))) (node (node (lf 53287563) (lf 17070130262094) (lf 53287563) (lf 53287563)) (node (lf 32797444244) (lf 25818595386) (lf 32797444244) (lf 32797444244)) (node (lf 8600134121530564) (lf 8594625800443912) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16271067733) (lf 7330466055086116) (lf 16271067733) (lf 16271067733))) (node (node (lf 77335) (lf 8950594840072216) (lf 77335) (lf 77335)) (node (lf 25954186911) (lf 32262643776) (lf 25954186911) (lf 25954186911)) (node (lf 113355) (lf 19095624716) (lf 113355) (lf 113355)) (node (lf 17557085609182) (lf 8175442357940272) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 10069198377858070) (lf 8458014432464926) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 60658375) (lf 15346490689544) (lf 60658375) (lf 60658375)) (node (lf 26511909) (lf 31712139276) (lf 26511909) (lf 26511909)) (node (lf 204101) (lf 49839164) (lf 204101) (lf 204101)))) (node (node (node (lf 37032581) (lf 13770109259806) (lf 37032581) (lf 37032581)) (node (lf 85647) (lf 7049680686969910) (lf 85647) (lf 85647)) (node (lf 7825252091006094) (lf 28368205880) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32409243343) (lf 13080364874800) (lf 32409243343) (lf 32409243343))) (node (node (lf 41754251) (lf 21246262296) (lf 41754251) (lf 41754251)) (node (lf 8668436843023510) (lf 7473268081597498) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111303) (lf 6485212726839304) (lf 111303) (lf 111303)) (node (lf 31780407) (lf 8316590553594916) (lf 31780407) (lf 31780407))) (node (node (lf 3361483273) (lf 8459662894612504) (lf 3361483273) (lf 3361483273)) (node (lf 34275683999) (lf 28506630216) (lf 34275683999) (lf 34275683999)) (node (lf 59095765) (lf 11288800413708) (lf 59095765) (lf 59095765)) (node (lf 216337) (lf 25547537456) (lf 216337) (lf 216337))) (node (node (lf 50676377) (lf 32253730846) (lf 50676377) (lf 50676377)) (node (lf 5912387943877872648) (lf 15971275296780) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 27037223) (lf 8597100506931214) (lf 27037223) (lf 27037223)) (node (lf 221519) (lf 64022588) (lf 221519) (lf 221519)))) (node (node (node (lf 18632199) (lf 14594749278262) (lf 18632199) (lf 18632199)) (node (lf 17064489) (lf 8950049110786102) (lf 17064489) (lf 17064489)) (node (lf 21273161) (lf 42556) (lf 21273161) (lf 21273161)) (node (lf 15195755057) (lf 26348652604) (lf 15195755057) (lf 15195755057))) (node (node (lf 21258765) (lf 7049401782529048) (lf 21258765) (lf 21258765)) (node (lf 25952611993) (lf 8953348182564922) (lf 25952611993) (lf 25952611993)) (node (lf 31765077) (lf 8315624722817032) (lf 31765077) (lf 31765077)) (node (lf 13237654830231608) (lf 8315628749348902) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 7612490269928596) (lf 14589757509662) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 25952608929) (lf 8952251086848076) (lf 25952608929) (lf 25952608929)) (node (lf 12391577405141072) (lf 8174887770284044) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 218399) (lf 31990012976) (lf 218399) (lf 218399))) (node (node (lf 60640903) (lf 13768878748712) (lf 60640903) (lf 60640903)) (node (lf 104011) (lf 29973626916) (lf 104011) (lf 104011)) (node (lf 6489413298765219880) (lf 31981100046) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 200035) (lf 8389851421921360) (lf 200035) (lf 200035)))) (node (node (node (lf 19149321) (lf 17480968371258) (lf 19149321) (lf 19149321)) (node (lf 32664022707) (lf 8459666921144374) (lf 32664022707) (lf 32664022707)) (node (lf 32405562057) (lf 16799286225004) (lf 32405562057) (lf 32405562057)) (node (lf 32408720049) (lf 16795511613520) (lf 32408720049) (lf 32408720049))) (node (node (lf 9716662359303172) (lf 8738526533284888) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 17205419664538) (lf 8950875086690368) (lf 17205419664538) (lf 17205419664538)) (node (lf 56988313) (lf 26342361096) (lf 56988313) (lf 56988313)) (node (lf 33355323) (lf 8387371883595814) (lf 33355323) (lf 33355323))) (node (node (lf 49100427) (lf 7049677465744414) (lf 49100427) (lf 49100427)) (node (lf 28642218693) (lf 34145369166) (lf 28642218693) (lf 28642218693)) (node (lf 120551) (lf 15961736378380) (lf 120551) (lf 120551)) (node (lf 214327) (lf 8387374299514936) (lf 214327) (lf 214327))) (node (node (lf 14107824677) (lf 17480549957672) (lf 14107824677) (lf 14107824677)) (node (lf 5984022775292528652) (lf 15349987703844) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65919723) (lf 24734887956) (lf 65919723) (lf 65919723)) (lf 218023)))) (node (node (node (node (lf 75403) (lf 217471) (lf 75403) (lf 75403)) (node (lf 28604941) (lf 55617576) (lf 28604941) (lf 28604941)) (node (lf 8318658068973708) (lf 15352406777904) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 32274499788) (lf 15964972306468) (lf 32274499788) (lf 32274499788))) (node (node (lf 72205) (lf 63014512) (lf 72205) (lf 72205)) (node (lf 8470160935) (lf 7472855764734010) (lf 8470160935) (lf 8470160935)) (node (lf 8600133718083732) (lf 19094576136) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33484564181) (lf 23933772836) (lf 33484564181) (lf 33484564181))) (node (node (lf 14433815) (lf 8739763483875352) (lf 14433815) (lf 14433815)) (node (lf 34276212407) (lf 7262026287585352) (lf 34276212407) (lf 34276212407)) (node (lf 114331) (lf 19900934156) (lf 114331) (lf 114331)) (node (lf 8989227831901374) (lf 13080339183664) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 21650812559) (lf 7895339352758302) (lf 21650812559) (lf 21650812559)) (node (lf 60657287) (lf 58527752) (lf 60657287) (lf 60657287)) (node (lf 61196965) (lf 11291506264078) (lf 61196965) (lf 61196965)) (node (lf 209223) (lf 16793889441852) (lf 209223) (lf 209223)))) (node (node (node (lf 39131781) (lf 51199006) (lf 39131781) (lf 39131781)) (node (lf 122511) (lf 7894105623393334) (lf 122511) (lf 122511)) (node (lf 107089) (lf 15972897443896) (lf 107089) (lf 107089)) (node (lf 63299279) (lf 16241460828208) (lf 63299279) (lf 63299279))) (node (node (lf 27824823943) (lf 13214557425688) (lf 27824823943) (lf 27824823943)) (node (lf 16257413687) (lf 27697650746) (lf 16257413687) (lf 16257413687)) (node (lf 126675) (lf 22047377416) (lf 126675) (lf 126675)) (node (lf 65400551) (lf 8317827504185380) (lf 65400551) (lf 65400551))) (node (node (lf 9857679021583380) (lf 8742237385056280) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8740698681) (lf 8742243827507272) (lf 8740698681) (lf 8740698681)) (node (lf 113365) (lf 8314800625960972) (lf 113365) (lf 113365)) (node (lf 205077) (lf 26352846896) (lf 205077) (lf 205077))) (node (node (lf 15418974878872) (lf 34132786206) (lf 15418974878872) (lf 15418974878872)) (node (lf 31325523593) (lf 29972569102) (lf 31325523593) (lf 31325523593)) (node (lf 61197991) (lf 6908800389902350) (lf 61197991) (lf 61197991)) (node (lf 214359) (lf 27967135806) (lf 214359) (lf 214359)))) (node (node (node (lf 52236935) (lf 47737891) (lf 52236935) (lf 52236935)) (node (lf 63275697) (lf 8950598866604086) (lf 63275697) (lf 63275697)) (node (lf 25469513) (lf 14527776727102) (lf 25469513) (lf 25469513)) (node (lf 15195218481) (lf 81980) (lf 15195218481) (lf 15195218481))) (node (node (lf 18702447680524) (lf 7893826718952472) (lf 18702447680524) (lf 18702447680524)) (node (lf 65372857) (lf 7191381591232576) (lf 65372857) (lf 65372857)) (node (lf 25473561) (lf 8316174478635016) (lf 25473561) (lf 25473561)) (node (lf 33484559065) (lf 8175441015762982) (lf 33484559065) (lf 33484559065))) (node (node (lf 79387) (lf 41439262) (lf 79387) (lf 79387)) (node (lf 25953919136) (lf 8953900354302028) (lf 25953919136) (lf 25953919136)) (node (lf 30255981217) (lf 23659044876) (lf 30255981217) (lf 30255981217)) (node (lf 208165) (lf 13081412925496) (lf 208165) (lf 208165))) (node (node (lf 5513169417) (lf 16517668303912) (lf 5513169417) (lf 5513169417)) (node (lf 54368971) (lf 58540092) (lf 54368971) (lf 54368971)) (node (lf 33481412297) (lf 11427313110036) (lf 33481412297) (lf 33481412297)) (node (lf 201065) (lf 8601232533936208) (lf 201065) (lf 201065)))) (node (node (node (lf 27017941639) (lf 15419385626688) (lf 27017941639) (lf 27017941639)) (node (lf 64320179) (lf 8742241411588150) (lf 64320179) (lf 64320179)) (node (lf 16522794081480) (lf 64071284) (lf 16522794081480) (lf 16522794081480)) (node (lf 16593399697584) (lf 61948012) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 40184467) (lf 7190826466705432) (lf 40184467) (lf 40184467)) (node (lf 8740697655) (lf 8739906291539008) (lf 8740697655) (lf 8740697655)) (node (lf 47691) (lf 8319473013542920) (lf 47691) (lf 47691)) (node (lf 65922747) (lf 8599302751428646) (lf 65922747) (lf 65922747))) (node (node (lf 42281613) (lf 8949633572697118) (lf 42281613) (lf 42281613)) (node (lf 30791801541) (lf 8953351672225876) (lf 30791801541) (lf 30791801541)) (node (lf 120515) (lf 36730892) (lf 120515) (lf 120515)) (node (lf 198973) (lf 8599305167347768) (lf 198973) (lf 198973))) (node (node (lf 14105727497) (lf 15420031537192) (lf 14105727497) (lf 14105727497)) (node (lf 31863445189) (lf 16247770109988) (lf 31863445189) (lf 31863445189)) (node (lf 62772939) (lf 16237689075732) (lf 62772939) (lf 62772939)) (lf 207221)))) (node (node (node (node (lf 3412485) (lf 13425302336536) (lf 3412485) (lf 3412485)) (node (lf 122545) (lf 17484844941352) (lf 122545) (lf 122545)) (node (lf 6020121941324106766) (lf 16383601597488) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17074802255) (lf 12666705834022) (lf 17074802255) (lf 17074802255))) (node (node (lf 53811851) (lf 66649155) (lf 53811851) (lf 53811851)) (node (lf 24878343847) (lf 26892341306) (lf 24878343847) (lf 24878343847)) (node (lf 42519) (lf 12116138418184) (lf 42519) (lf 42519)) (node (lf 65399525) (lf 8175440747327524) (lf 65399525) (lf 65399525))) (node (node (lf 48050839) (lf 8739900922829848) (lf 48050839) (lf 48050839)) (node (lf 50165431) (lf 27432884296) (lf 50165431) (lf 50165431)) (node (lf 128715) (lf 21511567372) (lf 128715) (lf 128715)) (node (lf 206083) (lf 16241447172144) (lf 206083) (lf 206083))) (node (node (lf 7824008820896918) (lf 27690310686) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 14112034313) (lf 14523468636172) (lf 14112034313) (lf 14112034313)) (node (lf 64342725) (lf 16239308625934) (lf 64342725) (lf 64342725)) (node (lf 211277) (lf 54566972) (lf 211277) (lf 211277)))) (node (node (node (lf 51718789) (lf 26894700584) (lf 51718789) (lf 51718789)) (node (lf 16380783053966) (lf 8949636793922614) (lf 16380783053966) (lf 16380783053966)) (node (lf 13040393801) (lf 29980392508) (lf 13040393801) (lf 13040393801)) (node (lf 62770895) (lf 14317583900722) (lf 62770895) (lf 62770895))) (node (node (lf 3938825) (lf 14588952203288) (lf 3938825) (lf 3938825)) (node (lf 8739115545) (lf 28502960186) (lf 8739115545) (lf 8739115545)) (node (lf 114327) (lf 8174200038640648) (lf 114327) (lf 114327)) (node (lf 66973415) (lf 8390120394250276) (lf 66973415) (lf 66973415))) (node (node (lf 24870465161) (lf 8953893374980120) (lf 24870465161) (lf 24870465161)) (node (lf 11263474171670576) (lf 8953899817431112) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 65119) (lf 11426239368204) (lf 65119) (lf 65119)) (node (lf 214297) (lf 27963465776) (lf 214297) (lf 214297))) (node (node (lf 84517) (lf 14043220831272) (lf 84517) (lf 84517)) (node (lf 31327621769) (lf 16246153730062) (lf 31327621769) (lf 31327621769)) (node (lf 60657319) (lf 16236883769358) (lf 60657319) (lf 60657319)) (node (lf 211297) (lf 31725246526) (lf 211297) (lf 211297)))) (node (node (node (lf 43855495) (lf 13426116558906) (lf 43855495) (lf 43855495)) (node (lf 10774259678340642) (lf 8458429970553910) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 30253883085) (lf 16797534316612) (lf 30253883085) (lf 30253883085)) (node (lf 12955628752379952) (lf 16243339876414) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 39660179) (lf 8949357889481752) (lf 39660179) (lf 39660179)) (node (lf 95803) (lf 8739493974675520) (lf 95803) (lf 95803)) (node (lf 59093717) (lf 15961199507464) (lf 59093717) (lf 59093717)) (node (lf 17144231350456) (lf 13491315439654) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 81563) (lf 7049402587835422) (lf 81563) (lf 81563)) (node (lf 101059) (lf 8459670142369870) (lf 101059) (lf 101059)) (node (lf 15491736379552) (lf 6908800121466892) (lf 15491736379552) (lf 15491736379552)) (node (lf 208167) (lf 16242520913976) (lf 208167) (lf 208167))) (node (node (lf 14105727527) (lf 13769684058152) (lf 14105727527) (lf 14105727527)) (node (lf 54367883) (lf 31733923948) (lf 54367883) (lf 54367883)) (node (lf 33483510473) (lf 12114507882516) (lf 33483510473) (lf 33483510473)) (node (lf 203117) (lf 32803711056) (lf 203117) (lf 203117)))) (node (node (node (lf 26879528068) (lf 14045667956808) (lf 26879528068) (lf 26879528068)) (node (lf 48581269) (lf 8953897401511990) (lf 48581269) (lf 48581269)) (node (lf 108227) (lf 5779876012365832) (lf 108227) (lf 108227)) (node (lf 16593130201264) (lf 6485353923890212) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 78485) (lf 25809682456) (lf 78485) (lf 78485)) (node (lf 17062723127) (lf 8740318608402496) (lf 17062723127) (lf 17062723127)) (node (lf 63059) (lf 32784836616) (lf 63059) (lf 63059)) (node (lf 17077952063) (lf 32792700966) (lf 17077952063) (lf 17077952063))) (node (node (lf 21515282572) (lf 7472302250819614) (lf 21515282572) (lf 21515282572)) (node (lf 8036082504795268) (lf 32271032416) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28627557) (lf 8316999649232908) (lf 28627557) (lf 28627557)) (node (lf 215361) (lf 31723673656) (lf 215361) (lf 215361))) (node (node (lf 95883) (lf 15420568410152) (lf 95883) (lf 95883)) (node (lf 28105345677) (lf 15349182918694) (lf 28105345677) (lf 28105345677)) (node (lf 121453) (lf 26345506836) (lf 121453) (lf 121453)) (lf 214393))))) (node (node (node (node (node (lf 69253) (lf 199555) (lf 69253) (lf 69253)) (node (lf 28598821) (lf 15420836846632) (lf 28598821) (lf 28598821)) (node (lf 31863442061) (lf 15349185540144) (lf 31863442061) (lf 31863442061)) (node (lf 32408721101) (lf 11429486808100) (lf 32408721101) (lf 32408721101))) (node (node (lf 37558923) (lf 52528712) (lf 37558923) (lf 37558923)) (node (lf 32797451428) (lf 7472306008916026) (lf 32797451428) (lf 32797451428)) (node (lf 6128138514200037396) (lf 6694669693491208) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8813030826419378) (lf 6486041118662692) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 55913093) (lf 8458013627158552) (lf 55913093) (lf 55913093)) (node (lf 17062194719) (lf 30115151936) (lf 17062194719) (lf 17062194719)) (node (lf 6237280849675981850) (lf 9776971914252) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6885977045520137278) (lf 6697698719199280) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 29569919116) (lf 7191377027829790) (lf 29569919116) (lf 29569919116)) (node (lf 27038279) (lf 33348972656) (lf 27038279) (lf 27038279)) (node (lf 28625445) (lf 31175266316) (lf 28625445) (lf 28625445)) (node (lf 198981) (lf 15968447265852) (lf 198981) (lf 198981)))) (node (node (node (lf 9710085) (lf 51195928) (lf 9710085) (lf 9710085)) (node (lf 62750385) (lf 17488066179112) (lf 62750385) (lf 62750385)) (node (lf 32132931271) (lf 58548272) (lf 32132931271) (lf 32132931271)) (node (lf 32409245391) (lf 12255731147824) (lf 32409245391) (lf 32409245391))) (node (node (lf 20717067) (lf 7047752515075096) (lf 20717067) (lf 20717067)) (node (lf 8668436978558102) (lf 8739768047278138) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 6165082517612825622) (lf 42012680) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 31780467) (lf 15964957603876) (lf 31780467) (lf 31780467))) (node (node (lf 48049799) (lf 8740313239693336) (lf 48049799) (lf 48049799)) (node (lf 34275686047) (lf 8951013599386696) (lf 34275686047) (lf 34275686047)) (node (lf 25475669) (lf 5851894561392652) (lf 25475669) (lf 25475669)) (node (lf 216331) (lf 8175854674803760) (lf 216331) (lf 216331))) (node (node (lf 50676383) (lf 30106239006) (lf 50676383) (lf 50676383)) (node (lf 5912387943877872708) (lf 29967284236) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 27577927) (lf 6907563439311886) (lf 27577927) (lf 27577927)) (node (lf 213327) (lf 16799258171452) (lf 213327) (lf 213327)))) (node (node (node (lf 10228231) (lf 13425310200886) (lf 10228231) (lf 10228231)) (node (lf 33329) (lf 7894517940256822) (lf 33329) (lf 33329)) (node (lf 29663823) (lf 31730751548) (lf 29663823) (lf 29663823)) (node (lf 15195757137) (lf 16242534570040) (lf 15195757137) (lf 15195757137))) (node (node (lf 21258767) (lf 17475181236248) (lf 21258767) (lf 21258767)) (node (lf 50688695) (lf 8952248670928954) (lf 50688695) (lf 50688695)) (node (lf 111193) (lf 6908249828777992) (lf 111193) (lf 111193)) (node (lf 16271594041) (lf 12116923801638) (lf 16271594041) (lf 16271594041))) (node (node (lf 29173822089) (lf 13765120643102) (lf 29173822089) (lf 29173822089)) (node (lf 25954185905) (lf 28507678796) (lf 25954185905) (lf 25954185905)) (node (lf 114335) (lf 6697144131543052) (lf 114335) (lf 114335)) (node (lf 213279) (lf 8390122004863024) (lf 213279) (lf 213279))) (node (node (lf 10351222038742022) (lf 17066889341992) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8177644761352328) (lf 28358768660) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16270021161) (lf 8317824551395342) (lf 16270021161) (lf 16270021161)) (node (lf 220075) (lf 31995255876) (lf 220075) (lf 220075)))) (node (node (node (lf 6558213) (lf 48788515) (lf 6558213) (lf 6558213)) (node (lf 49112723) (lf 8458842287417398) (lf 49112723) (lf 49112723)) (node (lf 30253882057) (lf 60931688) (lf 30253882057) (lf 30253882057)) (node (lf 32409244337) (lf 15970877886544) (lf 32409244337) (lf 32409244337))) (node (node (lf 76309) (lf 7471889128649752) (lf 76309) (lf 76309)) (node (lf 65896123) (lf 8458293873776704) (lf 65896123) (lf 65896123)) (node (lf 65389273) (lf 8316586795498504) (lf 65389273) (lf 65389273)) (node (lf 128635) (lf 8316590822030374) (lf 128635) (lf 128635))) (node (node (lf 41760395) (lf 24469072926) (lf 41760395) (lf 41760395)) (node (lf 5840188786643076100) (lf 8953350866919502) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120549) (lf 13075507345420) (lf 120549) (lf 120549)) (node (lf 207155) (lf 8316593237949496) (lf 207155) (lf 207155))) (node (node (lf 6587435529) (lf 16518473613352) (lf 6587435529) (lf 6587435529)) (node (lf 10891856397) (lf 15349182394404) (lf 10891856397) (lf 10891856397)) (node (lf 17074703681736) (lf 7331013663420436) (lf 17074703681736) (lf 17074703681736)) (node (lf 209263) (lf 32005741676) (lf 209263) (lf 209263))))) (node (node (node (node (lf 71303) (lf 211867) (lf 71303) (lf 71303)) (node (lf 16009741) (lf 17482429013032) (lf 16009741) (lf 16009741)) (node (lf 8317833031813260) (lf 14526162438192) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 16524545476812) (lf 13078754262052) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 73355) (lf 54101582) (lf 73355) (lf 73355)) (node (lf 93751) (lf 8950049647657018) (lf 93751) (lf 93751)) (node (lf 7755433910044820) (lf 18826139656) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 13096848487663700) (lf 8174890991509540) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 8139287) (lf 7262019845134360) (lf 8139287) (lf 8139287)) (node (lf 34276212411) (lf 33336389696) (lf 34276212411) (lf 34276212411)) (node (lf 128733) (lf 6202638773266444) (lf 128733) (lf 128733)) (node (lf 17557085600958) (lf 8316179847344176) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 10069198377858062) (lf 8739489411272734) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 52792967) (lf 15346759126024) (lf 52792967) (lf 52792967)) (node (lf 62247653) (lf 32785885196) (lf 62247653) (lf 62247653)) (node (lf 206149) (lf 14319978842172) (lf 206149) (lf 206149)))) (node (node (node (lf 39129733) (lf 14594742986782) (lf 39129733) (lf 39129733)) (node (lf 122535) (lf 7190418176373814) (lf 122535) (lf 122535)) (node (lf 8389164252632206) (lf 29978818616) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 63299303) (lf 13492681738288) (lf 63299303) (lf 63299303))) (node (node (lf 27824823947) (lf 8947708622027800) (lf 27824823947) (lf 27824823947)) (node (lf 94777) (lf 7895480549809210) (lf 94777) (lf 94777)) (node (lf 126681) (lf 11288263542792) (lf 126681) (lf 126681)) (node (lf 33353271) (lf 25544391716) (lf 33353271) (lf 33353271))) (node (node (lf 7656974857) (lf 8741137873420312) (lf 7656974857) (lf 7656974857)) (node (lf 66944671) (lf 8459669337063496) (lf 66944671) (lf 66944671)) (node (lf 59095757) (lf 6696319497816076) (lf 59095757) (lf 59095757)) (node (lf 218385) (lf 7331842055243824) (lf 218385) (lf 218385))) (node (node (lf 59064985) (lf 8953344424468510) (lf 59064985) (lf 59064985)) (node (lf 5912387943877871624) (lf 16246153205772) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62771943) (lf 23659569166) (lf 62771943) (lf 62771943)) (node (lf 212309) (lf 8176268870715454) (lf 212309) (lf 212309)))) (node (node (node (lf 37556871) (lf 16517131430947) (lf 37556871) (lf 37556871)) (node (lf 15183667753) (lf 7472855227863094) (lf 15183667753) (lf 15183667753)) (node (lf 25469517) (lf 108092) (lf 25469517) (lf 25469517)) (node (lf 15195742769) (lf 27959271484) (lf 15195742769) (lf 15195742769))) (node (node (lf 21258761) (lf 7190139271932952) (lf 21258761) (lf 21258761)) (node (lf 33470902967) (lf 33334816826) (lf 33470902967) (lf 33470902967)) (node (lf 23374361) (lf 23657996296) (lf 23374361) (lf 23374361)) (node (lf 13237654827085880) (lf 23665860646) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 7612489329617032) (lf 15414394376222) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 13288408703136) (lf 32265789516) (lf 13288408703136) (lf 13288408703136)) (node (lf 24202299619416) (lf 8315625259687948) (lf 24202299619416) (lf 24202299619416)) (node (lf 220447) (lf 32795322416) (lf 220447) (lf 220447))) (node (node (lf 30917873286) (lf 14181197181992) (lf 30917873286) (lf 30917873286)) (node (lf 20748875) (lf 29976772656) (lf 20748875) (lf 20748875)) (node (lf 6489131342348980264) (lf 12116141563924) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 204131) (lf 8600957656027216) (lf 204131) (lf 204131)))) (node (node (node (lf 19157513) (lf 13770118172736) (lf 19157513) (lf 19157513)) (node (lf 16655125669522) (lf 8741141899952182) (lf 16655125669522) (lf 16655125669522)) (node (lf 15421268400328) (lf 61974124) (lf 15421268400328) (lf 15421268400328)) (node (lf 32408707761) (lf 54607952) (lf 32408707761) (lf 32408707761))) (node (node (lf 18977855382532) (lf 25004373016) (lf 18977855382532) (lf 18977855382532)) (node (lf 17070651) (lf 7473268886903872) (lf 17070651) (lf 17070651)) (node (lf 65385113) (lf 8177086256685064) (lf 65385113) (lf 65385113)) (node (lf 66975475) (lf 26350225446) (lf 66975475) (lf 66975475))) (node (node (lf 42284693) (lf 7894102402167838) (lf 42284693) (lf 42284693)) (node (lf 30789702341) (lf 8741145926484052) (lf 30789702341) (lf 30789702341)) (node (lf 124647) (lf 16236615333900) (lf 124647) (lf 124647)) (node (lf 219447) (lf 8598480533620792) (lf 219447) (lf 219447))) (node (node (lf 14103628297) (lf 14045636759592) (lf 14103628297) (lf 14103628297)) (node (lf 5984586550283113484) (lf 15352403632164) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62248651) (lf 13076581087252) (lf 62248651) (lf 62248651)) (lf 219505)))) (node (node (node (node (lf 99979) (lf 219519) (lf 99979) (lf 99979)) (node (lf 90791) (lf 17483234322472) (lf 90791) (lf 90791)) (node (lf 106063) (lf 15972895346736) (lf 106063) (lf 106063)) (node (lf 122479) (lf 16239850215460) (lf 122479) (lf 122479))) (node (node (lf 6667) (lf 17487010528368) (lf 6667) (lf 6667)) (node (lf 5588619561984091158) (lf 7895068232945722) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 45639) (lf 10188751906824) (lf 45639) (lf 45639)) (node (lf 65399539) (lf 12666411184164) (lf 65399539) (lf 65399539))) (node (node (lf 40185491) (lf 27420301336) (lf 40185491) (lf 40185491)) (node (lf 50691743) (lf 7895344989902920) (lf 50691743) (lf 50691743)) (node (lf 108235) (lf 11291505739788) (lf 108235) (lf 108235)) (node (lf 197891) (lf 13492657616944) (lf 197891) (lf 197891))) (node (node (lf 25677872791) (lf 8739764289181726) (lf 25677872791) (lf 25677872791)) (node (lf 8106588688450694) (lf 14521858017292) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64346853) (lf 12116139991054) (lf 64346853) (lf 64346853)) (node (lf 213321) (lf 51415100) (lf 213321) (lf 213321)))) (node (node (node (lf 43326085) (lf 17480961031198) (lf 43326085) (lf 43326085)) (node (lf 62750375) (lf 8457055581008950) (lf 62750375) (lf 62750375)) (node (lf 10892384841) (lf 16246164740152) (lf 10892384841) (lf 10892384841)) (node (lf 66969323) (lf 16378899782704) (lf 66969323) (lf 66969323))) (node (node (lf 54337159) (lf 13764315336728) (lf 54337159) (lf 54337159)) (node (lf 7664849433) (lf 8951011720338490) (lf 7664849433) (lf 7664849433)) (node (lf 108183) (lf 6203875186985992) (lf 108183) (lf 108183)) (node (lf 65400503) (lf 27960320036) (lf 65400503) (lf 65400503))) (node (node (lf 9857679021583368) (lf 32252157976) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8740698673) (lf 32264740936) (lf 8740698673) (lf 8740698673)) (node (lf 113357) (lf 8385169370662924) (lf 113357) (lf 113357)) (node (lf 206101) (lf 8177091625394224) (lf 206101) (lf 206101))) (node (node (lf 18979) (lf 12806265531432) (lf 18979) (lf 18979)) (node (lf 28104297097) (lf 15346760698894) (lf 28104297097) (lf 28104297097)) (node (lf 64872167) (lf 8316175283941390) (lf 64872167) (lf 64872167)) (node (lf 218455) (lf 8319480261300286) (lf 218455) (lf 218455)))) (node (node (node (lf 39657095) (lf 47744566) (lf 39657095) (lf 39657095)) (node (lf 63013041) (lf 7895342573983798) (lf 63013041) (lf 63013041)) (node (lf 29663817) (lf 16246166313022) (lf 29663817) (lf 29663817)) (node (lf 15194169905) (lf 13494560786494) (lf 15194169905) (lf 15194169905))) (node (node (lf 18702447680520) (lf 8456776676568088) (lf 18702447680520) (lf 18702447680520)) (node (lf 65368729) (lf 7261750335934528) (lf 65368729) (lf 65368729)) (node (lf 31765065) (lf 24731742216) (lf 31765065) (lf 31765065)) (node (lf 33484559033) (lf 8316178505166886) (lf 33484559033) (lf 33484559033))) (node (node (lf 8140307) (lf 17475986542622) (lf 8140307) (lf 8140307)) (node (lf 25952346272) (lf 34144844876) (lf 25952346272) (lf 25952346272)) (node (lf 15491736383696) (lf 12250873095180) (lf 15491736383696) (lf 15491736383696)) (node (lf 197927) (lf 13493731358776) (lf 197927) (lf 197927))) (node (node (lf 14103629349) (lf 17067426214952) (lf 14103629349) (lf 14103629349)) (node (lf 61709003) (lf 28374548560) (lf 61709003) (lf 61709003)) (node (lf 33483510501) (lf 7329776712829972) (lf 33483510501) (lf 33483510501)) (node (lf 209257) (lf 31729965136) (lf 209257) (lf 209257)))) (node (node (node (lf 27017941637) (lf 16518897262656) (lf 27017941637) (lf 27017941637)) (node (lf 47008405) (lf 32260022326) (lf 47008405) (lf 47008405)) (node (lf 16522794080456) (lf 5005819820644360) (lf 16522794080456) (lf 16522794080456)) (node (lf 8495820645179568) (lf 62472302) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 76435) (lf 7261195211407384) (lf 76435) (lf 76435)) (node (lf 8740697631) (lf 27699223616) (lf 8740697631) (lf 8740697631)) (node (lf 63069) (lf 31174217736) (lf 63069) (lf 63069)) (node (lf 65918651) (lf 27960844326) (lf 65918651) (lf 65918651))) (node (node (lf 58016405) (lf 7050089782607902) (lf 58016405) (lf 58016405)) (node (lf 28642216581) (lf 33341632596) (lf 28642216581) (lf 28642216581)) (node (lf 124611) (lf 7331424906542092) (lf 124611) (lf 124611)) (node (lf 209815) (lf 27965562936) (lf 209815) (lf 209815))) (node (node (lf 14107824649) (lf 17069305270312) (lf 14107824649) (lf 14107824649)) (node (lf 27567950477) (lf 55396388) (lf 27567950477) (lf 27567950477)) (node (lf 122603) (lf 38828052) (lf 122603) (lf 122603)) (lf 203659)))) (node (node (node (node (lf 5509637) (lf 13426107645976) (lf 5509637) (lf 5509637)) (node (lf 50160295) (lf 17074673999912) (lf 50160295) (lf 50160295)) (node (lf 6020685853485732878) (lf 16385212210224) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12886153900119142) (lf 22322116646) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 53811845) (lf 66684542) (lf 53811845) (lf 53811845)) (node (lf 25684176551) (lf 8950599403475002) (lf 25684176551) (lf 25684176551)) (node (lf 48663) (lf 12665894236168) (lf 48663) (lf 48663)) (node (lf 65399509) (lf 8316178236731428) (lf 65399509) (lf 65399509))) (node (node (lf 41758355) (lf 27688737816) (lf 41758355) (lf 41758355)) (node (lf 25684700831) (lf 8950876160432200) (lf 25684700831) (lf 25684700831)) (node (lf 104091) (lf 13078212148236) (lf 104091) (lf 104091)) (node (lf 207763) (lf 16378886649904) (lf 207763) (lf 207763))) (node (node (lf 7824008820896910) (lf 8951007962242078) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 14114132549) (lf 15348102357004) (lf 14114132549) (lf 14114132549)) (node (lf 64342693) (lf 42015758) (lf 64342693) (lf 64342693)) (node (lf 212301) (lf 16248963387452) (lf 212301) (lf 212301)))) (node (node (node (lf 51726981) (lf 30115938344) (lf 51726981) (lf 51726981)) (node (lf 90673) (lf 7050093003833398) (lf 90673) (lf 90673)) (node (lf 15187877449) (lf 28371355708) (lf 15187877449) (lf 15187877449)) (node (lf 66969295) (lf 24738035768) (lf 66969295) (lf 66969295))) (node (node (lf 12852749) (lf 15413589069848) (lf 12852749) (lf 12852749)) (node (lf 16257413673) (lf 8951424037201978) (lf 16257413673) (lf 16257413673)) (node (lf 126663) (lf 8314937528044552) (lf 126663) (lf 126663)) (node (lf 66973367) (lf 31718430756) (lf 66973367) (lf 66973367))) (node (node (lf 21649238665) (lf 34131213336) (lf 21649238665) (lf 21649238665)) (node (lf 21998972991544) (lf 34143796296) (lf 21998972991544) (lf 21998972991544)) (node (lf 48671) (lf 8314938064915468) (lf 48671) (lf 48671)) (node (lf 217369) (lf 8319478382252080) (lf 217369) (lf 217369))) (node (node (lf 10280713976038404) (lf 14180660309032) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 31329718921) (lf 16385203297294) (lf 31329718921) (lf 31329718921)) (node (lf 8671741968485542) (lf 16786641680398) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 213345) (lf 32798992446) (lf 213345) (lf 213345)))) (node (node (node (lf 52252295) (lf 13770116599866) (lf 52252295) (lf 52252295)) (node (lf 10774259677545490) (lf 8739904949361718) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 32401366733) (lf 55412804) (lf 32401366733) (lf 32401366733)) (node (lf 32409246441) (lf 49889342) (lf 32409246441) (lf 32409246441))) (node (node (lf 47000211) (lf 6768201681630232) (lf 47000211) (lf 47000211)) (node (lf 8471737907) (lf 26893914176) (lf 8471737907) (lf 8471737907)) (node (lf 56994505) (lf 16236078462984) (lf 56994505) (lf 56994505)) (node (lf 17144231342264) (lf 15965226039334) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 79507) (lf 7260508821941278) (lf 79507) (lf 79507)) (node (lf 102083) (lf 30118821966) (lf 102083) (lf 102083)) (node (lf 15491735330976) (lf 7331012589678604) (lf 15491735330976) (lf 15491735330976)) (node (lf 216361) (lf 16379960391736) (lf 216361) (lf 216361))) (node (node (lf 7661178377) (lf 14044563013672) (lf 7661178377) (lf 7661178377)) (node (lf 8247326714725514) (lf 114336) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8742248285587656) (lf 8174888844025876) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 207213) (lf 8390129521055848) (lf 207213) (lf 207213)))) (node (node (node (lf 13764332424324) (lf 14595423774792) (lf 13764332424324) (lf 13764332424324)) (node (lf 64320165) (lf 34139077686) (lf 64320165) (lf 64320165)) (node (lf 124627) (lf 6202088480577544) (lf 124627) (lf 124627)) (node (lf 30729779) (lf 11429460593700) (lf 30729779) (lf 30729779))) (node (node (lf 55915157) (lf 7191376222523416) (lf 55915157) (lf 55915157)) (node (lf 17062723103) (lf 28504533056) (lf 17062723103) (lf 17062723103)) (node (lf 42523) (lf 11014211902476) (lf 42523) (lf 42523)) (node (lf 13449173917031518) (lf 12255704933424) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 15139800164492) (lf 7894514719031326) (lf 15139800164492) (lf 15139800164492)) (node (lf 8036632260609156) (lf 8953353282838624) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30724709) (lf 26343409676) (lf 30724709) (lf 30724709)) (node (lf 217409) (lf 8601366751665208) (lf 217409) (lf 217409))) (node (node (lf 120507) (lf 16520084232232) (lf 120507) (lf 120507)) (node (lf 29717011085) (lf 28363487270) (lf 29717011085) (lf 29717011085)) (node (lf 15195231821) (lf 27956125716) (lf 15195231821) (lf 15195231821)) (lf 215971))))) (node (node (node (node (node (lf 71301) (lf 201607) (lf 71301) (lf 71301)) (node (lf 16015885) (lf 16520352668712) (lf 16015885) (lf 16015885)) (node (lf 31867640461) (lf 28366108720) (lf 31867640461) (lf 31867640461)) (node (lf 32408718029) (lf 12116681580580) (lf 32408718029) (lf 32408718029))) (node (node (lf 40704651) (lf 53577292) (lf 40704651) (lf 40704651)) (node (lf 32797451412) (lf 7894518477127738) (lf 32797451412) (lf 32797451412)) (node (lf 6128983214411523092) (lf 6905775927597064) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 125557) (lf 12116655366180) (lf 125557) (lf 125557))) (node (node (lf 109205) (lf 8739488605966360) (lf 109205) (lf 109205)) (node (lf 25954186935) (lf 8952249476235328) (lf 25954186935) (lf 25954186935)) (node (lf 114397) (lf 7328126371634188) (lf 114397) (lf 114397)) (node (lf 34291445487) (lf 6908804953305136) (lf 34291445487) (lf 34291445487))) (node (node (lf 81439) (lf 7472852006637598) (lf 81439) (lf 81439)) (node (lf 5876288089845695494) (lf 34154282096) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 30722629) (lf 8390117173024780) (lf 30722629) (lf 30722629)) (node (lf 200005) (lf 16243326221372) (lf 200005) (lf 200005)))) (node (node (node (lf 18098693) (lf 13424767036446) (lf 18098693) (lf 18098693)) (node (lf 62743183) (lf 66649128) (lf 62743183) (lf 62743183)) (node (lf 32132931215) (lf 28366633010) (lf 32132931215) (lf 32132931215)) (node (lf 63299307) (lf 12668048011312) (lf 63299307) (lf 63299307))) (node (node (lf 8134151) (lf 7188490004479000) (lf 8134151) (lf 8134151)) (node (lf 8668024526163094) (lf 27429214266) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 111315) (lf 5851894024521736) (lf 111315) (lf 111315)) (node (lf 33354359) (lf 16239836559396) (lf 33354359) (lf 33354359))) (node (node (lf 6414433838244998) (lf 28494047256) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 50163359) (lf 7895894745720904) (lf 50163359) (lf 50163359)) (node (lf 25475661) (lf 6203738284902412) (lf 25475661) (lf 25475661)) (node (lf 211217) (lf 8316592164207664) (lf 211217) (lf 211217))) (node (node (lf 59064991) (lf 8952244912832542) (lf 59064991) (lf 59064991)) (node (lf 5911824443228325896) (lf 14526153000972) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27577895) (lf 6908250634084366) (lf 27577895) (lf 27577895)) (node (lf 215375) (lf 61921340) (lf 215375) (lf 215375)))) (node (node (node (lf 18616839) (lf 13770115551286) (lf 18616839) (lf 18616839)) (node (lf 29655601) (lf 8738942876680246) (lf 29655601) (lf 29655601)) (node (lf 13040392777) (lf 31733897276) (lf 13040392777) (lf 13040392777)) (node (lf 15195757105) (lf 48316472) (lf 15195757105) (lf 15195757105))) (node (node (lf 12851721) (lf 6556820569615384) (lf 12851721) (lf 12851721)) (node (lf 48590489) (lf 8742241948459066) (lf 48590489) (lf 48590489)) (node (lf 25473621) (lf 7330462296989704) (lf 25473621) (lf 25473621)) (node (lf 16271069753) (lf 7330466323521574) (lf 16271069753) (lf 16271069753))) (node (node (lf 6484940155332744) (lf 14039999598622) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 25954185889) (lf 8459669873934412) (lf 25954185889) (lf 25954185889)) (node (lf 115297) (lf 6908250365648908) (lf 115297) (lf 115297)) (node (lf 215327) (lf 8601228238968880) (lf 215327) (lf 215327))) (node (node (lf 48057991) (lf 47737896) (lf 48057991) (lf 48057991)) (node (lf 8177645701663880) (lf 55388180) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 15194165801) (lf 27954552846) (lf 15194165801) (lf 15194165801)) (node (lf 221537) (lf 32800565316) (lf 221537) (lf 221537)))) (node (node (node (lf 9804452357) (lf 48793146) (lf 9804452357) (lf 9804452357)) (node (lf 63796915) (lf 28501911606) (lf 63796915) (lf 63796915)) (node (lf 32401365705) (lf 16386966215788) (lf 32401365705) (lf 32401365705)) (node (lf 32409232049) (lf 16245755795536) (lf 32409232049) (lf 32409232049))) (node (node (lf 11415071251) (lf 7894101596861464) (lf 11415071251) (lf 11415071251)) (node (lf 49112731) (lf 8739768852584512) (lf 49112731) (lf 49112731)) (node (lf 59093657) (lf 25537051656) (lf 59093657) (lf 59093657)) (node (lf 33355379) (lf 7331840713066534) (lf 33355379) (lf 33355379))) (node (node (lf 49102491) (lf 8949358694788126) (lf 49102491) (lf 49102491)) (node (lf 5840189336398889988) (lf 33340059726) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124645) (lf 13487825778700) (lf 124645) (lf 124645)) (node (lf 208179) (lf 25549634616) (lf 208179) (lf 208179))) (node (node (lf 14105727525) (lf 17068231524392) (lf 14105727525) (lf 14105727525)) (node (lf 14651005453) (lf 28362962980) (lf 14651005453) (lf 14651005453)) (node (lf 29153899) (lf 8175438599843860) (lf 29153899) (lf 29153899)) (node (lf 211313) (lf 32811051116) (lf 211313) (lf 211313))))) (node (node (node (node (lf 75399) (lf 213375) (lf 75399) (lf 75399)) (node (lf 28604965) (lf 15421642156072) (lf 28604965) (lf 28604965)) (node (lf 8318658068976780) (lf 15350796159024) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32274502860) (lf 13491071125540) (lf 32274502860) (lf 32274502860))) (node (node (lf 79499) (lf 55674452) (lf 79499) (lf 79499)) (node (lf 7664854567) (lf 7191380785926202) (lf 7664854567) (lf 7664854567)) (node (lf 8600134121530516) (lf 11014210853896) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 25579378755668) (lf 8315628480913444) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 14430743) (lf 7895338547451928) (lf 14430743) (lf 14430743)) (node (lf 50691767) (lf 8953898743689280) (lf 50691767) (lf 50691767)) (node (lf 113307) (lf 10189288777740) (lf 113307) (lf 113307)) (node (lf 17557083503806) (lf 8597654826151984) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 10069198377856014) (lf 26885001246) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 60661447) (lf 15348101308424) (lf 60661447) (lf 60661447)) (node (lf 64344805) (lf 6202639041701902) (lf 64344805) (lf 64344805)) (node (lf 209221) (lf 15969252575292) (lf 209221) (lf 209221)))) (node (node (node (lf 43324037) (lf 15419376713758) (lf 43324037) (lf 43324037)) (node (lf 97935) (lf 7260786921075766) (lf 97935) (lf 97935)) (node (lf 8389164252630158) (lf 14525359225912) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34288819919) (lf 14317315465264) (lf 34288819919) (lf 34288819919))) (node (node (lf 54337163) (lf 12527360036888) (lf 54337163) (lf 54337163)) (node (lf 8739122729) (lf 8458430507424826) (lf 8739122729) (lf 8739122729)) (node (lf 111255) (lf 8174062599686152) (lf 111255) (lf 111255)) (node (lf 65400563) (lf 26349701156) (lf 65400563) (lf 65400563))) (node (node (lf 9855475836790792) (lf 30104666136) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8950050334534814) (lf 8741144315871304) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 115421) (lf 7329638200133644) (lf 115421) (lf 115421)) (node (lf 220433) (lf 8176266991667248) (lf 220433) (lf 220433))) (node (node (lf 59081377) (lf 33327476766) (lf 59081377) (lf 59081377)) (node (lf 27030030985) (lf 16795909023756) (lf 27030030985) (lf 27030030985)) (node (lf 64869095) (lf 23928005646) (lf 64869095) (lf 64869095)) (node (lf 221525) (lf 26356516926) (lf 221525) (lf 221525)))) (node (node (node (lf 39654023) (lf 16517131437622) (lf 39654023) (lf 39654023)) (node (lf 29647401) (lf 8739492632498230) (lf 29647401) (lf 29647401)) (node (lf 29663821) (lf 48700) (lf 29663821) (lf 29663821)) (node (lf 15195230801) (lf 31180509244) (lf 15195230801) (lf 15195230801))) (node (node (lf 18698143799304) (lf 7260508016634904) (lf 18698143799304) (lf 18698143799304)) (node (lf 33468804761) (lf 8953897938382906) (lf 33468804761) (lf 33468804761)) (node (lf 25473609) (lf 12662653087752) (lf 25473609) (lf 25473609)) (node (lf 13237654558650424) (lf 12666679619622) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 7612490269928584) (lf 16513910198302) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 25953923248) (lf 8953350598484044) (lf 25953923248) (lf 25953923248)) (node (lf 24202299619408) (lf 8385994004389900) (lf 24202299619408) (lf 24202299619408)) (node (lf 198949) (lf 46692402) (lf 198949) (lf 198949))) (node (node (lf 6587436581) (lf 14593515615272) (lf 6587436581) (lf 6587436581)) (node (lf 28088907) (lf 28368257080) (lf 28088907) (lf 28088907)) (node (lf 33483510503) (lf 42018836) (lf 33483510503) (lf 33483510503)) (node (lf 207203) (lf 31193092176) (lf 207203) (lf 207203)))) (node (node (node (lf 9808654857) (lf 14044996081728) (lf 9808654857) (lf 9808654857)) (node (lf 48588453) (lf 30112530486) (lf 48588453) (lf 48588453)) (node (lf 16520780028104) (lf 61980268) (lf 16520780028104) (lf 16520780028104)) (node (lf 32407659185) (lf 16248977021032) (lf 32407659185) (lf 32407659185))) (node (node (lf 18977856170500) (lf 8949632767390744) (lf 18977856170500) (lf 18977856170500)) (node (lf 42429610554) (lf 7895481355115584) (lf 42429610554) (lf 42429610554)) (node (lf 8741146621743256) (lf 8388192490790920) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 66975467) (lf 8177090283216934) (lf 66975467) (lf 66975467))) (node (node (lf 42284685) (lf 8738527338591262) (lf 42284685) (lf 42284685)) (node (lf 27567426181) (lf 30120394836) (lf 27567426181) (lf 27567426181)) (node (lf 118467) (lf 16374054811660) (lf 118467) (lf 118467)) (node (lf 198969) (lf 26354944056) (lf 198969) (lf 198969))) (node (node (lf 7663276553) (lf 14183076237352) (lf 7663276553) (lf 7663276553)) (node (lf 5984586550283110412) (lf 15972892200996) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 121579) (lf 14313536387092) (lf 121579) (lf 121579)) (lf 200053)))) (node (node (node (node (lf 99987) (lf 221567) (lf 99987) (lf 99987)) (node (lf 97969) (lf 17072526508072) (lf 97969) (lf 97969)) (node (lf 14919441935) (lf 16246162642992) (lf 14919441935) (lf 14919441935)) (node (lf 17075330639) (lf 43073572) (lf 17075330639) (lf 17075330639))) (node (node (lf 20191755) (lf 65111672) (lf 20191755) (lf 20191755)) (node (lf 5588619149531696150) (lf 8458018190561338) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 61017) (lf 19899885576) (lf 61017) (lf 61017)) (node (lf 64349909) (lf 6697697108586532) (lf 64349909) (lf 64349909))) (node (node (lf 41759383) (lf 8950869717981208) (lf 41759383) (lf 41759383)) (node (lf 66945727) (lf 8458294947518536) (lf 66945727) (lf 66945727)) (node (lf 128723) (lf 12116139466764) (lf 128723) (lf 128723)) (node (lf 199939) (lf 14317294483504) (lf 199939) (lf 199939))) (node (node (lf 25677872783) (lf 27421874206) (lf 25677872783) (lf 25677872783)) (node (lf 102985) (lf 15346491738124) (lf 102985) (lf 102985)) (node (lf 62245573) (lf 21512091662) (lf 62245573) (lf 62245573)) (node (lf 214345) (lf 16245742149692) (lf 214345) (lf 214345)))) (node (node (node (lf 51714693) (lf 26220194856) (lf 51714693) (lf 51714693)) (node (lf 62738063) (lf 8738530559816758) (lf 62738063) (lf 62738063)) (node (lf 13040393805) (lf 55406648) (lf 13040393805) (lf 13040393805)) (node (lf 62772943) (lf 16791216646192) (lf 62772943) (lf 62772943))) (node (node (lf 54345359) (lf 14039194292248) (lf 54345359) (lf 54345359)) (node (lf 16255315497) (lf 7895892866672698) (lf 16255315497) (lf 16255315497)) (node (lf 114375) (lf 6485350165793800) (lf 114375) (lf 114375)) (node (lf 66973427) (lf 8319476771639332) (lf 66973427) (lf 66973427))) (node (node (lf 9857679021582344) (lf 8953343619162136) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8740696625) (lf 8953350061613128) (lf 8740696625) (lf 8740696625)) (node (lf 49759) (lf 22048425996) (lf 49759) (lf 49759)) (node (lf 211225) (lf 8317829114798128) (lf 211225) (lf 211225))) (node (node (lf 20003) (lf 13218583964712) (lf 20003) (lf 20003)) (node (lf 31325522569) (lf 15348102881294) (lf 31325522569) (lf 31325522569)) (node (lf 62770855) (lf 8597650262749198) (lf 62770855) (lf 62770855)) (node (lf 212315) (lf 8600955240108094) (lf 212315) (lf 212315)))) (node (node (node (lf 43851399) (lf 51211318) (lf 43851399) (lf 43851399)) (node (lf 91699) (lf 27428165686) (lf 91699) (lf 91699)) (node (lf 29672017) (lf 16247776925758) (lf 29672017) (lf 29672017)) (node (lf 12955629021863984) (lf 14319194513470) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 18702447679496) (lf 8738251655375896) (lf 18702447679496) (lf 18702447679496)) (node (lf 33470902937) (lf 7472856570040384) (lf 33470902937) (lf 33470902937)) (node (lf 23368217) (lf 13074970474504) (lf 23368217) (lf 23368217)) (node (lf 33481405113) (lf 24739606566) (lf 33481405113) (lf 33481405113))) (node (node (lf 8140299) (lf 6556821374921758) (lf 8140299) (lf 8140299)) (node (lf 35395) (lf 7895895551027278) (lf 35395) (lf 35395)) (node (lf 7931769028452512) (lf 23927481356) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 200999) (lf 14318368225336) (lf 200999) (lf 200999))) (node (node (lf 7663276583) (lf 48788520) (lf 7663276583) (lf 7663276583)) (node (lf 53843595) (lf 29985161296) (lf 53843595) (lf 53843595)) (node (lf 32407669449) (lf 8174201649253396) (lf 32407669449) (lf 32407669449)) (node (lf 199021) (lf 8601369972890704) (lf 199021) (lf 199021)))) (node (node (node (lf 20437077124) (lf 51216448) (lf 20437077124) (lf 20437077124)) (node (lf 64317093) (lf 8953347645694006) (lf 64317093) (lf 64317093)) (node (lf 43603) (lf 5216926054750216) (lf 43603) (lf 43603)) (node (lf 16593399685296) (lf 64045172) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 55913107) (lf 7894513913724952) (lf 55913107) (lf 55913107)) (node (lf 17062723131) (lf 8951012525644864) (lf 17062723131) (lf 17062723131)) (node (lf 47643) (lf 31711090696) (lf 47643) (lf 47643)) (node (lf 17488499299514) (lf 8319477040074790) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 58016397) (lf 7190827272011806) (lf 58016397) (lf 58016397)) (node (lf 8036632798268098) (lf 34146942036) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 16661580728514) (lf 8316587332369420) (lf 16661580728514) (lf 16661580728514)) (node (lf 211265) (lf 8600954434801720) (lf 211265) (lf 211265))) (node (node (lf 5335924988247821320) (lf 52465704) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 31863445133) (lf 58542116) (lf 31863445133) (lf 31863445133)) (node (lf 128747) (lf 8175850916707348) (lf 128747) (lf 128747)) (lf 211321)))) (node (node (node (node (lf 9703941) (lf 14044985595928) (lf 9703941) (lf 9703941)) (node (lf 46485135) (lf 62971944) (lf 46485135) (lf 46485135)) (node (lf 6020685853485730830) (lf 16795918460976) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 12885191691914318) (lf 14315973287974) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 27417449604) (lf 10878088920088) (lf 27417449604) (lf 27417449604)) (node (lf 33200369319) (lf 7262024408537146) (lf 33200369319) (lf 33200369319)) (node (lf 60999) (lf 13078211099656) (lf 60999) (lf 60999)) (node (lf 64342741) (lf 24739082276) (lf 64342741) (lf 64342741))) (node (node (lf 48049811) (lf 8951007156935704) (lf 48049811) (lf 48049811)) (node (lf 34275686071) (lf 8458432386473032) (lf 34275686071) (lf 34275686071)) (node (lf 128667) (lf 14315162738700) (lf 128667) (lf 128667)) (node (lf 208131) (lf 16791205083184) (lf 208131) (lf 208131))) (node (node (lf 7824008820894862) (lf 28495620126) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 10890807817) (lf 14523737072652) (lf 10890807817) (lf 10890807817)) (node (lf 60132005) (lf 11289068849166) (lf 60132005) (lf 60132005)) (node (lf 218445) (lf 16798721298492) (lf 218445) (lf 218445)))) (node (node (node (lf 6907426824589445) (lf 32263430184) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 17064489) (lf 7190830493237302) (lf 17064489) (lf 17064489)) (node (lf 21274185) (lf 28374507580) (lf 21274185) (lf 21274185)) (node (lf 8953355324476622) (lf 13081438616632) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 21241357) (lf 16513104891928) (lf 21241357) (lf 21241357)) (node (lf 16257413657) (lf 8459667458015290) (lf 16257413657) (lf 16257413657)) (node (lf 102039) (lf 22315813896) (lf 102039) (lf 102039)) (node (lf 64868023) (lf 31986867236) (lf 64868023) (lf 64868023))) (node (node (lf 24870464137) (lf 12528165343262) (lf 24870464137) (lf 24870464137)) (node (lf 21998972991536) (lf 7895482965728332) (lf 21998972991536) (lf 21998972991536)) (node (lf 115423) (lf 22316862476) (lf 115423) (lf 115423)) (node (lf 218393) (lf 8389847126954032) (lf 218393) (lf 218393))) (node (node (lf 60115589) (lf 14592978742312) (lf 60115589) (lf 60115589)) (node (lf 8177645701663940) (lf 58530830) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 119401) (lf 37255182) (lf 119401) (lf 119401)) (node (lf 215393) (lf 27968708676) (lf 215393) (lf 215393)))) (node (node (node (lf 6977933276680327) (lf 14594750326842) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 49114803) (lf 27696602166) (lf 49114803) (lf 49114803)) (node (lf 30253883081) (lf 58564688) (lf 30253883081) (lf 30253883081)) (node (lf 32409246417) (lf 14319999819844) (lf 32409246417) (lf 32409246417))) (node (node (lf 47001235) (lf 7049676660438040) (lf 47001235) (lf 47001235)) (node (lf 5660817894048293914) (lf 8950600208781376) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 65385173) (lf 16785836374024) (lf 65385173) (lf 65385173)) (node (lf 8777846451450040) (lf 16789862905894) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 79499) (lf 7893827524258846) (lf 79499) (lf 79499)) (node (lf 104131) (lf 8952251355283534) (lf 104131) (lf 104131)) (node (lf 54885) (lf 8175437526102028) (lf 54885) (lf 54885)) (node (lf 197939) (lf 16792278825016) (lf 197939) (lf 197939))) (node (node (lf 14107824679) (lf 14182002491432) (lf 14107824679) (lf 14107824679)) (node (lf 105037) (lf 15346766466084) (lf 105037) (lf 105037)) (node (lf 16524007557320) (lf 8315626333429780) (lf 16524007557320) (lf 16524007557320)) (node (lf 201071) (lf 31736256616) (lf 201071) (lf 201071)))) (node (node (node (lf 26883461766) (lf 16519569137736) (lf 26883461766) (lf 26883461766)) (node (lf 64320149) (lf 7050093540704314) (lf 64320149) (lf 64320149)) (node (lf 108179) (lf 6272457225279496) (lf 108179) (lf 108179)) (node (lf 65923827) (lf 7329778860313636) (lf 65923827) (lf 65923827))) (node (node (lf 28628560517) (lf 7261744967225368) (lf 28628560517) (lf 28628560517)) (node (lf 8471211551) (lf 8951424842508352) (lf 8471211551) (lf 8471211551)) (node (lf 63051) (lf 5780013988191244) (lf 63051) (lf 63051)) (node (lf 13449173917023294) (lf 8315767530480688) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 29569922196) (lf 8738939655454750) (lf 29569922196) (lf 29569922196)) (node (lf 8036632797480068) (lf 33344778336) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27576901) (lf 8317824282959884) (lf 27576901) (lf 27576901)) (node (lf 219457) (lf 31992110136) (lf 219457) (lf 219457))) (node (node (lf 61437066) (lf 17069842143272) (lf 61437066) (lf 61437066)) (node (lf 31864494733) (lf 16246160021542) (lf 31864494733) (lf 31864494733)) (node (lf 29678187) (lf 31177363476) (lf 29678187) (lf 29678187)) (lf 217465))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d858e89662af35385ee85c62ab0c5a2a784a86818a8c4be163850d8a7e0463fc60a723ca0a58a6c05604f4ed34068ed1862ca6686262978678fed3d8d01a3d889498a4cd6e35d8aed8a3e1ae1a04feb23c8fe98a2ca06861628723c81fa270891d8a0cd0e365627f29f88d62718aa93c0cf063c0627b4098f533f58f5189dc0d609a6273168828d89bc5a21aa5ffb2a2864a7fe625f29f834e89744d72f984d589ac60e1a661bf0ada1bd2a4c99e2288a91899c8fa29044d718d85d6135a181898cb662ef625f091864e7f9625b07d8295895cd6a36e625329688d22aa624f2508261892c0d609862472a286167fe61e33bb8efe4068f8a3a18f868788315890e1760868f8e0c58e9b3c18e9988fc4be35a86361524ed73fe8ed588ec26688dcf7e88ccffa39d622f3598d5e2bb622b297a205889c1ee00c612f84b8315888ceee3bf901a3e28e863e1831627b8a9907cc5f607ca195849e126405621f2a2a21d7fcca8a08b86427fc621f1909ff9886cc5e21446332a186327f961c38708e85885cdde3768aed884c8fa3768d0986acb1a2ef4e973a5a1aa19f620f2a18de21928e25882c8f2298891d881c8f224762031b5891587fcb1a30561fb71f867271561f723c891587ccf8a3e161ef803826587ac21a85a41032a1865a3188e2103fc0fe0028101852cbaa8524dc72d68b1a37161e730a8cb1878c9322a661df2df855a37061db31a8c722bb61d734a8d362bb61d33188e15873c4be17561cb3118c522bb61c72768295857ca7685761c34068f7586fca8a18882460cd615f2a68f764068e86405a15d86ec9da85161b718d85d5858c99a23ba16186cc306831850586bcf8686acf8a3bf61a72748bb6370616729f89ca85961a33dda19f4069015866cd6a09184be1648549865ca7635685f637f61933dd9fe9863c1f60bf618b07e82fd861ca76356860a37f61830fe8aed85fc63a0919ff985ec39215561670d7a16585dc9a62a6617337f81f3405901a3bb8679078c1f2078803185bc7121e3616b29e85ea0ac8315859ca5e2ac4f5b1d68f5a3cad0123ca616324382663d6901239c615f0c5894637f615b1918e19855cde23588a861868e19854c22e0a5614f2d68e15852cd622a18b9e2bb8dde3118e15851c2360a5614312f854984fc15206a613b23c8d322f88aed84dcf8a3a561333e18f8a400612f19ea12b3a1a1274068eed848c23635e8549847c9ba2998919846ca621b589192ddc57e26c82692dccb762dc8985845cde235e8e1902ecb7602e6113400837b3e28e7d0dac36a0de610f04483fd842c11e290610726082992a9c9562568aa53c6cf723c64e9f3aa8e9d840c7ee2038a4183fc7ea29060fb0448e691c6c71a00c46cf1ab89021b360f726e898583ccb1e2ef4dc732e8bbd02ec0ba0e64db736d895a37142d70b582d200c4e2b38a800583bc2d217560eb0db851e12d4e2f38b8005839cb3230560e32fb8a413f7cfde4038fa5200cbd630846ff1ad880a1bf46d31ab8b0e24086d11f9c8021f98a413afd00a3af4e8309a8e433908e81837cd1e0768fe738e8fe502cc0b226160db1ad86fd835c0ba26160d31ab86d23478fe33c58fc23f84eab4028ea92f6cbd62f68a413b1c1b212c4e3338c8ec5833c2c217560cb2cea0c701a8381830c6b601e8b3e1bd60bf2cc8c1982ec6b601e8b3e1be4e6b2f783fd38ece3a39a60b72f78c15306cbde30660b32cc838182bceae3b0d00e3b048272578551206c826285881982ae04e0c160a726e8feb299891d3c4cfea3c460a301e8b3e0e0609f2fc81220ff4c2701a8305307cc1e2b28c25826ce4e825d01a3a160872528e8e3fe8f65589e086589962e21c963d589c89e2229625824c57a159857e457608f15b8582464608b7cd86667d9608722a889621f968181fe07e7f15eff7f08d8e7bf60830228b4e0e1607f7f38c867f4607b0afa0770488a4181ccd022c78d4181bcd4e366931b1a08ff63fe8ef52a9ca7e2a98e1628d88512f2cbca4a2931a2e293154d4cfd63cc4bcb2f292a22e1929d2f2cb8e2e493512f1cbca2b18bc581ac3b60e7995d819ca7e2728ab1818ca7e22d87a6215605f0ad8331816ca8280c6057607981a2614be737a8de62bb47937ff83420b2c2ca00c47871e489561e14be32f98be229060532758299813c2ba0af8031812cf7a811d0123d660431e687d580fc7b6218493b251893a37f603b2a087121e988b2215603729f88be80cc712217602f1c48a7e22f885580acde2387602729f88ca2968aa9808c7a6204601f2a18d7a3788466389601b65a99820ef9991805ca7a26c821a15f831e804c26a803ce864068e6d802c9da0a7600729e82b2375831a800cdfe3a58f8a40a42a32fc8a410a3c2a2257828d7ffc23a0b183417fec2ce0cd5ff726c85723655ff30d19fe57fbc5f27f85feb29b898e2928a997f9c2b60cd5fe308983157f7ca4e22687d57f6ca6e22b89a62a85fd72938a6e22681172698a91043c10e0458a41) (ReplayFast.packedGroup 6 0x2a5a04a24363f308e81c58fbc92683085158facd9a1cd8f618d6e35a3644e6338a8e618f0cbea0ff63bf09aa2328d3635b24f87498d3cf7e2a862ef0c4a223825a21b3dd8aa1878c4be150613b2c886ed834c7121df608f15aa3bd820c05a018891981ac24a807c0a626160071b9a1f5406cb2a2cb8db225e877d404ca562aa500f08f8031402c56a8bb4d27349a1393feca728f04e7f2768e7d3fdca6e8884fd729ba1e13f2cb0e83447932a287913f0c2b28d64fb3264a34d3eac6368074f9f181a0053e6c8c28864f9715ea08d3e4c3b281a4ec70dc8ec53e2c3c2820431b29e83192a8ca6e2a844b70dc84b512ec37212e44b30dc84b10e1c36e0e1438b0db83891b2c6ae1b2483729c8835243c8ee243490723b89052a7ca6e2a74dff29d8dfd0c8ca7a0c8431329e83110c7ca7a0c74e0329d8e0137eca7637e4e0b29d8e09210ca72210483f29c883d20cca7220c483b29c8839392cf8a3924e5b3e28e593c8d00e3c84e2f4038e2d3c3d00e3c34ea34038ea13dcd00e3ec41073f58105395cfd63954ebb3f58eb9252cffa2524f3b3fe8ff5282d0122824eeb4048f393b8d01a3b84e3f3ba8e3d3dbceea3f24f6b3ba8fa93c7ceea3c7470f3dc870d399cfc23994f674028f6538ad00a38a4ac33e68ac13d9cf922b04f273e78ac13c8cf962b04a0b3db8a09252cf662524e4b3da89491c3cf221c34e3f3c9870d041ce4a041400738f80058f9cd4e8b9cdd60aca2e52a4ca6e2a463e3089831729e83158f7c9a62a5ca6e2a5620326e8a6288063db0ad834608b8335381ca763815ff73559ff57fbca7a7fb614f2a1a14d8d8c9da8d862bb0d6a2b918cc34a18c61bb167a1b9847c8f284746d301386d1817ca8a817602b2a1a02980fca8280f46ef1ad86ed1bec6b61be4d0b23e8d09071c8fe0714ab729f8ab52acca7e2ac4aaf29f8aad2aaca7e2aa492723c8925246c8f2246492323c89211eec6be1ee46f31ad86f11bdc6b61bd48572a088552aeca7e2ae472b1ae8729216ca8221648532a08851217ca8221748632a08861389ca863894e172a18e15387ca86387433f2a2833d7f9ca8a7f943332a283310cdca8a0cd433b2a28339386ca863864e232a18e2188fc9c688f62e318ea2e186fc34a86f621335ba211809c9c68095fff2a29ffd8f5c6de205634f225a34d8f4c9d22ed8dbd8f3cdde3768c52852a1d636d63cb04981ad8f1c24619383432a28341247c9be29988f2083891d8f0c3122808835247cd3a24763bf08781172698a6e09aa23604563bb2698e827fa63b71e9881d3a0ce823e363b32ed8db18ebc05603b614f35da14d1d4cb921d463ab2a0871226163a70f09cf98e8c0c21b087818e5c90260f62532df877d88fca7e29688ca2ab4f3f3e28f3d85dca7e8944f2b1c1a0421d38f2a3ce615b2c98bbd3e1cd6239d4f3316a823688f4e7f35885aa36e8dc234aa14939dca86378a159245ca6e85d8f863df8f8a3fe900239da3411d4c8f203789b2160a396251893e09a8e7a39f8fd63e28f32400875236786c234389158e7cfd624f8f321d5634326c85820378b928d04a9b29b8a998e6c56e3558d958e5c8f226c85822e4a39236689423ff90023f58f8a3cc8e7e1d4825e1b081ca246639326c85820378b928e3c26a8448d998e2ca5a22d88118e1c58e8b0638329e821a0c5612784986818dfc1ca881637b24c8e858ddceee19f4f2f3fe8f2d8d0e34209a62af29d8dd68ab63733668fee405d01a29d901637f61d32a1a1d18dbcbb6338636b3758a761808d5a37f615f857a36724c892e800636335a859e370635f16a8db58d6c9a23758606857635715ba3533558d998d3cb9203686c61d6634b06983de06860332a2816e80c490b23b89098d1c6367b362ab29ea2a93a1ca7a1a08eee3bd901a3fe8e863fd83168d0c946366633f15e86818cec6c67e063371c187558cccdc22d889858cbcd6236e62f7142a31e14362cf17e8d4e15e8a7a08689b28bda2cd38dc0063dc8e358c1c63e8c1624329ea2418cac21a099632703482697f8ca7a1829fe1845ca8684563230fa99658c7c0720e0621b1c4a2198c6c97e0a463174d48e793c1c8aa79a4e5f3c18e5d3d1e232394426f4068f45097c26e24c825d8c4e2323bd620323ca201846c8f2846630f2e489aa036870621f87553f4cfd63f4630b257898236e630712fa1218c0dcba19a9ca58bfceee1a0601b76483ea80662fb030878d8bdd01a3bb8fee39b868236683e609a62f3230a0598bbc21e14b83c209a612f29ea12d848c58e848612b17a821a19ea12a85a62eb31ea0358b9c606800ca7680062cb26ca2c985cca7685c62270818031084c21288962e32a282460b383418b7c4a61a762db1e98a418b5c12606862d304e83058b3ce8640583162818dfd86ce1b21438b3a14162cb099a11236562c712f854710a85431508982151600380083158b0c1fa08d89c20a562bf2868a1e175617f2a2a17d845c63e84562bb273a2b18adc2c20bf62b3)) (q (ReplayFast.packedGroup 6 0x21c2c20c1403b00ea3820c789fa0ab82aa021894a07686b239841071e8810599aca668dfcf3a88ca37d846c9ba880a11a34381ca99a43730db837214b66ff299a2b59bece923d48e8e29ea6f98c5c9b22e180d609aa3161d666fb054870625289f220d66f726c82659bcc2c20c0637f26ca37e7fd483327f88319bbc6c21d6637f8df826599acd5699a47937ffa6ee0d0879228e872221566ef25f824221587b71ed80319bac85e216897e28e83419b9c9ba84666e3019806e24660e30ad83010c2c3fe827a0e10b2c23a0cf833a09082c90bdc2f628783093c9c8c23178cf1023c9f21e6879e3d88f26023870d9b7c9a62a666db0da8b9a3da8ea59b5c2b69b4ca6a0bf66cf28d88119b2c2ce0ce65db257897e1e263e3976a3e18fcc4660d042c70b1a3f108ec23a7f966c70ad82fd213c84e23866c31e688398b2cd0e8b266bf28d8e1d906c24290666bb18486a59adc0569326667296a6659acc9b2035a4419abc0c21e0613b84e9f7198be62e0c866ab30aa6a718b8e219a8c62e1a961ef089a1ee8f864f31c1a4f19a7cd5635394f99a6d58a17f934d490c9a24906697086a1ee8e064f3035a4f19a4c9ea2a6524326589b24904b5f2d88b5e261668f5b6924a26889b226a92055b6c98e2668992481524b49289a65b6668b3ba87d99a1cd5a993e64e2a56683087826599fd4ce4cf860a5bb667b5c4860a4d766771b1890984ce1322a566732318ab599bc9ee27aa00199ac21e8b266672348ab572ac9c62ac5b2b1b19ca967ed9fa647818e6ca666322b8a9d997c5f20898ff619e665b0b0a5b1082c6e2082a11d995c4be8af66531668d6a869664f4058f75992e1c2978664788c8f7e7fa66432748bb61df63cf3588e1a8f38e21895c59a895663f04680313d9c16e2184623188858a8b884be11585413c2cf663c2663b2f7a0e598dc8c63198cf198ccd7a982662f92c883d98acc6238766272858aa98c9c5828c966237faa61f9218f75986c8ba21666171af8a41984c506379a60f2ce8d41982cc623886607186a603318a02997fc59a129a59197ec59a97b65f7169869d97cc5a697bc4a697ac6121a765e734d8db5978ca4a2a565df3178851976e1c27fa65d718b8c7a38865d32d6a215973c0d62e1a111972c3f60e3803196be5ae00c45471628545971e21638562977fa85fe0ac8f76825a3e17f8dff68a58fee281a0967f865c33b68ed684da5bf408a289857c2b21818dd68574e3f3538d95001ce3e00165bb0348582045454718384be151869d96dc00e96b65b337885d596ac0d296a8582400837a09a65af29a813682a65ab1608b8a367650f054a50e20e65a7068831204982a60c165a328087d9967c152068659b0548311965ca6a29064fb0aca4f9964c61e1a7608f034a08d963de662409bc1962c72a26163ff089a3fd90fc15290f4e4b3929001947e51e0c465871c8816a81865833a6900595fcf3a365657b3788e2595de4f60c1635b1c48851882ca62882891a34386c28d665733ce8f2e8d65c831b19c8195bcd5e342429325689820a4656b01b86f1959c9820a5656304e8031957c1520c66423292898e22386c6908655b1be8b2e20765570d0a553055816200c654f050a54b22e87a690a654729aa04e0bf4ffb1c18ff9808c8ba808654318f8e2594fcd62370653b3588e1594dc95625f829994cc142060a1e6218652f1e988612cfcb3e836652b7329c3e0ea9c21949c50681c8515948cf523e0651f2508835946c5fe0aca3e1945cc2e944c83e20e8942943ca020c4650b1c488e1941c97a218433719583353d6c6c62948f5a24265030548f9d93fcc2a37e64fb181a38193dc06e1bd64f30868152098a4ef88ca46593ac10a04f64e72978301912c8c291264e32358a5e2718aad937c2b6091864e0cd64db1c181529198f2e1d564d73cb874d893c75a1d5890289364d313f82fd933ca3620863ff0aca3fd932c09a03c64c70868ffb0548ff9930c65a92fcde238664bb3868e161788c2a0c7a4b720ea4b33d48e9192bc9ba083a11992ac94636564a71e2a4a325e8dc1927c0620158819926c7aa2bb649735c84c6342649327f8df9894c6c2894648f2818dfd922c10e04f6487825a19e8a2e28a7f8501326d9011920c7b2312885191fcd4e37e647b1748a418a5e1868a59ff5844e442844a35191dc2ce0d0647301680f191bcada350646b1e98c7a216640f08fa40d911c13691164673a38f4e3fe6463910a1127fd6433182a432861645f8a48e15916c05604f801a03c64572fd8cad914cdd6913cd4e37f637f343a37d8d4c5728d4644b1c48855911c7ae2056443087857209a643f1c1883590ecf223e964372ca8c15403c7aa290424b092900d90cd02a84d831d90bc9ca2aa642b3198859812e04a24164278688a99908c90a8118f7a2a5641f0838d41906c23a00c64172698aa1904c95e817640f13081c5902cb361bd629f8a78905901c7a621464032728ab98ffcdd617fa0018feca0220d63f7) (ReplayFast.packedGroup 6 0x10d92b94ccd2c24cc842a12985e25c693424d693621a584325d9536310c98094d6ca822a1a7ce55a5343178971a2a18a8a4aa935a4b394d616985a24d8915a2e289a2034a1114b0c5e22a18a8aa04842a4b093424b394d61a5a8654d0c5e210a8432a0493425d9d4d655652c3178842a10c8436a0484a64b0860a4d0955b2a0977e60098729e483ba0e883be9ff52c32a08a8a4aed2c255692b94b0ca8a55698e24b0555b4d094d761c852260053431a597b94ccc4a61788a8229f8a8a556a81210d843210a976653593426389331535ca8229f860a53594b230b81525de57672a08a8629f8a8a4d396be53881525da85225dc86965d9555b1788a8629f8a8a556a69aa0094e1556c5e229f8a8a55692da18092bea00c42a5c6555b12985e22a08a7e181860a55f955a5198c2e054971a110843e5de61b318284a6178844e10f971a9f298e251a58cb03081ad62dca822a18a8a4c1815257b585b05495055d2c4ea17557275ee974a5c9866262d985a170a1b162dd72610ba81d5e5d79a5e984025e54f8b0db8f895c9e852a11974aa0086622838952a1aa83e12aa7faa1ba856a1ca85e139a20660097ee5c998ca0db803e62d8f8a3a7ce9e0da68732898a22a18686f2898a22137a861a1ad74aa11a8672898a2228382fe138a86310b85d5a17ccd6a16d7ee637841e628685760097ee0e99725a14c42aa1158832898a2211485d5609d8261009881612d84a5fb8402628684712298499ffd7ee5c9a82e632574b1988a8629f8a8a5d2865e9ff858e0d997b99ffe8469ff588f623981210297d186cca26283a7fa86c684f0b98515a11c42e5d2d74aa0758d710a8551618cb3a0e0574b618a802635a8465d2684b01aa0b1a11c41e5f5a82704483fe01a8aca0e058d75ee86625f2858ea0958631988a7e2a298765f2a81e16383665e9585b616986162dcaf22c58b122c298b6635806e1bf68438758dbd62bcb26831574b83e98ad5ceccfa12e572fa10973a5d284025cb6843a1097c610397d1a10c4061069811a0fca7e2a2a7e1a0ee7fa0a66837a0b8299a06e81a61268330aca381a0bcb26a0a682729f8a8a0d96803a00a825a0ac05e0e05863605986219c9875a00c662a00681fa0798b1a09ca262838301a08ccde12a681f61c866662867c3a05a7c1a06d8720f898c90e5cade0e58031a01cb660e667ff9ff98a1602c1525d957cb2a18a8aa0197ca9fb97f79f993055f2e8062a18a8a4ac9496514c60651457bf5ef980a5f183a25fc57bf5f297be0f197f55f2c3ae0e797c9a05cb669ecc0a20e6638f086a38d5c6c97225da7b15c5d7165fc971e0e997c55c5d71a0e783b25c5571b5c683ca5ef68132898a2287363ff356a3fd9f0e7c211d680f3a7a7d5616d85a604866660258e330b98e1a01ca8aa01a80b17e85f617b92ada01ca862a2a80651d85ea4b368072a18a8a17985f24b968032898a0e9fe83059ffd87219c98499feca7e2a2a7f707d83659fcca4a85752832a18a8a4a08a862a2a7f24a186064f567f32a18a8a17a85ee4aa67ef18286024b467eb022a7bd9f9c5fe54658672a08a8a61967e30a08365616c66a19b98599f7cc969f6cb462e667d7024a7bd9f4c0a200c67cf2a08a862a2a7ce4ce86024ae67cf2a08a8618185fe53067cb2a08a8655a860a51752834e492829f1c5fa4ec67c32d68a822a18bd232e8c7d9efcb520e167bb024a7b72d383859ecc58a15467af22188ae50367ab13d83059e9ca262838305619c10a61967a3030a59d9e7cdc236e8b9e87565e3263a5e19e6c8862a86797870831d9e4c1524de678f0e1a78b2e6a7873da8eb5619c09a05c57df5f7986660283ce5f267832738ab19dfc9da37057df5f7982a0f597c55f7c3c60f897dd9dec3ce0f699819ddc50a24485059dccb32308676f0d582f59dac152221a2220c6676705ba2e1315cc561c788511b9ca621e988ba30386e620467631c08c2a218476f1db8b2201886f9967c872967675f2c68b2a36c675b2678aa195cc92a2508a96870831578dc9aa2e1a571743da86743842278d60eb33ea0e99d5c0622c8876e1bd673707e8919657e73674d9d020ee995d9cde7360e883d265d673766883a6769596b65a83ce0ed83e6653596b9cd83da0ea99699d4e7529d59e419cde7366546757748841a6a967539d49d521019ae59d4c4021039a6d9d3c5169d2c1ba1365e2709e80ed744dd127899d561049d41789c4021029f0d744dd12793841e7896747017a0b18fdc98e8fd67433978f8d992c98e992673f22d8aa99cedd466b4840678b613384c8d999cdc3c273c673329589b62ac672f22688ae488672b0b384320ce60e30d2a0e19c9c9a22a6672320ea71f2798a959c6c95a04067173878e2235da2159c4c62a7f941672938a95056c16605680319c3c1420858331976c0c2976670b26988a60358aa288da44190ee43a2e6670701c89259c0c07201e891999bca6687d661f1788c2a80a4e630898d56268860a99b87a39878a99))) (q (q (ReplayFast.packedGroup 6 0x825a51a564861a0d581f6168a5661a6843695e68835bd9fd63dfa232a1fc21a884943d918c9c2918687b049a81312081ada02c21a072825a969637b4d08dfd890e2369b7616f90c927981bc48e1a04f23086a2e53aee56aa0486f1354c5f217a9475352e80a89092e52fec9c622fa16d2c4c5fa405893281b43f30ac85ea8dea8650fbd3ae227821a26c80d22e2a5aa884a38e39b8e7a24f8d52352a09609b8eba3f4a4c60fb83f232d8cb20db8b122fe8c424338f223ef686f1e681520c4a4b220d685f825a19ea1761fb17c821a15fa1fa7fd8fee401a0963c0a86da1dc5fa84b8a0685c6873086857e3b68ed20dea1363bb8b76a1bc31e0608681861c21e099a1ee39b8a06867a185a1ac5da84a68670ac85ea8aa501735385fa1a0a2aa3bb8a06405668b1a0a2aa3bc89ee280a689a17c5faa15e44e281a381a14c5ee84998b1803c5ea086a8328038b75a11c1a6393a83f825a19e0c68a06913683b18da1e160aca5e26d982980bc9b215f8d993cfcc0280ba0361e58c2a1f68f3e32b638f26ca38da07c2b217a85da35d4fdb227813230087de32d8f3f3cf8fd9a06cd563539495a04c2060bd68031ae88f62614caf3008cad8a7c9968a767ff7a18cd27a467fb5e589c2902a461635c42e63567ef1328229686daa22409a199f3caca2b58bc108ac22a0716567256a5658c6c23202f5f732868a3e0be5e2b6739f720f69d596edde2a78f89026ed5bdb6f69f062409f117c0c9568c65bd77c09bd62409edd890c5ea89067cb1e387822c8a0d99f0c09a01580f59e9c2ba1368aea813679323b8a5228249932248b86264677b319a3599cfcc2e381a27a9b0629f8a78d9d9cdc5161418d02136669b057a03d992d04e00c66434198031957c2c2863646307e8fe9911ca660b0a44308382fd84ee13a7d7643384591b18fdc9c622f8aad8e2c3f604f632f297a32d8d4c9562ab632f26d820e881467712285da19d6327294a675896c24206d8031891cb8a2e19169890c5e617b92cd884c9b28c961fb26ca461844c9b28444f5b089a431264c9923d6501b2c69019870c5f69fb5e270169e2586cc3d69de6153292a3f583dcbde9dc524b4909249834c9b28d4605726ca4411c3c6b21c349132cd89117e5ca5a9cf58e329aa44562dc9ca8cb433709183353e6ca863e6435308b8351535c9b653553d70d693d562ccdd617ba44d623c4ce884588330b88323804d773a583191edc85e21687221ed4a932a488a23e08fd232d43530d4a24535bcd7635ba2168728e1d61dc8f283d58730d1a151619c5161418d02350583b1ad8a6660ac20e246582787e866619a9c4d605deb66ac87d27aa58134438c02449580b07da1b95e5ca665e558031ad86be8e257f326d8a5687d57e71ad97955f7cdee29057db07d82f55f5df9279a8c8e7e557d30058ad20e0577b28f82fd3e4d96a5de8f9274083ca65d57c718197bf37f97bb25183155edc0d204545c71718a415c6ca8623d86ba35e97195e9c606957579b27988395e5c9c29cd577f27587815ded96a6649d1a0e99d915dcc6b61aea6415dbc2b25c5576b26f976729989195cbc9be246571f27688f61ae8d6a5c6c23626157179928315437d0de1b190e157dc57e9bd555b230a0d1535ca56246491324486f94f5ca5e9e0535b87083194d0c9ea281a2414ccc6fa20452bb184a0f9309d1ba6124a0f002801a04f49776238976100841e60c49775f184125f9429f0a784825c993d10a7d1ba5c98c262a08a8660497c610798320a7845211784625fc976e60e8b5202489765c7971600f93d64ef838630b882e3ab93ca4bd8ea2334836a2c0982925dd1ba5c9829e117976e2a08a8a25d928605493bd25dd1ba309829e11497bea0f97950a7d1ba5c98c264cc94d64d08a2228985d65cb97c6604841e60c8a8a4d6955a9fe89760a798669f0976e5f798b64a1860a4db49775e1972625b897225d8a0e25484e616aa20661092ba240a0561bfc06e2cb86fd556d1ba309935a2898a0e55684e20bf555b25d895289654d746e8c265cb955a60497c610794d660c555b46e8c265cb955a5f4841253597e5556d1ba309972e100988e535e0fa18da8114d8c89656c429f25d8952a0e829d4d6ca7e2a283665e553432a18a8a19797ca4ccd7d661d840260552f760997d94b0cc5a3138aed4a0c82e5204c2746e928213784f630983822b28ad22cc92c2a0f979a5e984125ed52c325d8a2607192c2044a7a54b0ca26288896e25d80320ff85d6620845e02f4c27283928213d8a2630952bb2a18a7e2a295fe57c92f65218e6257d52835c991ba4ae92820e052bb2c9a81a4f4528301a80729e951bb10b98b25c98a864ae962210a92ba46e8a8a5c9930146ed2ba178972625c8a7e25d8a0e25486064b0a8121548556543855a4a0858e13784e213991ba881821a542a3ba030a8554b0c60a2a0948210c81525df52bb17892c24cc842a5c692ba181860a9f293621a5a1b255652bb178842a5c684a62a08a8a) (ReplayFast.packedGroup 6 0xa04e51a5614f27182a18527cc03a1658f2627c91b2165803a3c989f2a04858a18381ea08184be150a5cb412a5c9a04c9f298c8a4ea2c65bb420a5c927cc9a20729fd63dfa2328ca89f2a214f27497859600e8f2607a8206537858a12f860e15091229724f273c9a632537462716294dd00ec03a4d2862600e8596a04925e981857226c82263559706182a5c296f85323cea232834a5ba09a68938afa2b5a04d25e9bf958596fce8e96f66ff17f857226c8226355a51a3a38f3a88c8ed6834826a14ca5bb0f094311eccc5e1ec645f18b9f15908c722218640f1a39ca5189c03a18993498fbca66290462700e862649763eb3538f218e6d52a2e493a18a7c8961c1a86d402cb9229486c68a7462700e94de16287bea2e86263c9d586086a3e65c149171609431189c62635e891610d8e21095c16a00c403b09585963c9803a4559fd63dfa232815a70a034928900ed00a00e89a2293889a2a58f76908a40d50aca66249500b00e89a2293a6062268a963dda09694691d900ec03a7f58f7e3ce9ff68348f76825a51a29389a21e8900a9c29539402cd0e15c82262688f7e88c826a3558a6e40288ee252873659e500b0b08b7e1ef942a299a3ee249a6fe0c1a4f61a58b2e33d8ce631988d900edfd63df8f3a2688d5615ca0d2089a23209a8f76825a51a3b48a6e00e88eea35894a186a65a1cd84ae40293ed00edfd63df8f3a7fd8d0e15c8226268a23209aa32a3558f763b483728258a4e1e88a6e00e942a1788fea256a6093c9c256165a39a8fa91551eccf9a3c98a361ec8bae91765a3186a0298fac21e293889a96e92a58e6e3ea908a39a343a0a65dbc22649391da22685fe5db640f82587a290364232688a4e98187a249e639b8faa399903e51a477639b2688a4e2a689a23dd8f7e8258f3a8e6a51a45863eb2688a4e7f587a23dfa2323dda0969468226a2b8226981a89d50ac9a215c8f7e88ca32a8158d560898f763b48372825a51a29b803a178942a980a8bd50acf7e88c94298ded67a93e9535872c0d6595604b03594a1494c6068de4d6f1c58b791e7cd6e98242570959156095879d245c6261a7479f226a8127f5425716582561e7891627cc61e129858a1a748272568825245ca4e2458df2a258d4e2688a4e2268a963df8f3a3de8eea3dda19e29987be0b0a6fe0c1812627ca4f62498d0e36492524658b924e3525335389a2293889a2a58f7e3ce8d0ea218d9541bc11204f49f31ef8d3e8fb89261a586c22cb8b221f58ce627fa4fd245d4fa2688a4e2268a963dfa23229987be46c89a2086a212245a3ee34f906e18b8d6e4e74917156826a03593711e7c25626ea0a6847983a34f8d2e1b089f224592521efa8ba293a15e4768d4e2688d0e2938a9a3df8f3a364872e04c879d494d25249e55270aea40d494ca4e2688a9a3f1cf7e88ca8a1245c62624549f3095a11e1b0a0a634b8d3e34389ba60e8a662688a4e2a68f7e3ce925237c8d4e364a89629389a22a68f7a3ba872e0b0830604989f22269fde81087969de919d27cc12635389a21e7ca4e2a68f76867821a3de8eea8258a6e2269fde8108a0227f89f21e7831237e8f620538b461c38fc630f525349494f94e7c62e982525318b89178728d6e3884257245933e9688916494915629389a22a68f7e3ce8f7635388ee29b931e908a04a095825a8fa52534b2a6324c8a8c64564917968a892494a8b6293a15e4729526245939da2dca4e1efa8baa2d52532688a4e2a68f7e88ca8b698c9251a2dd49a46889164df6893a34a8ca37ca5a2a24a8b6293a15ea35e8c654d68d396887bea2e91b2a3194a1a33c6c652868cb968a89298c927a59ea8c7035a049968e5a2a24637b353a44e8de8dd647668c3181a451a2fe2124e75253494821a50ae21250a65a3226a5a1a2ec58a183a8a9968e632968915629389a22a6a8133e38e5e04c92a6034a811968e5a2a2dca4e1ef861e162a8aaa2cd1da3f09279968c4a629389a22a68f7a3ba8f76825858aa2c869e7cd9e76178840e104a5a28e068b30868a4e2688a9a3dda19e825858a23085461a785e24d0a8320c7a44e0549569a2be2124eb68ab0b084be8af85060c1a88b044a889a29e21250568a3086a89f884944d98cc62698c6283156a281a26c4a61a9689329389a22a68f7e88ca891a25d4724b28fc253e689346c92ca086a88f884938da21c5824e3677b230a779893c61a1a74597165a88658581f61ef834608ba05e89ca76e015a4e9812c9a2293888e2a58f7e88c8f2e81286c6893874e36389420456887165a886585688b01a813da21e8865bd625b0ada25a7f9688786f94ea49a8a4e226a08e50f625b0ce810a89650a34288031165c596585650b1e2a50a1e162730d581f689c604b22386c68128a95a20cc7a8b0ce2628da07721688621c488e972fca86378a0751a6e20626ea3ed165d6f64d5a88249a869a0d585968b096e25bd87be8ac89d659a8eba22386c623a9cbd1a6ca4e53a89a22a68e623dd970e)) (q (ReplayFast.packedGroup 6 0xb0a38e29789921f74f2b39381a5264cf5e0728f2a16093c256e80d62644f5f0b087be0c1a56a3ca85824f093b61568d868ce86c69499bf6a0b825a6754f2b08695ae1d495b91f7c7de16093b60fb82c229787be8e387de1608f5e0728306049825a4f08a5226c86c62258f2a57aa45a58588c66784f5f08689b256e93c2294a6763d78e4289247df0fb87be0b0a38e08689b21f781ca56ea6f639ca0468c947df1ef82c28e3821a26c8a5e0c1812695a95ba58595fa1b188960358a5209a8f2a39c8e7a57a8eea39588c61f781ae1049f198e3c20e96063278c995f956bd5ae8e395fd960ca5e96064c71c1a4c58e3cb860358d4e8e365830c1a22b26da6e288a63a312390158c5c57e08690271229015407cd4ea1d4ff330ba6c23d58f523a690260c48a0691f4f3f2cb8b1a1df437b26c8d963fc9002811837a241a3a209a475322787512feca5240747531b1a3150fbca5e1d4857e2fe8df29708f3e56484a20fb604315f821aa524fdb1b195753cfc21a89f8aa654d8fda96095653cdc4a259a4bfb1d4857e08689b297095a235385fa405a8563cf8fee39b8f363438d9a2dda6f68cb8b7e0309576294890206380d6066a04254d8bfa559694b35585f2a51e91aa50cef61a068df35e8652389658303581521c1a4ee2dd629f35e86529824fdb22588725484f3f15f89b235385faa3747530868a5e54582b28f996221d495fa2948fda56ea27e5858f3e57a879a05483123a28eea1f6c89e04c8c021f64f3f545821a8f996221d48a5e0ac95fa3f695ba89f96162948f3d826c14230aa0353cfc89e04c84923cf81420c4a09a0694fdb294821a297a29e1b195ea2a996162e18fd91d4c21a8f996220ac8a5e8cb89b6343a5825248d7a1d4a27ea4d961657a889e1e681520c48e923d4883a30aa92d1d4c9b656e87524f4693f05081a58e7e38e8e78e792a9cc5e231a6722a98aa9a4ec49206b6937297a93322f8aa9a4bc6523885fe37f8925da4acd561598d95a49c566089a12da46c57e3cea2323b5a0d27fd95f62dd852a14c8cfa06ca925a42c5fa17c94e194cc5ea94c65c315fa8697f8e8fa15f821aa42a9225378d56a4685b67f8864699684ae861e87214a5fe35378d5615f821a26c97067f8a856a39a5c28618fee39b8cfa06c85328348b76a49c4ba82b8f89a48c5f2537691f0838fe9a42e8faa4685b6a42a915a46e8fa15fa90da45d58684597058fdca1a8fd69131458b2a619690fa1a9585a42e2ce50c690328e8305a3ec6265824feb34f8fe938dce363ac68f71c98b79a15e096867a8559e4e79254385fa562679317a8606583653317c94655deca1a5de63f728f83058dccb720e657df2ba8ae61af97dd829cad22b78bb9189c6261ef85a207d83560a3a8b29db4ebb0369175189e0a6189a3723ae8a5e0d7924e2949caa484901f2e186c63f6c4923f6475b1b188922e1899629e82b2375a44e4079022409902a9e48f2e3f4a1361e5874a1d68702250a5320c863733ae8a5e0d79caa3208d8603f8bc6a408b8a7384b3f01e8b3d8cecb868ce4ebb3aea372297835e49aa4e22ad921246180fe3378b9203699e98dcc21a3ae847a297835e8dc96e250f80d28848e7a4d48e563ec966a271a3f62ab96c6219a13d8dcc35e93880fe8dca9013aeceba297835e49a924e938a6722ad921248e88661e681521c188363d38f2e3ec91858dcc0d26524ebb8dc821a9a8a8f63ae943e884a232162a5be53a4ebb0d7a4e203fa9029ae8d4e08687bea418ebaa3ea2e654d6907086a2e655d69034fba8ff03599499a8c35e9a868fb1b180de67568f70d7970e513a4e203480fe65263730d786a9189c62649749173538dd6181a371189c916198830e00e94322e280d28448625a3ccc0232d68ef1c88031a3ac06641b68e7970860a14a68df3658fee825a19e923a381a2ec7762f14917198830e00e925e32087be3078916a34674f9d38509829e8de343a32e82965772b28ace37b60a795d86620c3803aa378d0e1ef925e26c820ea2ea0a6537a5ce59866ff01b830595de6fea39564f2998926829964e95d68e71efa8de343869b299820e1a668dfa39a8dd88ac9b688aa40a53568e71ef820e0d789b629f8a6623c82f60bfa6e228fa4891bdc76a82086f5a38c2e229068df198830e00e925e26c821a96a94317f8d25e5c19fe253766ff162925e561a6fe53768dba36860617f94e1a36d58a1829465960dff6960a519a34cc027bd537fa34858215c937da35c22614a62c73208c1d89ac60e8b1a269a34d17615b91a1a32ccfe37b68c70548835a2fc09a03b68b75498d7a09280320e38551a2cc05641b68a31009d79a21cd7a388576f2a1a09e0448a4237783fd593cb2a2cb89253c9c4a61aa49f326589aa593403b00e81ca16589f23c9a8865dba606a25ce6249e576f00e89f23c981caa21820e5db68870899fd615ca2369bd4f27497859600e89f207289b215ca8869818f265c1688727c803a0728572089a6f639ba096) (ReplayFast.packedGroup 6 0x242a8fa1919382861c5f27918ed28615e470898d5614a84ae996585f3d3a8fa125985e94c86823bba096a0494dd617cf4ea3ea922242864637882c2a3e84961a08eee3b485d612b985e95e8d46a3594dd617c7be8be8c6231e84366174feb3faa2913d3e8fa8588f4d617c8e27914f4f50ca8fa8c9890a0fb8496275823656185ea3d381521638d7a194985e8ea96b984ee13a24ca865265d432a3ea3262658496561a13b17aa1398c9c90a8c183ed8bec8722278c6231e96b58bac58e07e98292fec9aa2fe62e75e5a7fa29981fa9bf62a318da8a96d6daa666681766d6490b5c1a8fa858890aa3e9432125a852561613ba1989464c6609b353901624c9319242e8fa84e9706826890a53762531259431892cd0e87ec1f68a8613ba3ea13a858c57a50c613b5c1a8fa0fb85fa163a345264c1521e68991826c57a7f8c5664e05cbf03a838151ec1f651e9795629c4be828a77560aca66270a7fa4d4e0820a64fff3ff97964d4a6ed18fcd7a18fa57951eca8608d8d7a16398761d7a0511bbcb2e1bb50271979cb9189c23616382990fbc6260fb9fe12fec48a4c64b7727f87d91f0c7c232d490b08990251d2c9aa29486c62418d8e1d24797353a5011d6cd4e867a83e8268e050fbc37a2dd879649a84a21d683ee4938a522fe923a1e68152227813224287d92fed47a15991b22fe921222f8c7aa378a368d6547b128889e51e91da3788c7aa3791b204c8c02629547b12883f23d38b86050a2ea48443ef1d68b760de879649a84a20fb923a054947a159a432a0791d951ed23a05488f249a84a22978a7e1ef8f4e47682c23789cbe2904f4f0ac85ea8a983190fbc9b61d6837a1e5926a2278b760fb856690ca32e60a91daa4d85ea1b08d0e49a84a24849e363bd85da19f43ef26da9362dd837a1e5926a12887be4848b860fc83ee476475b2dd837a1e5926a128889e29787be49e8d4e17ea16248e947a3d3856646c875a271a9311d6d24e353a16248e87be484875a2e186c6476863684e4f4f17ea8524058f4e47682267d9863646c547b40488be51e616322781529cf547b60a86c28cb8d0e48483ee78d91da40898b13d3c5fa1a08b124058eee2e1894209ba19e484988222f92391e5cb760de879615e91851e5cb760de8a5e1ef879649e8aa689f923a484879a21c87523d28f4e3d58eea3ce8e9a51e924e29486c604c87d551ed21226aa32e0fb8d0e476947a36547972dd837a17ea1621e5923a054a1f91e5c5fa3198796484a24a80d479749385fa2318a5222586c61e5a24b050a1fba0fa1873bb8f4312286811e5cc6617e885a1e5813212287d61a08f023d061630de8b7629787be8cb820e343a16247682c20fb820a8e28305858cd4e62ca2e6408893295f49930c7a4b2264531b4c68d9572fdcbe844cbf21ee58a717c82269a2587f2f98a4160fc1761d356273cea4a956bc1821d35487122867d51ec94685a4e7305481a52ddc37a47d499321c88351d4c8961e6a43d0fbc2c28e3437b29789921d4a27e0fb837a1ef8b7612886463078c0239c4b770de8a5e264875289f872e0fb85b68458b7653a4753264837a15f83ee0b085b608687be8e3a11651e84a281094ce1d494a151ec3ee264a1160de900637882c22978a7e1ef864651ea65a38984ae35194ea15f821a17ca18551ecde22fa8c7a0fd843623796261ee8a4260898a619a987d401c6469804ff3624983e10498d13d7c9c61c488be1e04b772dda1f9264cff20de857e0fb821a3d7a3a229789c63208ab216d87be128a0424018d0e53e8c1e04c8c0226482e66c5500726c821a96a944d3d7c37a15f821a409837a0fb8ff23d790052ddc57e08689b229e8d5617ca91a810a8723a3853214a9fee0c7809233e89fa0aa815206084ba2dda1123b28e6e2d3870e3d8500715f821a27182c216d8a5e1ef8d8604c848a810900634394fa12f899207281ea08195f639ea2323958ef61a085e25c385d623583f628d871a9dea7ca9e896d5264c2c20c184be264806a14450070b0821a297970e5bb94fa2358a5285884be18d85d637981ca12f82c20c18992015806e01a87861448bae350471b1ae87193fcc37a15f821a409967a22580d62dd8e7a395813212281ad1f7c0d64fc437b0fb87de0de8a5e89f96161ef86463078c021248e737a4843680a4e4b2718aa9242c1a63978f410dec37a1f7821a58889c62978aaa22f95ea22781523fc437b0de85824f4437b1f783ee51e95fa23b89c608689b229e837aa0696225859492235a5be3cea23252189490dec9c629795fa29487be588837a23596150decd4e23b821a26c8a7a0de8d0e39281ca9bd8e6e39c8e423d8a0464018702242a2523664e4b12f82c20c1a88a144437b23b89b20de8d961c08e49521c702366826a2dfa2f951ec7de0fb8f5f0b08a5e083830608289931ef906d1f7c3ee0b087be8e3899284587de3d785725218bfa51e4f5f1f783ee264a1161ef82c28e395ba086875226ca5ce52149931ef83ee)))) (q (q (q (ReplayFast.packedGroup 6 0x87c94de0b4e69291342934e38e6250c42230b4a7ed037c22215e857e461a2ba088857a15f91868e1942602385fa50c9cba2928fc203742230a4808e17e8d4e1a0a8524058bfa2c48eee3bf893208682222bea19ea0fa1f29138e0627a8dd23738a9a12c858e72344b32d18c2a050851a497918647690424118b8a2e484be2b0926a4848e32235a03612c9c7620b92390a4c29219d857a15fa2ba46146770a4a2ba0a4808e19da3e624c821a32d8916461a4e22e4921119dc292023867626ca2cea1793ae39ba43e8ca467711f91850a4c08e17e9cba19d857a50c89f28e194262928fc20a4467702385fa72e9c8e163853a71189f28b383b619d925e268891527cd4328e6918519de2ce8d4429311f80df18d93ad023c08e4f5829203785ea82486750fce55a2054293023a2ba9bb80de02382928aea5c249e429303785ea0a480de27c83f2a19821a35e86529828e8527ccd7a194a60a32d40df02389f215980de824a50251c4f4f17c82268aa4e8749a8b8a4614cb7123847e50f49f302380de32d94fa568a50227c927932dccb694089ce2a3947229783ee2ab954e21988ca22d9536826956532dce8632d864671fa432138a65932dca8e17885f246c900690c83ee26c94ea07294ae996848e8caa23e13884ea39e94a271e9c1222a8fd22e1841e32d4e8751c91da27cc48a81040df0238a8e14680de44e95a212f8a5e8aea4320fb82c285b81ea08196aa0c0821a88f813659e824a00c838e18d944e1558d468e440df845a2ba0378662476837a553a23e54d8d7a361865298295922e1a325037e1161788d7a19891da0dea60a553a23e56495362e191da36193ae2f180de03f9945023c08e5c189f2537856617c82263a182b2176a12d3a1d58653785f215983ee5a4a5ce497a8723ff49f3023a1620239706845958617aa90e4978293163a601023c9a23d3808e53ea69e409856617c82263fd86820a49fea91196ed0a4c22617c85663dd8f7e3b48f3a14c8d9a0ed944d023c08e0a4873715e89f10a4c5da17a82b2268867a54a8fd63438a4a3a1408f0238292156856651c81f682b429302387360a489a251c82263fda6c21a0473717c94720a4ce7607da5ce0a4a8b20bd408f824808e17a86771cda0963bb86751f5cd1e3f78b991cdc5ea0ac9feea0c91b1023c08e8248662361873619185b271f473726894724768d56089a91a3a38f7e861a381023e0922688a7a17c90aa42990ae46c947239da446086895a25e8d46533a3ba23b8a4a7fa83fa0308f763de8f7e8a48f623ba8f3a88c8af280b8d968ca8b7e2d28736344890207294a28ad82f61e38a6a049886652b808e1f54f4f3d3858e5149c8e720c57a5135b2b229874d16fc652960a12237284ae16f545307d945215e9c8217aa146275a386194a58250993ee7dca57e95a9b2a5005c838c193ad514c58e99d858e8c1a38607da2b2275a60254d957635e94527dca57e553a56a7204f4f268a64612fa11649e857e91196ee7fa944e3df8f8e88c8f028ca81ca8ada2be11f8f4d991e64649ea5c25686647997a68a9bb81ca268a6460ac85ea9a5a6d1991d1da55da6468ca668b9a2a6ef15e857e461668b997a68a17a82b2a1aa6d34938a4a3f586759a2e65e35e95767fa8f8e3c0a68a9b0c47e4eb668b1a0977a514665f083a65d99dc5ea980665f29982fe28fa581980c65271f65cf29aa55d82be56639d44bb12ea0ae0e165ab22981ad960cd7a1948e19910ca669105027198830e3549025507c21a507657f28fa6d194ccde284e467f128867d851c58e8516503297a55d935c2b25e964ab0508319916c652a2d407f1baa08201f643f072a433297a2b51eec10e1ee407f9c0807d3a5ce960c54aa72a98c5e2318a16286885225e8e158e8e1da95e639b26885fa353821aa1793423dda186800638f1b597958d4c63647663472588a418cec646996632f15fa1298c9cbc672c62fb29688b68d4a4058bac8b62ab624b229a7593b6e4d63df452b355822614a4e873a1867a5338ff6918821a46c452b14a8eda87ca136892552b19e8ef654a8ff5400e92a3fb9002825a1f2892dfee861c9ee2a6613b318a8dd826c15226a8d5617c82269be831d7f8c26e9435e4731ea8dd617c5f21919cb9589cc7a237556f086831154ac93258954531788e19507cd5617ca919402c4961a04f4f17886813a1c9a2159a65d242c2261c189910fbc3ee4f58909367c60a5144bfb17ea09927cc5664e34997297835a957490ba3ea1622fea8fa8be89960fb8f4e242a8fa5988d0e91889f237ca91650c82b217a84962e48e852fec996a3e83ee2fe856689294dd2fec90aa3e8d9e2fe4fff1919e45367c6468614bfb8c994dd265cf4ea3e8996355856617c8bfa59849975378996858a8f9265e3260fb82363d387be36789968ba941d367cf4ea3e83ee125a13a54aa39a22589aa40280da3678ffe55b4f4f617a8fa15e8f4e7f8585f3d3a8fa617a2fb537848a089a866561585f6178f4e) (ReplayFast.packedGroup 6 0x134814a23b821a7f68f7e88ca2123e08f7622b8a7a851a51e500938e07380060ab814604b8105052d17e0868a8e0d580c61349fda3dfa2328848f823f488ae268814a15c8d8e52b8492a3c414b343a32a072851682fa8d250040c71f080c6086917e53aa70a15c966a84696e28ee80d250f40c70b088ae7f68f7e3e38f3a39780c67fda1167f581ca854820e53340c78458d0e0869fda3dfa23288482c2378861a9968a8648894260869fda3dfa2328848f8e3978f3a3dd8ed222b8a6a12b89a229e88ee8b0a70a3558572834a0560dc8f628ca852e2e080c603286b207281ce0e183063ab8eb20498e2e1c3849205281a58b0c21a7f68f7e812e232a235fd729a8306049849206981ae0508152812a03a52f5547299a179488ca6a0b088f285e820e83f892545fe1161f0493709285511f0c3562688a8e29e917e8bb95460ac9fd69cb8aa23dd8f7a3e38f828258e5e3f4a51a488862e48a91b22938c7aa378d7a372a2c2050831224d8a0a461849e2e287c20695223198830e00e92217f5d5460aca2ee45f83562a3821a7f5a51aa0c831217884d27f68f7e88c821a884938e050a65d32bc49232b5fd78258f767f59fda5a6665f35ea881549c1ea54955470d5954647662473dfa232a2b55472a3835645fa246198830e55140073dfa2323ce8f763b489a29c28d5683485728158f622e0837203180ca1ac80058bbd17e0d586622688a8e0c3a65e0aca67600e96824888886054821a8bb66770ac835626888ae2a88f763dfa09688ca67648ea50248a66770ac821a88483120549415997c6622a3830e997954700e9545997c9a222b8aa23de8eea559954e991c79a29387d9915c7a622ca61e2078c2a9156603250883d482e80a098517f45f8356482a601891c9a222b8aa23dfa232891660326888ae2a88f7e88c91da891c21aa2b520b18b89a245f88ae2a88f7682582b2482821a0c4814289187a6977cc7a8c1c86225e8e21891c9a222b8aa23dda0960ac920a0868312054a3063df520b4828c7a98787a60ac89a222b8aa23df8f2e3dda0960d5a5de0c48142218870289165df22b89a2250a24789192129919185956c20e249520b26888ae2a88f76825a51a0d591b20ac89a222b8aa23dda0960d5920a0c4815248e520b0d5923a18b8d7a25089a222b8aa23dd826e054883e30a8e2145fd17e22188a65b18c7a987966945fc3562688aa23dfa23245f91d2086835698091d145fc9a22a88f76825a5de3dfa2323cb8c7a98782b21e98356a1f8c7a482a55a0c48142218870245f655b250917f956917d991c0da1d5661f1e988b28d665df2688aa23dfa2320d5a5de474821a980e2124e965df2688aa249a82b23dfa2323dda096086a2120c4815250365bf03581a920dce928258f523dda71e20d657f2a08c56899655b0368b921d5491328d881e2338a3e28d89120c14e173858e1a30a85e28d5831a27b8a022a5a5239488839940c8862938a963dda09609ba50161fc6e661f654322e87a63158a821c4a4828998c0e1b6a021899caee2f9a265947c152825826e0c7a61e94365031e6a497054a51d1eccc5e1ec8f9a1a4a6bd90ac14290a640b29aa40990fca6a219888622996d659e87a6902c6d69b982e620561ef221a1ed8d4e2ce25ea35187bc9a2559923a22982b2591a6e652f85fe15c81ca87b63573a4a0963d48f769c8620722188a652fa186528571720aa20615c971655d8a4a5ed93ad5c5c2b294685fe5c58e8e88ca2125096353317a6a58c9d5669468e8e8c1e232a29620747685fe88162cf1e988ba977623f25e89662568a6a2a182de29087aa1faa2922eb877d881d1da493923a0ac88865c561871e98f9985ec20e021490f29a890624386c2072a16fa408815858cba21e1537716085724dd6147156858a2688f3a88ca32a4619f7246c612f48a968a500821a160a3b9134c6620c3803a5a641c713481c5848ca36a3759db6769d620e99ddd0beca3a0be60af1c78985826c58e07d828d80dc3f600c5f732e2a355572c63685e459716595c971fcd9e9f9949554ac03e2c2836919dc67672354530308755507c56615f91a547ecd7a9504913208807624450ab176867d3dbc8a22a8467719d9c713adcf6e3ad50a717aa7c5411c91a902a205410c3ee4fd50276529c2e0e99c45088c1e608842d326882d13ffc22617c831d0b4ceee3bfa19e87c82d13f7cea20da4d5317e8d513f6c5ea17e95393f0c3ee47e4f570eca7e919bc66619b9c513a1c14280e4e336099c91374ca1a3864dcf3d58e9a0c44cb72cb8c152fec5720fb947d2c4e6e613fa2012b0ce2231e95e927ccad6305491707da76d1d6ca3a0c047372bb8d2e925467719c9ca512cc21a08991b1037d5363f6954d023c0de1cd84b2037808e19d938e8ff93ae940808e037938e96fa3fe507918519dc4b2037808e17e84961a090162c48eee0898b92a0f94a21d6815252f44b3037808e0a4857a02380de0a485fa11f86824058eee3bf8932089a19e)) (q (ReplayFast.packedGroup 6 0x185327fa95ba9b995f914cc03a3c5858e08d80063dd8f8e3e0a19e3978fd22be8732a30853207d8a6a56e88ae124a05291580c284f95e914cc58e08d81f6549813604e87d63b589d6814971a14c4ed7436a4591cccafa3e08fd23e38e5e3c5803a0018732163823607d8a6a02194fe22ba0524e480c212781aa91598592becf76867803a0018afaa308ed51f5c7d656f80ea8144ed7585a29e5884afb00e8f1607d8a6a0018732278c0865454733163823607d952604d813a56e90ee1cc47d756f90f21cce05214cc0e600c44e71e9885900ec4e600e82ab0aa84bb15989a208985f23fda06d0aac9a2400856617c852a33e82263fd86823558a7a0aa8a9a7fa8aa227b89e27fb8e8e3ce8ed62528d9a14c87322be8b4a0ed87d50aac56617c868235582263dd8f7e8258ed23cea51a7fb831e14c8d9a0aa809211f8b4e12e403b139803a00189a25859e227dcc8ae2a85e2358589a23df8f3a7dc93d13c5c0062a3830e0d94e673998f15241ca4a24158cb23f88fa13654b71e9a34621844e7001803a0c38a8e0d9949213994ea26888ae2a88f8e3c09472521c5ea42a531b39798ca0a644e70a781f629a80860b0949252184e6343a46253e8de27888a421e987e21fa94b67df9bfa24094cd139c1f629a808652494860a782c253e8de213998e629087a61f894b67ed44e7524829e26884e6854848a1a0931a2518ff5854cde20b08a6a7888a421e987e28549f3652dc8ae22194b5854c6721918de238784367955e232598e75139cde2178a65a38784e610d848a7888666790548717e82d253a84a28cf938d46cc5da5214e732218e7100ec006268803a3518946355a69e524a2062a88f76825a16a39d947100ec30e2a380060d981f626891b200ea21251ca1ee0ac85ea3e7831a53ea096881a21900ed492545803a946a6e682595ba3dd87c146cc30e2a380060d981f629a89a2021829e46ca152884c22615985f23fd8f41854c1260b08a6a42b848a85494ce7fa8f8e397a1ee069888622994be95094a187bc142054a54a52f615342b81260b08a6a9b9987e1a694a252f8de2229815253e85faa1151b30b0830e2a380060d98a6a2688a7a52490ee0898e625888de21a695fa23b9fea3dd8f621c0a2ce39d95ea259870629095ba1f8a23d1a6ca6a23ca0fe5e544d3030829900ed49257ea29654540072a3830e19883560018c8200e869a13492291f0c8a62a844d31a684d20d591b21f091da9fc924d1f0cdf2268820e9b987c2484902a229a12f87c8aa146cc356134869a46c860e0d5858a54984be1509716081a5c946cce6246c469b1348356001869a086a3e62a386620c38c8200e954e2a386620c38c8200ea1522a386620c3803a50080d284b6153854860e162820ea2a615339894ad1a6ca6a13480061a682c2854a1ee884622722e987e1aea40587bc21a39889a22a390ae61f94be221a1ee2a862130868e622a394ce7faa1ef3dfa2328848291854c4d21a6a11a08684d21a6860e16284be15095260fd838e5c5820696e803203485828ee911d851c3f6889611b162820e5c560bf1e9a6191a6c21a353a3e61a6821a083a6e654da3924eb469b0868d4e8f9a9068919fe9134c69a2a38356198830e0018c8200e922a1a68356134927961fc8f22a087a622e8c5661f58632a0a2d95c5c4be29a8086141850e04e9861134c00698184d20d580068d49716083a6e626891b2476923a12ca1ee4848d569bea5195c5c4d20d580068d491b248e84b22219715812e54e0c45fd71e9a779494ca821e988ba315a0223038c0a8994b832218152969469b001869a2a38356198830e320803a5aa869a08689a21ec8f7e88ca89d1ecdfea2a8a43e5bb469b1348a8e0d586620c38006320803a08689a2318862e129a5a21a7855a3f1869a553a352268a8ae559a232221a34d1a6c9a21a682b244394ae58d85fe1eca76a5a1469b8d4821a268869a2a888868c9a2051a6c21a3dd8f7e825a232946a88d134e632001c0061a6835649a40070d5869a001821a3538a8e134943e03485828e4a3ba59a8b825b840071a680065c3517f1e988b29024fc722980d68ef4eb3054a51501fc13a01f4b839b9a202072a2c91a6cb821a680060d58546a2591b12e0c8ae2688aa23dfa2322e0821a0018a8e88482923f14b831518699095c15e095469b1a680060d589a222b8aa23dda19e1f0d27a49491d91a6c0061a6470f7b09ef61079d3d1acca6a28e82de208469b7f68f7e88c8f76086a212825821aa2ba4fa51343730e4847504be60204b42af2e686ca052cf0e3e9412f221a50d001c7c20d5800649a89a222b8aa23dd826e825835604b91b22688aa23df8f3a0d59f72461412f0d58de247e8c2a31e923a031c15294440070d58a8e03184d245f80067f68f7e3ce9ff6086a049041ce1e30a8cad001cd0e45f821a2a383561f080c61349fda3dfa232884861a3788006041855a386938e509895a99a41071a69425001d17e2a383561f080c6) (ReplayFast.packedGroup 6 0x9da8236163902a29281425a1a1f25a28c662a8982a219a059043c2b22688a8e1f08f763e0a0968678fd29468292165810e12694929408d7a1948ac1126d47e22b8d7a19493ba3888b8a127a1e50a4c9a21f08f76825a51a3df8f2e0ac82925749492940a13a1ba95ea4f48a3657e8f9a3ec95b90a4c9a21f08f76867810fa309621041c30e2a380060d9803a268810e041852a2288a4e2a68f823f4829235e865284593ae38895922e2849a30a889a32c42930a4959212e94710a4c9a22938a9a3e08fd23788646387a65a30a84ae0a494ea2268cad228d54e5a6a11612e94ad14ac9a214a8a4e2a68f8e3c089fe52195a256485fa12888a127fc9fe39884ba5c349ff226a69e2688a4e2a68f7a3ba94fa53a85fa2dda64d14ad54e52186f5041ca8e26887c21658f823f4852a5748ed65458de2191810514acf165219515043c30e2a380060d9803a629810e14a8236163a13a8458a1a28d8a3e1ba957655393ae7fa8f7e3e38f2e3978fb254da0523e683060309566049a59d1bac58e08d947a60a452b04389a214aa21251c452b31889a239d8646256898225e8d4699686ea12b829253394ae226848a04c9fea3df8f8e3ce8e5e06b81a639c80c205094be0a6885e15688c2366938e2e494a10a4c9a215985f214a410f268810e0a4948655395a255d8a4e2268d4e17ea64e7fa8a0627f8f763de8f7e940a572a0f8eea3cb95660508c668bc954e22680de54d983e7f742931bd89a22938a9a3e38f0212287d653e8a8e17ea33e0a447d715985f21a046f752b8e625aa410f5c98a6691889c25e597e634f900208d858e0a6982a1bd875e039a75661d8d7e29989c216382360a6a082549a46234f88f21f58c4e82a80323388bd60435003268a462343900251c89a29188d0e4008a6627088f25c9a17a9b894ae53ea69e293889a17ea64e372a489629d8a6001900654558a70019516001803a0c38a8e0d98f16521c58e8a84f175888e6252447c32a68a4e57446eb29980869b8906d14cdfea55d431723da61500ec6ea0c5853200e80063c587c216385ea19484aa7c59ece514c672795535b086857ea1946eb0c5853200e80062a3830e0d986ea7fa8f763b887c20ac85ea429c5da16f48a31a0857a4eb47c3001803a0c5830e2a3836616381f68458a6a434a58228f830604d813a91646eb1baa11626888a255d82b29da96b21e98c5e3e6a0be59581424d687c1228c5ea55d46eb08d8d7a16381f65498a8629a88f227097965f9829a1baa06a96b469b12281a5134e8c222ba12e40a43171348f1614c803a1a683163fb8f8e3c08d861ec970e52195a10c5c5fa2688d4e6168f76825a19e9138a060c589423818c2aa0f814262c8f7e3cb8d8607d858e1ec98a64298d9256487a621888a2514a535629e19e62c90a62e19591616dfea2a888ae5b850a717ea19ea0f98b20508d9280e95351a6c4d200e85323c5869a2688fee3dda09636187b256882b217a831a9da814295296d53fbdfea5bb47b316381f61eca1fa12fa6113dbe60e141469b268869a1f085fa3538f76867a83e91398b238181423728c2a82f8d921ecc2c212fa1b51a6c9a235385fa1a68a9a7fa8aa227b89ea595888637f96b240a87a6616a4491a6c5fa2688d4e3dd8f7e867a83e3cea44e62c8e060508a0630aa0be1a687b2343a1fa364c15255947b32338c2a3618d96364855a2df8ce2303823607da91272fa0511a6e76a59144d300e8f1614c84d25e586c29188d0e8e381fa27089a21a687b23fb8f6e5c34fef27081fa8e3a46234397961b0869a3df970e2289e3521dc58e62997951ecc9c207ea38e9188d0e5e586c259e869b268869a2a8874f22988ae59a469b2688d4e17e82363dd8f7e825a19e3ce8f2e9138d96281855a15e83160a689420309b2a4fb44d33c5853200e89a23fb87b214c8f168e3a4625e586b600e8fee59e8b3629a874e134869a5b587a622e8c562078c0a1f5cd2e2bb469b3df81fa29a89a221d87d62e483060a990a69da44d31d38f7e3cb85323c5a38e91897961ad803a3fb967a1ba89a20b781361fd84d25b58a821a6952634b8deea3ba4811d3cf167888039134d7961b081fa270823621d87061d3858e1345e2307e858e5c54fef5e586c29188d0e07e89c208d89a217e8fee1f089a23538f763dfa0968678f3a3cba44e3658a0615683160a689420309b293fbc9a2353a462343a38e7888fee365857a4fb5e2317e8d4e29aa19ea0f98b2381815254d8c2a59182c2889585b84da4a9576d17e48e55bf22195a94e4d7961b595b93b5c8ae58549e322195d91ccc6b20c1453326885321f0853200e8f160018f7686789e2a3087322e1872e1638d865888d7a320823619493d22f18552388849e1109e851ccc9a20018f7686789e2a3085325888f7e3cb88a658593d22e480da8c387561cc95e9278cf1607d8a6a00189e200e8f16163800604d813a54990ee54580322bec38ea0e47d73cb8f3a270a2091ccc7028b345333c581f6))) (q (q (ReplayFast.packedGroup 6 0x44e971227f86c25b548371c188351b0d712276971635a859e1b047b360a97e607483560b08a6a00e912e5b3987e1ec96c160ac1d20d5803a5ee97e707483563cc97155eed61a22185fa51fd4ca5ed8e723dda38e9d6967127fc2c229a87a622e89fe51f487721d87b151fe57e2ea8c0e3b6cc6633846c308d88861b096ee292947e53246c35e581fa8e386c20a6967a030899e1c18eda9d657b722188a15c5c2c229a891e5b0d6c258896ee53e8a4a7fa822617c8f76532a0965b5a54e0c756c346a96c23dd9fea44796b2950a24a59556c3825a19e921949287b85fa56bc31a0c78a0624e51ab0c394ee3dd9fea533a67e46a54ef921949222185fa22854e789296453d6c1522218f5a9d694a1521c1f652154cb2218a9e2288f75521c59e29aa1fa02184be34d813a0e0850551fc5e2850547b3038cf5514cc2a1298cf1510e23a2a84647191a5794e1cc6294e4e07825a19e3808e0628197b949bc5fa3bb8efe3fda19e87ca69224e52471059a55488c03a49988ae49d8cae3dda09609b8eb248d917e48391822f180fe036920b2e399e946ac1522218f5a22889ea468cf762a750ab88e9fd9429cba6370509f74f8696748509b1af86b6208500322b96c13fada0e0639b513e7d71231d94f13e6c0d64fa4deb157868134fce0624f9881074c1d20c38a8e1988365241ce6e88ca0963df8de91bdc6c2241460f1e9a421074c1d20c38a8e0d9803a183a15649c460f269821a0c38a8e0d9861a84582c2378a15629a803a98a8d3e6168f7e88c860e0c181ca8ca8f9a1bd856a511460f00e830e2a383668558e72049860d39cca4a5ba460f0c38a8e0d989a66168f8e3978f7e88c821a84582c2855803a3e686f6269821a22b849239c860e82381a60359412050a03a4fa46f73e38e5e3dfa232269938a22b86f53e6d4e650e8ee30348ee134fc2c2378861a0fea65a1338a6a2a1831608381064888d3e8e84f1787ca13637ae6de27ba38131dc9a6086860a35687a24d089ee8004ac3356a0011e3cbb61e146f7034860f29a82620728c760c141d30c38a8e0d9854618340cf03381d2098460f183803a1bd9fea1e38cae2478ac222b924532bc7c222b92651e3c9a67f6985a24797091bdc60e3dda096867878e1bd88ae37a926d1bdc78e00e8a6a0c38a8e0d9860e1bd891e1698f823f48f8e3978f7e3cb8f76867826e825927a29aa28a46a91a23ac898e46787a6457849e31b91960368b8e06a8cb21d581429d84c6f127a03a98788b291581421139e12049a3491e3c30e2a3836600e8a6a18386f63dfa2323dda19e82582c208689a632b8c6e22b88a637a94ee510878e3b8c56a09a4deb22ba28a53a4c6f32b89a6086803a29a830e2a3836618386f62478f8e3978f7e88c8f76867a09637aa28a31b8fc6035856a0989442072808631dc126a4e4c6f0868f7e88c82c229a878e09a8c4a15a8142506a03a4fc478f03080d250690864fc8a821e989d2987871222c8c7631b878e2eca26537ac9a600e8dea034938d37ac21a3e38e5e3dfa23229a826231281ca0538146021a87a29a826a09885860728ede021812606b8492427909a53281d20738e2932bca6a1838f762218bd651388a209ba0961828eb24e14c4b0868f8e3978f7e88c8f76825920a09a46f73dd86121bd92723e38e5e3dfa23208689a6034826a098855a15a81ca1a794e6021847a22ba3c92f5c1522218f76825821a2dd89ee0c446f7867a0964e2a28a512460f18386f52ddc9a60868f8e3978f7e88c8f7682580d248297b5183c30e2a3836618382c212f85d6379858a1509526129838e0fda5f65c5a11a08180322b48d428bd46f70c38a8e0d9803a1bd4ac37fa8aa2269924d27fcdea31285bd228c26e82581520c7831a250a3f91d2c21a0c746f729a82c212986121d2a5f61bd86ea1f0474b319874a16f47c32a889a649c474b28d88ba9018c561ae8be630388122c88ce91bdc6123dd84a697d94f2867a0968a297111bac8865b345bf2a087a622ea346901437318d837213545971009d6914ac2060c144d37b787427bc44bb17a8f8e126cf0246c429312287d500ec00600e8a8e0c3a7f5043c95e1554107256983a3fa403b0c38a8e001836600e89a204182b204385ea0a484ba1268a4e2a68f768258ee285a8216134858e35e865216f8e221549ece1109451134c9a22938a9a3dda09694682b217a8fd642a94e912ec5ea0ac84ba293a15e3f5970e1289c821a044bb26896aa13496990a4c10e17a82b22688292318849a2938a9a3dda0963b8a51a85a8216250894642989a22938a9a3dda0960c681423df8f2e3ce8f7a8118fd6226a50252fa2f252884ba533874a1b195ae1a044bb918a28260a449b17a82b212694ae1ba94025a2857a1258a4a3f58681126c226159a86612594010a4c10e17a82b226882922938a9a8578f763dfa0963cba502946a16a0c696d653e82160508c66163a2f259e982a5bb8fb251342930ac89a25aa86f6353a8c28578f9e) (ReplayFast.packedGroup 6 0x373815e47291d22638a4a7fa88ae1e88f763e38f82463a09609b8e5e3f4859a3ac91c631b9161057cdce0c38a8e0d9812e29a8c761b7886622b8df6431946a55c87a680ea61e1668d6a7fa8c2a3dd8e06178815e11b8552092813a8f546df31d89a6086830e2a3836604b8aa23dda0968678ee680ea61e0508c2a0c48a0637e8d463dda096086a03a050831e178831227b88b21c4a61e26989d229a8c4a2dd80c21e086b61b7936a166815e11b89353b9c12e2698aa23dd826e8258a6a3b98eb25594ee75578bd64e94dcf04b917e9b981ca37d8dce4764df722b88865574dcf269821a2a88f763dfa09609ba23209880d24e98eb24e645df04b95a204b85de47647c346f87030369161177c03a29a812e0c38a8e0d986f63fb8dce4888f76921947208687c23fe87a62698f823f48f7e88c8f2e867866254d80d63f182623128142051814e56490ca433957603381ce1878e2a3b78ee616185de1278b8e03f875632c99ae37d870224fa4fe21851a303493953fecfee2a388e64c695213fbc8ae229952d1f0c26e8258eb23fe952d1bdc6e60c38a8e0d986f63dd87c2468920a9949fea533a3fe3fb51a31bd8f768929fea1b98ac324796551f0c6f63dd9fea1b9830e2a3836604b87c2482a65255e91ca31d94611f0e24a54d46f71b9830e2a3836682586f61cd82b22b0821a81287c12b0e51a97f91b51f0e51a0ac821aa0c8312178815253084a6166869d1bdd2221b9812e1f09fd61bd9fea4729556269a7991bdc8ce0c38a8e0d986f6477830e2a38ac20d946f72ed826e825821a1bda48655a8886514a50d1bdc9a63dfa2323dea0461bd855a166826a03493691bdc9d22eda1a636d897a35a8d0e1df86f651847c304b830e2a383661b987c2477a48697f918d1f0c12e0c38a8e0d986e61f088ba46888a64c6c0d632bc0fe6784c6b255a4a11f0ca6a31a8cae2b0a48631a8dce1f0a5fe517522324786e5482c9be2338bb61b5a6e61e1877e0299e25468d53a92191a147ec59a96451a397f9455373e24a2a889a646f4caf09ba096477953a931956931ac88622995212b0e48646391c616697b6178a2dd1f0c21a09ba0963fe8bd64e547370aca19e8258dd65f146e700e86e62b08e721cd8f769b78cad1cdc03a2b0812e1b987c25b3a0961cda03a0508dce566473700e8e721cda15e5c44ac300e812e1b987c25b3917e2b08f7632ba24a7f696652b0c03a04b86e61f096ce45fa0961cd922293e97111cde0961cd958e31a80fe2f1920a4ea47c322187c23dda09646895991b9c12e29a803a47e87a622e86e69de8e722a3a68e2a68f768258736229931a4758c6a90a8c491cdd676483a4fa54c46e700e812e47e917e2b0830e2a383661cd86e54c6e42a373c2b20c683121818dcd1cdca8223c8a6a28f97de22e858a549820e0c1813604e80321c8a482a328dee341850d1b9c6e623c87a622e8c5629a98620b7881620786b630287352b0cac24c6a0963dda24a59c531b94691ae93e94f547ec12e29a803a5b388861f08f7682591a24758bd64ea51a305482b25e98312373c21a49d4c6b54c80d64754ac3475946e31d959d267c2262b047b317c85fa53446c305488865328aa227b89e624a831a92ca8c516fc93231a41d327b8a9d04bc5be074812e1b0803a0d591a104bc1d21b085be00e835626787b284591aa30a8d622768a6a0b08a86378831647e848e22b812e9988aa27fa89ee27989323b58c6b0548dce20e412f22b8c2a3588f763e38f8209b8f023f48cb22df812e52f85f21a08c7231a855aa10412f054979a04b51fb53a96c608985f2054888604b831e279a4b546acd621914ed7539a38e5ac49ff24796e11ecc1d200e83561b085be26782c229a87b257a8c7a378986223c95fa2928d6247e949208989fd1ecced63588de205491aa30a812e1ec89e694851ab358a57a17887b25ed8f7527fcde22a1a57a178986225894b6901814221989fd468c99e3588e8731e8645385c1f602149ff9e58a9d04bc15222194ca2a785e23dd8e26825826e30a812d267cde22a182c229aa1165c2961a53c88ae468822617c8f7682597b60c796ce0508c7a52d45bf1b081d20d5803a3e18a6a0b08de216f96ce586888651f85f284e94f121dce1a17881522218e1624c892a92e8a0298b45bf31785bd1b0c1d20d5803a1b0887626796225c384a227f948653e49ff08985f224796ee2638ff61a0855e513499f5c4887727f887646a8f3224794ee2768a6a08881f616a8086049813604e931a9218e4e3dd9fea61696e226788ae12896563a181a54c6d4ea42b848a53388ae00c9fea08c931a3e354ef5aca62252f51ab2768a6a58595ea3b587b23dd8f8e3e0a4863978fd2524823635a859e8d88dba2c7863615493d20e48c6e2ef47b37fa87b28e395f921dd70a22b91a23dda48621d94f1468dfea9d696ea8e396713d6e48646849ff5ee8f3253b91aa3dda38e1ec85fa53289ea3d647b33b5a75a56e46c3074835600e87b2)) (q (ReplayFast.packedGroup 5 0x9480ce2a3830e0d98106358a5d6051470b34c89be801410709481051bde222a0c46e70b0a7a51b7cd5235245df2749019127c5728df431321fa6f9051c0ce041830e2a383662698a6a12781468258f7617783122748d622a1862e3888e1a31c8a3628f8dda1b7886622b911287686da9d788111b7e5e25ac911a349a2010c4cd620c445df051a0963dd849e0338106358830e2a3836626983121b7a5e224796b10c4c152221a6aa8d5414712780ce0418d620c38a8e0d9821a04b85de05182b2946a8320c485e20548e223868dda2748d6244694be876859a2ec8dc1051cd6205145df12780ce0418d62086812e05182b20c4815217786df22b88a658f45df2a388e64c69645161ccb6205414737d8146559449f0c38a8e0d980ce0538105082cd62169a1a5053cd624e7414708681520c4831e27b85e28f78e223dd8c2a7f84107269821a033830e2a3836607b82b2041814645fa03a8d481420c4a0963dd9859051c10607b803a051814e0828886400420b8258f768f7a4ae39c414f00e80ce07b81468258f763a3a23204189a6086830e2a38366233814e2a58886445862e98a8c62129a60a3778cee303a291053c9a60538e71051c2b2086831205496cd041c1ee269821a033830e2a3836600e81468d4849e0828e8e825a2323dda3de39c96720358262072862e31e8e1e3888dde041420b1e982b2086a8320c485e2050a5dd051c2b20868a8e0518312161815208241475b389a60519671161c2b29468312054a29e52e449f22b88a6599420b2399642400931907bc12e057c03a566414f1b5820a9b989ba63881ca07b871a9ab8261051c8a60548835033c6f605780ce051927a1b986f605780ce05182b2086891e0539fda3dda0960c48142054a03a5b5414f5b99fea3dda0960c48142054a03a5b241478578dd618187362928f761b08146576924d051cf167f6902a3808c2a98796c5033c15e1bd85de49e803a0c38a8e0d986e61bd815e17786de2478b760ac821a2698aa23dda0960c4814e05181529468f823f48f7e88c8f2e198812e2f5826a098967a44d91325bb80ce29281ce38a8e2e3b78fbe161849e2e3875632c8a921c28bfe3104bd7035a3792ddc5de5c346df22b88a659b45df1cd8f7689292121cd8f768929fda59a415f1bd86e604b8a6a177815e47795967f688ae1b7957a2928bd655aa03a0508b752f5c8ae0548a4a2ddcb764ec46df04b8a6a45f956a2f593b1057c30e2a3836604b8a6a) (ReplayFast.packedGroup 4 0x24ca16a8258eee46c4b832dd84ba03ac0ea082835657a4b7704b956603acb7603a85ea1d540eb082812e03aa5e289295368e395752ddc20a0d580ea978870b892939257e40eb05180ea35881ee3dd46c30d5812e54540eb082835604b80ea1b0870a9788b765b582b2375a3662a84b77555a38e89295211c2c12e082835603a86c23dd8f8e3c0870a46c8a931cd95ed1c2c12e03a95651bae19e82595ad1b0c6c218185ea57b46c354185fa55a40eb082835605180ea97886ea1b0860617a891e57f46eb03aa5e20828356051812e1b0891e55e85fa54240eb08283563dda09622880ea93585ea58840eb3dd88a21788f8e3978f7e3cba096054814608289da0d5812e29a86ea08d8d6a167854a154a36236e8b7e13c829a13b80c20288c262e081a25c78932049a33682a80ea1c249e709ba096031470b3f694fd1bacd523679519082c1460418a8e0c3836603386ea22188a622b91fe08292311bac106051923a0338d6207b8f760418a6a1b0a5e235885e23868e22376924e412870a87645bf2a78aa227985bd07bc152825826e22885e23888c2a944414700e86ea00e96ce1d581ee051835600e85ea586483722187572288f761b04147041803a49c4107))))) (q (q (ReplayFast.packedGroup 3 0x3d8056018882234d8b1a36f46c33dda0961b0a51a0518356524460f05a860d24ccf761b081460d5873658846c31b0814511be03a987846e11c8551082c1460d58f7682580ea04b803a544a51a523820a12ecd7a31ea92d082c12e00e95121cd961d051cf7682580ea041803a2a3830e0d980ce082a51a05191ae35ea5d5082c0ce2a3830e0d980ea041812e00e91d6051cd6297540eb08280ea22181467fa8ed5051c0ea051820a22188a622b893212e812e03a888655949330d5812e54195aa578a38e2ed89e286489da825a51a520859e94f8a9103acb7603a8b8217a8aa2) (ReplayFast.packedGroup 1 0x3383567fa8709051c0ea082893235881461b08236167846e276971a167823635887a629a8c7a194a8de18385523768dde07d83920a68aee)) (ReplayFast.packedGroup 0 0x33c146)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,13284499833375),(14,21640823327),(31,7755433908709509),(33,29576997004),(35,21506589215),(44,4439367835568381575),(46,52260007),(49,11771248832978463),(51,8950939637809183),(55,7473132548426298),(58,14183769096735),(63,52506761),(64,34290131615),(65,14109127228953),(67,8670293209736358),(69,1750639122732821512),(75,14112633700895),(82,185157),(83,34290918081),(86,7296517979840132),(87,8738527735215135),(89,24202298040397),(113,6592073953781907),(116,47270109211),(120,13352152929414),(123,14548702177828383),(124,4476807771353143),(132,14663325914246),(136,49099411),(138,12252776573075),(142,25543392915),(146,13356179985540),(149,14251008269956),(151,19248976242696),(155,211791),(163,12665898739848),(164,22006489968159),(167,114368),(168,8812271953355930),(170,8328092872223),(171,529875341137587553456132),(177,23932512403),(178,6838846402403460),(180,22076029452862),(181,13356717902980),(189,42018956),(190,15145573099660),(194,7826077123163274),(196,5174290186064117270),(197,17209723291290),(198,19662099985422),(199,19662099983374),(200,10066995192540174),(204,11016497343630),(205,17548070436506),(206,13078217176206),(207,13078217174158),(208,13078081645710),(212,25953123993),(218,20079519484420),(220,2199276666274933978254),(222,4060005525695512089),(225,20217226874374),(226,20217230544390),(229,15896651830404),(251,16265550367),(252,2032968233056112547972),(294,58133347387),(295,3887010409665821159958),(300,24467488279),(301,21043475934259),(302,66952887),(308,8176268057276425),(309,8108099708481178),(313,16383207119502),(330,29568342149),(332,24217758777914),(336,13081444705446),(337,50689719),(353,2217886949581218223244),(357,14315683871281),(367,6344945232814816794),(369,4511425704497872571),(375,17143019446473),(392,25953136287),(393,14868009003144),(396,34276195990),(399,34288006839),(401,34290130107),(411,12116119813689),(413,24742281281),(415,22005416229948),(422,18702452136972),(428,16245362606747),(434,11406618723912196),(435,5840788570236004868),(436,22280833894933),(439,8949636802314815),(441,12531010440324),(442,28398205812238),(443,16315023724741),(444,14595962014340),(445,1750498386058690073),(446,15696547383940),(447,31865277069),(448,6554748382097417),(451,31723702328),(454,13839362495620),(458,15833181032070),(460,4259152723938977932),(461,55465244191),(466,19662099984910),(467,32264733265),(468,22962928652831),(469,6676547402783),(470,29581197452),(475,31328406153),(481,15970888681608),(483,8777498014091400),(484,3754291412116249732),(485,8743634630175),(487,17555872908478),(488,4475093415652895),(492,4583128826527383071),(493,4294759445659458692),(494,1182753896725525078054541),(496,7049676656750601),(501,11267322863706143),(502,22830057036362),(503,8950591327842825),(505,4511953607518947994),(512,33750894796),(518,16245767637132),(521,14937676148390),(524,11760047558270534),(525,13039860767),(526,11759150178276366),(527,11759150178274318),(528,11759150042745870),(531,8460703375923343),(532,16383207118022),(533,14321487285390),(534,16383207117966),(535,16383207115918),(536,16383071587470),(541,4602484632720809503),(552,28391902051359),(577,19323208351257),(578,2784866608901663),(579,3139700709853194399829),(580,4530250790168795788),(581,50672268),(582,15147331848340),(583,127701),(584,16796599290004),(585,16797136160916),(589,2272451012076800382084),(590,26267917777943),(594,7588219999861902358),(605,31733932196),(612,2784866206236182),(613,59078297),(615,4476807367376410),(633,28395928854047),(636,32274501348),(639,33483186260),(642,7516303143849202714),(643,53549703),(677,24202299093072),(678,47270115416),(679,47270115408),(680,47270113360),(681,34288812751),(682,30256771280),(683,15491466895520),(684,30256771232),(685,30256767136),(686,30255718560),(688,33472686152),(702,25147043463),(708,28642218681),(719,28507736741),(727,8213862748890262),(732,8142874722520726),(753,33349030600),(754,8742243837465118),(758,8354875116201114),(760,8425243860378778),(761,17279518606523),(766,965136932820927163678233),(774,32274499788),(775,63036108),(777,114340),(789,16592452820682),(794,33481133752),(797,8740407098905),(811,14320534593544),(813,32274502853),(834,17212950832818),(847,3529349403376032456254),(859,8671741968487078),(861,1173121463805031438),(868,14181191925263),(871,3465321331036290591),(877,33484296376),(881,32140284616),(884,34290121406),(890,11263474170355753),(894,26267917806702),(895,26267917806654),(896,26267917802558),(898,13449173917031486),(901,29576999564),(902,34291182782),(903,34291178686),(904,34290130110),(905,17557085609150),(908,6697698744894014),(909,5316572067735800836),(910,207637),(911,13238067549745208),(912,221977),(914,30256767177),(917,217873),(918,219921),(919,221969),(920,8743639346719),(921,166677),(922,62223498),(925,66972859),(927,17556950058137),(928,12426138184068104),(929,34290114235),(933,1173121463805031446),(934,221983),(935,20285677914628),(936,201509),(938,199463),(941,188199),(942,7469543536734217),(943,199475),(944,201523),(945,21035958691349),(948,211767),(950,16593130201295),(952,9857678891561494),(954,213837),(960,222017),(961,4186670913416106544),(962,5858697831980762146),(963,201541),(964,203589),(965,29493690908185),(966,207685),(967,208709),(968,8743226719769),(969,32397160608),(970,28323174423564),(971,215881),(972,33469329049),(973,16519536869937),(974,215929),(975,8354461990884038),(976,42966744120),(977,144145),(979,2290839871045146),(980,217935),(981,20218437193225),(982,4475093413555743),(983,15489718126728),(984,7444104811786046486),(985,16383071587487),(986,208745),(987,4476207660129150100),(988,201581),(993,66974395),(994,39487557129),(996,8174891275718697),(997,6767926818665001),(998,8739484290003465),(999,4584395468762791449),(1002,34274635407),(1004,11548800530551337),(1008,1885176131572788641304),(1009,3418941219156502),(1010,4124416848988676),(1013,11300861594058266),(1014,4582706887329611295),(1015,27020186634756),(1016,191301),(1017,191253),(1018,3753197116437044233),(1020,16799283110004),(1021,11300861057187350),(1023,19662508932622),(1025,66970299),(1026,21998972989481),(1027,4511883240118262426),(1028,59091664),(1029,2292090394021740054),(1031,2292090394560708118),(1033,11429486858281),(1040,7895334386683935),(1041,3970782161138690180),(1051,53549700),(1062,16247378249356),(1063,6801875431088164),(1064,2216893055793504510006),(1065,8777844702417592),(1066,2039045970500791316),(1079,3826243522003241536),(1128,7049665919332873),(1130,34290916539),(1134,114353),(1150,33470901936),(1168,15421656855129),(1169,5779872394797604),(1170,8741145934869076),(1172,2226803125832959751834),(1179,11302923856282143),(1184,1903479815300374883343),(1198,31860293261),(1200,16662522611906),(1213,15352406820944),(1228,1116585389422719347036292),(1232,8465531026969),(1236,2033040465122312136837),(1238,4261783720181273),(1240,4042275347587439168),(1245,7190135111184921),(1247,7471614260455481),(1249,34291184369),(1255,34290131649),(1269,115353),(1287,4041639283470139961),(1290,32805062804),(1296,1750498385244466196),(1310,8495407382502064),(1325,2310138262135676155022),(1333,30254925972),(1353,93843),(1354,20080727443977),(1361,55932556),(1366,8495405637407428),(1371,19657937924622),(1391,3718016174550978624),(1394,8671254879757462),(1405,9859947972275220),(1417,8988539689998536),(1427,8601301947593876),(1462,15420046226005),(1479,17140997254809),(1481,114241),(1483,17140733544596),(1486,21043878585874),(1490,8809174864835733),(1497,29046966420),(1498,33476151444),(1499,8987161402094733),(1500,17143550808771),(1502,65880212),(1503,7332188635869832),(1509,55937177),(1519,6891571704803900954),(1522,15350261967935),(1524,100005),(1525,2199422119911302156368),(1526,42021516),(1527,4583483298533962906),(1532,32808217284),(1533,2346201817042747686455),(1536,16248049867459),(1538,33468268697),(1540,32265832045),(1541,4258306848361576504),(1545,6697698744894013),(1550,56732355),(1554,58548388),(1559,8984886916705823),(1560,8811239547181722),(1561,8741420821203092),(1564,14868144796308),(1567,2226803337077839197850),(1571,34289608379),(1579,61164173),(1580,26267917517371),(1581,17556950860472),(1586,28368792755),(1589,16929735402134),(1592,27971127435),(1623,4185825808144715817),(1626,6203878968185385),(1654,2143575159334322085929),(1662,6203463699599374),(1670,2253678528049456635916),(1750,12113723592752),(1773,4402421487757457456),(1781,8598480542018104),(1782,4402422449830132796),(1823,4582425427116588575),(1834,30256763552),(1859,8315628489308208),(1860,16243344099390),(1930,8175853072579625),(1937,34291162807),(1983,8389848203586158),(1984,13696690890888),(2012,47274312280),(2021,30255718093),(2037,32400841417),(2038,47274312217),(2041,25543392918),(2042,92324437),(2044,49102489),(2045,25854794034713),(2046,17548607307414),(2047,25543124622),(2050,8773574548860040),(2051,4261783715721736),(2052,10103969626205192),(2053,2182033468607962120),(2054,1097289300864635915751974),(2055,4439367835568378503),(2056,8495681052187332),(2057,59087561),(2058,34288008379),(2059,13237654827074073),(2060,16383207117471),(2061,13356715543684),(2063,16383070510219),(2064,2182033196957318681),(2065,213845),(2067,26078940292),(2069,19257708261896),(2070,16383207117454),(2071,21516594318),(2072,15489719176334),(2073,33479309472),(2075,22005416229944),(2076,17075374762163),(2077,4331844943832257678),(2078,17209723298955),(2079,8601373761398897),(2081,5174290599591316502),(2082,14319173534265),(2083,3419217036333593),(2084,12527377613369),(2085,211743),(2086,24603865736),(2087,104122),(2088,101029),(2089,17074703667395),(2090,7753913339022468),(2091,4439684908055109270),(2092,62212740),(2093,63036132),(2094,28506688165),(2096,27432946341),(2097,59853453),(2098,64309901),(2099,33604335282),(2100,25854790888985),(2101,4439367835572841607),(2102,15696548432516),(2103,2111702527254995972),(2104,29578575500),(2105,32274502821),(2106,10774465837557287),(2107,17205419664531),(2108,16868545252552),(2109,62232741),(2110,62223501),(2111,2309849960703314965645),(2112,4511953607518925965),(2113,8705408049162376),(2114,8811378329097355),(2115,61437069),(2116,27702433418),(2117,66942647),(2119,28641167508),(2120,34288015031),(2121,26328300023856),(2122,2291115287920153),(2124,1118157381336404369464),(2125,219935),(2129,13356716336262),(2130,8989158576345794),(2131,34291176167),(2133,34290893499),(2134,16524007542949),(2135,8740416812575),(2136,8495335842613384),(2137,65389249),(2138,19662509981206),(2139,7754883076794508),(2140,2292129221737740344),(2141,32405565645),(2143,25146769567),(2144,16661043315899),(2145,17555867409097),(2146,28630398105),(2147,29569922201),(2149,26267917779511),(2150,17136700190367),(2151,211839),(2152,196449),(2153,17144230548152),(2154,16524545215688),(2155,181057),(2156,6486037373407781),(2158,17135753573012),(2159,50687647),(2160,6768202503454263),(2161,8773574548860052),(2162,14595394646537),(2163,17205419667098),(2164,34291182833),(2165,17144094510274),(2166,17556010027202),(2167,17144223945273),(2168,13081847623334),(2170,19662509981209),(2172,220001),(2173,16797136956100),(2175,32274502889),(2179,17556546614943),(2181,17557215627458),(2182,55323177040),(2183,25140739734),(2186,4060994891174455437),(2187,17144362944706),(2188,215833),(2189,181017),(2192,37740656665),(2194,92324425),(2195,17549419704496),(2196,30089970225),(2197,17143955554999),(2198,3501489358032411268),(2199,59076255),(2200,16524007018663),(2201,1107159247668909791868570),(2202,13288006053536),(2203,25950240921),(2204,50672264),(2205,9857681311412758),(2206,196431),(2207,32405567689),(2209,32806906521),(2210,26289259703839),(2211,24266715721776),(2212,17556679805122),(2213,6677213244959),(2214,27417449609),(2215,66970295),(2217,19731230257200),(2218,1173121188927124502),(2219,4476739051877944),(2220,29039083673),(2221,29577003156),(2222,59076249),(2223,29712021170),(2225,62232689),(2227,17555867409094),(2228,15145839962245),(2229,18710643350536),(2232,25146769038),(2233,14664681469081),(2234,7931631050267296),(2237,32808988850),(2238,16385488820896),(2239,28321164849200),(2240,25543344689),(2241,8988397954235534),(2242,33484271767),(2244,164633),(2245,8743630945817),(2246,6977933679333511),(2247,59853461),(2248,5779596979229220),(2250,9857679023157780),(2251,4261783857282585),(2252,2301059322084894273686),(2254,66942642),(2256,13248581618389529),(2262,16383207118025),(2263,33484296345),(2264,33481125529),(2266,51304494647),(2267,8777502049804489),(2268,4006810749037784198),(2269,28321164851248),(2272,19662099985433),(2273,28636430489),(2274,27429509764),(2276,4265427729658390),(2277,4402949244878872597),(2278,4476743348141593),(2279,679988677786627498800067080),(2281,2996167613205465097),(2282,8670227180917398),(2283,20438127238),(2284,8777846453809353),(2285,8318658069502604),(2286,3418732770896904),(2288,62747786),(2289,24603604110),(2291,8989158429785272),(2292,8777846453801656),(2294,49888921),(2296,3418733584072218),(2298,8743629372953),(2299,8811377389573274),(2300,16449498068118),(2301,65874060),(2304,33479303328),(2305,16383207119558),(2307,25954185788),(2308,29167271566),(2309,47270109209),(2310,13352958760068),(2311,17075377129621),(2313,51430864984),(2315,33479309520),(2316,30248091796),(2317,32946379498),(2318,276164971490760289780518946),(2320,55918746),(2321,55932576),(2323,26267917808190),(2324,26267917515835),(2327,34276146236),(2328,64072345),(2329,7568867561991580686),(2330,17551438224014),(2331,17075374246100),(2332,13764335571590),(2333,13081841052814),(2334,4006951489215751834),(2335,26267917808238),(2336,16592989691590),(2337,55465242143),(2338,4511425704498371204),(2339,26267916729371),(2340,26267916753995),(2341,6026877340765142554),(2342,8530454180632258),(2343,16245767606917),(2345,4493762873621835912),(2348,171807),(2351,34290105531),(2352,34290103967),(2354,13764333998724),(2355,8847524772546700),(2356,16865848279194),(2357,19670836737567),(2358,960818779090142899208),(2359,48054431),(2360,32405557920),(2361,30241010828),(2362,27417975428),(2363,5064866169173584910),(2364,1588087257246216724),(2365,15695473642125),(2369,17005708940430),(2370,2217796525469534095496),(2377,8741764418586772),(2378,4186670233081126953),(2379,16383072373902),(2380,34288793271),(2381,13699912116360),(2382,34291184366),(2383,17556947710136),(2384,2226803125833630840474),(2385,7226149370399876),(2386,32400841358),(2388,13352957451908),(2389,3501489288642110596),(2390,32806906564),(2391,29577003161),(2392,7226147489518726),(2393,16998448837268),(2394,14595962014349),(2395,17213353486002),(2397,34157218490),(2399,583809385710567435652396698),(2400,66974903),(2401,30253357703),(2402,1163827537165161588665478),(2403,6908251452254768),(2405,8811376985609370),(2406,19664381686806),(2408,34288009915),(2410,9576824807888904),(2412,17549017048218),(2413,14113569838726),(2415,9575656576791054),(2416,8323796319769),(2417,8988951878158530),(2419,27563737241),(2420,8989295610546370),(2422,15969947823625),(2424,47270111824),(2425,33481149112),(2426,25953136816),(2427,32397162168),(2428,33483489979),(2429,33470905520),(2430,17143546869431),(2433,34288796347),(2434,34290131646),(2439,31998188233),(2440,8740414975519),(2441,30255718603),(2444,34288796343),(2445,16592591494832),(2446,63036069),(2447,13351211830404),(2448,5569182390880286),(2449,22830058348109),(2450,1681505132091699915806),(2453,29712021175),(2454,34275423922),(2456,47274312284),(2457,32405559968),(2459,32805857988),(2460,16591650660000),(2462,8953894178684471),(2463,8951423508719679),(2464,9857679029449236),(2465,1173569424516829969463),(2468,47276933720),(2470,31998184587),(2471,34139075191),(2472,34284602032),(2476,19257712995865),(2477,13764334000777),(2478,25953132704),(2479,34288015038),(2481,29569924756),(2482,13081841319566),(2483,8847524773337796),(2485,27556658836),(2486,1034912775658805414404),(2489,28642218644),(2490,8388202041261710),(2492,29577003148),(2497,8600133714397829),(2498,8328094969369),(2499,11016497278479),(2500,25946046102),(2501,17555470255294),(2502,34288808607),(2505,47276409436),(2506,13081845776543),(2508,59091616),(2509,6556962062936210),(2510,7330466070831164),(2512,181009),(2513,62212745),(2514,16655125669525),(2515,8601641915870372),(2516,46221452),(2519,17144229513944),(2521,27832184479),(2523,25944205452),(2524,31871047845),(2525,14663737762980),(2527,17144228180121),(2528,30256742553),(2529,185127),(2530,5318195439232651304),(2531,1034912775658805415430),(2532,4583551739885551135),(2535,4494257177252431032),(2538,15143158494348),(2539,16520348738088),(2540,30917873289),(2541,20217629527558),(2542,20217629527567),(2543,20218434833926),(2544,26881104521),(2547,33347719880),(2548,6837263969882756),(2549,20218434833935),(2550,6489131755068493864),(2551,6489096157701104168),(2552,7894518359997577),(2554,20218434833929),(2556,8740414977567),(2557,15418974878869),(2559,8493819694731312),(2560,16934844335766),(2561,31320526470),(2563,20149715357199),(2565,31320526473),(2567,4474697432590),(2568,31327617201),(2569,48843405),(2570,59853449),(2571,61164169),(2572,19662107328025),(2573,4204967343650319508),(2574,25147043494),(2578,62212749),(2579,16792291459725),(2580,4476739051614256),(2582,61980324),(2584,17205014651546),(2585,2291046163693078),(2586,4474699529753),(2587,1443936746956665878),(2593,34288008375),(2594,53561997),(2596,13081846038676),(2598,32397163680),(2600,16239836559921),(2602,7190693753745044),(2604,53549705),(2606,17074703671945),(2607,20438651524),(2611,7049392791259702),(2614,4583551327031819807),(2615,34291178679),(2616,4511425704497851021),(2617,2291984222296489494),(2618,53553805),(2621,8671741968469127),(2623,21510525465),(2626,4583551040603061791),(2628,8742039296493716),(2630,1989234445294856774103574),(2631,60141781),(2633,2182033472508149274),(2634,13237654554444343),(2639,18710911803404),(2640,28870920663088),(2641,293117888229838530828841494)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31695,get4 s31695 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31695 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80ec17a6df6023285886163cc17a63c601313e8db1803cdd6913a1a29c9600716986a918ac95e18a8709557c21e557536b4da8ef5557c0d626b8562557826934fc4a217d8d3e8bf600315c821e35585f6a14a94520cc70621e8c2e20ca47d7fbc3a27855fe329087e29225fdf299987307ea46227083460ada4d261c492308089217edc9ce24c553b17da486158a2fd1cdc7368dd431b222831934fe19e09b8c2e2228d3d0c6c5fa0c6483b08b95390c6cc2e20e81520c64d13297a06527ecd16344a439252c58a89a43130c4894a27ea5997b3c9ae93c5e371c19519789c656a215e23054887e1c1821a93b90190d8ca5a0d85e1326b80d69365da33558ffe0898311278e0d62785c0b71083d67025d4f3598b9e3705d1f7479e12768839e74c5d1f7479d160eb9cfd747c3a20f19d8d743e74a13685160048381742cb1e71a46eb01086e951ecbae51e5cbf008802e093a801720dda60f39d8571acd623f8a5d238646f335893a69df407701d86f16fdc21e4065b2b0878ee161fca6261f5a4f129a6b962ccb1e3508ada2f04c730ada0e231c80660bf58a7226a08d620e23643358772c68cba305585b2c8a4f514fc98614fa37160fc06e83fa489075cb06075582b270a1f5609c3c22d387420108b063828f8a300a7891b3c04e1b341df1b4804e24081dd09dc09e09d80ed5cec3aa2d380929e34f1f2d3809254b4e4706c9739038cf1e39180e15f9c9027314b772dd8fa55f1cb4e54b57bb13d82f55edccd630757a73368c1d399cae230841df39981dd5e6c72e03c51d3240804e4744fcb240804e3f24deb1258de95c6c21a26c857e2e188aa035a39e406536b355a9193d4e0a2248449f087849d3a4c35a4da483b3a6902e3a48f520548c2e20e571727188be989a3595bbc9d292956e724b82695b0c07a9c156b3906898558fc9da35893a636c55ff0d1822e05ba05d57bc5ce91e55e38c4825d576e6be8c155af12581a9565c9da16a8299563cd3a8a1557b035a5a955cc22e54e84468f6531b0d19319405c21a15f9015557e232a504e5b3968efd1bacafe1ba55575559cfe0f099d9555c3760f699d954ec346817552f0e1a7862e5551b17e821a264550b00e83ed541d3a633854b72a08a6a52d4e27196816e3898a3628f886225f834153fe09e2f7a10a0ff43370ad83354f2c48a12084924f254ef68b817664d423308ca01d539c7ba29049f32b189f11cac7620298729534c7fe30754cf26b90cd532c63a86654c37b09d520e89dc152ec0d2266a012a0c548700484d9520df563639f41331ccc64e9547f296a2e951ac6160d286a1517c62aa2654530d586a138ac20638a408f0d6808d4ecc8c690b522337592214eaca5e0d38ab14e9e14a376a5394e6c12e9735393196a3d94dac9ce2ae531b08b81f616aa1c549bc03a0234fd73bb926e3f5a19e24ba48d49ec63a8f6524f0918709491c6421755003193900148cc62a8f642670878572099522315881f1482cd4e15fa171480c8ba808a48231591ff3038aed38ccd362c68db519bce32609866e71e51df18483fd3f8cd6238846cf2c386cd3aee1ca3ae92011becb221be4d23173a1011b3c9021b38fe23484d1b24086ce3f88d19474ccfa06ca0dd472c0ba0e680b626151c71079c6546de80e0da51b356c887e577518f006800e03d517f71c9b3a05e9a45458c01a00380ed44dc902760513301280526fd477ba2f809a8f681710a2c28a1de80fd445c00e0e0511328f8341433c5629a050cb2c88bc1406c9ae89d471b275871a00c80e61e05003091816e3cac2b60d049e705489e63ca43630d8a7813f9c64e8f64d1f356a8e5075c1b22408cfa0758fe63474fcb33e8fc93fec3a60f29d993fbcf6e94288e93f4d9c21d09f293e0c02a005813d3dbc9d227288e93b9c0523c38c021b24edf3258ca27f24ed7268a1313acc89a04c89462f5e74206949f727d8bd53a3c64a0b3a4be80a89828fc4e7339c9e863249e7539ccc9a3259f9d38be5661524e2b0b9a259382cafe3e28e071b28f0e3ab4df70a080ed2ddcb163f74a932dd8a91377cbee0ff4dcf2a282b60c54d97354a1a262c4d532688aa1352c26e8678839349c9b215f8d9531cc2b6838a4ea0cc4c6f2728c4b2978aa9310c9da36e4bff7429d360ed9cf52f5dc0e70483e27094b830ad83392ddcb762e084021019ad92e0cb766a6841a7434b7710784221029a852a4ca922dd9a4e1099d0d2ddc4124914a937479a661039d4d27dc9f60f383c672149f771883d671349e32dca589251ca4e2268a9d20fc8a696f483b20f883a24fa491250ccf233b88432c68bc10c8c84237f902240a894a84d89fa0c8484328189f6821832116fcf7686798b23df8d4e08785f6a4641d322189e63dd81d216f431b0c7831a25089462808a06210a27a3824933297835e2ac470b0d39fe500dc0362bd87d21bac7421b246c330b9c69183c5ea0ac89a2803a3824d6a096066a21911bcf6e143420b0ac85ea0c6414717e86e9) (ReplayFast.packedGroup 6 0x26283b20ed99a1262c94a66083c2785494b0eb83be0ee99910f1c3c62528bfe0eb83be74643c72629c820f183d6764498b73d9cf20f89d01252c39e0ea9fed0c6d9aa0e99d3d0c5c96a29041ab7fe898288340fb31e8e25023c65a31e816e5764007023831a0c381aa446802a00880fa05c912200181526ce40fb87189960c681aa2a383ee0c6830e06a8d8687183163788aea2b7835e297894a3608a7e72f89c6262a2b6072911a03e903e43d8d2721fa4f103ecd860d7a66603e408f43b8d26448831a06a808e8718316378831a06a913a8c59049349d0ee0c6926e06a462327189310c6e1ca0c690d116fc8f65f7431b0c6912241985be25793a90d4dfd20d49f8916fd0660d3a21e419431b419831a48c81aa87285be188903642ea1be9c290892a7cd560878f61188c34a188491b87d85022464623185a6ca85f85be008801603c8a8e06a8d864468ade2b48622129843e2f0908243f88e622183826764623005802203c8d862b78ad20e68bc242083823e445bf16f8d0e1ada1fa44688868718622412861606a89a21ad8aa23df8f3a88c8a9e425a0d2815834a7f98b7e9764a9f1888a4a42ba08e42045bf86d904a44781aa86f9fea3df8f3a7fd90ad0c6e1ca41990d243b85be0c681aa446913a35386b65e589a22218aa23df8f3a4128a661ad8d26343a55916fc1aa4468a9e43b911e2928d4e0058ad200886428f6904a221857e16f8ed68b880ee4208382115843265a4a9f0c6913918ec63a87345bf2688a9a42b85be41246c3163a8390d4c902701431b829831a260a4c10c6c64a44382ce0d0814243b848a3ac41ef12f858a11b41ab06a835241941ab06a81ee1b0831a37390f11b0c6c2297831a1b0912e2728aaa2198d3e44681aa05480220d4802a05c86c244b86b62a7a13284d90da4379b8534fc1aa44b86c20d4911a1ad802a00894d607293d640e81720548a9e84d9ece4364a9f37c911a2b98ade43a8c7e30b9b950c6d12e85986c107bc1aa44b86c2872a16642d41ab1b0912e872911a2a7831a34f90d606aa29e43141ab29f971e40d8d6a054888a12881ee39381aa034907134fc31a37391390c6d12e1b08a9e446831a4498a7e5c7a13684c904a4439e36442431b0c691192a7d12e1b0a1ca446801600b802a0088a9e4228d3e4288dce0c690b1373cf8644b4d3f34f900642c4d3f84c909284d908e1c1951a4f590312a7e1ca434912e3e186c244b911a44e8a9e26586c12a7d04a1588756788912684d91090d4c352448a13a44b47571588d3d1b0d1220d4c6c244ba1ca446802a008835205c8a9e1d58c2a44681d24194757221906643491aa44e8e7a37390ee17e8755373c4a63734e7b22185e21d54dfb3e38e5e0684a9f2a388e2008802a05c911a41f8ad22b98c1222198126e2435344b86c22a7910e87183524128a4e53290ae62990812a7d0ee44b86c237ea1c6446888644e910e2938a9e3e38f0253290ae17d8dea4204dfb881a1c5373c4762b7802297e83991b0e1c61b08dce04b8d5a4194dcf356911a41f802200a8d5a05c9b39356dff287146c3412912e1ad8dce1b0820e5cb46c31b0a1c64468dfa532911a1c1a1c61b08a72892a0a62698e7a42b8f7e88c8f76087901a356856223b90e1356c21e1588f6235690f139ec5a651a4dfb269888643ea5e23dfa232532908e0878ee241d4dcf44ba1c61b089d25dca08639e89a6446888629aa0a6373834a3728aa23dda19e37e94ea44aa19643a4dfb42b8dfa44e4e7b1b0977229a8dce8718ad22b98c167299ce610485ca9ca9c711b0c02200a817244680161b080f239e9056054a1526475057a3f905539ec01600880f2871a0a644688862a3812e0d99056035a5f241a911a2b98ade31f88e64188c2e67746c387186c239ea0a685e4e7b2b99772008802a05c911a0058ad241981523059b366cb841e0e09b251b0cae6871a0a62b7977231f89d229a82c2008802a2698a8e446801600b86620d982fe81281ca04986c239e90ce0988216086a64a5c9a0d539ec88639e8e56068907f054a1411b0c66227486b61ae80c203487821e2a822421907e12386c137ecc2e3568df95dcc8ce5dc572f298972d881cd6293060a73788a861af88f60b0a59556bc0d256b54bb08694b943fd0fe2e18b9241f50ff43f8b8a41d40fb0d78a5e1ad80160089cc672aa0a673880fa6528742442545f0d2945d18ac62a4ea6203176868587ec9ba99b61ef15985e63d0612f179a12d879c2463ca61cb16da1c72b9802a0ff542b083942986dc9ba60e57f353585025fc61a326d9839866e71a4ea61930ac821aa1b617b033906585cd04a854c0d64426143005802e00a8022990613f1128e1984ec9ca4ea6137235977184cc9ca85d612f0aca3e1846c6b61af8a6a20460df35881010c5ca7e29782c20c560d735aa801482c5da48260bf2708919248c9c2248608735a8a8a091a8012a5cbd62a560832968aa9784c21a784606b2f6a1fd814c9ca36c604b29a8301)) (q (ReplayFast.packedGroup 6 0x575c0fe06399c1282c4aa4f29e411e6c79a28255533079f4d540d50257585ea554550317e8606540620f87ea20b0d79ca587ecc1e7d396f6300969187dc36672961db0fb92593d2caf65f14e8b2b2a10d37bcbee37b4a0b29e8a0a3a28f4a92561cf1eaa09e4779d91872c4067055ff77289ff67054e676ac9d2a1089eb52a7e6b21c18a9e39b43b30ec9d0535fcace399439335f839186dd61630095d186bdec2864e40e7c5617f182899d85ec0d603493b5784d58a7fe936b087857e4da86793adcd561598d9930ecb520e18eb630e5cbf2e49659075c04e07543f300383f13f3cc2e72f4cb31599c8121ec7d27d3483321e8b8620c43f31eb83f120ccc2e32c8fce09ba19e20c5b070879369462c0d603691891c0c0d61c0498b01389891edda8e1ed520335a9b0546bc66246b4f671ae8f65342cde6342503b006903901fc9c201f4c733148c4631780062bb4b770d28c7129dc7a6480432329d8321012c04a2dd55076a395050dec2520de4a9f26c8a9d67ec872864573b2c0973963cc87e78454ef67e94ee06098f1854c82e42d592705e9925555c4ca0b14d7b55599e103ecd7a03e5b83795817a6e059f330b99f182bca8235fa0ad3d9cad22ba8f65851d27215894f184ec4a21cd61371ae86be73f612712587350a8cbe60a88aed6e2e5860b59b89821c0d264e4dcf15885f23735df78219df583cc65e1b79f1501fc1fe01f60ef17c94f9623d88e836dd0a1915ad717d9ad519fcf0219f60d703f99c11f7c0d21f760d3034857609a50ff0b390fd829cc5e94e500f359a22e2f9900d824cd6a1648dbd823c856001608715885764e060772f68c15814cc667f452c717d85fa4b1473717e8735806e22e9e75ffb17d85ee5194f674b086be3d980057fdc42268d555b2ed89d25565fef158855e46246db206881e1b6a4997f4c8b69015f8b36ea0f23705f7f29688b68ed433f8c09c710b2c65a0cf823a00182c90cfc65a03e816e260833d7b3dece88351133888e1e26091117b3c64a260a475785c7e21fe8a4177dd1a61579179742cc7a001a1d93a5e21694e4e5b17c82263a54c432a1a3625c786527428c4135cc5f6557468715d80d21a18e5a067454b35c85491d4c75292ca4d5777c8966785da781d88e1764ca3628e85d5761c5fe9175c832689c81310c59e35a8c41758ca1a28d881574dc18e71351ff30291fd740cb262ce8dbd73fc8620015cc31e98c7a941864551ec8ce51e5cbf2208d4972ac3567295c837dca1ae81b59cf06499cd702ca5e0d38ab56e5c3467295b0708d859e635564b18d8592549964a851a8a96b5e196158a12545dd17645a5a63300940165bd96e6b59d4a1099a616b5c41e1089ad565bdb0675b841a7ce4b730ea996d278c9e22dc8d814a7c3ee4a75b8b29698616e1c35e9995b378e999596cbc3aa7675b276709d520f69f416a3c6ba1af88520015a836a39b266a084126b05b27109840e7865a8f7819ab21059eb5686c4ca83b59df3168ba233c59db04491dd674c21a8ee52c331980064b042cb95482c9668c48264d598335aa30a1544bc32d78bc165dcdde290596b096913d647c47a06681823fa58a77379cc21ce9ccd61dcac691b58036009c0a70d58036009c860e89c25600c3aa0ef9c115f7c0d64a24bd722b8bd67f646e7141a7360bf801e1b9577322b889a4fe4e1b3588e195cbca5e2ad517745b86c645d572716880fd592c4be0e38541342c4ce34255db17da68537ecdfa97851af4dba09215d855e46b55cb2748d628ec552f091864e955506319290614dbd36e459a092460536f54b936e15c93cd54bc5628249389535d64a0549321506ca62618529326f8985492c88273652434929242263899a49652332d38b0254b511b4469971474c9a226396e944ac01203d511b4469db9161c586307511b0f69cf943fc64295550fb2f78c2143dd37a506860a4a450f363098d23639869438c41662250df0eda7b937dc05e37d50db0528b99435c72e03f4e0b1d08e09434ca322848305431c3a642d50bb29a881d42dcb529f590b33ad8c3d42bc8a622b962d428c8f28fb509777d9fc60f099f5051c1463dd509329a83f1423c89e22b9629384c97a3848851422d08a6be9f7e1f39f85422d08a7ea87ca6c5508b1f187d26c050873cea2328d0507f22599d141dd5ba1b195f912dceae3b084b5171c5ca17150736869a8d419ca5e72a50630b3a5b1415c1423ca4fd717e8fd5382c0423824ee72c58ee53f1c9ae3f1426726c82652c3cb0e4744d2726b8d2540fca4e629503b00aa5b540dcd6281450332f49875406c1228444ee36008005244ca1a2444d1f0898d1d3b5c9a68ca4e7b35f95c9389ca5688a4d9f17e8d9d373c4a23d3868227b8efe87ca6610e4c3921544d3f29a8a668364d1b74d83c273d407f298807d2ffe58e7a649972658bfe74583b67584bff0ea839e79a49977779d8e0f39cfd262cb0e346494b252898a80683e20f79975262c94a65b9d860f99da5252c94a) (ReplayFast.packedGroup 6 0x42d8eae20b8ea27cd8cde7d098267caa0a254a9d51193d3d6193465b8828a09193d5d66b946077ca99c277098267d046031029e41166c90a452432b0ca8102166927a8b8a1be19e8432417459b87e832a0408642517a3da19e86427c590065c185f6537432b040832a87e40972d580960e1432b0b098a2401859a87d864e0ca86367c5860216789da8d8971e7538baa135432b0ca9e42166864e87d860627685aa7b09d4e196a2524f1465b0eb83de770a7b267046071228605166d0060ca9e421849a4e7c5864e1518356196859a2ed9f421a19b7e1e5860a46987524e0479749894361d4c0d20f399c2754805ea2f4687054818a7cd88c25af860a52c465b267860a454464f0ca9e4212092990cad006129a1f64d2842e7c5832a480860318185fa45445ff31791a90cae90a583860a52241f31968c62444414f2408eb9040c14e0ca814e07c810217f864e7c5a3da51782460ad834219e86020508686790849650d85ee4e8468711e875217b95421a193a11d4d69650d868704c8685180d1ce17b926117fc10205381f21e58752790848a1d49e42517960e543948a18087de7c585fe6df47df0609ca60d2960e543948a47ba36a408a232815960624795f22669b2a4f147976e5814d1d4c4a61e584467c5a3da1d486791e5c4a66df883a19e87523969df67c59ec210e9dc21e5859b16680fe67080d248747973618c821cb8bb67d0973a754a0a213e84f6137867f7ca9f566fa9e9e33e898919ed5c64f191ee03481326709ae618cd1628a645ff0cb9ca5040c1f28a7814e07c810283793922608632396a0de47b948a58185722a7459b03f917a48199c1126cfd27d0444b7ca887a6b941f305381f20cac34e72941f3166814e126808e0ca960255f96fa17b9f16193957e5be8dd658094ea17f81f10cac32a7cd867a400844919ec67e58a444b023849a0ca9f3619e87527c5a03211284a2790467f224908d19ec89e571432b023849a62688ea400960a19e8f6e72987527c5832a8ea958635197063758dfe19f902d1d4dffa1f7958919ec49a023960a05b883a400867a1d487951f7c5e6538479756094da48897011d4c67a507875278494651d4e2ae5c1467b473925a498941e8ab45ff15985625bc931a495459b2389f36166968e21c96b5166c8e27cd889e884449b0d29ca50c7c3a6770414f883814e1268a5e4f5a27e0c7859a17f867a31b88c603f99c21d480d603487de4f693de24f93951d4c0fe670879646280da1c091721d4916d1e5d21646fa12645a467b126831e16685fe297a27e4f587962fe867a835967658c9532590893f3c8893e546467b2319f3635d8896540867a5524d7789f95323f6867b0ac86792fec21a0fb857e40796a91e5ca5e89f93d641e82b217a867a242879648d92261d492751e5c3ee5aa8796486490b3f0920d19ee27e2318c667cd8aaa255885e0508d760668196670a6b66b945ff297a27e4f580fe47e99c247880da459459b297a27e4f580fe67084b312c914a036913d0c7e29e0c744b303497dd0c7c31e83c9c7e88a431f1268a5e89f93d62a98c62001859a2728fe217885fe24293a694f855a19e8eee82584b285a8d920c7490b17f8c623f885e22a991fa47891e6464890a47a45ff3188fe217889ca2a985fe0018c6245593a694f855a19e8ef688c931e6fd92c917fd1fa451459b1268aa6297a27e4f585fe1668bfa41e919a54c946e5588562788519b0fb945a17c936941ed1d60fb91c12fecbfa8cba14684a4bfb49c85ea0ac83eea499199166e22641e8bfa54495ce56d859a57951fb03fa17a670507b41e83ee5699e22570507b56d9e2257945ff62798964f58a5e89f8aa617f8e5b46b8a9f16c9ec117fd1464bf92b24bc8a9e4ba449b12685fe396a7927c5960a10b905f1229e41396ce5a87d8d62982842e790849641e8e7d396e1f64398e7d17fe1f64be932639685fe8d88bb64a6931212588967908cde7cd4e5b4178e7d126ce5a126a1da18191521cd8496410d04250b51535a583ee5c0449b39692fa4d393464b685ee914849a40b4e5b4d2a1da0aca29e181899e1228e59267d4aa0fb94d9181d5c60fb960517fe0f271f92f9166c70667e414f053a20e17f859a1299ca60d591fa790a166a36a1ae8649caa8698bb63519f420f893a245e8f2250d459b85992da4d384a68018356454859a7b0869e18792be15a9299166c59a86486024af45ff882814e17fa1da0ac9ca60d5a2225c08606375899e88745ff05392da4d393467298356454929a1609ec286b860216292bd053e20e05385fd72ac0fe67083de45e921f03593e5481c0da48145ff882a20e72aa236487a1da98c85fe76194d917fc3ee17f62374a684a61209e4171fc65e71f9f1588ad30619792b28709f15889d1e60fb91f1876d5420fb9581487e1da48762235429696550a3ea487621f7c5861e53645ff17f94a9884c8e259f888a7cd562b23a962a22a9f3517fc5fe15ca1ad835c0d6835620f8838a09))) (q (q (ReplayFast.packedGroup 6 0x9ef436b01281023358bde87f414b50388ae50241037d4804a00d81027d38bce1ef814aa0ba82a10aa0a27d08af22ce9dc27ca8b4610c9f560db86ae6df80920da83be7b084f613783726fa436b3218bce9ef86ca3ab414b7d38bce7548b0a1089ae610c842a6df9dc20529f4232183aa0da844e7ca414b75484226b9842a7708b5210c9b7e2c28bce1ef85ae530814a7cd8c8a1b4c82e30f8fbe1b2cf7230145af2c28bce1139f2a0da87f63229f35113c05246d41037d485ae6709f4e2f3804a00d87be10a9dc21b29f422bd8c860f081020da9ae611387691b2c04a62b890916bd9c2754810a16b9dc10dac7f610c836a7cd45af7d483a67d3803e2c2844e46d9b7d113c432012410367081027ca43737a786d233e8f09052ccde1dda8baa0885ae03f410b10a804b012810a9d18149000cb4e2e68fa23e98eaa3c3838600086c9052c14a1139f360429e4200d9d520dc9f4232aa75211684662029dc26df9f2a193c73a5ce43730429032052c44e7cd810a01280366a3a7467d49e421ef989a6289d529d4880a7ca80522c583727d083ce1ce86ca052a7dd0dcc80e1fba0fa1718bde04480562028b1a0dc847602682d6840a2663798b6287f8a761de43732c680a2a058456015a0fa0b58371113c04a113a746042444f04280361ffa751042de427d3810a1939f36790844e119818a6df444f113864e33d9f367909f4e7d08ca224f804a7d49a8e2f381121bb9dc20eda1526df809a1dc845e37d86a64f247737b0805e026845e00c9f16148952653a46ef6a3805e02880320e08ac65498399193df4e1139e4224f804a00d810a7d39f422bd9e42328805e1ef989a62887fa1fd9f2a193811211684662fa9dc26df84620ff83b64378f1e0b08eae7f88f0e37985d21bb84fa13d9f561b49be91bbdf167709e9e1499ec2150948253a8b3a4b0464f7d39f427908ca2339864e77083b650f464f0179e4202880ee4f2835689b444f24fa82e012de42670804a11380361ff818e6b9404b7909f4e012810b1059ae5012df4e01299c2790844e67080361fd810a7d484660609b7d042df2a2c199c200d87be62b9f420f981033f486ea052864d012d9c200d893e9d49e421ff844d00dc10200d804aa2ca84a042436b8549b7d042dd521dc9f422c09b260da9f36670810a62698a21bb878601b8b2e34f880292246ef1d18a8e19686ee4238cc27ca9f522d18b9a3e98f0e22686e91dcd7b6042436b5e9810b0da806a790813e04287636df8182670436b6709e420da844f0669f350dad9c27909d520f2803e2a387627d08b02113872e0da8b020f28ea63da81829f79b7e2139f51113dd522c099c279083ca23a8cbe7d486ee3f4a7de3e88eaa060844e6df47632c68cd2306404b00da8b2012453f09d80f61d8877214f493f7d39e421029d51196c89a42b404b00da88a01246035498031012df4e00d8102754804a180444f3d58456770404b75499c201283a61e5404b7d39d5210d9f522c299c22a3844e1cb865a7cd906e019806e6fa9f2a24f9f42012864d24fd06e01b9f2a1cb84367d48cde238882a2f3843210a9b7e77090c69f58ee63ab465b10c81866df444f7d38b0a2a3865a7cd906e23a806601b9bea7ca804a113465b1969f2a1a1c06e41b465b1a19f4e1f193d9193cc869f6444f3208cde3339f427d487429f6403700d9f2a1138b2e24fa82a266444f7d380367ca9ae6828865900ddae626680362629e4100dc99a24f80369d19f4d00dc99a24f80366b9864e1139f361dd87727d0a82a2cea91e10a9f565a29dc22409bea13d9ec236d83be52093fd266c99a9d4484f32f884d266dae61969f4e10c9b7e05f97a67cd493f6b9893e790a752262c41683d9f4d24fd9c2242dae610c876b05d9b7d10fc43e6df40371daa0f600d48933858e6921ec73a1b2403700da7511f7cb5a856476b6b9803679084167d340376b9876a00d8cda7cd844f05f867900dc76a00d9ae60408a8e7d3844e7cd8cce236865a01780fe03d80a602688622858a3a0c0827a0c147cf0a0827e0bd444f2199f4e1f38ce205f844e6df47cf108a82e754476b0408a8e23a9f365549ae604087ce42b40376b9876a00d9f4e6708cda1d4403732099c20649f363378cce7d49f4267087de2f38af61f480363c68fba301476b6709ae61da81011f7df2a108a0c2754476b2a388ea1d4c1927cd46ef2cba4f51a1c7461cf9f426169f2919ec4326df465b1089d51193c7ce1f49f361da9f290cacda247241030ca8a5e040865a89f867a79086861939e411a1c2c229793d603f99c21a1a38a019806e0bf8e267ca835e45d848a85e46870f283de0f9868519ed0064f58a5e89f80fe67082c262698a211e84a619e8cda3358bda4049f3631b9c0a7d086ee1d19f2a1d4a7726c9475345d93ea4a293f240593b519ed3d6297a27e03f99c20b09f4e19e87521e5c42a77047530e983c20ee86877549f427b098ae9ea467b6708c8210a843210d9dc26df9f522f3a7d6) (ReplayFast.packedGroup 6 0x6469a6e0f69b094c1d30667f84266d05307107841a68452ff4bf841e1069a414bfda2a1099c294bec9a22208fce88652f37979bba2409e81471d2f210091c54bcdc0e1049c294bac4267a44bd71248bd54b6da2e68d840268a41ff27081fd4afdfaa1099f35246e0a224652b310d843284d41ff07f93512f6ca6260a475b285875927ac9ea85f465b1968bd932bc2520348cad2f6cbda59688965a349370e38935446c89a2299309063db5a44681820639a154a6ddae65f83d2741529300e92c949de61e9324f9f3e7935d498d8e662e89025e3515314581ba14250a735989d242950b79f084753fec3a26594e8375c9ef20f499e939bc3be70c4993454934d24aca4e2929689228c21a21c88a22648e6e24a82690f9c9a60348e827f643cb4d283ee5a443b342d83ca64c83e6709439f0e792623fe83b1436d0da49d527367d99d6240992d0e7d262659839e65f52636668ffa74843130548311496d34a5a483ee5bf504341092993b5e2423b543cb42d83ce0f29945495dce21a59e853e7cf9e49c523708089c23d4cd3a1458f5214352334dd93fd3d4c4ea3d4522f44a8299489c41678b52232f48c7d44ac01e44a521f559a18654d43732b48371486c4a697d52072e2856e7bc52032ea8b4147ec8a656f51ef3219e71152c8f250644c71318549452c89a45251eb2219415479db0a6b18d8e6c650af5209ec106ad0ae06a51e321c8699267c7ae873479301a899d1aec6ba1e441e716381e53e5c5763e5500f259900d1b9e2b61b946db42686d9475cd668cc51cf05b800695451c339a8a913f5c5fa3f5519b909a36938be09e37b8a412dbd26e56744c34c1803a58741e708d81e61308e2d11ccb6e33c4447111847233a4fd73bb8fd6825a19e27b89ea5ef51936ef9e622409e8d45dcd628368d2a623515b2409c59195c6568f6514b29381322a54fc3195a1e50ebc3e20eb9c411dac1121da453f14fa17a3f04d8b36295b9451ddf20e999ed362cd8a47d4e4f62e98da1f497611a6c1522288e4e04c8699446d9266464a7b297a27d26adb9e5f99ced0c4c70626a8a7a0898d560c4a465444c9aa0549da1367de2287798f11b7c6de36750eb7d999ce6bc4d8b58695ea4c08a731c1887e29c89b2086815278898f29198d8a0c4477b9f48779407d01e49c50df31ea12221450db45683ee48b4f970948f9615a948d42dd93671883da70350b37159a3a063993d423d93a74d9a31367cd9e5fd9495182d3021829491367cd9e42350af119a6c9424c142730508f87092b141ec576821505f22288a140cc5f617e92c940be25e53a50234d583ee5a6501f48a83ee455501364d9c5a1d09c613f6e25e51c4197062819663a4fd30649a013f0c0da4784fbf3e5936d3eee226451470b297834e1c2895e2ab4fa7297834e9048aad3e6d67622596a53dcd5b622595cd3dbc0d2036920d3d5cf9a4604f2346293f121bcac621b4f1b14a9091223ce3288ba1a521ac86a571486f2b58c2121ac86a223886e56a4f0f255897a9d74f0b03fa3ae2748ee7029877d3a9ca6a85b46bb1ae86be8234ea310ca13610ba715396c09248c48472119019101d7ce60384065d14b5f2d782f5389da1e6b389026b846cb1b299866a1819278b4e132148e121c7a5c521ad5b221a95dd383c89a4ee4b5f0c182b60d943df0f79e3278183ea66148eb1cb88e90a2c09e80742770a282762d74e0703695b937de82aa0b8daf2ce8db5368cd6284fa5392f8ca1a933434308b83412dacbe22da8e0e31f4d932089da535de2be9bc476b10d842e96887690dccaea1af9d0a0dc4bdb22a908d29dca762f69eb20e89d4930fd3da035916d306cc1a7c7874666c4c1b1ce873e66d4bfb225889a4f94bdb29d83be0ea9d292d5cb5644644236dd9a0a1089b3d2e5c4226b24b572d583aa0f099592d5dd4a66d83a676e4a9f23c929129dddba73e83d67674a0b7cb9d461089ad121ec7425ce42872d38b9509cc28609c89851b2c87a1b2499f62b8382169a5e5266e012370498b2a296b124fe41a817490b90683411eec2ee1ee810121ec19a0639ad1213e7320b98e25200c5d234184d91dec24a15347777f489567e5417301a807a20840b305c860202c477380a876b3778e1d1d4c48a43a46ef0d782f51b2d90606599e11abd3d618880fd19ecbce854460302a81710cbc32e0d945af624987a240978914fe17a459438f0e386010f7c53e66d83de7ac453f0f983e2667432b2d98dae0ca444f1029f3910fc0a2015853d0dcc6ba73f436b1719975042cb5242ca7e9040c2ee0b78a41012cbe637740471089ae500dc04a10d80361ef9f5204080469d199c20da9f420429dc20f083726b98e0a7ca87f21d443732d199c21ef87fe2029f367ca8fd23248afe43686e9042c04a04080469d199c2a129ae605d843d011c04a19e9d520da9f420429dc20ea8b020409f5200da7d63ab8f0e0dc9ae601191b50dccb021ef87fe2029f367ca805221e436f2c580520e9808a1cf8e06)) (q (ReplayFast.packedGroup 6 0x1528e9249a454b5bd854a0fb859e49a83625a6459f5bd854a0fb859e5a688ca59a459f5bd854a29c821a16788b65b28d4e8e4940d167c21a0fb830e5a78d4e8e48f15152e1665c24233473893d07fc9da16782360a6a1ba3588a8623c8a6691881fe1d4823234c80ea3d9a0ae3ec8549506e43614553fb122a2014f2e11653a473717687354ecddb266b9f067c298267c340f30b082ba03c523301982e2840a48945bd23245b53a712f85094bfc49250e526745e938215c942d15ac56e15a9265464da2e1049a413dbcf6e3d550734bf907210384126bd9b122409a2141cd19210990714dac5022ce93694e8c4267d8536ba0a828d4d0d16204f41c307085ce9cd52ff6ed8e261059be67c889027d252b30bca8e14a7df2e751840a78b51c74719ca2705840a714529b2fa8aed001c0064da49370018935095c006095415b00181591dec0061de488f001888d384c006384438f001838d494c0069c5404b0018049262c006262493f001893d242c0062424e970018e9547fc00680642a300182a144ec006860512f0019b89403c006403512700191fd448c006592511f001a22d443c00654b510b001a55543fc00643f479f001879d43bc00671a46f300186f1439c00690650c3001963d331c00633150bf001a0351c6c0061c6509b0019251421c0069505083001a26541ac00695f505b001987d38ac00638a424b00182490b5c0060b5504f001a3cd412c0069514e7f0018e7d411c00687541e300181e1084c00608444d700184d540ac0068524ffb001a2913ecc0068854f83001a0a93d9c0068134be70018be52bbc0062bb403300180313c5d29e4fe46c779e86c678643d310783d266983a265e43d30f483a676a4b8f2e383d66cb4b8f73e83be74a4aa33c58b8e2e2965d282caa22824f2f7e49de20ef9ee13c5dcbe5bc4aa32a8841e1099a5d3a0ce823c583d60f699a93c5e32274f4ee32c88269113cee2752844e78c4ee33b884021079e793b8dd6e1049d19380de7a78c84266a5484321b8841304c41e1099a512f4c4362a44bbb25989728404b8704d813a2b94aeb606a3965e04ae7001a41a7f94953254897236e431b4a6831a0ee8ff92a0ca8223886be62f4adf00189f23058bd23a54ad30119d5269b842675e40472b480467d34ad3107841a6c54aa3759841a6bf4a9f4bf9ff5241dc9a1099a3d1d7d4ea30094ad1d4c9be5da90461d78a9d1afc7521af8872221968d1d4c88a22788ae59f46bf5ad889a5a042c70b191cd0b2c34e00b82ca1adca5e0d3a6c516fc13222681ad0a4cff60a4426b286a6cd00ac00698f40239d3a2f65218381005c9a608685f2158890609a400700580068689121005c00660e89ba442a24a001983a26e910a1ad979641280163df90864204017008912d001c02a00186be2b480162b985be00a8ae62b48c163b845bf3048f8216f402b00a91211b1cd8e7a3402b00a911e008912e00193a644393ca9788f7e3cb86c6230910a3ec90811b1d3a2001402b008912e0018ae62b78ad230591261b1849200aa11a22c8bba4428b864ac9e851b1cae62b48c160498132413910d00acae62b48c16005802a04f98126c546bf23193a10cbc5da84e414704997d903cc58a136402f0ad834e939402300891221d4905200140230518a8e00b801600887522a880f241a86be2ba8ad244e910a31ca8fe84d832e3f8414700b801600887522a880f2001814622e910a85c88a66784147247910e05187521b18f6641646c741a8a8e00b801600887522a880f21af86b638080d61b199423d98365380c7524428aa300186b6556414741a86be43b89a617e8f164d0902a3808c2a6a3a13621981420518aa141ac02e412505329793b116fc38216f504f29a90991d4c6be0058ad20e087522b98ad230592b2356de9279088f71079d211afd2b2871861297d402f00b86b600186be2b98ad223d8a6a426881622e8c1523dc02e2b98ad230897d216fd2b22a44373276a1069df402f16a8f8200b8a6a0018a825c7801607d97d21b9402f0018f8229a8a8223d8ad20b7802e6a3a11a319a07500bc0062a0971e1ad97963568f82276941a0d585aa23d86be0408dca0b782e629a812621988ba00b943641385be0dc814285090ee1d49052a0790c1414c752414a81e42f50532638a4a2a5504f0d586b65e5a33a41491224e6904e416906a2638a4a576505343980ce4144753124875150dc5aa27684ee8d7a30aa0d402f00ba736507c5d2141541b0d6947d4f2d122226910d4e9c00622e93a33199a8d4ddc7fe820536b08881f629a903a9588e154d4cd3674085154d2d8827fa42cb01982c908ec23a4738b814d1c516a0ba0914c9c92a8574d4b22189a6352a21906ac34e19281a9325c47a3258c990a1c3be0a151ef77b83a66794e733218c8a7e74cab39c9e967f08caa7ec4ca73299e6a79e8c8a79f4ca73298c9e3249e89329d1ee79b4c9b5f58c9a3299fb9325cc9632a9fa121ad1fa21a53134bb803a573530b) (ReplayFast.packedGroup 6 0xabcc920ab431321f83112afc4fa4da49af341907d250c5aa48d493f3408aed1e6c8721e6492f3849251207c97240346cb2cc8b26338469b54c83ee54743231a685fa0c893d61b283f22a3922a407905247892391a6c3224f586ca45543231b283224a986ca297a27e0c8931e1b293d6297a27e0c884b203f857666a8496207803e24b887e35c99e233799ea2e492ca164935d0c8c5fa00f892e054874a8258eee0c88576402432317e803e24b8a5e89f86ca4f583f22a3893e272a42e0c888661a693d924fc15217e8abe80593ea78d93fd24bc6ca4cd94161c1c21a17e857611f86828aa8eee3bd8a06867a23237f892e834432326b821a36787060548d460c849373368ad1234e1621e18bae420481f12580d2666470b1ad802e01981ea47386b600b80660d3811224f46cb1ad802e019834e29783f22ac895e93aa05d135cfbe46b936e3e591f111ac4462048c0e83e84d612f8e79111c6ca82743f32348e920fc443b02f80310fcc8d284c8a5a6e1a17627180fe0fc89b682e98e22078956814895e256852a04ea84a62b826a10ea60a1c28936111846a68690be02f8466338446b3f486de4ec444723483f2296852a04e842a1168f5110ec9b6271a0ba2348a5a14aa84a09aa0c62b398ae04e98e225789561118fa625080be11a843a3d4494326d895a6e1a13241a803211b9526132a1d2197481f25789563d585b2137852a04ea84a62b80320e380be111810d0fce17626d89c6257895a6e18a5a84c88d20fc82c20fd881e16c8fde18d9d921558f1a04e838d207c8d284c83f20fda17625589c603f895e2078b6608181ea41a80be116842a0e589412d9c9b684c88d2a44a52633d8a7310d8ce1207c8d284c9b8685d89c603f89b610c881e14f83a6a44a7520b9972d207e176234a132117843211989b619b8cf294982e69d443f385d89c626d8a5a23483f204e881e843a09e2b29331207c3f204d8e690fce17627189b629688d20fc8e6a827881d11ccb6611c419b06693b5205d1864a98a72505452b828881a205a0b228e8529432c90299f507f1748ded347cf2212c8d1e4dc915e78893793f4cd8a17692e256691da5598a7254d4fb33ec97c25f884125f34fb33ec8402107982d3ecd88a102980d381d5ba57490764f48e0641f4d0b4118d09065c0da777418b3ec99e20628196648407b01e9e6d3eccfb23f4506b08181ea00c4f5754985b100fc03e2318c665174b8f6578b8e3d583d20f083ea73d4fdf12f85b13d5c3d265799560ef994d1b2c4be76443a71b28f560e999513d5c40a10499591b2d996658840266e407b1079d1500fcc66231811a05a845e115843201e90ca3a48a5e00f8f5689f88421b29d1e9f385b20ff802a12f82c276485122c79069210ca5e0d7a6711b2cc6610c807a2978f5605a927689f803e23199e205b845e0468a5e23190ca9f383fe0b0884290186ca42648432318e9230f88c63a490ca2a98a8e12c8f222109d1217e83ee4f34f5710ca6352afc4b230f83ee3d5403f10c803e98d482b042848a0668896500419b4fc928a4fa901645a410b4ed88964ee403f01e843205a8c6649d948600f8402102946606699b900fd48631992da5198c6605a843201e927620a810a00f99960e9c41e661410b78e841e7a2403f0e9803e320a7ea0428eae2af8fdd521c43201e9d22319816a10c807a49d9486754527729788c63a4811a49d91c20b083065c5a47149dc05649da8b1521c412519819a65854672f78b1a1dd8c214b6c07a10c845631992da73e9cf21039a4a1dda8b2066994d4b6dd9a1009dc144bd12e4b6840e872512f4b69c521069c0d432e13233b8cf22f790872c68c2141cc5aa47f402b07a820600a4f5f7cd8c576b9819267046cb1c790c901ec8c610c8c66046807a39a8ced01ec8c631984323c5816a04683fa421912e30883fa2318c6610c8f16117807a285a2be31584ce2bb407b31984322318ceaa0b811a05a908644b83fa3c5845e5198a3676484ee01e9a1a00a407b01c807a5b090723d7968a1b2813251f8896595547f6bf84126a4546723182c241a4f172cc8f1544be4062969f7e1e989621c78b32205804a01e912d421c06aa2282d6296905a421a0ba426545f217885a255a625043c95a043419764781954a6cb5a4a6543b12f858e14154377269a3e1069c213fad68a22688725ab418b062817e63e4fb30618fb13f4cfea0668fd1503c89a5a253632269361408c89a22796f53fecffa1914b8310c842e2e046f726986f51bccc621bc4fb36478fea05d9a91329c3fe326c2ce2424c973298c963288c993d9db7e7cd817e6b94f5382c83823c5cb2633a4d333358db50abcafe1ce8b460ab4b870ad8b86812459f1ad859e00b461729a834a83886162e149bf26f96f68ae926926fd6e2299926a563a38661c970a00e93551d4c9be3d4459f1908e29152d6f6152862a4d5454b5bd835e297a1660c3854a2ab8956271859e5c2902259a8a725b1a2fa119a061167d6f6)))) (q (q (q (ReplayFast.packedGroup 6 0x62d8a1a819868e1788de223285ae15386524769516564953651c84a255748cb232899b386846294e48cb2868a3e28b90361538a8681a878216d8a1a28b8a3e232903662d84f662ba3f51f7cfe237187de232d76e2a4478362d854e3688a1a819869612a47031c091a11ded212036918516bd0362ec8ba643b84623a5454f1538c6e3588c5e331a1d240d8dda34d84fe31c879e16ba3f51d7d28a05493dd16bc42e83e8ce5153cd6246a8c523119046342902a40d451f210802d0e2cbea339413f23c85ae82e838a01a851e832918e03f813e09481f61ef98ba5e381de639451f0e2806a10a811210c84390e2c51e23c85ae82e838a23c8a2a28488223939689147ca522cc87790e2c38aa1290d2294838b0e284ea0e284ee23c85ae82e92610e2c54e6148a122328a32622830610a97fe1e0986a140875e147843610c98ce5dd8b52024838a3ab8ec283a842e16e98a9153c42a259896a1e0854e28a8a1223c85ae82e88ca208899a36f8f961478ff2109987a1f494ad3fcc8f216ba0ba5d3a8ce52b4f975d084266154dbf61384265cf499b5fe84265cc48cb232806a10a811284384322b2a82a10e47831e0806a0e084de2b2a10e232ca3228ba8611e0ca32284a7a916be0a216b475f5d78426634472f28c8a120c046cf07d84d516bc72e13a850213d896225388ca1e2a7461e0894e1cb84f614084ea232896636f85ae1b3875e109987a624985662187d2363842a4ff83be5fe475f1cb84f614084ea1e088ca10a875d232cb268bd475f1cb84f661a84ea61497fe147896625a854e140894e36f90f26308f964e246cf1cb85021e086ce13a84f616b896625a975e5cf97425d3975a10a854e5cc851e1d794ae8f487c653c97523638cde5d547831b3872e29487825d1975a10497351e0c782438980d1e0c40e109982d1dee0c6434472f43486cfa2285af28c8a121de830662b87821ff806a1de88ca233872e28c8a2e23c88fe258896625a8a12253878a26681120bf8032039a0c62b28b3a8438ff243f836647785d613784be36f91821b385ae6039856621937e0f89421460c9662538dbe60b986a43c98c20f892fd1b3c8f21048aea5e0981a601937e1b3499b28c8966284894e83284aa26691821a582fd460c8f261b98c6639926236396e91deca2a2848a5220898ae1de4eff636989a10498451dec94e1e088ce13d8a2a2848a5220882e604d84ea07d85023bf807223f8962259878a36f877a1aa91731359c8d3bfcefe12a4783258894e1e0a82e1df4107460942e04192a103ccc1e12980f135fcd7e1014c77460944a41092a231d938903ce0f603ca751457e82a64150af5fa97ee2904d7f5cd84025ca4abb42b91e61069d3e7608d8e75c486f78b841a74547bb7929e523639e0903ccabaa3aa0fa0b08bde4ae915ea12886e35f8c1e308a6062c68b2a45c80f2144803628389ae1ee8cf21628c260e6847621191ae29047bb26b8036319984a1ee91af5fa840261151734ae82ee1a940f30bf80f2144516b01583564d0515f307a5ee83e507f04e907d453d28e45385824ca507f04d8031419d7b25e4841e5e84c937559aee1069f0d038cc9e32488a1010c7421ba80420384baf7c48bae7a9501f7b29f6a0ef9dc9403dcb61099a39196c8661afa05a19647235dc96f622793f505ac72205a8855402cb323c94fbf812a6f20af8e693c9cf260e04fa707da9113e5d86a0ef97fd3d4cf527224f570ff8aca2b880213d4dc7a1099a313c9c07201a82f53c6dc22733841e726443b25a896223f843902fc95625780bd399dc12722841e71e4dd37ab9ee21079d310a3c28e41b4c1301483d60ab4abb1298c1d294cb328c7483345c883245a43a70d783a51e6caba2ad895a374462b41996265cb43a729484360e9862a5cb906623789322558a52297a69a04f80660bf8a3a10c886118aca5218a879a29586962a74b933888e1e2568a1a2ac4a573048e65294c3a6294462b0e9862a294c35e30791c526dda660e89a79228db0e7d1841a75d484338a86b51e6c3a6307462b156835e3bf43a70d78f260d7862a2109fb65cb86ae1e684a620584820368b92661999233499960e9842662b98f91e6c4a60d7a7321ab9fb6938879a4f88eba668479b0d79a4e0d786a617889322569fb6210862a156a4e20fc88a24e78799228d2d646f951e4e5952203488a11e6c35e210862a93883f226d88ee4f693f24a293de2948dd60ac879926dc35e1a985e27ed862a156a4e248494ba4c7491b26d8a562464f0f68199020619ab9304cc126b0841a74e4eff10b86a139ec42a2e344232f791dd009d3061084013009801204f428f01580660a34e1379092ea6a94dff17d86823bb8efe867a1f29a4a195367c48a55e4d477299ce61079c2d317cd6229789ca90b8cc6370492f158a28d07fc2fea3a830107ec1fa07f48538298a3631795062148f0e24b4baf3639f091eac7aa2bb4b675788681281c21a17e86828aa8eee3bd8a06867a2325b98dfd) (ReplayFast.packedGroup 6 0x18877e25e871636c8d2a4b08aee2f78ce1018c0fe2ed84a60188d3e2d786fe29c46cf10b84323ca467f10a8689036c91e0378d86828a0c6a0a83823c980720d080da08b84de16a84fa126878e13c99063898eb913ce0a213c814d126ccde126867d13cc4f206499b113cc1921f299be64a835b2409689053d9e27c69bde0539f3108bdab20a8999e0dc81927ab40db0d0a3f6828891e12980da09e84de16a836608b82b649185da04c954d09ee3f64e184a611e82a20dc8e0604c96925aa968a52b898e37f40db0d0a0a209e85aa0a880d90d0e0a229a830614a8cda1ac40db640847a0dc9aba03681865988eb258d427b8fda0a212983662d782b629a822e176827a0a89902034877909ec4de13e9246476947256180d240f98ee64399163f298fd08bd5d2582949240f91f5080c4a64f18886229879a4ef9fd64ed41c3320843610c842a7ae9b62767809285497c62f39eb23359eb506fda766b7867a6b640df1568202070835a15680de15681be07089ca080807e2b480120b991fe0fea735070c55a08091ba12981c20d980de0ada0de10b84327ff8f2a257896a1b3a09e9cd82ea38b8a4234a8d068bd41c310b855a080807e129822ea0a827a1b985060a38e7e07084320d084f21b7422f250855a08081be01f84a61c0a0a2831838239f82a201c843610ca536565822e13c83721b7885e7c586de1cc93a26ba473321a8fea17695864b8947298895a11c0c55a01f8ad21b9c55a08081be00482e69cd84f30fe8a29037c1be080a0c6a0a838201ca0a20a884a601f842e10a879e13c8372247843210d83669ba8f2a25780de1b3c3fa47f40df12988de10b80de315a089037c666176870203799c513cd3d6297870a021a42e1b78cde4ec84f214f990a10999c913cc3221769fee51d44cb3388db634a92c10dcc4a63338cde2368c6a0dc83662d7816e80842a32ed96ed080cf26080429b4039c91080c07e0808a9d0a3cc920a384261079a590a3cb96750420306fa8ea06f80129cd85161418d029118d4290c92c201f84a610a828e0fe8aee4478b9e2de8716600871e2368f1a13c886906fc07e0a681be080a0c629a813a0a882de0b886e50a8c07e0a681be080813604e8a6a8318d2a46e82a28378b820b990e613288fe5558e2d13cc4f24e088864de44f31589185132d0fe9cd42a3080813604e8a6a0c5a0c634a83f246e84a60d986e641981ea10d842e10a80321e78e2e0a8881e24f4317080a0c634a91ba29a81f604e813614186e639f82de0c5a09e37b98ca29043174b08a6a132913a001881e0e5893d080d1ba0808316136ca6a07d850607083050c5c43210b83f2129891229a8b5e13c8a9e0b683661758f2a8278315080c3f2129a0a2a0a85022068cde0dc8a6a2d741bf0a6807e12984d606f8ad282885021cc8abd06fc4d646ea0c606f86ce619850623c8a6282f82020b0983d080c4f263298669cd8a6282f82ba83f41bf2868cfe3508202270a6e682fa77617484da06f922d0a6e2f60a688fa8318516454843610a81120198f5600c83fa133911e2bb893f2e7a8f523ec29a1f9807e206a0a22b447e73378db50a6c07e129829a135473329a87310a6c29a2b48382002800e0018f550a6e0c607d851501fc4a6330842e10a8bde2b784d646e829a255897e25e896238887e630888fa01f8ada61da2f6008893e26b8d211f9c4a610a8bde2b787e6135429b129842a2f78ade135829a1f9cb2a2cb8b322488fa50a6c4a610a8bde2b791ba1358cc23358ea230888fa2b68b7a2568982259807e61da2f6008893e26b85ce2ee407f080a6e601f8a620a6838282f912a14181c220087e524fc8fa2b68bde3088cc23a884a610a8ade46e84d6336a2f600889ae17387e62f68b6123ecbde30891ba44988fa24fa2f61338d0629a94fd24fcbde308912623e91ba24f8cfe34b8b92a12880e48c85052e4c4a610a8bde2b78c221358cda2d8ca6a14a8fa52b7ccc23358d3238c8ad731a911e2de90452acdb020619a1528ac9da41c4a1317d85f24ce88864d3499b7a99eca1079d2d246c36639948df21a88cb03f853e678486310a87df75c9d060f099651f0d1fa46c479b38393c51e0c4363e447730ef83ea653468b6cd83da0ea9971130c4c2583465341a82e602f8ab1191c11210b877118ac646194a6a21a286962e4878233386291bbc4f61bb4783191a6a21a5868a1e6476b4f586223db46539a8876a8098a5a19486461e08a92246a0ba20884de2674783191868a1a584362e446530d780f22968ab2256862e38884361a9464718b835e1a8454f859864615384a9191ca5e16b864634a8d36742464719487822a481123588646377a5391e0c9ca16b8d621e084fa370478316b8b3a43b8daa2728aaa194854e34e8d2a1e08aee8538b5a2d890a628da0ba117886223798ae20847031c087c11e0cad64a68e95194c9ca358a75e1538add101cd7e101840e10697c116bd3d6266878216b90361538a1a28b8a3e37887de)) (q (ReplayFast.packedGroup 6 0x9d84321108436338a82a13ea5365e5977e62c44430948ad2a0a908a110849a6899afa0779b19126c4267e19c020779fcd0cac5da559888656142a30fe8ff909dc22e8318436191842a10c842e01880461298c824f595720ca86de0b083fa0a88cde0f4806e41b8d3e95287ea1269f4e6269f367d49d526df9dc26288bce20b908285490c65308276670449b1b7849a1079d7e75a9d066d190ae20b85d2749852652f449b1b798de7f29b927ea908220b8ba21f08a1252f43d30f4a8b2061c44212699ee6e481867ea449b1079d6a6d1818665944437cd9b7e06199c10f4d7960b08c821ef826a175a0720f49f4e7cd9f526df9dc22f3818685499c2530828297343d332083d21079d7e7579d6a7419b462f38b062d486d10f4c2527e19fce07781f670042a308ba0c610d842a10c8c8233883960dda8b21ef82a10ddc3720dd841e67b9b9277c9fbe21e9f850e5c7f61a143771819f4d0dcdd727579d06659982675e432b7569f161079f750a8c0625e581f646e95728318436191842a10c842e094804612982a22b883fa35086de7de9bf20779f5d0a8c7e21fe81f64f5a10e97382c20019082619a7e20dc422f01882a208b90fa302880e1fb91ba04d813a83e822297382c20a0832a10c803242083731c9a3190cac396420431f6e89136757431775a9f9e7ec8b0244c843210aa8b26e39dea35e91b50a8c06207d8bde3088a6a40e889108bd0fa01f806208b8cda29a852a136422f33582a1018c4a601184d616c822e01880da0a8e0c63368c8210c842a2f78c222029ede7ba9b7276b9ef21939d3d08bc0da33684327ba9ac605f9b71036c06210c842a0368a56828a82a053c22e0539d9e7ac98166678e0a7aa422f6b09b6a05d99a5053c4266409a726af98266ad40df7b09ef61099ac5018ccd6337843201880db831870d018ca56a0a8f0e7bd84267b0404703791ba01880da011814e0a8831608b84a610d843210a832a3358cda2f7911e0c788ca1f084e6308431f274831d0cac42a10d841a1078376129832a33882da03f88ce18c996e0ea9a790cacbb614f80fe67b43170dd9ec210d842a0ca831633883d22ed80fd0c5ccd62f78ad634c42a303785aa0188376129842e28a86f20fe8bde26695721b7414f05380470368062037804609ecd86320843210a82a2335827a6df9f423969dc10a8c43610b8fe210a84320c58c820a89f367d39f526df867a77043170dd8d863208cda3338cde24d864610b843210a82a27d39b7e7d09dc22c28f1d0a8c41e5139f7617d938d011c2a20c58cde33680620dd91ba037832a08b82da03f88ce18c80450caccde33684ca1b943173378cda018837603785aa8d783161b942a301880de0a885aa7b0841e16a8a2a2f79ef50a8c0da01882a2107832a0dc842a45143731298cd6106837610b843210a8bde4c281124098366329813a308432b03f89d22ed8a72330842a2f7911e0c7cdb235b90450b6c41e10a91ee0f683aa65e42a301891ba0379ec208bd89a08b80fe2ed9f420ea879508bc3766c999c20ca831d036c22e12993d227283f2018837603780da0a88a56312a8b21b942a33368c49036c0620b685aa272837603682a210d842a0dc80fe235a36d0dcc68a65b8cde31b42a30fc84a6312863233788d614f867e66d40db27284a61078a7a14f80fe312842a337997a0ea99e5018c0de12980620fc80da0a88a7a0dca0a2831a82a5fc93d614f95d204c90766434373129837229e83f2110849a10984e216a90fa29544e314f80fe43e9961126c4a669485aa29e853e03f98f5110c9ca0fc8c4a28393d6337a3ae218437327283f211095d247d8132034849a0dc88d6312449b831915d110c5aa7b0437314f80fe65642db3368c6d0a8c06208bc54e0fc83225aa94fa414870a5b5936617c91e1036c06215384a64f4832251340630368cde0189d527cda0c6a0a8c55018c0da0188cde037822e75a827a08040db01880de036814e09ec91e11e85da50994324e393ae2638f8637f944d08bc38201ca82a831a0a203784a62478f260d0814e176822e0a8827a0dc94022fe9ab908be3f613785aa0d982b649193ad053c4a64f440db754891e361a0a2831a82a0e08f2601c834208b84de16a84fa126878605384f23068e264f840630b6806207d80da3358bde447886203f89d222384fe36c42db03780da74f806213884fe08180de03684422ed891e1be8b9e33782da29a826a204a56e1ea42db036806207d81ea08184a60b680320448ad10b6c01a2838a9e0d982da10b843224244431c086fe1108ce11c0c1f646e80fe27484ca13f95ca36c8966357911e4b08ce223386322a782ea0b683fa38b44cb03f84ca29588ce18c406303680621bf9d6a65984320619b45110c44233287811bfccde21846e73378cda39e43172958316a2c406303780da01885aa74f40631b980fe2ed80da24784a61c080621bf470303f88ce18c89351bfcf0a2d78a0a29a90f91b9c0fe2ed89d22478866) (ReplayFast.packedGroup 6 0x4381023f78ddd065c02605fcc62191402705f8a5e10b8026982895a24d8aa9009c17e4f58a5e009893690b402705f803e10c8a5e1c283f212980260c896aa04c819621c96d24ce837a48f4197080a27e53580fe4629919009c17e00f8432297870a0fc84a6065a27e23280fe14f8cda00981c204c832a6b942030098cda683419705f803e29783f2129a27e06541c357081524bb419721980fe04281c2065887e57041c3569887256a41bf50188964fc417f10c8ad23368cd610a81be070820209e817e6df841a6d143534c495c5070c1c27cd432b644841e63d41f3129804283785b106fc43206f82b607ca3c601041bf2b484323368cc212981be0d48366729943610b832a4018d7612f80410d4cad233081f68fd842e387804208d858e14584c60e48b2a2f78aed06fc85a2858a3a06f875909edb0a69b83aa69f41c375a841a6c0407f16c84d6053407701780fe03b88d62718ee5010c0421b3807e01d8042070896a2a280462b1895e26091ca09084a63208ad28eb811210c90e601b80660dd8baa2c785b214541c3260897e257807e01d80461298cd63368b2e3cfa75e03f85b21358e8266a84d24fb407710c80462ce84a601080762c9842e3ca895e2608db101fd57201040772cc957216c84d603782b601a842e10c8112242404301184a611e842e01d807e2cc8b3a09e81c2138a46201081f60d08352219837d0d4c49a0704043129807609e81c2011807e2ce8aca10b8b32138a4620948b2604fa0a22bc8ace320806a0bb82de0b991ba843822210d842a0fda88a33880321ef909a1328082200846e0a080420d49f860779c01010d09667d9f8e0109fc50d4c7be11083525b780ea4cf43530d492722f38c063eb8fb63aa8f123e286ea776429b0a697d9138dce67299cba10986de691829b973a88909ec04601f8b3a01d842e2b284a609e83660a687e613d84de0bda892843429b12980462b2842e01f8b3201d827a0d9a0a2138829a0bd86de13a8d75138e10e138a2b629aa889138c2c20bc974a09a81fd0f4c3d213c9f5a1389dd10f4c3d27e644f31ef81de6fb9bae138c52213643d37db86661f043cb77981de6ea43a309d9dd67719b4a19995ea20b9dcd0c7dbe61389ba50c5debe7aa81de6f1428f7cf9f1e09481f60779be109ec04601f8b262cea35d09dc3be5f142738fda0cd06fe7f60c1407f01f8ad201f807610b80461298cd63368b2a2cb843210a81be07089225f681f63e98f660a090ea09c841a0c787de4f487b24a542732ac9919070c5b20d9917106fc4a601180763358cda10a8b2a38ca35e177855a0d980fe070407f01f8cda0118b2e3358c0e2b18a0e0e6a8b21e18b2a01d84a606f8e328d7855a0d981c3129902670b994a09e853d06fc4321298076011807e2cb8c0e2ca942a3368cd610b8cc2283a8b21e1811241a85160c585b206f81c23dc8f9a09d92c678a41c3070803a0f241c344683c906fdf0221789aa3fa407f0118ace2b28ac6320807e2c78b364118d8229c80f610c842a84381be0dd419b182962101fc0462b2a10e10a843210d807e10b84a60668b220e58a71066cb423378baa0f485b101fc0760118aca129807e1458066843906e0b98a6a46ea55e066891a48084d5066c2c214289ae419983d01fc07e0118b362c78ace2b28ac6320843210aa10e0668d820dd80f606fe8b223387fa22e872a03f91ba09ca55d03dd89a5fa841e636407f0118b1e29c40770118aca2b184a629f83f201d80f613c807e3a48a0e18c839a297a42e13581be374868600f901a41ba10e01982c214588d22c78b8e20a41bf2caa84e5cb407f13c80f601d842e0118af21298c8210d843210a803e06f8cd638c8b2a01f8aba07096ce0a39d321069ab90a3c3f221c96aa0c895cd070c42a7ab8a7607041bf2958a0a0a3802613f817e69d9a560e881bd13fc17e19984fe10788a226d882e43d44ff6929a6a148928113cc04601d837f10d86c903dc0761298e9231289ca16c407712980f601d93d616c407703d8cde33683f210b8046129819a01d84f62b28a5e0df906e3e0808600683fd01dc8d60fc8b42297891e95a80760a380861b7419b0118aca2b1904503dc8c62358cde33683f20118aca2b184a611e80f62ce842a41184f22b4a8b24f58b8e205819913cd4462e393d603f40f72358cde33683f20118ace2b184a61f98d8213c8a7e10c842a13f8a56828813e053805e03d80fe273828913fc396a228b4113cd3d613544e30ef8f49136d2ca03a94dd132c2ee7f844436ff9f827ef81d67a8427750b92a24e2a6225084047011842e1e7422f4c0961a00e9609057c5da5f69586018c15e4b8404708b838201ca0a2110886609d806201184a611e93d655c97da5e58342126c49a13289925c4803a4d944cb132925a474892a3d68dfe4a9857a4d744cb49697da130d29253c449b130925a524892a3d69301110c442828822f08b82762b4444309d822e110a31e2b4444308b82762b48046018822e))) (q (q (ReplayFast.packedGroup 6 0x257876a21988b69c4849212c8832035807e4f742e3030a2722a38a5e24ca166188895e1da8c3e2dd83ee12c40bf02fa1661daa88a0e940bf24c862a2a383f215284868098a5a03089ca1da8bc62e29e8604d835e04e842a10c865202f9049010cfb225d8041008c02236d404b75f841e7f2404304091c5008c95200898ae14580423ec811201282e20bc93a60c2404b00898ae0108b9e2ea81120128fb225485163d5850a13383a22bb43bb206908a3d7968a6f592720ee844769f842677c40232ea8ad20e0802201c850d008cbaa2e7838201c80221339139008c15e010850e2c98022898844674384da1879981136c0da05740230578b2627480da8958dba3578021092c24a65784da2dc9955136c3da34644d31349fc27ef8c8e7a144d33b79e923218ca27a544cb7009c063219bfd0b7c1120b78102785a111131cb2a82d44a783b9365126c0f21ff8a5a2ad415f0578e1111bc40e6c2446b799840e6be44472b38ada2ef41232b291de04781221718a4218ba575110de3e1059ae10f5dd9282743d310399110f2c41210998f90e8cbf24ac43930e49ca2719840e69043930e484264644393714841668d437f6d59b4e2409b1d0d4d7866108902607414b052a7ae22296f50d0c4b204b93e50cae0fa174a1010c7ca3e2898a3228785ce53f431799e94f10becf9e5bf428f219881a19642772699441092d95e0f58771088ca1629a9da5080c9a642a41df3d689ee27a419729a82fa208415f0579b161049ae5057c4161039f4d053c1128278dde04041334399109043c24a15540db00984a9020c5aa565a82e145407f30b89e501ed29e01e84121009d6501dc86e6a4404729aa2d1009c0260108b3243e80420098a52a1283424024043009813e8288c8210b843210a80460948076831a0ca01a98aea2281122b28af246e81f61ef8a6a95295720ff82c21b0822200180420208de29969fe2137871a01f828e0d483160369f266de9dbe1ce83be1d740db36382760c781de76d407f011802601da0c62b281120ff822201aa0a204f82c2a228a6a46e842a1b080423789fe21c6842e99684de10da0ca430800602081f68ad957210ca54a0fc87be2bc98ae09484a6320807e043832a03684da15781326d99ed67b1882e17c933504cc1de6f49bce6c8882e1ce9645043c7be04383d236383a209d83c9043dbca0779ed101fc02601da0c62b281120ff842e10a80461b0804299684de04f82c2a228a6a01a91ba3789fe237c800602098ae8328436320810e01f9fa5043c04600980768318aca04483fe088806a828813e0b0a88a29a91ba10a86c20108de27f8871a10ba65a137843683290c207da2b655c843295283f262b832a13680da1579efa7bb9b6e20b96461ce9ed9036c10e511407f7b99fae7e69de62f383be30e4077011842e10d81f68fd8076387804101dc02601181f64f5825210a842e8288076163815e1509f4e7ca9bea6b984ee1f481de7d54077011842a1b0404710a802605383f2a2280460368076297808501dc4f6a0e4047009814e0fca88a01d842a10ca0a212980460108b3a2c985ae01f40db009842a10b80da1508592053a29e0fca88a00f8076129924e297837e04c832289f8d8904cc3f25aa819604c9905036c14e8a780260fca88a10a842e13b84ea13788264938a5e0c182be0ff8aca66080da0df82020c88aaa33794825c4437f053803e1298a7a3f44203009814e0fca88a29783060af83fe2b2a0a25fc842e12980da57e8e266f68132540914d053c42a10b8026129814e08083660df844215084ea0e4444313d83933c98e8a0bd437f12fa1e28af81f313da2b5053c42e10d84a6010814e0d981f20df8fe216c437f41384d63d441f310d8645053c0260118b262b2804210a843210da0a212981f28379ece135a10e0ff91620534077828a82e01d422f3c8918a0349215057c1f655c84a60bda3f60df815e08b437f009938627685aa37d862601043537cc9bde0779f19061c2561ed417f04e81360e3409f07d8625009c43205f809e0098cde0614027027817e009842a10c84363208ce20e583750cac4a64d8835295287c1027c026027843610a864601086c283e417f0278026044842e10aa8b229a817e08d858e635896625c832a05f809e10b842a16388268ac432b0b786c21119975043d3ee4e392a64449415027c10e129832a0d98d4605f84a6043832a0d9802610ba0fa02782c299581fd027c02605f809e10a8cd6129810e0ca83661ef880a7319ce26528e0a711409f83e842e336a8b28eb880e202809e0b0846905fc17e009432b009820205fc17e01042db4f9889a4f6420309186cd065c3f22a381963ee80d24a193ba0de93cd065c3f22a383225aa90da03492aa0de9449043c10e3378cda0fc8026297a27e213a56a06593d6283a3ae129842a0dc81c214f83223c882da2d541c3670841e67b410f065804200983f24f58a5e29f84a690b8ab62aa894e256895e10b842a044803e40698d6) (ReplayFast.packedGroup 6 0x8a42df186a02a10d869d0a1e0c62b3a0a22ce942a04781f20b981ee0d5834a02180820be8286120813e61142878318b3a0b9850e0bb811e0b0834a2b298aea1299da26b869e10d986246e82de4d5822b81f8b8a7bf8e727ef40878318aca2b198ae01aa84a047808207ca0a21a5868e13782c28af85d67648de241b834a20480de08a812e02188b231f84d24d5408704781f21a384de764a84a8afa0a201a906e20488660d285a202082c21758de262ba0c62b18aca1a58b3a16284f624980de08a82863df8f3a04b92421568bca021a69e366422b15284d21218c7e49588b22a840df07c834a037811d020c40a0e5811e0b081f20d2a0a250a8426020869613d8306a12806a83198ae41b8ce6426947a11684665c98036037831608a84122ff933d0c5c12e5b796ba12081520df40875bf812e4d740830e5811e0ee840a0e780860098081021e1e20fd838d020c3ba0e5811e893840a0e783822cc81f210983560d2808202180820e5811e102839e07c834a41b80df4a9812e50c40b7499812e15c927d021e0a20219a820d4916e31d950a4a940830ee8396047a24e102839e0e08b262cc8ac607c83560d285b632080b6020894a45a802212080dd020e7b20e683de2839a82120808102dc3ba0e5811e893840a0e783822cc81f2109a0a20b083560d2909a0c5835212080b50d4c2c20b98be25d240b7828942a0be8ac60e680b62c98b322b3a0a21b1845a110844a3c5937e2338aea0d489de27843170e5811e82881f210284260b0909a0eea24e0e783822c98b322b38ac650a83560d2894aa2f80fe11d88ce1b68c2a0b984460c5a0a2120844a15b8582467914207491a5112de0e78790ca6ec431707c83960d2835610283ba0e783822cc8b26047a24e0c5844740782fa110cbae10487b90eec3960ee442704782ee0ba802209c868e143440b0e5811e0b08b3a13b85028318382102804603c815d020c082380439f01a8072008850d0e5c35e07c433f477869d07cc1f20cf86ee0d6433f0e5811e07c833e729439707c97b90d6c6a210b86a907ce0c62b2a88a84399da29a81f21a8433f69184261109ce50bcc4d21524287905812e45540df6a08e020378286109839e6a88d8e0c542872bd839676282f283a8d8e3b38f6a0a140df1b182f9008c44a00884ee13784ea04784be057842a17385c21a880de551946a0c1a76e29a833e2cf84c20d6823308c8522111444b1378442047435b7d59f2a6fa844a0d6444397ba6390eec61204740830fa843d008c4de11084de13b802204784be36d8b260e0800aa01a0a213aa30a0208752a0b84ce0b083060118a1603c84320fe84367698aee0a3908a42999e20ee8c3d008cdb63358021110e5ea047440b0bd869209c42231029f4d047c22204780f2294903a39a40cf198917a033913d047c22283ea75208880f229a8bde83e8e6a10a8916009811e45883021a5a0b6131a1fe0928e322ae9445088c442088a10e2b2a0c6351a10e2b2842e831842a46e86960b9814e141896a259855263244430888043827a10ea098bee010443f0f29995088c222057441753d803a4b3422310d84328278ad282880260a382220f6d2be6c0417329a8171088c22236443c30f083da4899ad10f6c42651f43c37d39e6e1039afd0e7daca6a284126bb43976aa841677e433f537925e15c96fd0b6c41223d42337dd84266bc41bf790a03a6b9410b1eba10902fc13604e8231019e75283e82c20e982da401984a0da80f2a2c906e0e7806e01983c22ca964e14485c217480be32f847621184b2040833e26a93c102fe75241b806e0e5878604280be0c881bd0f0cbde0da8c210e9cbde0da90850e5c3c27cd42db2f7836a4218456116a7520da8cf2a2c83960b6836a9d4845a33ca8b21158c822fd83a6799a7fe7489e960f6999a2c5805286c8b4611043db116a7526128c822fd9e669ff98467489e962c5805210f8b4666683da110c7429b643a710099660609b450dac36a9d4a0fa20387fe1fb8c0e302a75261284b217184420dbcc5a677847242d431f0c783290dae75283e87ee20383a61ff880a3038c0a04e8c260b0a75204483f21ef909a42088d231684720da84da12d9f3675499c27ca9f520db9dc1136de666669d2279d9d9a0db9e9512dc4027569d6a19a87c112cd1ae626436b0da845e10e44430b090810e9e5ee168855a03c8c0a9d482e240185464ae921a044880e1ff87ee2028c0e0fc8c260b982c2426908231699de11c8cf211d97260e7834a18083a662c89de1448bc212b8d1e5c843a70b0942a42880f23038be60fc8a3e13e98769d4905a2c487fe5c9847200d839e0e983c31659e750e9d1ea50c422b67b9fbe0f09df1078c1e208a40032bf80010e8c102174814d0e1c05e9ec8ac60e042f31109f49024cb4e024852612d838501de73a01d84021039a5d0b8d9da1a942db1d89e4102fcbfa0b688a64fd407f02f862a030a2720b8a02608b8a8e0fc854a29681260d789328598ab6)) (q (ReplayFast.packedGroup 6 0x4a87364c7414b04a967203393d60d3848a4c7812a405921104bc34e4c7412b00395b9037c64221040cb59880ca7fa8f76867a0960339ff203796723cc94a1032c0ce0329fde4c69651032c2c259880ca8b9a18a04b931d032d66203280ce3cc9651033d66205280ce59882b68f68346178817204aa18e54d8a4680341730d1883a05b8c8259896462399249033d662033814b49b931d033c17259882b6052819646f84a27f6a0023dd94568f1900205080cd065c1968b881429d992fa5914197268819646584a21598dfd065c9a215f94a21238dfd05cd21237585ee482414b54d812b0229669033cfce591401759880168458f3259e9212532931e4fb857611f80cd005d66205280168819679005c12a05c931e17c883659185fe485822e005417352992b63788d6246aa0a630a8876591414b598812a24794a25959212122898e041412b39f967a4c6891e0329fea3dda09686794a2037e28a4c740cb4c3949a077939a503408b361808a05c967a03294a28b8927a9d9921215f8142353966244191022688c825918d4a2218c2a30c8c36354802605881563df8f8e3ce8e5e80b8e3e56b8b7e27e8cf23399656236821203740cb598808a59e85f615982d23d0408b052808a0239645022c14a192a3da484a532528821e355857e5989106440906212b89a22218d5209d8c6239d82a23dd8f7e3e3848a7b3895a3b48f3a88c8e5ea47814214ba02e815a0d20699656022a7b6032812a0738e35052c14a4c741734c79672052d26e598413f12f859218d8afa09c83f641a412300384a9047c5621228dfd041c56237f40ff71b915a6e640f729a830503cc00e4ef92863499165037c00e29a87fe2d740cf17e8fd61a040b7178851d020c00e17e80b65c083ee5a580829e440b717a85fa2db800e02d830e0d9926e0b085fa17c85e253d84be020a2be07f40b702d85fa17c85e2033830e04b841616381f6a2a40cf07d829a50e94f902dc00e17a85fa17c85e251d959e00e858e036866d020c48a17e807e04b970501fc00e0369c71012c04a828850298e8a6a0c186b2065404b1318a91008ccae48440130198085003c012008800e02d4023008811e693800e351802204782c200380f22f7a0b61efa04a87f82e22cb94d210d842a020402329786ae00880f21268fbd008c00e2b4807e037401303d811e97b80fe1a880220b9800e03d80120128bc6949a6e684786e241b404b00380ce03d811e97a802203f86a210c842a0b984360d5946a004804a41ba8b201b831a0dc8376410944669881c2132803a65a9ef503fc00e03380f6047a5ea1a48d4503dc35e0d640df0709965008c022033c00e03780ce29f80f20fc8a5a03d862a2a3854a0d883f280989f286a80fe2f784c610d842a05c8aba1dd824a5128f6e67c941103dc69e101812282d40cf04780ce18486a1033c0de004800e03d811e0b080f229a830603386922f7a0ce379810690d8509041cc0e907850903dc11e97b811e170869e2f780de003a1fe90d8aba11e834a0d5801203780f2003842a041827a530841a4279d060ef9d71037c0f200392ba1a882e60378a7e4dd8506253831d037c00e03380262f780f287f8049033c69e4aea75102dc35e04782c21a5a75212c984a0b983fa02180f20da832a90d8511021cd5a021822275440870b6a8a1020dcda7389c467319cea70b83aa01482ad012c11e184811e07b811e1858612047800e1a882e602083fa506811e0b0800e1a7843610c94b610a86a20d58a6a0b7a85a03d9e1660f80861e1a3ae029877e209847a0d5811e0b787be004800e01280b6033404b29d804a037909e75e9d6a322813d037c41e3cb9fbe7bd8c127e140b70d5811e511814a02d8dd1021c356047800e03f831a0dc80ce02181c1004c11e97a8082047800e0fe801205c8ad1004c01207c8082047861203786a20b083fa05c800e85582e610a843610c8c26145904642980fe08a80f678584e651a814a03399e2374825a6fe422b03f8319004c11e037808218486a20b081f217583fa00382e610a843651a82ee12f8a0e004824e05c8a8203d94e6145904635991d61c78da62de41f3047861207bc6a200382e6507417338c8c15037c11e1849451020e5ee04740232b4800f003802602087920e58021003c0de2c9838202085a61a7800e10898ae05740df02080de05ca5f607ca0b2003842105ce63a1698db62ce84ee0e0899e05c40df07b808216980f207c80de25284521a741f3169838a36d833e2ce9115037c0f207b80de02085a682881f22a389ca36d8dc22ce911e2fa862a0bc41f33fb87220f041ef02085a636ba829037c79202040870358341020c1f20d78082021802398e802204781f2828815e1a4843210da2be764828e2089da60f64087021806a037906d04fc56a53a408701a906e020811e02181f20bb82de8318b3a0b9850e2b3a0a250a81ee0b083560d298aea12828604b854a12182fa4818b8a26b94c64bc806a04f91ba10d9fe2) (ReplayFast.packedGroup 6 0xae81e1065c4a6065410b29a81090d9c2ce49140171df80150d8c8b2005435f23080150d6c6d600540e703980150d5c9ba005435327480150d2c5924d14343834943d08fd43e4d581fa08f84964f5926a0348576281970d08fc23e5bd81fa5c293565c38e6200e80828e694ea72e89be18da7f2564423f4d5891e5b896f6292898e08f94ea1e8970d08fd6f607e9fea3dda09604f823e49aa1ea564423f03681f627686268d882361648d6a03e823e26191d61d99f8908fd86e611867262641c708f81c50cfc8d6005433784b89fd052d4ea49a856215c81490cac4923c140af03e80ad053c786005832a0cd814e66343371ce8746662432b1e1832a00541bb0168452028a0ce06e90bd0c5c03611a87420c5432b79a99921cf9e5d0c6de8611b9f410c5d99a10399190afc2be00d430b1009c1d0bedc261009c610bcc46283342ef708840271742e37ef99ee1d09f850b7c5da00d42bf10f83ca0f442b322f80150abc01283d815d09ecc1e2b442778348f4656b426709981f109bc9d600542671769585095c122758424b41a8f81053de5a1d09e69046cb163a740b31e2801502bc1120c2814e0ac40ab2338015006d3d649a400b0bd800a01681f6a2f917d002c00a0bd84f644b400b002845e53b400b0bd820653b811a00a8ae600284ea44b400b19b800a1cb94ee02a80ae007801a0ab8d7615090b2423824a099825609ba00a35880b2274827641388e609e426f5f6826d0abe4e60b082be0ab91c10b6c7fea2c42d37269c961ce9c9d0acc2be0b082af0ff8aca3c942a308180560bd429f8a3a4150a6c712005428f27180150a1ce4a005419b2208fce3dda415003c00e066427b00388c909dc00e1f04273003879909bc00e135426700386dd096c00e86d424f0038379092c00e5f2422f00393c5036c00e036422b0038365088c00e524421300393b9082c00e4ef41ff00395e907ec00e58541f3003960907bc00e57441cf00393d1070c00e47d4197003962105fc00e4b4417300385b1052c00e584412b0039515048e0a2009801103ec00e0a740df1e18015032e63a9d440c70b38639022c7a6008e35a005c01654d812a03780ca008a19a59880c6484a0de0239672591857e221808a9054023008931d031c0224c793920374023008966a03e8122052812a17a9662037921220d80c61839646219885259c414b03e966204a80de39f926e59c4123005953503ec0de15383f22a380161a6812a0378aa659185ea0fc91e258d408b3e38f024fe40170228016032c02259a408b0038022032808a59b8de24f5854e06a82c2297926a599931603e96460de962e61889663a140fb04a808a00880ca59b93d649a81aa4c5854e599857e122815203ea2a61d240fb022802204a80ca59b81aa4c585f24f2408b032812a0fc900658e808a34490520d396464c891e217c813e529408b00383f2032900658e93d648596760de80ca1c29321005c12a02296720058129008c0fa0378e8e54d80de03e80220b29661041e3120994023048812a00885e6041412f24ba415048c12a03e80221798c823cd81229988f8e3c0931a1a0856248441232928ac103ed31e0c380de04a84a203e802208985f204896624f5854e48387d6159859a3bba866825905e46f8ffe4249645048c0de0488d6204a802217c8836591812e3a1953504be2962b0412304a802217c810732c9671008c02252840fb04a802203e966237394a103ec12a12880de008854e03e810654c949e0ac85623d3410704a84a2008935a810945503ec12a00885b603e857e041a06e6c194a1041c12a00885f252840fb037854e59c40df0329679008c0ca0089679031c5ea1bd402300880c64c7812e0cd40c70378c82008854e094830e8458171008c0de04a9662008931e08688ae7f68f76825826e85a80c5037d2124f580de008931e05484ba59140df03792120089b3a4c7812a5988c8200e874e03e9fea3dda09609b820a031d53637880c5037c02259888ae0378f8e7fa8d52484931e59880fb59581fa59c40df04a80223a6931e0828faa54d4023320865606580fa23980224fb40c7a379e4630a80c659140cf1769ca5032c12204a80ca0c880ce0059671032c0de598814a04a8122911965626380ce59c8f360329212041817d037c12a4f5921207096723cd9016037931d070c12a04893d64848f36037931e54e817f04f94a1037c14a04882c2037a4e505cc12a59c9536484931e3cd9359048d53605c966a052812a12385da0489c5105cc17e009817105fc12a0c880ce59c4173003814a37c812a05c931a60285aa197866d05cc91e595953604a83225988a4a5b6814a9fc931e466a4de528414b04a848a052817e04f817105fc12a070966205f89a604194a1070c34e4c7817e04a953a528417f05c921204a93d6032413f04f8592a0e817e44841975988886400964505cc17254d812a0d396620d1814a37585ee48489a624796567fa8f763dfa19e88c893a83493ed05cd536))))) (q (q (q (ReplayFast.packedGroup 6 0xa282a203b403f04a808e02f804a01185622978322153870a00f80ce4b99e2255a408f02392e202f812a011854e006804a0d384a2568a4021d58d720ac9565023c08e0118129023c01a012808e04a40bf012812a03580be0118a8e03080c600640c3012812a02f804603580c209383f200f80ea0c4953d02fc0be51c40d702f947204a80461c292e1030c0be04a80c251b804603582ca4b740d704a80be51b80d604a804a02f946e158804600f956278880e9035c01a0118a8e031804902fd59a04a804a15f80be05280c255392e20fb950a2938ed6072977a96040bf56680be56183f200680c2052812a01289b24b8821a5c6809e559888a05482764eb40bf05280d60308df204781424b88152559836202f40d72a3804a094822a04a89a6035a24a3dfa23205582f6072825e098857e08692dd055e24a3e38e5e0498d9d047ca8e0128252052822a04780d6229a24a3e3815a397a2d5047ca8e0128252052822a04a80c2055815a049848a2f5811e006415b3dda0960128a6a0c082a655b92e1047c0c20558f8e397811d055c04a2699f72905801a221921d047c04a04a80c220f811e559888656b93ad052c0c2051cfc21199e25047c29a8b340eb29780cd030c0c204a40cf0cf8285030c0c256195a20c8801a128804a56690168008fda4b840c32a3804601289a651c959a568a39a4b882b68f18156058814208f954e29a952641a907e0c1409f0a682b243740971e980cd012d1da01293d656140630fc8019012ca8e476812a0278062030931a0128095030d1da3f991da0278a8e018812a01292e1018c0c203a8fe601840c303a80c204a858e8ac97da09b812689288a63e38e5e06b847a19d40eb0308a8e04a804651b926e03a92ae226883a7f7834605094620518df9027ca8e476812a011809e51c8fe6018a099027d1da047809d03ad2ae03a9459027c9da2a3931a0278095047d1da2a3804a04a40eb29a8149034cc66006409705f80464ab404b24781f62769586011947255d980a1899fea0308f7a3e3a0463978096122834a01285be553404b3438a4a26380ea24388ba0368049025c1f6276862616a8d6a4d495260158126030848a0d2819e06b8d2a054886622b956600692c2061404701180964c692e217c9586089809624795762638ff637a93ad025c04656180967f7959a0aa92e1025c09608985f2561959a4748291025c04607d95864b891d20d1883a9b5814208f954d011d1da5618046320821e1588fc6060959a0259576299820e0d597660d6811d025cd5608785623f189a629b88ee7faa3ba0568f763df80d23b48f623cea92a3ad8d162d28b9a3e88eaa3af8096391852d060d58624795768ee816703493ad056c98e4d2411f561821e1588fc60d5849e3df894655341170098019031d586023c5f212885621a08eee825874a0508ef23ba905e3d38a0227b955e54e808d02fd5665688c7a0a6885d023c7da55995a255382b291a40472698562087801a22b84a237382027f68dfe04b81ca3de8f8e17885e63ba8e5e56892e20ad808e559a6465538a6a011903a0c1890a049a93d008c0d215d819e1a081421788f29006c1a200881fa00696f602f834649a89a612280c653a856237f970d031c11600882b60318046549910d031c01a5bd802202f834649a89a606881fa5c3969a031811e53a40c700696f600880be0d1926a26990220598f7e88c8f768678a4e068970e07e80c65648dd617b893a0d040c7068970e045801a5bd802202f834649a89a607e80c6532a2e2372a3f65c28142049a44e2a5866a00d411708381ea08180be07280220d1926a00696f626980220ad81fa5b89fea3dfa232433910e53a40bf00882b6045a6d681281ea02f411700882b6910801a07e96f624a81d20be926a2698a9a3dfa23204581ca08181ea43394ea091815a81741170be926a00681d200882b691096f624a81fa0bf8a160cca05e0ce9b3a085897e09185e221594ea21985620a78182045433305b80210bec1d257f8021074c01a5bd88e2736889a2219681068c1a207481f908fc48a45241d300d85da56441a33a38021006c01a07e80220ad834e1ad802e4ea9c0a0728126257828e219833203581420688e5288c94ce40b414b0ad8346863402300881f9033c29a215402305296f64d581d256480ce008833653a4023033814a4d596f6074959217a88365b1823e31e9e460be8a3649a86f621988a600840cf4d581d2564814a5bd970a00e80cd074c14a5bd935608f81d25c2a11600e985e53a41d308f8de205296f64d5836a53a863e30a81d279196c50dac23e358814a5bd935617c88363a196c50becc4208f414b4d581fa0be823e153836a4f5926a052a86a564436b4d581fa0be94ea17c823e15393d649a814a0da969a122a2a60be94ea4d581fa17c823e1d281420549cc25b1436b08f854e5c28a8e0fb93550bec1fa08f854e5c293d649a823e0bea11656442fb15fa86a4d542ef0be9c9d0aec2ee72641e3) (ReplayFast.packedGroup 6 0x1dcc8201d40230318021006c0c200641a33208b69067cc8223a419732088e1063c1ba00840af16d80ad061c2560064183167802105fc1aa008417b57b802105dc2ae006413f04f8021048c1220064013004801905ccc8282d416f0d98021059c5b68f0416316da10d056e33a00841576868021054cc8227c414b320825904ed0fe00841334b0801904ae6f2008411f3208585042c5b639a4103320a63903fd27a00840fb3a3802103cce1600840ef39d802103ae2e200840e316da0f9037e11600840d716da09d032cbe600840bf332801902accba006407f3138019019c2ce008404f3208c7d010ccee006403f0b0802100dc4ce008400f18d8021001c0da001815e00380da00180c9003c7f2036800602a8c0e33480660c6a82a0c5400703687fe01082c2001800e1ff80da3bf400f03e9e15001cde22888a2e0018036a0b82c204e813603687fe1fe89ae172803e02a836200684920139e56119845a2da80c6043800d00fc00600d8de226ba82a4358b3a97381f602f403703687fe02140071ff80060368085001c2c204e81361f880062a280c6190802604c823a0b188fe0e8400700f98ae1ff80da8318ac62b28b3a01380fa0b9803604e813603687fe1f887f6119845a10e80d60e8800631f83f202a822a0b882521049bc27999e9a0759e01001c8b6212822a8c6800500fd8ae1fe82c20bf81ca03687f6957807e22e80aa404803e12280f101fc01a124807d035ca863788101033e1fe32d80dd01de63a01d40c71908c99030ccf69d1801102ec81a82880b901cccf201c400f003903206540bf0a0850d01cccaa006402b0ad80c60ce82ea02f824209181b625a8a8a200a07a41a4027030802202f898225f896a257802601c8029009c0c200880be260897e25a895e009802b0fd8989009c0c638a805a063802600a80be25f843694b8279009c0c638a802a02f82428f68025031c16e00a40c300a816e16d80c638a80ce2a484ea03040cf10d802a02f897e090a03e41a4027035802606340c738a802a02f824225fa3da05b80c6033818e035c05a5e6835e1ae40cf02f897e00a816e0318e2a03240c710da03e39a40c306f80c216e80c500ac0be090802a1478e2a03380be090a3da03880261af88e26c09b8e05d80d667840e30ab8c1e05740d701680ed033c0be090824606d896a2a280ce41a880204240cf02f898225f896a2578e2a2e1832600d80ce06380c2031805a16e898a0fd8021033c0be25793aa25a8982091824238a803608581ca009842a10d8e2241a801a8f68a8a04283f6099802295d85da82d81c2088823208040c76e09af1030db5e780817a6ab40bf07a82064738f2902eca0a65b8bd203840b7608982e322983502cd17600840933cc8021013c4d23398019011c95e25f8015000c0da0009c71002c046013801a0098009011c04650d404f3208046241a63a733404700284326cc800a10a843673497aa5eb9c3e0118bde83e802610b85b6307a0e687f84c672b831e732a52a7359c7633e8091011dcce3c698ae7328c86045400b717800300f800200291c60ae8bde229804682d8c221ef804d011c0020ae91c60028b1a2cb82ee0b4873a0c2400b000803e017800a47184920ae848a83e801a09c822e0b0812220388864268209000c03e002a84a01180027d39cce722867202c805e08ba84a22b888662b801a3b6820902ce84a62ba0a26294003002800262ba0a210482d1013c48a08483f208b40030028002013405f297828e2ab404f62b8412727400300f800aa128b7e328804a828845a1049c967269c3a1f18001011c4de002a84a013804a13d977a0bca82500fc04600f804f62b8009011c03e4718bde0e9a1fd00fc4820179c6200f9c320ea9c0e1379c4a017803e7189c320ea9c0e13e9c6e13da0a26e68b0e716403f017803e13780be02d803e017804602e8386828901202c835209b8171011c5b66e69c4a06c851a3b18eca82884fa38e9c5a03f804e076403f02d9c5201783b2028803e14d853a712804616e80220fd912e01582d6071803100fe7b2114803e44b91c60db89f102fdc4a714802216e845271540b701784f60ec80a2016827e03b405f02f80b67189c4e0fa805e64d40b727d80b6a12800902fc0be0eb9c860ed9c3502fdc6239b9c4d017c9f601780a203ba82a2cc805e02883860e4845204481e600c40b702d841272283e2737404b325804902ddc7a0f89c9d012ccea006404772c9c1a0f39c5500fc42a44b82da471402301281664eb802256180be15395a2008958604a8496012857600f86b607280b62d9403f04a8496012857628192e1008c0be24785323e38e5e012812a011808e22688860ad89a6125857600f8f02390a0d209782160728022049830629a945a400953d023c9a61258576905829e3df8f8e178a232397a0d256b821641540472a380be247804a04a8576094822a0238592011907a4358351023c03e012946267492ad011c0fa15d825235a859241e979e)) (q (ReplayFast.packedGroup 5 0x5a4808e500403f0018012006800a094830e08a854e5aa94ae0cb813d006c012001886622788aa22b801a00f96925aa93d6017922a0d3932e1c1940100fc006004889e07b401b004800622781ee004800622b889e5a48012001889e12488aa21993d6017854e0d3932e48a96a2006a5c281094ad006c01200188aa222889e0279685004c0120458019004c00641b806a0368011003c00e72e403b00196a900dc0064cb403300181ed00ac006500402300196a200e932d006c00605d40175a4800703680160188022001848a07c8886229803207f40070058006048802a006814d00cc00600580d202240230019e76007c48212281cd005c006124801622a9e75005c0060058022007a0a201e401f00a80160078022327a0a2113401f001802a005804a0078112059802201b803e1198096118845a1fa8806124983279b982e7659e4e05e8a422229dfe068852604394bd008c016001849200a814e927826a012801e044846605984620088036055803100dc00600a814e02980e6033822a7a19e923279cd9005c01e124802a001815220287ee05380e200d80a605a8042005895a32a80ee0314043001849200a801e202814e00d80a2026810222a832a7459e5a6d489967638052046a7b900dc01e001849200a880a0538056044810200c88fe00d88aa5e692f60c781e100dcbde00780e2202815200a800600d80162568caa03b8466025804d00dc01e00a800623f80e22f7815225b829a0c7815a0138071007c00600d807622b88aa2228a6a007802a04081722f78b2e030811e6389d623a987a6035818e01680420f180a60339409007c00629a803601d88aa00a81722f78b2e030811e6388ea601187ce016875a035804200780a604e80ce08a404329a824900dc02a00180b900ac0da00d81ae00a800601080d642e404300d849229a802a001813605980b602b808500dc02a045800600d8042057807e05840370018122638810900ac06600a819229a80620048036a12812a03c822900dc0122c981220018812010929a00d84620f54067064811500ac0aa06480060458042004a82ea128066001818a061845e05b802a03d40ab06480062d680aa02f8ee203240bf06480be04c8b26004413304c803605b419306a819203681ae62b8085064c1ae22a8006206835a1db80da12480060af818a06484666a68c8a6a741ab036800606b81aa0f041af2c6817106ac00603698ae01e40cf0a38015031cc8248840c332080cd) (ReplayFast.packedGroup 4 0x11801a07785f600d812e4c68025001c01600180364f5800a15380021ad817e0098042072810687b400b00e800600080460028dd66b593d6009400b0608035001d3d60098006000804654e8039001c00217c804615393d600980421f5a5c26c14003002801a012802608d93d60058012010800e365803a19581f616380220a58002001826d003d3d6004801603f80de0088036020800d004d3d6005891e024931a00d805e3108039002c00a01282de04f4007001819e004405f0019325016ccb200440570f98011014c0120018149013c0068b18011011c48e004403f300801100bc0065a240270019229002c042004857e00284a2006803e0d386b60ad802e072802604985e281b8ef63bea23239595f69c381a500fc01200184a2012932e405935a03796a9002c00a01280120018196010969200f90024cb403f004857e720860e0378081002c006006800a01196aa00f804a094814608a404b00194ad00fc00600f80465aa94ae0108006006800a0d3932e00484a24d680dd011c03e0118006006800a5a8801212890160d38035011c00600f94ae001801a094800a08a80425a480120018d9603a814206690025a1404300196a100fc00600f801a4cb870a))) (ReplayFast.packedGroup 2 0x80060368046013803e7a44007013805200140030008031001c01e0369e91000c002001800a010805a17985f617c803a03e8035002c006000800a0098562087805600a400b002894200b400b276800a00e8d6200180024c681f616a80364d4a12e02c400b0018002)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2714:=zu 52 1 [53,48,20] (by decide)
  have Z2720:=zu 52 1 [54,48,20] (by decide)
  have Z2725:=zu 52 1 [48,60,20] (by decide)
  have Z2726:=zu 52 1 [48,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2738:=zu 53 0 [52,55,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3226:=zu 62 0 [60,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3366:=zb 4 3 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3651:=zb 34 5 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3679:=zb 37 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3771:=zb 48 3 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3810:=zb 53 0 (by decide)
  have Z3811:=zb 53 1 (by decide)
  have Z3813:=zb 53 2 (by decide)
  have Z3816:=zb 53 4 (by decide)
  have Z3820:=zb 54 1 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3824:=zb 54 4 (by decide)
  have Z3825:=zb 54 5 (by decide)
  have Z3826:=zb 55 0 (by decide)
  have Z3829:=zb 55 3 (by decide)
  intro h8 h16 h22 h62 h64 h78 h84 h85 h87 h90 h94 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u21 := (R u85 (m.sepC 20 (by decide)) 85)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u81 := (R u113 (R u85 (R u65 (zu 16 1 [20,0,48] (by decide)) 65) 85) 113)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31695 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 59 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u22 Z1106 22),(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1986,(R (R (zp false [18,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1986,Z1986⟩,⟨(R u22 Z2750 22),(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R (zp true [35,61] [16] 0 0 (by decide)) u62 62) u126 126),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1353 90),(zp true [28,31,37] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2175,(zp false [3,5,27] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u90 Z501 90),(zp true [11,35,41] [] 0 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1585,(zp true [31,47,55] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk45.1.2.1.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R Z3235 u64 64),(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1784,(zp true [47,59,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3619,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [11,61] [16] 0 0 (by decide)) u62 62) u126 126),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u87 Z1181 87),(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2022,(zp false [23,57] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R Z2813 u23 23),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z300,(zp true [11,14,26] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1407,(zp true [28,37,47] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z2993 u126 126),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,41,47] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u87 Z1612 87),(zp true [35,38,59] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2328 109),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z776,(zp true [14,47,55] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1853,(zp false [5,27] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨Z2574,(zp false [6,17,53] [] 0 0 (by decide)),Z2574,Z2574⟩,⟨Z3679,(R (R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z88,(R (R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u84 84) u126 126),Z88,Z88⟩,⟨(R u22 (R u8 Z1213 8) 22),(zp true [26,31,38] [] 0 0 (by decide)),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2057,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2057,Z2057⟩,⟨Z2840,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z359 8),(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1433,(zp true [28,47,59] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,23,27] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3047,(R (R (zp false [17,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z608,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z608,Z608⟩,⟨(R (R Z1650 u16 16) u64 64),(zp true [37,38,55] [] 0 0 (by decide)),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,23,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3439,(zp false [23,51,57] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z932 u81 81) u84 84) u86 86),(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),(R (R (R Z932 u81 81) u84 84) u86 86),(R (R (R Z932 u81 81) u84 84) u86 86)⟩,⟨Z1885,(zp false [9,23] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨Z2633,(R (R (zp false [6,30,63] [] 0 0 (by decide)) u64 64) u128 128),Z2633,Z2633⟩,⟨Z3761,(R (R (zp false [33,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z141,(zp true [28,47] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R u90 Z1283 90),(zp true [26,38,62] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2081,(zp false [51,53] [40] 1 0 (by decide)),Z2081,Z2081⟩,⟨Z2870,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z2870,Z2870⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [11,28,37] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u85 Z1503 85),(zp true [31,37,38] [] 0 0 (by decide)),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨bk107.2.1.2.1.1,(R (R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3103 u128 128),(R (R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [14,26,55] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1731,(zp true [38,55,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u49 Z2505 49),(zp false [5,27,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3555,(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3555,Z3555⟩⟩,⟨⟨Z999,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z999,Z999⟩,⟨Z1953,(zp false [17,23] [40] 1 0 (by decide)),Z1953,Z1953⟩,⟨(R Z2678 u84 84),(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3823,(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 7 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u22 Z1110 22),(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1990,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1990,Z1990⟩,⟨(R Z2781 u126 126),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u85 bk65.2.2.1.1.2.2 85),(zp true [38,55] [32] 0 1 (by decide)),(R u85 bk65.2.2.1.1.2.2 85),(R u85 bk65.2.2.1.1.2.2 85)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [28,31,59] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2201,(zp false [3,5,53] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2949,(zp false [17,23,30] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R u90 Z505 90),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u87 Z1600 87),(zp true [31,55,59] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3255,(zp false [23,27,39] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R Z746 u16 16),(zp true [14,35,47] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3635,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [14,31] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u87 (R u85 Z1185 85) 87),(zp true [26,28,31] [] 0 0 (by decide)),(R u87 (R u85 Z1185 85) 87),(R u87 (R u85 Z1185 85) 87)⟩,⟨Z2043,(zp false [24,53] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2818,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u8 Z309 8),(zp true [11,14,47] [] 0 0 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1411,(zp true [28,37,62] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk43.2.2.2.1.2.2,(R (R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨Z565,(zp true [11,41,62] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R u87 Z1616 87),(zp true [35,41,59] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk45.2.1.2.2.1,(zp false [5,17,27] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3394,(zp false [23,30,57] [] 0 0 (by decide)),Z3394,Z3394⟩⟩,⟨⟨Z809,(zp true [14,55,59] [] 0 0 (by decide)),Z809,Z809⟩,⟨Z1861,(zp false [5,39] [40] 1 0 (by decide)),Z1861,Z1861⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,23,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3684,(R (R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [26,37] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2061,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2061,Z2061⟩,⟨Z2846,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z366 8),(zp true [11,26,31] [] 0 0 (by decide)),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u90 Z1443 90),(R (R (zp true [28,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3073 u64 64),(zp false [18,23,51] [] 0 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z613,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z613,Z613⟩,⟨Z1659,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1659,Z1659⟩,⟨(R Z2456 u64 64),(zp false [5,23,39] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3464,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R u87 Z980 87),(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1889,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1889,Z1889⟩,⟨Z2648,(R (R (zp false [6,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z2648,Z2648⟩,⟨Z3765,(zp false [39,51,53] [] 0 0 (by decide)),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1292,(zp true [26,41,62] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2089,(zp false [53,57] [40] 1 0 (by decide)),Z2089,Z2089⟩,⟨Z2878,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Z2878,Z2878⟩⟩,⟨⟨Z474,(zp true [11,28,55] [] 0 0 (by decide)),Z474,Z474⟩,⟨(R u85 Z1510 85),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk45.2.2.2.2.2.1,(zp false [18,33,51] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [14,28,31] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1756,(zp true [38,59,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3572,(zp false [27,33,39] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨Z1003,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1003,Z1003⟩,⟨Z1962,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1962,Z1962⟩,⟨bk113.2.2.1.2.1,(zp false [9,27,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3829,(R (R (zp false [54,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 62 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u22 Z1114 22),(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1994,(zp false [23,39] [40] 1 0 (by decide)),Z1994,Z1994⟩,⟨(R (R Z2785 u86 86) u126 126),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u85 bk65.2.2.1.1.1 85),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u85 bk65.2.2.1.1.1 85),(R u85 bk65.2.2.1.1.1 85)⟩,⟨Z1365,(zp true [28,35,38] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2205,(zp false [3,6,23] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [11,37,55] [] 0 0 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1604,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1604,Z1604⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,9,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R Z3262 u128 128),(R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z750,(zp true [14,35,62] [] 0 0 (by decide)),Z750,Z750⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [3,63] [40] 1 0 (by decide)) u64 64) u128 128),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,9,27] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3649,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [14,55] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u87 (R u85 Z1189 85) 87),(zp true [26,28,41] [] 0 0 (by decide)),(R u87 (R u85 Z1189 85) 87),(R u87 (R u85 Z1189 85) 87)⟩,⟨Z2048,(zp false [27,30] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u87 Z2822 87),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z343 87),(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1419,(zp true [28,38,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,39,51] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z587 u16 16),(zp true [11,47,62] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1625,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1625,Z1625⟩,⟨bk109.2.1.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3412,(zp false [23,33,53] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z822,(zp true [14,59,62] [] 0 0 (by decide)),Z822,Z822⟩,⟨Z1870,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1870,Z1870⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3716,(zp false [30,39,53] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [26,55] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u8 Z1221 8),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2066,(R (R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94) u128 128),Z2066,Z2066⟩,⟨Z2853,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(zp true [11,26,41] [] 0 0 (by decide)),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u90 Z1451 90),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,27,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3087,(zp false [18,27,39] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨Z617,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z617,Z617⟩,⟨(R (R Z1674 u94 94) u128 128),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(zp false [5,23,57] [] 0 0 (by decide)),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3489,(R (R (zp false [24,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z991,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z991,Z991⟩,⟨bk45.1.1.2.2.2.1,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2660,(R (R (zp false [9,17,63] [] 0 0 (by decide)) u64 64) u128 128),Z2660,Z2660⟩,⟨Z3793,(zp false [39,53,54] [] 0 0 (by decide)),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z165,(zp true [31,41] [32] 0 1 (by decide)),Z165,Z165⟩,⟨(R u90 Z1336 90),(zp true [26,47,62] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2099 u72 72),(R (R (zp false [54,63] [46] 0 1 (by decide)) u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2887 u128 128),(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [11,31,35] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1572,(zp true [31,38,55] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [3,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [18,39,53] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z702 78),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1772,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1772,Z1772⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3589,(zp false [27,39,53] [] 0 0 (by decide)),Z3589,Z3589⟩⟩,⟨⟨Z1007,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1007,Z1007⟩,⟨Z1973,(zp false [17,53] [40] 1 0 (by decide)),Z1973,Z1973⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 57 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zp true [11,26] [32] 0 1 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u87 (R u85 Z1177 85) 87),(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u87 (R u85 Z1177 85) 87),(R u87 (R u85 Z1177 85) 87)⟩,⟨Z2017,(zp false [23,53] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨Z2801,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (R (zp true [61,62] [16] 0 0 (by decide)) u62 62) u126 126),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1385,(zp true [28,35,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2986,(zp false [17,27,39] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,38,55] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1608,(zp true [35,37,59] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3324,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z772,(zp true [14,38,47] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1843,(zp false [5,18] [40] 1 0 (by decide)),Z1843,Z1843⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3656,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u87 Z1194 87),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2053 8),(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2831 87),(R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z348 u72 72),(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1423,(zp true [28,41,55] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z596,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z596,Z596⟩,⟨Z1636,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1636,Z1636⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,18,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3433,(zp false [23,39,54] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1881,(zp false [6,27] [46] 0 1 (by decide)),Z1881,Z1881⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [6,27,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3756,(R (R (zp false [30,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [26,62] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1275 u26 26),(zp true [26,38,47] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2076,(R (R (zp false [30,63] [46] 0 1 (by decide)) u64 64) u128 128),Z2076,Z2076⟩,⟨(R Z2865 u64 64),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1464 u84 84),(zp true [31,35,47] [] 0 0 (by decide)),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z3099 u128 128),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,26,31] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R Z2484 u128 128),(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3505,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩,⟨⟨Z995,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),Z995,Z995⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2668,(zp false [9,23,27] [] 0 0 (by decide)),Z2668,Z2668⟩,⟨Z3811,(R (R (zp false [39,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(zp true [31,62] [32] 0 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1343 90),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2891 u128 128),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [11,31,59] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1578,(zp true [31,41,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3211,(R (R (zp false [18,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z715 78),(zp true [14,31,38] [] 0 0 (by decide)),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1779,(zp true [47,55,59] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2522,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u128 128),Z2522,Z2522⟩,⟨Z3615,(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨Z1015,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1015,Z1015⟩,⟨Z1981,(zp false [18,23] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (R (zp false [9,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,(zb 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 59 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1107 22),(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1987,(zp false [23,27] [40] 1 0 (by decide)),Z1987,Z1987⟩,⟨(R Z2755 u62 62),(R (R (zp false [9,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z218 u21 21),(R (R (zp true [35,61] [32] 0 0 (by decide)) u62 62) u126 126),(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [28,31,38] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2176,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z2176,Z2176⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [17,18,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [11,35,47] [] 0 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1588,(zp true [31,47,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,6,27] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3236 u64 64),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(zp true [14,31,62] [] 0 0 (by decide)),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,51,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3620,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [11,61] [32] 0 0 (by decide)) u62 62) u126 126),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u87 Z1182 87),(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2026,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u128 128),Z2026,Z2026⟩,⟨Z2815,(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z302 8),(zp true [11,14,31] [] 0 0 (by decide)),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1408,(zp true [28,37,55] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2999,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,41,55] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u87 Z1613 87),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2329,(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2329,Z2329⟩,⟨Z3359,(zp false [23,30,39] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z804 78),(zp true [14,47,59] [] 0 0 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1856,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1856,Z1856⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [6,17,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3680,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u22 Z1214 22),(zp true [26,31,41] [] 0 0 (by decide)),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u8 Z2058 8),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2841,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z360 8),(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1435 u26 26),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2241 107),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3052,(zp false [18,23,27] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z609,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z609,Z609⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3460,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R Z959 u23 23),(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1886,(zp false [9,23] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨Z2645,(R (R (zp false [6,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z2645,Z2645⟩,⟨Z3762,(R (R (zp false [33,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(zp true [28,55] [32] 0 1 (by decide)),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u90 Z1284 90),(zp true [26,41,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2083,(R (R (zp false [51,63] [40] 1 0 (by decide)) u64 64) u128 128),Z2083,Z2083⟩,⟨Z2872,(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z455,(zp true [11,28,38] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R u85 Z1506 85),(zp true [31,37,47] [] 0 0 (by decide)),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R Z3104 u128 128),(zp false [18,30,33] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [14,26,59] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1742,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1742,Z1742⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3559,(zp false [27,30,33] [] 0 0 (by decide)),Z3559,Z3559⟩⟩,⟨⟨Z1000,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1000,Z1000⟩,⟨Z1955,(zp false [17,23] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨(R Z2679 u84 84),(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3824,(R (R (zp false [51,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 62 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u22 Z1111 22),(R (R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1991,(zp false [23,30] [46] 0 1 (by decide)),Z1991,Z1991⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [38,59] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2202,(zp false [3,5,57] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2960,(zp false [17,23,39] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨Z512,(zp true [11,35,62] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1601,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1601,Z1601⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u128 128),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3258 u128 128),(zp false [23,27,51] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [14,35,55] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,17] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3637,(R (R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [14,35] [32] 0 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u87 (R u85 Z1186 85) 87),(zp true [26,28,35] [] 0 0 (by decide)),(R u87 (R u85 Z1186 85) 87),(R u87 (R u85 Z1186 85) 87)⟩,⟨Z2044,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z2044,Z2044⟩,⟨Z2819,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u87 Z340 87),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1412,(zp true [28,38,41] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,17,27] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z567,(zp true [11,47,55] [] 0 0 (by decide)),Z567,Z567⟩,⟨Z1617,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1617,Z1617⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3395,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R u78 Z815 78),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1862,(zp false [5,51] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.1.1.1,(zp false [6,23,57] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3688,(R (R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [26,41] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u8 Z1218 8),(zp true [26,31,62] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2062 8),(R (R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2847,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z369 8),(zp true [11,26,35] [] 0 0 (by decide)),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1445,(zp true [28,55,62] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,23,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3075 u64 64),(zp false [18,23,53] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z614,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z614,Z614⟩,⟨Z1668,(zp true [37,47,62] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨(R Z2457 u16 16),(zp false [5,23,51] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3465,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u87 Z981 87),(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1890,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1890,Z1890⟩,⟨Z2650,(R (R (zp false [6,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z2650,Z2650⟩,⟨Z3767,(zp false [39,51,54] [] 0 0 (by decide)),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zp true [28,62] [32] 0 1 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1293,(zp true [26,47,55] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2092,(zp false [53,57] [46] 0 1 (by decide)),Z2092,Z2092⟩,⟨Z2879,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z2879,Z2879⟩⟩,⟨⟨(R Z483 u26 26),(zp true [11,28,59] [] 0 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1515 u94 94),(zp true [31,37,62] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [3,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [18,33,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [14,28,35] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1768,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1768,Z1768⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3575,(zp false [27,33,54] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨Z1004,(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),Z1004,Z1004⟩,⟨Z1965,(zp false [17,30] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 62 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u22 Z1115 22),(R (R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1995,(zp false [23,39] [46] 0 1 (by decide)),Z1995,Z1995⟩,⟨(R (R Z2786 u86 86) u126 126),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z247,(R (R (zp true [55,61] [32] 0 1 (by decide)) u62 62) u126 126),Z247,Z247⟩,⟨Z1371,(zp true [28,35,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2206,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),Z2206,Z2206⟩,⟨Z2975,(R (R (zp false [17,24,63] [] 0 0 (by decide)) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,37,59] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1605,(zp true [35,37,38] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u128 128),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3263,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3263,Z3263⟩⟩,⟨⟨Z755,(zp true [14,37,47] [] 0 0 (by decide)),Z755,Z755⟩,⟨bk107.1.2.1.1.1,(R (R (zp false [3,63] [46] 0 1 (by decide)) u64 64) u128 128),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3651,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u87 (R u85 Z1190 85) 87),(zp true [26,28,47] [] 0 0 (by decide)),(R u87 (R u85 Z1190 85) 87),(R u87 (R u85 Z1190 85) 87)⟩,⟨Z2049,(zp false [27,51] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R u87 Z2823 87),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z344,(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),Z344,Z344⟩,⟨Z1420,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1420,Z1420⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [3,17,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z588 u16 16),(zp true [11,55,59] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1626,(zp true [35,55,59] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [5,17,53] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3417,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R Z828 u72 72),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1873,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1873,Z1873⟩,⟨bk113.2.1.2.1.1,(zp false [6,27,33] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3719,(R (R (zp false [30,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [26,61] [16] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u87 Z1236 87),(zp true [26,35,62] [] 0 0 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2067 8),(zp false [30,39] [40] 1 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2856,(R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u94 94) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(zp true [11,26,47] [] 0 0 (by decide)),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u90 Z1452 90),(zp true [31,35,37] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,27,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3092,(zp false [18,27,51] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z618,(R (R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z618,Z618⟩,⟨(R (R Z1675 u94 94) u128 128),(zp true [37,59,62] [] 0 0 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2479,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u128 128),Z2479,Z2479⟩,⟨Z3496,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩,⟨⟨Z992,(R (zp true [19,28,55] [] 0 0 (by decide)) u84 84),Z992,Z992⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2662,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2662,Z2662⟩,⟨Z3794,(zp false [39,53,57] [] 0 0 (by decide)),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z176,(zp true [31,47] [32] 0 1 (by decide)),Z176,Z176⟩,⟨(R u90 Z1337 90),(zp true [26,55,59] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2100 u72 72),(R (R (zp false [57,63] [40] 1 0 (by decide)) u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2888 u128 128),(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [11,31,37] [] 0 0 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1573,(zp true [31,38,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.1.2.2.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [18,39,57] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z708 78),(zp true [14,28,62] [] 0 0 (by decide)),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1774,(zp true [41,55,62] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.1.2.2.2.2,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3598,(zp false [27,39,57] [] 0 0 (by decide)),Z3598,Z3598⟩⟩,⟨⟨Z1008,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1008,Z1008⟩,⟨Z1975,(zp false [17,53] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 57 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [11,28] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u87 (R u85 Z1178 85) 87),(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),(R u87 (R u85 Z1178 85) 87),(R u87 (R u85 Z1178 85) 87)⟩,⟨Z2018,(zp false [23,54] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨Z2804,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u78 Z282 78),(R (R (zp true [61,62] [32] 0 0 (by decide)) u62 62) u126 126),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1388,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1388,Z1388⟩,⟨bk43.1.2.2.1.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u90 Z2987 90),(zp false [17,27,51] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,38,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u87 Z1609 87),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3325,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z773,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z773,Z773⟩,⟨Z1847,(zp false [5,23] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3671,(R (R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u87 Z1199 87),(zp true [26,28,62] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2054,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2054,Z2054⟩,⟨(R u87 Z2832 87),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u8 Z354 8),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1430,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1430,Z1430⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,53,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z599,(zp true [11,59,62] [] 0 0 (by decide)),Z599,Z599⟩,⟨(R Z1647 u64 64),(zp true [35,59,62] [] 0 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3434,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z883,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),Z883,Z883⟩,⟨Z1882,(zp false [6,53] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3758,(R (R (zp false [30,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [28,31] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1276 u26 26),(zp true [26,38,55] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2077,(zp false [33,57] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨(R Z2866 u64 64),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,26,62] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1466,(zp true [31,35,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R Z3100 u128 128),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [14,26,35] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [38,47,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2485 u128 128),(zp false [5,27,33] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3506,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z996,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z996,Z996⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2671,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2671,Z2671⟩,⟨Z3813,(R (R (zp false [39,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(zp true [35,37] [32] 0 1 (by decide)),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1347 90),(zp true [26,59,62] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,5,17] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z2892 u128 128),(zp false [17,18,27] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1579,(zp true [31,41,59] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [3,57,63] [] 0 0 (by decide)) u64 64) u128 128),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3226,(R (R (zp false [18,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3226,Z3226⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),(zp true [14,31,41] [] 0 0 (by decide)),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1780,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1780,Z1780⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,33,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3616,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3616,Z3616⟩⟩,⟨⟨(R u87 (R u85 Z1082 85) 87),(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),(R u87 (R u85 Z1082 85) 87),(R u87 (R u85 Z1082 85) 87)⟩,⟨Z1982,(zp false [18,27] [46] 0 1 (by decide)),Z1982,Z1982⟩,⟨Z2734,(R (R (zp false [9,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z2734,Z2734⟩,(zb 59 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u22 Z1108 22),(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1988,(zp false [23,27] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨Z2763,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2763,Z2763⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [28,31,41] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2177,(zp false [3,5,30] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2942,(zp false [17,23,27] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z503 78),(zp true [11,35,55] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1591,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1591,Z1591⟩,⟨(R u45 Z2312 45),(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,(zp false [23,27,30] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),(zp true [14,35,37] [] 0 0 (by decide)),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3632,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u87 Z1183 87),(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2028,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u128 128),Z2028,Z2028⟩,⟨Z2816,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z304 8),(zp true [11,14,35] [] 0 0 (by decide)),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1409,(zp true [28,37,59] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨(R u43 Z2225 43),(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,41,59] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1614,(zp true [35,38,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,17,18] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3366,(zp false [23,30,51] [] 0 0 (by decide)),Z3366,Z3366⟩⟩,⟨⟨(R u78 Z806 78),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1858,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z1858,Z1858⟩,⟨bk49.2.1.2.1.1,(zp false [6,18,33] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3682,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [26,28] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u22 (R u8 Z1215 8) 22),(zp true [26,31,47] [] 0 0 (by decide)),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2059 8),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2843,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z363 8),(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 Z1440 90),(zp true [28,47,62] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2242,(zp false [3,23,33] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3061,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3061,Z3061⟩⟩,⟨⟨Z611,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z611,Z611⟩,⟨Z1656,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1656,Z1656⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,23,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3462,(zp false [23,53,54] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨(R Z962 u23 23),(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1887,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1887,Z1887⟩,⟨Z2646,(zp false [6,39,53] [] 0 0 (by decide)),Z2646,Z2646⟩,⟨Z3763,(R (R (zp false [33,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R (zp true [28,61] [16] 0 0 (by decide)) u62 62) u126 126),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1286 90),(zp true [26,41,55] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2086,(R (R (zp false [51,63] [46] 0 1 (by decide)) u64 64) u128 128),Z2086,Z2086⟩,⟨Z2873,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z2873,Z2873⟩⟩,⟨⟨Z459,(zp true [11,28,41] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R u85 Z1507 85),(zp true [31,37,55] [] 0 0 (by decide)),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,30,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3105,(zp false [18,30,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1754,(zp true [38,55,62] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3560,(zp false [27,30,53] [] 0 0 (by decide)),Z3560,Z3560⟩⟩,⟨⟨Z1001,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Z1001,Z1001⟩,⟨Z1956,(zp false [17,27] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨(R Z2680 u84 84),(zp false [9,27,39] [] 0 0 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3825,(R (R (zp false [53,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 6 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u22 Z1112 22),(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1992,(zp false [23,33] [40] 1 0 (by decide)),Z1992,Z1992⟩,⟨(R Z2783 u86 86),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u85 bk65.2.2.1.2.2.2 85),(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u85 bk65.2.2.1.2.2.2 85),(R u85 bk65.2.2.1.2.2.2 85)⟩,⟨Z1360,(zp true [28,31,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2203,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u128 128),Z2203,Z2203⟩,⟨(R Z2970 u26 26),(zp false [17,23,51] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,37,38] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1602,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1602,Z1602⟩,⟨bk109.2.1.1.1.1,(zp false [5,9,23] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R Z3260 u128 128),(zp false [23,27,53] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [14,35,59] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,18] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3639,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u87 (R u85 Z1187 85) 87),(zp true [26,28,37] [] 0 0 (by decide)),(R u87 (R u85 Z1187 85) 87),(R u87 (R u85 Z1187 85) 87)⟩,⟨Z2046,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z2046,Z2046⟩,⟨(R u87 Z2820 87),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z341,(zp true [11,14,62] [] 0 0 (by decide)),Z341,Z341⟩,⟨Z1413,(zp true [28,38,47] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [17,30,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z579,(zp true [11,47,59] [] 0 0 (by decide)),Z579,Z579⟩,⟨(R u87 Z1618 87),(zp true [35,47,55] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk109.2.1.2.2.2.2,(zp false [5,17,30] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3397,(zp false [23,33,39] [] 0 0 (by decide)),Z3397,Z3397⟩⟩,⟨⟨(R u78 Z816 78),(zp true [14,55,62] [] 0 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1863,(zp false [5,53] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3708,(zp false [30,33,51] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [26,55] [16] 0 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1219,(zp true [26,35,41] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨(R u8 Z2064 8),(R (R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2850,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z372 8),(zp true [11,26,37] [] 0 0 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1446,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1446,Z1446⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3077 u64 64),(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z615,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z615,Z615⟩,⟨(R Z1672 u94 94),(R (R (zp true [37,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(zp false [5,23,53] [] 0 0 (by decide)),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3467,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨bk45.1.1.2.2.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2651,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2651,Z2651⟩,⟨Z3771,(zp false [39,51,57] [] 0 0 (by decide)),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zp true [31,35] [32] 0 1 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1306 u81 81),(zp true [26,47,59] [] 0 0 (by decide)),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z2097 u72 72),(R (R (zp false [53,63] [40] 1 0 (by decide)) u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2882,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u22 Z1521 22),(zp true [31,38,41] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk107.2.2.1.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [18,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z698 78),(zp true [14,28,47] [] 0 0 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1769,(zp true [41,47,59] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3578,(zp false [27,33,57] [] 0 0 (by decide)),Z3578,Z3578⟩⟩,⟨⟨Z1005,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1005,Z1005⟩,⟨Z1967,(zp false [17,39] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 55 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 62 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u87 (R u85 Z1175 85) 87),(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),(R u87 (R u85 Z1175 85) 87),(R u87 (R u85 Z1175 85) 87)⟩,⟨Z1996,(zp false [23,51] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨Z2787,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),(zp true [55,62] [32] 0 1 (by decide)),(R u22 (R u8 Z250 8) 22),(R u22 (R u8 Z250 8) 22)⟩,⟨Z1383,(zp true [28,35,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u90 Z2976 90),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u87 Z1606 87),(zp true [35,37,47] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3317,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z756,(zp true [14,37,59] [] 0 0 (by decide)),Z756,Z756⟩,⟨Z1833,(zp false [5,17] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3653,(R (R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [14,62] [32] 0 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u87 Z1192 87),(zp true [26,28,55] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2050,(zp false [27,53] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨(R u87 Z2828 87),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z345 87),(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1421,(zp true [28,38,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.1.2.2.1.1,(zp false [3,18,23] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [17,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1627,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [5,17,54] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3418,(zp false [23,39,51] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1876,(zp false [6,18] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3722,(zp false [30,51,53] [] 0 0 (by decide)),Z3722,Z3722⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [26,61] [32] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(zp true [26,37,47] [] 0 0 (by decide)),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u8 Z2068 8),(zp false [30,53] [40] 1 0 (by decide)),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2859,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),Z2859,Z2859⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(zp true [11,26,55] [] 0 0 (by decide)),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 Z1455 90),(zp true [31,35,38] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3093,(zp false [18,27,53] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R (R Z1677 u94 94) u128 128),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R Z2482 u128 128),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3498,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩,⟨⟨Z993,(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),Z993,Z993⟩,⟨bk109.1.1.2.2.1,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2665,(zp false [9,18,39] [] 0 0 (by decide)),Z2665,Z2665⟩,⟨Z3800,(R (R (zp false [39,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z182,(zp true [31,55] [32] 0 1 (by decide)),Z182,Z182⟩,⟨(R u90 Z1341 90),(R (R (zp true [26,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2101 u72 72),(zp false [3,5,6] [] 0 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2889,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [11,31,38] [] 0 0 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1575,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1575,Z1575⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [3,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [18,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z710 78),(zp true [14,31,35] [] 0 0 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1775,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1775,Z1775⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,30,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3613,(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z1009,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1009,Z1009⟩,⟨Z1976,(R (R (zp false [17,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1976,Z1976⟩,⟨(R u113 (R u85 Z2720 85) 113),(R (R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u87 Z1179 87),(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2020,(zp false [23,54] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R Z2809 u23 23),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z291 78),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1391,(zp true [28,35,62] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk43.2.1.1.1.2.1,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨(R u90 Z2988 90),(zp false [17,27,53] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1610,(zp true [35,37,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3326,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z774,(zp true [14,38,62] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1849,(zp false [5,23] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.2.2.2.2,(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3672,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1201,(zp true [26,31,35] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2055,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2055,Z2055⟩,⟨(R u87 Z2833 87),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u8 Z356 8),(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1431,(zp true [28,41,62] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [17,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z602,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z602,Z602⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,18,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3436,(zp false [23,51,53] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨(R Z907 u26 26),(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1883,(zp false [6,54] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨Z2626,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩,⟨Z3759,(R (R (zp false [30,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [28,35] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1279 u26 26),(zp true [26,38,59] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2078,(R (R (zp false [33,63] [40] 1 0 (by decide)) u64 64) u128 128),Z2078,Z2078⟩,⟨Z2867,(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,28,31] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1467,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1467,Z1467⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3101 u128 128),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [14,26,38] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2486 u128 128),(zp false [5,27,39] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3512,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3512,Z3512⟩⟩,⟨⟨Z997,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z997,Z997⟩,⟨Z1939,(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u128 128),Z1939,Z1939⟩,⟨Z2675,(zp false [9,23,51] [] 0 0 (by decide)),Z2675,Z2675⟩,⟨Z3816,(zp false [51,53,54] [] 0 0 (by decide)),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(zp true [35,41] [32] 0 1 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u90 Z1348 90),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,5,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z498 78),(zp true [11,35,37] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1582,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1582,Z1582⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R Z3232 u64 64),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z719 78),(zp true [14,31,47] [] 0 0 (by decide)),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1781,(zp true [47,55,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3617,(zp false [27,54,57] [] 0 0 (by decide)),Z3617,Z3617⟩⟩,⟨⟨(R u87 (R u85 Z1083 85) 87),(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),(R u87 (R u85 Z1083 85) 87),(R u87 (R u85 Z1083 85) 87)⟩,⟨Z1984,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1984,Z1984⟩,⟨Z2737,(R (R (zp false [9,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z2737,Z2737⟩,(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u22 Z1109 22),(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1989,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1989,Z1989⟩,⟨Z2772,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2772,Z2772⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [28,31,47] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2178,(zp false [3,5,33] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2946,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [11,35,59] [] 0 0 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1599,(zp true [31,47,62] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,6,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3248,(zp false [23,27,33] [] 0 0 (by decide)),Z3248,Z3248⟩⟩,⟨⟨Z724,(zp true [14,35,41] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1807,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1807,Z1807⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,53,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3633,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u87 Z1184 87),(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2032,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z2032,Z2032⟩,⟨(R u87 Z2817 87),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z305 8),(zp true [11,14,37] [] 0 0 (by decide)),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1410,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1410,Z1410⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z559,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z559,Z559⟩,⟨(R u87 Z1615 87),(zp true [35,41,47] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk45.2.2.1.1.1,(zp false [5,17,23] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3392,(zp false [23,30,53] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨(R u78 Z807 78),(zp true [14,47,62] [] 0 0 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1859,(zp false [5,33] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,23,33] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3683,(R (R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zp true [26,35] [32] 0 1 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R u22 Z1216 22),(zp true [26,31,59] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2060,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2060,Z2060⟩,⟨Z2844,(R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z365 8),(zp true [11,26,28] [] 0 0 (by decide)),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1442 90),(zp true [28,55,59] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3067,(zp false [18,23,39] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z612,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z612,Z612⟩,⟨Z1657,(zp true [37,47,55] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨Z2435,(zp false [5,23,33] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3463,(zp false [23,53,57] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨(R u87 Z979 87),(R (R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1888,(R (R (zp false [9,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1888,Z1888⟩,⟨Z2647,(R (R (zp false [6,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z2647,Z2647⟩,⟨Z3764,(R (R (zp false [33,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z156,(R (R (zp true [28,61] [32] 0 0 (by decide)) u62 62) u126 126),Z156,Z156⟩,⟨(R u90 Z1287 90),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2087,(zp false [53,54] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2876,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z2876,Z2876⟩⟩,⟨⟨Z463,(zp true [11,28,47] [] 0 0 (by decide)),Z463,Z463⟩,⟨(R u85 Z1509 85),(zp true [31,37,59] [] 0 0 (by decide)),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [3,30,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk45.2.2.2.2.2.2,(zp false [18,33,39] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [14,26,62] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1755,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1755,Z1755⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3561,(R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u128 128),Z3561,Z3561⟩⟩,⟨⟨Z1002,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z1002,Z1002⟩,⟨Z1959,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1959,Z1959⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,27,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3826,(R (R (zp false [53,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 62 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u22 Z1113 22),(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1993,(zp false [23,33] [46] 0 1 (by decide)),Z1993,Z1993⟩,⟨(R (R Z2784 u86 86) u126 126),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u85 bk65.2.1.2.2.2.2 85),(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u85 bk65.2.1.2.2.2.2 85),(R u85 bk65.2.1.2.2.2.2 85)⟩,⟨Z1362,(zp true [28,35,37] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2204,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,⟨(R (R Z2971 u26 26) u62 62),(zp false [17,23,53] [] 0 0 (by decide)),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,37,47] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u87 Z1603 87),(zp true [31,59,62] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3261 u128 128),(zp false [23,27,57] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,23] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,9,23] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3641,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [14,47] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u87 (R u85 Z1188 85) 87),(zp true [26,28,38] [] 0 0 (by decide)),(R u87 (R u85 Z1188 85) 87),(R u87 (R u85 Z1188 85) 87)⟩,⟨Z2047,(zp false [27,30] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2821,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z342 87),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1418,(zp true [28,38,55] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [17,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1621,(zp true [35,47,59] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [5,17,39] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3399,(zp false [23,33,51] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨(R u78 Z819 78),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1867,(zp false [5,57] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [6,24,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3715,(R (R (zp false [30,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [26,55] [32] 0 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u8 Z1220 8),(zp true [26,35,59] [] 0 0 (by decide)),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2065 8),(R (R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2852,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(zp true [11,26,38] [] 0 0 (by decide)),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1449,(zp true [28,59,62] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3078 u64 64),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z616,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z616,Z616⟩,⟨(R (R Z1673 u94 94) u128 128),(zp true [37,55,62] [] 0 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(zp false [5,23,54] [] 0 0 (by decide)),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3488,(R (R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z990,(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),Z990,Z990⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2659,(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2659,Z2659⟩,⟨Z3773,(R (R (zp false [39,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z161,(zp true [31,37] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R u90 Z1335 90),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2098 u72 72),(R (R (zp false [53,63] [46] 0 1 (by decide)) u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2885,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z2885,Z2885⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [11,28,62] [] 0 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(zp true [31,38,47] [] 0 0 (by decide)),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨Z2294,(zp false [3,39,54] [] 0 0 (by decide)),Z2294,Z2294⟩,⟨bk109.2.2.2.2.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z699 78),(zp true [14,28,59] [] 0 0 (by decide)),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1770,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1770,Z1770⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3581,(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨Z1006,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1006,Z1006⟩,⟨Z1969,(zp false [17,51] [46] 0 1 (by decide)),Z1969,Z1969⟩,⟨(R u113 (R u85 Z2714 85) 113),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,(zb 57 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 62 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u87 (R u85 Z1176 85) 87),(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),(R u87 (R u85 Z1176 85) 87),(R u87 (R u85 Z1176 85) 87)⟩,⟨Z2006,(zp false [23,53] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2795,(R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z251 8),(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1384,(zp true [28,35,55] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [3,9,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u90 Z2982 90),(zp false [17,27,30] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,37,62] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u87 Z1607 87),(zp true [35,37,55] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3319,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z758,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z758,Z758⟩,⟨Z1837,(zp false [5,17] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3654,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u87 Z1193 87),(zp true [26,28,59] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2051,(R (R (zp false [27,63] [40] 1 0 (by decide)) u64 64) u128 128),Z2051,Z2051⟩,⟨(R u87 Z2829 87),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u87 Z346 87),(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1422,(zp true [28,41,47] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,18,27] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z591 u16 16),(zp true [11,55,62] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1630,(zp true [35,55,62] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3432,(zp false [23,39,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1879,(zp false [6,23] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,27,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3735,(zp false [30,51,57] [] 0 0 (by decide)),Z3735,Z3735⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1254,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1254,Z1254⟩,⟨(R u8 Z2069 8),(zp false [30,53] [46] 0 1 (by decide)),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2864 u64 64),(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(zp true [11,26,59] [] 0 0 (by decide)),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1458,(zp true [31,35,41] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3098,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [14,26,28] [] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [38,41,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2483,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u128 128),Z2483,Z2483⟩,⟨Z3500,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩,⟨⟨Z994,(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z994,Z994⟩,⟨bk109.1.1.2.1.2,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2666,(zp false [9,18,51] [] 0 0 (by decide)),Z2666,Z2666⟩,⟨Z3810,(zp false [39,54,57] [] 0 0 (by decide)),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1342 90),(zp true [26,55,62] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,5,9] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2890 u128 128),(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [11,31,47] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1576,(zp true [31,38,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [3,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R Z3153 u126 126),(zp false [18,51,53] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u78 Z712 78),(zp true [14,31,37] [] 0 0 (by decide)),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1778,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1778,Z1778⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [5,30,53] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3614,(zp false [27,51,57] [] 0 0 (by decide)),Z3614,Z3614⟩⟩,⟨⟨Z1014,(R (R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1014,Z1014⟩,⟨Z1979,(R (R (zp false [17,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1979,Z1979⟩,⟨(R u113 (R u85 Z2725 85) 113),(zp false [9,30,51] [] 0 0 (by decide)),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,(zb 59 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [11,37] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u87 Z1180 87),(R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,(zp false [23,57] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2810 u23 23),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1395,(zp true [28,37,38] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u90 Z2992 90),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,38,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1611,(zp true [35,38,55] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3327,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z775,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z775,Z775⟩,⟨Z1850,(zp false [5,24] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.1.2.1.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3677,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z87,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),Z87,Z87⟩,⟨(R u22 Z1212 22),(zp true [26,31,37] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u8 Z2056 8),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2834,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u8 Z357 8),(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1432,(zp true [28,47,55] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [3,18,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [17,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z605,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z605,Z605⟩,⟨(R (R Z1649 u16 16) u64 64),(zp true [37,38,47] [] 0 0 (by decide)),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3437,(zp false [23,51,54] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨(R u90 Z929 90),(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1884,(R (R (zp false [6,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1884,Z1884⟩,⟨Z2628,(R (R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2628,Z2628⟩,⟨Z3760,(R (R (zp false [33,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z139,(zp true [28,41] [32] 0 1 (by decide)),Z139,Z139⟩,⟨(R u90 Z1281 90),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2080,(R (R (zp false [39,63] [46] 0 1 (by decide)) u64 64) u128 128),Z2080,Z2080⟩,⟨Z2869,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z2869,Z2869⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,28,35] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1489,(zp true [31,35,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3102,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [14,26,47] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [38,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.1.2.1,(zp false [5,27,51] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3553,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3553,Z3553⟩⟩,⟨⟨Z998,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z998,Z998⟩,⟨Z1943,(zp false [17,18] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨(R Z2677 u84 84),(zp false [9,23,53] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3820,(R (R (zp false [51,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(zp true [35,55] [32] 0 1 (by decide)),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1349 90),(zp true [28,31,35] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,5,24] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,18,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z500,(zp true [11,35,38] [] 0 0 (by decide)),Z500,Z500⟩,⟨Z1584,(zp true [31,41,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3234 u64 64),(zp false [23,24,53] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(zp true [14,31,59] [] 0 0 (by decide)),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1782,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1782,Z1782⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,39,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3618,(R (R (zp false [27,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z3618,Z3618⟩⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u86 86),(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),(R (R u85 (R Z1093 u81 81) 85) u86 86),(R (R u85 (R Z1093 u81 81) 85) u86 86)⟩,⟨Z1985,(zp false [18,53] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨(R u22 Z2738 22),(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u22 Z2738 22),(R u22 Z2738 22)⟩,(zb 59 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
