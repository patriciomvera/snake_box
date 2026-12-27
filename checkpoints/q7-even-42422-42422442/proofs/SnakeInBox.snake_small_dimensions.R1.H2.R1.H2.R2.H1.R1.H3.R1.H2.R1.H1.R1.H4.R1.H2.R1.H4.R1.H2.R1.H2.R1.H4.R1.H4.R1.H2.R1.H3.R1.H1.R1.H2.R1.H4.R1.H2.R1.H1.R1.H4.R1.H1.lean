import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s28560 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539287) (lf 286739) (lf 286739)) (node (lf 97318121808009) (lf 819741997224280094) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893165191) (lf 116010825220108) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803241) (lf 1062963868517138444) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885787659) (lf 878307490654584856) (lf 2885787659) (lf 2885787659)) (node (lf 401449) (lf 819747499480105000) (lf 401449) (lf 401449)) (node (lf 62128917192783) (lf 1062972119015325738) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363537) (lf 765703206855852070) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84022336846697872777953286) (lf 878307492936286266) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524816023607) (lf 136347764326446) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967257) (lf 765699906710355976) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164312) (lf 8707800041680603316260) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191210140077751713934) (lf 6715371531134182948888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 8855365002464456196160) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 93469226123276) (lf 1876131) (lf 1876131)) (node (lf 3277079) (lf 1153025970023153712) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 128655344099490) (lf 7084387480700872769566) (lf 128655344099490) (lf 128655344099490)) (node (lf 119311039013061) (lf 1004396184921784334) (lf 119311039013061) (lf 119311039013061)) (node (lf 16846282987) (lf 1071944681774759950) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863667727) (lf 864780749256523806) (lf 43433863667727) (lf 43433863667727)) (node (lf 11289920815357227327522) (lf 954855488301465640) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132506252353737) (lf 116010422599730) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107209818288) (lf 882802294725836848) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10330573028832560988180) (lf 1008911880586788928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719513) (lf 900819989354315830) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 765686707470549000) (lf 761931) (lf 761931)) (node (lf 9445854496202495295672) (lf 792726996932493354) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1351843) (lf 6863008534118911098904) (lf 1351843) (lf 1351843)) (node (lf 864796144299327646) (lf 8265096218100487585864) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7852630117) (lf 1044925280483049484) (lf 7852630117) (lf 7852630117)) (node (lf 3260711) (lf 8707718984583891894322) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 10134560903) (lf 10134560903)) (node (lf 7315267621) (lf 8855337962174994251806) (lf 7315267621) (lf 7315267621)) (node (lf 1663115) (lf 17181696160) (lf 1663115) (lf 1663115)) (node (lf 62129856700463) (lf 1153018271159943182) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5435924489) (lf 92367298560035) (lf 5435924489) (lf 5435924489)) (node (lf 16443023509) (lf 927843783054671918) (lf 16443023509) (lf 16443023509)) (node (lf 1098997070630109332) (lf 130856849883196) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727329415253) (lf 17181179964) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269787) (lf 109962102538312) (lf 1269787) (lf 1269787)) (node (lf 34638710399019) (lf 8265006138411358617658) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 1153022668803866632) (lf 1663131) (lf 1663131)) (node (lf 14020088513050138345532) (lf 1044928579018129450) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005875314855) (lf 7379562404179991855128) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197744817) (lf 8855446078252865290324) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927751) (lf 1071950177184858124) (lf 7449927751) (lf 7449927751)) (node (lf 3277113) (lf 1062963868517138492) (lf 3277113) (lf 3277113)))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585067) (lf 819747494782418984) (lf 61027123585067) (lf 61027123585067)) (node (lf 12322920481182758551566) (lf 1062965521677123622) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129856946225) (lf 1153051256509267982) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1243039678253408274) (lf 136352529055790) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 105015777091735) (lf 1117002666804314158) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728711) (lf 140753864745076) (lf 1728711) (lf 1728711)) (node (lf 8121147495) (lf 765702100633337892) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261716) (lf 1117015865977405536) (lf 1261716) (lf 1261716)) (node (lf 1126002723126591642) (lf 9150539925943575281722) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709622460577) (lf 1153051256106614792) (lf 123709622460577) (lf 123709622460577)) (node (lf 1157561459784024256) (lf 1153055656434892842) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 57727112241161) (lf 8855392002071987912728) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 1004403881100640264) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 101159096745996) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162439) (lf 1153051259730493502) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 927828389891784734) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 116011227922444) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052579048063144) (lf 1071986461069115404) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624270987) (lf 954870333587488792) (lf 13624270987) (lf 13624270987)) (node (lf 4362477609) (lf 8264979106917989695528) (lf 4362477609) (lf 4362477609)) (node (lf 6510223433) (lf 950357389721616432) (lf 6510223433) (lf 6510223433)) (node (lf 132507057856721) (lf 1071947981517602854) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671546515) (lf 954870335869190202) (lf 10671546515) (lf 10671546515)) (node (lf 35737953443865) (lf 8855274924974350483510) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901657) (lf 936836692550746120) (lf 8120901657) (lf 8120901657)) (node (lf 141303956300009) (lf 8781713118765142343716) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 106113677910169) (lf 9150341748868272947224) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341807) (lf 8855392024062220468288) (lf 4228341807) (lf 4228341807)) (node (lf 1892515) (lf 104464342564876) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 1153029268558086192) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 3288686629) (lf 8855274911780210950174) (lf 3288686629) (lf 3288686629)) (node (lf 128107668971721) (lf 122605076447246) (lf 128107668971721) (lf 128107668971721)) (node (lf 15772246187) (lf 747675607495917582) (lf 15772246187) (lf 15772246187))) (node (node (lf 927828394254614662) (lf 954870333990141982) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12282388627) (lf 1116985074887098408) (lf 12282388627) (lf 12282388627)) (node (lf 1745107) (lf 122607895019576) (lf 1745107) (lf 1745107)) (node (lf 7986896947) (lf 1071953479075741744) (lf 7986896947) (lf 7986896947))) (node (node (lf 88520954929289) (lf 1080969471201927232) (lf 88520954929289) (lf 88520954929289)) (node (lf 136901614297241) (lf 8265096208204882935862) (lf 136901614297241) (lf 136901614297241)) (node (lf 1007699) (lf 8560054936911655288840) (lf 1007699) (lf 1007699)) (node (lf 8389615675) (lf 8560081977201117233194) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 7822239225953552613400) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9150593976835685220424) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 91263491948556) (lf 15638241477) (lf 15638241477)) (node (lf 3244331) (lf 1062950674377441336) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 4093943821) (lf 9150512888952648220702) (lf 4093943821) (lf 4093943821)) (node (lf 15906463941) (lf 1004399484933111844) (lf 15906463941) (lf 15906463941)) (node (lf 110620845065368920025317422) (lf 1044913185855340558) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1225023082331226120) (lf 102258474074147) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 134152365310100) (lf 1116994970222805038) (lf 134152365310100) (lf 134152365310100)) (node (lf 729111) (lf 1062972120357503038) (lf 729111) (lf 729111)) (node (lf 68727329300565) (lf 1071964474192019524) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1302683) (lf 1080977173353726030) (lf 1302683) (lf 1302683)) (node (lf 94905178124558541550665770) (lf 7600959380553625829434) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389402717) (lf 1062924286098374664) (lf 8389402717) (lf 8389402717)) (node (lf 210014909087806) (lf 140748897353770) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 1035927981128999074) (lf 9150449835259330035736) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 141300197695649) (lf 1080980467123880020) (lf 141300197695649) (lf 141300197695649)) (node (lf 16577798375) (lf 828759092217905164) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 1071984262045827132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111943) (lf 3441023) (lf 110512261111943) (lf 110512261111943)) (node (lf 61027123585039) (lf 927833887449923624) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912858267791) (lf 1004399485335765034) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695761) (lf 1062937482922655764) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268876933) (lf 878307492667850806) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322675) (lf 1080977167783411758) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023647) (lf 792708304429219848) (lf 2023647) (lf 2023647)) (node (lf 974903) (lf 6789194542823244169252) (lf 974903) (lf 974903))) (node (node (lf 1288046537603203086) (lf 136352529088632) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 8389140541) (lf 1008908579434659898) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564909216) (lf 765690004797243404) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293443) (lf 8560118009296671146032) (lf 3293443) (lf 3293443))) (node (node (lf 31339370061833) (lf 9150593950447406153752) (lf 31339370061833) (lf 31339370061833)) (node (lf 14295834821) (lf 140752454746120) (lf 14295834821) (lf 14295834821)) (node (lf 108807751488355205353373736) (lf 107756703416332) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457353) (lf 8707908145663846449220) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123428) (lf 86869740470302) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877828) (lf 129756532932620) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052578913616040) (lf 6272559595874242691086) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1171471) (lf 83571205496856) (lf 1171471) (lf 1171471)) (node (lf 12886352040) (lf 9150449844055423057960) (lf 12886352040) (lf 12886352040)) (node (lf 15101206735) (lf 950373882396278832) (lf 15101206735) (lf 15101206735)) (node (lf 132507057660081) (lf 855777398426681386) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282159239) (lf 102265521143866) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617518104) (lf 7822284278442500816950) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14564368537) (lf 738665109706276872) (lf 14564368537) (lf 14564368537)) (node (lf 141303956185273) (lf 8560081975002093977638) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15100813465) (lf 864774695634190360) (lf 15100813465) (lf 15100813465)) (node (lf 4228309023) (lf 9150666030031676768320) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 129753110380556) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 8707908134668730171440) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (node (lf 4093992997) (lf 7600923336363444011038) (lf 4093992997) (lf 4093992997)) (node (lf 8560226109437932765320) (lf 140752454795278) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389501029) (lf 765690006005432334) (lf 8389501029) (lf 8389501029))) (node (node (lf 927828394254614662) (lf 1116999920575774750) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929061901273685835922) (lf 927841584031383598) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 140752455139384) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 101165807665208) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094446217) (lf 927851479636181027) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 9150593966940080570422) (lf 12416524441) (lf 12416524441)) (node (lf 1007643) (lf 792708305234821128) (lf 1007643) (lf 1007643)) (node (lf 16846315707) (lf 1153018273038991402) (lf 16846315707) (lf 16846315707))) (node (node (lf 1026913085091496068) (lf 7084387477402337886232) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187619047702584) (lf 1117002667073142856) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 801734195516096524) (lf 15906676901) (lf 15906676901)) (node (lf 3162419) (lf 1153049060304551992) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 11068532865973654683660) (lf 9150539910550412492830) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 15839396042) (lf 1044957720103157796) (lf 15839396042) (lf 15839396042)) (node (lf 131957436268774) (lf 140747018305550) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10134659219) (lf 105564055535662) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 1008911876090232878) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 1062972121565462608) (lf 581655) (lf 581655)) (node (lf 16712114419) (lf 140751448309840) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671579283) (lf 1008922877850550356) (lf 10671579283) (lf 10671579283)) (node (lf 105015911211163) (lf 9150485882748046737466) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826975) (lf 8560145008904202862600) (lf 1826975) (lf 1826975)) (node (lf 141303956250817) (lf 8560172049193664806954) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1384489) (lf 8855337958876459368472) (lf 1384489) (lf 1384489)) (node (lf 1153027620231119008) (lf 1117015861212676192) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 936845484885409804) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 140753326932028) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110512261243017) (lf 878288798956634136) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362477615) (lf 92367298609192) (lf 4362477615) (lf 4362477615)) (node (lf 8191291231262545068174) (lf 116009885728810) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488242360368) (lf 1062930883168141332) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14295441557) (lf 1008913531129298998) (lf 14295441557) (lf 14295441557)) (node (lf 7010591510958326464662) (lf 1080980466318344238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023575) (lf 140746615259144) (lf 2023575) (lf 2023575)) (node (lf 16577880247) (lf 8707655926492527198244) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551816850382935736334) (lf 7084261376612771282968) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 35738356244527) (lf 7600959383852160712768) (lf 35738356244527) (lf 35738356244527)) (node (lf 942181) (lf 1062927584632881164) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 882802288551755824) (lf 3178761) (lf 3178761))) (node (node (lf 97318121824421) (lf 1116976278794076184) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 122606552645644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 130849266171916) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457359) (lf 1153051262549065832) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 7822239229252087496734) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 17181597708) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960235) (lf 828750301896310798) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301854223) (lf 107212987285534) (lf 5301854223) (lf 5301854223)) (node (lf 131954281685160) (lf 9150485872852442087464) (lf 131954281685160) (lf 131954281685160)) (node (lf 132506252353743) (lf 1062972119417978928) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419117745) (lf 1062942981286101034) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 31337759301641) (lf 900827140743299136) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639145) (lf 7600959378354602573878) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 6789149491433807593480) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360888) (lf 1153025969352065062) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 303139) (lf 1008889885857529880) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 8265069196502723313736) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315726437) (lf 792723697592205324) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 1153052358302613552) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 7315365931) (lf 864777998195752990) (lf 7315365931) (lf 7315365931)) (node (lf 1663051) (lf 116010826072120) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 7674638246268285353998) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3288457225) (lf 900812289282998307) (lf 3288457225) (lf 3288457225)) (node (lf 16443138213) (lf 1116992771199516718) (lf 16443138213) (lf 16443138213)) (node (lf 102762974708232082422267924) (lf 127558314950716) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9224480056519836713138) (lf 107762877497404) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7969822190145161576596) (lf 1008916280780783688) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136902151184537) (lf 1116992771468492854) (lf 136902151184537) (lf 136902151184537)) (node (lf 1728715) (lf 8707655911099364409352) (lf 1728715) (lf 1728715)) (node (lf 68727329235005) (lf 1153022671085568042) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88859811084653856798556166) (lf 8264979098121896673304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691389105) (lf 1008919574550937678) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 882798990016725004) (lf 1892455) (lf 1892455)) (node (lf 3326259) (lf 936856480001851452) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1677795333) (lf 3391869) (lf 1677795333) (lf 1677795333)) (node (lf 61026184060943) (lf 1008893186271871006) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197556295) (lf 140751649669156) (lf 61028197556295) (lf 61028197556295)) (node (lf 131407344877774) (lf 1153035863346249742) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1220629) (lf 113262784528430) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 927851479636181038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827033) (lf 1099008065611399276) (lf 1827033) (lf 1827033)) (node (lf 1117027414004498644) (lf 140753327358060) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12550627467) (lf 116559172304980) (lf 12550627467) (lf 12550627467)) (node (lf 855786745484361882) (lf 8855364999165921312826) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556802136) (lf 8781587002582412951560) (lf 193520556802136) (lf 193520556802136)) (node (lf 141303889133760) (lf 1153035865225297962) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 26940786663433) (lf 8855364980474223640600) (lf 26940786663433) (lf 26940786663433)) (node (lf 614467) (lf 1004380791356112904) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 1098975073886666764) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178821) (lf 8560172060188781084734) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7379454317793297612932) (lf 837753097467224088) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362477615) (lf 7822239234749645635624) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 1004417077522071594) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 90170691387428) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080579607) (lf 1080971125167358006) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651826838) (lf 1117015860944044078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 639585917903945736) (lf 5973385289) (lf 5973385289)) (node (lf 66528440393785) (lf 936838887815741476) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 105014031999119) (lf 8855148807692109463576) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356211743) (lf 9150485886046581620800) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 792714901499052044) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 1071953475719888944) (lf 3522833) (lf 3522833))) (node (node (lf 101716705222823) (lf 7379454321087469649950) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893181639) (lf 122606955347980) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388489) (lf 140750239547404) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490133) (lf 1153055660864077932) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 837756396002197534) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503777927) (lf 122607894986764) (lf 15503777927) (lf 15503777927)) (node (lf 132506789159081) (lf 140751447654412) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2885804043) (lf 900827138058944536) (lf 2885804043) (lf 2885804043)) (node (lf 532529) (lf 7084387486198430908456) (lf 532529) (lf 532529)) (node (lf 6510223439) (lf 1071979318270083114) (lf 6510223439) (lf 6510223439)) (node (lf 141303419363505) (lf 792724804620124198) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671562903) (lf 900827140340645946) (lf 10671562903) (lf 10671562903)) (node (lf 31339772715033) (lf 7084387493895012302902) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288921) (lf 792721504474628104) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543863466033208) (lf 1153035864822644772) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805829785) (lf 7084306412609045069848) (lf 10805829785) (lf 10805829785)) (node (lf 34638576148511) (lf 9150512907644345892928) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925351) (lf 96767761055756) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 7674728336952530599984) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 128654337392778) (lf 7379535385880762466334) (lf 128654337392778) (lf 128654337392778)) (node (lf 128107132035269) (lf 950356287928270862) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 140748226936846) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955787) (lf 878307491057238046) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289920813158002606098) (lf 9150593959243499175976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1080987069898670280) (lf 1062965522482430002) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9445818464106941382832) (lf 936845490254381104) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10330573028832560988168) (lf 1008913531800387648) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 136902151184567) (lf 7822347328837284118582) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007709) (lf 7010528434717234380808) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 7010555475006696325162) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 7084369463003828371480) (lf 1368227) (lf 1368227)) (node (lf 105565935583390) (lf 8855392028460266979400) (lf 105565935583390) (lf 105565935583390)) (node (lf 7315693637) (lf 1062939679260966924) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 1153025970157371442) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 11208302727) (lf 11208302727)) (node (lf 4094042125) (lf 9150485867354883948574) (lf 4094042125) (lf 4094042125)) (node (lf 15772278987) (lf 950352990869733412) (lf 15772278987) (lf 15772278987)) (node (lf 7449960495) (lf 8781451897892126474254) (lf 7449960495) (lf 7449960495))) (node (node (lf 5436219405) (lf 92367298781224) (lf 5436219405) (lf 5436219405)) (node (lf 101167016476820) (lf 954865381221548078) (lf 101167016476820) (lf 101167016476820)) (node (lf 1098995421161226388) (lf 134154579509308) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867109) (lf 1062953976402378814) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2080595987) (lf 109964250021960) (lf 2080595987) (lf 2080595987)) (node (lf 33539064487979) (lf 8855301948771138011194) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056347) (lf 882780298319200264) (lf 2056347) (lf 2056347)) (node (lf 14020088509751603462204) (lf 1062942977796046890) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 127004935774343) (lf 7600923333064909127704) (lf 127004935774343) (lf 127004935774343)) (node (lf 141300197744801) (lf 9150593983432754987092) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449927719) (lf 1098971775351734284) (lf 7449927719) (lf 7449927719)) (node (lf 3359035) (lf 1071971067906097212) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049810447) (lf 837761893560336424) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920481182758518798) (lf 1071979318001647654) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856913489) (lf 9003083042754686468110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243039678052057092) (lf 10939760686) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802505339063) (lf 109959484866606) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023635) (lf 639585914816921608) (lf 2023635) (lf 2023635)) (node (lf 8121147447) (lf 7674611236765148987428) (lf 8121147447) (lf 8121147447))) (node (node (lf 1310868) (lf 123158389555296) (lf 1310868) (lf 1310868)) (node (lf 4362575931) (lf 954865383906115642) (lf 4362575931) (lf 4362575931)) (node (lf 141302345375905) (lf 1153052355618258952) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195139) (lf 801737494722134064) (lf 3195139) (lf 3195139))) (node (node (lf 31338833158153) (lf 9150539907251877609496) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042021381) (lf 122604673794056) (lf 55531042021381) (lf 55531042021381)) (node (lf 108807456308923179341512744) (lf 1062950674377408524) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293511) (lf 1153052359242137662) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 101716705222793) (lf 1008893184392413214) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 122608297689100) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855486620552901755048) (lf 1099008059235991564) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 1008913529116033048) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 9150422822457658785832) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 950360688256548912) (lf 7583965257) (lf 7583965257)) (node (lf 132507057856689) (lf 792727003643379754) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282159251) (lf 1008913531397734458) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023593) (lf 9150422830154240180278) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272277) (lf 1062937482117349384) (lf 15101272277) (lf 15101272277)) (node (lf 141303956283625) (lf 1153051257985663012) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 123705863954585) (lf 756688308603781144) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 954868682440998976) (lf 4228341791) (lf 4228341791)) (node (lf 1990891) (lf 107762877497356) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 8560226095687728234544) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 4094042155) (lf 9150422816960100646942) (lf 4094042155) (lf 4094042155)) (node (lf 128107132035209) (lf 1004407180038225934) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 7010510423617259749390) (lf 1941613) (lf 1941613))) (node (node (lf 113259295359110) (lf 1008913529518686238) (lf 113259295359110) (lf 113259295359110)) (node (lf 16308953267) (lf 837769590141796398) (lf 16308953267) (lf 16308953267)) (node (lf 1728707) (lf 1044957721445335096) (lf 1728707) (lf 1728707)) (node (lf 8255332403) (lf 140749300826160) (lf 8255332403) (lf 8255332403))) (node (node (lf 88520954912905) (lf 1080971125838446656) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526441) (lf 8855392018564662329398) (lf 12953526441) (lf 12953526441)) (node (lf 679963) (lf 8781415865796572561416) (lf 679963) (lf 679963)) (node (lf 1007731) (lf 8707655929791062081578) (lf 1007731) (lf 1007731))) (node (node (lf 10773348921001831055364) (lf 8855256894083166552088) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356260921) (lf 1008916276016054344) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241445) (lf 1062940778772611084) (lf 15638241445) (lf 15638241445)) (node (lf 3375405) (lf 140749836877880) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 7315365925) (lf 927828392979054622) (lf 7315365925) (lf 7315365925)) (node (lf 15906513093) (lf 1004403882979688484) (lf 15906513093) (lf 15906513093)) (node (lf 132507192090831) (lf 1062927584633257998) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225023082331209736) (lf 102265520603182) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134152767963284) (lf 102262903357486) (lf 134152767963284) (lf 134152767963284)) (node (lf 680007) (lf 1071979319612260414) (lf 680007) (lf 680007)) (node (lf 13724936103172250681444) (lf 140750643003460) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1269907) (lf 1117005970372755534) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550600218) (lf 7822320309438543102010) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369941) (lf 140746615652360) (lf 8389369941) (lf 8389369941)) (node (lf 210014640652350) (lf 8707718980185845383210) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1035920284480454790) (lf 7600959361861928157208) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 141300197630113) (lf 1117009264142909524) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638257863) (lf 96761050169356) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 140753058463804) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001325701) (lf 3473791) (lf 92919001325701) (lf 92919001325701)) (node (lf 91276186993368266130636814) (lf 954855485616799784) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131405666967695) (lf 950357389318963242) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695729) (lf 6494019607249497178132) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253525) (lf 900827140072210486) (lf 1253525) (lf 1253525)) (node (lf 135801968418983) (lf 1117005965339246638) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826967) (lf 74770817318920) (lf 1826967) (lf 1826967)) (node (lf 16712130803) (lf 792723698397610020) (lf 16712130803) (lf 16712130803))) (node (node (lf 1288063580369010710) (lf 6198817661073102192664) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1423205656265465914) (lf 9150666026733141884986) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1153045214564843680) (lf 792711602964119564) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3318163) (lf 8707691961886615994416) (lf 3318163) (lf 3318163))) (node (node (lf 57728186064937) (lf 1008889887736987672) (lf 57728186064937) (lf 57728186064937)) (node (lf 15369576645) (lf 122605076070412) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803303) (lf 114354578489356) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244363) (lf 9003074065242245660740) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 6863008537417445982238) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135164195684672269221896) (lf 129757338238988) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 738678309348737038) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080497675) (lf 83571205759000) (lf 2080497675) (lf 2080497675)) (node (lf 131954281685160) (lf 864783495753891880) (lf 131954281685160) (lf 131954281685160)) (node (lf 16174948559) (lf 1004417077924724784) (lf 16174948559) (lf 16174948559)) (node (lf 141303419314385) (lf 882798996190953514) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6715326495144419672198) (lf 107214866972730) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511308769138242404392) (lf 8855301946572114755638) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101272265) (lf 7674584199774221926408) (lf 15101272265) (lf 15101272265)) (node (lf 141303956054201) (lf 8560118003799113007142) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15101075617) (lf 900803493190025240) (lf 15101075617) (lf 15101075617)) (node (lf 4228243487) (lf 1080969472007602240) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 130852622024716) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 1153049059767681072) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 2885984269) (lf 7822284265248361283614) (lf 2885984269) (lf 2885984269)) (node (lf 8560262138234951729288) (lf 950352989795991572) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429788193594314408036) (lf 7010528438015769264142) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1006739465) (lf 89620801880094) (lf 1006739465) (lf 1006739465)) (node (lf 12416606373) (lf 954863182198259758) (lf 12416606373) (lf 12416606373)) (node (lf 102762974726248130400632900) (lf 116011227922492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846348531) (lf 855785095008075832) (lf 16846348531) (lf 16846348531))) (node (node (lf 101715631349897) (lf 954873077803057187) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622825) (lf 1008906380411404342) (lf 16711622825) (lf 16711622825)) (node (lf 12765696388744587329562) (lf 7231916385199915925512) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 16846250171) (lf 8560090984400371990570) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368103) (lf 7379535382582227583000) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 8855392031758801862734) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 828755793682972684) (lf 16443547845) (lf 16443547845)) (node (lf 3195187) (lf 1153051259327840312) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1677795335) (lf 3187075) (lf 1677795335) (lf 1677795335)) (node (lf 34637904994343) (lf 954849990743326750) (lf 34637904994343) (lf 34637904994343)) (node (lf 15839346884) (lf 1062965521542905892) (lf 15839346884) (lf 15839346884)) (node (lf 1080995317913796814) (lf 8781505941087655018510) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013707411) (lf 107215269134382) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 1080969471201902638) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 140752455336016) (lf 974871) (lf 974871)) (node (lf 16443662549) (lf 1062977066146562152) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579275) (lf 1080980471888609364) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610987) (lf 900822188377571386) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843297) (lf 8781505937789120135176) (lf 1843297) (lf 1843297)) (node (lf 141303956119745) (lf 1153029268155433002) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 31338833174565) (lf 9150485864056349065240) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027619828400288) (lf 1117024657305698416) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15503777959) (lf 1044931877552914444) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 140753461166140) (lf 3506497) (lf 3506497)))) (node (node (node (lf 756688309476966532) (lf 89620398587928) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 401455) (lf 6863008542915004121128) (lf 401455) (lf 401455)) (node (lf 8781650092566125297806) (lf 122606955495466) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312604388730732592) (lf 140747420958740) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220741) (lf 1080963973643681827) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651925158) (lf 1117009263874179118) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002143725928598) (lf 720654014831771656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577781943) (lf 1153018272636338212) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521357615247) (lf 7379409281792660979736) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356244511) (lf 7822320312737077985344) (lf 35738356244511) (lf 35738356244511)) (node (lf 942183) (lf 1071934784021839884) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 936845484885508144) (lf 3211529) (lf 3211529))) (node (node (lf 101716168335525) (lf 756691601904173086) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 116009617113100) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 134148203708428) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539279) (lf 9003083092232709718120) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 8855256897381701435422) (lf 3959808043) (lf 3959808043)) (node (lf 110514274869385) (lf 17181696012) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 87970460172302) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301985295) (lf 819744752982736926) (lf 5301985295) (lf 5301985295)) (node (lf 131954281685160) (lf 8855364989270316662824) (lf 131954281685160) (lf 131954281685160)) (node (lf 15101206729) (lf 1098994319367241776) (lf 15101206729) (lf 15101206729)) (node (lf 9445818464107210014928) (lf 1071950180540858410) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31337759285257) (lf 927847087293972544) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 8265042165009354391606) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 8560036922513145774088) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812229816) (lf 1153051258119880742) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 319523) (lf 1080947480969199640) (lf 319523) (lf 319523)) (node (lf 105015911309471) (lf 8855365006862502707272) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852597349) (lf 828752495148040204) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 1153055656837546032) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3391859) (lf 2617368583) (lf 2617368583)) (node (lf 7315218445) (lf 7600959365160463040542) (lf 7315218445) (lf 7315218445)) (node (lf 12175328513094792527882) (lf 14966587452) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 8560081961807954444302) (lf 1957999) (lf 1957999))) (node (node (lf 5435940873) (lf 900827139132686376) (lf 5435940873) (lf 5435940873)) (node (lf 16443138197) (lf 100063880069166) (lf 16443138197) (lf 16443138197)) (node (lf 134704470204565) (lf 129749620514876) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 114359947362364) (lf 2007157) (lf 2007157))) (node (node (lf 7969822186296669536392) (lf 1080973874818842696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9150449853405433495704) (lf 7379562422871689527354) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 2056403) (lf 1153018270757289992) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347548) (lf 855777391849996330) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88859811120682653817520134) (lf 8855274908481676066840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691389089) (lf 9150666037728258162766) (lf 106115691389089) (lf 106115691389089)) (node (lf 7449944167) (lf 936842186350477324) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 1044942872669356092) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2751668233) (lf 3416479) (lf 2751668233) (lf 2751668233)) (node (lf 34637770743847) (lf 9150666011339979096094) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028197556239) (lf 140752454975524) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 8707908115977032499214) (lf 1974385) (lf 1974385))) (node (node (lf 46730922074131) (lf 116561319460910) (lf 46730922074131) (lf 46730922074131)) (node (lf 93696104703966975552176150) (lf 954873077803057198) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777863) (lf 140753327775852) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 1099009161700474990) (lf 2023543) (lf 2023543))) (node (node (lf 10805797013) (lf 116561319788628) (lf 10805797013) (lf 10805797013)) (node (lf 1126004372998078634) (lf 9150512904345811009594) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193520556802128) (lf 1153035862943596552) (lf 193520556802128) (lf 193520556802128)) (node (lf 141303889002688) (lf 8707908131370195288106) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 57727649128487) (lf 9150512885654113337368) (lf 57727649128487) (lf 57727649128487)) (node (lf 1614019) (lf 1004392885984198664) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 140749299908620) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195205) (lf 8560226103384309628990) (lf 3195205) (lf 3195205)))) (node (node (node (lf 900812294652502150) (lf 837759151089598488) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62126769446959) (lf 8264961092519480180776) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412361) (lf 1044951123436044330) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107185) (lf 936838893184614436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3691192343) (lf 1116999922186387510) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 123153624596526) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 7010402333927667777544) (lf 8120901717) (lf 8120901717)) (node (lf 66528440295481) (lf 1044925280483246116) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8191075032088930599054) (lf 9150296712871999160344) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592311) (lf 900825486912454720) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 81367887151116) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 1098975073886765104) (lf 3178773) (lf 3178773))) (node (node (lf 97318121824393) (lf 8855193846986918133790) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503794375) (lf 116010288283660) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899561) (lf 936856480001851404) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359063) (lf 1153055660998295662) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 864777994169073694) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 14160461836) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 1062977062656868364) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10403045515) (lf 927848735823216664) (lf 10403045515) (lf 10403045515)) (node (lf 7583834161) (lf 7379535391378320605224) (lf 7583834161) (lf 7583834161)) (node (lf 7583965263) (lf 1098994318964588586) (lf 7583965263) (lf 7583965263)) (node (lf 132507191877809) (lf 91270203015206) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893319) (lf 927848738104918074) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136297) (lf 7379535399074901999670) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901705) (lf 828750301493657608) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543862660726840) (lf 8707908128071660404772) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12953329823) (lf 7822176175558769311768) (lf 12953329823) (lf 12953329823)) (node (lf 4228341815) (lf 927847084676726848) (lf 4228341815) (lf 4228341815)) (node (lf 1990887) (lf 101165807632396) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 8560172052492199690288) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 1053944578863022218) (lf 7822257243650597011486) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455598217) (lf 1004399483456716814) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 738668408241160206) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955783) (lf 900827138461597726) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289920815357025861650) (lf 1008898683830009896) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 696403) (lf 140751649783858) (lf 696403) (lf 696403)) (node (lf 9445818463007429755056) (lf 1044931881311469616) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10330573028832560971784) (lf 1080969471201902627) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107875993) (lf 8855364996966898057270) (lf 101717107875993) (lf 101717107875993)) (node (lf 761883) (lf 7231889363602151653384) (lf 761883) (lf 761883)) (node (lf 1024123) (lf 7231916403891613597738) (lf 1024123) (lf 1024123))) (node (node (lf 1400995) (lf 7379517368183718068248) (lf 1400995) (lf 1400995)) (node (lf 105565935550622) (lf 9150539933640156676168) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852564549) (lf 140748494503948) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 1153051258925187122) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 7315365937) (lf 900806795214782494) (lf 7315365937) (lf 7315365937)) (node (lf 13893197963) (lf 1004396186398179364) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 8781478919489890746382) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219401) (lf 107213659013160) (lf 5436219401) (lf 5436219401)) (node (lf 134152768077988) (lf 1008908577555300398) (lf 134152768077988) (lf 134152768077988)) (node (lf 729159) (lf 17181597756) (lf 729159) (lf 729159)) (node (lf 68727597867093) (lf 1071961175657136190) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2080595979) (lf 954876383787122766) (lf 2080595979) (lf 2080595979)) (node (lf 34638576115755) (lf 9150449853951027707962) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021966727823514) (lf 936823494652952584) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 210014909153390) (lf 1071950177185005610) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 127005875298439) (lf 7822284261949826400280) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115288670369) (lf 1008922873085821012) (lf 106115288670369) (lf 106115288670369)) (node (lf 6912794663) (lf 140748897206284) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 140751447654460) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92919001325703) (lf 3383707) (lf 92919001325703) (lf 92919001325703)) (node (lf 34637770711055) (lf 864783491727212584) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920480632667160590) (lf 1098994318696153126) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856913457) (lf 1153052356020912142) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1243039678253408260) (lf 13087244334) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 101717107859607) (lf 954876376337989678) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728663) (lf 87970057125896) (lf 1728663) (lf 1728663)) (node (lf 974963) (lf 8707628904894762926116) (lf 974963) (lf 974963))) (node (node (lf 1302559) (lf 1117024662070427760) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 8855446063959214129210) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564909264) (lf 1153055654153191432) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227907) (lf 8707664940288851722288) (lf 3227907) (lf 3227907))) (node (node (lf 57728185999397) (lf 954846692208443416) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940559313576148996) (lf 1044957718224109576) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 140749836845068) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375433) (lf 8707800059272789360708) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 128105521225897) (lf 1080950779504082974) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259970569) (lf 127557509644300) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150634525732254580904) (lf 140753326931980) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624500363) (lf 1080971123154092056) (lf 13624500363) (lf 13624500363)) (node (lf 7583834161) (lf 837761897989619752) (lf 7583834161) (lf 7583834161)) (node (lf 7584096337) (lf 116010288382000) (lf 7584096337) (lf 7584096337)) (node (lf 141303419347153) (lf 828755800662409258) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671546503) (lf 1080971125435793466) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023577) (lf 837769594571014198) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368585) (lf 1071944681372106760) (lf 14564368585) (lf 14564368585)) (node (lf 141303956283609) (lf 6789194543922755797030) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 123708011454623) (lf 819738698689396760) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638307647519) (lf 8855446067257749012544) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925315) (lf 114359947362316) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 8707800048277673082928) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 10000343173) (lf 10000343173)) (node (lf 3288686605) (lf 837756400431480862) (lf 3288686605) (lf 3288686605)) (node (lf 8560262142083443769540) (lf 1044957718626762766) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501035) (lf 8781397854696597929998) (lf 8389501035) (lf 8389501035))) (node (node (lf 113260302033034) (lf 1080953531370700830) (lf 113260302033034) (lf 113260302033034)) (node (lf 12550824083) (lf 864791188308672558) (lf 12550824083) (lf 12550824083)) (node (lf 1990867) (lf 1062965522885083192) (lf 1990867) (lf 1990867)) (node (lf 111830139851395719213236274) (lf 936846589766008882) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 101715631349909) (lf 1116999922857476160) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526425) (lf 954863184882860086) (lf 12953526425) (lf 12953526425)) (node (lf 1007691) (lf 1153014972222357512) (lf 1007691) (lf 1007691)) (node (lf 1007723) (lf 8781442906086034505770) (lf 1007723) (lf 1007723))) (node (node (lf 11342749829) (lf 9150404799263056248856) (lf 11342749829) (lf 11342749829)) (node (lf 35738222010417) (lf 9150666034429723279432) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 140748628738060) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 1153025970560024632) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 7315169293) (lf 8265096195010743402526) (lf 7315169293) (lf 7315169293)) (node (lf 129756332376260) (lf 116009483075620) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507192058063) (lf 1071934784022216718) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 102259078152238) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 900825483422728238) (lf 1499191) (lf 1499191)) (node (lf 679959) (lf 140751649882174) (lf 679959) (lf 679959)) (node (lf 13724918087124272316500) (lf 1044949473497514064) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1269899) (lf 113260637421646) (lf 1269899) (lf 1269899)) (node (lf 105015911276715) (lf 8265042167208377647162) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843423) (lf 7231979435594699227144) (lf 1843423) (lf 1843423)) (node (lf 1720442135784570942) (lf 1153025969620500522) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 8486322021408760414342) (lf 7822320290746845429784) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 869299194036617376) (lf 9150666047623862812768) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638257831) (lf 855780690384781324) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 1071986461069115452) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187370117) (lf 3506559) (lf 110511187370117) (lf 110511187370117)) (node (lf 91277957943850287122169870) (lf 1008898681950552104) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 950360687853895722) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454063665) (lf 765693304540315668) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295441557) (lf 927848737836482614) (lf 14295441557) (lf 14295441557)) (node (lf 105015642742935) (lf 113258019799086) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023623) (lf 936823494652559368) (lf 2023623) (lf 2023623)) (node (lf 16712130791) (lf 7674638258362913259556) (lf 16712130791) (lf 16712130791))) (node (node (lf 1288063580369010702) (lf 711652307095502872) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1564735) (lf 1080966173472718906) (lf 1564735) (lf 1564735)) (node (lf 9445746397715736690848) (lf 78069352218636) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3350935) (lf 1153022671488221232) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128457) (lf 9150666008041444212760) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490495621) (lf 14966587404) (lf 13490495621) (lf 13490495621)) (node (lf 132506789404873) (lf 127550328635404) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359055) (lf 1153051260133146692) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123400) (lf 7084369466302363254814) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527523827993837576) (lf 130856849883148) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449960523) (lf 747685508603494414) (lf 7449960523) (lf 7449960523))) (node (node (lf 2080497671) (lf 107212585271320) (lf 2080497671) (lf 2080497671)) (node (lf 16107577512) (lf 7822320299542938452008) (lf 16107577512) (lf 16107577512)) (node (lf 123709085573321) (lf 1044951123838697520) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419314353) (lf 936842191719497770) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1253401) (lf 900825483422728227) (lf 1253401) (lf 1253401)) (node (lf 11511308769138242289688) (lf 9150449851752004452406) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16711950553) (lf 1153011673687425032) (lf 16711950553) (lf 16711950553)) (node (lf 136904835801273) (lf 1062940778772791334) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 123708011454617) (lf 927825091356901400) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691405495) (lf 1116998269026631744) (lf 106115691405495) (lf 106115691405495)) (node (lf 8929278100447367282850) (lf 17181179916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 9003074054247129382960) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 7315218469) (lf 8855301933377975222302) (lf 7315218469) (lf 7315218469)) (node (lf 8560262142083443769480) (lf 122606553661476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175177963) (lf 1153014972625010702) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288457229) (lf 107212987924510) (lf 3288457229) (lf 3288457229)) (node (lf 12416606357) (lf 1008906378532012078) (lf 12416606357) (lf 12416606357)) (node (lf 102762089264516544363790356) (lf 122608297689148) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 1062950677867495480) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307817394313) (lf 954873077803057219) (lf 119307817394313) (lf 119307817394313)) (node (lf 16711622809) (lf 9150666024534118629430) (lf 16711622809) (lf 16711622809)) (node (lf 2056415) (lf 7674638242969750470664) (lf 2056415) (lf 2056415)) (node (lf 138004951548090) (lf 8707664936990316838954) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 30239724216359) (lf 7600896311467144855576) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047669808) (lf 9150539936938691559502) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547813) (lf 93462515236876) (lf 16443547813) (lf 16443547813)) (node (lf 3277107) (lf 1062953972912341052) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2751537159) (lf 3219847) (lf 2751537159) (lf 2751537159)) (node (lf 26941189316623) (lf 8855446048566051340318) (lf 26941189316623) (lf 26941189316623)) (node (lf 15839396036) (lf 1062972118612672548) (lf 15839396036) (lf 15839396036)) (node (lf 131957436268750) (lf 8781587005880947834894) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 12013756563) (lf 109955994992675) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 1116998268757737518) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557378146326) (lf 1062977069569114216) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16712114405) (lf 140753058922600) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550660251) (lf 1117009266760155220) (lf 12550660251) (lf 12550660251)) (node (lf 102816351084699) (lf 7822347331036307374138) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401323098192) (lf 8707745983091911983112) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303419248833) (lf 8560226092389193351210) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 57727112241189) (lf 900803496679899160) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 116007603634184) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 1062946276330831884) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522881) (lf 140753863868476) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900803497552822404) (lf 107212584632344) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416622121) (lf 7084369471799921393704) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125265038) (lf 1004407181917274154) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107241) (lf 1153051256911921172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1745045) (lf 1080963977066709046) (lf 1745045) (lf 1745045)) (node (lf 9076653869361651925142) (lf 116556554731566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 6272532570977943535624) (lf 1777753) (lf 1777753)) (node (lf 1117028513516142774) (lf 828752495416639524) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 88521357582479) (lf 7600770210677578252312) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 8265042170506912530496) (lf 4362592315) (lf 4362592315)) (node (lf 942187) (lf 140747017928716) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 1044931877553012784) (lf 3375377) (lf 3375377))) (node (node (lf 92919941079177) (lf 6715371534432717832222) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302198343) (lf 122606686879756) (lf 5302198343) (lf 5302198343)) (node (lf 128108608430249) (lf 17180360716) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375445) (lf 1153052362060709992) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597587) (lf 3260771) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 9150404802561591132190) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107132035271) (lf 122606285078542) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 936836692953399310) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603750411) (lf 878301993499017246) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 927833890537193512) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 140751649767472) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014896) (lf 140748898172970) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10330428896601853558792) (lf 927848738507571264) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622839) (lf 8855337975369133785142) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 9002758780282980319240) (lf 16711884953) (lf 16711884953)) (node (lf 9187586568371679461560) (lf 6567833617236861780010) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 352291) (lf 1116976278525034520) (lf 352291) (lf 352291)) (node (lf 864796144299327646) (lf 9150512912042392404040) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047258181) (lf 90163980304396) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 1062947375842558002) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3506547) (lf 4765048839) (lf 4765048839)) (node (lf 4094042149) (lf 7822320294045380313118) (lf 4094042149) (lf 4094042149)) (node (lf 1695947) (lf 122608298491966) (lf 1695947) (lf 1695947)) (node (lf 7584211023) (lf 8707655914397899292686) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219407) (lf 927848736896958504) (lf 5436219407) (lf 5436219407)) (node (lf 12416491669) (lf 864793387331960878) (lf 12416491669) (lf 12416491669)) (node (lf 1098997070630109380) (lf 129756532932668) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727597867123) (lf 127554087092284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7969822190145161576584) (lf 1117002669690388552) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1531963) (lf 7600923351756606799930) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 828737102253850632) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347516) (lf 882798990016872490) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811120685952352403462) (lf 9150422813661565763608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744825) (lf 1080977168588996686) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274567) (lf 1044928579017981964) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 140750642249788) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899151881) (lf 3441021) (lf 4899151881) (lf 4899151881)) (node (lf 61026049810471) (lf 1080950780309930014) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920481182758551622) (lf 950352991003951142) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129856946281) (lf 8781695092272004923406) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46730922074117) (lf 123158389325870) (lf 46730922074117) (lf 46730922074117)) (node (lf 93696104730989123407757334) (lf 1008916274136809518) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023641) (lf 140753327874156) (lf 2023641) (lf 2023641)) (node (lf 8121147507) (lf 140753864228980) (lf 8121147507) (lf 8121147507))) (node (node (lf 10738679956) (lf 1080987066810892384) (lf 10738679956) (lf 10738679956)) (node (lf 1126004372998078618) (lf 927843786141843514) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193520556769360) (lf 8707908112678497615880) (lf 193520556769360) (lf 193520556769360)) (node (lf 141303352131776) (lf 1153049059365027882) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 31338833174537) (lf 927825094444171288) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 950352988990685192) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 97860561813516) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260741) (lf 8781587032269226901566) (lf 3260741) (lf 3260741)))) (node (node (node (lf 900812294652502148) (lf 837753098071392280) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7583703087) (lf 8855256902879259574312) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434569) (lf 1044957720505810986) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363561) (lf 1062939682751217700) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080563219) (lf 107214598537270) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558569) (lf 1117024657037197358) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385241) (lf 8781289765007005958152) (lf 5973385241) (lf 5973385241)) (node (lf 66528306077753) (lf 1062939679261163556) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8191210140627843104918) (lf 711652312329994264) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356146207) (lf 7822347334334842257472) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990885) (lf 90170691190796) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 140749300006960) (lf 3277077) (lf 3277077))) (node (node (lf 128104984289447) (lf 9150341752166807830558) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512007) (lf 122607358050316) (lf 13490512007) (lf 13490512007)) (node (lf 128108474212521) (lf 140750642249740) (lf 128108474212521) (lf 128108474212521)) (lf 3424599))))) (node (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 900806791724908574) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 14965768204) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 140753058463756) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 954852741401444376) (lf 11476787339) (lf 11476787339)) (node (lf 925745) (lf 7822257249148155150376) (lf 925745) (lf 925745)) (node (lf 62128917192777) (lf 140752455024682) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 1062940782262845478) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282175639) (lf 954865386523361338) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136281) (lf 7822257256844736544822) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973286937) (lf 87970057519112) (lf 5973286937) (lf 5973286937)) (node (lf 141303956300021) (lf 1153049058962374692) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15100813471) (lf 8264898033328603856920) (lf 15100813471) (lf 15100813471)) (node (lf 34638576082975) (lf 8265096213702441074752) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892547) (lf 10737909772) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 8707746005082144538672) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3260777) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 8264979101420431556638) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595131529) (lf 1004403881503293454) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 1153011674090078222) (lf 16846250155) (lf 16846250155))) (node (node (lf 86871016292486) (lf 927848736225869854) (lf 86871016292486) (lf 86871016292486)) (node (lf 12550856883) (lf 1080956277868068904) (lf 12550856883) (lf 12550856883)) (node (lf 942163) (lf 116010825252920) (lf 942163) (lf 942163)) (node (lf 7852679219) (lf 1062946279820984368) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520954929301) (lf 1080969474624847936) (lf 88520954929301) (lf 88520954929301)) (node (lf 136901614297257) (lf 927841587118587958) (lf 136901614297257) (lf 136901614297257)) (node (lf 680011) (lf 7674611221371986198536) (lf 680011) (lf 680011)) (node (lf 8389615723) (lf 7674638261661448142890) (lf 8389615723) (lf 8389615723))) (node (node (lf 1466531) (lf 7600878297068635340824) (lf 1466531) (lf 1466531)) (node (lf 105015844192414) (lf 954873080487510088) (lf 105015844192414) (lf 105015844192414)) (node (lf 15906709733) (lf 792724797103849484) (lf 15906709733) (lf 15906709733)) (node (lf 3195179) (lf 1044936275599523896) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 7315267597) (lf 8855364983772758523934) (lf 7315267597) (lf 7315267597)) (node (lf 15906513099) (lf 950356289404665892) (lf 15906513099) (lf 15906513099)) (node (lf 7449731119) (lf 936826793187835918) (lf 7449731119) (lf 7449731119))) (node (node (lf 1225023082331226124) (lf 107214597963822) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 134152768077972) (lf 1080966172666970158) (lf 134152768077972) (lf 134152768077972)) (node (lf 974937) (lf 17181696060) (lf 974937) (lf 974937)) (node (lf 66528306045013) (lf 140750240350270) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3959676955) (lf 1008919579315667022) (lf 3959676955) (lf 3959676955)) (node (lf 94902964506261946789871642) (lf 864793391358541882) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510321749) (lf 1044909887320457224) (lf 6510321749) (lf 6510321749)) (node (lf 210014909153342) (lf 1098971775351881770) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 819747502366670982) (lf 8855301930079440338968) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 141300197695665) (lf 9150666041026793046100) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040927463) (lf 801737494051029004) (lf 16040927463) (lf 16040927463)) (node (lf 3195197) (lf 1062977062656868412) (lf 3195197) (lf 3195197)))) (node (node (node (lf 110511187370119) (lf 3408255) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 900812289283047464) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300559) (lf 950356289807319082) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856716849) (lf 1153055654555844622) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220755) (lf 878304194132918326) (lf 1220755) (lf 1220755)) (node (lf 135802102669479) (lf 1008919572671741998) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827015) (lf 765686706262343688) (lf 1827015) (lf 1827015)) (node (lf 974951) (lf 1153014974101405732) (lf 974951) (lf 974951))) (node (node (lf 34636696870935) (lf 131954482577520) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107771) (lf 9150593969139103825978) (lf 8389107771) (lf 8389107771)) (node (lf 1013431976446263456) (lf 87970459795468) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3285391) (lf 828759092486406192) (lf 3285391) (lf 3285391))) (node (node (lf 57727112224777) (lf 8855446045267516456984) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940565910645915652) (lf 140746615840776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487591464) (lf 104457765879820) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424585) (lf 8781587035567761784900) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 128104984289417) (lf 1116979577059917854) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729796874249) (lf 127558314950668) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579047833768) (lf 140753863868428) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 909820593553129611) (lf 1116999920173121560) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 132504104607913) (lf 8855301938875533361192) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027448521) (lf 122607358148656) (lf 14027448521) (lf 14027448521)) (node (lf 141303419347121) (lf 93469226270762) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12282224791) (lf 1116999922454822970) (lf 12282224791) (lf 12282224791)) (node (lf 66524279021593) (lf 7379562420672666271798) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885013) (lf 140748226887688) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283577) (lf 792724797909237798) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12953329817) (lf 837753097467314200) (lf 12953329817) (lf 12953329817)) (node (lf 4228309039) (lf 1008911877969543232) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 127554087092236) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 1153035865627951152) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 7315267627) (lf 7379562407478526738462) (lf 7315267627) (lf 7315267627)) (node (lf 7969930299079227113608) (lf 1071979316391034894) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8389533805) (lf 6494019603950962294798) (lf 8389533805) (lf 8389533805))) (node (node (lf 113260302033030) (lf 1080971123556745246) (lf 113260302033030) (lf 113260302033030)) (node (lf 16308986035) (lf 900819985864507438) (lf 16308986035) (lf 16308986035)) (node (lf 1728659) (lf 140751649833016) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 140749435043890) (lf 16846332147) (lf 16846332147))) (node (node (lf 119307817394325) (lf 107215269625920) (lf 119307817394325) (lf 119307817394325)) (node (lf 16711688377) (lf 8855446061760190873654) (lf 16711688377) (lf 16711688377)) (node (lf 614427) (lf 6789194527430081380360) (lf 614427) (lf 614427)) (node (lf 1007675) (lf 9002803834970951778346) (lf 1007675) (lf 1007675))) (node (node (lf 15369314469) (lf 819738703387082776) (lf 15369314469) (lf 15369314469)) (node (lf 11806208975238779568176) (lf 1080973870054113352) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 792726996127137804) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 1153035866164822072) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 3473785) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365901) (lf 8855392005370522796062) (lf 7315365901) (lf 7315365901)) (node (lf 13960298692) (lf 122606552842276) (lf 13960298692) (lf 13960298692)) (node (lf 1080995317913796814) (lf 1098956382189092878) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3422740499) (lf 107214866432046) (lf 3422740499) (lf 3422740499)) (node (lf 34638441930803) (lf 927847081589604398) (lf 34638441930803) (lf 34638441930803)) (node (lf 974919) (lf 140752455188542) (lf 974919) (lf 974919)) (node (lf 13724936101522781798484) (lf 1062963872007028816) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1532059) (lf 113262784905294) (lf 1532059) (lf 1532059)) (node (lf 138001528610995) (lf 8855337977568157040698) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827023) (lf 7674701293364533772296) (lf 1827023) (lf 1827023)) (node (lf 141303956250849) (lf 7674728333653995716650) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1035927981061849222) (lf 8265042148516679974936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231119024) (lf 1080987064193646688) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911015) (lf 882802288551657484) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 1099008059235991612) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110512261111941) (lf 3539327) (lf 110512261111941) (lf 110512261111941)) (node (lf 1450033) (lf 1080956277062221864) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 1004403883382341674) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510795824) (lf 792714902304587796) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876933) (lf 954870335600754742) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322663) (lf 1008922871206674478) (lf 135802505322663) (lf 135802505322663)) (node (lf 1630359) (lf 1062924286097981448) (lf 1630359) (lf 1630359)) (node (lf 16712130743) (lf 8560081973902582349860) (lf 16712130743) (lf 16712130743))) (node (node (lf 1288063580368977934) (lf 6862900447727854010392) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 35738356244535) (lf 1116994970491748410) (lf 35738356244535) (lf 35738356244535)) (node (lf 843877) (lf 936826793187459084) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 855780690384879664) (lf 3547567) (lf 3547567))) (node (node (lf 57728185999369) (lf 1080947481775046680) (lf 57728185999369) (lf 57728185999369)) (node (lf 15369674949) (lf 116009482878988) (lf 15369674949) (lf 15369674949)) (node (lf 132506789404841) (lf 129749620326412) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440975) (lf 8707908152260916215888) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034107016) (lf 7379517371482252951582) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877768) (lf 134154579509260) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960491) (lf 792721504877281294) (lf 7449960491) (lf 7449960491))) (node (node (lf 3154370575) (lf 878294296917508126) (lf 3154370575) (lf 3154370575)) (node (lf 16107700401) (lf 8265042157312772997160) (lf 16107700401) (lf 16107700401)) (node (lf 132505178595529) (lf 1062965522348212272) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 1044928582776586282) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 31337759301653) (lf 900825483422752832) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526455) (lf 864791192335286326) (lf 12953526455) (lf 12953526455)) (node (lf 15101272217) (lf 6494001586253917896712) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302812360920) (lf 140748628918310) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1008911880453079192) (lf 954846689523777560) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691405471) (lf 7822347338732888768584) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876069) (lf 765702099425329164) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 1153051258790969392) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 4093992973) (lf 9150449838557864919070) (lf 4093992973) (lf 4093992973)) (node (lf 8560262142083443753096) (lf 122606956314666) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175177957) (lf 792711603769704462) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435940877) (lf 878304193193394216) (lf 5435940877) (lf 5435940877)) (node (lf 12013838485) (lf 1080963973643681838) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726248130400632852) (lf 122609505796156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 140749837697080) (lf 16846315699) (lf 16846315699))) (node (node (lf 6789122479188201341064) (lf 954873085252239432) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184553) (lf 1080963974449463350) (lf 136902151184553) (lf 136902151184553)) (node (lf 1826971) (lf 8560081958509419560968) (lf 1826971) (lf 1826971)) (node (lf 68727329366077) (lf 1153019372550635562) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88859811120685952419553314) (lf 7822257240352062128152) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187618913452080) (lf 954876379022393422) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15369543845) (lf 855777391849848844) (lf 15369543845) (lf 15369543845)) (node (lf 3309875) (lf 140750239547452) (lf 3309875) (lf 3309875)))) (node (node (node (lf 22541666164743) (lf 3375485) (lf 22541666164743) (lf 22541666164743)) (node (lf 61026184060967) (lf 9150593953745941037086) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806735) (lf 1071979317867429924) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436235982) (lf 9002947934765865107470) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 7748434236364146507923) (lf 109964249595950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 105561438289966) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 140753059438696) (lf 1777875) (lf 1777875)) (node (lf 16712114389) (lf 1099008062188847212) (lf 16712114389) (lf 16712114389))) (node (node (lf 12550627475) (lf 1117009268907638868) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 8265069188806141919290) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401323098192) (lf 8707800026287440527368) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303889133792) (lf 8707800044979138199594) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 31339370061863) (lf 7822347312344609701912) (lf 31339370061863) (lf 31339370061863)) (node (lf 581699) (lf 122604673400840) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 1071953475719790604) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 7674728344649111994430) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812293645844612) (lf 878301993096364056) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288719401) (lf 7379517376979811090472) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092016033906830) (lf 950367284923760682) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419363565) (lf 765702107344224292) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1237015) (lf 1080963973643788342) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1080987063388209198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 6493893499862860808200) (lf 6510288981) (lf 6510288981)) (node (lf 2039929) (lf 1153022670682914852) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282383) (lf 7822131139562495524888) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356211759) (lf 8855337980866691924032) (lf 35738356211759) (lf 35738356211759)) (node (lf 106994141370981130044981282) (lf 765693303332175884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 1062946276330930224) (lf 3490065) (lf 3490065))) (node (node (lf 128104447402149) (lf 6862945487022662680606) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217785703672605851654) (lf 116009885581324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 1062953972912341004) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391829) (lf 1153052362329145452) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102266058326154) (lf 819742001921966110) (lf 102266058326154) (lf 102266058326154)) (node (lf 114912455614601) (lf 1004392886386851854) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 1062937482520002574) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603750407) (lf 878304192522305566) (lf 25840603750407) (lf 25840603750407)) (node (lf 11289668611578869858322) (lf 9150539916047970631720) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16175079633) (lf 140752455073840) (lf 16175079633) (lf 16175079633)) (node (lf 8892402629997261095088) (lf 96767761154096) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10330573011789929414664) (lf 954870336271843392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719529) (lf 9150485880549023481910) (lf 106115288719529) (lf 106115288719529)) (node (lf 9150593986187708924056) (lf 6494019600652427411464) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9445854497302006923448) (lf 6789194546121779052586) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 417827) (lf 83571205586968) (lf 417827) (lf 417827)) (node (lf 105565935583414) (lf 927851482723237960) (lf 105565935583414) (lf 105565935583414)) (node (lf 7047258149) (lf 936838887815544844) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 140749434224690) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (node (lf 3288637453) (lf 8265042151815214858270) (lf 3288637453) (lf 3288637453)) (node (lf 1925323) (lf 130856850292846) (lf 1925323) (lf 1925323)) (node (lf 7584210991) (lf 8781442890692871716878) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288440841) (lf 1008913530189774888) (lf 3288440841) (lf 3288440841)) (node (lf 16443187365) (lf 900822184887795758) (lf 16443187365) (lf 16443187365)) (node (lf 972894631594852500) (lf 129757338239036) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 66528306159701) (lf 129753110380604) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7969822190145161560200) (lf 1117002671837872200) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638710399027) (lf 7822284280641524072506) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 8560117987306438590472) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 936842186350624810) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100616656707719) (lf 837753101896597528) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115691323553) (lf 1117005965608026190) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274535) (lf 1062942977795899404) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 1044949469739221052) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4899282953) (lf 3506557) (lf 4899282953) (lf 4899282953)) (node (lf 34637770743823) (lf 1116979577328959518) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322785372643846045710) (lf 116009617293350) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129856946257) (lf 8781713106670514438158) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243006692703223812) (lf 131954482479150) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015777091751) (lf 1080973869248479278) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777815) (lf 140753462091886) (lf 1777815) (lf 1777815)) (node (lf 991351) (lf 6494019616045590200356) (lf 991351) (lf 991351))) (node (node (lf 1310874) (lf 1080987068958376032) (lf 1310874) (lf 1310874)) (node (lf 1126004372998013082) (lf 8855392020763685584954) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 141302345441489) (lf 1153049057083326472) (lf 141302345441489) (lf 141302345441489)) (node (lf 1157561459784024256) (lf 1153051258388316202) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 57728185999399) (lf 8265096191712208519192) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 1004396184519131144) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 1062947375842476044) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293509) (lf 1153049060707205182) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006739467) (lf 878304192119652376) (lf 1006739467) (lf 1006739467)) (node (lf 4362477609) (lf 9150404808059149271080) (lf 4362477609) (lf 4362477609)) (node (lf 5436465225) (lf 1062965521945559082) (lf 5436465225) (lf 5436465225)) (node (lf 132507192074417) (lf 140748495519780) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3691241495) (lf 864793393975787578) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558553) (lf 131949717749806) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 1152999579059339272) (lf 6510288969) (lf 6510288969)) (node (lf 66527500640313) (lf 140748494700580) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8191210140627843104910) (lf 756688303369289752) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592303) (lf 8265069192104676802624) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 91270202834956) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 8707718983484380266544) (lf 3293461) (lf 3293461))) (node (node (lf 101716705222821) (lf 756691607138664478) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503843527) (lf 116010422517772) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803273) (lf 1044949469739221004) (lf 136905372803273) (lf 136905372803273)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p28560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fda179c85b10910bc617884f105e51fde39286df094a13ec36287f6a237446c380515da02605aa8adc0ed020e04e62888138a2b3129436284b6a16b154485a515786ca0ec28aac51722a7041c18d9114a2a305ac8a7d0870769453684283b2a2970a9c18d82c68fef12dc3fb87f910b62054424886710be452638087450cba1cea8a3c5e71091427636f909ca28b1404849c54921251f1642d87c48f7721943dd514390921c0a8a0c14902bd44fe8618846a27b0fd43fdc8650ff6135289dc531216d44e625480ed0a22130289bc54d0942144c2b250e58e4a439489a47d58fae1f5289ac783217a0482899c279076944c643587f1906e1fc2897c05d024544261c89108a25b0cb409b512b8dc61cbc1c291298e8e449e8628558a24b14142ec8704a2470e4c86c5121872a0f3286ac14921a9155627f84870aa9447e2568544a23b1734305511b899e105a88cc0f30361445e28e871b09e244560758138a2271bbc38d51118e4a42da887c49f0ac94436268811ea217017408f500f8aa2403a884c72521f743ec801510789fe12242ab500f872e403a872c86510c642fa409c7cb0fa6219440a878d102643940b55105a16203e440b816b0f2f1f5c3cb510385b21ef642687bca203203c3c3c84d0f0d43fe37690fd8dd6165287dc35b216d43e642d88590e8143de3e587d310ca20543c6881302d643d62928558a15b0dec85690bea10b421443150d7a1ae1e32865c79521960eca879c4a9098112f61f484bca1e31f4c846816ca1df169c31c50ed895212f2875c815102543a680b812080fb03e4851407b80f6001403e50e785fe0ed2872c4c90ab1438e36886d50b2943861538358a1bf1ca41b2873ea1bb0a9c1ae50db8a3a04e286cc63f0e91435e432880aa1ab15441cc810f02f9434e2ac880b21a321943c68863212d424628e9090a13313f42529098a19f401c1d890cd9026432e40a87d2a19314642ff871ea137426c3fb50a18a9a145485050c78e4a401c85b90c59016430e4328862a1831bbc08782a7063a0bd285fc6e906f61d1a85ec0d902b942ee4059006a17303ac0ae50b78dd20e443a350b58736043c80750a183264282859c5250e7d42c62818558a15f1d1c856c86310ca1f2c1d850ab8a92420c84e8859098e216c854c80d0ab1429e1fc8434a14b216c42c50a386e6051c0b550a18ea615a284fc4a509ee12dc2f49006a13b1c94841874710b2426e42d8866a13312dc09087f710b61e1284bd02102d542560818138a1271cfc2ac9027a04e2162848c1070271423e15382f4a11b20543ca508b8e064226409881510a1421e3c6908590ca1f2a759c37906023aca841c7250e7d40fe2a6903ea1030fa425f507f861a142409145d38ba61744279507d8c4a194283dc58f0b06010c0e5507990a21e2640a8788a0ef022c2a24d139a2633b2825c51909e51c862e786252096073a35ac61f04410bae0d386b505d61c840e650758b9a07f441050738dde41c628c86050e3941be04382228fbf20243ef4d13a0a2344c1248d448f331e743cc506d87f610d2835c3b9053141a61fe801e8e43004415847198e32137439050678c3218e20abc15902ae007a832c5c70c3219d4328506383360b4415047638ec6000a830c5b10c7141468288d351a8a090c676505f8cca178282ec6270a892106420885510490f9e1ea85a509620f9a421c4490a891ec642987b08f17048c3b7c76f0f151b3e29f845081c71b3c071876b1085208602381ca8f3b214c3ce476d8aee1db4410505b8c3618742a241c58b2a007c0e28595003e1bcc82ac11105f11e9e42a87a6a09b07c40d09055036215e42bd904ca0ab001400381cb0b06088a828cd4520aa414282cc61f04451ed6066829e8ecf1d9c3da5057829e0d723bfc3db006e16dc1f8476b8ed61dfa82acced0b62356c3479054a0a341446765055a0a608dc69350538c3e18e2828c24f1aad413e3cf87b390aa1eca826c1cb2097003c111504989be0be2823d02d02c141160d080370b6e06c2821c629011a0892820c625044540fe2858566a07b1dd4057c8650f1902b6056800f015d40ee1858301061a26026a9c305061e268a695c0390b7e06e2691c14d011a151267ec4d909ae0214044854499f733ec6918cfd04be34aa691c26904c233d267dcd2319f6098c6a950398dbe1c143f4c3b5109621343e74611906e1fa2307c6110af2183a81bc54d0a2a1d3c2b450358a9a124421e8470a06705240bd4c099812302c2794227869a0ac42c58226a05f189c111501186c210de39987310b29054e808818102a6007a218c43709b610c2311c097205d188631186210a8940c628d813aa05f25b404d8974a05b052c0a6801ea057146c09e45e9901a179e42d87f68adf17a42b785e6a053054c047502790b62032812c44508ed408e19880f1027540862698746a03f153c1fc843d091e11c280ec54d092a0fe423a501b8a9a126c2b24d17887a113232bcd171a5e077c69b46558cae160c32a50198246405e3c688650f0540560a3872f02da404e3a3835b8f2a2054436413f843e088c0a786270c52151209bc13f09be04da1acc35b0a860d62808c10902a20602807c15502f940360388432a01714241838702a0130de4801500789ee151c2ac5005829205f2801c0ff02d540062468fff8a0615727fec5030aa9) (ReplayFast.packedGroup 6 0x159a886c3f5013247e43f384168833106420b84b1221947d628386bb09860f8420c91f5082548b629f8452a457070437985d4a4531bbc38f5227806201d28dec1472379486e39286df2435489604c91aaa44721a407d87e0a4431fc43c947f98d761fe290fc50d01ea420290ec4d30e05486e31e8744a43313b438f521780621152378c6f105561ae290ac52d0e89484e3c1913b815e430c82cd13b20b1484628585648887110c325846ea41f0d741ac873320dd48363f88460a4171c94904c6df0e89481e1ab8544a027025c1c9901302dd481685b913f201541e68f4907922f1480e0aa8180a40300b403a51ff8ede21ba8fec5850db10aa63ac901a8217042c15451fb810e41028fcc7910fde46aa8fbc39123ba42da8fac4d10dfa048a8f9c72f23e31b7c3a35179860e45e28f7c3f908e147b6320809b1ca947ae220844ea3d303ec1838122a3cf1b7c89451e587ea117a8f1c5e10ffa209288dc5d9223547862d68638a3bf10fc2a24831822220c28eec86d23b742340b751d98e4a1cea2f4c5470d8a401c2f481aaa3af12d4854c5e72151475623191310e91474e25a85e7101a155a8e8c0f50db1458e1fa9162a39f042400f51cd8dbe472e3928746a393137c81951c78a3218148e2c85b0865470e3f088690e9947062eb871c85530aa406b5143887a11ba84cc4fd0d8a152c25990990bce134c8a151bf8a2a159a8dec72f070645728ddc09102d146e62a386c5236f155c2f484b2a36b042406b517b8ed21ffa82ac1bf20a944ae22d87eaa13f1b14805502382461e1c407855ca02b02bc6a9c80b0ab934ae15b81f705ed219615382f090b713b438e48598c7e0e3c3a548558c561142429c4470a892136392912290971bbc38e484587f210b241ec02d006212fa41dc04509e520c6085801e82a715440a9413f834a04fa417c14710b120b60a3917a9057151c84f481f8a0244aa40ec18f2281089e0d3822690370e2c80a46b5834a1ad2390c1a50e4120661858d528f6b067c3da481583c234aa25cc51120450a8e0cf82a28543067c15042a5833e0a9214fc19f053d06e60cd81b8837b066c0de41b7833606da10ec19d04390f961ea83e4896f129425c44b3894a12da0d5c4a5096506660cc81aa8f0320543c04777902a1dda001c84500051ff642a87fc8ec721543b147db90aa1f6a3e3c8550f8d202642a882c8fc321343f04807909a212a401c85b10051f8e42d87e28fd721943f547c390ca1f0a3d6c8650f591f263e48830900b1f24415476590121d92080c82f02011f0641787c08efb20bc3be480190a620021fbc85307ed1ab641e86ac900720ec3564577903a15da400c8190aed1ffe40f85768ffb206c2bb4533900e14ca3f5c8030a651f8e402853289ab200426a47e18ffa13523c0c7ff09a910ee3f5843a87ef1f841fb47658fc60fda080c7810201000e3b28002a3671b7c8b3c72f028e459a8d8c5bf0377066c0dd44bd8a1a12f28bfc1490306040c0be500b8dc6402a8aac51d22fd42460c891548ba30ca484842eb8ba20baa1f3c02b07cd41be0d2906ea0e70c9c839482183462082819c551206540be0d2902ea04b153c81243f187b60fc235cc4ad0d71035e25780d6836306840d841cd834607320e7c1a3039d087e0d2821e8ad715342b545698a9a15a22b3c54d0acd15962a685648397068c0e541c9834607220e3c1a3038d130e25484c2897f12a425f44718a9e11c22b6c54d0ad908860d28220844b06941124223834a088a239c54f08e511be2a7846e88eb153c23a44778a9e11da158c1a7056140162a8900482f715440bd417d8aa205f20bfc55102fd4676289919ca2cb0e6c8b250d5830a435283ac1a320e9410e0d29042a037144c80d51af8062113a8d6c03100e506062a88180882b175c20a44c18a1e12a407a84c0a35705a48d4c52f08bd130636b84c08f17140c3c59006a34f10f4228478b8f16205a8d2d13f0e05468e07d82dca3431f143c7519f860603ec84c519d8a9a126c2b3519b851619c23ebc7d710bd466635d8718a21f15348875197820e04ea42cc0f910b14656284830f00c2177c09190790e09464e18d915aa32303e40b5518f88f645d28c6c7870245462e84283b4a3131f2c1d947e7909a1f9a8c3d10102394616283812290c721944318746a3071cbc1c286e90e8d434e86991818992131c8ae517f8dde0ca438f517d895e13ca8bdc5010e5e0e2c86951798dc61c1225ac4a5096945de4198670a2eb0fd420b51738fda1dd28b8c1a10589172e38f85cb09e544661629119058d1da600188090ed141060d29040a2df03e4090516d80b6048a82cc391200534560f78d148ff3129406c84b68faf20543fc47798fae1de23f6c8650fd904960d29058823b0494264811ca2d71e1c3e744bd895212f2840c4a9210120de40b87d5076d20d641b8834a147137c278871a8e2f1bb42f5871684eb09d41bf83b49e231f2c1da46579e2207bc32b47af906e1eba42cc7290dbe459a179c70305e62162843c37301f20ec484390a2a2d309e404b90f1a1e20eca8b3c38b22b9451e8a387028f2b039c079801e8f1b0e4c04b878d02de21943ca880b102a156443685230e8d45962a8810f02aa06028b1c5d9082d458627784ed05e9457e21e8544a253152439291288f1b1e34431816b109314c43a347f78a96)) (q (ReplayFast.packedGroup 6 0x4e262a79388a72f0cc40cb53898c4a4e229cac31705f11a0634086549537120c2468a9aa7270af40b053918a6e05829c7c2c102c14e3629b8535271917ae38f871b0bd6438a94bc4f7252d4e361538360a717120c2ae53898b9e19629c3c54f0aa202b29c2c8050f494e0e2e78820a703145c2b4537f858a12ec161537d8c3e41ba9bdc18f02c54de604c8483202a05b29bbc6470e91193632683ff08dd0fbe21e84930c6e0fbc2265375884e16a401883f0a38b14648e2522f832248ba9b9c4ff08f6155a999c4ff26654dc627f855ca5271cbc949536f90d621b43f890eb08ba13142ab536d9b963bac1268f768bf717ec38e50638d4e418a994c6df26514dae07684bea6d320d44085367880a181a9b2d3651efa3bcc1248ddaa6cb4d9477f823f1be94d9611e82431b493bbe7778efb1bda08fc7ba4eef9dde374c11e8da09ddf09241218eeea6c74d8c7738dc504923d229b1d363046e08c46d25363a69a3bfa9b0c2cb26bf034c1584ee1a6be3b846da82351b393b8611d8ee0a6bf37bc77e82331e854d769ae823704923b929aecdbf0462368a0b9c23b1f8102160b98085014d4d6e9ad935d1e9608dc6fb535d8472093c6db535b9f6a3cec11d8de6a6b304ac0395357805e4d562d881b0a6a70d0c7a651b789ee46da9a8c28f06560f3a9a7c4910ac94d366fa82331e914d2e6c082311af94d2677c8deb047e3dca770c24d1dc14d1e3128220a68b019400f53438a1615a297fc6df25fd483e0aa920ea68306148a0533f8a02156299ec46123d314842ab410989de042408691e908e14cee05291e98146007a414c503091201742ae910123d11d961eb85bd0eca20a42f15339806600dc25f46538b0e163432953378af6194a96ec0ff0dc614041c892dd25574aac2ac533586b20d740ac8222a66715242ab45278f261fc43c8809907ea1f84293845ea663142409050798a1241e2997c14f02bd4cb6296845ca41f483c0bf532b8e4a4ca6381913f0e894c9e222801ea1031434840532584aa3a22991c27304363c82990c7290e7d4c7e39792c6a63b14fc226531b82aa05fa98cc4df09de10ca98bc48d137546d63749128a153151c854415182a246d298ac39702fd4c4e0a4815ca117422c2ac51cf821a473a988c6471c414c3e3628edca61b176476a456d8a2612842b650e9829e0572801c0ff21d2400a919c3f524654c2e37192daa613087c982d30526164c2479082491b5d4c2e114823f047a36d2984c2310466372a982d3051dd6366411b8edea60b4c146cb82431dc14c1e11882351eed4c16116822b1b39034606881129e5f3dec6ec82371e5d4c0e981930507260e24509530594020e2c5555303871e0e141c88a02a6034c04585838915714c061c78ac90706283a97cc50125f14bfe37489aca3870fd48e1523380ba48ca97ec5230ab14bee8628556a5f313ec28489de885310a420e84f2a5ef151c25952f589ee13f427c89cea5e7278c2818bc2a5e308c411e8f30a5df151c24692c6a5db1ba4963d2c70aad4bae07d8120a5d30e4452f4ce199ba1cdc67047d78fae420a973c39107262aca8d2c725234a1d1a972c7032112155a971c35d205e0d62970c00704454b7e07d90e925154b76292852322b94b6e27d92d98d8a152c8a352d7893e15aa96ac5130ad14b4e805913f2305440e374910310d14b466b38cf3017e385a967c3f9092e10d2966c48d0ab54b2e1bc80ff21ee0ec2964c3230dde4a6a963c86310154b163628702a58714642ff842ca583001c03a51138646444a95fc087003d4af613e80c8a5770a9c90752b5872a4ad295cc8010fb14ade30f9060a56b1bbc191908f054e1c7417882c7058a00cc2d581f703614ace9108462a5631cbc1c48746a2db0c3c8b652af8d76201c80552ada00e4aae89d880aa553124c23952a787be1512952c5b50db10c7e18f828f079d4a8e84f9089200d4a8604c8462a53f0f84227529d902e1de4064529b8ea2432294cc39325114a5e2a38556a52b0d6c3a5507980ba176483c529387124362948c2cb035a411a947c14f02c14a363e08312a5170e34944c09702dd18a68038383028e202c0579002811b18a40468222a11f137c26e8395211d4a1e1c3816c8f7f1efc3de908d250b21a482c5283828e0e2c39790d2a50301a4037801ea4ff17d42fe8594a4fb4224805527b85e20b1493cd04d06b11f7e3ff87df07c949de0039046a2931c9436f9148a47f026491f8460a4eb181438f51ffa3fe048a939c16902820582938c09902d10b6e407878710161eec07d81210246036402882c7042a0a740d982daa473051c91c526f836200140e5526d8c021c628dec0ff237949ae42b873aa4d311042295267a1d61562932c331026d498e04c8e1ca4c30fe4237525fa1d6156a92ec54108a1496e04c816ca15342a4259525987e216bc22852578dfa3ad2912c3f52449345e2498d16a4ab1104929c62b08a5494623180b90ce1493e26d84ef0275493637491caa49717ec2ca52498eba1c7a923c43d08ed04f6081813ca48b0e0c0a39002a48718f4920c46308c2134491fc52f02d148f686187ed0e4a18f43a284cf08c5451e8a384b2a47718ec3a252398716464291bc1ab246b1f5c39d478181f61ba43c0886d0e894836906886aa46703e404c811f24631e1c8fc51ef892e47ba917c4a10a26) (ReplayFast.packedGroup 6 0x10dc1ae4beb8a9648d42594845892e21121a4c4bb07e10d1e1a48531068d17ce2f9924a8e870a1c5f1473d8e7a148c3a14be38c5e19ba5efc50123712f6e80a816e97b302640b74b118a024de2549c5230a62441226cc79710de1d22149d3ed052608f41258c98852731241228c5484cb097c9f2854d0aa20a4c9e2939727220adc26c85370a6a13a4275836127560bd49da826489b30b041498a930d6a1362549c4e90a6a0adc16086b9052606bc0d085370aa20d7426c861f024a006c2ca93bb03820e9226ccc4b27be1362273c39116210a4e14982bd27210a4e655825f09ce0a4c0d844e78b6216d42d584d919c232c4549429380664e42132ccb518ea08dc605425f8a9e14dc29a826505260db41af8c5127364e549c3825f051e07c432a8c2f09ce2f646148231183d2f662a786550aa24f649cc834107164f6c66044e78a9e195461785511842320c9ec93990c7a0e2c504425f852614dc29a826506da0d7c628939b062e4e549c381a309d213ac17a82ab2746139c5ec825f18de31140f18c8103ca2f7c63e907b2771097e29b853506da0d7c9d1825f17ea2f6c02181cb0b9a2f8c1a0939897c732a465c81e5189d2f6e5ed8beb04622f8c0f18ca897d7153c6278c5704720d0462a8ac10d1618f456344e7852614dc29a826506da0d7c9d18c5127360c5c9ca938709d213ac17a84e717d60adc15c8c2f17da06c42d88c3719c20f2c0ae4bed805e2fb46078c1303de32a411b8c0298272f5c11b8be2981f303c11b8cb897db2f7c63e81ef18dd0a4e149826517da4e341df8c3497db153c2a88c2a852709945f682931826098c63a8c2727190a4e5f6829304ca4e7c6434c139906330411b8c14852709946098c750526153c3418654982709941e0938c97db09945fa8bed182630b422b863d27b21a3c34c8cd118f208e465b4c2d9956153c56783c11879304e1328ccf279e4e32471c8e311ca16525fac54f0caa4e7c3418c8697db0994665938d077e30fa5f5c5cd03e216ac93744e78a9e173c0e58659000a30ea149c263199509961498265185a304c9cf861f044214d499a82af0446001c00d84e717d60f2c5f64beba7c6306a273c5b109ce09a610181b084cb33246638cc919ba4e1c60993bd0a6a332429b824f0496099461b8ce106ce316c61882b906ba4e62132cbeb04d209945fa8c57209a318a61bc551186e28445f2838b15954ef66648c13199d332614983cb2789310615b835c85274efc60985370a6a33241ae82af1882187c111801b273e0a4c3458bed09cf187c0d284e709d241342d885d50b290a4e9df8c130a6a14dc664835d18824e7c30f822300360abc0d284e709d20a4c5f685b10406165482685d498832fc415982b9279a3102664cc510442302c65a861f049e33229d4c21f0442001c61d4c138aa2304c1df83a3278e4ef49dd93a905214ef660983bf278e15441d1904d27d64ef41614c13982641345f653ef8136292a625cc1b198e093c66e4c13a7de31025f8cc4b180e2fc41258c12a7df15441e083a3278e4fbc2a883a5063a4eea9fbd1d105894fd60d381a506c132066408c73046a32fa640c2310496320240ac19b1029038e35380e2a7e7160c11153eb8a6e14d42a893eb06b942161da90850e954fc687b83b4a7df15343ad53ed997e323c1208c4e990f331c643823919b930ee2bd81b0906f20dc8034c35a70e30725f6cbed186a092461d53eb85be0e929f4c5cd03914f969f28bfd180e08f45f853e5a7ca31241218c4ea7cf003c11153e5847e092464753a98aa24ea29f1c24918b54ee62e685a7277132c66588c9ea7c3051c8c853df8a9a1d6c300875ca75f16ac9d74cab99564f129d7c20927a91366274854d09b24eba9eac02f0361312e9ea824d049232fa5f0c2a707492f6e5ed8be1189532ae1d493be97c32f840f38caaa7ab313c1278c54a79b13a42a684d90eb61d7434a871c99af083c34b829a996332c40f58cd6a783026460e53b58aa24f049da93c10aa228541c58b02a767010c0394c5198a24f541c493b2986f15445088391157530b666383cb1875309e1df8c3697b307446138c1f03ca078c61693cd17b14e5627484eb27294f7602381c6a7ab4f54628c37f18a14f562a893b3072628829d9c55127662f949ea53db8c7a282261ec3cb18794f662a78551141a026457453d781322b3a9ead0dd140a0dec50050dd87020e445564c518aa20dd41c08a0297cb14dc29a90dc97b72f6c0f781e318a12f6e5f281e517b54f4e2e693b8a7a3010c0e553cf877e31029e6c043279717340e54ce199c2331a9e4c393071e27d29d1d3a3072615441c489f6985f30bc6108269190530be130825f185d46f637491bc8f331e649d253c78aa20d341d153c58a6e057a9e1c54925054f062a8838106f60dd450953bf8a6e05849dec54d0aa203ac0cb53bb8a6e14d427484eb0aa20d7417b83a4a773072c00a8594a76f151c94153b587220e1451053b38aa22af41c58a04a76300e49ce53af8e3a1d6a9d6c2d3036d4eae2a883a2a71300e40dd4bf5a7122fd29d4c31907494e9e33285bb0bc54e9601d8267273930ae0568c2aa71b15449c683a48d57010c00f40cf8d56033c0a1915ca74715449d0ca63071627ca9cfc54f0cf619529cec5c303714e369c683a2a737154498153998a9e154450180991581))) (q (q (ReplayFast.packedGroup 6 0xa0c1db507f8f0641faa41c3691d8152063ea83b2a8ff0a341d9547d893e159a60fc147183d51eea1b886f0faa51e61c0947786d250caa3ac09102d951ce06c90e8a8e3036496d546f808e029a865d0cb02d543d640590f522b951b6280945ca8d7152c9ff546987d23052a33d3810ace127c3ac546589c2151286fc54b21bd45a62489169228543c6146809921e1518e866945ca8c312442b3545f829e15129b8c48926e151762a48558a5cb1404972545b86fa0de455d521d89924872a2cc28517c5515e180830d135d5156280830125951fa61c087e8a8a7064485c545184f22b72a27cddb1a7602cc72047e98dbe218c26487e8a29703ac8a5544d80da06c2a25c097072648d2a24c10700e20c948185447820e0c6c09d5445812e02644ca54258dbe430c91a94250e95510e4d780ff216e267aa20c5250a4605b4a1fc35b23e150f64cf838104f2025c1da92350f951fa63f48702a87709e44c75439886e1512a1bc381239910463f38410a57b09e495e54358faa50ce14183b2a3b31b148ec40c78132031aa18c6df1035330e6618c9b048a3362a16c30d01f250b2834c3dd20d1395672a85631c4150be18c9054a85b0a0c43142a5861a03e4152542b851a2bfaa14c28d175d0a963718379054a509e3e783b4908f0c3428486df0702211aa12c0910c764072a11c7e30f1d50861148efe97eb1b8c1808702854b0c3440387870f7a1ab48058bf520fe0b6416e86a7019a0a948278814a83f0c34a0ec0f9216d31be16585ad18dd506e362873ea1f31f3429890f897c30d845f0835ea83315040b047a38ed21e8a201c4030ba942de13c90b6a4cb02bc8619264a82f1fb42325415829a1512a09c54302c10ffe0e783ff0b9e11daa08c5870b221bd48fb4c458b2216341ef8c448c0f15fc2c38606a28f13ec8a3540f820e0be2a06c03f014d261602f8984a817017468745338fc214ca423c703108e02bc86188492321502604685448c1f10ac3075361a6c20b12a03c0f92025501607a8162a8070f0475b5401a27e44929ffc4fb22b14ff630f8224952b017402d8a94a4f70e5489082a724f54fee26e84df05e94f1626f84dd05ee46e49e2538d8132117a9acc03f00e539a675a8e690236342a10bc21126b2085a8ecd38d10ae47629fcc6f70ead4fb615c8f3493730d9c4dc53eb87fa10d29f1c6bb199d400e1c89002a7b71b7c98f839315754f661b38ec0a50b1e4494253d3860e1b8c40387bd20160b6435d829d058d4f3e7a48f31047a3b9a9e6c7872019465636f9194a78f03e48d953c5837e007a9dfd00d15194ef691c8b52a7770e1c9f053ab87164eaa9dcc393131d412626e9048a76b07ac0f780c88217052c08553ab8dbe47c48e6931f0e5e26fa9d1c38b23e54e7e1c98acaa7370ae47cf528981f24a229ccc0f511f3061498948f591ea23e400f5397812211da9cac725258d44b60c780eb2259422e36f908aa7231b7c392901315ed4e3686191cca70f0e4c4cd536b80ba47d293cc317072a0a9c1e782f124f20b0a9acc043039d4d0e0d082c2a66b03e406c9272a6631424091870500a2175c10a532b84360d2a993c531012e05b298fca930e8d4c661c5931ea60f45bc88090b0a5e7264c55f92c381f2459a670c14706ca338295ec37f23164732945c27b0dbe18fc1bf9084a29f001400380a6a14f144c24a90a6a16f025c1be914f02dd40e61c08863099240e2801c0fb0242400c3c18531218642da937c14706e64542431c6df07020ed48a887cb0a62218a932d1f10a62464292dc375231632a2925ce9f1efa158c7b95235815e430c0b6853123e146de28584be99973bc46658f2a9f4303ac8db4f359e6a3d2c7d083431f693cd691a8f43067e3cd291ac34506823e728fbc3dd095613ca8e9cdd9096235e28dcc1a703460bda61fcf711ef612c473746bf8d8e1afc15287670aed227627d8c3e8d630b2c16186b10561226e44d889d003d22ce45988b5003d42e60a790b8a36f01c49325179829e45b607a815ca2d3136c2b350dd8a16425607a90f2875f0a0c1b183aea11f430c3fd852923e141ee0d193d2a02b1b7c995500d8a1245b272ec0ff23ed33861be916899bb0e4c86e4cd1805a4d6242cc6e910b1333e2a391b6999708a49834cc9a5f24bca401c0ff251517a627b85e88d5b14248bc44a7894e1ab221dc4a710050f661ec843a87ef0f5c1fb43498b660d22660c725217d32e6043821e996f0c5c8474cb589ee151c8e94c79820631e2658c191270132a6397837523e1326631e932d0e91321e392838121a5320e23a847308024c9a640c149030605722aac555090e204441a867282af0a9c0d781ad02ad31f60ca934298f3062480742f38dbe0bcc8414c7583064252637c2cb05861ac436c4c6382aa05ea62bc05d257931561ed84bf81ea12fa628cf571f1a08ac7e04c4fa37a23c2625c50309fa25422e8c0eb0ba1312628590ec988b1cd42a24c3f8d8a2faa61ec0eb02c530ee10081b0986f18f404c8e5c986b18f432388de9863151c9634c2fa63240aa616c38b212d30ae269816a98530a3c1e94c2783523b84125935c86a30d442a24c218a360f6c1ee86032019307e1c5925a982b14449b54c1387b60f749614c0f84064462605c50f097d300e28e84ab07ba1bbc08384f297eb0c34998415785e206fc0e0815717db) (ReplayFast.packedGroup 6 0x140437b89a90a9251743ab880b101a430c2f3882f11262b1c93c80d922b203d457849a980a603e436f85010f1a2bfa42ac43d091e4c7a338c48900ba408a136c0992485016613e8097072618fc1364053831e140437b855300a60164338854928ba1d5c405880d101e430c2f390a5100e21548a486c5258a4b744d44855a4f2036407a9159109a265a338c05900a6063c37b867110a943ce3ed83e490ab4b744d746718aa60e5415383170eae0d641789279079e123482680d901ea0b149f189e4897b4b743c68aba80b3016402984bd258a1404a2e880f100e2034852880b218615248a4850128ba202c86186c525ce473225ec48d0a02157440590c300b24b749ed405980a6053c37b8553072a0a9c18b875706ba0d641789279079e14fc398904d01ea0b1436c85ad0b66114a029c18f00a6152402c848d10a90166280805328ba203c3c387e7100e2034852880b218602bc2a48059091a4524362867101ea420425e40598a02014ca2e880f100e2034852880b21861bdc2a987570a9212348a483170a0251744058059079e03e44078787201a1f9c86180af0d761b142e080f5210243cc9b582cb09ba137c17c81f1105e2a12029c053031e1404246855d1016430c36348558a02157440590c3220a1be694193b88d8f4eac4df40538a02014c800880f0fce1234403911b2002202c3f680af091a03e49de923910aa48fa35fc54108a512f69b5923925ba2c12029c053200212f44054671a5ba48e458344bd815e140436f80f9097a051c3c68aca897b0594981919080a71aec02980f5097a1234800880b101e02bc3f3878726d64ef2029d0011016014c02cc36d24c9014e800880b218602bc02c80530b83224c91c8ac280a7150c143805307ef03640b04059a002203c3c3880b218602bc18b86f70aa61d5c1e7929f00b2224c57a405984be09bc35d86f12002202c057810b01f2014c06c82c70596069c0d681af03e2080402c858d087e4a44088905509c613b42a286bf009d016631c81610a82053422983db0389014e36384a52002204441a880f0f0e202c24680f90a0245bc08f8cb50dfa1be402e805300b20f9433887fb0fb2170431e83f6a53f03e491c93be8b7b036494f84b4880f152428084a522b217a43fd802b0b3a16f420394958bc60f94a48c7db10491ffe3b587fea4830264920410b81ce042a88dc05d22354cd699a811e90ab10f4280848d0aba204441a848f287a18eca488acb04fa215433754918a0212342ae881128cf20d43a1523f96ba2b2c320923ea8b718bc1438672a8af03d49b547678ece0582a21c6c50e014a1e0a39286a87b10f42479260a3d30174064445f8f2602bc3f8880b23d2117aa1cc54f0c9a447a757c53f08a212742a1853f1d5e0582a12c16d04da1ebc3c9541987de50e2221c493087a19342a783f90886447c31b83eb1a2d447e2ca8437223d4cf62928556a63f0fa4227531982d248fc29287ed10163ff2983c793015e1fc4405933ca50f025c94352c581ea4a3a933c1ab09660f848ddc0d9235f506422751058a021b7c3a593190c7e263a3e2c7c510cd426e18d80eb026d1f163e2834aa0732c9c75b501d80a2105a759c37d156d3abe2298349806a0d22756c36328fd2f7e40983b2964f3aac1d68ec08f931f243d24aa1a4ce1f4a150c5010f961f4c86190eb0541262e0d381a506b11fce3f9879702d1230e2d7863891830e4c56648938dbe0e4c98f48918b0618e23f4c0eb26f51db643488070e011da68e6909b28d51d9e2a091af20591cb62a0815e8b1f163c31c472b86ce1d0235fc141237519165ef889d08f2215222bc5950da61bc21f1c54922090a9639483670e7d0a7e2a49306819f13ec962409d819e42e4a3d809d28ae510c067c0cf07521bdc14f809d28f6515c15291bd278e26ba067c09d019d0a7e28b9466813b30f404e426384c6087204ed47b013a0c3414f932f137d0a7e14f8381195221bc3ea836307650a7e04e830d28f6516a04ed47b013a0a0c43180f92879027637b83a9013a0c6475b87590eb6145ca3e409da8f60274a4a809d28f60a7c54091bd151a42e4a3d809d15020ea437b816506760e94759429f853e02741c086df28f60a241da886320721f2c07f85df21862c843a59425164e191c55d42a1a5fa47c214fc09d019f0ea40b283810dee1d6ca48409da8f60a7c185830d13164244a3d829f06160c344c59193154213ec46188c1059a0e0436f83a90dee1d6c55290070a8e202c406882d015e430c91a85e7151a47c43a582a70a621cb43958eaf14e205ac067809d013e191407e87b70f721da435f876d07c606aa14fc2a107021b7ca3d83a90dee0ed492d88630fd240e43e587d3099203e407e859b218648d487591f10e96148c396872b0ab20a7c18d8eb721221d6a14fc5bb0c76024416689eb131626fc44888930bb6177c153857713de27543b384a1203a0a7c756845713b90a86a3d9496819f0a7c06782a0a92f09c413f8a70a92b0c2c1808a80a4b34964227542b84f250aaa2dc279133d20fe400883ea887516ca3d90e901b2510c284916f0f0e1f3ca49c28307690a96a3d8b0d137e03fc85b8283054952461d28ec6a91f025c55d545ba8f6516aa46c09915d9522e062855ca9131ed406687b70ed6038406f802b0bd1521e13c80c881971224065548586d2)) (q (ReplayFast.packedGroup 6 0x110c23c848312aa10f494f92f7134e2564954888692ab2b944eb8b23071a025c5498e5c8887401c2ae855b0a0615244f240c7a00e053c9538479090612244ed843d25ee031c4aa921f1279031e221915f1749002e0b28553032e053c000880b102e1de49798751065e1304063843d09264bdc94f89a70026006400580a723de496294fc7330c964a7a97bc01500360f740538470934f1934a1c90e30bee1c62063c0af02ca154c0cb80ad018e120c89d8ab10726269a063d0c3015e41643a892f706da4a9406383931561031e1378099018e3964728824f0d22398297bc0af2352269e5589289134d46a63f680af013205bc0b684d123514bce057913b157226b41c99288a5cf03e40b749db977e276c954c50328b94a9e2ae855b0a0615244f852a58ea20cbc1e7529f8a9e10f42499465228543d654980f90a021b7c93290f4a4df03cc0b0464586021912927c36d28ed48d61c991cca03b51748038b62a01b1104047494186c605aa43cc4ab254d16ce11b8f30880f025c561427181f20c34937416b84e20eca0b3c12b042900062d988790002101c0b383810a021b7c8949031101602bc86191f10a6205ac268874b0c7648d40488ca9101e1f9c075831b094e4a7c4a0900d16da10f423b8487203a493a94fd0c3195225042ec8b6ca063401c2ae848d179125061c090c3246a32a4048900d203e2d4a0b3c6f70aa6014c3ad85b310f200040b384068e074a9416141678a021b7c1c091290e06059c1c086df1016430c91a8ca90e96024431d923f094e4032381c5010dbe0e0489487030ab2401c2ae85250a462e9c2418747176e21b421e929f23dd1c0e1c085010dbe44a4405880f218648d440391f119521d2c04885310c7648fc4a087030d76452c806c09916b91c0e24e863b0dee1c0c38082fb0bae1a6c31b810701d631bc8189449289925069bc8b9e8b67101c43c80010b6630541f091390d7651a407685110a021b7c1c0912912821574244848d175d250628086df070244a4083880b101e02bc86188070fce47c43a587030a620bec0b5813b09a201444a08baf0c7e2b8a2d9c8790002101c60a83e122721aec0768511020e14041c085b302ce140436f880b101e02bc86188070fce47c4381853105f605ac09d84d100a2250624484128b67140436f8381225230541ed91390b6651a44a0900d1016157423c8483173e1b4c21e864d0b2a18d4228500d92820e0436f90c3246a32a43a5809916a618ec5cf814f20194a7e8469474a5231aec97b527397161224921cc1507d22dea8b7c48316f945662a49082a04f127422647dd8d7e0582000c5010002059c3ee880b21864e8a3eec87901d6014c947880b28962af22f4c1a72685000643c80eb00a61404000945d200e2dec8408b8a8003202c86193a3080e21e4075805300024a3c5a34001a04e03ac08a80008877019c81840018a92203c403880d214a179c40590c3059a140436f87250e8a45649ff86c50bd25224380873b07aa00ac2d1843b0b7618b41f287d90fba20043be800101bd45669478b3ea04f03ac840928f16752c5e21e847293530a141da487d891a157243cc0530aa605940cb481b8e521ffe2a4945d204e1d023f5c77d0fb91e362a381aa8e5712bc25682b08df310f4a3284768d8f517440690a50c531ca4317872a8b830d8ca1940c78906031a203c6df02ca154c029819701d6140431485c1080e1b1c586948f1035101e58b8b47080e491484080af16f6202c0b346c781fe0c041bc8645a1ee524a314c0530b8218a496e850128ba202c0578b03250e2ab2314c50128ba202c86194368b83014c0b28553099b065c253c0eb251d101e58b8b8b0c522d1a0b3c4890ab903f64c793b7132d014e029818f094e170432280fd137e4edc4f240fd81fa133496e86df0a021524a2e872522524a0c405880d101e43ac0b3887910fa26dc86185e7214a201c3f591590bd21b143a28615080d191628080f52102191436389d510da1224875855c8c8b1b7c28085490df244a22e0c6df0a0246cc3c6898e894f063c02984a70dbe140496285c10726512c894880b200e27922e0c395029e063c15392c506ba1c8c29f928f01b2265c322899e894f4b7436f8501135e44a41c9898c880f5224015873b0e02129c06f85990b761ffa029c18f00a617044d492c5080d4036249915f07ba450a25ec6030859101e07c86df0a021e3496e865b097a101c55944bd81f21b7c28084bc9353063c02985c1258a1b7c4d4850128ba03e44078787201a014c32d818f080e17043c68395062e224c53549a9831e014c2e092c501f21b7c280878d031e014c2e08395062e2bd44499007135229c22e0c0f90dbe196c280916f28ba101c40580af2186170436f87250a02517440590c30e8a18ec07c87ed015e1e348d980f521024bcc244922524e62b04048923f887a4aa28b7c0f90dbe14043c691b31595101e280945d101e201c40685e710161b143808703061e101a8afc4a90a9e10f4249864d283144162a7915ea0473eac7d982391e713abe2a7843d0926193468b86370c6a447a449c2a706b206940a7835d1126006c81749a9a79a203a449c2a705e2053c1ae815703820b1421b85ad1d5d014e0c7850100a6224c4cd80970726512c40594410ab1224e029850101f2224c36f92dd0f1a2ada449c55300a6) (ReplayFast.packedGroup 6 0x31c1918a85199e202c05780f9253203f456083d91596140c005832300ba16f4048880b087a03e407e80af2532203c3f390c30e4a0fac20983d50a0616f456384071192024a1f5c3f3099e48ec23b43d9901603e40578b04812712942a4850301f2204441a880f0f0e203408f85bd01b6037404980950006224c0a087e30e8618541ec4323891a12245a740fd8fda02bc1369225169d031e1f781650aa6065c063880b01fa0c8c61692c907d6192e26484c722cd0fae803945d237a2cb2191c0c710164dc480383ef09822734281945d174d03f6063880b200e0fbc0b28553032e002c07e8c2d259226dc4ed8b0681fb4dc44d9850328ba2d4a063c9a7199e0fbc0b28553032e002c063849d0bfe304c28c80fd087a193480f943d108a4b3c32583eb07da4d64a068337003243f494d40fd81fa401c4db8b550a064e2a07ec49d02ca154c0cb875101fa26d404c8483015a396207ec0f92276140c4078787101a179c07e82fb066e0c8c091805b14e503f628c85ff0ea24a6c38c84ed0dde1aec216878d160d031e667800b018e401c9b88b4a818f002c66780c7137e1c9496580fc818f002c0b28553032e0fbc0638493087a140c07c87511646122402e86710b7a356c17d809100f611c4300831f89b64862063c31f015e03e494c913b13ae2a143a880c71581333e26083ee985b143c3a8849d0bfe0fa48408431085a13b4022871f066e3342591c0af136603e4582d299157d2a169b8855d0a0626ca4ebc48309122d2218fc9b5137e41ec4c740c781f21fb40579379244a031c1b68b05063e2a124d3c147218602bc3978c2c87df00041f78ccf1646275c40590b1134d333e000800b07de4914a20885513ae202c4d3937120022eb24ebc00100160fbc0578ccf247200044eb89f0a48b026424192a7101602bc60f8b6f247a2daa1f7c00b00020fbc59192451016401c85889e2a48b4a0c667cb6f0e4a4b2c56443ef8002002c6678855248a05942a9819707de50662a1845781ea05821f7c3ef095210f4249864d220a056c227845107b618d418b85e908ad4916a0c8147248a02bc4059371163e44245d85245a48a48e44d64ccf80160004a208483254e202c0578c1f137a333c564544196b64f0c5df5419937a276c58553bf8132025c5755327815e4c9c965538da8d22e72910c09909064efc2ae85250a4213140b6922127191fce26487f2a7ff14942ad47f381321fcc23053cda79a51a45db53e3a902205a22fc3f508bd43461c090d0a7b705b40b7853120414f369b88b9e8017129c00553bf8906156c8d4880aa77b1a4c3438454a7731f2ca3b53aba00e202c9bcc48323514dae1d991a90f954d0e27f84f7172d333e28180f90726191c0508ccea357120c04c84ff220e0fd4405845f0fda46aa99ac48128b14bce300871ea1ef02bc86187490e9614c461545dd87021f2c3e990f7218643ac97e90208aab17742aa52cba18602bc1c99021253136761238d9c93af000439289a71016430c4eb52919016156a92fd101023d487e39887330be610dc376871ca3df0f7c1ed84529c731c943a04d6f9ade02fc71c507b872641ea8edc9db1671458602e8a98a2bb0da4a3f4c998e96133c64c4959863a256283dc72526ee409443684c921d65172812d02526ed40c628182ff2595409643680a123b534ae39287488f1b0f843c64ccfa60e05ba591c5490a8e2f2a4aac05b12a92ac61c9863f15261d244368a9ba1d6423485885252321276e28180f907221ba49558a930a4a45724d7d0d72001256637782c50e321c6c2d584df0a320bdc695911c91270fdc08f4443a4be21b2005c00b112605942a98197072a053c153835d0e4614ec18b916117ca32dc0008443101602bc3f690c312b2275c37784f301ee04440a782a706ba1ccc29f916106b20bc44c5810b2532266c43a848d135e09b494781cb132a03cc2e792bf08ed275e4ce912313d925664078787101a179c40580af02ca154c0cb800101f24a642818395029e0a9c1ae853b062e45841ac82f117ca262c65b89590dde1304279811113ae4a3c0e580d901e6161c2e685cf023e20c438e805b010e409435d8a6b1536333a4ebc395029e0a9c1ae8733062e26bc00d92e2935f0a9c17881c11316055c87182c492b30e541538359062e0bc42a9875724f20f3c06c80f5209a2bcc94882c49127002c0008443101602bc861889320b226ac4d7884d1319224e000800b0886202c86180af01f2224c246905925322ada449c5030002002c221880b25e603e440590c30fda02bc82c889300a2017402d9299156e2abc530826d0a32181455883f9091e10d2221d00712b2269c2608443091a27824d3d2a7091a27b24acc5032002517481884c117a525561818122912703e44078787023e1eb606c928e8b7b03e44078787101602bc99a40c7813209aa005c0c7001509ae28180f9101e1e1c40580af00b64cd2063c1650aa6065c1ca8cb7062e0a9c178814f06ba1ccc39885bd000209ac06345bd862e1d443779113063e1c7c36a907a84d7202c3d68395054e0d6410c831705e206cc0a7835d0a7e00049628893251e16f44ce8989012e0e4c13b826a8b7b03644078787101a179c00080f90a06047c02e805b15522a7c54c8549093a16f2443c39326ed002e00081650aa6065c0a7800b200e031c3a8832f0982)))) (q (q (q (ReplayFast.packedGroup 6 0xc14536828f15ee176456e8071031104de3b69117077e0ee41b6813715ee0a3c53683050bbe2ad456e81070a36445209bc6ff0bae1aec2ed85d914da2b740388c2f0a3604dc81583e1097603642778aef096e10d43fa8479091e46a4573476da22e1aec3b693d913311db62848307156a0e641ca8a0b0eda2b129ecc3bf274642e456253a3877e0f049ec8afa8edb1b7c3b693a2a8ff0024158540b8b56446415b8162a22f500c88b940aa8eb3f5437e8fcaa8170efc1e08ec0a8070ee41df9402a22f2bec1e083b928ea2be438c83bf06ce2b141ca8ab5222e26641818a6d0c0a083ca058adca8eb0ee4a3a8ab5060a0c1c536899901d644b410082caa8eb0e54562836715f551960bb80ac826304c4016820b26b14c560c69314a437040c0c58c62a41b191c04d920d0e89485631e921524355136281912897db0e5419788650dde0a9c65b91130e3e1b540a785cd17d9512e1cb818507a115b63aa856ca8930c1c89254418eaa4b5a9ffc72906ce4caa86cc72521b1479e28091e6907f2a841d946cd907e1b329edc4cf08c94f361b2837107614eb60c8809c80af015c8bd51dfa3be165258bc491162d4e360c390b4a7171d3c9c053898a2a4e060c38568a6db15242818aa115094d7600590b8a67b145c2b350db820603ac19a90daa64f40144054849800202722eec7cb0bba204c86184c710914c961cd917e873f0e7c8bf5307821e0b7a975c0fb060e0482856c2ff21594b3e36f830d215d4b2e7e88eff046a3d225dacbb5254f269c4055273870243dc8c44e838c6e165254ac6d50b4e1c623efc3d50fbd20862e68820930b2a544c289cc8b5300140d84427884e16a23ccc7990331385670a8ea9264a388270ace1504b2099c7414e159c2e095c70a5251816e360a922c00f000e01ca770cee126ba093c11c8d969fc71a9c151457385a215ca7eecfdd1d8a158c7f14a8585fe2a12306c2ff25d516a62d4860ca25f141c89752439016430c94952418292060291ec1952701037e06680dea477352c2068fbca44b0a241458ad28023004400b80aaa44319943358ff6a43318f480245738f3a1ec49c4857305453e6e7c986fd1f3548568988462a3d3051c07f838302e10f962ce881507ca1f6c3cf5181841604cc039516f8906215262bc28d156d20e662b8838a2db132426884168233141c2688119082d459e0759312a2b705248b64157872a055a8abc1d7275943f62a8814910f1434684290c519514216280855ca00b1fb486184608643063c190915a9dfb11bc2398401014d3bc601d82550371367602181f500f1333e0a4817e98af315c667823d047e37ba667cc571baa09249b64c57849609341208dca907320e462b8d99049e4db262bc2451b3920e67788da304863bf216ec6e905b9131631382208313040c0c4902a88bb20cc41c87ed21d6156c2ae8521098a11723f1c48b18ad132e24491e888b3132c22c87e288c3118c23084cf2429321e3a5913108c930a6323837f04f242123f9c48313ca202c9ff87f296ab05bc0b684d109a614bc298846522621d32591c48326f2230c539c80b14e52c160c9856885bf061c80241f385be07ca560c40d07c907ce0f981c6866f0cdc6144a8586de455a381c703058d275e89f8cc091930e0458240939192024c0c7800b26e2401c4eb92830a92401c9398a8493af2ceca348b3e9193202c4d3800b0126063c464880a908b2b04803800b0126211424184891646275c0a385272799275e24189d728d2401c5aa4ac1908a024c241848916462b041b98c2d902e2d6e3ea85c09583205c3ea800b108a120c049818f15812c8e0c7800b167a2dc4a3493b722dd2a1694b855b26e215249218b8a908b024c0c7800b108a2a14591929716b62ed60a3872f230215725adcb5528d24dc45a44b239016269c40b87d50016024c0c7884515832a145608b5c960b430c05793da9583002c049818f28ee2cf2542c38b07022cf24edc63d168521164ed884507164882422c9db252e024c0c78845001648842608381167d29ce0b7816d09924cf24edc80b015e307c0058093031e202c4ed91a893cb1fb4057924093b70e04464c0fd1579230e3c993070fe2131423147f38ab6157429087f290ab15242ad48458126063c0058001118621140008093031e002c461838b028e2e0c39790d321a2151c4058bb526e24e32422c38b108a2152461cb4516b6224e1c08483235221564059220908b02bc60f478d822a024a20cc507083116f6242925082af06840ab45278a92321a22fc47f0a4d101e23f922487df230c22743eb865e4a6a1ecc2870191031e27f80c684d7133c3a640c78912026422f4093818e024c13592830e5e0e2c4d385490a8e202c91083d913ca21544ee43d99536400443687490c7650f45de426b8126031c1354323901a42942a4862884d74a0c4d3854910164dc44ea89a710164dc4941854920022eba049c0c707de024c00583eb04d626dc80383d9101509ae1f5800b04d612345af9007101603f4563426b8a06002c2ae880b01fa0c8c80f8091091e0fe428185190b7a09ac02884350c0a298a191c00b06450fae005885507d60c8c4dd89b5137e02642a4923d25210fae246848316b10c8e281855d101602bc3f680fd158e09b456040938016031c1918a851016024c1ecc98f01fb0e4c99340938016) (ReplayFast.packedGroup 6 0x40c88a44618c7a118404c8b54a1cb03ec872535f8e4a0d941ba92b3a29a1d2293dc31724f548c61fa863d01324acc938445f88be1f842959270a21b14ac3f0510b8a0e442a3f1c09908fe0fd407c9231225d05c607c80970fc605c281ec47f221929ce283805d2219135625284d4818f0264063937914e509a69af82b1059600241344c0f981e0b123f1d03d0fc52b060118ac0a86b005400e811323ed45ce02e83f5013611fc064917308c5461607585e880c301848c254338a06440607d8954892f125c930460da2021832a13cefd015920562dd85e310461e7412e8814a7b71a643b043e5881a008c1f24573819a15ca072c62b279900ae1f3802b0962039288ec20b052143ce0fe911c8ee7018c8798772a79b4f346c38d8104723642747c5bf0371341e68082371a0d30ee0178c3a9cef4f6c73b82491d1d4f6e11b82331cf1495e15e81629d7b07fc38c4e979d2e08dc75e4ed79dae495c76953cda79a3a6411b8ebea79b093c11d8e8ea7473b7476a86fd1d6d4e161168e8ea6df361c1158d808fd752442b740e58fd603929b5c40500e9038e258802b019a038a8b6d16d225d4cae1b1932aa67b0e0487b4fe79ab210347f3532783224cf2230c79710de1e4c3f880990c7a118293eca7d06b6448a93ac5190dde0c9c93a5273898e048a924c30d24b5412e1c0904aa40f0e044d38365231147d60a38365219547960768511027547561fa847f08c5469632391d4a2d71cbc3a45107a64e4a5a86fc4830c8e48343a5852326dd42a629693da9d67140436f852d0a424b1a754c0ed1901315e13c830105420ed25adc36528c60eca59bd033002a006c0554b3589f62cbe36286df23492cae31f8ea8964f49f499f4b258d8a42a258ec355240d2c5e8b5811c962718148d44b0988fe47922b4c7530a2a15a208cd1f501b2047408f86fd02312ade035813a94fb025c4d54a1b8dae44e24d5c39302d923de04880b503020db41d940cb80ba032a431c18321b505f60be8b3690030dd46548b5b10dd0ede07c830d10c50e7e40380ce82fb05f45978801102e1f549d18b13156e51da0bec39f135605f49d18b13030e286c07c828306d20e0493994770c761f2c057816f0122026458b8b24873f05f40c88b2f0306286c1cf800b161105f69d18b1311ee2cac1db8b350ec229f475b830d1356040c0be4a7da7462cac5898b2f1002205c3ea82fb29090ede1db8a7d066605f459393a3165623dc1db8a7d09be13c408189ab18ae017458e86052491315e9d18b2b0eba343a593d3a316560edc53e817d09e2137c589875d1d6e1c7c1078b2682fb4e8c5898b2b165e200440b87d511ee0e7c584814f249e05f2595d3a316262cac55bc37f156d2cae392836905060ecc3e590c30e9218ec8b48b250c8e2ada47bd3a31626286c04e8b3505060da447b8b2f0a2a159c23c849107024dac59248f7a7462c4c40088170faa3acca3b43b7a7462c4c1b483b691e71e1ca1343b7a7462c4c144839f161223cc59788f713560c2402d83b70f9e1e1c08e80d918ae2cac27e812321d203e40c38a1a98af07449d18b13051226ac184829909820cec7b348f7873e514c58448f3a7462c4c1448801102e1f541d983b706da0c244d5917f1d66286a400c54928ba401c883850316562c74a3489aa873f4e8c5899385073e4e8c58983651002061c0c18b2f1356152428188138ab250d440b48019002286a0c4c309031120060a3839f27462c4c1b28801135606445978549102650ca400c14727462c4c1b280f90506432a1cfd3a316260dd41cf8a1b0b83269c3e585c0873f4e8c58990df166a315c59785150ace11e42608b2b067a0e7c4d584fd06ea152c1b2872911ee23cca3b87cb0f9a1f3c86190a50fce1e1c8e587490e7e1d0426984cf0dca1b9c30986c9100246744118b1d00ba105c89783090bc1315e86f8b3509822cac2a593a316260d9427b8559102e1f5462b938586e22ada62bd3a31626315c1d950dfa7462c4c1b287290dee437c4d59481165e451435d86c52709437e9d18b13061a522459586c521be21843ea93a3279a2c4aa44d3a3162602748ad8a1aa9031d6465853cda79a2ada1cfd3a3073d1dde3bb87d2a8071324a2e53d9a3424ffa9d1d34114361fa44d593a303261e3459753a3a682286c3f489ab01f24f6459790a1166a14248d98b09233a43a458e80d900ba047c9d18782a7b34d0450d87e91356140c59b945d10164e8e07e8ab6a70b44e4595526b8712191c397874ca353146421a519f88d619528cdc72d08a5461e1c4839313ed445e0d381a305e12b062ce8ac0a22b060c81941b983724e142f04f4f8dbe1d2a693cf4f081a349a860cfd31e92097478b46f98a9e1be284ec54b0d8a4272825c72506d245348f8494186e22502815d1870ab14066821861f20ee089276fc5db2335315e13c8c56985f360c0598d029417162c158489184763b7a3b6c5791121182634c82968bbf0e6c86044b78e9e32c2182c60b0c121bbc8254137a7462b141ca8ab5026e2be488b86bb077e0c1457d86d715de152c53687e9133251cc8cf4305a7462b141ca8ab5072e282c88b828f15ee1aec57d87250c5e442489d852524d5074e7d58eff03a63c5a0c4c05b09fa40649f04137a80604dc4cc8307156a0e641ca8a0b278e2b1209bc76d077204dc5058399156a)) (q (ReplayFast.packedGroup 6 0x23b24a4c1b5123a0b644428a73128a13f445e881f0e6e25244a58b2f108e0db41bd88a7260e23b255aca73128a152c8418e390d8a252c4a4c81f0a2a18bc4a48ab38e9e443a539c3db236e207a45ec2d9110a06d448e881f061a252c28a82ff11da1bbc31488a7131a03dc18488bd25e6252446c8a71909a265e4368947a11a4a6240fc2d9110a06d448e858d0b22251c281894f28ba202c40790c3100e3304476881f128a265c45389991296177c4cec73521f9266618686df019d265e46c894f05b222144a3850328ba03f4405481f85b222140da891d128e207c453838121ea13044a5481f836a2474655894f05b222144a3850328ba202c8618cc111da1c94087881f129647c41bf88d8903f143c37791f685b30b644a38191132e23b440f88a7237a42e4482499785b242444a3481f85b2251c0c5c18b0e07040c59b42d9929e1c0c4a581b5123a212445382d922fd1c0e4a781b5123a1c0c47687bb9956300a381c3db182a251427b87ba8b7b15440aa8878836b253c3818947103e252c2de81b522f21c0c4a3881f129616f40da814f217a207c4a589450e06251c4cac50116491c0e0da881f12960f6c2c8857f032643a406c91d10dbe31244a292db0ed21fdc17d836d12920cb63aa83d0836b253c40f894b132a23b4371801d0b220ac41968885060e265c453818522b62514a38894f103e252c4a286c50b2215fc36c899511da0074158832d110a00342c380150e060cac45e81cd00e6016c0da8d1c865b0f6c2c8832d182a03ac3814997932a23b407f8905103e46cc4a54995929e26544a389050a92435494188a6932b4244482881f1296221486a88a7105e253a0dac1b511b126362a6851523ed25fe0559114903f253c26089452142251c2a3881f120a25fc45390c711da0e545f28c03110a42c440580fd11b125fe40f89052142251c2ef8c7911da2214374944d071e236240fc4ab067a207c45388738aa2219e0a48c44903f42849e189468f7723643cac38f23691b1e37786298aa2043c8fb45bd80a6061445343eb8a7614d427943bd89fe463a1ccc0f914e50d0e377875e866f416c87740a5830a0292191c0b51ca103c601981b0814b02941cb8399066e03c49cc834302fa2aac559848d06464a5a1a1c36d066e03c49cc81d3014a4934374886d21d60fac1de90db15fa0d0c57943eb81e20cdc1b6944c877b266c4cb8343891a4a5a078c33701e20d0c2a58aee86870db419b80f1014a2bdc1cc8ab50dd2472c43390a5072e18a456241d381e21bdc1a1916703a50d0e1a18337072e0e641b685010a920ef4555848d0dd24e521dec3370a921404363834381e2029419b836d15ee1b7ca26916713350cde9cc80a515fe0e5c1cc836d066e2b2c55d8af50e5e1ba427b92ee866f03c457d413da18a400209cce971b1d03c609c919d15c60db40788139233a04f40528adf23e6219c8528343066e2b6a1a1c36d01e204e48ce813d014a2b7c8f9886b106a40fc23c849115b218f43a1413d827246742b48ae0827304e4052839906da04f40be8abb0686428455c4343a39a1b7c89f83bc827b029409e8aff014a04f4078918310d2201c09c90a115fa1b14805881d133504f6078918310d2201c374813d28920d0c8508b00827b03c48c188690fce201c374813909f20fac2de85d9224a0bec4cf8517027a0144245917528c22bb22dec56916010fae078834323050ef627c85d928850d0e078813910ce429419bc54b0c5106362de917482734e6407880a507322bc45598139103a265a09cc6e9230621a4403944921422bca078c0a5072e0e641b68aab158e1ba409c83bd0ea62b2c56491cb10d2201c8ce8abf0bb214143568701131e1b1408180f1158504e61cb8399155602945638b050a2e1454289898f159241e455f4137816a3392052c0a5031a5102052c185072e04dc0528ac527320e5c1cc836d1586151c564850115561ba45658725289a1da459792c7131e036417d848918ea146c55f40a5a2ce0292078c0f10271029609b839906da074c19b899f10ea21cc4ce92ff0e5e152428092c7090612244ca8993203e4c4c05180a50f290cde1cc833716022aec40f854727322bd219bc39906da0b648b68ab885b30db48f341d387320db455a8af913324cb457d4137826e0b640e9839715950b6686d81d3072e0e641b68751066e0cbc55d8a71133e1ba407d943300b60c0c3c18d051d621eec92282d9043e0d0c74641d3872e0e641b681d315561ba4a2690db131d074e3a8833707320db486d83eb0dd24934a26886710e625fc852836722b21aec3a88337065e1c649f4940b03a50fae3a88337131a2984a26805b0db6343c1f5807aa20f517426391ca826f1d4409b9106a65b14241838b2f15df4e64577516d8a0646d288cd1712231441e19783d2a11f120431e910684f709ec95948f381f623ca788c37b01f644bc847878291e7017428382ff11e6048a428c28d06f63264788484f886a10c41f690688f130fd423e863d265a4822308c05d0bb2122c892884f10a218443c4916ca5e71bbc19392f2a803043c0c390329e9f1b7c18694011e9d4a2e186928aa1774cf485d54898a2e1efe3aa8b0485bb03fc3df82dca9030dec89d82ff1e214bce28a874f25e546264d39188a8d31214a344c99a1861fb431e8485193151a61c08460a8c7) (ReplayFast.packedGroup 6 0xef49178c21117e0c2c144925a88b30f6c00683dd002a144c1b784a108b1062e08983bd031625840da818d0742255c803880b21861cbc1ba937711c1062e08981b5077a0634231888f245e25940c594691161118e1de8113031a0e844ab89690a96118c42b8861015e1f5403e88b1030e229c54288fa88c725a41b2872907b60f7c3a0862b093611321d7c4a324b106361d78945077a2524381818d030e044c0da893f07ea11f4482863d10d221ac3c387f108c6024481988a7031603dc47d888f05fe44ba0c6c703030e06d4453818b06ea32a431e886910d61f9c3f88835129e0634441494f8c7a0c347a7885111d51c0e089893b12ca1b7c28281b507ea061c453817d06023c44381888c929325141de8113036a25244578965129732a4436908d183d25261de8113036a252449f88b107ea11f4482863d10d61fc49504949877a06d44a488a5195218f4434886b0fce1fc441a818c92930ef42c689450b0e193c0898607036a25242ec81b5003600540548c36929332a4435886d0fe2423491c8883264e11e41364945875e0f6c1ef849f089d18a626f8628875f0ef408983af100224fa49cc3db110a23ba23dc09b11c10ebe1d781b508f613fc1de81130aba205c3ea894121a2238242ec6990d1e2172462cf491efa08bc7e8488581ea130a25ec37126550ebe0898961036a0ef425e83af0f961dde8618ca8875f044c4b0801b002a23740558371075e0c0447881070eee4454455477799c2258a25ec47f12c2222c186805d11ba0dc413c809b290e1ddc1da445980e610ba1dec8bd022624b40da88a3013250c21d0c50d18a90e162858c54831b121428285d907ea06321b7c3db07ba144c25084bc8227044c1c28895022606d422c8483067a140c2ae880b134e23b445a411382260dbc1c281b508b215249418591067a163439a84830e5e003400e801b002a43f44388ffd0886202c44d90c307424b24457929311310e860da848321fa21c47fe880f0fce202c00a801b01520f6c00683df095601d4452805d077a22143a88d5b07422fa42a243a182820e8433c86be910b22940da83db0b1a161c32788af094618f47f3411388b2044c19e858d0b2224bc39a8549250643f4451445986de258c1b789450b220cf42c6873521fa1162052c1b50b1a006c2c38015014a026c32386590156073c4624459870a0dbc4458113124606d4006801b002a02a44558099183e11643cb88f110de22140c4895f259201d41358938831302643978188928b152c2608950923b03e43c7d02511b913560558cce88b31ba407c838b028e1cbc91c878f0f2e21bc3a684590982312c26a8950910b0e2c3a89283110a257a462ce431c8a0b4471648b3984e3b8243ac10310e90e163f4838490eb006c00a897e870b21d41b78113036a0f6c49184830e5e1ba41c28c15123e13dc61844438886460a43ac51d06de044c0da801b002a1fa449188e918061b1c45180a901264f023ddc49d182512de006801d0036005445943a197ce33fc8958d6286df044c0da836f21420cf41d0892f0e52153460188e9013247a446c892b031312140c4436f82260dbc850833d074323b4451436f828e044c0da809911b24284440892b125e03e42428729031249c2135c05d19fd06263cb886f0f261fc431e838b04d6118a089c113074222541b783a10312153460188fc86df22f48de836e8743062445e836f022606d41d08365028e0dcc46c90f111190e860c488bd06de06d41d08365028e0dcc2a68c0319621d3c878817c874322f41b78147221106260c48113111622f41b787bb189d0dbe0da81891156044c43884b7115e005400d800d003a1534601889b06de0ea419e858d0b0e4c9c23c864f074218f47ee4189836a22f443a88c5031222d2482c375110906261b981b5117a21d44628bb5090206244b348c58e5215244628373028e434a462c00d003a006c00a916f1016430c8c187bb113521d645e8113036a21c4462854910ea156e9b989050ab521d60a38373101602bc0b680a110e9231608988bd10e20dcc4628bb4920b220c23c848118262232476c58d0b222672462c1b50902062444648a7821e2cda0c4c1b508f611e46098942822706d40c488bd06ea0d9439490ad0226231445380f9028e40941f188dc914f1ca41ba88ab0a06229ca2e48c5831206d445e88c48227003400e801b002a044c44d86db2585231616c80f7118a236628a8ab2918b2314457863d051a4d7a462c375050647d245ec591067a16344ce4189867a16342c88189133a22d2453c80b21864ddc44c48858e5e18f43a4418980fa02bc40584c10312258c803895a831306d428a854d098201f43cb886f06e6059408a872f0e92221431e943512b60dcc07c896725e6062446248858db60dd43a348798166352a089c115001a007400d80150226263443c889b26da22aa43cc36506e6051c84383e305fe23c242ec3db07be113240fc54d029e21e20dac1b5129d18a6055903285b31bbc4c641b5903e0b6444281b5123a22f45398945120a215c42e8861015e430c40387d519822664476894b0dde14544c6862901ee229c1c0933d02de0ed412c88d8920b06d448e82d9110a22f448288a7283a2362482ca73128a1c942a58ab512921cec362894b036a247416c8885103e0d94482814f09fa22f42ef818721ca))) (q (q (ReplayFast.packedGroup 6 0x16342c3857f21fa061432787230eba157440590c30c721c14381863d1fed1c160be90bf12551c0e2ad862f11f9194e19c87bb088743f416a801b002a110c27ac39708f702ac98d44438afe163431c85530eba3b64072835306ae483a19cc015003602a40da84830aa60034221807508f613d42519263067113d624184f5013233cc02e894320f6235a27ac8a500ba342468787510d32228c1418d0288f7003400a807505aa006c05481b50906154c0058197114a017423d8751027a33fa23dc1b50b1a161c32784a3115e18f46ac444385aa140c0da84830f76110c00588af10fa18f4405813d2009110e2c682d50f76053c00a801b015206d41ed800d0afe0ce404c86391c3e057470d82450496385c70982c103620af461d91c68673120c457863d08ba1d0c45a42d5814a06d424182d5121a0ce448184f5101e1e1c329887f0e06227c23d84428e07140c28c83db07ba1b1c47380fb286622dc302843300a2047c09180d905fe23e44804653836a029416a890d090613d440587ed015e09b464c889f0c530db48bf455b8c7a1ba43a244f590aa244a19cc553036a120c20284a3014a24340da801b002a233c055865323d90b5605281b5001a12ac00a87bb120613d448082d510fe01d402e8873014a06d400d80150152227c04c884519e50b560da80a509060f6c00d8015067221d460a818f0152227c48493c10132031c2a38c031c3246ac16a88e689eb1eec48182830ab613fc24184c11212151c27a887f0a3a176c44f917f21fa1b1c1b6872325da239a2edc55b10160264464455ba2de244a27ac8170ef2132c04d88ce88f7190446743b9814226aa187c8950ab621dc40590c31981062e0c5830f032606d42c6801b0b0e005447080ab0cb2026c988430f831616442bf83850db225a40da858d0036161c00a892d11c202ac32c809b0c8e09e47268e651cc638fc3ac87370d1e397a0c5c1b508f6006c00a80ab061e22c40c5888f12c206d424180a5121e25a42a48ffd1016430c1dc863b20090ee64b4916511f60ee40c28cc112591356323838f1ca50ee61dc8e20861f06d41878960888703e404c848311864c62187c3b90fe5062e0da83db031622c41878961090630544ab9297101627941dcc64711c10c3e0c588b1002a006c054819111c206d404c81cd8b1a161c32c931083170294487801b002a062c4b080ab2435062e052890f18f224b40818551031623eca08837b09ea46d44b4418b814a243c0c4c01b002a044e0559164814b02940c58113036a25a40c489610a92073445890d511f6120c22141cd814a044c0c4896112d2062c0a387e9111e0f8c1c388e0831302940c58113067a06d42c68591095615340e6948912ca1cd462290fd028222c404c8189071605b20e6c0a50226223c0da8113014a07344b2818b0326467449f847d0a9a0cf42c6859109561cd462290fd028222c407c9230839b06340c540a583160734052818d83265102052c18d061e222c052830f036a1b7c91c879710de49ac46e430f814a0634187854910590c3e44a838b21e907360c680a5077206d40e68481014a4a9c84241cd839a02940c6830e877b02a404c8e2287734f1c446430fa78e222a0e6c0a502260e140c685910afe1b640e686df2586222436288948617254c362896680f30e142c8857f0db2064c1ed800d002a3b2c96a860727463b5419580791a1e261420681d38d8a250a0e6c18b031a02940c981b50b1a161c3278edb0dbe18f4961888c831b06340528165031606d42c6801b0b0e0054054864f0132063c61a8e20831b062c052814702ca044c0da801b002a0e2c0548b11013252241ed8c150b2215fc4a886d912c61b141b38e4e814b062c0da80a5117a0634a4488ab09060f6c60a88a9291222ac2a384fb0e5e1b7c96383891131063645e8871116a226445e86df014a062c0da858d0036161c00a838901621964323809b289a39943aa88aa82f33cfc793823d1dc5029619e84ab014a15344338113031602941c281b50b1a16442c3857f115e22a445a86d90d8a05e445286070bb2193c31e8ff282f3064c8ce413d81362262052c1b5014a22ac4578481027a225c0bc8871210a0c3c2ed8501101e201c36f870482f312041ed8c1511524a5c40888350c7a3b7a09ec0a502f204f44384179836a029445588af0902062c089818f1f42229430384a30bb23b3209ec1b5014a22ac457872f0c7a04f490440a58316061400d801509aa16342a8818b030a43541858113014a161c00a81cd031a504432781d302f20ee470a40a5814a062a185c18b0656029686a833d003a1644158801b002a02ac0c290d5036a333c1b681d3014a120c18540a5814a23c2185c6df1d66437a0c6c18b030a006c00a86288317062c1de81b512961d04185818b031a0ef438185130eee229c457828d24b60c348a988708eef1c0c185818b077a061c0c888af0eee21c2381c7410e060c2c0c583bd12be22ac14688a703064924445474183160ef40da894b0616062c1de800d003a006c00a874102fa226c43a88770eef0a3492447418e060c2c0c583bd06021d04457895f0292061c43a888d0a1203ec3bb91348e830ef40c5830110a206d2394c30107690c2e1858703877a062c0da848321a10c2e0c583bd0616063422c888b061a06d436f846398522372185c18b031a) (ReplayFast.packedGroup 6 0x406c3f18902815702c400e80010205003600e80b1014a044c05580c7003a059405886f7014a06d42c8801b0afe0054054800d18fa065448489130db24c3a006c9030132003400a887f00ea09aa089c113121502ae05580a50162242c00e811380a6040e00e8165036a006c00a83bc8157029448680b10dee2c140c985131206181c986401d803a23b40e980ab003a02c4081888b12c6044c0c290d5201e23c426f86e3060e31544a89471003a23e4089c1030156258c05881d311161424491830d022623c4371813d031225444eb80ce8313258c1ed84c30d76275c5fa413d911623c43718923061a258c06c92db01ea2542089c1890039040e00e801b002a044c00e815503a602c437b81b5027a137c0c3826d2702207c62a85670e4611e43ac931521d2024406c8103112a23f44b3895b0a1218f4252878107ea46744a1410385b20c2c08187f711110c2e3fb88ee82071424183863d242a4ca41fa919d02050b6636f817d0616254c44683070a96451a136c01d027a061c26f947c827b00740c3826d003903de3f788690f1102ae00e80ab10ea02c405280f7027a21fc48190d51052239a16ac2b70572130a07bc13d0162029443f89130742242486a92a311cd02ae00e80ab014a24040da80b10a020b542ac880b218603da16ac5491225074e43a801c81ef1b7c0c588ce815703dc87e87230162315426f8501036a006c00a848301561574920880b06da430c8f840f7816214040da858d0b22161c2bf85bd0e461b7c0e982d512b6151c07b88e285ab02c436f85bd0e4614040da854905aa236c07bc37f01ed0b562de872305a9074e05885910dee15fc36c85530eb6247c49786c503a6234a16ac0b10d8a152436f85010ab2479c8a2880f07560e7a0e9c1b50b1a161c32386591ff5062e323837f0e95040e0e9893681ef120c963401d816200744558501036a22d42a484830aae202c861845d2415007645a8385016203dc45180a5113e06d445486c509f6164437b857f0db2207c391801d08ba4ca200ec00d003a006c00a8301061a226c8a5887081ef029444f80b1070a064c45490e9116a13ec06c87690dbe1fdc1b692d9115e0bec19640c78a260f6c00683dd002a15b41b784a1085e065403940b18316031c85080b10206031c0da818b0b1a23642c3864f116a22bc451863d06d222d4457858d0afe18e43178fcc816302c40638103031606d42c6801b0b0e005407b82d50e9e24ac327863d015202642428e5485ab03dc0da80b101320054081801b0152031c0c588d9036a16342c3892b0c9e18f473240f78316428406340b18316031c16a80b111b2259a058c7250702031c0c580b105b203dc0da809902de1e5c437874911b230d216ad469036902c60c580c7036a003400e801b002a02c446c946911e9073e242846081630de407f81b501622394660886d211a2f62058c0150b0e073c00d810301620de41d481b50b1a028416a839d044a38ac719825d0cb2394a16ac1b501420de41d480150b0e073c00d81030162031c2c68659074a394c715825d103e40bc71940c788c6031c16a8923014a242c19c8725020622ac0da84b706da0e5446e88f1014203fc37491dd0e9912de0638463020622ac0da858d0036161c00a80a90132237432c83931ca5118e06381b50c8e237219cc0c712c50b5606381031156062c0da82d512c60e043928cab1806247444542d5915623c407f838112c61c943c74103818e0294081890b05aa0ce444542d585aa031c08180a51216062c0da85df11e21ba417f84628207061c16a818b11da145436381b50b1a161c0aa8103096e196c327800d002a467403a863d051a12141ed8ec91a1a156c43b888306f6103464c91768ab7017447584f585fe214225bc4b7206e259a25bc3a90e4a40dc0be888d0e0a0bfc07d90c3226a130427e895285ab062c16a90a1096e145436380a5036a2404474892b090a24bc40f87230ab618f4a33886a896f14549c542d5818e248c0c280c7014a0b54485447ba00a4a4222ec6471131110e33c86771c0602d47c7430f8b3a478a16ac01b002a13d2081c10304db006c00a830e839b0ddc873413d803600541cb818508f5031e0c582d504da031c0058443018e06d409e88af0c7a063c0da8483115e11741ed83df11460a34929866e827b1eec45284ff027a226432391d50fda202ca2e84b6818f005400d8443015206d409e8c1d180606d4063813d002a006c05481cc818f04f444c88c709060e4459180c70c7a235c3dd88de827b026409e444385aa0ce600d80150206060c187c0ab18c509b60c58339036a120c16a865311124a5c40587ed015e151c00d80150e060c3c054887101324de41368e2311920db4446885d254a2202187c1b505aa194c44485470e06177c221830f0eee2202381c00b10e206142ef830f1101194e1ed87028673062c1ed865306721c0e07a8c0a86730ce487e872305aa00540da801b0e82044c0da83f505aa0ce438187f326e11c0e19c870308851fce40b87d50a061ddc3f988fd11d251dc1bf88c68fe7203c3c3880b01f644bc3f982ff094a247a3f9c0fb0dd21fea3bbc751065e512a3a0c503090624dc4a192971016203c86187870bbe23ac07d8955236a42fc2ad88bb06da246449d828f2549194e0c583390a321eec36386530e07140c0da84830aa6)) (q (ReplayFast.packedGroup 6 0x17fc0294587a2fe263a2b6c0a7199515861d9855f8f961f4c185d0c321d6441a136c78704da0364185455ba29a47322abc223011a08840ac854485fb130c81d830905fa26b2198c331156d130e261898320762622261c4c314ea0c1c54844c385fe40ec53f44b786fe0e0450344ab8b6230ec225877f208a080c21a44a18a1e0fc224cccc925f213dc27e89e88843108428f43459f6e3e7c1a28f4884ab140427b8bca837300ec2df8255037111b624891a688d730ac8e54469866617ea233c39113e5118e1238cbc88bb090c662425799aa336437e8cac836f095c0db4459834a12b4255861f0b621652214c1db08510c963e087a084a7094c8ab42ef8c3247820ebc46b0d0106ee2dd859b03d61bf482f41b783ae0b442e181b681c7038c6338c7104862fda071c2ef188614f49c780e305de310c25484e109ae32141a7832503a207c40ff820318ba31b463d859b0dfa06ec3bf8435089631c463f824f17ed06ee63d85bf17ba00e41778c4318ee10342f288230f3a06ec16882b718d50c961778c43006632145ee84e109c6135c82282bd036231dc63685ab18f61c7421986fd03de0c92071c0e318da0bbc621820109c6135c22e82c1190a30ec9d785790b6231ec38e8c7118fe1bf439b84591551117661980e318da0bbc62182010952138c26b8c3b275e41142bc85b518f631dc642871d09621bf454f845983be4f4462e40e385de310c10082bf190a0af46198c3b208a16c41598c7718fe31c4635873701c510a62df8ef087d7101403d43bd8b4e1a24305434f8a7a0582192c40d15310bbe5fb824918e10bb62e193a50f921922171c22b1bdd0b8617082e31b5e08e46e542e3849e08ec79042e19baa3cac11b8f76814f029c11f8247045a3b92053c0a71b4608a46df40a7845e09046cb407589fa2faa00dd00714a500561df8177074a006c0bb8015077e519403a80a70ac610a4347868305c214fc1a9864d1dfa006421b8291035e22ca170c01b029e10a4341817728ca0efc2368be1011a11ba0e9c5790af61942053c01b02ee0efc0cb875b0a3a0ca4075810702ee0ef200dc177077e0e94a3281d300360efc171401b803605dc1df8197064a04b422e906a80370efc0bb81d30036065c08383a3029e5194233854f0a8a135c25b401b877e006c148407582ee0efc1d1401b82ee0efc03a81ff03e2006c26e84df05ee0d3c1d1401b80ea07fc0bb81d328ca0efc14b8499032e041c1704015802a006c05342e1896e065a03ad46503a611a422c807508c60b8410982ed05de0faa231c17703a60efc26e84df0ac2065c192812f08c60e8a03ac1d302ee453c1df9465007e01d409a817728ca0efc8a781d3007e01d4095810723020ef203ac197092a01d2171c499052d0b8617082e307d511760bb83bf074a51940e98499032e041c1d184670a9e0a4419283bd029e135c26e84630a89074e0bb81d3077e51941d183a508ba12840cb856509b6137426f91b9054e0bdca378087011233f423793830b9e07c421b82c50b5a22ca231d14f069e118a250c177077e0e941d182a7094111b62a784e108da1512250c177077e0e9422e84a1020e12de07583bda29e04ec1de940c8943041c0bb914f09ba04bc231c2f7077a51ba230c087014d11761df8177074a0c641484459a8ca10a43458697234d10a61df8296877b003c00c801b208d0d461a983508743474c6e7439f812e52321c2c5490a024bec905436f881a355a19cc3810bb90cb628386708617142497540e38b4a038a055c507015509ae00d826a85b300bc6ce41d387be074a14fc505223509b607d93d2838b445c0e2426b803249da0e9d2f7001906d63a2913123a906560a3928703130e1c9ec413d828e15241b28bde8227044c09e865703d607a468d413d8226346478681ed1e25044e089813d03b2076c69f413d822634bc0f08f688227075c0ef81dd1a6d040e3778756818f369c6eb82671ad502c638484288153293452c86c514ad029651c8a330d8a28da03cc37f21b1014e27691a8803b0e4c812400d814a003400e8165016206d400d801500f2031c054805312c6222c07c86df0e4a404c46e40538a02014c87480d902062c9408991791111044ea36880f0f0e014c87480d90a022c9437b85910afe474414f92eb05f624e4890839507a221743ab41038a021bdc44a8099090602ac70e8e23128612743ab40c7801a063c85c4079801a514c00e80b100f20032055c47f246501e60b286f70b22161c2bf83850db2064c93d86f50a9a50d41ed83df0b1a510431c844d0abe01e476e40a5803a059405886f7036a164400d857f002a0294055892f12460e1436c891f0d8a02a404c8e670eb2127c9938e5708b211fc48c40ab814a007405880ab28f6258a055c01d01624eb400e80b128f650b444a40a581621bdc2a9801d02ca06d400d8015000202a404c875b1c450036058800d0156031c37b80a503261d5a052c0a512260034055801d020606d2063c0a5036a007400680ab1226031c081c755121641ec46740c78b1a029400680b10dee06d42c3890d0eae193c31e838512261bdc2c8857f12121b643628eda81570294480801d016206d405585db121502ae48080c710fe0c343f1890308b202aa063c517032251f4055d4691219003605280ab001a007405881b512162404658887f061a) (ReplayFast.packedGroup 6 0x3e7c2d28948847706741ea87db0ec60f9c066939b1fa907560cd87031bea41d41338e50804b066c77f80251ca24df49a640259dfe17247e5823b1e2e07542cf8fd31bea00943cc423b9dfe4d340cd870326fa39446fa887903f608ec2e5c6910529172677f83bd2699165e1078294877b1c0c0cd937d1ca237d4133c68b198a331c05980b71a963f14760820f08560ef466b807b0c1e04d409485c9078a172a11dc0b71f89066e7e987031fa2256c11d8fd10c26255c10093af187641348228fcb0af6165c2da8f171f7a16ec8378fd503360f54728803b04ce18cc0ef8fab057a0acc4a98e728c67066c32e85bb0c264e74747879f10121ff435e863292b73f444ad823b9e9208ec6fa495b9a9637d44a88cc5198e253a4abceff12ab3f441268df492a73e7c4a4c3e70d4e4ae2381cdf51efa0c8c4a487031ef925164a28f7c8e074df438142e785ce13ca4a8c0b31ca1253e043813e927f16c461d492d9efa24b46fa407f810201fc49f8f4892970b4c8d849499efa3f441238df4928f03047e24945817e37d2460c8c1145d250e1cd9165029e4aea49fd37d1ca124ee91d8fca8ca319444b9805f12d5194602d8650927324e404b93d6927328c404d8a04926f0cec7d548eb828e23aa497c3751f6d08ce1198df4925b02fc6a5492b925628d41ba8a2892570e041c58b429247051ca11491fa086417248eca2d2306287a48cc57d0b1618e2489c6270e69243e59f8b450d8a2d1a486c0e51d7d231e75f88c71cf10e3e1c7924c920b0e4c1dc8647252917661c980a1120910461c890fa81ef03dc2ec84109217276c59e49098eaa44da482c647190d240e7b3823f1de924061bf837b14c1059e69880b31c6d04b6096816691f7001c47d48fd84f229ba47dc44124b11b5693f849b2502213a1b9c36d193104f61b9813c85bb0e4416e41578632055a1eec3dd190511a636a846885fb0ea417e45db8e62176a177c67705dd07ce02381f284d7003c13541198a0a046214fc48b053d110e33d8442902b078440a48f586fe315a2b9c1dd0ae50e6623f8398826f4b4461780b9026d227e146889e91e7070417842ed84ce0bb20acc1590882447a478c0b519fd23be9458aca91db4efc507809b149122f604d864706fe09e445f88bd25661f2c267852d282d2266323889891d70dcc865441b883601da088c111037e0bda474c5430de1239e02d8d0491cb2ccc8de8b6891c70a3413c8af0903f0dec40f48b586fe22d2470c05b0612048a46fc43723bd2376377831d0e39236e82d863891af0dfc1ba8ac88ff31fe416248d386ea0e0451548cf870246222f5d0ff0bd522c61bf88b0918f09346c348c386ee05aa45fc37f02d522f68a6818a91770c2413a48b786fe191c0c590a926ed22d613c856091630ea41bd8cdd140122be1ba8eac90e70bfc43948ab88f2032220cc5d7083117ee242863d193217ea3fcc7f9058522a62489142914f0dfc4cd48a5a38219ca3ebc7d7096509ee31f837f0e4a09ea451c63f06fe09ea198c0ef0661227e13c8a0c91370dec479489981364752303c48b01ee1f9c284805d22c509f613e8606912f376c6ba80bd1c05225644a8bb30c7e2b9244ac6470c7a2bc2448c53f0a820d72447ccb702f90f6624583d8911b29f41ad92349113198c7ba487d90fa3df41df8fb690fb0f0c44448518a022142325c9a71016192c43e437186e205aa366c6cd2599222e29f844e91130f2c7b74855a18a2152441c80321ae21f2440c6351d0521fe8448bf490ef011c04244f189e2137c19986010e3921d63718307266121ce1bd8503076221748564871a4864002433c503217e0bfc40f80fb10d221b43c390eb2916048a430c3930c7e43da42ec5231541214643e90cd13511b3614693e28c9303fc32445a18e4a4b3c2a4850321565174894880b101a1b9437390c3214a1d2471c85a10c261b32416c6470369132607e880b220e517443684c9128d207e85f82ff2315131e144830900b60ecc85787cf09a6131c8c64053893a014a3fbc7f7103e3bec1278da0903f092c1268dec8fef381478282491f8d1fce1c980a123491e3e6fa8fd104763d22114c503205505e60bc878f046208a23c7c78f1df1137626d84dd0ba91fbe6bc8ce9023637223e4cf9b1ed916ce3818f7d0b66376a3ddcf711b9e08dc79247038e063d241218dc48f1f05e41158eec84533cfc1148f728f134f3c3c494211ef91e26978822b1de50f761ee83df08de00323c0c7810f1237241228de28f13093c1218f6a8f033d9c6f082471f511dde31286588e9b11bc8fd808d08e11d1697081b08e8303e43c547059e5e1c146f9822d1e8d1c16121822b1b851c0e116822b1be90b8e1718c8f17fa08dc63442e385c631cc1218bf885c708b41158c0685c30b843818705045a0b8a382c7031e86090c6df4703848a091c1178db48deb039475a456d81ca3a62053c0a70ad91b1e10f8cb9011605ea35cc43d0c991a0637790a305f115b62b68681049a2242340cd99046a36ba33cc6ef05f119c627284e305e913a627482f48caf09bc06280b91add194e2bc91fc8ad712442b5465180ba27e2327c48d253a4002324c99710b1181e07e863f0bf720cc33745dda30e4e82233d3c908ce298221dc1050875176e15786b88b9f143c87645bd813646922c8c5670ad614543ac4053a536))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aec25948a58f261e5c3f8886f116d1f161c587c523e5221e35d8737114916f6443835b86b62d52290c4830a0640146a9447b89060dfc23d85230a4216f4267920c966f231411582451ebd059e0ef8166965f4b2c5978f0b04723b9a597c23104963d7a592c48508fe2dda591cb23049609246c84b239afa093c73e4b11845635dc2588db8960b090c11b8e6b09623c9257cc2371e712bd61278f9695e708dc7914aef810e02348178544907739dc9a5883a8aab18bc2aa4ae58e4a424a56dc48b1f1d25ee0c2897a95770e2c9cf47f387ea11fc3f94ab98d8a152c2f390a528d606ac39d80d907c218ac3ee4ab793762ad6941897894db1da44f04a57a02e442a187c417061e104a42ac48d0e4a215489146fba89e1bec05c80bf1ae9200e59889e901f62f4439286e914ae404c57c426d95f60e341368802924729b452f491f923e08923dec92327c11b8e03493ea84db09b43c841b3a49a21a440387870f7a06ca16dc6e3101e4abc16d48e591ca29620f1cf071f62078c6af4ab3958a025c5134aa1a4264402325c9bf0c9625f254fd3531f452a6696e817c95231c9436f9406896713f42594a859c1a1cdc7074a7381fe0e44881911094db476c4f8450f8a0603e492f90b0862f0c5c1ca82a705e22f9425486d70a1e07a41624a6b8d7612e2532c2471ee513e62ac880b09f2269c89d8b0a89f328ac27c8a1c94674aac0be44b9805e00b416543318a2212e4198934488f7026c23d48758efe0d24162464f834e45c22e1ccf11bca07bc70341b390ea06cc2e1428b80b60a2c327447b8906191c23d4a019c0e379437e8e0e93af51d47d5487581f621d216dc80f100e0c1c35685d705b5219e1bd88668b870c1c4eb430386120c0a0acc1f50b85006600c81588373076c0dc485990b22692077c51b01dd26761c0899c93e7039476149e58c8e45ca19cc381067125fe5b78001145913e6893918288b713e407f86e9094a116c8e1485f916a263a185c8570616217a299c37512fd116e07f84a5028e13e41fa87e10a661e4422d91e8933b0ecc19cc7cb067202bc86185250a46425a00dc4c121d6006a363c10f0d8e0392478c4c1137912f62928523097920ce0c48af6902713dc2a3881282a7069495f81528a1f1b5c28788dc8de31b443784383815e200c565413b8706051c04b813b27fd0a7e245945a8313051c0c493ba8233122c02e88070fce1e1c08c829e8fc7082c38f413ba34247a2077c31b020e03bc036813a8e870dec0be46fb91e233c20ccc5710331117e31e899d10661d0a1ccc3f508fe142407c80990fc60e648fc86fb08bd276e913844e8d57011481a45a5a3721aac2d242d9840a0b6417b434b8e5e0d2a454c54509c61c7240cc46d0cee22a2181c11510320c0c58a49a392e20e444d147c58e5e1f124bfc38b12fd275e37191a2935718bc142915d2196149487c48e78612239a194c329232d26a6245805d052e34d24cec48524311c9e1ba8726933303e4475497f871228123ebc6e924463302393d14d195113ee27d86c50dc3152c3eb46dd861a52143e78787100e1f3485285e70a121b142a59099019e25fc90e873d0356037437086dd0e4e44bc31887de931b02f40618ce2930b03046b549839032130a4bfc54b283517662ec89c292d3061c8e48566917f03f43e588be92cf0394685495b9462191c502405f80b6017c4e945e1a2c22622179c54b0d8a13ec1794311864a0c42173c5e112b50b9617282e692cb2a5487f90c892c7187c2d8874492bf517c80c495b9f7e35142068fb892a7256c4a9895e92c308b46f5495b92b635b24afce37016e3dca4adcdcb017a37aa4abc00f2581254e06180b51c8d25466268c8d047e30122e6c5cd02c525266bd8de9096237ca1dec3bd1a6223f66e580c11ee521e60228476907739dc6c345cd82c205240cb41e983ee16ac025c04b27d101360f48f751ece07bc698404b8b9a4f2c026804a839715e42bd93e70395202613381348fd710343f58ac082e73cfc0b98dea8083010441d44a388ee128a3fec0c11d750c1628785190efd012e02583048f33146403d476385a23282381c16104d614f409f45e18bc23eec2078d428bc310242058d468b5317847e041c9857a0f140b141c78392071c2bc85a88d7b071c0e4800f27e51a161cf8a10849b3f0477c824d1bd5178679f82351df1059e2df85e0826b059c6e54003819a000a094c135025213ca1dec60f077909de342827724491a1647e8a8e8c670a0c139828114c9184e8e781808c1f031405f8dea8b970d5c35b82b08b930c9c91445c3805e4eca2d2c83105ed167e01b845287cf064c0b143bd99d6030c828426784ce33ac05a8cf884cf02e405f8d6c83d3099c6a381e91f4d099e0f681eb1a7907564f98a6d14d24eac535419b997241bca37815520b900960cd80250e06186433d81d30c71066e4ab8703004a066c6a5820103aa08ee822845483ab08043428294833737d44a38df512a21c0c0128685233d01fe3128744804b1c0c0cd8025127e352c03f8fcb03aa3c5c6fa80b31ca24df486083e51f7a112c4a341d58e06066c012893f1a9607c46fa80c10b963f1203fc7030336009449f8d4b0b623f4c1018df50362411403f802100663ef473983d5077a3d240ce861703aa3c5c86085c3007208ec3cf93b103ba3eac15f82b31faa) (ReplayFast.packedGroup 6 0x29b44f6851510d61fc4a30919d13b222644e8430b93de0a944e3899b06fe0b744dd91e713da177c260817d176a278216ec2dd05e7163409d42dd854a271c1ba82dd13c213044f791e713d90b7615289c706ea30b480342a593de4d044bc82a5029e02ac005815e854b02ac2a489bb26822ad20e9c369117d06261c085c082db062409d80ab212227bc4f089c70a16074c4f68759270225e41c09437269e406c435886d13b227443f8908d01322c24297816c83a7062409d9091098227820cac8bf133506260c489e11792065452790d5264a2e245af8af106ca22d20cacbc90a924a0c9ae8b5e8313062419091390d76286c8c98ea9032a1c942a481d30616479c39f83691721074e962892a832b2f4c0008a5c831327bc2a4855301ea13043ab89ed0312271c45391e68313435493c8ab6824750fc53e40db834e06840758335058500f607c872509fa0bfc89d82dd103e00f43c18122815704ec85080ab01b606249a089788313318c91e40db8326467406d93411481036e0c980db092206249a08a5d148e1b7c0ca9405149e12942a586c503a613ec1b3932f1451074e28380d9022e43a489e8a2910ae0a920cac6df0326065452792db05e603641b390e9145106560c99404831342840c440dba142036c0c4d34114b5036e0c98567031240fc2839341149e1b7c252854b0d8a036c0be8cb714520d9c99084fb05e6215c08b913d03a6291a06dc30701b631a49854189a6822972055c13b032642840c485670a260e340558bd3175e0e640e98bbc81570e3409d81890326159c28990a108b62eb40ca8b6b03a643a45dd80d90155116e289903f08b62e8c3628725105e48144478b4e88b70e640e987250dbe501c574438d8276062499390a113da116c4f7418982760e340c4881d13dd062609d8189071a116a40ec0eb07cd116e0c9816303260364a0280eb270e29b21c6c13b071a116c07c849b09222e6c392801d15bd116e24d8bae871b04ec0c48399071a12445de438d827606241cc80f909221c9436f901315d106260c990a117a606245b590e901b2514c4f6849b175a02ac2488bba831342840c489ed071a126c5d6438da142064c6338bc7071a42440be438d8a96145c1c5872508b62ecc5dd4195832a2bf20c4c18915f90c5e4f7805d175d05be1ca90e0827705bc4f38b8d2682295407c8bcf02764e445e6413b971a4d040b78a5513ce2f3c1c68b8d027605f418b895d17d90c5e5c6813b268205bc52a89e702fa2f3c3ab881d16ca2bdc07e87f5062e4ad49478bc10d7603642a584b2903b2f3c0b7883313cd0e364198b6482df1fa45c6413b971a04ec9a08a5482772bdc1c680970276279c07d816f0f2e21bc8888bce82772e3457b8bcf031e207452a813b21722d921d0c2b9056e0e82091c1d9024523ae141836311d52e365c68bcf06d21d740124c6398c620743ac4c69a8e628a2631cc630fd228d2394c3770e51319e076816298c730f41d481910eb93176622871c919f0d8c4674c5793a22ddc5d683b714812d9e5e8836716cd31566c182451b21312e6258dc7045636c2625c243046e3c723f7c7ef0bc31784121822b19cd1fbe3f78243046e312a3f7c7ef045636cc08d8d76989f352c696823719e1312e78f811b1cd5178667482371a3d017e02f85e0962308e47914b05960a312c7c84b05845609147ad4949a7520b821d0c705074230fc4a4822d1cda12c479e43a1960a2c441d04c4b84723ca23e2c1470f893126377883105f106ce1c881b2801b003499d4331801a0cc20a9c00d02a5169600685a492cb00344b24767801a1d9a309c00d0c2517ae00685ea91bf003446f4019801a006236ac00d0da922060068880988b003487f4c43801a473a5f6c00d17d9055e0068156986f00347574c35801a487a619c00d223d30c60069438985f00348af4c2b801a4f12418c00d106117ce00685f2821300340844c27801a49fa610c00d21c5071600681c4983f00348234c1d801a40b221bc00d086d2f2e00690108b2b00342ca401f801a007a0e9d16903a6419c2364b238a9647622c7c2b706b109367c88bcb1ed5079e2c0858e83cb0934591824b049e367a0f1c1e3183a07940f38d40983b345477b4c139f223dd41278dd2962b08e479244d595aa2c5426a8b82980f410445948c19b2636041308d88896f12dc46049b9937227aa119cc07046208ca603ceff046e36924aac9551dfe36941278f0a92ab25541258c0698173b0473f82311d39301e1248e0c96473c041248e00918f2c8c4634c039e5236f41218f4091970ddc4654bf98e1e1d6a5fbc1a503424c1242ec1872625073628181cd10ba207a5f4c579266d2f9e3e587d3015e43aca01816e97cb00340d292be97bf4d8488c947f03612f7618692bc97b7060c61e4bd986fe47325e5c6fd1f292ed627b87948b1b05240c3815e86730e0419c94768aff13dc2a38363107d136639284d887bf10246a8437186ca0dc21edc725103d00361ed800d07be16342bf91ef089e124c31c4b3784460b82462cb37118a3cc411c8f9697670644a30487f90fe280c1c08abc90ff0e4c1bf8a208f47140443f946c817302e40628bda87630ce41c083b08b8b0b2c9d788dc81b71b14969403d8e4a13f425282ff05ba1f5c80191091cba00f42e280db01ba05143d18ef093330d944cc48b78bce)) (q (ReplayFast.packedGroup 6 0x42fa2d4c5030c1a4aa22add1a7253e266a297c03f137514aea3690cd0e5114a658b83b48a2f2f4452c85df1665142e07c8381076a45443e587cf0a62430c3c392730e8d139e3278c348987164c2ed42fd81fe0bf2152c6630549127e88b8c4888e7193c62e441188f2255a1ebc0bb10390e7e0ef894a87331adc239419b810e066a1c8c369135508d63278c0e833f42d4363403d89fa08d417f8a7307ae067c01e435b8142191c2de430381f20e04932907e85fb0bf4295852908210bf637487e1250908d6884852b0fad08c646991ca841703f457040198b1a00620dacabd01362cf20c5c98305fa130c18189c8810b4c1434788b280330064105843d093e062c105849f087a19348d3844f0d1e19dc5fb808511024c140da877e8417406c1fc8818810b45a424f854d010906d628586d3212906360618cea831748442b284db206a453c92c40a5887a1aaa00ec7251cba026400e4095815e4ee200ec391239a21b484688690f0e201c374872501fe142418392051cba1ab488089d1225e1b0c04a87648033029400c801d015a127c0c58ad715da1d544848e5908fe2b8a0c5c0a50032007446c818d14722e545c286df0726191c1ad874a814b127c46c8019003a4c9c05289f114be2c045df80f9114a4a62052c01d014a062c4cf942d1421062e36f837f0c8e062c614886d061a42345aa897c814b2bb4525941f13b900761cf86848033007424f932709ce082c3aa8019014a08c405687250dbe06d41418369046a11fc7238f730c461a3c02e85a90402414211ac97517ba28220dac93912b606d45184231880a1c9436f947b12721d34a038398814b08c414180a50032007410587550ab61c9c1b688b121c221fa118c0a50032007424f932709ce082c3aa80ad127208c45178a0504e6180c11a42318032127c99384e70eaa08c4301823504de254a268c10b003d08c636f87250e9a501c56640a5803a127c993820b0eaa0da449c80a50e9a2b345488a2e814b082c3aa836912720d9c00c801d093e4c9c27380ad11b2144c39280a5046239744688abd155a053c5f087330e62042c29f808f0da90296289932712b625c451088a10a12053c5f087330e6214fc98f808f014a1b54994810b0b8108c639286df111a404ca03852f09a2176200ec49f264e139c1058755015a23644768517003208c43018785046a0da45c189c9146e007456a42358cb638c47248e370d061a3c7268e4b0c6208d4712820103e21da440a8e288f0b0a0c1398ad48ed333e411c8cf48a2f145c1b488ed015a391c23f8aeb117e292228bcb83146e2b5439287f2841702b446c849f0aca406c28b820b11da06341188e5106d22e0c56a827313ca2722118cb7915c2074c521420b893e159428b901b25ae082c118862303261d364c889c313821c9436f882c84630064105849f0aca145c80d80ad031a139c49c839904e608c402e8a2f16e2007639280f900390e661cc8a048463390471a8cff0402389c1188e508417127c2b28517015a139c14183690e9a3f147be80bb0c46352c186820b1f550e7e1cf93ee8e9b0da472846238c4651144b64703809e007a1cccacf07322b32273c4e70a16144c26b818d093e153414888fb09aa04fc98244e7893e1354381947d093e443c26a84e702b61a3c982874d01ea23ec092474da21e1a3c982868728fa127c3a68769248a04923b4c449221e1a3c9828bf70d0e18d431b849f0a9a10d427083fb108630cc262474d886210b40228cd08e07114404688b289cf09ac0b0814f24ba1a3c98444d5a08a115422793550a8249ba239c357122509061208c4718a609146264241848208f41258c96848332f41208c8c81173184632873718bd0066046849f08a2049400c85130a1623ea00cc49f011a114488786870d1e19dca3e87bf024a022c30f86b5034a18dc618854d0032021c46c93270e06061c06c8007018a254c1b48939258a49641fd8435248a26141d284d508e627144d1876888e7142423980a512b6170480a44738a1203e408f87830f0a02bc2f392e728d6139a200cd4b1aca1cdc6b04085811a1d3423984e10802021457749c7807e2f9239fc73f138e359c0618e16938f02f49284657818a414432b89c68bb730842ed49d9811a04fc270874c93a303e4284910d2321271e40e8cf68b8328541838970818b170406249bba40205824d4c0f301ce007a4cdc43d0c6e30c24c6c0e701e62f924c2c5ef245525e670082451ba10c862d8832084c7021c9718cb88107185c04182628caf255c32b905092bb2f545eb854492af195c4c648a7968a2d040008a2091333aec6c682491cf5223e1438405022a10f424889a90d57276c01f86aa888b50340568445092e255a419cf8908123e3a40ec0bd016e33a22e0c0bb0b8103166b780c513091cfe7518d8d016a3872235c7cb0f9a02bc86190a5216611aa22fc48508bd035e06b801e8ce7140457245c18cae35bc0598dd08abb15742e08f7f04563d2a2e0c245162115767da8f3b045e3dba27dc5b120cd116e6628c19048632721c7c67326d215721c6c6b520510c862d5869e86173dbc6f3822d1e750b763ad85b2854b167420485bb292905ae1be809717ce05aa0cac2a513de271c1b482dd12f20a940ca89c685bb27bc185813b10ba036415289c705ba26ec9c6817d06f6061c4cd838f22f2) (ReplayFast.packedGroup 6 0x4fa255c40d0b7e12ac2f247e3810e029a39ac61b0e6914ce299887e8ecb06840d280a68323064461e43c1878237421c9cb251702122c5b8435b87260d6a074c6ab01d2058a361c7650d85135607884d4844b15ec1124679863a19e2394c31b0e511f6e78182491c051f665e2884514a51d8ea0990568dd32efc1b48b828d97287c4228b328d4f2be450046259f66093c6f244d5a08a058426a86910d7d17d61248c188b37001c0d844ad97a60a3c5ca446588ca1e7a255c82508cb1f6c56044638b3a166c2cc8fea88bb275c21782391eb911666b58d6d045635a2217d02307a33fe437e8ff08553083c3f142a581f2295c9734257854a25441218249188d08d63f8846483ef0f4409c83cc81c70c0459a40ab8a7a010460e408f8c4a1a7200ac34f03ee1a9c00a86190cf6418200ac1a103ee24fc01980f103e208d412b808f002a138c0fb80f103e2080c27085d509ca068411a825701c602ac15b82f7095a2204154829726824c0a154c4e109c6139426b8cb3046e3022047c53d0a72023a12bc1f1040613842718459268e175211ac4e3056e03c40f882030a7a14ec270836108b2175433d92b683ff04e4304408f811e1ba20fbc53902bb12a4045877f08a502ae0ff853d057a05741e2829081170d3c15e842f208a138426b808b0156080c1008435093a0a5a055c1f7085e14e40558235042a109422842358156022c302860305521fca055c1f709c2138c3f085f5256e095c22c408b869e10bc11a84a909c2135c160808b095602ac012845d0e6e336a22ecc17049e3362045c4e3085e07dc0d08539095a13843f0808b042a109422892b71102095e2ea867708b5022e22e84e309ca07dc15b82f7058208d430185f51986022c12b862f0e6e1d8c0be41f7846a10bc27084d703e207dc0fa843508960d3c23182c10ffa3042353c53d02bd08d611a82c1069d08d611a82bd069d17d627084a909ae10bc25590450fc217d422c445d903a322a11ac235056e0d3a11ac23504de117423186a7048a301222ec42f09c64114838823504de138427284d708961f6407184590bea10d40fa82f70baa206440e845d0d960b44650824317fd20766538243180120665f9824318bd117633b845d10311b2e143817c8d4f09bc12bc463182108d621784a909c2138c27284d7103a411483886a7095608d40f88cad1946095c17b882d18c11a9e217881d208a07442028c9b1916322464b86a70fb2038c22c85b90bea325437e859b0bca2104365481d903a329c1278c00903b10bc2db84e109c6139426b904520e2207411a8c3b03e210d417b849b1032093c66280ab27b5206660b8bff181a20645f9482d85a22ce240ec62b08c62fea40cc2d10dfa2ce211ac5ab046920562318c05182209145fd4463902a118c64648158486093c64b471d85661c723fecc050e6e305a217c53d02c214e421784528fe71d8466d8cc5048a3272217c2b7057a0b040d084ad09c2135c2d880f1085e10cc61382350c3e1f863ec80e2885f10bc24e893f0fb24adc07147d98fb230141158bfa8fb308dc1168c8c885f138426b842f275e10b23e4c98915461e344fe43cb84861f22152c3cb12a1009e013868d0d0e19dc3ec87e104860c947a082a51e891f860138f271e520a9479647d9804e08dc11683251ef20a947ba47bf980608dc1168f748f771bf42d986870c191da64ef89770002278a3b2c7bb045a090c79e474b867e312a188c31115e50e861d093048deb090c11b8f1e8d871eec1158db88cd319a46e0460d9b7a18346f646699bae08ac6f8456d86160c446e643e598b2316c2a243cb97f608f45f743c7878e240c12482431dd10f1e6e48de1047a366a1e0cf7304923bb2192cf3f12c23dca189caa506ce2a22188c243045636da12ec1392609096e5088367140504e605583cb0e9620ea072c6690cc61b0a055c3cb01561a3c9e6828f0ec902ae3a5829504020f2c0558967078e0f2c1e0874b052a02ac12d81f10402080c0e8825d062208e437a8e8713e600e41d480e502710c461e580ab0e96243212ec3cb0e9602ac2b6425b840615b448682391da506f66ae8d47047234a209cc2d306220e7a027cc1d284e013a055c29503e2080410181d10e960f041e583c7075213ec192813904b635fc6728d89037a364c01c839f05a6112c3d08d8d0f82198c18980ab27f1096e68383e504b60974749844b01823a5212ec2371d72112c3fe425b84ba096a1f2ce81046e3a1212ecac10fb21e741f28039073e0974748425b9d123a6c762825b07c90c967588e8d046e36120dec8c11afe33946c783e51b1503963b482c10752039475a89f312ce3a1c2b68ed31dae0b4c01c85bf04b60c4c19281bc8ed303947344765a65e4ea23a6ce050dfa382a3a5c3cb0e8f057c997814d043d1cce38181b08e5303ac6374727808201ca055c55301551c0e01981628dd3139427084af0e05013e26d84df009d1b567e38d4903de3ea2369ce01046e3d5a363c16302be00b460e40f18b6203c2361ce091f9a092478446ad997a30441248c528d5730740af4685811a0d442ec46319b6637241158de08c1b08ac6e945db847238322ecc08d098a41dc10f45698ad20a6a2e0cf7d15ea376a291c6970d1220e2290c6470a41048e1c980fd10164cfc2928523024516f61bd83b50f961f4c86190eb25fa))) (q (q (ReplayFast.packedGroup 6 0x544230403b800608f40d48cbb085200ec3cf87a10f4a1ecc40281bb1f9e0b0473882b91f3a0b4406687b5054615c42ba86a903724e9c17686ff07ea1f1408087fb0f5602d41284101822e0402040c2db0c663dda02ac2010575000e0e882bb000600867258f77016a37ba001c1d103b6352400181d91eed000e11e81db1a92074400190751e2a07747d481c903d9000e0ed8d49047a37bc0108fc70daa078478a904d03e60acc7a18fb51f3a0d6479a819d0c2e020415e8261043a2334738805500061ea20edc1db06163f046f780c31eed076e0e8823d005e4d6401f80770a3632f465f842b083e3f1c1858f7703d6076c7d48f1505ca4f72185c1d1057508f611e831505b60c2a18ac0a70fc632f465f813e83db07b414c430b916632fc11e8cbd197218ec043808d284e0554577423d847a20e416dc26d0c123f4215dc29104db04e47e8423d9c9637bc05b8fc083db1a547e841d983b207b478a88211f8d04a62518fce815308f49a4401d803a0f3c15e9364803b0d6430f898b00ea036431582ab04760b142d892b701e2055c185865b254a1a349a09057029e063c18a855b0e4612641f080a90ed21f640948a4d165200745e141298016517452882db143102a624c80a90d9604a4005900712460b6c4be412994b22f4413689ea81532fac44e854b096a1fd42f390c3101a15640549111166101d62d682c117ee4c149f282570c3e478403a812907820aec0468351254a194c21b905687830b0435a9304862b1a34110c08d089d04a616093050c3e47849b2868d04ae4f9425d888b0aad01d616093050c3e47849b286871dde1a342d680190cb6095c9f28bf70d7618ac110808d26fa1d1c09f82272812113c619864d001e1c8c1a484bb0eb62fe420283fb23521c1c1e3812926ca1d6c37b833d01b2065c668816503a215bc41288270f8e1f044a9823d0782135c26d831500ea0daa26dc369050627ac40f851689af2f141b48b86878320ac2418bb706d22df211ec3c1047a090c6cf44ab895606140c787c889572aa409c8ec106ce4cbc545401b8e9e2394255891d003621b2255c4d7098212aa26bc4f70a8e4a0c9558b0c89572cb48de8b6287930d345058220874b064c0af424b8d5a092c1278bee84d3509c21e80ac84770f2415542278a7a053c2ec407f8e3200262fb86010476002437784db107222cc5f886950e36135c342400984d201fc1d2823b0bee18041708839036200cc0038009044e0b1a134c23b0bee180434b852305c206c401982c7069a09a203fc4ab0bee180433f82e100fe20e2255c7510476180435083bf08aa4114463423b8c0212ac3a883cf0d2e08ec2c545db9b5a093c78d458b8ea2255226dc1b100660b1c1538268895712ac41c869512a912ae30083a504761a4c14943a58c020a42158cbcb06b205541d2429b8bb63d7c1278dc484d316ac15881b1000a12ac134869527960a440d88007043e4f341df868126b623e4981426989560ac416385ab0362162c87984db04d20a6c09c8681077e1c0a14dc2b1053612aa2edc2370bb5162e25582b10b56146414d813922261c6c3758bde89572524158c20305c2162c16381ad04060684149870909560aac1e18161183e052ca1782b08957080c1a782e127be17621e8cd611fda3fc478d83d1095507be0f78ff08cbb19747fa8ff10cc23e4a32ed2211f2e19743358f988c633dcc4448f78811f023c170460d8c3e182c877884a8c1716b482945c186da07da2bec19305550a4e14985c082e705cc369824f047236ea2b6c2031d79136e2be85850c15077e78c8fdf03be3eb21efc3df1a9e3f5c2068fda87bf0f7c6a6840f1fb10f7e20583de89473dec1238df2893f22448214477848633ba22cc245049e33a2201cf2704723dca1f3cf771f8e19947e643cd88b238bc11b8e3686233c9c11b8dd086171d5431c42d58f7e1832155c13905560b541858243046e3a2a185d3851d3d0b569b78d82855704e412e815f265e05349fe425d84ba3afc75382431b21097612e824f18a9097674f82471b0d044612e877f0222097415b849d208a180c09c87e10b6e00dc15583c302b60d6417082e30e6a210a155c0e704ba0adc19581a102720f34355800f0dc601a46158215074e070c0a78bca822304e4170825d01ce00dc16082b7208a0cac09c87e10efe068433b943d05c602b415583c302b60d6406a900d1086007c359811126050aae09c83cd265e057c47483a6838b024c50741038d0e19dc201888081ab0c2c188856c80571fc40159045006e112c22482b705660ae42d881a70272058c13583e7251e23e40b08c1f07864ff406a870502060ac448c87510d0e19dca138efd03d207144a941e98c6211643dd88ec838b1efc37a8243046e1bf49808f2282070aac0e2942f0c6a040a015c7f1056e0acc15c813905aa058c9bd826b07ce4a3c47c91af02c20f0c9fe84470d1a035438283a109f62464158875703d219e4824849f09de17148a78477101222543f786c30cd2188c01582371c2107a629b853d03d2056443b884b238a136c25147f182724c1441c825727ca187c1cc85568ca319440058a968bcb4ba459c459d92462f42255c59d09551486392872f168d026e04d85208b17162c11045bf829e237a1a1c34305ed0a4e149824704863f42149ce0d048a37d2120c2930482) (ReplayFast.packedGroup 6 0x196c2dc81e906b2189c29a853b02ae0cf415682ab047604e416380d9024e4b1400e878101a208540288129025a000c121821d1b56377c3a68e0b05ae04442ce412d848a091c0f68df3043a36a4831904f04a504a63c08c13025a04a4127821d0566376437e85e4825316640f68f0f0252418c37e87b9100a059a096c003049a3d947ca8f7f0b3a0b3c088c739135a2cc42878a1c81a3009c0f4801d0bde196c2dc889106b2055c19e81d1075241bc0fa872103860ffc34f80d10ba6108428f84050222304c09a84630bc60aec41287c706d60acc12780b31c790446088826704d209143a688ec824f04bc09681270ba50ace6ec8dd50e6e372a156c185055509a66b882451ad509860f49057004d096e64e8c9f0aad07760ee82d30bb507ce3128faa83d3009c15b928e836f16c495b861f051e1d120d6c14f004d00ae15b81ad027200ac01382e106aa05820d6c2b3036e06b415982b9052a072638c868b00fd06b601382a7055a06b20dbc2b90566009c15382ad0ada06b61e783c90b6505c60b183bf0ec505a60d482928223090c1238002809b0aac012402783e60b942d8802704de04e449f825f002a44b4012804d051e236c27d8141029204440b48171035a2844516887114b906b617281f30b62009c49f912d027200940e4804d051e13ec00a825f11b605040a4826f022205a40b8878d03ee0db48c880af101606b48008b6c835b0b940f985b1004e04e449f8025225a005412f804d051e236c0a48141039213ec95b826f022205a40b8878d03ee0db407c83a9074e06b457f91b3043612b46809275062d06b64d7919082e3192c0ca416983e60b942d8802704de04e449f912d004a013414784fb002a097c46d8141029204440e4836702d209840ca41698a920d9c13785030ab2204441a816904b628a4246863f17c505a63c685c107c504464dc813b02220d9c5598a27158a03e40b4879710de2132088cb6914b22bec1c3821b012e05c4a128bab0c8250f45dc404d85ca07cc2d88027027224fc012912d0e66135495b804d13720c4c02d8c4e809b4d041d48093189e01341b389f700b625ba026c9ff00b625f2013c1f3064607cc185804d065608f40c281d1036e19dc3468751035a058403a81110892110421e808d0d861c14013826903d104460db804d065607cc0d6816101ea1a3422786b5047a061408841ad83e600ac0d4804d065608f40c282e5035a068429e85370a82150c60e895f01aa4c0c0df82f0836f07cc01581a906160134195823d031e0b940d681a109f6418495b8757062a187406a84c102b630740db82ec861707cc18583238d6a16ca185c04d065608f40c282e5035a07cc0d0802b061609ac16393fd06461c1c386870b183e0d3c1718041042a011c404432385de1d5c346826b04d2254a185c04d065608f417281f302b60c543a8830a862b418495b861b0c3a0b8c3f0854486170134195823d030a063c17281f30eae19dc34683bd088a254a026c1f305ca16c407890450e664f543f4934104d646bc9fe85b3047606a4015868d01aa44643ab870b05da01342ee43078752261c049896a85db4d041d487ef0e9626e4049896e836f06dc01f887885cb0bb4172930485db0b940f993fd04d601d4176823b00560b12176d36505cb07cc35a813926c50b6e0128d2d04723582168c4e305f21caa130c98f10aa25ba0f9c1f30476098414942bb88b234e20f9c26105c220e49d48261107206b414982ab030a0b840f981a9102a1d94981821f001e307c2ec82b709d613a2130c13904be0784130895485370a6c15d8a651bd50aee12789788537000c7c682431c0109b629b8226847b0aac1e941f3835207cc11e821c84c300542ec425184723d8211ec24f04863dfa10ecde71b9a09146fb403b8e32275c01d41f3800621f41238de683df37b41238c1283db37741238f6283d72ccc4f5830717a1078614d878e83bb3f841278df883b73d6411b8e0283b319ec24b41bb9efa06e61918df4836f058460f854100d20eba0d4c3c30555067637e8f6082b30b0c1ac83bf00e905462209414822f069c1644063a6c6187c1f783e50492306c60c88528073189401c85c3049e07bc6b04039822e05441278d611fda3fc478d83d10046103401c82c100c639d43b8857305723e920a8cdfd1c1a381c6788dad0b46103401180390ee5045e08b824f1bfa381c6788dad007211946ca839f077e37e208bcd6107a2046c1608e74820337f411b8f52816b3d7411b8e068107009404180b5081634b41158d3a816b3e241158f5281073e3c1158f588103062c49b403b815a23b472840218e4a1ffa001c03b00063f3401091fb05c1008601d802080ab06440ca403b84da000c7e682970d063f42001c03b1eee000c7e080c31bdd00ee01d8d4900063f040608dee8077015411e40038006352416d8f77017e37ba001c2db1eee000c11e863b01024ebc7e383e70b7602d4725810102b23c54778879f0f4a1e9c4028ebf1fa208ec1e18fa9007606ec10c808327da3f3a080c18f05563f4205ac2db010200fc1708fd105560614230408185b60b8410c823d05b63ddc31d93af1f8e0f9c2dd8081040a07d47d48f150076392c05a8fcf0376208c3ce8253036e3ed47ce834d197102d611e802f04324ebc7e382051f5207d478a803b1c9600fc5f282c10572)) (q (ReplayFast.packedGroup 6 0x35e06b8b4927862e7a06bcb9f15b200749ae89cb16e24aa440588c907022a4c54d886d0e9209641b4899c81a30bfc2de4027804e0336164870f058502ee00e875b26c902c61b486dc80ff307406b407b803a173203ac27f027900a6540807514f601ec03f80b113ea061c2b480288163007403a8a7b0322260453a807b02fa020607c8381072101fe00e807514f606444c08a7500f605f4146818b067629fc3ac83b71d6e061c4fa407b80ea006453d4075803a29d403f89f5109229fc03d807480ff007453a890100fd00a600e8a7506d20a0c014407f816202044c092a91016430c03f817d003a29d403c8a608163020431480748103007453a8369003a154c3ad8a7f0ce602043628ea914f101fe00c807514f501ee00e8a7506fa298203ac01d098229e427b945d102e1f54a3b8a7480c7046c1da40299d3e061c53d801d1efa29d40c189810a0601ec01484c114f2151c803883f101a0db4852807500c61aec15c8a810e7a18ac41c406380c60b2a03ac183191a05242a882b701a603cc98288391b9601d42e58d310a8a03042238f7280f7007453a82fb0e1e1c4c41b909514f100a600e85511efa060c01480d91302140c6468a7501ea03cc53c882b0a8e401c35d883f101a0b141b685e7096a0f8403a8d31077a202402e817514ee02c48e2407599a24d640869240805326046468e6f00523d9c08d82c3058e34c43868707005e1c9a014c01d1ec639bc0668075057e3bac014807b0676045406f877b0efa1ec43cd8199054501ee3878f7c80eb00747b18e6f019a3dec1648fe30f6e1dac03a833b0982018c53c40759cde033408a80e100c7411461f405382e61a64170403b80764c143058838807700743ae85b50b66414c1494039803a0e72015c1fd03f21c7a013c0750589007600e80270fe208ec09c807a804f009c01c83c5003a4d92013c02b003a009c00c807f0c161ad416283550749009e0138039803a1d1c9b140278072007401d8027029e05849b29363077e187c82b873100a6478416240538c6e4fda01dc027029e063c00e807f0c3e0d341ab83cf20de00ec348828f0446023492283e5004a09243ed8d750176257201dc027030a01fc1ab861f20de053c00e876d21de478483e86f9011a018c01d403981a200e4029828f02722a54829807f803a4d8a029c05301a200e4013801d00fe044c0d487f106b101fe3b6861f00fe43bc12b93e50d0a1fc4096821681a3007441c8139005500e601380d10072007409481a90fe20d6441c860b058904b69fd860c8253034401c801d02274c1441c8a9520a5034601c829480ff2a5431c40398072014e0138751079e0074029834d00f70b0c16280751071014e00e930480731fa401c404d834a4d8a01cc0390ea218d4348868b009a014c0e486d7004e01ec5f68a950bd619ec368859509ba4f7435e831f22860074a2581e3004e119c0ea807f077e0c1c0688cfa80ff0074605407b80721d440e48027003a069c0d281591815013618f807b0a3225942168013235900e63a8802b92aa007601c832f009a007409c812d004e00ac0db811300fe0b040b84113803a013409c8112811f1c6438f86ed1841007600e808f0b5606c402680390252001c092829282530cbc3a9870b0269023e0268039003a04a44b1808e8253411495b812903521d4c0f4849f08a504a695b832f0e3216d40d8808d0b3d023e1978751011e1c6459b85b50b35034602e8650809b00e4026875303520342026c04d003a07840788193035a0582068c02700560d6201cc04d032600e43ab8039009a07a40688113803a4adc14a829281a3009c1ac81a9025d00e60968027029e4e4c0b3804d025a034400e9045110a009c0a7818f026a06c42d885ab02ae044c09c803906be04a429f84ab02de05a4813807a82df01340c7812d13c625ec4d692ad13d105a602d82da80730074096802702ce034409a81b102ae044c0e3825f002a04e42d585b1009a063c8228039027d055e0ab816e8227059c096801d01a204d40d885ab0b6201340c78185038e05a419081af0226127403d41afa08a119c2ae808d08a505a600e812d004e034409a81b10af615e40a79045034230dc32c4167809a04b400e80d103520eec1df8135036216c414940d1825a034401341578396219209ac03303d20b1a097c3bf0b6504b60c9804c8073491401c404da4ae0aac11e812d009900e601c80248253275c217902304a21bf422e401d803a04a40d48025077e04b66ca824f046e3b640db8e9c825304a41958193047904a6195823d031e04a4315832b047a00740138397072a06a41b6814f258a4a3c18a80d9058249b40968803093204bc09a8afb166607ac96f89ea826b2c8c59481b30ed104be5268b2314b104b6013832b047a053c094801d072e0c540d4928f058249b431a83a90b660d4c9be825b0df606ec13993af048628040e2412982d20072093c2371e590446223904305c1007600e9351024e04440f48359256e22442298451003a0cac1e7802504be07c4100801503ee055c0b89341258a253c160877f091e07cc0ee86cb02fa18bc542840101663982093c02702230cac0c981f6803b15f411d8139004e07a413081af06b22244313801d254a4184a0982c109ce0c14229401d804e0074068c2c1251d00760d780270342098421b87570bde) (ReplayFast.packedGroup 6 0x154253802303290166005811306fe01640c3819112e621843e5915d13a9016600581210226129c058863f00be13044e690072176202c4b990c30bbe2162005c121029e044c09c800b016200640ab805902ce1c9440f8159142d059e522864916410166089837f054e059c522809725ce1e4c3cb87af10de016489182190e460d820b3c11306d209ea0acc0f90289055e0898a4103a62eba005c13900be044c09085530046055c0058a4082af044c02f84c1156228f4803880b218601e452241398242017c08981870bbe02c401181cd02fa400440590c300f22c82090c1130242061c05881830272055c1ba83b30ac21f2c3e989d50f8643ac28185590a4a0d2c10d8ae282af04e40898121030e02c45a988b5157d04e60898139028f0da45a9414380f22afa09cc3630225048602f84c1022604840c880b1027226741b48b53276e2e9a09cc1211446050c09c8a3c8287130402f413982260dd40c880b109ee2d6c5224121803a04e45118143024229020a1c72f0226281c4518365148904e609c814302262d3c4d980f916a62afc0a2c99700f1050e0a38113240e1cbc5d7927d15c504e600e81218032065a02fc01d0226017c02b80190322061c1418c570242050c94581388243044c1db904b13a9017e089805f0032061c0c88bad1486274c1c080f907222ec202fc11300be2eb414281451486233c0908b50828b044c02f8bad0162060c4e99001102e1f544578b51028a52145d8414593a6044c17f8943163d017e08980b100be2d441ba81451486060c4e982830a062d6c5d841458226017c5a880b1028e149c5d84055803201520a1c11312e6290c0c880568273044c50383b715c1048600e84cc822700745bd801d022602c409c8143030627042818145003a055c5b98113016204e40a181831382140ca2e880f0f0e202c8618725122e2454587815901b226544158b790d821b2456685df16760e24958874909a61b9c3218121023e15dc02d928c82b3007408981390286060c2e64157803a044c09c8143030603d42e641458f2a2b320a1d1410271014e02981e082730074517811301622dec56684b70991044e00e8b7b0b1a28bc0c889c100322ddc07c8a711599027e91c838b09b1015e058809f17b602c402b809f9092044c0584057900202c402b809f13664a2c55f409f9286140404f89a5051a0c042de409f861a4a2c557837b10a1015e0b28057016226cc18680e3157d015e058813914822ebc39280e117463aa40ca894310ce05f2011c139016213040ab85df094e008c4ea8973139a0e0427b90072252202c26980af2532264a011c5df004629145d380f9200e202c057929915c5008e2ef8023147a24d4499838106d21682011c01d2552203c3c3880d214a179c40590c30e4a1524281831d054e177c32d809f0d761b2436082c7096e036489490211a5612d408f81210dce0f54011830900ae18041b485611c721fac1238dec80af27e453385270c86050c02b409fa5522034852836922b1015e95488170faa202c29388c9028a015c53388b9013e45ea02bc30911761e2c46a805682af02c40ab84c102b20dec0b38ba713aa0a0c27b80d082cf157ca3b41598162055c5908aaf134a4aa440b87d506fe51da0abc8630982055c803880b015e430c0ac8a1701fa2aba0acccc120b229120abd35d147904e637b81390162055c4a1946d1016430c6608bd9155d055e37b81390162055c590932513aa0c3457180e386fe038a0abc0b111ea2b8a09ec2790a5504e602f80b10272044e0898a448273017c42480b081c70a84899405f8162017c52188930102038c105880a81c7053c49e9007185e2e9202fc0b10aa2038c09c89d310e62c7c8b2839b027a00740a7875b1f5614bc18c805f1a9504f617d8865054e43844488671033504e600e81830eb63b02071c369176102c600e813d17522dd405889cf061a2eac95e8adc8163007409e8ba901622d345ba8bab027228fc9928ea922fe2c6c5d0836d01c504e600e813916e904f600e8b75027228fc09e8863139d04f600e813d16362dd456e8279103e1c945d5413d803a2dd40588b4d0272177c51f40b1803a04f40588ba916ea218c0c48a3e8163007409e8b75195221b484680b1147e4a1c56e40b1803a2dd41ba833d1d5202c45d5413d803a2dd44e7813d17525144924413d939e055c58d813d15b9055e00e8b750e5e0a0c40f413d803a2dd409e8139228228fa09ec01d032e043c5ba84c117424bd418e86ef139e1cbc1ba894104360d8c3e587cd098e1f0c2f38a97068e12f414e82f505ee1fe416c817703e2202209ccbab03a62b7209ac01d030e1642097c01d052d04b60968a3f00321c9452083691146281a096c08108f6281a094c3651d81044e8f3801d096d038636280dfa3ce14042a486730756422a058cba1169a0d9484e408181622e64040858d1475020600e8b7101622e6400c8b9b173e064404089ca81af0bfc14185bc816302c42608b9f2686517400e80b1173e037c5a480d714762dc440590c30bbe330458c40b1803a2e745cf80df16922dc406b8a3b126203845cb86c50f462c6499280b11395038600e8b9d0a022dc45cf945d102e1f5406b8a3b1d52272c186948481bf00745b880e1173a140406f945c81c300745b880d71476218c4e592a901bf205c3ea837115b1)))) (q (q (q (ReplayFast.packedGroup 6 0xc24e800b048e1a64346800303de103413380bf004e37a2133c0271ee1091e698824719d509960138250831b063430788fc831b34c40c68d448427084c08b418b8d2a352c34a869703150986622812c84bf1a340b940f199720b840789304844b057c0a7814d02c64c2438180f103620894170425b8d1a158c0b942599ee63dd42048f7084a73dc458a8f8684a310c4173800a849b1034005424980d2002a122c70b004908f60798162847705cc012423586ba23cc21b408181ea0202113c3f90015088e289800a843b407c00541a3831e32d40dd40058346001400780470c25007600e82b0843700742904219803a0d0a10bc01d0a65082e00e839283fb007444741b5803a06d20fcc01d114d07de00e8b2483e7007448741f1803a18ca0f6c01d125507ae00e827683d3007448541e3803a09920f0c01d124d077600e891a83b3007449241d5803a24a20e6c01d1241072e00e8298832f00740cb41c9803a2e020e3c01d159d071600e8b3c838700745bf41bb803a2cfa0dbc01d170906ce00e8b92835f00745c741ad803a2e2a0d4c01d151d067600e8b44833700745414199803a2c0a0c9c01d1361063e00e8b408313007447f4185803a1d620b9c01d0eb905c600e875e82df00741d14169803a2b5a0b3c01d1579056600e8ad082af00745694151803a28d20a1c01d1441033600e8b90817700745c4408f803a2d1a027c01d1685005e30f822326fa001c00b83dc804f009c29e85370a8600d40278635011e155c982408f809e18d42d7844b017641140668601060a023c62281430cee1b5c610877f07f641b40fa85d4819b00740278635006a009c2a185370a7a00642ab82dc809f007401a80270032497441c849d0b6e00dc1f884c10eb60a4a01ac01d006a009c92e86090a6e089c0f040358176009c2a185410a6e14f400c844b0b5e18d4345867b0d1e0334822803703e230ec01a81510292013a01ac01d006e41142a185370a7a05440a58149183a213c1f89405006a065a066c5370a7a150c2ab9362817706840d28bf7017606840d288b281771a3c9b14035820a0cc2013c01d003203340b885af0c6a00d4013875b060a4e3c0a14027806a006406681710d1e05bc042868f0d6a02ec1ab8333004d00d60b8803502ae007404582651085055e0b88169006b05c431a85af089603340c2815726ca05cc0c4804d188a10dc0b0803502ce0aa40ac41898d6a4d8a0b9c185009a00740b885af030a4d949b186b5073210dc0c4911d02e50626162937f0ca505ce0b8844b030a16bc0ab936526c61ad43988125000e19ec0668449258a496436c817303f20b120abc68b02ad06160b884490b5e112c06694190efe4e4c00e8603034218d400c8965030a1a8c16e91fb031e1cc436c8189112e1e1472080b71f1d063e00e86a300324d1c16e418994020f2c4eb41858c6a06844b28603003207c461d867b03b205cc44084370d6a313c0c586af030a06220c5c9471be9062600e81db0dd2120c5b341859402275c11b86a7033a02d20b9c4dd20d905c60b88173093a1dfc00c808b030a007413281e1258a17620c2c77f098204b20b9c01d0d9e05c4132808b02e650240f04173803a1b3c0b88265011600dc0d080cd003205840a880e701ea0adc15e89a910ea41a4034860323521d6a0b8c8b3011a114400e88390c122552066c01d208a033422582911071033682280cd02de05c44aa816982d2306c62d8249198d05a6224816882e31a3c042808d08a105be9f2883904ae210a0b4c95510860f942fa8cc4819b007414880cc82cf146425041598e2e41b41a440cd8d9e16bc822801917ee4c140ab81250d6a003c003843706ae02ec9b280cd004e1c4c0af8cd120da4b141f841578d9e051e3439364828718041998472825b00743ad408b8952022c3bf4129a0e6002a090c431001502c606d80b0822f00741484113803a1d842d98293256e4d92058c5810342164c36c8116811f0ccc047407180e2002a050c35b0a6202841ad83b9120a14b43c984cf04690206840800a80bf10f4930800a80af007400c859080470df4944400b80164cbc02b858d003a008c02f87590016015c2c88191022612440588081025902c60898bb116a62754522942904e10206089809d02423b0202fc02300ae017c05885150016044ca308081025a04a4a3480548253044c096838101f2044c141839113322d3a058c58d00ad017e5a98023175e002c089828506c604bc74f40578226017c02b836316a5015e089805700be048401180b106ca2d3c2608b4b200e202c86181428243044c5d8836516a1017e00e80230eba002c760402380be130408980190162008c137812116962afc2a384f706fe20fc08981470243044c00c80b1004609bc1ba81210afe2e9a090c11306ea0064058802304de0d942b0405f803a002c089801900ae1d6c5d8812916a1008e08980230016017c5a983691d3d017e089800b06c63a7a02cc3650049002e00580238506044a005c01d00be016409084a70226008c00585df140e12dc4c98ae301a303e41c840598226002c068805901a2044c0c38157148a0f6c50b415781a2044c0059481155d04e6184805b0a15034609084a70016264a02cc0b10a0603445574023804600640058ade8047002c090805f0226008c56f400b8242017c089800b00b2) (ReplayFast.packedGroup 6 0x17fc005406f80de002a06ec5ed001502962fc800a814317f400540978be2002a04ac41d0015019e033800a80db01b4005407d8a1a002a034c3fd001501861fd800a80b31464005403d863a1712015c03d00c2227c0158059001600f40c8806900fa291c0ca89e5141901f624880a480d300f452e809f00c1016601e8a5d00c222b40158191032a016427e901b030a01f40be810b063a0da4141809f00d227ec14a83091ecd01a6839806900de1aec00f86e101b209aa03ec02b2036061424d803d14ba01840c8819500b213f425282ff00fa1f5c028805b07e62c4c4fd403d80c200ac0c8819500b213f404b803d02fa0254289901b030a0c74392838101f20da404f947700a21f3c23587870d76047c06c85c4812b00ac0c8819500c2025c1c080f90016028404a94770f9602bc3f6840715d102860c88491014a027a04bc02b032206540308097030a2f4c80d83170605025e0158191032a025c028805b062e2a9c30290a70141025e04b80a181422ef204bc02b03220164030819509fa025c1c080f9203e50f4048863b25ce4cf43cb878310de047c8b580d9251e2db204bc38101ba025c57f40dd8322002c0ca80f9054a036494788eb16d902860508afe812b0df404a8022813f0da405f407d998203ec8ff4075851204e2030c07d035200ac0c8819502a203e40d98059013e002c0309195019901860c8819509fa2a840be800b01f2016c392854b0a2a01d407e84cf0fca1dd43c1885700c2442c06e81c908da18ac39d86bb0962105446e40dd801602640fb93b52079027e0d9802b032201640ca815101f201f40d4805b09fa03f43c1811f01b2027c0e480a102ad027ea1e863b013e4a3c027407d83661c940a88059005606440ca807d2036061406e817d1cba024404c901f0391037620287250a96076427e907300ea1aec37386e501fa1fd442b81ab09661cec2d180dd0c5a1f7a03ec1b30e4a05440158191032a016427e807d02fa397417e809101320fcc81a81c880fb00ac0c8819502a206cc02c80f90016017425284fd00fa03340e887250a9607640ea8075099e1b9c3728123009e07b404f89a70f7a18ec3f2878308721854885830f01b211e4105826b1df9048e28a86ef08d20ccc00581e1032206540a782a7046a055c1b680970f5a0a9203ec7250dbe01d202cc059036600ac0c8819502a202ec03e804f105e1304066407d80b24b1405d4075a80e055a02cc05900ea2f240e98af080eb00ac0c88195258a13048db90dd030a0f8435d9211053211e403e87910fce406c005805d0a0e104c26792c280b3293c2608a5d005606440ca8a5b061a4af4506402b827600ac02c80750a06517440590c302da048c52d8bd91419048e0b6812300b204ec03a81150a06517440580af0056212403e8bc716d6065c8bc416d8246016409d80750a065174405802b02a2033405d9265000245e40f6412380b204ec03a850328ba20342f3880b0056048c0a880cd24ca51ac000947303d9048e02c813b00ea140ca2e88170faa51e402c802b024604ea03ac19500b200ac09d8221053a01d452d816d0e86479a03ac07503290a760ca8221005604ec0a880cd02da2a62110c13b00b215240159007101a179c1108151019a4a0ca35800128e6013a110c059005604ec03a812381c2296a03ac13b0a922124941935d16d50166015813b17a629740918afe805705cc09d829d005601d402c8a2880eb29742608a4f200e202c8618cc102fa0c7440685e709ee1c942a482a70ff201d416386bb06d2424a02cc05914b901d61608958805704ec14e84c100560ce45e4402b8276151c27b8a33053a05cc15081ed063a1bbc14e817302de3edc7638fad032e08841d680750a3a00ac7c042a1863a129c0cb812f20710a76260813b02a206cc05d84f728ba202c07ec0fd02ad0a664238b6a838316142c185f30382137446e42978256307a117c6050015028632380a081df126c005407581d61474a2380510216036c09d8075001603bc21d81eb84d6007a03ac1eb09124dc440b87790192025c57f8a6f00ea2b1a001cb0500063dd41178f4084ff1a342d9422b864a0c44121822b1b75088613f8196811714e4045844c83b7349c204840f1a49062e218800b03b608840c58d34844310242078d3283b710c40058f8b1a6e102c7c24101852e02fa029c0530d1e1a440ed40b5817e040405a840d189d00d601a822084d351a44b7426584d202fa12ecff11ac210347f642399eaa3fbc11c8fbe8497005412541bd817e09740de8265081608e47a840e581ca1fda14bc2bb08b211da148c201022d0a3e206838e849b37ec6768dff08620932142c40318a109de24a800a84e309dc138427f82de503a13bc36306d22da2138c1af06ce063a134cd2704720dbc7f242659aba102c7f4425d881e10246aa82391a49091e1ef8120847f009c445422d8a8e475a0ffc40d05a907be4d48c1e83173e0c2068f8a817f02fc0f7818b03fe09420c5c0bf031604ba101c203022d07be05f8035025d0636219800a81ab4c0c01c80d4817f08b44a2822d03de0634132817308f2158c92580bf1b0d07be0c6892d04ba158c0b9892d031a1a4c0f7422d831a34c46758247047e08b40018d111a424adc132c44b0d121a341324267893a002a0ffc1ff025e099624e893b001507be132868d0d32)) (q (ReplayFast.packedGroup 6 0xd3c13587670a6e01b4017803108f213cc27f93710fba0fcc40787e7082e175c8aa868d03964c22035c00101b601960358065052e03a2000c07d012603ac085800100ca01ac0f5400180fa024c08580eb0002019c03681ea8003000403e80eb015601dc01780310e521f72055cc3d000201f45ed80d7200e202c861897f0636041c02a804301560be436d80e1046102ae06b9007102e1f54927897e800301f48c980ed00fa024c083810b000209ac19840019d52078c09991390d76144441e8c15095201f4083805501564dfc06f82eb0001037e020841b09e500064bf85530de60ba4096842701be00041c081df1515037e06f8a2a81573aa44bf81330a2203b441e913900fa024c15c8161183e02ac02180670db60bc427f836d2251024e18d918480fb154c02a801b00f9015e2a9800d00aa006c02b809300fb2c2c424807c81af2d840008a24812701545ed909b013e25fa02bc00d00ae154c06b805480fb2f6c509405781d6040a02acc3d17b6024c0a1400d801a03340c989bf06d2217a006c055137e064c02b800d019a121c999880b218601e44c74057801a01f424880570916061c4b791a70c5609f44c7400d80fa064c32d82270356450c31d800d028226fc695886f0faa4572006c1ab087a064c066801b134203dc02c86ef089e06ac11391430c7610f4238854f10f6064c0a88139136e42ec4b7810922fa003207bc0cd0356089c8a1863b137a26fc98b838480fb26d407b814b02d605ec4db807d097d052e4da81930296033423d898e829726d423e863d032605040ab89be81ef26d407b89b702f6052c0b5c65b02d6088c07781850ac905ee31e8193019a006c240908f21764a5c4d0809112de202c0878373248105ae0c980ef237e061c134414b8c7a064c23e89bf029603340a081579a5621ac41a9458829711f44df863d03264ccc4088835266903de1f089b502a223c41fa847d0a0a03da0a0c193070216344b7413d89822a1a09dd007102220d427b811b196a20ac4438737051e0162082c61907dd040e28e832881ff15242aa40d78036027c586403d8286006c509403980720cd406d80cd06d202fc1418c3d108a00f40758c1f0ece01ac25c8493022e00ea01ec43d00ce011401f9371091211c49238811092618ec41a8be3005500e626080eb01b61474066801b161a2d8c2e886ef288e401c40685e7007a1aec2a384f7108a499c0b08493015600ec03581168037006c1b4803901ae218c51680cd01ae13045b190070706202a06bc039019a035c754897f18cd035e06b80ff06f203345b782550c89035e01c80eb190228b201cc01b06d226fc066850301ad006e00d80391d52040c4df8103003623c40668103027a263a081c0cd01f60bfc00d832d010100e60668103007221cc4b74039820600e4066903128aa26f2081c103017e04cc61e4103803600e4066918522721aec0768511059a05840a0814b0d624ce460f810523ca019c27f93711016203c057880720122fd451540398982006e08182ff003600e41b683770b0d00e60818301007203344098b608073033400d810305fe218c4db84f70a8e50ec41f401b819a040c00d8b63144a05ac561401b819a0c0427b82cd260646d4066854709ee0b3498180391f6e1b34015801b09f1040e16680cd020604ec0bd410382ae0334081817d10e626da0bec0cd06f6433a0abc911019a055c48388cb219d055e066815702fa26dc95488170faa230c561417d819a0a0c41b4157819a040c0ab817b876228920abc2cd019a04ee98190ce8207060ca3180e9007e02fa066c18f16d22b1413888bd04f62d5c0158493004e02ee21e844e80c301840e4404d86f20bfc07d90b70099013e1138474809b0e44565402b809a00ac0a48160809b013c05d817303420132027c0f501ce03cc06680d90056060c0ca80bb02e604ec02781030b5205f40ab81b302ee06e44a1817a8373013c1b2892e836700ac08780bb0276140c027916524820db40bd8b5b06ca06e20bdc0bb02762b1c04d8b5882af02ec09d804f2552203c3c3880b218600ac2d4817d021e140c21e800d22ca4904392836d02ae07641f0844f035640848854157809e02ec09d8b5f11c62d6a081c0bb027605cc0278bc91056401c0ec86bb101e205c1f087e70f0e1f54a158aff01360dfc5de83b5087a0bec186844f17a611e40d5871900ba1062066c0bb02e6013c141812f1d55028e05189a881771634015404f8056052406680bb09ca013c0c3817b1972040a027c1b301760334027836702e6331205dc0bb0207033402781b306ce055c0979322817700ac0a480cd009e15445ed858d02c2065409d80d901ea140c05d81d907c206cc1b3891f24aa206a066c02b02064e34992813b032a140c0fb80cd03661c94a36880d258a2ae405d41f78206177c0154103820600ac2c68172820705f40fb84c100564e2409d81b3017613dc08141f7819a07dc0be420b82a222120fbc1b300560bcc28081038f2a055a009c013020507b6092824083c309b4a0441c18b120702055c537015501ee00c807a802f069400b4015802a253a0ecc4f7045904d600c813483ab1bac26141d38bc202fa03bc40500ed074620283f0801710d400541c9885a002a0d5c48f001506a6211800a82db1094005415187d2002a09cc3ed0015048e301800a81fb) (ReplayFast.packedGroup 6 0x3f454685dd0a92517405c93f1101a04f446e811b116d008e00680010082016c4fb804d019a0084800880b015e008a026c0010082003402d8021003200ac026805513ed0136010800d0002010402d803d003200ac146801b00524e240c39401026a072c0eb8b2b14c50106026858d001a0104010804d003200ac4fb800100ab2a3407c814514c5008e0118a62809b03340068041151a00340108369116a298a020c041019a1634010828900020104066801900560c24285804d10de28b403c8a02809b0104066803d09820084144800106121f543b7811d01b2217402684fd11c203e413a8a02809b00042858a24808300f4260804d0082205a026c0010a064072020c001004201040a483090ede0fdc08e40418aa600f4260800100420c240068115032e013418e80410f32239a026c01b00022c1c3a08a128083078c18481150dde0c744738c39008208f403940218042033400c802b000201540e281fd087a1244113846f092210f400c810508d900860008503011e517440b8779001a066c140811700b60134010828b019200ac23c802700a603c48d74053984a308c2ec83cc809b0004281808f28ba205c3bc800d03360a0408b805b022a0fac07f8489099634d4015849303690086048821d036900360068027007a008430083270dde013402c8267039247ac09084ef00d201bc8dc84d0809b00340138001007a008497980cd00ba12249b8880d214a014c02681890e4a01ac68b81c50136059a035c03d25e603342a48027064e1bbc315873b0d76042c93684f10cee1a340e091eb1a26220425c86f10d6e1692026c03d004200349798001019a4dc440b87d5101a429419386ef022a0da404f9477009a0db431590550e7a29ac9b54053807a008400692f3000203349b888170ef212240478283099602440268443247e2d7404d8aca809b00040669371102e1de414180cb09961f542448027022a466c2298455032e1afc8218111021e014c47b400d807a008419386ef000200ac143800d019a400440b8779009a01ac0b985c90e3608bc065824f048901ae0268001005600340669001102e1de4143803d00b2032c127823a809b0134000802b001a03348008811106a205c3bc848d0a060a1c01e8021064e0e3c33785d70c7605cc2e4831f0c7a01645ae805d07b210f49cb404d800200ac00680cd2002204441a880d214a123401e8021064e516c2eb804d005618bc1b4873d0d7605cc38c404d801a000401580cd2002204441a848d28b6175c2a4862f101a429401e8021064e086c0b991990e750036015803d00420c9c0008515009a023c392862f00aa07140fe8491045e089c0e4884b07c2054435d81bb09fa003202ac08f08be02642c68142809b00ac1438021007a0004026805500d62d74a3485fb145a061c0cf406b8a2a00ac0fe8491269e089c094914305de11b202acabb0b1a28b2026c03d0a2a00ac143802106d2163402682170765013631783270f9a1f4485288350e7a1aec42585d7053e08ba010c01b00020664586804d00560084066858d14264c0c068402180360664586862f06d200042818020809b006c0cc8b0d06d2006406688b51555006e000804d003600640668503011e1e540b3401b809a006400d404d809a01ac516803d00aa006c0158001030e0a348df84f5113609dc5ae406b80aa00ac000828d07b50156026802b028601542c680cc80ab00042468fff101e1e1c0a480fb00aa0fdc8854055807a00042468fff101e1e1ca19819b066613040a480fb045e0fdc01e80590376154c0008fff101e1e1c28181a3023e20ac1f080510d76216c0c6404d8056000402680cd0036140c4418166809b00ac0008165059a4c0c02681cf038a01ac113805480d700040268165059a4c0c0e781c50a0e0bf41f98055843639740489034807b00f4047803d00aa033400c802b000223bc5b74055800200f45b7830d01c62b2a01ec00100aa00f406692a9102e1f54a429477061a235a01ec03d0071015601e802b0032067436f80010a121c9401e802b019a04b42a4944d28ba0db4405880d101e205c86190a5100e1de4905863b00aa07e40358199021e4904048806d037607cc4ca80cf0e761c0408d862b0bae1a7434d826f115501b60a4845680d70004284945d101e201c2a4909f10522c9c03681ba80ab450400080cd0dbe085ca26403d807a0154392819d0dbe000403580cd030e050ca03816680d700040ce85090a924004405880d101e430c852880722921aec0f981190415015602a803d0cb60614035406d8d76082a035c00125161b7c186861100d6061c0668549091a038497286bb04162b0a035c001022a065c02bc22301de159202ac03d00ae015451540578002061c06690011016430c03c8ac880ab000407c8054807b00f402b91410285015e32d8185290500f600080f9007a027402ac145159100f6000865b030a067402a80cd0ad600f430381c480ab00040ce85090cb606142a4848d20023b441c2880b101a203c0f490c3214a201c3f3878703564524a2b81f2807b088c0778566801b152c91b4001801a00040c880cc8073006401540318d2a072a000c553001a015402b80010062218c01c803c8063003402b80010dde147401881e301d60d3c0204031801a015c000806b0dde041c06d851d00a203a40958161183e))) (q (q (ReplayFast.packedGroup 6 0x256253800081274fd40004091a51e0002047d1650001022619e9042810f10dc00040858e62000203ec635005501ee34a802a80f31a3c01540778cfe00aa032c67d0055018e33b802a80bb19d4015405582aa0002029c6a10055013e31b802a80831a2c015403f8d0e00aa01dc14f000100ce15780008033196c0c2400f81d602c2003c007025e1a4434c8955000e04bc01382670d2e1a643488291017e09741278e0719e210346fe4007807e001c0d0803a800f00fc007800705c2074c0198019008100ce03d82e0800f00fc0038033043d00fe007930510724df409b825b26c900ee01d803f102a00cc10f84c503c6348a019c03f011a053c22985b700c603bc0d48032807f003c95b937d007d00ee00780bf05c2112c0e986c300761a240ff826680770b842d881b10896003c05f81d3062a010401d81130b9e053c08983330b6600041b383630292053460e81ad01aa0e840df88310431010618a802b050e03bc248805d0b1a053c0c880ad0c46014a016c08d0aa217643428b1d02aa098c020400f80f2013c0a78161005a04ac0128055260a095c0f68685001e00149b580ef032d0156027814f00f24ebc032801901de12442b1831500aa2fa40314065a75e01e4027814f02c204ac012802d00664dac0078077004e0194092807b84be16ca032d22d102a0784170403384ce06ac18a8032809f013c03282e126ae4c12032d3a90d6a20e2027c11100f22fdc032804f001e001c135936b01de05b40cb8453000a05dc1c6404f97ee019403c821f26120b84027827f0629013e17085b10292056c0cb807b0ac6013a03ccbf702be4cbc0b186c70e8e08940a4814d2612010c06a8205056e05bc178406385c2023413684530b3e018a03bc31502e60a4a03ac1270cd101ce05492b7045501b638a87110ac901ae22884550882411460380e503c901a64198f9280c7115c0e8400d80b20032027d0530b65012e12481ee8093037401540478cb605ca020c55106a2480a01fc68d0df5004600886310cda199c7e4403d99a6327c3338cde806700ac0b986550cb900962a88024803b007400040258a9a065a005c08526c500160058149000a0094149831526c90096005812f000b0014034914102ea04348bf80271352001c93491eb0d22099c9b586fa80170094013800b029205fc0c38172804b0524005817f030e0094934825f23d500960128bf7000a310c01981ed2609009609786990d1e009c22a40158342079c459400b800a05d48a04005a4820014005813124820014016917f26b2002c102803f007900463188fbf0cca3f0a005c0150022002a00ad241000a00fc8bf802d26d64d6401282df008100469208005007e45fc016935903ea07ec01e400ba482001401f800b0342028c00a917f00160014920802d26b2080401f802500221a344c682e080230014920802d22fe4d6410081a1007e05242a88011138e007c04487e1047e151200ad17f00160014920802d26b205240738201005a271c18a82e080170014920802d22fe4d641088551004a00fc0978699010a021c5f289d90021001601280f505be49042a8806b000a1a540058015131a011c02482b504250126035800524820b7c07a8025009e002e34a868f0d3203cc042806303420adc000804b0b6e114422081d103de012400580590259012e090824704a20d0419f81db1e65001692080f300d6009416f81490aa22fdc025806d010a0b8415e82c10d0e01cc002812d1352022467e88a880e708549aa406d809649040a48551010e049441c8c41123e410c0ae404ba48201ac012804b05c21a3411f406b804a0b7c0b940638b1e0212012c0f3248205242a8802500c6021c57781250496116a031c1492482018c000806b06b1018e2a8833d00c6331403683451e920adc1194063867a018c6fc8073046e3d32039cccd0aa201b6043891e80c70cf42a8806d010e01cc031891e80e7021c2a880d302a60ad402382d1123d01b619f83411e6e01ae15b936280d3069c0d2898b00020d140348341067e3cda034c1a7034a262c0008a9f0689018e652833f1999013e0a482628097021c817403188f200ac2458485091a01a40318031017a02dc036865f0cc6012c70285971ba9012e027806b0396374c5fd8bfd0b4e012c06381c715ce29a44b48191141201d4311406b825e01ac6e9406d816e02f40978dd6806300c46b980c3025e38fa018c02b00d2018c333865f0cc601b47308e5b1c7a083c018406d8056198c333848b00d2018c03681cb1c76169c82983cc80db04bc71d806b84120284829930480d311e409780c480c7018c09783d680c710440978cf680c306f4132823880b7196c09740558cba1a74015404d89be13bc0e44041824608bc0b8403d931a4c12014c0291d2a3aec11b8d8c805336340148e1d0e7e02cc6848291113100a66c68ebb26fa093c76740238d4a00aa010c1230055006e07e802a801b025c0304001809a0334000804100b6003401e813d003600a418e802100aa00ac146848d0046043c2a886ef00ba2a34015805902e608ec38f813b1f5e32bc04a84f280ab000402680cd0a0600f4006801b0082016c014805d00b2008407e8a8d28ba205c09e88dd0faa1aec531882b04f20dfc0314023800201340668503007a010402e8059001a006c02d8029004227dc07c80230056) (ReplayFast.packedGroup 5 0x6dc013800700a247ac00a8a9d061202045db8547237608a200ac94d00de012a007c009004e004400380010316005460a800f000e00040c580e91d4a3a8420480668023005c0088007192200242a880c503c208aa00bc0090072009c00080070052065c008818b002b04ac8d7401184e60a0c0b44009850e000400380150056002498282d50166198c03a80108013001c004801597ee0004003829b08a220e422a82e100d6122c220803700960302004c61f011a0272000c0070012000400d80170536114406580890029006e00080070033009c22a4017841a045a000c0090002010401f80bf00360af404840018b4e00240038287015201cc83280af0146005c0238019022e00f40108c9d0001006610682070f11005e2d38009000e01b400c80c700ad002600b805b0011005e00e8009002e001c143802115b6015a010c287000e3df47c7848d018500760108009003a169c0588031000e00aa010c009005a007403987e1004100b62a680468043007400485a70162001c04c8149015a017c245802a803b005c00382e101121142004c0170072006c004812c803700841498021000e009c8f580b90b65005e00b80bd0035002601f870b0011006e01c809f012a065a00bc0bd000e006c00b8077228613bc270820300f601040168b2e802f02f400d8007003a00cc02e8027007e017c00b93af010500ce02a801b003a068405e8007019216ac043808b2209007605e80bf1071006e00e801b017a001c01080270066014c9b293af01064d94003937d0cad00ce05e8027013500860138041000e115200ec0bd00ee01742e380650eee231200dc0bd019a02f4052801b0092007404280870bd24744327401d817a0084052801b0092015401c8093025a045c003805326ca0284055896300660072066c04900aa1544003807700ba1ddc32c80a70116188205ec0bd002b0054039848b000e11540a8937500b6030614380071072040432b80c123f6375432f8dd6802b005406585a7014602a402d87e105c60002065c8b304060b8205ec007050e016c6498c91017a05e414281a10b56028c0548000817b016c003829b00e7169c05e400582ee0012015c65b00e5002e005802a802b196c00a40c98d7200aa018c65b0061031e32d9366814b029401540c5847e00aa01ac0350055030e19e8270800316fc0004027804e00aa004c009005502fe0a3802a8027004c01540bd8cb6414a05cc33d27f902de0ea80008167196c27d40b18cb6419a057c65b03cd02ae4a180008153196c3b640a38cb62462050c8810055027e9978000813b196c1f7409ba77a00aa04cc65b066d025e0158c370001)) (q (ReplayFast.packedGroup 4 0xc02d80270002001c090806100f202d2001c0050012009c000800723d6003c0c58bf7001a0964034836703c60044022804300264c74226853903c20a14001840904a5004e01c8001009e01f403182610026175405b812c802300ec4d48160801b001c004802723d60034092800700120062006c0070012009c000800f03162fdc01c80110046113490b80a7087e00340968001000e01348f58059039213b402289a918421c7403f400d8072001c00640118012009c000800717ee003c0c591eb260a4d5c017804a801b0034096400f801200e40038283001e06840d28765039a4d940bc80630912120c02f81dc801f0a0c0028009004e00e40008007001e0484128824306ce00ec04b8011091211fc0e14011800e0004126400f8506002401c800f04e60562007c009004e001c0078017050609cc8f581f1038e01bc12480710906007c2578029004a04fc115400f800e002401391eb001e122422a81250455003e004828304e600e40ac4005801200e40088005050606bc2418017036d001600880090072009c0008007031601440078015035e27ac00b8bb908fe013422791af0a821cb406c8197000a06044a9836d018614a404782ff1665005e0038009004e02ea00ac0070012009c05d80110912120c00780070012009c000818b13ba) (ReplayFast.packedGroup 0 0x6016c08b8007006a0004100800a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28560 : (runProg 6 (evenMask 217) (s28560,get4 s28560 0) p28560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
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
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h78 h87 h90 h94 h102 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28560 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3724,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1027,(R Z5223 u87 87),Z1027,Z1027⟩,⟨(R u107 Z1828 107),(R Z6062 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2672,(R Z7023 u70 70),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z200 1),Z4084,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z5361 u126 126),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2057,Z6436,Z2057,Z2057⟩,⟨Z2874,(R Z7307 u16 16),Z2874,Z2874⟩⟩,⟨⟨Z533,Z4516,Z533,Z533⟩,⟨Z1420,(R (R Z5584 u87 87) u126 126),Z1420,Z1420⟩,⟨(R u43 Z2248 43),(R Z6766 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3073 u64 64),Z7475,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z776,Z4940,Z776,Z776⟩,⟨(R u63 Z1582 63),Z5770,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2510 113),(R (R Z6919 u16 16) u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3427,(R Z7666 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1090 u86 86) u87 87),Z5258,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1874,Z6120,Z1874,Z1874⟩,⟨(R u113 Z2718 113),(R Z7065 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z320,Z4214,Z320,Z320⟩,⟨(R Z1276 u26 26),(R Z5406 u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2092,(R Z6498 u94 94),Z2092,Z2092⟩,⟨Z2890,(R Z7336 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R Z588 u16 16),Z4570,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1445,(R Z5678 u126 126),Z1445,Z1445⟩,⟨(R u45 Z2299 45),(R Z6809 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3104,(R Z7569 u94 94),Z3104,Z3104⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4991,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1621 u127 127),Z5802,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2527 49),(R Z6941 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3503,Z7708,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1108 22),Z5281,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z6292 u16 16) u64 64),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2797,(R Z7117 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u8 Z366 8),(R Z4305 u126 126),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u90 Z1353 90),(R Z5535 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2204 u110 110),(R Z6592 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2952,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2952,Z2952⟩⟩,⟨⟨Z618,(R Z4614 u126 126),Z618,Z618⟩,⟨Z1468,Z5712,Z1468,Z1468⟩,⟨(R u109 Z2326 109),(R Z6847 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3182 u64 64),(R Z7600 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z971,Z5012,Z971,Z971⟩,⟨Z1660,Z5853,Z1660,Z1660⟩,⟨(R u49 Z2587 49),(R Z6968 u70 70),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3585,(R Z7783 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨Z1163,(R Z5328 u87 87),Z1163,Z1163⟩,⟨(R Z2020 u47 47),Z6386,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2844,(R Z7169 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z4412 u87 87),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1392,(R Z5556 u87 87),Z1392,Z1392⟩,⟨(R u107 Z2232 107),(R Z6712 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3007 43),(R Z7414 u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4700,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R Z1517 u94 94),Z5740,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2479,(R Z6880 u64 64),Z2479,Z2479⟩,⟨(R Z3316 u126 126),(R Z7632 u64 64),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z999,Z5043,Z999,Z999⟩,⟨Z1731,Z5992,Z1731,Z1731⟩,⟨Z2650,(R (R Z6992 u70 70) u94 94),Z2650,Z2650⟩,⟨Z3642,(R Z7814 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,(R Z5228 u87 87),Z1031,Z1031⟩,⟨Z1849,(R Z6070 u70 70),Z1849,Z1849⟩,⟨Z2676,(R Z7031 u70 70),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z233 65),Z4100,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1218 8),Z5368,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2067 8),Z6450,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2878,(R Z7317 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z551 107),Z4532,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1430,Z5659,Z1430,Z1430⟩,⟨(R u43 Z2252 43),(R Z6773 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3083,Z7483,Z3083,Z3083⟩⟩,⟨⟨Z809,Z4949,Z809,Z809⟩,⟨(R u63 Z1587 63),Z5775,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2514 113),(R (R Z6924 u16 16) u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3437,(R Z7672 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1096 22),Z5264,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1880,(R Z6136 u94 94),Z1880,Z1880⟩,⟨(R u113 Z2726 113),(R Z7086 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z348 u72 72),Z4232,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1283 90),(R Z5415 u126 126),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6536 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2908 49),(R Z7340 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z596,Z4575,Z596,Z596⟩,⟨Z1449,Z5693,Z1449,Z1449⟩,⟨(R u45 Z2307 45),Z6813,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3115 45),Z7573,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z883,Z4996,Z883,Z883⟩,⟨Z1625,Z5808,Z1625,Z1625⟩,⟨(R u113 Z2551 113),(R (R Z6950 u70 70) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3521,(R Z7737 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1112 22),Z5295,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u102 Z1975 102),Z6304,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2810,(R Z7140 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4377 u87 87),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5539 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2214 43),Z6616,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2963,(R Z7380 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4660,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1488,Z5718,Z1488,Z1488⟩,⟨(R u45 Z2332 45),(R Z6852 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R Z7604 u64 64) u94 94),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z5018,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1670,(R Z5858 u126 126),Z1670,Z1670⟩,⟨(R u113 Z2603 113),(R Z6972 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,(R Z7788 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z177,Z3883,Z177,Z177⟩,⟨Z1168,(R Z5333 u87 87),Z1168,Z1168⟩,⟨Z2029,Z6404,Z2029,Z2029⟩,⟨Z2852,(R Z7184 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z496 78),Z4476,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1399,(R Z5568 u87 87),Z1399,Z1399⟩,⟨(R u107 Z2236 107),(R Z6719 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7424,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4724 u126 126),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u22 Z1534 22),(R Z5745 u126 126),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R Z2484 u110 110),(R Z6888 u70 70),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3325,Z7647,Z3325,Z3325⟩⟩,⟨⟨Z1006,Z5048,Z1006,Z1006⟩,⟨(R u102 Z1768 102),(R Z6028 u64 64),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2654,(R (R Z7002 u70 70) u94 94),Z2654,Z2654⟩,⟨Z3656,Z7823,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,(R (R Z5233 u87 87) u126 126),Z1037,Z1037⟩,⟨Z1858,(R Z6086 u70 70),Z1858,Z1858⟩,⟨Z2680,Z7040,Z2680,Z2680⟩⟩,⟨⟨Z300,(R Z4113 u126 126),Z300,Z300⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5379,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u102 Z2077 102),Z6470,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2882,(R Z7324 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z558 107),(R Z4546 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1434 u26 26),Z5666,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2272 107),(R Z6784 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3096,Z7507,Z3096,Z3096⟩⟩,⟨⟨(R u78 Z816 78),(R Z4969 u87 87),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u63 Z1591 63),Z5783,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2518 113),(R (R Z6928 u16 16) u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3463,Z7678,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1100 22),Z5270,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1886,(R Z6168 u64 64),Z1886,Z1886⟩,⟨(R u22 Z2752 22),(R Z7098 u94 94),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R Z352 u87 87),Z4244,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1306,(R Z5525 u87 87),Z1306,Z1306⟩,⟨Z2175,(R Z6568 u64 64),Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R (R Z7353 u16 16) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z605,Z4593,Z605,Z605⟩,⟨(R u90 Z1453 90),Z5699,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2311 45),(R Z6820 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3150 109),(R Z7577 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z932 u86 86),Z5002,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5814 u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6960 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3553,(R Z7762 u64 64),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨(R u22 Z1120 22),Z5300,(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨(R (R u102 (R Z1993 u70 70) 102) u110 110),Z6332,(R (R u102 (R Z1993 u70 70) 102) u110 110),(R (R u102 (R Z1993 u70 70) 102) u110 110)⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7144 u64 64) u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4382 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,(R Z5546 u87 87),Z1362,Z1362⟩,⟨(R u43 Z2223 43),Z6660,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2976 90),(R (R Z7387 u16 16) u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 Z657 109),Z4676,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1506,Z5722,Z1506,Z1506⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6858,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3308,Z7613,Z3308,Z3308⟩⟩,⟨⟨Z989,Z5025,Z989,Z989⟩,⟨(R Z1674 u94 94),(R Z5866 u126 126),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2616 113),(R Z6976 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3617,(R (R Z7793 u64 64) u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z187,Z4056,Z187,Z187⟩,⟨(R u22 Z1203 22),(R (R Z5338 u87 87) u126 126),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2044,(R Z6414 u94 94),Z2044,Z2044⟩,⟨(R Z2865 u64 64),(R Z7261 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 Z501 90),Z4496,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1407,(R Z5573 u87 87),Z1407,Z1407⟩,⟨(R u107 Z2240 107),(R (R Z6730 u64 64) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3041 107),Z7430,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z750 u47 47),Z4927,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1574,Z5754,Z1574,Z1574⟩,⟨(R u49 Z2492 49),(R Z6897 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,(R Z7653 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z1016,(R Z5054 u126 126),Z1016,Z1016⟩,⟨Z1781,(R Z6044 u70 70),Z1781,Z1781⟩,⟨Z2662,(R (R Z7006 u70 70) u94 94),Z2662,Z2662⟩,⟨Z3684,(R Z7845 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,Z5252,Z1042,Z1042⟩,⟨Z1863,(R (R Z6098 u64 64) u70 70),Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z7058 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4200 u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5387,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,⟨Z2886,(R Z7328 u16 16),Z2886,Z2886⟩⟩,⟨⟨Z573,Z4556,Z573,Z573⟩,⟨(R u90 Z1441 90),Z5673,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2276 107),Z6796,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3100,(R Z7545 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4974 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,Z5797,Z1604,Z1604⟩,⟨(R u49 Z2523 49),(R Z6934 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3488,(R Z7686 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1104 22),(R Z5275 u126 126),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1890,(R Z6254 u16 16),Z1890,Z1890⟩,⟨(R (R Z2782 u86 86) u126 126),Z7112,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z359 8),Z4277,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1342 90),(R Z5529 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2179,(R Z6584 u94 94),Z2179,Z2179⟩,⟨Z2942,(R (R Z7363 u16 16) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z614,Z4604,Z614,Z614⟩,⟨Z1458,(R Z5705 u126 126),Z1458,Z1458⟩,⟨(R u109 Z2322 109),Z6825,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3177,(R Z7596 u64 64),Z3177,Z3177⟩⟩,⟨⟨Z959,Z5007,Z959,Z959⟩,⟨Z1656,(R Z5845 u126 126),Z1656,Z1656⟩,⟨Z2575,(R Z6964 u70 70),Z2575,Z2575⟩,⟨Z3561,(R Z7776 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3874,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1158,(R Z5305 u126 126),Z1158,Z1158⟩,⟨Z2008,(R Z6346 u64 64),Z2008,Z2008⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7162 u64 64),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z459,(R Z4396 u87 87),Z459,Z459⟩,⟨Z1383,(R Z5552 u87 87),Z1383,Z1383⟩,⟨(R u107 Z2227 107),Z6694,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2993 u126 126),(R (R Z7394 u16 16) u64 64),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4686 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1513 u94 94),Z5734,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6871,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3312 u126 126) u127 127),(R Z7622 u64 64),(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨Z995,Z5038,Z995,Z995⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5960,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2645,(R Z6980 u70 70),Z2645,Z2645⟩,⟨Z3632,Z7798,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z191,Z4077,Z191,Z191⟩,⟨(R u8 Z1209 8),Z5357,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2049,Z6428,Z2049,Z2049⟩,⟨Z2869,(R (R Z7298 u16 16) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u43 Z519 43),Z4500,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1411,(R Z5578 u87 87),Z1411,Z1411⟩,⟨(R u43 Z2244 43),(R Z6739 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3056,(R Z7455 u94 94),Z3056,Z3056⟩⟩,⟨⟨Z767,Z4933,Z767,Z767⟩,⟨Z1578,Z5758,Z1578,Z1578⟩,⟨(R u113 Z2506 113),(R Z6905 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3399,(R Z7657 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z1020,Z5199,Z1020,Z1020⟩,⟨(R u107 Z1815 107),(R Z6052 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2666,(R (R Z7015 u64 64) u70 70),Z2666,Z2666⟩,⟨Z3713,(R Z7851 u64 64),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,(R Z5224 u87 87),Z1028,Z1028⟩,⟨(R u107 Z1830 107),(R Z6064 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2673,(R (R Z7026 u64 64) u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z206 1),Z4088,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5363,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2058 8),Z6440,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2875,(R Z7308 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u107 Z545 107),Z4520,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1421,Z5653,Z1421,Z1421⟩,⟨(R u43 Z2249 43),(R Z6767 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3075 u64 64),(R Z7478 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z804 78),Z4942,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1584,Z5771,Z1584,Z1584⟩,⟨(R u113 Z2511 113),(R (R Z6920 u16 16) u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3432,Z7667,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5259,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1875,Z6122,Z1875,Z1875⟩,⟨(R u113 Z2719 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z341,Z4216,Z341,Z341⟩,⟨(R Z1278 u26 26),Z5409,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2100 u72 72),Z6518,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2891,(R Z7337 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R Z590 u16 16),Z4572,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1446,Z5687,Z1446,Z1446⟩,⟨(R u45 Z2300 45),Z6810,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,Z7570,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4992,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5803,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2528 49),(R Z6942 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3505,(R Z7711 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1109 22),Z5282,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u109 Z1930 109),Z6298,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u63 Z2802 63),Z7125,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4307 u126 126),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5536 u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2206 u110 110),(R Z6594 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2957,(R Z7373 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u45 Z631 45),(R Z4616 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1471,Z5713,Z1471,Z1471⟩,⟨(R u109 Z2327 109),(R Z6849 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3184 u64 64),(R Z7601 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z972,Z5014,Z972,Z972⟩,⟨Z1661,Z5854,Z1661,Z1661⟩,⟨(R u49 Z2588 49),(R Z6969 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3589,(R Z7784 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z165,Z3880,Z165,Z165⟩,⟨Z1164,(R Z5329 u87 87),Z1164,Z1164⟩,⟨(R Z2021 u47 47),Z6392,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2846,Z7170,Z2846,Z2846⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4414 u87 87) u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1393,(R (R Z5557 u87 87) u126 126),Z1393,Z1393⟩,⟨(R u107 Z2233 107),(R Z6713 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3009 43),Z7417,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R Z4704 u126 126),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R u22 Z1521 22),(R Z5741 u126 126),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨Z2481,(R Z6882 u64 64),Z2481,Z2481⟩,⟨Z3319,(R Z7634 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z1003,Z5044,Z1003,Z1003⟩,⟨Z1751,(R Z5996 u94 94),Z1751,Z1751⟩,⟨Z2651,(R Z6997 u70 70),Z2651,Z2651⟩,⟨Z3649,(R Z7816 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R Z5230 u87 87),Z1032,Z1032⟩,⟨Z1850,(R Z6072 u70 70),Z1850,Z1850⟩,⟨Z2677,(R Z7032 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z237 65),Z4104,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u8 Z1220 8),Z5370,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2068 8),Z6454,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2879,(R Z7320 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z554 107),Z4536,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1431,Z5660,Z1431,Z1431⟩,⟨(R u107 Z2269 107),(R Z6775 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3089,(R Z7485 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z810,(R Z4950 u126 126),Z810,Z810⟩,⟨(R u63 Z1588 63),(R Z5777 u126 126),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2515 113),(R (R Z6925 u16 16) u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3439,Z7673,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1097 22),Z5265,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1882,Z6140,Z1882,Z1882⟩,⟨Z2734,Z7087,Z2734,Z2734⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4236,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1284 90),(R Z5521 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6552,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2911 49),(R (R Z7342 u16 16) u64 64),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z602,Z4576,Z602,Z602⟩,⟨(R u90 Z1450 90),Z5694,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2308 45),Z6815,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u63 (R u45 Z3117 45) 63),Z7574,(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R Z907 u26 26),Z4998,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1626,(R Z5809 u126 126),Z1626,Z1626⟩,⟨(R u113 Z2552 113),(R Z6955 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3527,(R (R Z7740 u64 64) u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1113 22),(R Z5296 u126 126),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u102 Z1981 102),Z6312,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2816,(R Z7141 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4378 u87 87),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5540 u87 87) u126 126),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2216 43),Z6620,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2968 u26 26),(R (R Z7382 u16 16) u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4664,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1490,Z5719,Z1490,Z1490⟩,⟨(R u45 Z2335 45),(R (R Z6855 u64 64) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7608,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z985 u87 87),Z5022,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1671,(R Z5860 u126 126),Z1671,Z1671⟩,⟨(R u113 Z2604 113),(R (R Z6973 u70 70) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3614,(R (R Z7790 u64 64) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z181,Z3884,Z181,Z181⟩,⟨Z1169,(R Z5334 u87 87),Z1169,Z1169⟩,⟨Z2032,Z6406,Z2032,Z2032⟩,⟨Z2853,Z7215,Z2853,Z2853⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4480,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1401,(R Z5569 u87 87),Z1401,Z1401⟩,⟨(R u107 Z2237 107),(R (R Z6722 u70 70) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3028 107),(R Z7425 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4921,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5747,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R Z2485 u110 110),(R Z6889 u70 70),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3326,Z7648,Z3326,Z3326⟩⟩,⟨⟨Z1007,(R Z5049 u126 126),Z1007,Z1007⟩,⟨(R u102 Z1769 102),(R Z6032 u70 70),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2659,(R (R Z7003 u70 70) u94 94),Z2659,Z2659⟩,⟨Z3665,Z7828,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,Z5247,Z1039,Z1039⟩,⟨Z1859,(R Z6088 u70 70),Z1859,Z1859⟩,⟨(R u49 Z2682 49),(R Z7053 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4115 u126 126),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z5380 u126 126),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u102 Z2078 102),Z6472,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2883,(R Z7325 u16 16),Z2883,Z2883⟩⟩,⟨⟨Z559,(R Z4548 u126 126),Z559,Z559⟩,⟨(R Z1435 u26 26),Z5668,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2273 107),Z6787,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3097,Z7526,Z3097,Z3097⟩⟩,⟨⟨(R u78 Z819 78),(R Z4970 u87 87),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u63 Z1592 63),(R Z5784 u126 126),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2519 113),(R (R Z6929 u16 16) u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3464,(R Z7681 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1101 22),Z5271,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1887,Z6182,Z1887,Z1887⟩,⟨(R Z2755 u38 38),Z7099,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4246 u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1335 90),(R Z5526 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2176,(R Z6570 u94 94),Z2176,Z2176⟩,⟨(R u113 Z2930 113),(R Z7354 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z608,Z4597,Z608,Z608⟩,⟨(R u90 Z1454 90),(R Z5700 u126 126),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6822,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u109 Z3151 109),Z7583,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z936,Z5003,Z936,Z936⟩,⟨(R (R Z1649 u16 16) u64 64),Z5839,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R Z6961 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3555,(R Z7765 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3866,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1153,(R Z5301 u126 126),Z1153,Z1153⟩,⟨(R (R u102 (R Z1994 u70 70) 102) u110 110),Z6334,(R (R u102 (R Z1994 u70 70) 102) u110 110),(R (R u102 (R Z1994 u70 70) 102) u110 110)⟩,⟨(R Z2836 u87 87),Z7149,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4384 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1365,(R Z5547 u87 87),Z1365,Z1365⟩,⟨(R u43 Z2224 43),(R Z6672 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2982 90),(R Z7388 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 Z659 109),Z4680,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1507,(R Z5723 u126 126),Z1507,Z1507⟩,⟨Z2435,Z6860,Z2435,Z2435⟩,⟨Z3309,(R Z7617 u64 64),Z3309,Z3309⟩⟩,⟨⟨Z991,Z5026,Z991,Z991⟩,⟨(R Z1677 u94 94),(R Z5869 u126 126),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2617 113),(R Z6977 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3618,(R (R Z7795 u64 64) u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4066 u87 87),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u22 (R u8 Z1204 8) 22),Z5352,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2046,(R Z6416 u94 94),Z2046,Z2046⟩,⟨(R Z2866 u64 64),(R (R Z7264 u64 64) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4497,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1408,(R Z5574 u87 87),Z1408,Z1408⟩,⟨(R u107 Z2241 107),(R Z6732 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3045 107),(R Z7433 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z752,Z4928,Z752,Z752⟩,⟨Z1575,Z5755,Z1575,Z1575⟩,⟨(R u49 Z2496 49),(R Z6898 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3352,(R Z7654 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z1017,(R Z5194 u87 87),Z1017,Z1017⟩,⟨Z1784,(R Z6046 u70 70),Z1784,Z1784⟩,⟨Z2663,(R (R Z7007 u70 70) u94 94),Z2663,Z2663⟩,⟨Z3688,Z7846,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1044 22),Z5254,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1867,(R (R Z6100 u64 64) u70 70),Z1867,Z1867⟩,⟨(R u113 Z2712 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z310 8),Z4206,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5399,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u102 Z2086 102),Z6486,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2887,(R Z7329 u16 16),Z2887,Z2887⟩⟩,⟨⟨Z579,Z4562,Z579,Z579⟩,⟨(R u90 Z1442 90),Z5675,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2277 107),Z6801,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3101,(R Z7563 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4975 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1610,Z5798,Z1610,Z1610⟩,⟨(R u49 Z2524 49),(R Z6936 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,(R Z7687 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3835,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1105 22),Z5278,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R Z1913 u38 38),(R (R Z6260 u16 16) u94 94),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2787,Z7113,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z360 8),Z4280,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1343 90),(R (R Z5530 u87 87) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2201,(R Z6585 u94 94),Z2201,Z2201⟩,⟨Z2946,(R (R Z7364 u16 16) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z615,Z4608,Z615,Z615⟩,⟨Z1464,Z5708,Z1464,Z1464⟩,⟨(R u109 Z2323 109),(R Z6828 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3179 u64 64),(R Z7597 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z960,Z5008,Z960,Z960⟩,⟨Z1657,Z5847,Z1657,Z1657⟩,⟨(R u49 Z2576 49),(R Z6965 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3572,(R Z7777 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3875,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1159,Z5307,Z1159,Z1159⟩,⟨Z2012,(R Z6348 u64 64),Z2012,Z2012⟩,⟨Z2840,Z7163,Z2840,Z2840⟩⟩,⟨⟨Z463,(R Z4400 u87 87),Z463,Z463⟩,⟨Z1384,(R Z5553 u87 87),Z1384,Z1384⟩,⟨(R u107 Z2228 107),(R Z6698 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,(R Z7395 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z698 78),(R Z4688 u126 126),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1514 u94 94),Z5735,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6873 u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3313 u126 126) u127 127),Z7623,(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨Z996,Z5039,Z996,Z996⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5972,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2646,(R (R Z6981 u64 64) u70 70),Z2646,Z2646⟩,⟨Z3633,Z7803,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4078,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1210,Z5358,Z1210,Z1210⟩,⟨Z2054,Z6430,Z2054,Z2054⟩,⟨Z2870,(R Z7301 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u43 Z522 43),Z4504,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1413,(R (R Z5579 u87 87) u126 126),Z1413,Z1413⟩,⟨(R u43 Z2245 43),Z6740,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3061,(R Z7456 u94 94),Z3061,Z3061⟩⟩,⟨⟨Z772,Z4934,Z772,Z772⟩,⟨(R u63 Z1579 63),(R Z5759 u126 126),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2507 113),(R (R Z6908 u70 70) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3412,(R Z7658 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z1021,Z5204,Z1021,Z1021⟩,⟨(R u107 Z1818 107),(R Z6054 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2669,(R Z7016 u70 70),Z2669,Z2669⟩,⟨Z3716,(R Z7852 u64 64),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,(R Z5225 u87 87),Z1029,Z1029⟩,⟨Z1837,(R (R Z6066 u70 70) u94 94),Z1837,Z1837⟩,⟨Z2674,(R Z7027 u70 70),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z231 65),Z4096,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z1216 22),Z5364,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u8 Z2059 8),Z6442,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2876,(R (R Z7311 u16 16) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u107 Z547 107),Z4528,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1422,Z5654,Z1422,Z1422⟩,⟨(R u43 Z2250 43),(R Z6769 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3077 u64 64),Z7479,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z806 78),Z4946,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u63 Z1585 63),(R Z5772 u126 126),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2512 113),(R (R Z6922 u16 16) u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3433,Z7668,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1093 u86 86),Z5262,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1876,Z6124,Z1876,Z1876⟩,⟨(R u113 Z2720 113),(R Z7073 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z344,Z4220,Z344,Z344⟩,⟨(R Z1279 u26 26),(R Z5410 u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6530 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2892,(R Z7338 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R Z591 u16 16),Z4573,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1447,Z5689,Z1447,Z1447⟩,⟨(R u45 Z2301 45),Z6811,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u63 (R u45 Z3108 45) 63),Z7571,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4993,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5804,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2530 49),(R (R Z6945 u64 64) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3506,(R Z7729 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1110 22),(R Z5283 u126 126),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u109 Z1931 109),Z6300,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u63 Z2805 63),Z7134,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4308 u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5537 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2212 43),(R (R Z6598 u64 64) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2958,(R Z7374 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u45 Z633 45),Z4652,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1477,Z5714,Z1477,Z1477⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6850 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7602 u94 94),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z982,Z5015,Z982,Z982⟩,⟨Z1668,(R Z5855 u126 126),Z1668,Z1668⟩,⟨(R u49 Z2591 49),(R (R Z6970 u64 64) u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3591,(R (R Z7786 u64 64) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z175,Z3881,Z175,Z175⟩,⟨Z1165,(R Z5330 u87 87),Z1165,Z1165⟩,⟨(R Z2022 u47 47),Z6394,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2847,(R Z7171 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4416 u87 87) u126 126),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1394,(R Z5566 u87 87),Z1394,Z1394⟩,⟨(R u107 Z2234 107),(R (R Z6715 u16 16) u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7419,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z724,Z4712,Z724,Z724⟩,⟨Z1523,Z5743,Z1523,Z1523⟩,⟨(R Z2482 u110 110),(R Z6883 u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3321,Z7639,Z3321,Z3321⟩⟩,⟨⟨Z1004,(R Z5045 u126 126),Z1004,Z1004⟩,⟨(R Z1754 u38 38),Z6012,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2652,(R (R Z7000 u64 64) u70 70),Z2652,Z2652⟩,⟨Z3652,Z7819,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1033,(R Z5231 u87 87),Z1033,Z1033⟩,⟨Z1853,(R Z6082 u70 70),Z1853,Z1853⟩,⟨Z2678,(R (R Z7033 u64 64) u70 70),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z4108,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1221 8),(R Z5371 u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2069 8),(R Z6458 u94 94),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2880,(R Z7322 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z556 107),Z4540,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1432,(R Z5661 u126 126),Z1432,Z1432⟩,⟨(R u107 Z2270 107),(R Z6776 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3090,Z7502,Z3090,Z3090⟩⟩,⟨⟨Z813,(R Z4967 u87 87),Z813,Z813⟩,⟨Z1589,Z5779,Z1589,Z1589⟩,⟨(R u113 Z2516 113),(R (R Z6926 u16 16) u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3460,Z7674,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1098 22),(R Z5266 u126 126),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1884,Z6152,Z1884,Z1884⟩,⟨(R u22 Z2743 22),Z7092,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4238,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u90 Z1286 90),(R Z5522 u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6554,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2916,(R Z7347 u16 16),Z2916,Z2916⟩⟩,⟨⟨Z603,Z4580,Z603,Z603⟩,⟨(R u90 Z1451 90),(R Z5696 u126 126),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2309 45),(R Z6817 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u63 (R u45 Z3119 45) 63),Z7575,(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u90 Z923 90),Z4999,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1636,Z5811,Z1636,Z1636⟩,⟨(R u113 Z2553 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,(R Z7747 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1114 22),Z5298,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z6314 u94 94),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2819,(R Z7142 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z414 1),(R Z4379 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,(R Z5542 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2218 43),(R Z6626 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2970 u26 26),(R Z7383 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4666 u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1503,Z5720,Z1503,Z1503⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6856,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7611 u64 64),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z986,Z5023,Z986,Z986⟩,⟨(R Z1672 u94 94),Z5863,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2605 113),(R Z6974 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3615,(R Z7791 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z182,Z3885,Z182,Z182⟩,⟨Z1172,(R Z5335 u87 87),Z1172,Z1172⟩,⟨Z2035,Z6410,Z2035,Z2035⟩,⟨Z2859,(R Z7218 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z498 78),Z4488,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1403,(R (R Z5570 u87 87) u126 126),Z1403,Z1403⟩,⟨(R u107 Z2238 107),(R Z6725 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3033 107),Z7428,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4923 u87 87),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1572,(R Z5748 u126 126),Z1572,Z1572⟩,⟨Z2486,(R (R Z6892 u70 70) u94 94),Z2486,Z2486⟩,⟨Z3328,(R Z7651 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z1008,Z5051,Z1008,Z1008⟩,⟨(R u102 Z1770 102),(R (R Z6040 u16 16) u70 70),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2660,(R (R Z7004 u70 70) u94 94),Z2660,Z2660⟩,⟨Z3680,(R Z7829 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1040,Z5248,Z1040,Z1040⟩,⟨Z1861,(R Z6092 u70 70),Z1861,Z1861⟩,⟨(R u49 Z2693 49),(R Z7054 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4116 u126 126),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5384,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2080,Z6474,Z2080,Z2080⟩,⟨Z2884,(R Z7326 u16 16),Z2884,Z2884⟩⟩,⟨⟨Z565,Z4553,Z565,Z565⟩,⟨(R Z1439 u26 26),Z5669,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2274 107),(R Z6792 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3098,(R Z7535 u94 94),Z3098,Z3098⟩⟩,⟨⟨Z822,(R Z4972 u87 87),Z822,Z822⟩,⟨Z1599,(R Z5786 u126 126),Z1599,Z1599⟩,⟨(R u113 Z2521 113),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3465,Z7683,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1102 22),Z5273,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1888,(R Z6236 u16 16),Z1888,Z1888⟩,⟨(R u102 Z2763 102),(R Z7106 u64 64),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4248 u126 126),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1336 90),(R Z5527 u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2177,(R Z6572 u94 94),Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R Z7358 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z609,Z4599,Z609,Z609⟩,⟨(R u90 Z1455 90),Z5702,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2320 109),Z6823,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7584,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z941,Z5005,Z941,Z941⟩,⟨(R (R Z1650 u16 16) u64 64),Z5840,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z6962 u70 70) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3559,(R Z7772 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3868,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1154,Z5303,Z1154,Z1154⟩,⟨(R (R u102 (R Z1995 u70 70) 102) u110 110),Z6336,(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R u102 (R Z1995 u70 70) 102) u110 110)⟩,⟨(R (R Z2837 u87 87) u127 127),Z7160,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4385 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R Z5548 u87 87),Z1366,Z1366⟩,⟨(R (R u43 Z2225 43) u47 47),Z6674,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u90 Z2987 90),(R (R Z7391 u16 16) u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 Z660 109),Z4682,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1509,Z5732,Z1509,Z1509⟩,⟨(R (R Z2456 u47 47) u64 64),Z6865,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3310,Z7618,Z3310,Z3310⟩⟩,⟨⟨Z993,(R Z5027 u126 126),Z993,Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5954 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2626,(R Z6978 u70 70),Z2626,Z2626⟩,⟨Z3619,(R (R Z7796 u64 64) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4068 u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1206,Z5353,Z1206,Z1206⟩,⟨Z2047,Z6420,Z2047,Z2047⟩,⟨Z2867,(R Z7289 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4498,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1409,(R (R Z5575 u87 87) u126 126),Z1409,Z1409⟩,⟨Z2242,Z6735,Z2242,Z2242⟩,⟨(R Z3047 u127 127),(R Z7444 u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z755,Z4930,Z755,Z755⟩,⟨(R u63 Z1576 63),Z5756,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2499 49),(R (R Z6900 u64 64) u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3392,(R Z7655 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z1018,Z5196,Z1018,Z1018⟩,⟨(R u43 Z1789 43),(R Z6048 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2664,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2664,Z2664⟩,⟨Z3707,(R Z7847 u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1068,Z5255,Z1068,Z1068⟩,⟨Z1869,(R Z6108 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2713 113),(R Z7062 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z314,Z4208,Z314,Z314⟩,⟨Z1254,(R Z5401 u126 126),Z1254,Z1254⟩,⟨(R u102 Z2087 102),(R Z6490 u64 64),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2888,(R (R Z7331 u16 16) u64 64),Z2888,Z2888⟩⟩,⟨⟨(R Z586 u16 16),Z4564,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1443 90),Z5676,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2278 107),Z6804,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3102,Z7567,Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4976 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1619 u87 87),Z5799,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2525 49),(R (R Z6937 u70 70) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3498,(R Z7701 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3840,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1106 22),Z5279,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z6264 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u63 Z2795 63),Z7114,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u8 Z363 8),Z4288,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 Z1347 90),(R Z5532 u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2202 u110 110),(R Z6586 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2947,(R (R Z7365 u16 16) u94 94),Z2947,Z2947⟩⟩,⟨⟨Z616,Z4610,Z616,Z616⟩,⟨Z1466,Z5710,Z1466,Z1466⟩,⟨(R u109 Z2324 109),(R Z6839 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3180 u64 64),(R Z7598 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z962,Z5009,Z962,Z962⟩,⟨Z1658,(R Z5848 u126 126),Z1658,Z1658⟩,⟨(R u49 Z2578 49),(R Z6966 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3575,(R (R Z7781 u64 64) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3876,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1161,(R Z5308 u126 126),Z1161,Z1161⟩,⟨(R Z2017 u47 47),Z6350,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2841,Z7164,Z2841,Z2841⟩⟩,⟨⟨Z474,(R Z4404 u87 87),Z474,Z474⟩,⟨Z1385,(R Z5554 u87 87),Z1385,Z1385⟩,⟨(R u107 Z2229 107),(R Z6700 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3002 43),(R (R Z7397 u16 16) u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4694,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R Z1515 u94 94),(R Z5736 u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6874,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7626 u64 64),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z997,(R Z5040 u126 126),Z997,Z997⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5978,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2647,(R (R Z6983 u70 70) u94 94),Z2647,Z2647⟩,⟨Z3637,Z7805,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4079,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u8 Z1211 8),Z5359,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2055,Z6432,Z2055,Z2055⟩,⟨Z2871,(R Z7303 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u43 Z525 43),(R Z4508 u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1418,(R Z5581 u87 87),Z1418,Z1418⟩,⟨(R u43 Z2246 43),Z6745,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3067,(R Z7457 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z773,(R Z4935 u126 126),Z773,Z773⟩,⟨Z1580,Z5768,Z1580,Z1580⟩,⟨(R u113 Z2508 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3417,(R (R Z7659 u64 64) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z1022,Z5205,Z1022,Z1022⟩,⟨(R u107 Z1819 107),(R Z6056 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2670,(R (R Z7021 u64 64) u70 70),Z2670,Z2670⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,(R Z5226 u87 87),Z1030,Z1030⟩,⟨Z1840,(R (R Z6068 u70 70) u94 94),Z1840,Z1840⟩,⟨Z2675,(R (R Z7030 u64 64) u70 70),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z232 65),Z4098,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5367,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2066,(R Z6448 u64 64),Z2066,Z2066⟩,⟨Z2877,(R Z7316 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z548 107),Z4530,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1423,Z5657,Z1423,Z1423⟩,⟨(R u43 Z2251 43),(R (R Z6770 u16 16) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3079,(R Z7482 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u78 Z807 78),Z4947,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1586,Z5774,Z1586,Z1586⟩,⟨(R u113 Z2513 113),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3434,Z7669,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1094 u87 87),Z5263,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1879,Z6132,Z1879,Z1879⟩,⟨(R u113 Z2725 113),(R Z7081 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4228,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1281 90),(R Z5413 u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6534 u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u49 Z2902 49),(R Z7339 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z592,Z4574,Z592,Z592⟩,⟨Z1448,(R Z5691 u126 126),Z1448,Z1448⟩,⟨(R u45 Z2306 45),Z6812,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3113 45),Z7572,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4995,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5805 u126 126),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2549 113),(R Z6947 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3519,(R Z7736 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1111 22),Z5294,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u102 Z1972 102),Z6302,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u63 Z2807 63),(R Z7139 u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4376 u87 87),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5538 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2213 43),(R (R Z6600 u64 64) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2960,(R (R Z7376 u16 16) u64 64),Z2960,Z2960⟩⟩,⟨⟨(R u45 Z634 45),Z4656,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1487,(R Z5715 u126 126),Z1487,Z1487⟩,⟨(R u45 Z2330 45),(R Z6851 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7603 u94 94),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z5017,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1669,Z5857,Z1669,Z1669⟩,⟨(R u113 Z2602 113),(R Z6971 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3599,(R Z7787 u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z176,Z3882,Z176,Z176⟩,⟨Z1167,(R Z5331 u87 87),Z1167,Z1167⟩,⟨Z2026,Z6402,Z2026,Z2026⟩,⟨Z2850,(R Z7172 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4472,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1395,(R Z5567 u87 87),Z1395,Z1395⟩,⟨(R u107 Z2235 107),(R Z6718 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7422 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z736,(R Z4716 u126 126),Z736,Z736⟩,⟨(R u22 Z1528 22),Z5744,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R Z2483 u110 110),(R (R Z6885 u16 16) u70 70),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3324,(R Z7643 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z1005,Z5047,Z1005,Z1005⟩,⟨(R Z1756 u38 38),(R Z6025 u64 64),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2653,(R (R Z7001 u70 70) u94 94),Z2653,Z2653⟩,⟨Z3654,Z7820,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1034,(R Z5232 u87 87),Z1034,Z1034⟩,⟨Z1856,(R Z6084 u70 70),Z1856,Z1856⟩,⟨Z2679,(R (R Z7036 u64 64) u70 70),Z2679,Z2679⟩⟩,⟨⟨(R Z244 u70 70),Z4112,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1245,Z5378,Z1245,Z1245⟩,⟨(R u102 Z2076 102),(R Z6460 u94 94),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2881,(R (R Z7323 u16 16) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z557 107),Z4544,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1433,Z5663,Z1433,Z1433⟩,⟨(R u107 Z2271 107),(R (R Z6778 u16 16) u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3091,(R Z7503 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u78 Z815 78),(R Z4968 u87 87),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u63 Z1590 63),(R Z5781 u126 126),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2517 113),(R (R Z6927 u16 16) u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3462,(R Z7677 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1099 22),Z5268,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1885,Z6160,Z1885,Z1885⟩,⟨(R u22 Z2749 22),Z7095,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4240,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u90 Z1287 90),(R Z5523 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6566 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z604,(R Z4584 u126 126),Z604,Z604⟩,⟨(R u90 Z1452 90),Z5698,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2310 45),Z6819,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7576,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u90 Z924 90),(R Z5000 u126 126),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z1647 u64 64),(R Z5812 u126 126),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2554 113),(R Z6959 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3540,(R Z7758 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z3862,Z139,Z139⟩,⟨(R u22 Z1115 22),Z5299,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R (R u102 (R Z1991 u70 70) 102) u110 110),(R Z6316 u94 94),(R (R u102 (R Z1991 u70 70) 102) u110 110),(R (R u102 (R Z1991 u70 70) 102) u110 110)⟩,⟨(R Z2834 u127 127),(R Z7143 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4380 u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1361,(R Z5544 u87 87),Z1361,Z1361⟩,⟨(R u43 Z2222 43),(R Z6628 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2971 u26 26),(R Z7384 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4668 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1505,Z5721,Z1505,Z1505⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6857,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3307,Z7612,Z3307,Z3307⟩⟩,⟨⟨(R Z988 u87 87),Z5024,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1673 u94 94),(R Z5864 u126 126),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2614 113),(R Z6975 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3616,(R Z7792 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z183,Z3886,Z183,Z183⟩,⟨Z1201,(R Z5336 u87 87),Z1201,Z1201⟩,⟨Z2043,Z6412,Z2043,Z2043⟩,⟨(R Z2864 u64 64),(R Z7229 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u90 Z499 90),Z4492,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1404,(R Z5572 u87 87),Z1404,Z1404⟩,⟨(R u107 Z2239 107),(R Z6727 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3035 107),Z7429,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4926,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1573,(R Z5750 u126 126),Z1573,Z1573⟩,⟨(R u49 Z2490 49),(R Z6895 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R Z7652 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z1009,(R Z5052 u126 126),Z1009,Z1009⟩,⟨(R u102 Z1774 102),(R Z6042 u70 70),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2661,(R (R Z7005 u70 70) u94 94),Z2661,Z2661⟩,⟨Z3683,Z7833,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1041,Z5249,Z1041,Z1041⟩,⟨Z1862,(R Z6094 u70 70),Z1862,Z1862⟩,⟨(R u49 Z2694 49),(R Z7056 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4192,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5385,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2081,Z6478,Z2081,Z2081⟩,⟨Z2885,(R Z7327 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z568,Z4555,Z568,Z568⟩,⟨(R u90 Z1440 90),(R Z5670 u126 126),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2275 107),Z6794,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3099,(R (R Z7538 u64 64) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R Z828 u72 72),(R Z4973 u87 87),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1601,Z5796,Z1601,Z1601⟩,⟨Z2522,(R Z6933 u70 70),Z2522,Z2522⟩,⟨Z3467,(R Z7684 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1103 22),Z5274,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1889,(R Z6244 u16 16),Z1889,Z1889⟩,⟨(R u102 Z2772 102),(R Z7109 u94 94),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u8 Z357 8),Z4272,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u90 Z1341 90),(R Z5528 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2178,(R Z6580 u94 94),Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z612,Z4600,Z612,Z612⟩,⟨Z1457,(R Z5703 u126 126),Z1457,Z1457⟩,⟨(R u109 Z2321 109),Z6824,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3176,(R Z7587 u64 64),Z3176,Z3176⟩⟩,⟨⟨Z958,Z5006,Z958,Z958⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5841 u126 126),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R Z6963 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3560,(R (R Z7775 u64 64) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z149,Z3873,Z149,Z149⟩,⟨Z1155,Z5304,Z1155,Z1155⟩,⟨Z2006,Z6340,Z2006,Z2006⟩,⟨(R (R Z2838 u87 87) u127 127),Z7161,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z455,(R Z4388 u87 87),Z455,Z455⟩,⟨Z1371,(R (R Z5549 u87 87) u126 126),Z1371,Z1371⟩,⟨(R u107 Z2226 107),(R Z6688 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2988 90),(R Z7393 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 Z663 109),Z4684,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1510,Z5733,Z1510,Z1510⟩,⟨(R (R Z2457 u16 16) u47 47),Z6870,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R (R Z3311 u126 126) u127 127),Z7619,(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨Z994,Z5036,Z994,Z994⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5956 u70 70),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2628,(R Z6979 u70 70),Z2628,Z2628⟩,⟨Z3620,Z7797,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4076,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1207 8),Z5354,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2048,Z6422,Z2048,Z2048⟩,⟨Z2868,(R Z7294 u16 16),Z2868,Z2868⟩⟩,⟨⟨Z512,Z4499,Z512,Z512⟩,⟨Z1410,(R Z5577 u87 87),Z1410,Z1410⟩,⟨(R u43 Z2243 43),Z6736,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3052,(R Z7452 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z758,Z4931,Z758,Z758⟩,⟨Z1577,Z5757,Z1577,Z1577⟩,⟨(R u49 Z2505 49),(R Z6904 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3397,(R Z7656 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z1019,Z5197,Z1019,Z1019⟩,⟨Z1807,(R Z6050 u70 70),Z1807,Z1807⟩,⟨Z2665,(R Z7012 u70 70),Z2665,Z2665⟩,⟨Z3708,(R Z7850 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R Z5256 u126 126),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1870,Z6112,Z1870,Z1870⟩,⟨(R u113 Z2714 113),(R Z7064 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z317,Z4212,Z317,Z317⟩,⟨(R Z1275 u26 26),Z5405,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u102 Z2089 102),(R Z6492 u64 64),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2889,(R (R Z7334 u16 16) u94 94),Z2889,Z2889⟩⟩,⟨⟨(R Z587 u16 16),Z4568,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1444,Z5677,Z1444,Z1444⟩,⟨Z2294,Z6806,Z2294,Z2294⟩,⟨Z3103,Z7568,Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4977 u87 87) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5800 u126 126),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2526 49),(R Z6940 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3500,(R (R Z7704 u64 64) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1107 22),Z5280,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6284 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u63 Z2796 63),Z7115,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u8 Z365 8),Z4296,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1348 90),(R Z5533 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2203 u110 110),(R Z6588 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2949,(R (R Z7366 u16 16) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z617,Z4612,Z617,Z617⟩,⟨Z1467,Z5711,Z1467,Z1467⟩,⟨(R u109 Z2325 109),Z6843,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),(R Z7599 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z970,(R Z5010 u126 126),Z970,Z970⟩,⟨Z1659,(R Z5850 u126 126),Z1659,Z1659⟩,⟨(R u49 Z2579 49),(R Z6967 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3578,(R Z7782 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3878,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1162,(R Z5310 u126 126),Z1162,Z1162⟩,⟨(R Z2018 u47 47),(R Z6366 u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2843,Z7167,Z2843,Z2843⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4408 u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1391,(R Z5555 u87 87),Z1391,Z1391⟩,⟨(R u107 Z2230 107),(R Z6708 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7411,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z4696,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R Z1516 u94 94),Z5739,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2478,(R Z6877 u64 64),Z2478,Z2478⟩,⟨(R Z3315 u127 127),(R Z7629 u64 64),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z998,Z5042,Z998,Z998⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5980,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2648,(R Z6988 u70 70),Z2648,Z2648⟩,⟨Z3639,(R Z7811 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4080,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1212 22),Z5360,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u8 Z2056 8),Z6434,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2873,(R (R Z7306 u16 16) u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u43 Z531 43),Z4514,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1419,(R (R Z5582 u87 87) u126 126),Z1419,Z1419⟩,⟨(R u43 Z2247 43),(R Z6747 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3072,(R (R Z7460 u64 64) u94 94),Z3072,Z3072⟩⟩,⟨⟨Z774,(R Z4938 u87 87),Z774,Z774⟩,⟨(R u63 Z1581 63),Z5769,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2509 113),(R (R Z6918 u16 16) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3418,Z7663,Z3418,Z3418⟩⟩,⟨⟨Z1026,(R Z5206 u126 126),Z1026,Z1026⟩,⟨(R u107 Z1827 107),(R Z6058 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2671,(R Z7022 u70 70),Z2671,Z2671⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28560 ok28560)
