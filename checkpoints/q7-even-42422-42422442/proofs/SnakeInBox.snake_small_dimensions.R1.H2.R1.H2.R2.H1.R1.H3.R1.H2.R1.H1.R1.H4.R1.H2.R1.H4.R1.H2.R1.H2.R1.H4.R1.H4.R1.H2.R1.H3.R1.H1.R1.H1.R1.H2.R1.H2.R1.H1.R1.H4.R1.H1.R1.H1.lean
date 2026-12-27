import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s36752 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 130855843250256) (lf 90117)) (node (lf 1324080283297005574) (lf 9371720687753653223440) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 99135164195684672269221896) (lf 1008906382693105694) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 122604673695752) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499205) (lf 3441021) (lf 1062942977795948586) (lf 110510650499205)) (node (lf 59926672416805) (lf 7084261376612771282968) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028331806735) (lf 9371864816135868874792) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452495) (lf 1004417077522071594) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 927828394321764490) (lf 1144003926154002462) (lf 1098982775300456510) (lf 927828394321764490)) (node (lf 1098981675319574692) (lf 9371900836136794882072) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1531287650886656082) (lf 109964048269376) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2023669) (lf 74770549178376) (lf 2023669) (lf 2023669))) (node (node (lf 1261056275853262856) (lf 900825489529700416) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1432179870104240158) (lf 900822184887795740) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1728715) (lf 1135023666544738388) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 846774596010393614) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3408207) (lf 8707628904894762926116) (lf 1335443)) (node (lf 57727112241189) (lf 9371756716550672252944) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 9298023791147809767454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 1062972117136277518) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885804043) (lf 878307490117713936) (lf 127550328602672) (lf 2885804043)) (node (lf 1062944631225090188) (lf 6641602569237720039448) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191291231262545068174) (lf 819754099771080748) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7047094321) (lf 127558314950712) (lf 7047094321) (lf 7047094321))) (node (node (lf 10035389090457605734408) (lf 12080021539) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11511056563710483300376) (lf 1144001175226662940) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 581655) (lf 138552290541646) (lf 581655) (lf 581655)) (node (lf 16980598971) (lf 846754804666581004) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 1144027565989544014) (lf 12550627475) (lf 12550627475)) (node (lf 1144019321196298398) (lf 1008918473160097820) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1040479) (lf 9298077849736501100602) (lf 1040479) (lf 1040479)) (node (lf 3391773) (lf 130852890460196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1351813) (lf 3375457) (lf 855774093315080228) (lf 1351813)) (node (lf 57728185999369) (lf 7527136352371890192400) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634004080183119200394) (lf 9372080983420424912926) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 14966882372) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217707533) (lf 954870333587488792) (lf 1071984262045827120) (lf 42334217707533)) (node (lf 92487031319405306755432466) (lf 113259898847256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436448841) (lf 9371846803936382615596) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 1071979320014913604) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147957907) (lf 13691805772) (lf 12147957907) (lf 12147957907)) (node (lf 105015911276715) (lf 918828887084204060) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023575) (lf 9371783757939645825076) (lf 2023575) (lf 2023575)) (node (lf 16980549869) (lf 846766899294666764) (lf 16980549869) (lf 16980549869))) (node (node (lf 105014031999119) (lf 756683904920027152) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 8264898036627138740254) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 8265060184905422045248) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 13153894448) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 91263223595046) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 711652306021744664) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 1135007172930797608) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 122608164306980) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891648401546) (lf 139651063988252) (lf 129754989428792) (lf 918828891648401546)) (node (lf 1482805) (lf 7822257240352062128152) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 12886392896) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664330421) (lf 9127198728) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1677910023) (lf 107215270101056) (lf 1677910023) (lf 1677910023)) (node (lf 103916399665325) (lf 837768490630152220) (lf 103916399665325) (lf 103916399665325)) (node (lf 1777865) (lf 1144016572148334650) (lf 1777865) (lf 1777865)) (node (lf 17114783935) (lf 882808890453426188) (lf 17114783935) (lf 17114783935))) (node (node (lf 88253503491431971867082756) (lf 6641539514444890226704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 105563719991326) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 9371900862525073948744) (lf 7852630117) (lf 7852630117)) (node (lf 3178809) (lf 15972810808) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 130857722298476) (lf 1106053)) (node (lf 127005875314855) (lf 105562780467216) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147973) (lf 7379535385880762466334) (lf 128106595147973) (lf 128106595147973)) (node (lf 108203214782563847118569510) (lf 1004417075240370184) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 110511187435657) (lf 3359103) (lf 1062942977796014122) (lf 110511187435657)) (node (lf 103915460059301) (lf 7822131139562495524888) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 9372080988917983051816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654017663182) (lf 14161510448) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 9346855575561) (lf 107214598897704) (lf 1071971073140834384) (lf 9346855575561)) (node (lf 135802505322663) (lf 774706000279355420) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443482325) (lf 123158187999296) (lf 16443482325) (lf 16443482325)) (node (lf 1908953) (lf 103363220275208) (lf 1908953) (lf 1908953))) (node (node (lf 10268893321) (lf 927847087293972544) (lf 10268893321) (lf 10268893321)) (node (lf 140200686117051) (lf 1135009369000722460) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 1144052856032051324) (lf 1663131) (lf 1663131)) (node (lf 3244301) (lf 8781695092272004923406) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 103365099257892) (lf 2483101701)) (node (lf 31338833174537) (lf 918834389206007824) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 9298059819944828796958) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638012073) (lf 14966636582) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476770955) (lf 107212584484888) (lf 104466221613104) (lf 11476770955)) (node (lf 3288703017) (lf 7527046284777389129752) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 7822230229749414133804) (lf 1712209) (lf 1712209)) (node (lf 1657385142991847472) (lf 134155384815672) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 114908697043081) (lf 1490979) (lf 114908697043081) (lf 114908697043081)) (node (lf 11585104751532957843482) (lf 864783491727163420) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827033) (lf 139652204838996) (lf 1827033) (lf 1827033)) (node (lf 16846315707) (lf 93467883945996) (lf 16846315707) (lf 16846315707))) (node (node (lf 19059154970) (lf 1135030264486920288) (lf 19059154970) (lf 19059154970)) (node (lf 1441187619047669808) (lf 1135020364117164060) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2089183) (lf 8265096210403906191418) (lf 2089183) (lf 2089183)) (node (lf 3522845) (lf 12617826342) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1062939679261130788) (lf 1006706695)) (node (lf 128104447385737) (lf 9371810759746200797200) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 102265856147496) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 15839518828) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017446539126980612) (lf 107212987154460) (lf 882803388063350834) (lf 81000834017446539126980612)) (node (lf 102816485367955) (lf 139648178307096) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510223433) (lf 9371900847131911159852) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 1071984269629177960) (lf 16443662517) (lf 16443662517))) (node (node (lf 14295441541) (lf 15033720928) (lf 14295441541) (lf 14295441541)) (node (lf 138001528610987) (lf 1144008871808172060) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385289) (lf 9298077846437966217268) (lf 5973385289) (lf 5973385289)) (node (lf 16980353213) (lf 765688906225369100) (lf 16980353213) (lf 16980353213))) (node (node (lf 999903581552427150) (lf 100065222033424) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681115943859833552900) (lf 6641602572536254922782) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 9298086860234290741312) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 15972810800) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 1062940778772693030) (lf 40133852274697)) (node (lf 1053944578930204834) (lf 837753097467166744) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306155323533) (lf 7527109343968265453608) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 1062972118612672548) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43432789811215) (lf 10603749406) (lf 1071961172301299768) (lf 43432789811215)) (node (lf 64325255864357) (lf 7527136356769936703512) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008921229322190992) (lf 14228570196) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800691) (lf 114358336749576) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671562903) (lf 116560447692884) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472885) (lf 1008905279020367900) (lf 139101174472885) (lf 139101174472885)) (node (lf 614427) (lf 954868686333313088) (lf 614427) (lf 614427)) (node (lf 2089213) (lf 1071960074803331084) (lf 2089213) (lf 2089213))) (node (node (lf 99517413531813) (lf 7379409277394614468624) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503794375) (lf 116558836432926) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 9298167931624653324364) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 13960183888) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 747687701855387684) (lf 1597573)) (node (lf 1035927981128999074) (lf 123154966773776) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595147913) (lf 8264979101420431556638) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1004392886252634124) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379382255801213173892) (lf 3473791) (lf 1062952877561839658) (lf 7379382255801213173892)) (node (lf 130304812884139) (lf 92369177608216) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967751) (lf 105564659515436) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976913) (lf 127558314950704) (lf 7449976913) (lf 7449976913))) (node (node (lf 44531361898505) (lf 1008898686447255592) (lf 8781587032269226901566) (lf 44531361898505)) (node (lf 1107986125593821334) (lf 837756396002066460) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729159) (lf 123158724870216) (lf 729159) (lf 729159)) (node (lf 8389615723) (lf 855787292420718600) (lf 8389615723) (lf 8389615723))) (node (node (lf 2080612379) (lf 1135014321366990912) (lf 2080612379) (lf 2080612379)) (node (lf 140200551866551) (lf 954868679756480540) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305037) (lf 9298023806540972556346) (lf 15101305037) (lf 15101305037)) (node (lf 3408145) (lf 97867541135396) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 1098968476816900132) (lf 4630814725)) (node (lf 26940786647049) (lf 1144014370574942224) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181295691) (lf 9371864810638310735902) (lf 7181295691) (lf 7181295691)) (node (lf 7315742795) (lf 1826864) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 10201096216) (lf 129754989428784) (lf 13624270987)) (node (lf 35737416572945) (lf 9297933715856727310360) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523155985) (lf 837769597792239660) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662515) (lf 127557510332520) (lf 16443662515) (lf 16443662515))) (node (node (lf 114358941237384) (lf 12482723875) (lf 114358941237384) (lf 114358941237384)) (node (lf 105016045559979) (lf 954855485616750620) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728711) (lf 837769598329110580) (lf 1728711) (lf 1728711)) (node (lf 1711436586065756268) (lf 12617613324) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 175926222979120) (lf 1144037459110920220) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457315920) (lf 9372080998813587701818) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473695) (lf 11408900138) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3228003) (lf 936852087592583204) (lf 10134560903)) (node (lf 1044928033423917192) (lf 7600977371862391160848) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124496039062568972) (lf 123156577386536) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501035) (lf 1004393987374891044) (lf 8389501035) (lf 8389501035))) (node (node (lf 112709673787531) (lf 13087719452) (lf 1062952878098710578) (lf 112709673787531)) (node (lf 133603213631667) (lf 918834389742878744) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858317001) (lf 102266661453876) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980549861) (lf 5239505895649074839560) (lf 16980549861) (lf 16980549861))) (node (node (lf 116558434287748) (lf 16913031292) (lf 116558434287748) (lf 116558434287748)) (node (lf 9224227824150620029098) (lf 12885426204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973286937) (lf 9371954894725486215220) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544902529118) (lf 936825693676109836) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 352291) (lf 918813493921284112) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 7600833264370896437278) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 9371900858127027437632) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 114361155321906) (lf 3309867) (lf 3309867)))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 936839987327336486) (lf 84122371432583)) (node (lf 1417261) (lf 927825091356753944) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 9371783751342576058408) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930401964) (lf 122606686961702) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87420906365063) (lf 107214598815774) (lf 1062977062656868408) (lf 87420906365063)) (node (lf 12685058227) (lf 9298023787849274884120) (lf 12685058227) (lf 12685058227)) (node (lf 680003) (lf 105565599039546) (lf 680003) (lf 680003)) (node (lf 2089207) (lf 738665108900970504) (lf 2089207) (lf 2089207))) (node (node (lf 12282159251) (lf 138551552819324) (lf 12282159251) (lf 12282159251)) (node (lf 1135012671898730668) (lf 105565330604060) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1810643) (lf 1008916279908368456) (lf 1810643) (lf 1810643)) (node (lf 2072801) (lf 104463134605326) (lf 2072801) (lf 2072801))) (node (node (lf 125906229469349) (lf 9297870661063897497616) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503777927) (lf 819754098831556638) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 9371954909019137376334) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 16376103028) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 9002758795676143108132) (lf 1597575)) (node (lf 1384489) (lf 7084360451406527102992) (lf 1384489) (lf 1384489)) (node (lf 119310502109321) (lf 7527136360068471586846) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 1004392886386851854) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793767399556) (lf 13087408144) (lf 1098976173398310960) (lf 7379454317793767399556)) (node (lf 130303739076749) (lf 7600815246673852039192) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 116559775957036) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449747505) (lf 1099000916571226162) (lf 7449747505) (lf 7449747505))) (node (node (lf 44533509398541) (lf 918841537910636588) (lf 8781695128555888640080) (lf 44533509398541)) (node (lf 35737953542169) (lf 927828389891653660) (lf 35737953542169) (lf 35737953542169)) (node (lf 974931) (lf 123158993305676) (lf 974931) (lf 974931)) (node (lf 8523833403) (lf 1071960074534895624) (lf 8523833403) (lf 8523833403))) (node (node (lf 3959676955) (lf 1144024269602144328) (lf 3959676955) (lf 3959676955)) (node (lf 1144019871287689398) (lf 927851479636181020) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 16980353229) (lf 8265042167208377647162) (lf 16980353229) (lf 16980353229)) (node (lf 3375385) (lf 107763145932836) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 8707664933691781955620) (lf 13221568645)) (node (lf 57727112224777) (lf 7600896307069098344464) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 9298113863140357341214) (lf 13758980235) (lf 13758980235)) (node (lf 7181262891) (lf 1540179) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 837759151089598488) (lf 1044949469739221040) (lf 1155085)) (node (lf 11215908654132547092496) (lf 102264782405656) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6510223439) (lf 1008906383632629804) (lf 6510223439) (lf 6510223439)) (node (lf 68727329415253) (lf 129757338894444) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269907) (lf 12886237248) (lf 1269907) (lf 1269907)) (node (lf 103916399648923) (lf 11543085084) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023647) (lf 1008906384169500724) (lf 2023647) (lf 2023647)) (node (lf 16980599029) (lf 134149814779916) (lf 16980599029) (lf 16980599029))) (node (node (lf 10551960982613777367054) (lf 6862873421732043227152) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 614467) (lf 6862945487022662680606) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 8265042170506912530496) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195173) (lf 11945787440) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3359079) (lf 8560145024297365651492) (lf 11208351879)) (node (lf 10994736881380184383522) (lf 9298086833846011674640) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130305886871749) (lf 837769597523804200) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315497005) (lf 1004400584444756004) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 112161125400604) (lf 9003074055346641010738) (lf 112711552868493)) (node (lf 8929061901273753084066) (lf 7084387477402337886232) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912858284177) (lf 123157382692916) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443547829) (lf 6124958618387998687240) (lf 16443547829) (lf 16443547829))) (node (node (lf 116560313385092) (lf 1144021519816441908) (lf 116560313385092) (lf 116560313385092)) (node (lf 9224227823600260169882) (lf 14227767324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368537) (lf 918836590779400250) (lf 14564368537) (lf 14564368537)) (node (lf 115457101795695841518534718) (lf 9002812825677532119052) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1400995) (lf 1143993478645252112) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 9371720695450234617886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 8265060189303468556360) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 12751192120) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110511187370119) (lf 3219847) (lf 1062952877293404198) (lf 110511187370119)) (node (lf 24741897609229) (lf 6346391613663047041048) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 8265006128515753967656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 1004410480183771174) (lf 8523735143) (lf 8523735143))) (node (node (lf 113810124955783) (lf 954870333990141982) (lf 882809993186279486) (lf 113810124955783)) (node (lf 12685058213) (lf 9371864807339775852568) (lf 12685058213) (lf 12685058213)) (node (lf 1728659) (lf 116560715481146) (lf 1728659) (lf 1728659)) (node (lf 16577880247) (lf 8560027915313891016712) (lf 16577880247) (lf 16577880247))) (node (node (lf 6715326495144419672198) (lf 864793393975787578) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244511) (lf 116560447045660) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827027) (lf 1135019268498227276) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 6567779558648170446862) (lf 3162371) (lf 3162371))) (node (node (lf 8412490009117514285188) (lf 6862945479326081286160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 900819991636017182) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 9372081013107238862932) (lf 15906676901) (lf 15906676901)) (node (lf 3506497) (lf 130854635290686) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 134154378182736) (lf 90119)) (node (lf 1324114368224616482) (lf 98965710602256) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 99135754491495030974873608) (lf 1135007172259708958) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047274535) (lf 122604673761288) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325701) (lf 3473789) (lf 1098971775351783466) (lf 92919001325701)) (node (lf 59926672416781) (lf 7379409281792660979736) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465414) (lf 9371900844932887904296) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696983758) (lf 1044957720505810986) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 927828394321764486) (lf 1144021518340046878) (lf 1071964476071067716) (lf 927828394321764486)) (node (lf 105015642841255) (lf 9371954879332323426328) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531287650685304900) (lf 112163071557696) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2023657) (lf 103363220209672) (lf 2023657) (lf 2023657))) (node (node (lf 1261056277933662230) (lf 900827140743299136) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 1432213954964701214) (lf 918836583665713180) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 2056403) (lf 1144030865799495764) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 882808890587643918) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3440975) (lf 9002776810074652622884) (lf 1597587)) (node (lf 31339370061863) (lf 837769595913191440) (lf 31339370061863) (lf 31339370061863)) (node (lf 7969930299079227113608) (lf 9371810767442782191646) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257833) (lf 14161313828) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033517067) (lf 1008895936393117712) (lf 129749620293680) (lf 5033517067)) (node (lf 1062952877763674252) (lf 819749700382326808) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092566125297806) (lf 6862999537914772619308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657385143260479568) (lf 129756532932664) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 79724190736521) (lf 12080930868) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 11274616860) (lf 1531963) (lf 1531963)) (node (lf 974871) (lf 139651802185806) (lf 974871) (lf 974871)) (node (lf 17114816755) (lf 7674485122781442850828) (lf 17114816755) (lf 17114816755))) (node (node (lf 12550627467) (lf 1008922877850550356) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 1135019264605519900) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 9371864826031473524794) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 134151425392676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1613957) (lf 3408225) (lf 882795691481956388) (lf 1613957)) (node (lf 92919941079177) (lf 7600923328666862616592) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 94569274638376) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 14966980688) (lf 16846282987) (lf 16846282987))) (node (node (lf 42334217805837) (lf 1008913529116033048) (lf 1071986461069115440) (lf 42334217805837)) (node (lf 102816619602099) (lf 116558433779736) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510223437) (lf 8265060173910305767468) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781798452) (lf 1062972121565462608) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14295441555) (lf 13826023502) (lf 14295441555) (lf 14295441555)) (node (lf 105015911276699) (lf 927836086473162780) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002143725928598) (lf 7527136372163099492404) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549821) (lf 7674584201973245181964) (lf 16980549821) (lf 16980549821))) (node (node (lf 999886538786652302) (lf 774698303697944592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 46734412161093) (lf 9297915704756752678942) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 9298077853035035983936) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 13959299120) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3375473) (lf 103365233475622) (lf 1122313)) (node (lf 129204227498123) (lf 756688302966538264) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912724033677) (lf 1144014372185554984) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 1004407181514620964) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 878294296917508126) (lf 130854501072952) (lf 918828891447050372)) (node (lf 31339638579237) (lf 8264979098121896673304) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085524113) (lf 13423263816) (lf 123709085524113) (lf 123709085524113)) (node (lf 134705544077493) (lf 9127264264) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2080563219) (lf 109964250497096) (lf 2080563219) (lf 2080563219)) (node (lf 139100906021045) (lf 864790088797028380) (lf 139100906021045) (lf 139100906021045)) (node (lf 14564270233) (lf 900825490804768832) (lf 14564270233) (lf 14564270233)) (node (lf 17114718399) (lf 936852085981970444) (lf 17114718399) (lf 17114718399))) (node (node (lf 88255274414894044227608610) (lf 819742003263946768) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5302198343) (lf 109961766567966) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 9371954905720602493000) (lf 7315693637) (lf 7315693637)) (node (lf 3211577) (lf 16375513144) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 134156257230956) (lf 1138821)) (node (lf 127004935774343) (lf 109960827043856) (lf 127004935774343) (lf 127004935774343)) (node (lf 110514274869385) (lf 7527109338470707314718) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1044957718224109576) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261177481) (lf 3383707) (lf 1098971775351849002) (lf 110512261177481)) (node (lf 95119232770189) (lf 8264852997332330070040) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 98967589650476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139654017630414) (lf 14966816816) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 26939175854093) (lf 837761900606865448) (lf 1062977068025610344) (lf 26939175854093)) (node (lf 855784546461073558) (lf 10603446300) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16443416773) (lf 138551351017536) (lf 16443416773) (lf 16443416773)) (node (lf 135256306680024) (lf 1044909887320424456) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 14563877001) (lf 954868685058244672) (lf 14563877001) (lf 14563877001)) (node (lf 106115691372703) (lf 1144016568389681180) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 7527136375461634375738) (lf 2056347) (lf 2056347)) (node (lf 3293455) (lf 91270471270436) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 936838887815643172) (lf 4630585349)) (node (lf 57728185999399) (lf 927841588460765200) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 9371846796239801221150) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1049465172316979368) (lf 14161362986) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 878288798956634136) (lf 107764756545584) (lf 13624254603)) (node (lf 35737416605713) (lf 7600833261072361553944) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523156041) (lf 8264952087519248678956) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657384043480219696) (lf 122608298721342) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 79724123619464) (lf 1491107) (lf 79724123619464) (lf 79724123619464)) (node (lf 11585104749883086422042) (lf 900812289282998300) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777863) (lf 138553498501216) (lf 1777863) (lf 1777863)) (node (lf 16846250171) (lf 9395634188) (lf 16846250171) (lf 16846250171))) (node (node (lf 156132597514252) (lf 1144037461594194016) (lf 156132597514252) (lf 156132597514252)) (node (lf 175926223028280) (lf 1144027563506122780) (lf 175926223028280) (lf 175926223028280)) (node (lf 1826975) (lf 9298113878533520130106) (lf 1826975) (lf 1826975)) (node (lf 3359007) (lf 114360350015526) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 1071946878650089508) (lf 2617319431)) (node (lf 92919873962120) (lf 7527172381168909221904) (lf 92919873962120) (lf 92919873962120)) (node (lf 12249124497688531386436) (lf 105564391079976) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15772246187) (lf 15972810835) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017453136398098442) (lf 1335324) (lf 1062947375842525234) (lf 81000834017453136398098442)) (node (lf 133603213615283) (lf 837769596450062360) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750363153) (lf 9298167914032467279916) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576213) (lf 1099005867393450088) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295670937) (lf 15033172035) (lf 14295670937) (lf 14295670937)) (node (lf 102816351084699) (lf 12080021532) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 9371864822732938641460) (lf 5973385241) (lf 5973385241)) (node (lf 139104664527037) (lf 846770197829599244) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140077751713934) (lf 837748699420655632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 819749700784979998) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 9371873836529263165504) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 16375513136) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 1071947978161651750) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 864774695634042904) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629957) (lf 7822257249148155150376) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 1071979317867429924) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9961593089371192508422) (lf 13087522846) (lf 1098982770468175928) (lf 9961593089371192508422)) (node (lf 1387172460461703204) (lf 7600923333064909127704) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008921229322158224) (lf 15033876576) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800679) (lf 129751499767816) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893319) (lf 116561320263764) (lf 10268893319) (lf 10268893319)) (node (lf 139100905971885) (lf 1135006070465789980) (lf 139100905971885) (lf 139100905971885)) (node (lf 1007643) (lf 1008911881861857344) (lf 1007643) (lf 1007643)) (node (lf 17114833089) (lf 8707800028486463782924) (lf 17114833089) (lf 17114833089))) (node (node (lf 95119098552453) (lf 7526983229984559317008) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512007) (lf 123155906297886) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 9371954907919625748556) (lf 6778560549) (lf 6778560549)) (node (lf 3162431) (lf 15570796648) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 846768000416923684) (lf 1138823)) (node (lf 1035920284480454790) (lf 138548129792016) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035269) (lf 9297996769550045495326) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 116011094343692) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454313395251101828) (lf 3506559) (lf 9003074050948594499626) (lf 7379454313395251101828)) (node (lf 130303739125901) (lf 819747501359038488) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858267791) (lf 109962706092076) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449976881) (lf 116010422566962) (lf 7449976881) (lf 7449976881))) (node (node (lf 44533509398543) (lf 1008913530189774888) (lf 9003056047545201262654) (lf 44533509398543)) (node (lf 1107989974220062870) (lf 864777994168942620) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974937) (lf 138551887888456) (lf 974937) (lf 974937)) (node (lf 8389615675) (lf 936852085713534984) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378259) (lf 1144019869408149568) (lf 1946378259) (lf 1946378259)) (node (lf 140200551866527) (lf 1008911876090232860) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980386013) (lf 9371810782835944980538) (lf 16980386013) (lf 16980386013)) (node (lf 3457297) (lf 11006312484) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 801730897383931940) (lf 9463472261)) (node (lf 57727649128485) (lf 7084387473004291375120) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 7822347315643144585246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 14966734898) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 13087473688) (lf 130854501072944) (lf 11476885643)) (node (lf 4362477609) (lf 9371720692151699734552) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 918834391085056044) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 127558315638888) (lf 16846315699) (lf 16846315699))) (node (node (lf 114358941221000) (lf 12483584058) (lf 114358941221000) (lf 114358941221000)) (node (lf 105016045559963) (lf 1008898681950502940) (lf 105016045559963) (lf 105016045559963)) (node (lf 2023635) (lf 864791196093382708) (lf 2023635) (lf 2023635)) (node (lf 208915598884980) (lf 104463000387596) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 10551960965571011592206) (lf 684626310076760080) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575613) (lf 1144052852273938460) (lf 12953575613) (lf 12953575613)) (node (lf 193520556818520) (lf 7527172407557188288576) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490079) (lf 12617859114) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3260771) (lf 1044938478649671716) (lf 11208302727)) (node (lf 127554691580040) (lf 8265060158517142978576) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912724082885) (lf 138549740404776) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501029) (lf 1004396186398179364) (lf 8389501029) (lf 8389501029))) (node (node (lf 112711552835723) (lf 105564055535644) (lf 1071960077353467954) (lf 112711552835723)) (node (lf 133602945163411) (lf 1008906382290452504) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573325) (lf 105565196386356) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980549845) (lf 76974940848136) (lf 16980549845) (lf 16980549845))) (node (node (lf 116560313385106) (lf 17046986878) (lf 116560313385106) (lf 116560313385106)) (node (lf 9224227824150620029082) (lf 13422362652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272277) (lf 9372080995515052818484) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902398014) (lf 1062926485121531916) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 417827) (lf 927820693310242832) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 7822194193255813709854) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 9371954901322555981888) (lf 1925315) (lf 1925315)) (node (lf 3326251) (lf 129754318340146) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92918464454791) (lf 3277175) (lf 1044926379994841126) (lf 92918464454791)) (node (lf 26941055131685) (lf 1008889885857382424) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 7379562412976084877352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413527748780) (lf 122606687027238) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 113809185431687) (lf 837759151492251678) (lf 1099005860212703288) (lf 113809185431687)) (node (lf 134702859460787) (lf 9371810764144247308312) (lf 134702859460787) (lf 134702859460787)) (node (lf 1745107) (lf 109963645616186) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 6567779555349635563528) (lf 2023655) (lf 2023655))) (node (node (lf 10671546503) (lf 139650191573027) (lf 10671546503) (lf 10671546503)) (node (lf 1135011022429913260) (lf 109963377180700) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810635) (lf 1135017069474971720) (lf 1810635) (lf 1810635)) (node (lf 2072769) (lf 114358739402766) (lf 2072769) (lf 2072769))) (node (node (lf 99517413499013) (lf 9371657637358869921808) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 7084360459103108497438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 9372081009808703979598) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 107764890763326) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 6567806592340562624548) (lf 1204363)) (node (lf 26940786663461) (lf 7527082309176361648144) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 7600923336363444011038) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 122608164126734) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 100066498052112) (lf 12616925232) (lf 1138699)) (node (lf 130304812884109) (lf 8264898033328603856920) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532717199) (lf 123156845821996) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315726417) (lf 14966816824) (lf 7315726417) (lf 7315726417))) (node (node (lf 44533509398537) (lf 1008900885470511148) (lf 8781713142954398154832) (lf 44533509398537)) (node (lf 31339638497305) (lf 954849988058529820) (lf 31339638497305) (lf 31339638497305)) (node (lf 679959) (lf 139651667968076) (lf 679959) (lf 679959)) (node (lf 17114833147) (lf 78074720927756) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671579283) (lf 1135019269370642508) (lf 10671579283) (lf 10671579283)) (node (lf 9371810785588751548574) (lf 1008916274136809500) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1135030266232471756) (lf 9298059835337991585850) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3408153) (lf 114360215797796) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155205) (lf 3490139) (lf 8781451909986754379812) (lf 1155205)) (node (lf 31339370061833) (lf 9297996761853464100880) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772278987) (lf 9371900839435329765406) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 1728700) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559947) (lf 864780748853870616) (lf 1062963868517138480) (lf 15944059559947)) (node (lf 1466419) (lf 105563317338136) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 1144014372453990444) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329415221) (lf 130856850522222) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1466515) (lf 13087801408) (lf 1466515) (lf 1466515)) (node (lf 138001394393267) (lf 810742494416699420) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826967) (lf 1144014372990861364) (lf 1826967) (lf 1826967)) (node (lf 16980599021) (lf 6272631652368769122316) (lf 16980599021) (lf 16980599021))) (node (node (lf 86441664369572064459407374) (lf 7084234350616960499728) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 7084306415907579953182) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 9298059838636526469184) (lf 942183) (lf 942183)) (node (lf 3227941) (lf 458800) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 9002866882067200196644) (lf 13355835527)) (node (lf 10994736873683535806474) (lf 9298167898639304491024) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 112713566560397) (lf 864791195288076328) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 116009483042852) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835717) (lf 112163272884252) (lf 104466221613112) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 7379535382582227583000) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085573265) (lf 138550545711156) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443416757) (lf 639585917098639368) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 102266796531770) (lf 1237015) (lf 1237015)) (node (lf 106115557187765) (lf 15033171996) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101272265) (lf 927843790034157626) (lf 15101272265) (lf 15101272265)) (node (lf 17114816751) (lf 103363488710668) (lf 17114816751) (lf 17114816751))) (node (node (lf 1466531) (lf 6198817656675055681552) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 98966650126366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 9371864833728054919240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162419) (lf 13959299128) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110512261111943) (lf 3375485) (lf 8560226090190170095654) (lf 110512261111943)) (node (lf 59926403964965) (lf 86871619387416) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854107422429315212) (lf 9298023796645367906344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 1004417077253636134) (lf 8523735119) (lf 8523735119))) (node (node (lf 711647915559436422) (lf 1008913529518686238) (lf 936853188714823742) (lf 711647915559436422)) (node (lf 134702859460773) (lf 9298086838244058185752) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 123157785346106) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 747672308155727880) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 1135014320964337722) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 123157516910620) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827019) (lf 1144026467752984652) (lf 1827019) (lf 1827019)) (node (lf 3252619) (lf 103363622862862) (lf 3252619) (lf 3252619))) (node (node (lf 8412526037914533249156) (lf 7084306408210998558736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 918834390145531934) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 14161084424) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 134153170223166) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 129757942218856) (lf 155655)) (node (lf 10847144904496058220550) (lf 12214992912) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485877768) (lf 1144014371514466334) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986864231) (lf 116011094310920) (lf 7986864231) (lf 7986864231))) (node (node (lf 110511187370117) (lf 3506557) (lf 801734195918815274) (lf 110511187370117)) (node (lf 59926403915789) (lf 7526983234382605828120) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 9298167911833444024360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017663206) (lf 1099000916034355242) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 927828394254614662) (lf 13087604776) (lf 1044949475376562256) (lf 927828394254614662)) (node (lf 100617327796375) (lf 9372080980121890029592) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368581) (lf 113262583201856) (lf 14564368581) (lf 14564368581)) (node (lf 2007273) (lf 1044909887320358920) (lf 2007273) (lf 2007273))) (node (node (lf 10330573028832560988168) (lf 918839888039215168) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691405495) (lf 927843783054671900) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 1135030263614505056) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 1098981672701820942) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 801730896981262372) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 864791193677463568) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560226109437932765320) (lf 7527172388865490616350) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 14966620196) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 1008913528579162128) (lf 130849266139184) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 6862963498122637312024) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125265038) (lf 7379508371979579588652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657385143260479536) (lf 129757338239032) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 114908697059469) (lf 12080144436) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638576115755) (lf 100066832744476) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038938879508502) (lf 123159530176596) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816747) (lf 8781289767206029213708) (lf 17114816747) (lf 17114816747))) (node (node (lf 837756402512576650) (lf 1144030866671910996) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356228145) (lf 1144026463994478620) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843423) (lf 8265069188806141919290) (lf 1843423) (lf 1843423)) (node (lf 3473693) (lf 11140464678) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 936838887815708708) (lf 13221798021)) (node (lf 128104447402149) (lf 8265006115321614434320) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 98967321215016) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 15571083368) (lf 16040943819) (lf 16040943819))) (node (node (lf 80999653353768227677749252) (lf 1135014318682636312) (lf 1099008059235991600) (lf 80999653353768227677749252)) (node (lf 100617462112403) (lf 123155503644696) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750395921) (lf 9371864818334892130348) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980549875) (lf 1071979320820219984) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295670931) (lf 14228676692) (lf 14295670931) (lf 14295670931)) (node (lf 138001528610995) (lf 1008900880973791260) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777753) (lf 7527172400960118521908) (lf 1777753) (lf 1777753)) (node (lf 16980484317) (lf 8707601870102859120652) (lf 16980484317) (lf 16980484317))) (node (node (lf 999903581552459926) (lf 9663905808) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 9371702681051725103134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 9371864829330008408128) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 15570108464) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852209159) (lf 3408241) (lf 936839987327270950) (lf 40133852209159)) (node (lf 129205167022219) (lf 10200776728) (lf 129205167022219) (lf 129205167022219)) (node (lf 130306960662733) (lf 7084387486198430908456) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590573) (lf 1004417077119418404) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891648401540) (lf 10603487262) (lf 1044939574134423608) (lf 918828891648401540)) (node (lf 64325255864371) (lf 9297996766251510611992) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008921229322191048) (lf 13691699276) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9298262528114529304756) (lf 12617580552) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 2080563207) (lf 112163273752652) (lf 2080563207) (lf 2080563207)) (node (lf 139100906021037) (lf 918833285130780700) (lf 139100906021037) (lf 139100906021037)) (node (lf 1777817) (lf 918839889314283584) (lf 1777817) (lf 1777817)) (node (lf 140204310388927) (lf 1044938477039058956) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88255274378863047984037892) (lf 6862900443329807499280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528711) (lf 112160789856286) (lf 4899528711) (lf 4899528711)) (node (lf 7315693605) (lf 9372081006510169096264) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 12752224318) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 747687701318516772) (lf 1204357)) (node (lf 127005875298439) (lf 112159850332176) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035271) (lf 7600896314765679738910) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1099000913752653832) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261243017) (lf 3408255) (lf 936852087995236394) (lf 110512261243017)) (node (lf 130303739125925) (lf 9297870665461944008728) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967755) (lf 12215222316) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144045712696983758) (lf 122608297689136) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44531361898509) (lf 900812295390167080) (lf 1071984267280367720) (lf 44531361898509)) (node (lf 1107989974220161190) (lf 810734797835190300) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002018649834406084) (lf 139650862661696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 1062924286098341896) (lf 2056315) (lf 2056315))) (node (node (lf 118757524684936) (lf 1008913531800387648) (lf 118757524684936) (lf 118757524684936)) (node (lf 140200686117023) (lf 918839882200645660) (lf 140200686117023) (lf 140200686117023)) (node (lf 9224371956932425629850) (lf 7600923351756606799930) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326223) (lf 93469494558756) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 1044925280483147812) (lf 2483134469)) (node (lf 57727112241161) (lf 1008906381753581584) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 8265060166213724373022) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 14966669354) (lf 1925227) (lf 1925227))) (node (node (lf 10403045515) (lf 774708756306296856) (lf 114361826410544) (lf 10403045515)) (node (lf 4362477613) (lf 7822194189957278826520) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 9297969755648862617644) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 116011631607876) (lf 7852679219) (lf 7852679219))) (node (node (lf 936828446616682632) (lf 1491011) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124557991190806554) (lf 918826688060915740) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023641) (lf 139653010145376) (lf 2023641) (lf 2023641)) (node (lf 9372081034555501134010) (lf 97865930522636) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 156132597514252) (lf 1144037463741677664) (lf 156132597514252) (lf 156132597514252)) (node (lf 175926223028272) (lf 1144030862041055260) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 9371900854828492554298) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 129753513033766) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 1098968476816965668) (lf 2617368583)) (node (lf 127554691580068) (lf 8265042144118633463824) (lf 127554691580068) (lf 127554691580068)) (node (lf 12248998395249496195084) (lf 113260972589096) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224444023324234301610) (lf 15973736558) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017453136398098436) (lf 1597468) (lf 1071954575231483954) (lf 81000834017453136398098436)) (node (lf 133602810945683) (lf 864791194214334488) (lf 133602810945683) (lf 133602810945683)) (node (lf 5436416017) (lf 9371954890327439704108) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576181) (lf 1071986468652433516) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295670917) (lf 15033983072) (lf 14295670917) (lf 14295670917)) (node (lf 138001260109995) (lf 1490972) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 9371900851529957670964) (lf 6510288969) (lf 6510288969)) (node (lf 9335178535360133824700) (lf 8707628891700623392780) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 303139) (lf 864770297587531792) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 6862963501421172195358) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 8265096213702441074752) (lf 1892547) (lf 1892547)) (node (lf 3195179) (lf 11945836594) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 801731996895559718) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 900803493189877784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121509793800333) (lf 8264979106917989695528) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930598572) (lf 1098994318561935396) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87420906365067) (lf 878300893987373086) (lf 1098986069003108408) (lf 87420906365067)) (node (lf 1387172460663054372) (lf 7822284261949826400280) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1008921229187940496) (lf 16912924796) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1684415537856004198) (lf 130851011411976) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 12282175639) (lf 123157517459552) (lf 12282175639) (lf 12282175639)) (node (lf 864795044787683500) (lf 1144013269854748700) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 12765696389844098957338) (lf 1135012671428460608) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 2089185) (lf 90169483231246) (lf 2089185) (lf 2089185))) (node (node (lf 125905692598437) (lf 7600770206279531741200) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503843527) (lf 138549069316126) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 9372081008709192351820) (lf 15906709733) (lf 15906709733)) (node (lf 3244351) (lf 15839232108) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 7674593222366639472676) (lf 1204359)) (node (lf 8486322021408760414342) (lf 139647641436176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 9371783745845017919518) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 122608164110348) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454317793297612932) (lf 3539327) (lf 97860293378096) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 7084306412609045069848) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 112161729380396) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449944145) (lf 122607492333618) (lf 7449944145) (lf 7449944145))) (node (node (lf 26939175837705) (lf 1144006675268616232) (lf 9003074061943710777406) (lf 26939175837705)) (node (lf 9076653868811560468630) (lf 900806791724777500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 139651399532616) (lf 729111) (lf 729111)) (node (lf 8523833459) (lf 1044938476770623496) (lf 8523833459) (lf 8523833459))) (node (node (lf 1946378251) (lf 1144021520621748288) (lf 1946378251) (lf 1946378251)) (node (lf 140200551833759) (lf 1135012667535654940) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 7600959380553625829434) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 12617809956) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122437) (lf 3359063) (lf 7231925407792333471780) (lf 1122437)) (node (lf 31338833158153) (lf 7379535378184181071888) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893214411) (lf 9298086841542593069086) (lf 13893214411) (lf 13893214411)) (node (lf 7449960523) (lf 1728568) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624500363) (lf 100066498117656) (lf 882809985133166640) (lf 13624500363)) (node (lf 3288670225) (lf 98966247473176) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 927841590339813420) (lf 5436465225) (lf 5436465225)) (node (lf 9224480056519836713138) (lf 129754989428819) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (node (lf 138001528627387) (lf 1134999473395925020) (lf 138001528627387) (lf 138001528627387)) (node (lf 1728663) (lf 918834391621926964) (lf 1728663) (lf 1728663)) (node (lf 208915598884972) (lf 114358605185036) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10551960982613777399830) (lf 83572547584016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953567420) (lf 92369580261406) (lf 12953567420) (lf 12953567420)) (node (lf 193520556818512) (lf 7600959383852160712768) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522847) (lf 127554758180906) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 1062952877159186468) (lf 13355786375)) (node (lf 127554691563656) (lf 9371864802941729341456) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306155323595) (lf 139649252048936) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389501005) (lf 122606552743972) (lf 8389501005) (lf 8389501005))) (node (node (lf 95117487743109) (lf 107215269134364) (lf 8707718984583891894322) (lf 95117487743109)) (node (lf 133603213598867) (lf 1135007171857055768) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858316945) (lf 109963242962996) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980549813) (lf 630578717843881992) (lf 16980549813) (lf 16980549813))) (node (node (lf 954862087250788484) (lf 17047249022) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 9224227824150619963546) (lf 13690830876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368585) (lf 864793395250855994) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544365527102) (lf 801717703244398604) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351843) (lf 1008885487810871312) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 8264916051025648255006) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 9372081002112122585152) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 134152364916786) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 1098969576328593446) (lf 110510650499207)) (node (lf 26941055131661) (lf 1134990677302804504) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 7527136365566029725736) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 122608164323366) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 878307491057238046) (lf 1099008059235991608) (lf 113810124972175)) (node (lf 12148170917) (lf 9371846792941266337816) (lf 12148170917) (lf 12148170917)) (node (lf 1728707) (lf 112162668904506) (lf 1728707) (lf 1728707)) (node (lf 2023607) (lf 738665109437841416) (lf 2023607) (lf 2023607))) (node (node (lf 12282224791) (lf 139650191573059) (lf 12282224791) (lf 12282224791)) (node (lf 1135012671898681516) (lf 112162400469020) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2056413) (lf 1144024268729729096) (lf 2056413) (lf 2056413)) (node (lf 1843393) (lf 129751902421006) (lf 1843393) (lf 1843393))) (node (node (lf 125906229502117) (lf 92368640737296) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 837769596852715550) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 9298167936022699835476) (lf 16443613413) (lf 16443613413)) (node (lf 3440961) (lf 114361960628286) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 765702100364902436) (lf 1335435)) (node (lf 31338833174565) (lf 8264952072126085890064) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668971721) (lf 7822284265248361283614) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047028777) (lf 1004410478573158414) (lf 7047028777) (lf 7047028777))) (node (node (lf 1006739467) (lf 107214598701072) (lf 104457765847088) (lf 1006739467)) (node (lf 846771849111306380) (lf 9297915701458217795608) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131405532684431) (lf 138550008840236) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315726385) (lf 122608297689144) (lf 7315726385) (lf 7315726385))) (node (node (lf 10035389090457605750796) (lf 1135014320024813612) (lf 8781713156148537688168) (lf 10035389090457605750796)) (node (lf 35737953443865) (lf 1008893184392282140) (lf 35737953443865) (lf 35737953443865)) (node (lf 778263) (lf 116562057658446) (lf 778263) (lf 778263)) (node (lf 16980599027) (lf 6124958620587021942796) (lf 16980599027) (lf 16980599027))) (node (node (lf 10671579275) (lf 1144026468625399884) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287689374) (lf 1144024264971190300) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 794719) (lf 9371846811632964010042) (lf 794719) (lf 794719)) (node (lf 3424537) (lf 127554355527716) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 9002812838871671652388) (lf 11074117765)) (node (lf 57728186064937) (lf 9371783738148436525072) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893197963) (lf 9298167906335885885470) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 1827004) (lf 16846266603) (lf 16846266603))) (node (node (lf 24740957921293) (lf 878307490654584856) (lf 1071971067906097200) (lf 24740957921293)) (node (lf 11289920815357093109794) (lf 109961363914776) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 5436465169) (lf 8264979109117012951084) (lf 5436465169) (lf 5436465169)) (node (lf 68727329300565) (lf 1004417078864248894) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013723795) (lf 13423370312) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 100067101212700) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023623) (lf 8264979113515059462196) (lf 2023623) (lf 2023623)) (node (lf 16980598973) (lf 6567779557548658819084) (lf 16980598973) (lf 16980598973))) (node (node (lf 87421577519247) (lf 9371630615761105649680) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630403) (lf 7379454321087469649950) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 9371846814931498893376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 1540144) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 9003074047650059616292) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 9371954874934276915216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886871693) (lf 927841590071377960) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 122606552809508) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 774698310208405636) (lf 116559171977244) (lf 114361826410552) (lf 774698310208405636)) (node (lf 8929061900174174208146) (lf 7527109335172172431384) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085556937) (lf 139650057355316) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664461525) (lf 846754804398145544) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677910035) (lf 107214867447866) (lf 1677910035) (lf 1677910035)) (node (lf 106115557187757) (lf 16912449564) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843417) (lf 1008908583326974010) (lf 1843417) (lf 1843417)) (node (lf 17114816703) (lf 1062926485121597452) (lf 17114816703) (lf 17114816703))) (node (node (lf 1351717) (lf 6346391609265000529936) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 12215107614) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 7822347338732888768584) (lf 7047258181) (lf 7047258181)) (node (lf 3227955) (lf 15570108472) (lf 3227955) (lf 3227955)))) (node (node (node (lf 84122371432581) (lf 3391869) (lf 93462246850602) (lf 84122371432581)) (node (lf 59926403964941) (lf 819742003800817688) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 9371810772940340330536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291535) (lf 122608164356138) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7600770206283894702214) (lf 1134996726899245086) (lf 1044939579771912254) (lf 7600770206283894702214)) (node (lf 16443220149) (lf 8265096191712208519192) (lf 16443220149) (lf 16443220149)) (node (lf 12544308436063486623812) (lf 138550948364346) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783927) (lf 747672308692598792) (lf 17114783927) (lf 17114783927))) (node (node (lf 31337759301641) (lf 1144016570873266234) (lf 31337759301641) (lf 31337759301641)) (node (lf 69823350956063) (lf 139650191573020) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 1135020368009855054) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 936826793187737614) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113556504708) (lf 94567664025616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 927841589400289310) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 14966390792) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 127557308317776) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 130857453863016) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 102264245534736) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485861384) (lf 7084387480700872769566) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 122608164077576) (lf 7449927719) (lf 7449927719))) (node (node (lf 92919001391241) (lf 3539325) (lf 9002812842170206535722) (lf 92919001391241)) (node (lf 11068532859376786243596) (lf 7600770210677578252312) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100949364644900102929465358) (lf 9371954888128416448552) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407344877774) (lf 14965735472) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1187857) (lf 100066833752104) (lf 1062963873886077008) (lf 1187857)) (node (lf 105015642742935) (lf 756691601501437980) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804037) (lf 116561118134336) (lf 14832804037) (lf 14832804037)) (node (lf 2007257) (lf 1071931485487235080) (lf 2007257) (lf 2007257))) (node (node (lf 1261056277933662216) (lf 918841539252813888) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 106115691405471) (lf 1008908577555300380) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 1144037462869262432) (lf 2056395) (lf 2056395)) (node (lf 3178765) (lf 8781532962685419290638) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3490127) (lf 90163711967268) (lf 872488965)) (node (lf 57727649128487) (lf 900819990696493072) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 7822320294045380313118) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241449) (lf 14161330214) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403029131) (lf 89620398440472) (lf 134148203675696) (lf 10403029131)) (node (lf 1062952877763625100) (lf 7379472332187444281368) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8781650092016033906830) (lf 7527082324569524437036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657385143260282928) (lf 134154579509304) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 114908697059465) (lf 13087703092) (lf 114908697059465) (lf 114908697059465)) (node (lf 11585104751532957909018) (lf 837761893560287260) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777875) (lf 138552693194836) (lf 1777875) (lf 1777875)) (node (lf 17114816699) (lf 90169349013516) (lf 17114816699) (lf 17114816699))) (node (node (lf 156132597514252) (lf 1135030262339436640) (lf 156132597514252) (lf 156132597514252)) (node (lf 1441187619047669808) (lf 1008919572671741980) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 9298086856935755857978) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 11140530214) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3473761) (lf 1044925280483213348) (lf 1105927)) (node (lf 128104447402121) (lf 9298023783451228373008) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 12215189544) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 15839420524) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000833945388945089052676) (lf 1144021517937393688) (lf 855781789896474674) (lf 81000833945388945089052676)) (node (lf 133602945179827) (lf 138548666662936) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448785) (lf 8265069181109560524844) (lf 5436448785) (lf 5436448785)) (node (lf 16443662549) (lf 1062977070374420584) (lf 16443662549) (lf 16443662549))) (node (node (lf 12147957893) (lf 15033172003) (lf 12147957893) (lf 12147957893)) (node (lf 105015911211163) (lf 1135001672419213340) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 9371846808334429126708) (lf 6510288981) (lf 6510288981)) (node (lf 16980484285) (lf 9002749775282748817420) (lf 16980484285) (lf 16980484285))) (node (node (lf 999903581552459918) (lf 810727101253779472) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115941660810297348) (lf 94568603549726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 8265069192104676802624) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 15838576688) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 1044926379994775590) (lf 22541666230281)) (node (lf 837764100167843978) (lf 100065758904344) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301325) (lf 7379535391378320605224) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307497500845) (lf 1044957720103157796) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 10940039198) (lf 1062953972912341048) (lf 1171471)) (node (lf 64324987412517) (lf 9371783742546483036184) (lf 64324987412517) (lf 64324987412517)) (node (lf 941365585509941392) (lf 13825917006) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 104462731952136) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 113261912809550) (lf 10268893331) (lf 10268893331)) (node (lf 106115557138605) (lf 927840484519739420) (lf 106115557138605) (lf 106115557138605)) (node (lf 1007691) (lf 927847088569040960) (lf 1007691) (lf 1007691)) (node (lf 9408965512754617893054) (lf 1062952875548573708) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 7084261372214724771856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893181639) (lf 113260301500446) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 8265069198701746569292) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 13154877508) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 6567788577942053109796) (lf 1335429)) (node (lf 819747502366670982) (lf 116557896908816) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455614601) (lf 7822257243650597011486) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 14966423564) (lf 15638257863) (lf 15638257863))) (node (node (lf 6198790635083801870468) (lf 3441023) (lf 1044938479052324906) (lf 6198790635083801870468)) (node (lf 103915460059277) (lf 9371657641756916432920) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 102266124582956) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449976937) (lf 116012436029488) (lf 7449976937) (lf 7449976937))) (node (node (lf 26939175854089) (lf 918826693899681832) (lf 1071986466303623276) (lf 26939175854089)) (node (lf 1107989974220161174) (lf 100066161573916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729171) (lf 112163608428616) (lf 729171) (lf 729171)) (node (lf 8523849851) (lf 1098953083654176776) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269787) (lf 1135012670153392192) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 927847081589604380) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 8265006138411358617658) (lf 15101305045) (lf 15101305045)) (node (lf 3375377) (lf 11006246948) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 1062939679261065252) (lf 4630618117)) (node (lf 31339370061861) (lf 1135007171320184848) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302231115) (lf 9298077834343338311710) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 1728560) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 10200834072) (lf 127555966140464) (lf 11476787339)) (node (lf 3288702993) (lf 8264916047727113371672) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 9371756731943835041836) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 122608701374532) (lf 16846332147) (lf 16846332147))) (node (node (lf 114358941237388) (lf 1597622) (lf 114358941237388) (lf 114358941237388)) (node (lf 105016045559987) (lf 927833887449874460) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777815) (lf 139654889193596) (lf 1777815) (lf 1777815)) (node (lf 2072701) (lf 9395699724) (lf 2072701) (lf 2072701))) (node (node (lf 19059154956) (lf 1144052854756982908) (lf 19059154956) (lf 19059154956)) (node (lf 1441187619047669808) (lf 1135030259721961500) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 9371954898024021098554) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440927) (lf 130853024677926) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 882808892064038948) (lf 9597689991)) (node (lf 1044928033423917192) (lf 9371846788543219826704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124497688531386380) (lf 116559507521576) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 16376389748) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 12215148572) (lf 855787295239290930) (lf 95117487743115)) (node (lf 102816619585683) (lf 900819991233363992) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223377) (lf 12215287860) (lf 6510223377) (lf 6510223377)) (node (lf 134706483601589) (lf 1099008066416705644) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 98966248243332) (lf 16912769148) (lf 98966248243332) (lf 98966248243332)) (node (lf 7010609527555859234970) (lf 12482723868) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510288921) (lf 9298167918430513791028) (lf 6510288921) (lf 6510288921)) (node (lf 2089087) (lf 103363488645132) (lf 2089087) (lf 2089087))) (node (node (lf 319523) (lf 900799095143366672) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 7527046288075924013086) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 9298113881832055013440) (lf 1892515) (lf 1892515)) (node (lf 3244331) (lf 12617924658) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605864921497911300) (lf 3277173) (lf 103365233541158) (lf 79791760605864921497911300)) (node (lf 1053944578863022218) (lf 918817891967795224) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886822541) (lf 9297996775047603634216) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 1099000915631702052) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 113809185431691) (lf 100066498166814) (lf 1044949469739221048) (lf 113809185431691)) (node (lf 103915996995749) (lf 8265006119719660945432) (lf 103915996995749) (lf 103915996995749)) (node (lf 696403) (lf 17047142526) (lf 696403) (lf 696403)) (node (lf 2023667) (lf 6125057697579801018376) (lf 2023667) (lf 2023667))) (node (node (lf 10671546515) (lf 123158390030432) (lf 10671546515) (lf 10671546515)) (node (lf 1135012671898730676) (lf 102266795671580) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1827037) (lf 1144019870683217984) (lf 1827037) (lf 1827037)) (node (lf 2089153) (lf 9529851918) (lf 2089153) (lf 2089153))) (node (node (lf 99517145063557) (lf 8264852992934283558928) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893165191) (lf 139648580960286) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 9298167932724164952142) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 15973449838) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 8560036937906308562980) (lf 1335431)) (node (lf 1035927981061849222) (lf 6862999522521609830416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 7379562407478526738462) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 14966439950) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793767399558) (lf 878285499884830736) (lf 855781789896425520) (lf 7379454317793767399558)) (node (lf 130304812884133) (lf 7379454317788934766616) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532717255) (lf 113261241024556) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449944113) (lf 1098994319501459506) (lf 7449944113) (lf 7449944113))) (node (node (lf 44531361882121) (lf 810742501865848876) (lf 8707908152260916215888) (lf 44531361882121)) (node (lf 35737953542185) (lf 918821190502694940) (lf 35737953542185) (lf 35737953542185)) (node (lf 680007) (lf 116561923440716) (lf 680007) (lf 680007)) (node (lf 8523833451) (lf 1062952875280138248) (lf 8523833451) (lf 8523833451))) (node (node (lf 3959660571) (lf 1008916280780783688) (lf 3959660571) (lf 3959660571)) (node (lf 864796144299327646) (lf 1144019866924613660) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16980353237) (lf 7822320309438543102010) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 104464611000356) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 7674647265562168016932) (lf 11074084997)) (node (lf 57728185999397) (lf 7527109330774125920272) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 9371873817837565493278) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 1826872) (lf 7449960491) (lf 7449960491))) (node (node (lf 7453250302387237781643) (lf 107214598766616) (lf 1098982770468175920) (lf 7453250302387237781643)) (node (lf 4362477585) (lf 12215058456) (lf 4362477585) (lf 4362477585)) (node (lf 44535523123217) (lf 954863188104085548) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 129756533588076) (lf 2007157) (lf 2007157))) (node (node (lf 1237139) (lf 13087752250) (lf 1237139) (lf 1237139)) (node (lf 103916399648939) (lf 1144006672784883740) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827015) (lf 927841590876684340) (lf 1827015) (lf 1827015)) (node (lf 208915598835820) (lf 129751768203276) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10551960982613777399822) (lf 819738704729014288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 819747501761691678) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 7822320312737077985344) (lf 15101305041) (lf 15101305041)) (node (lf 3178789) (lf 129753781469226) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 1071960076413943844) (lf 10134610055)) (node (lf 1400875) (lf 8265069165716397735952) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 819754099502645288) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 950357388916310052) (lf 8389500973) (lf 8389500973))) (node (node (lf 112709673787525) (lf 109964249595932) (lf 9002893911361545863218) (lf 112709673787525)) (node (lf 6863008549520194945170) (lf 1144014371111813144) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085573321) (lf 116560312827956) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443547861) (lf 78074452492296) (lf 16443547861) (lf 16443547861))) (node (node (lf 116560313335940) (lf 100067639058484) (lf 116560313335940) (lf 116560313335940)) (node (lf 9224218816401005428890) (lf 13825064988) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777877) (lf 900822192269885498) (lf 1777877) (lf 1777877)) (node (lf 14093884494345342271550) (lf 846774595876175884) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1368227) (lf 1134986279256293392) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 9297933719155262193694) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 7600977402648716738632) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 1540152) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 936852087726800934) (lf 92919001325703)) (node (lf 59926672416811) (lf 1143997876691763224) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707800064226900869260) (lf 7600923341861002149928) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735147) (lf 1004407181648838694) (lf 8523735147) (lf 8523735147))) (node (node (lf 113810124955787) (lf 900827138461597726) (lf 1099009158747635768) (lf 113810124955787)) (node (lf 16443154611) (lf 9298077831044803428376) (lf 16443154611) (lf 16443154611)) (node (lf 1990867) (lf 113262180548666) (lf 1990867) (lf 1990867)) (node (lf 17114783987) (lf 846766899026231304) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159239) (lf 139651064447102) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 113261912113180) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 1008918478931624012) (lf 1810587) (lf 1810587)) (node (lf 139654889996480) (lf 130851414065166) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 6641602578041397330052) (lf 819747500822167568) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 864791194616987678) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 9371954912317672259668) (lf 15906676933) (lf 15906676933)) (node (lf 3473729) (lf 129755123646526) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597579) (lf 3359055) (lf 846770199440212004) (lf 1597579)) (node (lf 22542605918217) (lf 9297969740255699828752) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 8265006123018195828766) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 1004417075643023374) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885787659) (lf 864780748316999696) (lf 114354578456624) (lf 2885787659)) (node (lf 1062952877763674276) (lf 94568200896536) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8781650092566125297862) (lf 139649520484396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315529777) (lf 122609505796152) (lf 7315529777) (lf 7315529777))) (node (node (lf 10035389090457605750792) (lf 1144021519279570988) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1405154423310975000) (lf 1134993975837704220) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 974919) (lf 123159127523406) (lf 974919) (lf 974919)) (node (lf 16980599019) (lf 639588116121894924) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550660251) (lf 1008919579315667022) (lf 12550660251) (lf 12550660251)) (node (lf 1144019871287656606) (lf 927853678659469340) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778319) (lf 8265060181606887161914) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 129753378816036) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 103365099323428) (lf 13221601413)) (node (lf 57727649128457) (lf 7379562399781945344016) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772246155) (lf 9371954882630858309662) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 14966833214) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143965709) (lf 918841536568459288) (lf 1062977062656868400) (lf 42333143965709)) (node (lf 11289920812058490978322) (lf 112160387203096) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 53331750395977) (lf 9371783753541599313964) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329300533) (lf 1099000917376532542) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12013756563) (lf 13691543628) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 837764092583575580) (lf 138001394393259) (lf 138001394393259)) (node (lf 1630359) (lf 9297996781644673400884) (lf 1630359) (lf 1630359)) (node (lf 139105067245757) (lf 738667308461096972) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 105014032031887) (lf 711647907975233552) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663171) (lf 7822176178857304195102) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 7600977398250670227520) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 12751192112) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 9003083054849314373668) (lf 13356032135)) (node (lf 102815948431499) (lf 9372080975723843518480) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510062301381) (lf 1008906383364194344) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639725) (lf 116011094540324) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918813498284261508) (lf 123158389325852) (lf 127555966140472) (lf 918813498284261508)) (node (lf 8929061901273685835922) (lf 7600896311467144855576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912724066449) (lf 12483739706) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664461493) (lf 8781289765007005958152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080579607) (lf 105565331415104) (lf 2080579607) (lf 2080579607)) (node (lf 139101174472891) (lf 17046683676) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101272217) (lf 1135009372893577274) (lf 15101272217) (lf 15101272217)) (node (lf 17114783983) (lf 1098955282677432332) (lf 17114783983) (lf 17114783983))) (node (node (lf 29140078370853) (lf 86871082516496) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 102265185058846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 8265069196502723313736) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 15838576696) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92918464454789) (lf 3416479) (lf 103365501911082) (lf 92918464454789)) (node (lf 26941055082509) (lf 6862900447727854010392) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9371846801737359360040) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 1004410480452206634) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927820697673220230) (lf 1135014319085289502) (lf 1071961177536184382) (lf 927820697673220230)) (node (lf 16443154597) (lf 9298113859841822457880) (lf 16443154597) (lf 16443154597)) (node (lf 1531272257522516036) (lf 139650460008506) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577781943) (lf 8560036922513145774088) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261038683667218440) (lf 1144021520219095098) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 69823216705567) (lf 864793387331960860) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826971) (lf 1144027567264612430) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 1062927584633159694) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 819749699845455888) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 954863187164561438) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 1004392885984198664) (lf 15369543845) (lf 15369543845)) (node (lf 3195205) (lf 129756331606096) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p36752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x61295cc75324a616ca95bc5ab072644ca2d7c54d099216ba95ac4f70b194ace2908180a56301a40c0522587c21012904c1910e1e0dfc0d4920924494aae2d592aaa55f16ac1c592af009e0722957c5ab0716498c901819b00494ab62a684cb0b614aae1c39132a5530aec187526f8fe21fe4445884b0f56212493781b4a54f17cc0a381f8a54b491c0af884d036a1ed63fe87b4a5473f5c7f882e91f294a862c884e10b714a7e2a7924703064a76422929b90ea1e7294cc6f30dde176a90cd219036921f643f887d0e694a5e3fc884b109216ca90ad215111149ee2d0927aa4cb49943d55295892a1a1a949c7250e46176a948c03b029e006c071525589ee1c8c35a47b38f6649541d6528f8b521c9c1c98766a51b03d4250528b87961432944c4d5086a11d2943c59d0fe2210443d83ad0b6a1a7c39a52858bda19b2941c42d08f54a06279850ca4ff212c424527d82760b5a93dc54f24b216ca93cc197035149de0d49275a4361e6a906c19102be48340da527382be48ea04cc17307d6150a04bc09700120262938c6750d5149be28a85b2a4db1b2436c85daa44713bc911526b85860d3a934c7130e65499e1618352a4bf168492f526591162102912c5a12449498e2d5838b24c305d40e2525f8b66210444592258f56222491252438b42490a92ec19d01da070a914c54b09de48a292dd12d24b30eac92bc84924ab212c3fc5253908249464458888a49f1bd40ba924d85860c3a925c841225949261c781752265489e1be9226a48f153c2d952458ea6222444587f10755490e907922b10fa144c43f88430b6549061f38428a47f4544399523d90fe21f291dc5a306f206640da5239910220bc2805237908644b291ac0bf0caa3cda919c407105b20b443f880aa4631ccc917d151225920be43a882ea45b13bc2a3850122be44b2915c5a10e1e483c3a9887d10fe2232914c501030620b443f879aa44f1684387920f10fa21fc3d6888d244b06d42918752a447140441788750f4606a28a8d15110f9488627986d70c86176a368c6c50da2176a90fc84b0f6548768a981a8a43721fc3d052198756485e3d5921591161fc2909c16d24231bf4187520f8e1e1cca906c1a924171eac904c88b0f3d481e0b49132a40b068c21fc43f0b1919ce2d28672a40706740e241e580620792900c0a922f947fe3238684a387075c30b91c2a3831bcc8e051fd8ba2175409f82dca3f707641a8917704d547e601d80e2a3ef02a406e51f58c8e465a8f9c64101520a4c136519d857246743dc51bb8c2246ea072c0b30b190386070800b01c947c62b08542a3df190413451ed8aca47ae378870aa3cf076c8f351e58c6e4792622cc47188a0b0c62451e980ae150a8f3c13b05ee460a8f2c0a104b5478e37a91e18ac218a438551df815e09aa8eec58d224e116c07151db88fa1eda402c83f100947663e087b6a3af1174238858ca3ab04ec8e9c03b029d474622d858c88db11b42c651cf87d600928e6c1db0b92174410b801505bd472e0ed80130036085c2e582dea393027408580c4a38f15542a151c58086142c0ab51c380be08528e0c6170a85458e0219162a37f18ec33651bd8346068401251bb80b2085a8dcc5d10d091de63bc8006a36f042c15c51b583420d4a8cbc60b232d46ce2fc866ca36319242c643df877611bc1ef51af83aa010417c81fca35b11ac22c858ca35701040fc51a985f246823edc8770fb521c62c384788fbb1f7443887cea34f0eec1ef51a580be150a8d1c60b0c5521be430886ea343075401e829503ed466e0ea919aa33f0164109519d90f21f5a3e0c8770f81466e02081fa8f8b075402285ff03f51dee3bd87c490af1f4c3bfc5bd0efe215a8ccc3bd00b6127430983f2a32f1d8c34251958cd6464e31e863f0b1946462ac818ca31f176c012820d0bb6009437f918d82ee0c4a3e6c8790f99462e320826a8fc31f6c43b87e0a3130eec02285ff07b51f2e1dd80450bfe0f7223ec8770f9511de23e857308ed461e21c8478a30b1e24400c8711001460e35882dca303075402285ff03f11eee43887baa2ff192c05a826c90a31dec42885bca2fb191c13546738b1e154c2dc46718ce21704339517b83a20134102410391161eaa080c1010026040a8bcc04b0c0608128bbc0b50b1945d6057864104dd45ce31d868c901f21a440751718b4a156c27185b8a2df169427985530a85105e20b84090a8545b63238686a2d7190c341516986ae459e39587290bb5459689d81cb085706740124425885614ac21251638776142c2fd83de8c871914321858ca2c3158c0c6515f9086457643f882ca2b7067405b515989fe069c8abc82f22ab21d43d151538f42454643f8842904f10f425347818f02209a8a7c38f19d51476291851d0ea545362d383e7086a1344250514b8b4a135c1f384a4a2931c843a651479df63c041158f048d17191c13746898d16172434451458aca06328a1c75322831ecc4258892a27f065c193513d8c9616321a8c33d016609b21a7c3510b160d3a89dc16f0336072a89cc65d0cc6176a89bc2b7098e02fc08e51358cbe19942ed5133833e0712898c3b70992130c1e2512f8d2a1a44885512d8b3a151c2d9512b898a1132894c59d099e153c2d75127814e02ac2c651258baa170402081fca24704ec16d5121839a079288fc03b01bd) (ReplayFast.packedGroup 6 0x6d2998c54f0b6316742d8532f80360b72945c5550b2a4a2a996c16903891d5e2d08756a5df165c97752a18b4a4a82901c5ab240549f60ed927ca377075c8dd51e583a247928efc1d923bd467e0eb919ea4030764900517583b245d28c1c1db23054cae30a916c904f169c413468b83b21a2a0fec1d503f907ee0ea81fa87bb0eec1ee46b589ee1ad21a8c1d906a107e60ea81f883ef07540fb421583ae085210bc1d7042d099e0ec82668b7316942dc421383ae084a108c1d70421083e0eb820e88830efc22043d987760f621edc3bb07b512862d384a087e70ef41f9426f83b209ba134c1d904d109b60ec826c84d7076413544a38b4e128a24fc5a7093d12962d384a4894f169c25347678b521d9a16ec1db05b90b7e0ed82de85b7076c16d42d783b60b5a16cc1db05b1448e0ed9122a65305b48a241c98b5607220e1c5ab038544ce2d59132838b16ac0e241c78b56071a97ec55b25f94b5e1c792d6a4ab1bdc92a51f383b247ca8bfc1d922fd44ee2d5913a839716ac0e5532787d2150a992c1b30ad21212991c3e709b210a2990c43508f14c7e92e8024a63b0e54930531b89be108a977c4f30dba4bba98cc5a707ce150a98bc6b70e154c56031870b0c36101a989c18d02864aba92ec5ab24b94c3e2088542a61b0e3c0ba830ea61302e41e0864f08ed48e63609238a5fb16942c884dd0b714bee3609222a5ef221440ec84b103948e62779238a4bf20cc44252478be618aa91cd2390e6520b641683fea40f16749234cbd81da03c401247fd82d24ada2d9c59d0b651fee93b817e8f3b1694903430d8ed20c321d3c5a302be06d2186cc43061a32443fe87fb074e0c743b88aae874f32443fe8c43061a32f43fd92f70e320dec3b88aaf05660e9c92281838fea148c28988750f3a060a65eccbd0ff7323c92f831d0ff62aca92fc59d24be2acc15992e3248d4bde3b88ccc8ffb1ff43b88c9a997b1dc465e52dda57e0ea23fecc91061a310c96e8317191e1ff40a587fb25ce33223fdc59d0ff51ff62ce8caf0ff70acc38c837b1d3e0eb428987fb0ea61ff444a52e78a8e3a7a970c71f0e3a176a96ecc91061a310c64782b307624a9e3d087f2a53b15dc2c5874c901b21d440644ff89de49e48ab84fea51b4a740bf525f86f61c6474f851324891ea63fe87a89113222c2d088890ea53a7e2ce85b3198b210c3d0c87f0f4249e265cc719032e0dfc65bd25f195314542899142994b16ac1f384d92519328640f88089553035c0124aa789de13fa186c77106192a8697d83b09237486c3f949178fe20eb2456c8630d511eae1f184048a1b207c3c7430da5fa310c648850d061a2abc18e815f115a1eac44587f10ed233341be92e6915b06442d181b506fa1da4666430d8a1a4bf464885a31886245c45685450a2a144c2a3854f0a9a4b845568aa70b2e4a2c554876915660df418684c3111621042da48ad98864bf4648850d0b46246c3b488ad15660c740af929e915b1bd462189170322168c390837d0b664c2c42088ad1542222c1b186d505861eac18081b50082056c0fc83110b7e17e4109874d002a165c0a8491ba5fa3244286930f06fa4c2c5514917a61a245c2a787691565245e986831703221da4559884982be4b72286d2fd1922310c286891b109232ac1b192a71971212618b81910ed233341be930924321fcc29192f68a1b159464892fd188621242a3854d198a4b8465093130dea05b448b8ca9194a1c2c2798597251605242868ca703ee104c20d84170986399470482351d3d3286424854718864bf4648854d198a32840a58cb6a5c31b543698ca8998b159418b930d191a1bd40b687691982332427986d30b2e4a2c286870b198a104c20b84c31d3d212697e8c911886323442492e119164c4e1b182c3254e4c460ea8300a5c31adc36a86d3245a32a2424c5a3062e16cc42482b325c14c3e3b48cbaa61b06442d1837d24de4c228d5c04102a11df68d58300800f001c41f877ca5e30e44978530b83224a962d192a4a6130c5c1d5517d83b245f2983c15f03054c161be83aa9967068c21c858c93ff27fc05f8cb2a607142c212450189de1402980c0b9034d1e4690d87909067212c41947978ffa1e5a40fc88b103d4bfe390836324cd462e01980dc830f07648c5417f830e14540bf52fd978e492464652fb83064be694d87f4a5ef21fc3d0924525eb15ac0d4528b89e64a2a979c0bf09620472433c86910cd4bc61619212a5df0f4428652a78aca1bd416186d506024a9c38552ed8dea0c4a975c5ab240d4ba62a58182a5cb05a42d581c3031a03b497252e785660eba8a3d0670482451a972c141255d4b8e42492e190961fe41d852198b46486290bc37902be0eac90b923aa5bf48f43f952dd835249d40c152db86fe450e2d09142a2ab1e748aa81a6a48b168492252d9829a051401252d78b5605d40cf81caa5ab165c3a652d3817e069a968c4350b194b3e0a38024a573167438792b8861b1eac44481b50ad61d4a185c30b0a820c32966c7a7109622128a1d14303694b2e2ba857706a549262d59248a59348541d652618aee15bc93052c787224932962c08922c14abe03e8071004920d60c68035255d1f9e43f87e689fb13bc1e184fc8a4b222c41a8524a5871bdc37d85daa583495c1d752bf8ffa1fea95ec891104b21a441252bb80d2)) (q (ReplayFast.packedGroup 6 0x1cd2a3dc4410b1920de41b8884883b0f8c20e54798e4a1d9aa3bc7bb0f1151d632d8734a8e70a748ba82a6a8db51b4a3a947320fd51d6139827f1e9551ce13c8f4ea8db40a4a36901ea8e309cc1409090a8df09ec858546d84ea3d02a35c13702f151a602094678bfa07f29d8cbdd06fe337a20ec0692761103620e840d0a855196307860d0a8548ce2609232a8af515c7f854638952127aa30d4450b61517e2fc829903f9517607a81c2a8b70f0c553525fa4be483aa2cd27f0b61515e7e782e71f2951561498186a8a709842ed47cd8f9a1f5aa28c1970355513e78d8ed7022a3dbaa26c4cf0b69512e43083aaa89302340b69160a88f4a6c9745277a4ee0602a22c889108148de3d387e882b3486c91b415382b200340a9544380c60952a20c611042d50fe91e87aca87b22143d381a8a877002c04854398eea3242a1bc8150f3d20c62a48830a86b48f43995433807a0372a18c0af004910ce4288432a7030e2c1ad9380a85f1954227542d8e1e48e28d9c641236550ae0c89429a43a481aa13d27922a6481aa12c0a904d5508e1df858c80d701ac08f54218d8249a2a0fc64b016a09aa97fc19f25fd46ae16192ff060204e48d5541d83320dfc38c8cb6a83717e4a0cc03d03f9505e31d85daa82b0b0c3938352a78703a49e18486a82715a42274b4181d206ca403c65516811efe40387bea8231a0433f85daa81f17dc1ed540d833a03dc0e153c18cf61c3c92893c10eaa039c1bb81c8a8171e7c0d45409832206d2a03c3f30a85501602780fea78f4f1c0d95403a5e61a4c2275401887211ea9ffd3ef27fb454c2d953fb814a03729fcc7270ecd4fde0b6818ca7eb0f9c24f53f390864d6690d923d26b14fc62b3844ea7df06440d453ed910a4fae93f85b4a7d310bc40a53e78dde1ad29f2c3e326814f8e2a384bf07864d829f0c0f300494f7e1ee85f708f14f7602c821690ef0f8c43b53dba7461d329ecc72106c61d32318c63110294f5e043818ca7ab0b4435a53d38c4e176a9e8c6d10e154f3e2ff91a69ffb3ff47d582211f354f362a0818ca797209442353c982d206329e3c52109094f1633d8489090e14849e1c56903654f06928881f0e1e19ec3a8851f09114efe31d866ea77b02fc22653bb872a07129dcc5870e9948ce1e19233154d4ede92f8730a76b120c95e8750a76700d412a53b182be03a40c087afa5361eba9d7c80d08094ace9598404a75b19ec9d5c68920114ea63608500a74f05d437e93a5872a0c3a9d1c58708f50f462aa86d707a24a029d0c6fd072a1d9a9cfc44f273b206c3d2539b8c52189c1ed5399809e024243bc0e910ed4e5e0489395802a053a9c9d2e10b194e4635b8500a71f1c3c3a8538d807200cc23b444da43620640d3856908994e2e01d80dca71310dc2ed53878df20b1c35a53858ace1d429c1c56b0ea54e060cf82c325ae0d4c1a7872b23bd4dfe1a6858ca6fb067c0e5537b806a02428bec01b029d208e057917c8f5f1ebc4118876a6f3155c369928103020f042908400a6ef190c24d8440a6eb0f9c2505373887211d29b8c03907b14dbe2fa870aa6db17d4336536b886e16329b4c0a501c521fe0bb887ea6cf057c0c881b2a6cb16cc0c88841020606ca9b1c08b0ac218a4991483187862a9c225881b10614d86553915d108616c2416c3c3105a2a9a3c0c78110d54d7e0b78024a6bb1c3c3a9535b8386067c1cc5359a5ea1cca9abc5610c524cde99b8426a6ab018c200535391021cca9a8c61b0e154d3e2fd83daa69b10d424f534b8ad212128afc5b122be140241dc3770395001e003883aa69317c41ed518d840e46329a3c0a901c54d1632a86a2a68701142ff81fca68310bc241533f85ea0914188533da43606a299dc2c306154ce63148429266f14f43855335a50205341ed53338e160f0430d83fea64b4a04989c04307b54ab621a84a0a53f11542c652978cf6120a937c6290849488637a870aa41b0f9c21051ef806a02528bcc17722cb01542a1515987aa4a02445c3e7084521fe0b8802490f31b1c91048778b3e4c9243ac559262521ce18c8aa090d3167494f48618b3a4a5a42fc5a3241921662ce926e90ab16ac8b2485389de4562427c59d255907962f581e4813316ac04c484b83b247ba41cc22d22f106de2d181b68403073c10042bf83a60afa15ec1d305790b060e982c0840b073c1024203839e080a12dc1d104b509660e8825884bb074412e43c5876e0f121e3c3b7078d0f261db83c883c707340f144858b3e1212281c4ef0a0516d62ce85b48ea716843a941bb8b4606ea0d9c5a3036506e62d181b88eab16843aa47518b421d423acc5a10eb1122e2cf848a8913167c24444838b3e120a243c59f090d079e0e681e683c307340f04837909620e23cac84b0f291e9e42587a69023212c40847ff90f21ffa3dcc8790f71206e434881a8fab21a43ea479390d21e4a3efc8750fbd204e43f8812903321fc40c46099116182240ac88b106d1f9644587e48fdf1fbc40a483f8fde217a403c7ef100d1e2e41f878a8f0b20fc3c246ed90c21bb241ec87710791de643b87788fd721dc3f546ed90e61bb2304c8590c1116f642985bc907b213c2de483b90aa16f22b6c83d0ad920e641d856c906f20dc2b64813907215b2219c8130865205640a8432a5b71c640cc92da8b5f16742d741b58b46) (q (ReplayFast.packedGroup 6 0x5452722ce09008e02e43ec82a71c8a0c02763c5ab1d8e3b2e1be837b17e93b1e2d48cee9d77382475540c5a8ee0312741c6ad1d031edc3ed82bc9c8b16a42d287410eed20fe0808e168fb31f64704857f0afa391441f83549c8b1f647048e4505ea39e62bf857d0a7216a429d85ab06a60c441cf4e458afa0bfc3ec826103d207d40ea85390a5239e435a8e451cf7084c00c85da9cf314e429482c304223916308870a98fb1c3c65b420d841a0c423ecc1e90fb238247068eaa8fb316a42d587d90b5216ac7228bbb06fe31f2722c5a90b560de41bd8bc49c8316a42d58cf11c3f2f841bf8d0c9c3b0e7418742058096081270dc10b1c2d384630a82129c1b16a42d5839c808f011c704c36b06ce544a023c0472a363aea3e6c5a70b56384223ec5a70b5607860278104808f1f347458e15008e0a4c0f08e071c1204a423e4e099d161f3470a804703c2381c7458e15008e0a4c2d385a50d261a5c23e84eb083e3b1a402c3a51d35078614981e108fb1a643498ec283c30b84138802903c21ef43c28805052611f41fa8e091c1a041c092806f0d2601247104e0d8b4e16942744e098886118c0148e491c8217941e2447d8b4e169473c80d909d5011e3e68e8b1c2a5474138829f1c1a1edc3de87c108fa20143c28e091c3a17ac0188e1b1c8a011c1fd8e1f08d239e270fc5a70b563a0431b91e504b6387c04d8003040a444c73d40478b4e16ac1e284431cf23a0c083810f0236387c05280fd008e01641028e7a9d0701bc34c80031d0239fe31b825a9cf3169c2d284e49c8b018c2d385370b4a14a41fa842308d213a4083812500de012470b4e1b84e2169c73e863723ca096c04d8e1b1c0e048ca024e1d9c3a18dc73f4e09807e11bc2fb83db1cf21a5c7044e0d85c2078470681e29c1317dc01f846f07b61a6472294e50826382273cc2e10d2e3a0c31b80291cf2476c0f04e7985c200a40f087bd0f0a1a5c73c8e839d06104c34c8e809cf30fd401f825b0136000c0378e65820e037a70ec5a70b5639fc8f2825b1c3a026c0018205222639e2706c5e90bbe17ac0148eaf08de458c76594e51c1938660268204907f16a42d5883f073d3846091810098cb081c96c47d998ca2ee41be8c708f9b5474708952d0f9a545c73047cd87460d9c72982710b4e16942d58e55053e546c73586370fb2040470c80a10f9a044ca6f8e648fb318dc13885a70b56041c06787cd0572000c05087d91c321dec08280591ca208163038204907f20fc1ce551f8c6e547aa98c6610bb554b6a8e952d1c2154be0268603040954b61478e60aa5702bc34555298322069a41fc57f0afa20faa93c67b0ea9549626785b0aa47151c2d8483f85860d5a3e4c83f0f91548602780fcaa3f02843e6c7cd0571547670782951c79546e2d385a90d11546630a919eaa2f0daca895515805a0782a89c5a90b4a1ddaa88c5a70b56543e057911380b20412748ce911d423a1c1198e5c9d23444c74882371ca9444e117823d1ccd416682c82e9222554360c4946a818f00bc1e29185018d542e02f805909414a5631d86152529542601691208f9b1f3412d5507863621a2a82c55f2541540e35882da9baf130c6eb5501895e12d46ec4dd7897213246eb54ff8c7619aaa7ec051031247baa7dc5570b2e1b4c94054f981ee456a9c9c599272553de20d85f100720f7299bc561266d53d62a684b30b6153ce09c80ad004953c62a685b0a9df0164656541586c25052a76c175071607229e5c4b90cf653b43a885130a3e16c49e58482a9db2244449882524fe120c28885b0a9d73d3c8148285216153a6134826f01520a9aa73c6270e15539601c85f108360f6aa71c6410bf20a3433754d5a012401e7e4869d200d532e145803d01c53be6a659047202e08a477c54cba996087411a8efea9973c2c10f90729df7165c2cc91a69de33bc41198227047e3bba778cef10472088477d4ef1a9963bc2847d08f20a609cc8574f65a0a63d9413f90aea12304ec16f4f4ba12253547a5827b1e81535613e94d4a1233d9c82a827921215386004801502a1537e23484e8a9bb06942c654db8bf207e24cfc997096a267a8afc54722bd27fe4ff8b3ca9b31e5c42654d7817e04827b1d0511ec609fc85654d5850a407aa69d15303555346811905d04ee40c2a67cf4720ba0a0c81854cd811a13aaa65c22d2019532600d8156a98f449c9c554c5a502055aa61c03b02ad530606181aca7bb18549ee54bf80860092a5bc53f02de05cca5b84a0a97b0e3465e54bb898616c2a5cc0f9296f03dc01254b58152037aa59c5cd0ba61a1a6a4c5c10d0d32b610b86fb0c2a1d9a653ccad0cae19546534cad9a92196465654b1a24e037aa57c567090552b64488825252d52a6a549280a9574a0409d94a98086053aa53c5750aee0d52a52d1c1042d528e89d94a3039621542c483ef0941528e29f81730942528621e8024997b524c65e842ba92607240e381730855527e03f80730049517e01e945ea93b029407f542f898e50baa4dc58708e552660cf81c6a92f14bc29f8426a92b0fbc07984a0a3b3177c89091d90409524e0cd816f03895246360922ca91f1efc1e2548d82de4aaaa45c15f10d152260cd858ca90f12542745485895a10bc243535f82e64d7a94bc4c1085e0f8c94b54838c9e1cd2a40c191074d51fe32a947d8e26) (ReplayFast.packedGroup 6 0x14ac2dc557589b616e4295852f094216240e1557386f6301273dc1d71cf548a63609228a4671524919482d8a9220b2918c6c12461540625c9500aab705bc0e1541587225052a37c27328dd1fbe1dc87eea44f0644913550d8b52556a663c5fb198d53e6028950c887b10f4a7c54cb8152532a9ddc0af04cd4ea60ba93baa5ff0e3c97f41e58a964ea20e6c1cd03c94d862a39360aae305a4955556f85fe51a2977c55525dd55b61659254aa870aec195825705460bbc15054af8cf652bc3aa521f8e1e0df465b47e9864e1fa43f3921f111a550aab5c7b3036d528625284a307de5282ab4c5af0992211c43386aaa38f13cc8e3556789660f8c2414497892e1a1a9bbc58d01624dda963c6fd258d559697d856b2471558e0cf85ab0e4216642c65561833e070aaafc169031a4974957555d8a8e4ffaaadc4f5077a1594378854293371c649e5491da1f60e9486e49199232247432c899aaab3021c3155459a8b2221248cc6550cae2462aabc5530b1e4a02aa9c3bf0ba60ef42e684db2aa543be26f9330a0f743bc85c822320f55556396858ca23306242a15117a22e42e43499118aaa71a1424f55518d0a129a77cc67b12a93bc67788ef8aa970eec1de8563084d525ea4b9160aa870664a96c37f0ea6547e29181b4868f0d1c2c654cda8aa4224140907ca8ab09cc13d90a2a7a753a414f53b78b5213d41de91138dfa444a998c3bb077a02242b18422a4cb534ca9152538aca13d41de86f5222705b42a150e3998a4cc2869c175062539e60f482549c9b434c87182e320ad390e1b08e2d83d20c02707c0ef087a1282665d3b70a01331e28583dc98fb188c9e94bd78a96488a5eac2af17a3195c3534b47811a20fe31482548f9b2d1c3e681070b4e16ac7078e31021620fa5a3c7cd1cf23aeca6f82e11c1e38948898e30968b064465b4ab1832231f2555c5b524ca06da3e6caab008e3aec73c8c431562390c55580471d7639e4621954b0a5214ec01d80dd015206343e694df1c62385ca8d81131c592ac62d385a50a7614a4aa594cd03192aaea2a83771cf2391402385a70b5216942d5877315562ac45ec8bd517a22f5c387854f097219ec2d88b43a4a61d52558c0471cf251541bb8e450ee62aac2d385a90b4a057c558930b032233346638ccb036a1c3c33d87b5112a1d52558c5a70b5216945a28b47169239345a14aab8b4e16a42d285ab14f22abc5598aab1562393638793cb0ad232da716ce311c2e38b4a8f8e4ca8ab0ed47224e799cc23aac05494551d71398674595431cf9380ea998e0287bf00fc2fb83de9c8b3a2c7228e61008e537c6488e451d5609cc75c95471cf9391617a8e790afe15f429c853b06ae38347224e7985fe011c73c884b2aa539e629c857d05ea0bfc35a952d03e207542bf85a90b560d4caa986412aa2007c2ed8e7904120e7aaa9c57d0ade1d34a895551808e061a722c30f1c8954b6023952d008207e2a96c5fd0be654b2aa7c00900160412aa6c94f12a2176aaa5c53b0a524f5aaa4c1db03b20d5aaa3c0a928a920e60e78838aa8b076413685d30049550e1398e60aa83003c0714eb99d723a2c1408e60a9b700f4a6d553daa7a3892a9fc0a904cd54f671882731c5954ee2f99539807a07e2a9bce251c920a0471855358e8e1ddaa99c61104210b0635682c09d573854a998e609c8b3914755553384fe3a2aa8ec5f304925472a96c5390a521c2aa8ec03703f118ce12386329d430b0c1cf4e039c16397470182391d41545e3c287bcaa23172433754df9c620e8c2d485ab1c6e38f41d28e3f2a260d8c1ce4e878c2a0852700c42f0e1e4f2a6ffce871bfe395411a8e009bff08ec1178dfe9d0f3a1c72e82311c053b1e20f80929c5338a47184e738c220852738cc1d0786305a728c0e91c2d391676385a90b5638265fb8d6f06fe35526fecdfd1d0e395410e8e709bfb37f4728822f1ce537f6111821b1cb91f763ee82be8c671844029821484b718cc12d40478b5616a46fe836706c20e7402394df1c1214e429d8ebb1c8a0bbc18754df8b5216942d58b511a1234345f08cb919e139067048e40a8ef34bc690c67b1a41501630a8210a4cf19ec5ab4e299c52088c71b4e9b80b2083a746cbe11a0a03a45044e7786fa3382704c5a90b56382467f837d17bd38262d485ab06f20dec5f74dfd808e37f47458e091d35391610c8e8d1d3a088c11d823d1c8a39da8dbcb0b16be50745a74e678afe15f49334e0b9c16090411a8e669c17382c11b8dfea33b00d40494ebb9d2246dc8ce8e87043a08d475d51b79d22086472a8e5d044608ec7288c4d1bfd467610c821b045e08c47398c4d1c053aee10c8e911ce231347004e7580a6084a722c211041e18440298e0a9c37014c1074e09844639d26fec2191d163a6c11d823d1c0e3acc626c0530faf18441094047808e169c2d486891c9a11f62d385a918aa0ae633d8c4c808f0ae47048047017209c417081e9053a11f43eb8e168093012403747d79c4a54543dc87d7074646dc718447daa2202bc23e824a900b1eeca8a47d987ea139215cce451c12011c05c87d9053a37f415c8ebb100a3a2a6fec5a90b560d041ce42b99c12011c05c87d9053a09c417085a90b560ae412f8e41073a38fa15cc5a70b56389471895150f721f5c15c8107022a386ca908dfc9b6f15346db5113a33a)))) (q (q (ReplayFast.packedGroup 6 0x3c8c08a8f7cae0b13e427b82da907b20f436154af8eae147ca5757038d6e48b2b67c4c92d9d5c0663e8254adff135409656fda4da539a9a5c81f020603a40dc81b70a424d2ab7dc15f03715be62679257a4ae16c2b7bc439016d508e27a9422adeb0fb497056f3947e12ec6da56f18992133c51f56ef88f611dc21a84eaaddb132c2598a42add70e7418956e982da3872b73c43509455b96334874cadc711dc23c850b27715b868a88734adbf0de466f56dd8e265b6e32b8734a5a3169c96853c7903e040c2b58567278d4f1607493c4adaf11a422e849ea7875b5c25d93c2adb303a49e196d78a4212223f6c8510fd95b5621a84d127e95b4e21a868125695b46034811ea56b176c8b392b4a7fb4ff4a9456cf897236d2b66c3ed0a854f3629693ccad9719ec5c756c987764a02b63c00f0042053a8d5c36323555b160618d02ad87449c0715585888a5612b60d29b260d5afe2fb91a6ad2b5a541d556bd82765aee02081568bcb17940f156b9a12604aa663c043198d01861038060ad6f0ab41d656b585760c42b59c2851f8d5aae26496aaad6321641d656af85e23872b56c52b09415aae42094f0ad5305b41cd56a786f20df45c556a58b320364334965cad4701040fb56a1a70e5a7e89c874cad3b0df45af569ba4ae44b2b4cd12d16b15a5e0ed81d7062947462cb84f30e421d0c19c91d125015a563f9921b25e955ce1be9572ad2721641d5569186f20df46ce568f8d323f6a365c6cb27a92abe1568aaead1b0e947de568ba5162b72b44c1db03b20d3ab1fc4df2c7d4b5637092d4901f203c423568790865a1690d93eeab0f561c96256838dfa0e449fc831526560d62b40c3e309561002b3fc5f70bea4a02b3ec03b02a120a641487b503654fc6b3d94c1273a4fc2b3dc65b298259e69668734a55b135495656778b9219b26cac4c9097236526eec4c909723772ac3c53f2b0d0d463208350aceb137c1e58474a3d3016c8f45673a4fe16ba367c6cf270d59c632b86aaacdf0eb448d81aaacdb00a40f356019b3658046d0566b8d6e390a9efd3df08e959a615b8a12accf021c0c68255049605aca2056658566314a436c4e10ce520f641e886cacc701c4849812eacc306643f4565f8b8a0092b2ec43509aa11e2ac9c2b72b25596e95f83acacb30adc1d65599ab321aaab2bc25f06ad595615583acaca702f40d5565186f258f2b27c5670e65593615683b0ac97195c39b564990fa1fca398c44b2bfa1cc23d9c7b30369591e32a80bf098e563e0d587a50f52206c443958eac8b50541358358a7cb12ac9f2564381b211dab20c3cb0aaa473c03a8422ac7f0364099563d8e26564c39955778b22134cabb934cac770adc074956aac730de4668563789a616e2b1ac4e30ce558ce2af85b8ac630f54aab562f814a04ca3c0c6a90f0212225e8c2ad17a158b62488542ac570de467e56298e6a159c2255627a59a06aab12c8671105588e15b8a04ac432c8c15889c4ac3f0acc1d8539f817e4e7c969561d86fa3372b0dc6ff264d586637e839127f1585e29181b8ac2b02e414e56138ef61e22556cae12c162ab2b08c37d1591583e3258440ac1b0adc1d8560b8586390ab04c8650d55114697b8450ac0f57f422856058ab60f9c26b8422a39f0ef48e756038f1e047ab00c3c31b5557feadc82a6abfb0f0435b9556abf7136c33955f98e1e1c4c6c955d783d2575aafbc42f2b0957d61568c9aabe70acc62855f1875648643f9856b10f957be1be8d2c9d4357bc012478386ae3a841aa46fb8df61d9a36ec6dd0cca1d32100c2010f0557be43f820700e603cc1f780609ba7374c6c7837d1b5d374e1bc837f1ba557b601e95b0abd7470410a55bf8b7e56faaaac5d70ba60efcaaa51bb849646ec12a55e98b9a084aaa8c5cd077a174c1df9550a1cb329c8025059a0b24392af3c0a5009e03eaaf2c31306161be416e53cf808a4f3a196c1d103a60cb2af1c0412b6d42468488300abc317042e1872cabbf04ec16e55dd841e084402e91c0abb70abc0608f52abb302d413755d780e6081c12555d583aa076414e55d383b60b3c8c755d18a5a14bc18855cf86820a7aae6c1990e260cb2ae5c2bb065557260f482a6a693104c9a447c182760d4a100c7c10401571e247858cab8b17dc31f866aab8717e40fd55c18c8219aaadfc5c90cd556f6320826eab7714b4297830e811f013c04750f1a1e2412411c8f0cab370934acd82548a5314a42c655b98b861744335515f8d6e457aadbc5f903f94f8607793e0ab6b097c1aa55b38c9e0a8aad8c5fd03f556be696837f19f5471e2d383e7238d56b66b98069145d56ae6ab8069144556a68a89268ab4f16fc10b55a58e1e5182ad1c4a3094e0f9c27655a18bea567ea7f94790cd556762d4872722ee0d52acdc053042d566643387f6ab2f0ab454f559582be4b6aab9c3791ac13b2e76595731829564e96f83aca483156c26b9240ab230acc1568c42ab1f4fc439a558d8caa1cdaac5c1e90495534613685c103f943161de84f50a85424e06780d50049420ea689083050209cc8495083a18a09ec841558983b6075c188557386f255caac3c429084617c48d34a57898e130c2578a56ab0b13bc409558391a2233c012558182da4f5aabfc8ef11e20092abec8fd11fe00929bac4d926e955ee2ad84d70b7155e61bd8b7caaef) (q (ReplayFast.packedGroup 6 0x75c18557498bba5d22becc19f0e4e0e4c1aa450d885e14342424f899f123e1c1fe8ede8df70844a0286faafaf17b433557d58b2a0f2c23942bf85ca0afabe9d70522461acc2c65161811a4582be8d46d053a32424cad50d13294a3694685b2af9f0e141da517fa2fe1904072826ca4b3496490357cd85c64362be5c017003a03fabe4c43901fd32b66568250af8f076c0ec8358af8b13dc16e5747816203fab6fcf2b02123b82b3bd6df17b9444e2d49112acdb05ac8b25471a8e23e3aae3c5bf2ced51c67d882791e5550e6207805507e517a62f4966c864b0c9466f524f837e571a64dcc9319353f261c7924e9927324c2c8855d0eda1dd42dc92a1193e3f246484c938eda50e43b88c9d19265d1aa37c55f2b0147c63069465082e44be2ab83dca20f18ac37a91f0a0ff41fc89791050d1e441a83fd109221a1a6c887501fa03e51c4a37907ea03f40a482a8277203d5f0e07a94ecaf8304ec891838505b956d601291bd2b690ac625e82b08fc3166433493d8863f176c8b386c905964f9a15fc31f0fc20afabdfc1692ac1504e05f8f7d110a1e9c40e941303554d0640f925126825ef628f8750af771bd418757b982da0c3ab1bc5912c6d5ede12f8024af6b130c2da57b3a65200d40ab57b18b7e1844372870aaf5f5dac0e447e98e3206641bf87e8a27f1c4c89f486190c20eb2b35c2c32cd55eb69b585daaf57134cb7357a9a6ee1d9abd3c55f2ed35da4ba6524d8dea4932bd2c05f04255da6bb481c4af470c5cb0f57a18cf612e4bcfd75310814e0e3f8886110b249442899382af3b05ac03c9160995332a4bcdd52d1081495e18c854f24ae0eaabccc37d2a3e245ab9ed36d2e7a19b2069c0d301b60092bcbd6890e4e1bf41aa918d23795a367f2968d1fad4676029841f23395e56308919eae535ca43b357938be20f72337c2710cdd5e4630891c3a386085402e8542af1f037405381c2af1b3e547de821b1f51545e0868f2a857f1ab415f47d18056545c03740a181424794075878b0fa15e2e0ba84890b16072abc4c37d10bd4aee2a892baaf0f158c8e7802500f2108abc2c169031a557c093819b03854a5e2e582dc90fb1954387929710fa2082245c4db09155e0e0b580f103854dce04485630b2a0f2c26f81490846050c8e780d126e55e061f48426aeff0bdc891577d802a006c07f577bab7a0a9abbcc13903495dde33d9752aeeb5a1c2da577383aa075c1255517aa2e0732bb8c29f0e9a452438f826eaedf54a490d88430b69380e70195dc95570644555574fa7d65366a6c811c9f3b5d3c7ce576dab860a8c0fb576b8aca5da60c6804f006a53cab2fc1d52cbe07eabb3c0372ecb17cc0fd5763810e46bc125576189f213cc0ab575f82d249740e1813103364ababaec2ff23355d6ea3980412b8607ec15185c12eb302bc1375719809e024400580fea9d753acb8c54ef995a53bc0b981ca82fb1544290817d08095d5e324826caeab21043f292a9064d5c7e387837d03221ecc1d685232e3d5d4e40f9251090d45061be870f0eaa45041d35229863248a2ba8c79f24f154261199508a08f409c823822720213e767c78f93047a3e72a75d75129d609fc7b35751850a0a047a75719a0aa5c64a75574fae9e08cc1178fdcae9f3f14b68c2371f7555d68e09406a8071924134520d89a248329f5c4c50b694fa69f5886aa5e7167c9f4450d8a1a4bca9c2c139029d4d6e27984f70dc94af60b4935b2e9920a6314808d24811d6626596d089131bf43b344878912121c28f9384891703d4aba85730aee128429f81c2837306e40db85210a4615a42b5848b257a1d62258c42f096203a405f8191036620a43d687b110321e4ca01574d82d20722ba5c00d00160cdc144826d0ba20b72ba4c3fd07894eb608396f1099a36e264bc1910f65324e64a8771193a19c432a93ad1ffe13042578c93192e4d8cac88fc6a5cb4b940cd955ea75b325432a8c9f2e8e136c9d68c96ae8f1cbc64a89fd0ce2195415b8fc6a5c70adc971944c9f9327f426982b7192e1a2433d8fc8a457144c915574586fa0c641d557438c82477aba0c5af19255cfe0bb830eadb30df4b6c573d8bda1c2a4afc95f2e7705b437a9588ae53189431092929953066438c8ca90b615b6692881032e51576633d8d928563207c08196d880d70ac40355573908648f4b6e51598dae155c8ac52178632485a765d5731d9557162a38500a7ab1be49ea555b88b25712a2dc54928b547360cd955aa397192caec430386060d048e591cd04dd4de62cb9378a5671544959573989e6531a43bc4b710ed5cde43c928aae6b10dc32655a9ab5216cab99c6d325155cc635886e4aa5b066492881030e3254b2b97c37d0cf6547ab69c5a92da547fe30a91feae5b0df4694572b86fa360a414c0e91052121a9e1c0e909765c9c2da837710821d9c081881f0cea4f0ab2dd65b109917eea7b803907ba17ec3855729836e06e42b5851cae4f12ec2da934b10815c96310972387d210825e8c4b917a15c8625c85b4a86b50d43f9571f91121fc2a8fc10324a21d543ab856b2a3d5c762fe86e4ae370a8cae1829cae330a0c7a057178d82592ab8ac8410b695c4e2f99711808207f2b87c6410cd95c361978312ae1717d437257098e521cac63e91670de61c2ab83c3bf077611eaae9c2d12ba53df638787349e47) (ReplayFast.packedGroup 6 0x1f949289489243648f489f832d26ba1d54a2892d324d21cd4356892d0a321bac33b80bb0bc210cc409584b87161dcc6765143899e450ab40d2d31a2d3b4e0858ed299432d4c5aa83c316b112161f183c3085e5a046508484b08b1b04ae2575f8b66144c9ae477f8efe1dd41c58ceaa0df1dd43b98d2a8efb4c443be477f87161dfc55b854f070e337c74f8b4c8eff0e2c495877f071624bcbf6477f8efe13ec0b4838b309661042b2975f031a01f470d984d2f0a61143ba80f519d6311c80a83b320dd61360118156b0970084007877f09f6055a3bfc38b19d205a492e838b125e24ac43a41cf839e181c3bf575faebe05a4962984b071661342598ce6b09b0e2c671584b895205a41c580f5038616240cd84a10a560ef4495955eaebf12a4c25848b01ea25244a6975eb09705a496287751a2212d468f507787665d6a837c38b1d3641bc86e9077044642b2837c38b1d3607540b492c5309a612c837909b044e089486f8f092fda5d9ac26c93d0966250ac25cfbd07163a6c1118fa8b09319ec3a85847a8ca1c2ac22d7852ebd5106125944104a9610e1af83b4b08305a4c0a583f8cf64d02c1ec4b90cf65e7ac1cc31924b522b633d88aca39f10a421283cf239d5f9e0739136843b087485046cd8d9a5f9ac1bc7192cc160d6a969750b067140441ecaa70bce20f2c11c4910d11606e38c92b0aeff1be4168830ea0e341c49f55749817e4fac8a981aeaaeb5ecca5fc2cf2f75492ea69924aa95f16cc28a923aa72f12f49cb5489a4a2207c33d84bd295d504e33d837725614e5e1be81b8a5d312bc32a870f1efa19ec9a0887a906f20dca3f52c990f651fa0dcc67b090e03a40dc52bb8caa131ca0952b1a5921d5293ac37b0759482e1ad97ce8963057c25851dd86324c1a8d2c55125611ebe07484b707c6057c3d792baa3234694aba517b83222f5a0dac19127de482c0da513d89f2522284fc82f28b541c68a992d2a0db44f41ac5065848e3132822d07520220b9c83646b18d625dfa80ad015213e41c410d9044a02b419481582232029419610e822f20c93ed693a81809deb3c0477e821b1de93e362e586ff05ba0c3a437c035272d0296052911e90bb4b14bce8167297d216e93a92e89093006401181792189200e839823320c11ffe00581330256125408247fb8a9214023e4c0670ff51f0e0c888488d870ccc19a91d6809360dc7c6827700923e3a30fc03f23b901260248f8d04ee3f0440182710bfe46ba024cf8d04ee60dc7c780491f1a09dc7e288030bc709c4048c5f3235d012640183c11f1a09f413b983704e201241fa83fd07f23e3c020956f05f23cac7708fc30252038406e84670026006c048815703164a022ddc157029e0c162ac92808093200c7c6827d04ee60dc0248f8f23523caa024cf8d306e012401582190bc609f413b8f8f1dc2090c4378fa50c061f248bd404990063e3413e8277306e09c402485bb0c063e3c7958fa5007a090cc0d8fbb1dc23f2c36182e105ca50647dc85c30276448c18281572322053a024c2191006178c7c6827d04ee60dc13880491f1e3cac437803d1dc2187c42d82f91f69012610c87c30bc63e348bd974910b621743ff8785078a110c10c8f8d04ee60dc7c78fa53046090c08380491dc15d2610c85e30c3d1f0e2f198350f8521be1388f8f1e563dbc01b983890073e3413b8fbc8d87178c0159833100621bc32b86c29f6b1ffcba44fb185f207da7c6c271306e3e347d88fb3235e17cc34e8fb4ae9300ac1fe83c72e9213ec22181573077006c8fc583982464feac1bc28104f63ec2c0cc01301b9605ec0c9816b06b1ffcc19c659078960aec158f30b06300e4a07582f867247f2c16cfb304f23e52372c5d10dc91f263e4861eb0573fb413e8fb2b04f6084c11982730553ca6c168f2904e63c9ac16c27f04ea3e32c15cf31305309d47d95827b03a1d1cc12c2710ce1608ec10981d1f623cac13c8f8f1f7a09c42fc91aeb04309c4070581f87ea0242c0ec27130320384c0b581b85f6519ac0cd819050609f47d858199f6e09d47e358179e563cdc13b8f28b02b021c8a258138d6e52aac08c31910d1534e1be951ea287065c3d8c0bd29a616d228dc51b0a32450a243c7b5112a1ec441280e90cf6121ac07c88d0f5a1c6428e923ab01b065cbaa47bf8f7e073210fcfa51f1e087c770482b9056516ac05d3a90b164e82c04c37910bd601e9af8542922f0df4a968916b00b021c09558038e321d52bcfd79f2a4560060c887b3075a148c3f887f324a2486c97a8752afcf1c749c342ab817a0aacbf353e586fa4c2a415c82b103e4f92bd4d2b707261c9c2a097a9038d4bde97b8734ac0f1e943d4881b110e1cd439b85672c0d4dfe1a5937ea6a720bc2b59352afff0ec497cd2f902fd5ff601980912ff7004c06f57f98de24782984d3090e6950de2d084ef032e49e438c9436afef162c0e157f58b2e163290fc191243d5fce966920eafe3040ca0457ef8f3e486c92888430ea6144c2d957ed8aca4b92444c79f0dce2222bf5c64f2cf15fa6a32862aafcf53642da57e58d6e483a3cac7950ff15f8e2b09318ac835f8c2c4857709be59d49b98139270a0344b2092d8afc716242bb84df079e035c23a53db8b3219a49ed57e1892a1a22bd3c1692f4d5d762fe975cafbf0bd493e57dd8a8610440c657db83b6))) (q (ReplayFast.packedGroup 6 0x555a346c3952f15146e217899a834b1a3428d8943106e069446389ad11c212e487141a58ede1a340d288bd0a362634a1388d4906f1a3428d81a5128622a445e883711ea25844c6985d0ac2260c25990e311a922a64548837128623ac49785ab02ea53b4c3080e7097219ecbcf8944906f20dc1bf8199074e1ed444a9527128522861bf9526906f22cc346c8370aca06944a1801f00321a34450896124a6617447a80fd1ca11a3641b85650a36250c2e984f5077a173446088c51186444c929868d11ae13ac46484b9133d235e04686292a95232677c8ec491870ddc4a180110046007c00c88c312dd23164a1851b064620dc46088c512de227425d80110ba6008c00f85cd00322324abf876f02d225dc34191610cf613ac80048c58aca250c1dd8011077e174c2eb84f500460ef400f85cd0b8a00640b6911324a61bd4c2e830f0ade03f416e8773008e1a3406e866d08f613a448c8ecd1c42120476148c1906e159428d894309ea0ef446088a512de12f4889985d118a26b447d83770371230641b85650646250c0088023003e006446088c51212227425e82b5119255fc3b78169279207244bb806301ce19ecba9960291935c9c1bf876f12ed23162e985d70b9a17140b686f51cf60c4a460c37712860044011801f00322304461c89d2e4e0e34abf48c18bae008c2e6801902da494c37a821306220b7417882f50f9922fe315870a916f0eec0088023003e006447c94fb2af922a628d894c906f22a445b851b106e26b2454c8a930d922de45488410a36174c2e689430aca1d3c33d8683116e16bc4cd842f117e05b4c2e92c511ee32e446b48bf92c643bc4b248b792de15942e685c502da494cac092c5122618ac4cb861d1d9122a628d8565128649444548837135a549c4b7837f30ba23ea41bc1a50a361dbc41b48a9928622a492885652a4e0dfc497985d11d522a628d8943034a20dc45b90ef0ede2664a7a8843247a1dcc4d888a92dba1cd448f864f01b25c1c2b7925312ed22de28d8943034a20dc3b9876f097226744d888a911c2065c979947f0a1e516241bc98d106e22dc47a48378aca20da45bd41d12c205b44ca4897a5e64b2241bd85d12c1146e0d28775127506964648897034a146c3b888c48a37069444b85a524a61dc44b841a5912e20dc46489430a361cbc2d2832309ea008c00f88b7117e16440d28ca8916f4ba43b688c68a37225c41b88ff1286169492983230046007c0d2876d0e261cbc2d281990646167c27a955512ee164428d842f12c9225e46488ed1186159441b83a30646175c27a8023077a25bc8898958906f23b44648897106d22a638c87131361225e1bd986b0de2237c4619865116d20de47688c91286167c48188c30aba61a445488c1032e13bca22889725421dc445f88c5085e1c4c41b54459152065c15b83ad2cde1fc43f980b9017e522491e88bf118e16443b49707118a193ca3e4ca98eda5552481c5ab11da250c2e985cd11be494c341896f0ee20c8c2d5925311be0e8c65489b111c21c4c93c890324361ea43f98887075a3fe6349873499530c8c2d5925311be0e8c33d890387323fe247fc8ed119222ac00c801f0022008c47d85a524a655fa476c943288a616c47683bb195223fca7d88f9225a210492892430ed2240a921c37b2a4d32a6a22985b1952490ca86815b2476040cc36c84130d932a61bc8943097232a2921c3a30646175c011897712b3494c37a94df05ba5ba2476c71330e223b41bc8199196e2164c3783ab0a2a16cc4bb88411086494c3f2923d29be0c9c93482e512b123b6c3887130aca0eec0088023003e0064481837b24861adcabf92530ade537c94088ed246223e2c38d50d02b60ef427a856522260044011801f003255fcc37c71306f248ec0819286b0b7232445954459192511446f88b2a88b2324a2288b30aca16ac0b490c50e2661bc3cf925130b561be2d5925324f20044011801f0032560aa22c5ab11925114462925312e161b6b908942a88b232445985650b5605a486286e724a60eeca7d897712d61c641bd94452259237e0b4950c9193237c46489428a370decc07851b102523264649809119249cc3da889506f22384a93c7192a4d26961dd89a529f626c24d1c3bb134561ae4d6897702ea617ac19c319306523260bd986d30d623243d088f9108661a490388fab0d716acc37986b02ea61844a2586f82f61574c34985d12d561b6008817b004613ec0a8585b8dce1bd44bb837b0ea5237ec2d88df11921e8442192070eda23ea4d1c9a929f6268a46fc76d03320de495292730f5a486c93c88deb0b71db4c2d854b119a49e490d88430b662532c2dd85b1289587e18e961eb0b71db4378855730b661ae0088023003e00644b794272b0561a61dd80110046555cc33c6db029d617e37a985eb0cb1574c2d54238e42508ac31c54b247161862ab86f52189508e2d5819f284557261b395c8b0bf16942ae90c4aecf0924bb3585d8dea616e2d58175218961662a492fab0af15bc2b89464b0ab035c04081329e933cfc7a4827b1eb9614e2cb9280a4cb030c9325851a3264a127d8c0411f61612e17485e88eff4fcc903438d8eea0e2c675877f070e0e2c1c68cdf309628545af984f899e613666285b4b0970e2c3bf8a0530960ddc1c5838719be2d3426787130b3a065c2da88411086) (q (ReplayFast.packedGroup 6 0x3296299870a949b088c62d4a4b89e613e4b5d49558bfa1c2a4a8c0392d7d25362f6862a89eb182c27b84f50bda505a4a2c63b0d0d250617e870a924f00ecbb0474b8e96249a3e3c3f5198d0bde27984f9006a0bdc0ab45298a4e14a23c5c7c70f1603aa49ec93d04fe0a0c13a9020927b24f47a282731e9924f613b82811e7524ee8c4975d250124de17497cc925f238438549278bea4d6a07dc5bf0b821a1200fc019003e03ea27ec54909f9241648284c709862932482ca4b099e376224cc5a70a6212642c643af875e48543aa48fbadde13b2475c3f5281d238637a86f1073d0d1e1a48346919b1ddc382874c919304ec0a848b3856e284244ccfc31f823f147c78f2b088e0fe44cf476badc216c22e2cf2928e10b7e7cb8f8f074a3e4a0c2c2df0eda061216fc18501fa00441df85d3077a007c2e685c50d0a40b424f889909a625043b889510cd648d4466418581fa0efc2e983bd0b9a253447d82df12760614342904712aa127c07380f509b223ac49e96d92d5506163b4895105be24ec47d85c50ba6253407e83bf077a1dac47580f5194a129c250893d0cea12a426a93790a9a53c44a0866b108621144238819247a4a6c433947f0d461a9c49b819f2f7e0e4c49781cb11663fdc1fe815b074a06123b5c2df127623ec4a680fd077e0ef43b5893d099223844a084d511921284466893701ce0de455548e18b8a174c4a6895111f60b7c49d876b127a1324a78884710ce211494d8843247a20642a680fd0b4e0efc1de844328fe195433589371ffe238425386750d461a9c30e86f1120a24bc1e183fd128a249c2ab8087218a22cc0ad8763030a0e947fb492f8caa58a2493c3bd01fa0efc253893b0ec63fdc1d28f0c91c303f424a88e08ed703f41df892685bf23ec4a680fd077e0b7c475876b124f13649ba933101ce22cc2a7815f26ca23323b5c2df11d625343b789550ed650744978937070a610a3b5c5cd0ba6253449e80fd11f60ef41df876f0d0a127c26a89410b5e210c91e895512a20c9632a8f7c85bf23ec07e83bf0ba6175c01183bd003e171407a94ed071a129c250904729320b7c26a876b04de2544a7f937906490476157811c920703f41dd85610c52483247dc0fd0b4e240c47d8927077653ec4a888990022174c00f85c5119a23d44a0866b246b037c91a492781fa169c48148c981fa0efc1de85cd0b8a174c4a6849f0d0a0eec4a888c9119a15dc2ca89450a8e559449388ff125d4de607e84d50caa2502964c37d270546ceb3b8ce0933f00c44cf518f89be615220ec551083945662a58aa6a28f09fca8443c98bd60f22877c28d2365428611a984aa10318ec94250738246579a833c54b0a014186177974a8d971ca43655047aaa203f2816d55301f90d461488350a02f0a64a6d500d816a583a7d3c59522b13dae33f96d29e871664b504f0b8aa24de2782d7db231d3c06ac096669dff165cb714efd897a4f1277cc7272d053bd60d1959c9d9b153c98346cb8df21b2a764c5952ce93b1617c8041029d055609d82f102a90f2601883c890371314ba74567903615a42b3967925a5206e05f844f273e206c2b588830e693b0e0c896529ca30adc3d983ad0a2a5be2710c1992d61385e0a48cbc995300cc9fd49b18e524f524d6c28504f242024cfc5eb291e073209fc2f3067204fc8c1499db05e190a4ccc28105063c9a10fc21f07a626647c543d3844a088c77a43cf87a60f3c2cd4999845e3e9a4cbd04905063cfa401c803132e451c11e823b1dfd265e4018efd20c208fc8394803900608b411282271e1508b64018f01045a4282401c223045608a4782421d900608748238223045640b2401c997100608bc11b9066932f4044806823d202d087610d8221043926562d5858d0a6a0712372c5c10dc926360ec800b003e02bc2154983a9aa25de4bb86930d2e40124bbcfc712e31a3c7e249659ea23d0c1408f6a92c705d4af2495987ea0fca192cff71fa60c947db4943870e03d4a4c491f8aca4f2248cc157004a05ac43a44b782da15649eb441d896e107208ec0bd0239244ea758c429213165ca1148ff87221c9c16185d3003e591247dc01111fd03f607e85a5125e494c47d41b9897a06e20dbc191036d121e25e848691ff008c0a848d791ae0ec247dc011004661a40a840fd81fa2532476c55d2541235ea2387f481fb23ec46b80fc895b5d4cb8a41a581ce5d4a07ec0fd1282069449b88ed128623ac47f84ad0b6a210449d972f12a923fe4aa85d70b8a174c2e689431c021dccaa648f9831204aa25dc5ad0eed12ce2b0842681fb12cc44c88f9128612ec47f80190966007c07e8e171207494c49748ff81d223aa25dc8fb12860efc27a956312a2237c4aa84bb0b6a210492885ab0aca05a486286e70e1e612247cc011004623e2259c4b311f7069449b48f786ee5022259c94309662334471d6872e4112ce46b892f1286004401188f90aca43bc994958111ee018c471854d096653d4422880d0c3a1eaa47cc15111eb0eec00880230aae1654c33928091db52cc470d619125d235e924892e91ab1adc46148c988e611d406c866c8dc3165c1dd801100461b82463c1692589231648d960c918749e43d4888724d1230638c837b0cf64ac2370c6e1250122f61bd92588dc31b840a748978e26225a454c4f5077a15648894837aade) (ReplayFast.packedGroup 6 0xd5ac44c5730aee02da846d08d04e642b2c43cf95310b3ecc1398fbca36b0ef41df849f01f90b2616491b4abef02a41365541801e00840a8485b8322057c42d81a6803b0074aa055afab5e2faa2cfc59f2bed620e37f877d03de08240a88e7d82e20c4270ace8b1cfa09d470a57f589e65fd2657c5d90df2009416986b49793323c59c8a9f284e326a59dccab195e2cec6518cb9179146868d081f7006e04aaa66c00f0042055a813d4cd204d44660b381568317062cbb09118b1030054c3fc00902ad425684a90330502432a83ed7db2f8603f465e5027a0fa409ac3ec1df0552409ac3dc55930e161e6a649778ad6701247db96b31f8d3ede0248fb6ad6709cc7cf4999ad6626647cf827f1e6d5ace7c796b31e555e3e0198ca92f1d61de13393bb30eb02cc0e15873871a5ac2c38d34328d2614a997c037048607da830d32f20c207f288ad4692501435686a90e705ca4452a66d4cd203a09dc824586f84764122c36d1c128ca0872c35c01b001a0372c33c15f2a0d61960d5952d0f3d532600594c8b0b702a48fc4e5785ca395a4cbc997204d61561419048a65f17042e1932f04d9425e84b909ca16f17f4a0c5097a16e0b9484b5455806e07da83ed45520f920c62178830b097046c0878f22b0931a0c4c14a1f993a0abc50f58438c2260be73a9328afe31dd462854d9899e536489456338b2258cabe6d7cd06155fbe99d961905865f3630a973eaf8b1bf40ba8313301654640e457af8e261daa8cdcfcf2f821ac42e1919b25453fc67e78ff123ce4a8a7f8d74f1f9f3f5c7e782e305ca3fc4bae8f94a373172c8dc579f99021954644578b8e425b962cc96e4aec702e4bafc8850f4e06babaac5890342471423d573f8422084c37e973e9fa33e6c7ed82e31fa15d3e02095df0b8607eaba5c4cf28b15c9ea4981750392258c7c6919eae430b2c35a57158b2a155c94056f989be19a423b56e38cd21664b7756d38aba16e2b5dd7ef24f15ac60b497af26594fb6a3f84c327d95aae15f95a8ad431654a005693807648048de9626a647158c9915683810e5d8c12585f304a559e6676876919dd59d62638655089d599e00481ef288159561c683b4a68b130c9a25647a5ea1cd241dc08b26ad1c46b2996550556063c41d46318e2218c439a56458aae488241dc0e71075589e3938358ac27494493f975eac1f131c05f8655089e4b4ab01d191062140ae34886991f8d26b60a988c906012596135941f04d2068c2c6493d927a25944d6902a84fb3d2413e82852039579e89391f89deb09a477a826aabcb198c23d5031abca579c84c82e32061579e17482e520495796853902705ce4252acec19906f25a4aabfd3132aad455e0d4915728b555f605780fe9daf55f4089811b1dad55f677081111edd55567e18ee9022a3cd2aa9cd1506fa2f8aaa8c5df04724482a88c5bf2a211b1636286b4aa9b166423c42cd859a1ad28eed1dd19b1552e0248f371f6e09e47cf4d0f8b2a4b42505c5570a8512fe25f84c91a1d12fe25f84c5141554be2b08422a5ef17e414b91ae889f15a42b592f7089d54360cb9646aa1352a40a954ed832e589c93454b38aa652a2a38d3fb00125272a23c79f0a2a5fc29cac00927291f2618d87c8a7af036423c53d5ae7625b2764c4cf1d91314e3b78c52a78b130ca2c947e9d9348742da4c538eba1db4a3894b30e364f549e29447032e314c39293d70e1a35ac9188d690b0e4cf442185b50b5e12a426784c31ac628947648d64a9b71534ad452fb8a8e4beaa6ac209062552ce3b6944727aa314c684948fa84e2aeaa3ec159035151c66298cd2a2fb002c8be531faf064c7a18ad1c10629511e629876f0e4e33c29eac76f27a950d68f8862aa7ab314c5a853c58e36314c3b78d0aa46f17c42f792809d933b24bea928b220303649b650cf82da4b127fcd23d1ff1314e8678c53199d43fe99e87f2a19f433c629872721fe58e45ed50ff8b164ea287ed0af215a1a5485950cf8e361c9c1d1836f0eba3f92854c2b71405314e39387232bbe1c6c39383a306de314c3ad875d278a43fc86782e522021c1487e869721513b3693c9237227d314e38d872707460dbc2c58c5327aa4ea43b694351d9a511c53d942717d5511ea228a7e9d9b1c9c1bc8ab9032206a43d1929b0eda1c9c18c8ecd19f550d6a1a831916160de4a458b86a88b0c647eb543594d20de453054178c260fca9ebc7230e4e577c90953d58e4e1c8caef8c5302da1bf4908c377061d314e9088ce90e1a314c3b6923119d54846378871b0e4e0e8c1b7872305b21c942ba855724224a041dd892b0e16515c63e87c4a423314c90886b711862d329cfc6d729cd4de6a1a960ca4231c9c66f50db80825d92629cc5324224de4393871b07460dbc3ad871b17da1c9c67e8379032206144a787230e4a1c343ae90db21fe0c646768ac70dfa1db463e816d1a5643f4baa86950b69314e90887270e360e8c1b78bed0e36314c18b939f06f24f163ae90daa4234f141ca81750e461c9caef9210a78b1c6c676539f8e361c9c67e53838fca1fc29bcc71b16b94dd627c97c4915b4f044565331a3220c4a91ac6931ef948562998535061d408619191749f83089ca974f4d844e584ca974f45a9ce176a79dc24d043a310a794c63b0bea1d043364f0d848639d2303c2230c0e080a6ecc3f50c55))))) (q (q (q (ReplayFast.packedGroup 6 0x49e40cb879f0f522f5c3f288871a56635c38996dd0e6a326c187864f01b2550ab00c709232107be0f79700a6ef34649b0d2071086486c93c8cf4a4e31854189497b8b364dda224c4fb313e110c2a583950ed21bc40ba969709f6637c903922d0986210c42386b726c2486c43383c124f211244bd960123c631bc159831d251a018c99b861b24e25ca2c6fc76931bb33ec93c87a9110e51fc69547ff8eda1ffcc6dca7b2aba2b12c6cc5470b66210c90d91dda4f22ae215fc79f24361ea43f287f3110e44fc1d583ad057e49a27a2c379032206a44618ecd0f3e486c08187f324760eac1d68163057f0acc15f47ff8eda3d145ee84fb02a63d1427d8beb240e48b442186b7243649e4b4086f107225864926933b2fde14bc0b881770e16091c0d7815101721ffa7a2d42b0eda47747a28ceaa3bb06442a581a90f464a6c8ee58d799b21b046954f45b01233ec37883912c324934161933b2fb614bc0b881770c2a0614bf78f450cfe191c935962706c2068ca4f81052d2604aa7a2d26d13623d12c6ad27917bd1dae312941088934bd40d784490ed55e6632a92f50ed55a069f78bde81f3503407c8024aad70adc694837d272e34740c89799075a55ac33a87f301ce486cbd59680b1a7210c90d945119f163461c99498b19f593448d94c0b19b481c420881f290a3472c65c4990a8563261898ee9048e42e2c63d2db1a0d631621d864cb1371adc9a852db96b233a4c4d98a725b552d6a5a829eb18305ac0c6562fac5e04c2c48c65919395ac60c28cbcab1f494cb5852db99f21dccc4892db0eea345c50784c7017e563cc278df4ab1f065c32a958eb123626cc488ce907165f0cbed80fd2d61624667c989117d21dd4c6058c383d23c02c60ccb91a49206e073881aaff70024bfd58bf89c612bc80058bd9a5219ec68e58bb806e0a72c4dc77516b2626c67445678caa131c2b358b7870e0ed2c4dd8b72492626c56158b98b0e16241a9589bb1363492c5bccf9158634943b992db1a4e153c9e28d16b16b0b14a4f58b3832e5302c55c70f2ca54c0698082a2b1530e2c1da52db8eea4b6ab12d6db2c4a2f52b2dc87b2db5594eb6d92cd2ca556ce96696daaa4b095cad952db88863494619c30916b12ffea9688412a4a145428992da8bf70224b1f430997fe345cc5583092cb633a461997070bf54e0e9c18326ae0f0e540b486fd2d2e5c1c0e480f501f930ce61984ba9f9f16acb9d92532fd930ce3b48d07186662a419185ab0aca5cec92997ed3082557c1b68cd702763f3a619cc333153283c9e8837b1a515c1e1ca8cbd00fa4ca2b2dcbe917fe0c2468394af9bba4fba9e8d65b289937862ba858708e937763cf921b0206210ca574c338dea5cec2b280d902da166433496a52e0e30cc26f96f92a9a16042bd84372c36105c9e84c339bba6132184c76f0611309e264876a8613345c5ff8309315525a62ea802486130c242fdd84f141d0c263b985650bf6247c01a89692e760c224b4c7730bf6247cc2081b10aca0c8c4b445fbb152159461986f5219e560499485fb00c6309c65c8de122a749e48a985ae98672fa465c8d82861361741844c27832e30e46138bbf0a9a16bc30e84c91086211490d923d101a06b439a87ab0172193c619907789aa11da4b4ce1b20ee25a40b49877006a231c1b981f702ae008401191cd2f0a03d40918ddd316340546215077923e00d4c20832301b225a40ab949320ee4732aacc0892ab1603642092510e320dec3a986e7301962be08a8fbab15b065cb2958ab97fe509c56158a98e321c4c6fc4bff96b22ffc67c589d872a1bf48c68169028e2152728c3952426159437e8c53091219d4354861b23ce1c2a5ffce5117fd5e2e041824a97ff33a49248be892d70d94bc5496992d625a4bf68bfe9ca362a4c4e8e511a2d629606c8667054125562f989549ca306c47288ce92e764bc4c55933fa67e0d8c7229252b0ff0df4b5b4e5199d239441c898a52425487ec3f82129ca3341c90f8d07032234a4964837d2d6e394464c8a0f2d4a3474b97879f27dd62ae683921f9a52487c69347b1899e1ec2c54d89d19d2629e1c2957582da4934aba58a5859e5ecac51cec9141d39e630d8e78b13b62745ac58838e42166416183630daa4f643f08f430602198cc41575389725d4ac4ed89d19f1628642185b2b13b33a4c4e989f9f92054ac4ecac3313750ac5f458998de21d9a554c0d11551625e29f937cb12b594c2b596dab127118c15358918ede34a2c47c0bd035d5d1eb0687f5253601a40bf565b856e596a991c08926454cfe37a856502da1c8416183630daa0c44180870b0c22051c2f9933f063e07e432f82610e9a15dc3c1574586fa1c3cba283190fea491494d8513260d08e611c8f089227310c48982a72cfe5702489c671122540368068346aa7f54fca754309871632f2183c307061246429d9c04127655c9e92497268e6319ec3878655085e4d0440b887b0e6155de806858c8933016c298858d09325d1a3dfc5912aee5f242c643c98f7e0f22621d46d053a310aa67c03d2ec92a4e62d831915254226a4a843531193d262a7928c84fb0c5c4ab427984fa42247a48279209142361c681c8a07360eca615025a11a414249bd039204a0a0449b503985c60b94a6750259e7a409414190389e77552c79d588d8012004c071588b8e42) (q (ReplayFast.packedGroup 6 0x4bc439385470b66211c43385650de24f441bb93f90cea1aa430d870b0db21b245ee93c3030a24aca088ce680d7240c175806500d60bec1588769099e0adc2a385b3108e219c7288ccf292233b217dc5470b66211c43386f1251e19d415882b7099e1aa430d856522610ac63b48a032922284a035c06512060bac6cc85470b66210c90d923d109a4834267876911be05a442388670f2e159437892e327a20ddc391822b24f201aa115c1690b521a32035c2b70de2357c4ad8c5904561d9c386858b0e66072c35b80e7056201ac6ab422b8cea5014354861b04561c2c10e82fb20c51c8e03282eb1206151c2d988432436366490693d106ee0adc3b488df0aca1dac93c84cf0a8e16cc421923d0de2357c4ad91dd0ece1c34392872313c21cca8eec5470b66211c43386f10cea4772346c68d0625483693c8a069b33237c2a385b3108e219c2b286f1033e1c9c1c9928f1f9253bc33a8d991b4a133c8eec6a90c3644c6b81870a9b4b3f245024d9987261c9c0cf97c702820ab415b82b313fa27d41b081e92b165f64bc580772f6d278663e931692070bac03283a309f627844598ceb2f661da409d92130722240a4f0c2eb00ca05ec3b489e119d64bc46958d9517d53356266811e93c333ac0b485650de216a41ca831311661dac346c9e127421a342c191c1233d27861ca81690c2a546410981cb00be1614889476b8de205a41ca83132e76237c2b282090ed64e8439296fd25251daeb9d88df313a0e5490992f123ce484c2b291e305e24664744911285d70194175876b13c2151c2d98cad9086486c93c968093c31dac2a385b31086486c46f890b0a8e16cc422880d0de216a41d1876906de151cb8198410aca231c9e48ff10e163354031807d0316186c2649224921761042b292e52792171c2e781d703aa556410e927912151dae39387fd0aca1bc42d483a309f61da43b589dd02da5cec92983912c32484c18982cf05a25ec490f808702ae530c916804100861adc9ab870b29ce31f4a0886470c764644150858506ea0d524eec9dd0322333c97d8cec93bb2f6ca488bec8ed75c0c97885470b66211c433884d257e210c90d85650de21c2cab689dd188e0acc0c2861b0de20eb4495837727f219d435484c90972338c3b58ce693bb1bc42b2870b0c364bc404386292ada1bc44ee83ad06ee4fe433a86a90992338a4eec185055a32341b08e4303d2076cb8082612c2a06ba4cfc585038523c62bb81c2907f610c18842eb80ca20fc478876905d61da41d1890386de3ef2175c6f113c233ac1c8961924260aec167867502da06442b284fb0626185490f821903521e8c3d287a90fbe20bc43388871a56635c66c89030ff60bac281958d133d23c6032883f13ba32b44788cfa9b2b3d1467d4cad97d624462b2984111be4b9446385c70b9e075c0ea8911179718ac10e49e18ffa2faa41fc76900ca13ecaf995f51a5661040438beb0322278467d89dd19d633641c89859242604ec0ab8d1103d620fa4f0c17b1e8927769788cea9207195c39b989b0d4923c61bc867fa54e0eb2047d3590fe501963b68065011e636a158c6f10ac25ca4385408f80ca2b149bb8ab680cb019433f8769011e0ac49038843243649e4b4096190cea0e44903884710ce210c91e921b245a1adca15854b0de213ec0d492f5031e23c415b84cf0d52186c385852f249a054a478c9f12aca5b6c4f0941513b90ac61588beb11df602467d42b197d60644b0c867507221bc48bd81a90d6e635c3cf8949030a28444d8924d056214bcbf78d1f29ce504233fc769011e152c27d8ceb240e48b4a158843109a1adc90d923d257e23c44778c0313c65594c4a965925c606a45f88bcb06ee0c740c78bb70cfe49e45fa467f83d25fe437887272e420d841aa826129c24dec63e8cac82fb4694266817c811f1bc42d4808f0f0e05d41ca931d30164ea40e492030cea063c2c285890892125424e85430ac206a43d187a5243620bc433884322b2481c1e088b31a22516c68c84730c9e1a9c1fc86a4889303fc02c8312811f1da437885a909f61c9c1c9928f249244cca4c844902b6365424a8d9902a61bc494784950a7e14bc33f80110776240c04784228cff067c393853525a210d4378928f0cfe1a0429783932f8e52dc93683cf2e421dac9064d998a9636646959207108a4a6cad681809b3333ac90388432436457491e81af25ea4c248ac4d95872644cc0b99493293203fc00581508fff36546cc8d95096a3692032c76d00c91fae6d38d9b10563682064c5d10d0d01963ff80650fd6151c2d9884324364774378928f0cea1da4563922d0a8e16cc421915d154e179c1e0923d2436210440f810725ea06bc0d496db0e6a02e40178569032a193c32a80c90f1220041e29567157e41dc56047ebb1be1ffa224c19f2266071c29a897a80cb1124032878799d61de690383839086486c0c9d27919bd0196224874f31be59e49169207108645748ac85e7108a4a6c42692bf101a48f490d83230362041c3a792f5035206bcb6d873503260654017865501921e243c388010fd60f14898806525661a741c183ac80cb0edc03289290ef1637e2248ceaa55b03d49565543a43648f4b23444988924dde2a398df0b65112656284fb0892627c9bb9543240e637e421921b0352063c9d45543872a1da40ba86f119f6) (ReplayFast.packedGroup 6 0x280c7e489de80632b2427d81530a96559450a82b711ae0c8c1618fb91f7a0bf417c8fcb1f1e1ae435e82bd0fb61edc0f181e7017a25d4018856b10a527de4fb8cec985f4a643854afb863a019c97c960c93ef028c27d85bd0e1e281415b8ab70a96618c4ba88d70a02333c6468c470d6e0d840f489ad006a010c9ab8ce300d23b924bac0bd2ebe5b6a487c3ad0fe607a41b0923d24364d6497a81af0d6e1cd405c8e430c9e0d04152490d97ae4d4c83343f780ca2b5c1fb8c0491af0c7403397fe90af0dec67e483d86f633ea3f5c37b19bd1bb6896884322ba151c41e922c8b3f31644fb8c5f09ff0dec9e840a380ca13ec37684ff26125414051859f02da51bc99481d3258a018c6178975306a368463792231b35167e1d1859f07363b2c6c487eb180625cc1598c608fd715941d18fe506de630c1b8459faa0a122c6978d5f032e1c646be8d790b3e490a3d2c565279201f4a668631873232f20e9c5a509162bda051c4ff26121bb403284ef0fd6168438787a5032e0dec93c88c31d9a1e7c90d87a90d721af40e987e524a220543f9888706524d741dc83ad1efa18c405186eb04ee215c12d47a58f4a54142b28cdf0dea05b4a379329258a018c46b92272e3e1adc159870b18d2319c30d923291af302c5dc922318111fae03286ed09fe4c243d2950502f61fac0b6946f26524b1403188d7032206a43d1882f1e8a368ca2d8d9c8fd7019437684ff26121e946b0817b00ca3d1460247a5a05a1e9427d85a509162bdc3f5837b107e6104a828c450cfe242cbf682b3118e1e8c487909f12191fae0d885650a491e9627d85a509162bdca82902d09de0e8c3f587a495ef05a42b286f51f9e5ecc46384f90276580a3f5c1971a36225c6bf47a5b08225f4bf6836f1fe2350227fc4ff20ee157437687a50fd62b940cb8af7151a54b4a054af78e32122c57d92a12486167c57b47eb8dda41dc27f87a50fd6065c93c837b0e3250dc5eb879f0f46486c1dc87e524a220bc3f98329064e0cb431cc6390d5a152c3a983ab0dd660ca3f5c6ed20ee13fc3d280650aba1facbc48c128fd7122c6908da725421a243f598bf1b411e966f987a51571167e2cf888c8f4b15747a28a7b09164a843d24df3a4725e242ae8bdf1ab7122c67b92a125d233d2292cbf50916356c95092e91ab113fe83b855d0dda019492f8db1160a60242a58c4109fe122c6f992a11a360f0c2578de50d1251dc292525f8dda41dc032855d19fe49e43d4888728fe4a8468d517b89c2590a83bc6ed22f641dc695912d1086486c93c8cfca0ef41dcc6c8ac520ef1c3c91c8cfb225a210c90d915d247a06a40d791591efa15a405c83c10c9e19549e58cf520ee33da91cc70f24f20dec3cf87a90cfe48ae9288887246a1d528bdc0650dda37b66968ccb95923226a138cfe988b34d49748d36907f1b04915942c8f4b2afc9748ac08ddb019427d93090aba1bb492487a5107e05b4a82946f031a4b14aba806306ee25d46179665300130be6f68c89244637924bacc2f1786488c614483f8f4a01946978975107d2a460bb887f237a595a4bac37d10be2b1a41fc6ed24922fb43d2d3090dda49242ae832300ca13ec3d2816d2a0a51bc0c692c500c655d41bb897502da063403186f51522489cb8f86b70d820acc3858c45107d2a465f28be324462ed24bac8d7032206a490d87f3075a0acc62a48d798622f149118c2a8f4b1bb40329309205a235c3d24501a4be140246bc8d706fa489cb8f885f0d6e1b0415995971522582c55a48d78e1e492453d854b24722f6c4ba806b176a0c741d888d70fe2056c2919251249a0ddc9ae49758e1e49242a5923917b6239c4ba8be50caa4ba47be8be7110a4d8c419945b17c525d62ae85ad0b2213844ba864f0cae326c1b081e901b20a9a3d2c6ed00ca4c242ae8ccb0f4a2b240c8854b03524c5c62a47a580ca2b240c886f50a96217c8bd815f0352559435b87a30f4a33748f1870b253620bc43382c31a2a186c983818122b2390c1d283fb2ce2327a665d24917dd25d62a586f50e6a332c44286b70f4e20cc4d8870b035e456463e80b9078225d298bc7a3063a5b024bac43708e91bb63768cec92e70df4c0046eda6120e8c2de86ed1cee489cb8f885f0d820acc1568c47156e333c9068c8c8ddb15745ee860589164a8467392e919c916f60328cee8a4b138c80043f78322168c03284ef0a9645ec42f815f03521adc35c86bd12ea25cc3cf87a30f4a1ea494d882f10ce221c983818122b218c41d2831d00c60f0463193571aea0fdc1fd83fd0a4a1aa430286ed0b794c2603292fb87461dda959c6c1244d4a9e1b08c9ca47f1b049ac52258abe4edc0b686fd2b120e54bd352238c3a48ca90fd383075906de07381b6a41b157cc6151dda75e1fd2898c6672a6120b61f184ab1059434e90d923d31293e960ba92c69b3312e47fe49e1ad2e0c3cc5a825493bb1bf41ca90d292070e4c0cf8358845b08b47d2476b8d1654acc3a445788ae119c2c64725802a059ca034723853e57b415142fba47e16ca032c76d00c90bae2069190856306440d49447244503262e580c880d70acc5da406592060bac032806b05f60ac43b484fb13ba5ecc09d92130d1b0ddc9e842fb8a8e16cc421921b05f61a3415b93d106ee59dc90982f11f791a369f789de85f74bc450284cf056e))) (q (ReplayFast.packedGroup 6 0x1c5433c816502c6001a485c3a30b3e019401881c5115e0e7c1b1872f2cf21c447f247e1aaba2f72388c3a31cee2f722cfc7e1038a05a4219912d108e219c4268797257e210c90d80310daa537c2b28065030a242c50b84ff06d649e44998a07056e133c66f86f50d9a1c2c30d859f0d521aac67a86750cf6193c89b8cf701ce568c2b993b889ff27f4267871109fe323a4fec9fd140e0decb5b4a17a25a210c90d8947a4f233fa3f0c0310e420d8c0cf9549038a10cc36a81852fda4bfc896884d0f2e251c3f08a1727a2281250bc37729322814bf38ce4928f44b442692bf11625adc9e889fc91630ddca4c8a05191a039c26782aa8ddb1bd4bdc44338062071403283a3086634b4376839d2b5e2fac67d8719178a598437a816d255122beb9d933e8ddb0e8c4a4933f19d510ce0e2803100ca10cc696459f8daa5b9433485830e3e51942ed81f527a5150616586d50b324f6433191390cba4a64311870a886706144a497ed116610cc0f18cfa88674bfc67541c58a82167c01881c50866019456482e10e5e29ec45788b10322584433bccb70dda492a2cfcac50867071433b8433225a50ac421921b31a910ce03281c50cee10cc2cf467780620714032867706c61b54a6f84fb030a251c896942b1086239c5ee915d0dea620c161915917ca0c041e1804117c605442b091e309f205c44a5c2bd0621251ebc48bea8cef34b4a158bee838b07142a0c4fb02a507160328a171bda252c4a38541086644b4421921b24f205d40e28a06886710cc4a54541942e01940188ded1296251c36a86770a8233aa4a5d8d91589251e0328031142e37b4219912d1086486c93c8cdf0daa44b4421915d22b20f0490d9279109a4afc97a81a9035e587c2b480b918924f2c8f18cf719e618e49f18cf4886700c4397843283df1b54aa086cd115a575c0f482c51192424c03f81ef0cbe0a9a219ccfb1296251c21941c5a89a210c90d93d103520ddc0c781c497fb586c89a4a1780624bfc50b803106c6588c7de4a1780624bfc55b806500624bfc50b86d519d644b4421884d2436457495f92f5035206bc8ac961f0ad202e41e08c47279620ec6738ce30c724f8c6724a17a5fe33ba376c7170e2a19e4376490f8c2645aa486c1970e320dec90f46bda4f230522cfc59f225a210c90d86bd24f250ac60a459f921e2c0a2a0d12d109a4afc422929b1086486c2a38107056e243443092790352587c1bb818f0b3e15040e249f9942e5e8c4fc4bc59aba27de3d0980e93eb05ac038818c85971c8437782cb0d89243e61f98091b5d2436569912d1086486c93c8aca915b0dac71646bda25a210c90d86b9a4f22b9a33bca2d284e288a31cc599251110ce0cb9279286e0dec38c8bd70f3e1e8c90d87e524a220bc3f983290c720c9a05dc6d52355028e3d0888c806300c405180bb2cd2019467e8d2f03c70dec33f40bb80624c242ae81e30e1e243c15b92bb2e3e02ec4998cf517be06142198ab92c6e5e9ca098cf688670adc05d8cdf0dea5c7c5ef8175257633d42ae85a50a962bec4868c490d6e1c2c8f1861b19e601a4266832d09a622b467b432d9d1e63242a1837707c247741d640bba5760adc38785a109de065c1bd981b2c7a59bc1d686770cf219ec35c86bd01761fc43f28815065a0ee4219454182b615040c091e12b55243e0f1803101461e4246bc2473085214e0f392788f2348e450345bd933e59b20f3c70f0f3e1ea491541e380624c2403281e70b7a078c0bd8cff1e8a2fba2dec2b70b4a0e8c2de81690f225cec92993292f4e018c1bb83ad0fe61fdc90d87932c1e06a493c818f1b46070c2c880e72da612a408f479182d20e6495e932d01ce15dc0c796d309524514031811f0f2206a22deccef0a0314045648afb18a914062ae8cff0dea49e44618ac90f46486c35b880d25361fcc8f1870b2c1a34541fbc61b02f90f3689883cc83c701941fb850103c60adc93c921b0fe60eb41bc8a8f15f62f12280c55d0a021bd415b927911861e8c90d86b7101a4a6c3f991e30e1658341d6861b06f22a3c0be8c2a8a032b9c60a890d0322217c0af81a90d6e1e8c8f1929b234a5a421e6c47708f20f349c441e395ce2bec63840318062028c0328a13056e34bc0f1897317d9078e9248cec806300c498480a300ca140438785bd056e5c7c0f1890f11ae2f6c360885326f20c5c5da48d7856e5c7c3878bf10d8250b491f93790a26152444683170ea22fe45db867b11ad243e3ce924906ee20fc66741e3856e5c7c38792bb0aba078c5ee8be502da49341bb92b10cf658dc5f348d790522ff22dec5bd11ae277c9598a0291af492450245bd940a492416189df244e5c7c35b82b3055a27d472189fc8a0300c4984855d0b4a16b403285bd02da079c15b850119ba48fc42987f32f463152429d249247e55943f98549075a5124aa94501856e1bd4161924d06220ddc1d687f321a6326c1b0890f1d120af62a191c12f49079e05180651429078e15b879d06ee0eb43f990d319260d847de403180ca028c98489f700622b1c27d815301464c244fb8065006234bc7e4978917d900c601881e3136a4aec15b971f03ce2ad455f9565247e144c2a4888d157a4e3c33a867b2daa2b020f3cfc914f5078e38784fb0a965e2428086b703c62bec4ba81531f920b0c6498e431769078e38798632f12) (q (ReplayFast.packedGroup 6 0x9262ad73b24a621d235cc9150d712bfe42187869533059497d49119b46509c57c45bd898616d4421921b247a31220b2c76907ae2bfc0b297070b7a244462a92071086486c2a78afd284e33f2488d361157d16f6c6e8d1882cb2bfc1eb8a9912220e8c1b78c5702ca33942618c550b6a6104421921b247a3124b328fbc82cb2b14c2081650b7a0ec43f98d191a5648f4a3f8cfa98af316462b8cea98b335dca138d589223155c27986f10b561b6c4888175072a6184b4b854313ba0c3c385861700be0af416397f90c4e4a4c1f99411091124460a5855718b2244462a8185157e24fc972491192222b1262ccceb19ca315e6768c45a40e210c90d854f15f92bfe1eb87fd249231145628aff18ab130c2da8843243648f45638c498caa591a622cceb19ca481c421921b0a9e2bf4b3c4bc5894203f257fc7fd157d2bf62619798954f0c7462f4a9987ae00c468b8a9915fa33a4b838aa695fb37d46d4947f15ef22143d39278954f2a9c9038843247a349ca3f8cf8954f2bfc9f68ae0953b00c46924a999a2e1bc43fe928f0cea349467492d701ce03d4c668ac287af23b41eb4a97ae7621d24d0c8d5251524ce8c194aa922b481c42187a11ac10f5e221803107ae1594c2089330e5e1da449089a509e6052ca7d97331f4e05240a187c5122a2524b9d955e92930e8c1cc8953197924560b4925d0b56067c92481932ac65e0caee8453004a173c4d589a1122a18ac6cc493387461ddcc2083a30ffa5c1c499814b06de3fc46674933ae0e33a21ebc44300620f5c4998a9912925ccc3b48b03152e2b9a54cc769191234b2499c599088616ac3b4819f0e42508c49084f30da653ecb9985571f4e558c96891ad086e4f64a5496c7002a04dc94c8543308e0fca3c3d2070b66153457a43d787ae4bec22185ab0de224cc279855711ea3e9c3c38ac5153a314c54c8175072a5a5c2448543154e1b1c5509411128d2a9e2ca928b2952466489d4a9995321adc3638aa115aa2b2ca6d8ace954316547d388f50aae13cc1e589fd2d8e176cb20936a953b1b6c54cd28b15722a5e93c921b108616cc2a68abc8f0f110c49988f50f0e2a64903884324362a5c54dc18f03512a5e629859509e61bc42d592d10b1a10dc54b87789533110c49988f50f0e16542ab86f11532066ca54918319d605d49d24a99888624cc47a878718a6165427986f10b564b442c6843719d62a5e0ba8395091249c434349fd89be5c923c3c55709e61bc436d928b0f0e063c0ce89fd285233aa4fec4f30b5605d41ca969713ba4b6410382bc8f0f1bc43c385ab02ea0e544ee81cb01ea4642499c0311265251e8c889dc926b4a2c31543d787ae4bea498d1930cd90f5e0cf84430b5600c41d186f107261c9c94797c7128e03f449a894909e6155c2ca89310c8627f434385cb0c161854309854326be00d41eb80412502109c35b970110062a6c54e8a9715324fcca7a494986122bf249ac393128e110c01889351292155c499494992920e4c4a380fd033e1c9cbe386f1251e16aca0a81751df20b3cc4f8595295249c443c4949929227f606c80ed0872097c8ad494993fa0e4c4a380fd033e1c9cbe386f1251e16ac50b84f30b2a2524321854f0d0e182c309854326be00d41eb84271a21285e221893293fb1c9c0cf84430b56154449984f30b2a163421c89498de216ac279928f0726251c0cf85950c861a1c309854302e6056c30585cb0e4e53bc07e97c726be00d402092d92e023bc44a488690632315a4a4c5bd2be62a824a3c0f5312e4ab249ac3a3088600c4498893386123492498c6f1251e1c9c0cf85ab09e616542c68643283e1a1cbec89030c160dd417989258aae1c2a490c3091bed1e961e087a4921714bc0e148f191e216e2242c549095612123f0c16924ba122c07e92ce8f4b10b42394717a7220c0238ac2c324d60c2cadd921504c2470473d420d84c2097c2ed80250dfe083233bc331066e0c3a31cc2bd062516f662f83171a7113fe1bd8d5c8867030c52943838aca4f24a66807d02ae008c2cf87a48563191c15040f982d216aca0680f90b7a0092032c185004900c6018877100c90716c6592d6832703d4bdf416591666104af9406583260714018806507460e0c158912d0fc205b40b2839d301a55745ef4165838a05940c98065070600c415887e12e761bd4896884d257e210c8ae921b0a8e06142b2872f08665e8c91681af154e55740d492f5176a1adc05c83c10ad2478c38589b127962f8c3118be727c62f942cc863922725bba219c065070624944908bdb0322587433b42b197d633ac0c8837d12e606a415888b32be657d43cf86b72e5e478c68f8d112d4a455c68c43839a5a55745f7419382ca07140188065032605a427d818508661c542a3912d1086213490d915d257e0e0cb9d859f09fe1c5cbd1922d24f22a9c0d786b71892281c1e080b9017e478cb718cf48e2f42a493a8cd087070e0c8964715830a13ec67d894906f633ac2cf88b30cfd167e0b485ab0aca557c57b819b28b910ce50b8d2c832749240e28165032644b442692bf0a8e10cc66797a310c2311cc20962288670ddc9754193a29e4baa0b2c1c500ca10cc2cf890b07460e74896884322ba486c42081030a8e251c0c9816d301a2f7c4988935245a2a9ca94819106fa32dc92596d92812179c017809d0e2e) (ReplayFast.packedGroup 6 0x2c12115c0070cfe0ec4115984f02960adc66f84cf289a211c4338e5084571bc40a58c5311be155c5038a05072a484c24489dd0456081c24e8a1327da28321d8c6f10892588c502944d1086486c55b9279289a213495f8845253620342ab8d5f0ace0ec467283191a621b6c945870b07ee355a33fc0070cfd12762ab84f30b5605a42a186132d2e052c2ca868d0d0e12740a488548d1b47f4321467f889233aa286c2b70cfd11262ab84f30b561bc40ba8543072a602c0e49203093a11220f7c1610062001c5078a9d061202fc9f58843243651440d596751b550586003803102c207bc2d584f30e42067c2cb858d085a53ec1e087690aae1a340b4881b1236222427985570ed21c8448485971236067c2d5850d27a20ddcbe384990a861bcc37786f5055635ea48dc19f0b5607145184889817e44ac9ce81ae90371da469641c58dea07123c0c0bf017a37ac4b58ccc8d1b53ec02185ab09e61c840cf85970b1a318448487690aae5b1c8be814f24924d7c00a956101fe126421d85430de61c0c94c821725de17fc10e939904a2318a0f7c031000e07ba33ed465055518be8e082aa8a1b1a34a4c41ef82c207bc97d42ab89e63e9c2ca827da2ce5eb20f7c55709e616ac37898d1251e039c33a827d03de0aac0ba8543093a5d2431742ab898616d4421884d243648f43cb8c49226e28ba0f7c27d0ffa1bc4c6880e7251e07bc92492b7290e28a4568815b056e133cc0894d91fd20aac69a836113fd09f6378928f31a2039c2ab84f30b5609f433e81750a1919f651685671b0909f6378928f0cea1c9c0cf83932f8e6344073855709e616ac33e816911be150c1f0849d2332184c13e8d77290e294c6f382b7097a27743c082bd0c36009c04693028cfb63440f792491aed18e6379929922ce4daa317c4c30b6a2104421881f243648f4a428c4914b114362a183e1093a284415b84c70ace14346f74525a5a21cac8b392992d9907be1c9913302e6067c39397c70de24a3c47a81ee84fb1654b9b41ef9f4e16544ca8f6b2f9105860b087691a5105962b3830882c3283c50b8d17017e0adc2b38df91bea206cc684007874605943a780070aba1dc424588ed02c207bcb1a858f04fa1bd430285250d120dbc317427dac6a122c0d8827c83df00c40b2800711da122c3b881ee8c5f34847f746058db64cd491b92208a4b16ac245963509e605d48c88d5b06f65d443f296b5227d09f613e8d5f1afa35e46b9837b295a549a13ed2390a4907be68b8d2725d234720b0c7710aba49243028cec800f05942d5803103de001c13e8c8929f60eec021862f0c72178433e81693082050c92e8c5512b6058470b802506ee5e0c1d5891b153519f631c85e104fa2ae231cd4fb077609f43a785ab07462b140b4925d18aa25b41cc8e168c5f53ec1dd827d02960e0c5698acb0bc30dec38c96ba8a3b1d3c3bb427d8746322413e8c6129f6010c2d584f3033e1c842cb858d121205a4c20978302861f1492e8969004a46b422d81d92a92552c1b2830c84fb3224630819f0b5632641c78ab682c321d413e8906800f00c40b2800702f607bc2ab8161240e210c90d8c890b2e1b4c37092790ef205d41c194ab2f760ddc93d831919a105860f78c890a3a20f40b08c6e8a3b05ec2ab86e119d60e0ea7d86d30b2e155c27985ab0dea05d4366922128ca56242f8841725c2176c31593351e8610dc17893930622067463241958e324e6c385888924f1058618c8cd8800f00c40b28383033e05ec0f785ab1996001c64c8377071e49ec0aec319199d001e66592071086486c420925103de16ac0038175071e4b5c07a815d19b6604429192f51a421d420aec6f50aae13cc9038843247a483c35b8639004f1bd42ab84f323c64cc2003cccb19da481c422929b108648f490d884124a21c3c7be920f0bc2333cc08831903521aec0ad852302c2057428e81af02fe06543a88377004e18bc9be892d1252001c07a867d19cd332e0f78c8918c324241b18c60870700c40b28383033e05ec0f785ab19d60e3c6448c998aae13cc39085970da61634a5598b906b241b41b291fa99131d3c97d4c6fad2a060a630c6db033e13cc2d5872118c2165ca7d91ad22910e0e7e48cea83df0f5c0f78c6f0e9e0e8c1c18ac298df07bc6748fcf158507be1eb8d25240e07bc634c84d257e2a641d5831919ad07be6929207109a4afc421923d24360c240bd83d719d22a641d5831d19f262cca3f8c99030a349c627836b03dd2a661bd8cf8952f0c640c1d24503060eaa1ebd24919d105961d183d702ca1dc4245876d1a362a6454b836f1c7231a467f81972ea21c4c9798d2298d3122c34494771fdd2a5e1eb81650eda2a5c54c858f2c6a122c07e855d07461b6c99a85c7246e053465e92210731319e279967f23292a669248cee952f059401889498eda34a20b2c3d70062059454c872f134a34b469484f30b2e53ec0218c6702d2050c92e8969152e25224b4c16924ba16ac0cf872103265e0c2c689690881319e6338cca922b53ec02186d30aae13cc2d589150dea05d43859465082e17c49cd862a922b245435c8af92436210cbda4c678da6165c2ab8c612956319c6774c618e42067c1b1954918c1319e37a930c98c316ac2cb819f09e653ec02186d30aae0b2c9ec940f232659fc94c85db18b318843854c578286)))) (q (q (ReplayFast.packedGroup 6 0x2b3a24ec4ff0db655b43788557093913fea158ab68937126c5f686db09fe139e53f93ed150a4a2c27344ff995a481a273d1531505126e37886db0aae55b424d849d85860e44963961906165f6c0bb86152e7e539c0a6849d0aee5b248de449dac320e44161872711fe0d64a08916c89372fb436d956d29be155c37888490e16127453d86f10a9e126c30593f906ee01ac430449d8aae1bc438588490c4629ec24dd2071086486c54d854f15fa123e47382ab17c90b7e0b0848f02960e8c3bb82df11de2b1216fc6db05c2155c1918ceb24420b0c1c8961906165f3410c960b048e0914afa8ee105be3f2c7dc8e830bd1123e0038bea838b4fbc0da921b0a2a62820b0c031000e2a740b08309038a0cb461c41c599d207142b2830908931bd41d184c30b6a210c423923d10ce563435b870b0eee186cb0c86752689071618481c5065b130cbba41ef82be60420e2c30918723114544416199f20c2466297b480b760247a2400782c21dc40b0800700620e8c02d81ef038a052c3b6836f04060e6467787eb1fc9080e0b481490ce6052c279855d0b561bd4c2f973b265245bc0a180f9081e4644a1c929706210716693876d141e016c2ae8949038a080cc5e41ef8062001c0b0805b03de0cb4676966907ae61a4563885719fa11241fb8cda88931bd40ba916f0b1e13cc2ae85ab0db6555c9109589029a051491b840928ca2434c0d86050c560aec33a8311040e464401280f72f550f5e3b68d2e865b05840f78031000e1db402d83d70892123c15283d7091e2ae41d1832d06de5114668432d8dea05d48b783e10b1e13cc2ae85ab0db6555c910814d0782186c91b840928ca0f6c31582b702ea16ac67980690aa213341ff832d1012134c9e08cf6891f1db4280444999de0a9466f43d78eda1e4450a42a586f614320f7c0311a4e00c40038a0f02c2016c2ae876d03de34a4101d2bb2c6e345a0f7d8bd141e34a40e2c70f056e2a64958405b8aba16ac3b6819f07ae13cc2c781c502d21e74bdf81490ce6052c02d80f7091e124cb1b957b249e037c1a3916f18ce0cd4c1587011926555c8c482a480b719ccbf0858f029213cc07e97cb00b60f448b08195232a07ec806981d19260a7c15083352961016ebe580fd0ce6163c0a484f3064615742738fa70c7245bc8c8805b07e61264abe80ff0c02519419a8fb301363fac7f78fa90c6e09743e7877b10723b940498219040507161eb81ef089261a42c784f30aba16ac0e28cec845761a411544499f9233b221dd77d227507be21d83d730d2163c279855d0b5607bc22481c5156d112621d83d703de61a42c784f30aba16ac22481c58dea05d41c796970389112621d83d703de1124c34819f0b564aec6678ce512560c640ca974719c507be7e48ab70db63f2422498690b1e13cc0cf855d0b564aec57d8ce5125607bc62344499b4a281437a8175071e5a5cc34858f09e615742d581c5838a5eeca5586d722ce4704189443ba4921db46774383871e1494998422bad8e06520f7cfa70c721c2cb8486232e420aaa0cac55d09ba0f2c94586c70e0a5c8c1554161800e00c40b0822b03de06541c1843b0bc2281ca7d83c10da613cc0b485650b56112437a85430e160f8430d84170bc2133ca26884519e620342a683fe8893178466f443b832a283c18480bf31a64faa1c1c1950b5610ec27985570b2e1b4ca7d86e1008617841c194ab295245f4b639385002a04dc0e184490dea150c07f849907da1c7c970826f1f4e59fc2ff873d01be515c7a582a5194511262f0877915950e0e2f094fb0782155c370838314462b2c9038843108a203494d84cf277a3564b998d572b563c2a21dc195141e0c2405f93eb1086486ca288ae118d20c2405f93eb1086486ca288ae1109a1e5c26286d519d20adca6b806700d231ac8f18d96832b1cbc2d589a3032a05a46928cfb0e32065c41e814929f61b4c2cb84f327aa159467586f50a861c2c204860f116648dc486981b075a4b841ed82bb0cea1fc435a91390fca176c19482572e6906560ca872f13461d3c2d583a302a613cc2ab85970da652a48be96c7002a066c09b949303860e6407f86f5238e150c1f684992332124c97092372cfe1cf483f4195832a052c692419588761b5439789a31a4a0e0c0a684ff1aba2b4c63794fb0aae2a9cb2c81950fea5ccc406929b1ae201a42668f0a88771cbc4d18a0f070628b21fbc31918dd08ae003803103de1c841fb856502d210ec27985970da653ec1e081c519d6281411593d119ca25ac45841c5833e16ac0e2443b941e3494ba4830887ef1c840cf85ab07ae13cc2ab89090b2e1b4ca7d8c610b1a5b1c8be804329524d7c00a956101fe126424d843b0a864a64381967f130507be6448161800e16ac018816103de0fdc3b4844902d2206ca7d83c1093a08acc2794fb07821b4c2ab84f31ac2368c37a97330a861c2c6ce83e10c361534265884f101e0ffa24ed4fb0da6155c2798a3d146249e437a921b0a861c2c42184090b5e293a224c81b08921da4a7d804307820eec36985970aae13cc2d5849d0dea05d41c1854329525b1c9c2822b0386244424c977d1f4e5bd224ec7690d72245490d973315fd11263b48a3d284e26f21fbca0f0ed224846fb8dad032e41c2115c0bf27d641c44218569103244aa0f7c16103de08ac97d43b1a84e) (q (ReplayFast.packedGroup 6 0x2ee1d194df0daa0b7c16586f50ed202ec27985570b2e53ec0a592210dc248dc0a68145091e0c7c2a08191295e18dc1be92c927ca32dc45c870d0a1a5adc420830d2db2534cb97836b2dca039c33a8adf2692528231bcae7107231c22a0c4e70bc22ee453f831d0a9e4a34434806d02b6105c60444e7951e509c60a431f8daa0d8c161831f0ef9123e0a685570daa48842cb923702961b84a7d86cd23c64e6c311848f0a82139c0c8863706fa507496493e52d6e2a9231bd21d0f0d139e2ab86e109e6537c27385e114fe23cc90385db108610dc90d8a9b2725150636a836305864c442a044e78f0e2404421854124361af205dc2df05961da41d1863701762fa445784e7283a33e2273c3091906130c15985b5109a4afc6d68379075902ee31b82df05961da427380bb27ca2b0a05dcb0126160ddc1bc80bb1b59139e3b48c3b177e2a24273867e8c6f0b7c1d182cb0ed20c2426185b51086486c31b9279115e33e231bc76906121b5426185b5109a4afc421921b1082040c31b8191298220f4a0e93e5155920f65808cc924e6582c6d646378daa30ec27396b717a6582c93c8c0e89cf0ddc1bd80bb181d0b2e16f876919d2139c31b814b107a0df40c88cb70e1a4f94964941d029a052c2ab86e129f6165c36a83a32d6e0c341b596e525aa503cb3f865f159622d416591352532316241ecc6315ae20e618e948a8c6f052c31b8a7d176e19fe90382b3063a4b0231bc7111809139e0a58bdd09ce4c2c56b941d2616064442c814d0296155c37094fb0b2e1b54b5b8acb116a2a8c9ec85410cbe59fc9cd8c2e89cf1cbc1be967885bf1cbc4d18ceb0ed234940a582df0c6e139a18fc6d505864f644b583010cbe503c0ea8621063d18de0c8814b0c6e57cc4b9463787462c0c643815f063a48647eb83631ba5139e61f8a8b17820c747eb8c6f06c60dec60842df97d61b542ab92210b2e48dc31194fb029a4e6c247819102960b7c248d5f512e5123e1b588ad2dca076c97042df8daa488431183a313562c0c97085411e86057c6e9836b0f660ab466641658db626c424741619072001c0b0803105be20f41d1877702ca0644c51880f0922139c9f7921b1bba1fcc42189f90b5e512451a44e78cfe26d2248c55709e616a437a8637136a07bc501416582ca155c2798c530b521bd41d189df10ae05b49949113028659b4273836f27a2133c1bb8fe909123e34248943890af4b8c5ed831914f520f697d8d2b0062001c41c82df17d620f42d48d250aae13cc37a885702f64ca4b368d9509cf05242d492532e7605b437a83912c3246f42734857832233645628849863223140d4483d82c22842273d21324e20b442734165987205945074839800e05845ee8ceb140a203eb43944c82bb057455b47ff86324b8a326c64d2e6a15cc99246b981fa169cc30468782be0c6490c45bd910a49fc228d20714f5112632d80c32cf651d42b4845082c30e8c3bb800702c20b7c22486870d721ffc454973b0bd216f4a578cfc8b7b5cec2de817b27de3d1490d8cf510864dcc2d78cf28fff1ae467685bd125633949b98ce30fd75a1c2d746b987461ddc62983a317ba22a4b9d85e906de2fb4b9d88a90bd205b437885a90aae13cc35c806b057a0c4c188837705760eb443087f10ff215343f2927f227e16d460484c326e6302a35cd73b115217a435c86b711862f7a35cc557010e05240a1973b115217a4279911302da478c2de87eb0d724f843ff83770ec62184a50854d09aa30923ffc3ef0912124409690ad1552132461247eb8aae1bc48f185a909e6009c8c8837706220aec7668bde811f023c1d6479189e6165426a84352e2a4b44a4a83bb23791ae61568185178e2f949f080d92dfd1a1e34392fa8d1b079c0d445e98aae13cc889816d0de216a42f446879a561124003816117d61a1c0bd8d948d0f1bc42d4855709e633ac31bc8a902da444cb9d85e987225864187831324e20b4402f8149237a139e273850910f1139e2ab86f1062613cc2d482bd29ce5044013444987461ddc00382df02c218dc27384490bd22b1c0af930b30220de469f45e982c20b7c003863709ce11242f4867f82be4c2cc08963888931124563815f3022336a224cc530b52155ca15867f0d6e1b1c36b8ab70722586433a84492fb6061455f941115422b043468abc8cff50ac55b83910b7a183c55f44e78c6e2fb41d1868706de314c2d484e70d6e1b1c3bf8a7f27da56a433f8a8489cf314c2d484e709e6153c903884324362a6c57e86b90b2a4a2cb8a92d10b1a114c93c87ff1fd11ae6a138c0a8d0f314c2d4855717ba0e44b0c86750d0e1adc36386d708925f6c3bf88ab150a50445508a8715061a362d788411086207c91e964f2acd1a1e3078a7b0a9e481c421921b15fa2f9233fcaa10a9a2a0a31bcbeb0c6e0e8c1b7867f06f2217c562467f9a7a511457146379a562fac67581910c6e1adc363867f1a3250f4ac6467f98a616a45508ac519b2344418c85510f8518deb0c867507221bc42ab860f1a32195431b95f30cfe4d44352467f83224cf443246378de2539cacf8fdf1fee0e947e3460f8aae18062ca849da952126ea5581372f750b7e0b0814b07461ddc00382df02c2126c24e8601158e58ac985460182c2001c16f849b093a50ac2f4cf45157114362da85af09865a2c56d4501a2a6) (ReplayFast.packedGroup 6 0x1db436386b70dea05b40c884f30aba023c4a582bd06260cbc10382a51f79081ea828206811f51bc152808f28de1694929973b02da1bd41bb8313231a2854104856703c6346a152c2b71429079e2c784f30b4a45c4afd919083c7169415241b585961bd401880bb00b605b48b7858f09e615742d280070746555c3b6870b029248dc204946507b618ac0da839d2c6e009a02dc007017600c4165806b0322016c0f186db0da6079c1be8ac70d0e336a0f3c6d307ad078e02d8031017661a400382cb0dea163c279855d0b4a0e8c3b681e3296652acb638015026e5eec1ce894b1362555c02186f50aba16940f3870a83c71db403587711a5e0bb43b88d2f03c61574910861b2aae0f048f1837d12e62b1c6898cfd2902154438c95952a5a1ed428f8809112a0ffc34c875483c71dc4c3481e305db59944b941e38aba48843b89557008616944a781e280b7001c05d8031059601ac2d2805b0d6e1b6c363876d244e06440d487a9110e1cccac6870d1592064468d8cdd06321f0c4248551142a2a8468a42078e5e06a49ac87a90fe6221c39b958d2f3e5e8c6a541e78c4612449cd405b806202ecc348007059601ac0c8858f0aba1694aab876d008606a43cf81e70206016c4a98cff040e52cca5581372f760ddc1d38ac8840f26c437a84f3244248dc0f182070c56459c2ed841702ee10fc43f4207a8ca18440ad88f72675078e9cd86230dea0b0c4d88491032b05dc103831080d70c3403581e30d6e1b5c2d292532e7605b40a586f50b1e13cc2ae935911861fcc176920f17b62f7c44297a30f4e2ed40d4946f031e277c15b8567075a2f941bb8525032a4cc2176c76d17dd0a9615581492379078e39786f500d605b42d2814b0b1e13cc2ae83a32aae1db43858149246e519420b957f0c562fbc0da836f073a2f7c1bd8fe4836b494cb9d816d0dea26c415591bd231a081c1a1831080d701ac186417fa2ce41b42ed406b8eda01ac0da86b70e0a4d643f9879b17de483c53d8bdb1102587c18c87df176a0bb40bf81dd288506d6035858f0aba52cca5581372f762fbc1fb8bda82cb163ca5994ab1cf901ae473806b0aba1b6c910814d2aae61a42d285ad036a19cc9a48bef0e1e29ec4ef8165054a2f7a0dac06b0aba163c36d9221029a555cc3486f509e616942d68bef0e1e078c5ef8a7b02ca18149a48be5082e1024974887f1c1e2f9a0b2c44307962f8c0b281b51769059636d92212c16188c64d81652db64b3454d443fa37a10fa035c6db0b5a2fbc24782ad193601acb058bde891f0dec42942cb8176001c5ee82cb091d12468de82aa85971db4165448f8ee233b218fc2e51f710c363b88bec85bf59040ca42cb832206a467781e786fa079cb8f42bf811649ba0dac31d00da5ffa018c0bb0ee200c46938031017606d400382cb17d20b7c186817b017600c43b682bf05660adc507946f189d0afe018971f192e36b40b182bf24f10c3616f85a50eda05b437a855d061a55ac507946f2f6613e409d894a861b1db40c885ad061a43fc1d642df86fa2522165cbe90b5a1db4b968d2705be0b2c18f8ae113ee2c0218fc191074e1eb491e831f246a450218fc7a11b590b2e16f82cb061b0acc1568d29189e326cb35922685970b2c16fd71f10be2c02165c19105961a3458042cb8d0e0e9c6a687ad0e1e3fe48a041b58176001c0188be90eda5cac0c88d811b061a34b8f4161a1d6410417390c681770584003803101760b7c18f8769091e06d416586d30aae1bd4385830d27de071490d837d0fe6210cbd185b50b5e130c2488c812e6631fa248c6291a290c36a578491061a3502248c54109220df496496b7191512469f7921b108616d42d784c31a8e5ccc6a542cb8ed22fbc2f08bdf036a155c2cb86d30dea1c2c91b816d29f6010c279854130e20b2c248862b23e23aec5da449188364ca2165c5410d961c842ab85970da61bd438592370c365cec0b694fb00860eec9cd86290c4631f489c8bc717c64524156854d099216bc430884706ee219c18786a9066e19d432641b585965b1ca7d83bb008645f443f86d30b2e155ca5587690dea12449f7921b108616cc28a961103691246908930a85975b1ca7d83bb008645f443f93850da6165c2ab94ab0ed21bd45ed82cb09ce178453f8319242231ba165c6f505960c3c1fbc37707ee29ea165c721151e0c64165925917b20ddc1b28352891f0c7c05d848f17d6124440d8beb091e0e8c3b48dd30dea5ba415d983719f512463b485410922150439085570da61bd4385861b2e760644a7d80430782333415695ef2d6e1ecc3f987f50a2a148490d880d298206bc6f587812e6629746f1879107fe12d46f845418aae165c36986f50e1648dcb9d94fb07761b2c1b2896b22924c4c3109134891f5b1ca7d83bb008645f443f86d30b2e155ca558beb0ed21bd42a0848f07463872247d4fb00861b4c2cb855709e61b2c24745418322150431b837d12e61a1c557463783222c0c666815f06320ab443998cf0aa237acb998de28a83354465582ad12e5123e1dd896b06ca4524a07913523c6586caf98e30863f34945f4832d06110b7e0038161006202ec6758bdd05be0c361be81c485bf1da469d93ef24361fcc42197a3289a16d42d78c63146212e46ba93631afd0b2eb2687f30ff2486c93f81af0b5e030c61597331861))) (q (ReplayFast.packedGroup 6 0xdd416581690406052433984d32a0a497433880e329d5134e254827106ea23dc269867101c253aa47bc16904e20dd400388ef017a23dc42495f911ff589433d8d6691ef001cbdf947111cd23be0038a4714861c3c9e0965a91cf22bc47348b9800e22e2473c6891ed122e605e80c3148120d6068887502ce05ac554449b893634b2300c1691069126e3ba883c8177126c05d81e38eea336205dc0bb20de126a05dc0bb03c6126c45c877502f60644387887310be06a496d87a9110e483c39a86b70aae0ddc67586550c02346245cc49b0eea34b224dc0bb03c620f445c8853000e334c24d88e70ee208aa473c00710e6341a24dc0070ee2342c0bd858f0aba064442f81a906ee1ea4443920f0d6e126ca5948b98176078c45c883c918b001c461c7711ad922e673b885e83c7326c45c81e30176230c69687731a56482467d48c3917222cc0f18cea9173214c0f1c77103c522d60038d0491670d74be741e381761dd442e8839107a1bfc11581e3116521a64348a0e9167064400388691a0d078e0f181b100b6001c50486f502da064433e88b3238e22d435b8824916b163c2ae957f246e1c2a459c0070ace36fa33ec191090d078e0db8007241233c20dbc5a524a65cec0f183770322001c33e933d0cea22bc3d681b72f5522c60c88007090e159c575963715d122461998339061d21a63608825afe606a2243c4870cf62d0477e8523104a22449c740bb81761dcc43480ba80db22c44fd806d147d22c6034806718e522be33d8d04915b57646c6486f886a5f5206fc00719e102ee05d877501be33623c8d1670f21037e05d87751a56037c05d877510de2faa455c0b92a4921be696870f30c64b6c675838b10de0ed243cc595295521be37a817507160c3c2ab817b0f93498c9309493027e52a23cdc35d316d18be18d8c5e89270c6c7eb43d189e618ba05dc0df10a620dc42e817b0176054a1c1c0071a0d02ee05d822b800e342a05dc83d045602ec0b2883d0e1e001c1c183d1091634121e8c0071482195439a88850f4e49e49248a32870711fc33d924906de1a247f74165800e21b450440bb82ea1bd48b7817b30d2163c279855d0b4a001c648810702ca159c05d83d12c36471c6df83831b16065cba888c30f92522435b8c7506ee009a1c1c007130a067c96b9167093102ee2b3810702ea1bd48b783e102f6001c4378db300d2133405d8dbf07060dbc7724383a5ae124c774416582ea05ecc3484f30aba16947d381652c36137494586c72d8e44c42ed84372fa905960038d01020e05d437a916f07c213cc2ae85a502f6001c03484cd07060dbc43c80bb09a636348c888c30d6e059205dc4cd0cf622ac29191a50f321e6c40f921b0176120a455c70f276a1d442b4933d11190e0e37a817502f661a41c79697070508ae41e858f000e08ac440888922e22822444c007111228fc6d9848b1b6a1cc625787309113001c444848b144922260038d67000e21f46b24881800e21b4512422b800e08ac2b38d02845720f4003822b06de22044d08d549103001c6b1810702f601a44378ee490f321bc789422b82f616940cf822b10f21574b1b4879800e358c0038d6700d2041c0bd867b0d1221bc77648738a9655921c1cfa70dea05d42c784f30aba16940cf83828df31be4168930c81bf037c3b980df10d31dc442940df81be326a430c6c1241d21260038d6c81bf212406f8ac510a621665f5885787165f6c2d5958e81bf215c06f885890bb001c66940df8eea001c5f0836f02da157c2d280070dea494cb9d82032652167cbd98035299213e409d8311092e0ffc78680df2ef65f4242cc7750dfd215e3ba9249106d19f637a870f02da157c2d284f303c60ddc3aa888d243648f490786b713622a6c33e870a83c71bd40b6916f09e6157c2d2830f06260b448e0805f03c521264248cea90ab55c45f54853800e3422424c775107120f60038d0c9073001c6704837800e2f8237fc00715751b3637f94d4836b0b0c366836b25aa05342aa81b490371a2c151480981fa03d482347df84e209cc13a8f9528363cc2219c0bd08651d9607085952e71129e2d583bd077e03f486280f5094e1d940e447c38e1e5b6a3dac67b2ea51ece0ba925d13c11e86b31813084bb476c12e4791a8a60d523c3c3791c411e068da94a08db31b64a734203a492080a3bec3952f891cce2cc95e48dc30364b7c46cf8e4e240a362c28f30b51af617a974e8d5300a4aa8468d8e525c82343c6ef0d8919fe0918ca88cb7177c8a34637a5b62e422f0c5632fb9125e2e597b0892316fc8f8448f87225e5a21fc3bb10b91026123919c87ff169497e963723210fdea2796df021e3b4a1ebc2fd2515079e32d81e6874f1ca436740f7804a03dc42a43158b1e154c2d284f3295652cc4d89631034205c40bf86ff06290c360b5854285db190c24b42cba68620da152c6e32c61081e0cf97a883cf030cb0394c0836b1c845488bfc817715a40d4408f856e245a035c3790f65016eb1a95fb2a0a163c3b6867309e61dc42ae85a50dea05b4994958103ce45bc4a5812912760c4ca1c839d30da0cbc4894031abfa5632003c0bb000e00c4165806b00b606d404786b7244e1b4c17686b7244e51bcb348972811f1b4c3b68d2f0eda1adc0b6806b0dea15741d1808f073a0c4c0f382a52ca233fa047c14b0b4a) (q (ReplayFast.packedGroup 6 0x11ea000c0cb00020332049c093012e1594b36496982363fa211fc23f1e2a08ec86f423f847e08f4784495387ea0f6a496c04f125924ae20f892a848f014c1238948929f00a406286a8929300cc0948ec6927716fc109478b800601ba063c09d021a031a026c09d1f8201343c5492d824e024a495c60b0492491a063c3f9088e1774063492984325e52490d5f31a1102662b0809892375b2c5cb491596e255e45b7491396a224465a7837b16bd24365a882b71389240e9338b5e91df54046ef84c11bcd21864308d2c918b245c5d547af9382298c59787af165501ae0cc806a915b19048e580e504dd2296b538b50914751fca1f927280db01b44dd48899baa22061bf837d1b21201e4038c930cb22e8a403c657100d21568e591b090932124c488de89093195c32a8cc2907b157c41e963701f920f62af97a72e9a58dcbe548258b86174433648218c921cb2409c007091622bc9d547e18112138cac3448582960504bf6819f090a26123e0ce7118311e9624588ed1b92370c24dc42f0cf612bc24d44858abe231c245816927925e0c0e180630fc2039c4c58981090a262233ecd8d115a15b6257934087ff0ffc188455389de45643d2856c881316442dc86f524421024188444589de065ca3f887b110a20543d38833035a11148ac449b8b42204c410888d2f7a120a18ac007180e28cc6c8867d1b190b2e13891490e9a5d5c80f4203829e4e143e0416580923fb202dc00700b61dc43b98d08817709fc7ca405b8176016c219816519b2080c21980bb00b6059442a80bb00b610cc0b2817b04e20c5433892911fda3cc432b82ca862b09c47d397111f2a3ef413982811f665c3c7f642cb818637a2101c05b017610cc3bb81658eea001c669817b02a61dd4138817b000e0594473867125225b147b3416590920594101817b30d209c42c785a5000e3e9c27083150596126c68542cb8aa609c4165858f2956515a24dc6b7104a5d8c907431582f6001c4c98dd51846195c0c8885f03520ddc3d488872dba1cdc6c986b70629080e13882cb02f645f49c582711f2a3cc4142982d1fda19049b692a282cb09c4003883d093605ec8be8271000e080c9c58165148e0abc05e8f4e82cb1c3c4ba8164904b13cc35b850b104a23bc23b484982f6054c3ba858f107a228c424870f12ea220410191711111228e41e800717c20644462886983521c3cad9449b90da122c4738671115e1a2488744338866126c3b9885c893702ec2198cd904e21dd41ba443388661dcc219805b0eea126c42ad2db10e634aa269c5092325126e02d80bb04e20dcc24d8433070a5f6c0bd86f50aae21a4269885490d345f41c29291007623d40a7887f297d215613885c513321904b9e449b88661dcc05d84330eea126c6c38d8518021c3c0c895b3035118be1418f2e893702ec138837300b610cc3ba88550c5e361c6c2870f1b0a25bc4b6817b291a21a4762849a90d325d45164855817609c41b9843310aa016a430c67b1a3d21560bd948d1f763b140a78f93007609fc7974601a3ae19c2219c0bb10a609c43b88374810b09fcc2a405b80b63364219805b017609c44348565010a240c0b693290dea560403e94552ec231440ef8503207e21548144085810a180405d885984e21dcc1b948558446404a300c08510d21594219805b017609c467586f5070a05b499495812aea0c4ca2a84f318a2140e75d82bc89a725548d7449b870e526465e807f237510ce2198773010910ce02d849b0176140c219860109a6296a300c1910e1e134cb3d8a528867016c4348085086630f42b286008867016c28180bb086621a4042849b0e1e240c42b89ef185a51d444287a72cea5302281c05b0a0634aa300c9a7135218046c2450380b62844281819109361c3cb2980ba8a0721a42b2808500b6140c45188a513de1804516450390d2021402d849b0176216466c80bd0a064b6c430942d10f6221428992510f4e4d740d68377031e4cb45f54503817a09c40a4859511ee21541b98c0102d2140c7a08f5b24fa0b8c7ab490380b633aa269c4d31a5523de9a19469060923be0c7893090d3016c56245038b561d949fd97f6810b214c02dc775093602ec042877100b506de7938f392a960b9c19b8f2c80b709c40038375036e19c4473805b02a6140c6a180c31a663d9cc1d97b28a0709c41ba8203000e21a428189031b85140e0c8870f0e6a22143d3850290d351bc99497b321c2515409d905505c64342281c0072982359202dc007036209c41ba820311ce19c475a85032bf6016c6b68191000e1c3c39a887b1ace4bcc6b245038322001c57881e715d1080e138800711dd06de00381b72a0a2aea0dbc55d0322001c10181b70a0628644348a46916304eca6141b7800e140c523870f2db621ec51281b7105354b451945038456134e0c898aa8407001c57881d3916226ea042c49b01761bfc3b8820304e2001c1ba81d317e6308460e870f285a1b0443085130a9221ec4428c1724a220cc3a885030cea0f0433d8c1b2c0a20a48a596d5010a51549b4867129d5074e1388375000e134c0e995050ce2239c47b8903818640e47b348f7800e3592269c27106ea001c26988ef81c222e43388f6711cf195c32c8dc289a709c41ba81690aba001c2c896370b7212a447788f7017a4ca4bc788e684071dc40038be104e2) (ReplayFast.packedGroup 6 0x324447f8c231b96064476180e90f3e4f1cb2948ff8e1e23fa48dc39b1ade1cbc18a8fd906fe2fda450d329157520a654c8aba8fbb06ec27e89f925fa2a84771456d8e1e25d2225c4fd16a106ee22584fd0eea1db42b681bb15d24ca46b241bb8ada2d440c8855d03762bcc2b38a49029637440a387e122ae36f20ddc1910e1e0c9443d81030fca494441480a12cf63242050c10705c209c41b0800515b24ca46aa40058e1e06441bf88a1227e4d743aa83290a461ba40dd80a123ca00143ee4829864a21ec61283610ace20a22b6c56d1a05216e6e292091b1515b632a8b51032215b41b08c91018659ec0f3885b0e1e37422b6c1912bf250f439a444b889613f43ba876d0aba15b440e8a8118463064192814b110a30740a3883328b61f8460b481d9532122c5798ae925d22baa2b6c77509fa302c2b68c190ace279a2b6ca9915d2159c4dd444b89fa1dd43b68c2d0ada112c5f0481398322bdc192444b8e5e112c1b08c910cae34341b086711025112e48d8d652bf2122c816865507061cd436d82f90ce6555cb1a8885029a12a41e09313281e4d2440e844b0b82170c2e390f1085e5c0463b491ba49219f60ba883f1a060e0eafc848b0caa1cd443d83830cfa364a1c1c48b032e0e0c6e58dd109de225a1c1c5a1088a0e0a2b6cb13171a2e5c24586551efa1c3c5c7891b0ada21ea616c77509fa30446054c258e5e324433880e10cae22e47ae4c119a06159c4fc4c0b8eea2d425fec007055a2ce25f4c361100e19c44e18fc6978b2c5ca3f8b1095c70bc418744fd89fa23b45714bbf800e2ce45e287c295c71db45718aac8e231c44387800717fa4ac41d68b0f0cea1fc4bd5810324a2039cb0b935c95c72b8c56984fd0aba001c1d1890d177d2b8e5698ae3150e0e8c397924906dd2b8e3b68aad15a61db427e8ae318162fa2607c9c3000e2cf457f87c298170d8460289c3800e0ab415b89c2980b15740038bbf96160df45df4c01800e300415b89c89803001c587891716dd2ff63878007256219ec5bb4be995a61db45f484fc97e7001cb104be98aba001c1d18913121a2efa5eac2f10dd92efe38780072c6e499c9584ae395c62eb67e48a8690cb001c4e48b3d0cae21945bb4ae39532001c1d1891314ca001c1d1890d0e1e2714b2c92b10fee19d433d879316ae5b54bd58ae316a513f63b68ad3000e13f45df8bb917aa2d7a018d23d00622eb25eac007169a001c5e9932914c92f4e0038b0b2e8a2d2a5dfcbb9155a2b0c0038bbf169a157400393f714c92efe1928bbf06c22f1644392bf000e2c2cc3f8b38977f001c58588a3169d2ee60038b5f176f2b0c595c48b000e4ba45ab44fd8aba1db4569800709fa2cac5db8bb9174a276453b8655098e0adc5be86f502da0bf4178830f24420ddc30d959907592ee600389c5000e0adc5dc8aff064a2dd257fc007110e4afc57f8b0e9773001c5aa82b70caa0c94263888310ce1aac30d82fd24412ede0038a9914c92cae27e876d15a61cbc0038bb716562c845d289d90caa228c5c58361169219c407095da9657001c4e280070e5e0adc5578b2b122e201c32a836117052ede3b68aad09fa1db4569872f000e2edc5dc8361100e19c407089c9000e2dd4aed8b3c9773001c1d189151392001cb2c87f315fa2dd25dbc007138a3f240038b55056e001c1928887257e24441d64b0d82ea1bd42ae85a509e6181436d82f123c2252a41fc6f50aba1694279858f0c0a1b6c339840d244113f63b68ad30e5e0e8c1b784fd1033001c9248b4c89fb001c40c883f0caa2eb44428883110e20cc43392bf176e2c8458689bf16364ba415b84c70d822c6435584fd0c36490458a4bad800e0c94ac68b6d0d822eb241fc007174a2c5c5b28d1706fa20fa40cc00715862c2c40c87f3176f001c1d18bb5121a0eb25dac0072d392066003923d00620c9426389d88063195491e803110312eae0038a7713660c941be9592972319ec8a04b2b8e1e0df4b2496589033206491e962896030cfcabb4aff86fa0eb257dc67b097a2f52432c67b097a2f5457d886495fb195457dd23d1ef92b8e073806919a92b86003891095bf12f49a5408f800e023c4eb4ad38ee22a2a567c4bd2eed060e1be815f243215ac0c14ac3800e2d52035c15f00d5154e0c881a90f461ea441788872906154a55ec1910e1e59ec6b24aaf800e2c2a556c00716bd2a9e08981191da1045e08b8f1e954301a46804a9d984256546c84a998abe4f22545c00716b92a261be8b0a950f001c5a64a7d800e2992252c4a5094614ac2b985b894c7001c5914a5d800e2d4a52dc13d05ad23be97086b522690efe6eb88ee877b0ef41df8bc4942f190450b884a94b3004ca1d4a35870a09a250cce5f1d1209fc7094a178e4225924d4c2450be609064d49532847f08fc857909b04823c0a4d4c6110fae017c4d44a0b801260624ffc27104d527e650489f7800e27124f7c05122c9037613880dc93c3155c2b087ca90e315d443849c18aea4e8a236c45b08d926f668489ab800e2d6a4d4c05d220d2416266890485b3424416c4239886a542a11bc23720a63bdc120903e846f08e411a82371e2908e611c90de934f13cc50549a38026002c04a47af8f5e2c1a4cac595246d25ce2d5980692df4d7c0e5496d815e070408240cd849a1854acd40cb90fe0c4204bc03d008a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc0d6879f24a252243a98dc90dce03e23d2c775148e37542af96371b925224a0547938ee22e5217ec77512ea0bf227ec7710296373a17ec7750eda0bf43b88dd51b22370c5238c21032e02fcc3242fd8eea0bf44614485800e2d62224c44908131dd43b68aad1a190bf60b6855f01420bc417e840889070f8c15b83ad0fe21fcc3fa87f7103e48f440687930e6a10043d581210c9e0f0434780b92506120a224c55f0eea02843a7814b09fa40b4a8287a506c2228422497ed090a2cac44044498142021c3ba9505011211245b895910e5e201c3388fc688931d3c0038c91157a11223d2c7750e9e052c170886510ee1e92432d5050e9e40b4bf688811656257a3d2c7750142541404480870e9e0e6c3d2891516e24dc459182b3194242d23d2c7750e5e0dc41389505020e001c5fb87a510f60c946b247a5800e040c3f29251000a355227ec7a506c21dd4397855f0142228427e879d2f7e0cc417c867f10ca19c4aa58c9290cb1dd42c896372da612a445c886516e122e63ba874f0e1e001c4fc8c9118be5892450c6f502da0b0c17e831111ae488227ec72f0abe13f407088a1100e2dc44e18aff1ef922863978671000e324447388b91e6d13f62c896372da612a44508c0f139a324427e8b8e9143001c64888ff144920f648b83ad25be2f123d2c55f01421e940b482f105fa20f437a831120ca488241ec7750e9e0e6441e47a58eea1d3c2af88770f4920f63ba81410abe02845ea87a52e9a05a401a804f240620f44509583000e159c51248a191025e9c4c3800711b522064c2800711b1207660e800716351e9644087a5103a30046b2856716e11e9645096370f4925365198007139522866008d5491032fdc0038b0e905f279c00389be8f4b1e9440ec9c9000e28923f0ca3f000e273a3d2c199090e30046b345b795b22bcc57885b7150113f657d8863159e03a45fb40a189fa1dd40508b508f472aa423b4519a87a3df20e9c9930322217c0d483770f4620bc8ac83c11ade1bd4161924d242a05c40bb8aa908ea11dc2c48c4883770644a1e40a18eea074c0dd84fd0b5a1db43b8805b01420c8c1b082f905e20bf428c46318d12317c80445198aba4a8464888e70ce216b402d82e11fa63e7c775900b0d5a3a0485040a183a6157495087710eda02843ba84fd0fc2122c3188dd51b22370c6e487a50e3219ec21784af0a3118c60e9877501421f842ae92a10b5a1db402d84fd0cfa1574950902d0b5a016c1c1858f0db658d40a693350b8e18c21c1c3831ac91f863b8855d25421db427e87dd0fc2204e440885e8fc306442ae92a10eda13f4afc885b0caa1cd443d888502061e9c9b381ab01ce02e409547dd984630844098c0681431dd40e984fd0eda1dc40508a9911da207457847c195b222842dbd52d15d221ec19240a18eea13f405085b7157511266118c190f821c3c22445b783a616b43b6805b0296157495081470fc24f3417e870b031a05ac29a82f902821dc427e877506c23244338902d0b4a1f7401291bd2c5e16dc26d8b012d6502860e9855d254216b43b6805b0ee21dd427e8371129a2a045798af115d20c9443d81030fca4944050494d8aba4a843b6902d0b5a016c3b893cd031a052c0a082f905fa051c0b5870b0fc2051c3ee920d2126009409580af054256fc4a647dd8b8e173cbb9862a83a730f43ba89f90b5a1db402d87710eea13f43ee8361192202f40e9882981c219c44738f3683a713f43ba85ad0eda016c3ee81d31f921dc46b684fd0eea16b43b6805b0fba0d8464882af105215b497e8dbd00d23b82414c4fd0eea20a40e947dd8eea13f467887750eda13f468687750ee213f4685877503a61f7455084fd182206ec27e859102ea1574b6992fd2c6e12a446a92210c3649e43cf87a32782203494d817d1b692a8654c84fd15751f7627e88290eda1dc427e855d154212a426385b90b221f746c54aa19aaa112c3eecd6d2a1a3592225c55d25fa58dc0cb81a90f3e1e8c94d8d6f1ada358c6b391a502b64f020e9c77509fa2d440e98c3a83732e5c5bf88a52a5a06e443d8b8f064a58dc5c641d38eea112c0e987dc911306446ea88891b2206e4a968dc90f3e58dc55041d38eea13f4504877503a613f45a085670eda157460c8c2325fa58dc60b8c1b00d219ec3448eec9683074c3ba84fd0322057c635836119223b0c3cf810316821db42ae8c6f9d861ea444385670f863714b1b8dca98d7074c3ba84fd0eda0c562ae872f0ace216c97e963718d60c546c94c6ba41236f420e8dca98d3152c632cfb524f125d61b18d0a90ef1bd40b696ae83a71f743b6877509fa157443b8af303a62a0243bc55d031a4fdc0ad8975184629240c88567035237143cf92fd2c6e040c40f8dbd10ee372a4bac70f18ca0d846488975144931965fb92091aa9318e19896b298bf22bc6864c599f7e3ccc08a8ee6989f3b8cc578f2e910322046ea4c49b0a24dbc498437f86fe2f82440c88118413116057954485bf169416f41bb837630f627e8c0a837706ec61dc5ad18731db42194c2daafa1b3a612c36319e12a869698dc28a33145c28c93b48f4b065c38c87a4837706ec3ee491b8eea1dc468547dd8ee21dd427e8d0a83771dd40dd88ed0fb92286a82920915b11f762ae876d089606ec2c884fd0fba5b4cb1b84a9114220a4512891b06c2) (ReplayFast.packedGroup 6 0x14684433582960c569f7815925b50bf62d78b7285bf5d2cb6e42a5800a481c5d741e7800a2d6a0e9c00506b633ea0dcd44d21a6210a0c1d573240d04863898197102903a63878719171102f60038d0281471bd40b683108143001c504408f9842001c58f40559d963822018c05100aa45ba002c7710eda00c4047800515162abc55688ed176d00c601887710eea0014047878f06dd00c63b8876d011e001405180e90eea00c42ae808f000a028405e8a870b1e15742d28121161a0f5c52c40a3811e001405180e986c22eb40038b1f177e2c82051c08f1516023c05180a1155a01ac4fb84850a960dec03196590fe21fd4928929b26ba148c0c040bd800e2c7c590882f16220adc1bd84492c6e20f2051c03114fa023e48d8c0b0b5a30e40028775011e0d84051876d1922195c3978be1091623b4338863081471dd4047836119220014051876d1f92279c2b68c228147023c3b687751ade1dd41b08c910ada27e2047c0a3011e001405e876d0e5e00143ba88ed0cfa1f7205ec76d0e5e1dd42ae88ed0fba0e0c245858f0db658d499a85bf0b8259fc91b9848814702f43b6877518221dd467887751a1a1dd42ae95f90062028407481750145048637a81752b126174279917925b1028e97e96372e32317c0e4837701461d52074d2fd2c6e2964a90839d1d1a0dfc7b840bd811e1db43ba80bd144a159c6b240bd8eea00145fb85910aba1cbc2dc84a91aaa112c512408f806202f2035c007169d00163b6800500d6023c090808f000a01ac00380e916bd04863b8800716d62ecc18c818281d306c45e9406b800a001c3ba80a100d6023c09088ed01d2057c0038063114a06e438781d31706195419295f110f62214443831d24a2534c40892bf164e1d4c1d6808b0a26147c34c8697080a2e020e9c00711462d520dcc0071716228c5d2412195a60012074c36116be06c45df40c18b225b4a047c005000e00c4532406b800a001c01880a100c61dc42ae80e9024201ac5d9808f13ae2e8c1be8b8901824a9a035c005000e1dd45f48007114a06e4b2c82b70fe601ac91e8b8b064a2e0a0dcc007129a228c4e841218aba1dc400280072c6e04845d989d7272e2ea2090c0050142018c3ba8031000e06c43b8855d01d2164497e96372da612a40908361138630145af4121800e22940e981211766023c5c44121800e04840dc81991701074e00389d3056e0bf20dcc551000e04842b581990906272a090c0072c762e444ec40e9800e29d453b89b317564e5c537963714e102f63ba8aba800b1dc43d2877516a200143b6877506c2324401880a100c6157405e8a0901d2342c0c881b915e637140af81e7024237420dcc8e703221462074c77501d2342a090c54b24ed03a63ba855d09c21644816819106c2028403185a501d22bcc4c9815f03a6374416f8dbd0aa249da074c19110d2324205ecc91020e02f441481b1020e324405e92fd2c6e2964a90918b1e3603a46378dc8800b1dd45a88775006204843b6877506de00c40508063000a37545798d9302be06eca3f8c6910b637441eb8dbd0aa23192002c775006206e41b8827106de0b84152831515e22ba456c832510f6040c3f2925100090c560d8881310b606ec19242a58eea0dc41b781b10062028403180d9054a2bc46c8815f153a54b4289879903010a962ae84e10b2240b42d180310eea02842d287c12bf206ec2a9920f0e6a1adc327847908ee160421b8439062a0a9490489791aaa4b6494c9178862b35a4a7b92208373253452392091491048609087930eda15740dc41218eda048408381b11baa0c5457941218322041c0d8874f0aba2224243831515d658dc2db40c1855a131c06083ad0f2a0482018c77100610bf600388c5170900c617e877506de1eac0508335010e01f4044876d151654140038bb9075e0ea45838b1500622c5a1d7c007174a2cdc5ce80318caa0acc260861d006258221d4d02d2a0a001c2af85a50e1e0df41d784db2bf65b4c2b8857307520c9443d92510eaa4d7433a86e7094a127c5a688cb27c214fc167894a8753001c5b28b2d1a2e0c5c15986c107524b7c90743af8e1e001c1d792e9064a2d9c5978887062e0acc96e43af800e2d945cf8b2d0cf60c5c15983ae866b0bf43ba836f0f560cd43b687110f1f2064557471193f2001c5ae878f0fe6001c3ce871117491e7626380308f1f0adc5da83ac8e230adc003837d075a1fcc91e832516a90cd63b6833487ff001c5a543358eea164417e836f0f56001c2af80a100c658dc2dc84a907fe0cd43888b1f13ae1e3c5d447118fc21c4441743358abe58dc05085a5033e1e74bdf8689066a013c07f87bf00165d82388c2b7000e1c4459043ffa5fa157cb1b85a502da1bd401a976107fe4644b8647e18abe16442dc84a925fa58dc00380630fee1f844e389d913a60f8c387837d0cf61d54446888f247a203490786b70d82283caab83c10806186c38586f513911fde2af85910b7212a4b1b800716ae1e3e15b80e9023e1e3c5da8ade8f570bf43d2c77516a213f62d6876d00b511260038b211622230458c42fd85fa001c224877116b90bf622487750142018c27e82fd010e0224a82877118f636ec9118dc285fb1dd4224897508921dd43c982fd0eda157c0508771028237546c88991131e291cbd380350e32065c1bb87a51b86)) (q (ReplayFast.packedGroup 6 0xf5c178814515c61d1c1888371060d0e5e066839706d22d421cbc3af019a0da41b58c91072e065c1dc814b0896121c65c87691b8a12146e8448798322074242c4c324c9112e1dc814b08864b9c18443b9819a0da4a474397819a0d8c1b4839719e10ebe066836918490e5e1d78197072e03340a5836906d63244c51912d1086486cc5680cd06d228221d7c0cd06d20e5c0a588c706423a7a1cbc0cd06d20d8c242437f9a1a341cc1e8d0486e310d426a965d292a2aa21b3c1692ed10d6e6b5800716f50c9e590800718450be603f966683a721ecb09888482c70dec1bf40cd800a058c69581d3019a00140b18d2c85e7307c0038b1c83a7058c0f3800502c6214c0b181d306ce058c64d8163000a2d6c57b87c2854b4b241d6416382c60a941158b5c854b0a940b180cd05f2362415282f905e6058c1ad8d5f064e507458f432799722fb2152c16306b60334179832706b60a945c48c1328562b92152c37114ea2c7cbcd82a486e3065c65c942915190c9e5d98b05284e36c2179c16306e233b20ccd25d10124aba0b1c19905f20bcc0cc8327019a00143bb835b06ce0e5c5348163167d0e5e3878397075e481c421923d0f8650ac5e643af954a16dcb6d92db110a1b6c93f850c872f1bd40ba838b24c607249018313031e016419a947d25b50bce0cc82f305f303340028bd507661dda179c327283a0be41798367072e29840c18b08872f0e5c57b96dc872f509c53c42f983321bd40ba82f306ce0e2c18981c924060be402c833525b6164459c42f982ea0e2c37a83130392480c02c82f9066b1bd4ac486b925b10c9e0668aad019a0cd41cb83af06b60b7e16f8326875f0334686439786ce0d846c94335833203341cb814b05e64b6c2c8885706ce2d2419a8bd8872f066406682f306ce0bf4b6e888524fe1e9c1b885b30a9e29dc9f78a8e86e31bd40ba838b15c50bf65a4942715650666066819905e60d6c17e83270e1e0d9c1ad837102964b6c2db8cb086e332c40b18aca864f2e2c60a942b066a2b9a17ec36706b60b7c1ad8b4f06ce0d6c658895d12b61f0c0dc8885144649fcbf6920715950b7e4be897f171632fc32b81b9147a5fb457392072a86210a0ccc2f303320b7c5a68cb917b90b7e1b382fd02964b6c2a382f9119e234459e97ed05be272217ec367064e299c59e854f2dba4f141d782df110a2dd45bb89c924fe03d48a682fc864f0c9c0c18ab6864f0d9ca138aa2833303341b3832702964b6c2a38198864f2df4a138ad685f34b9c96d42f3819a0ac600287768333129465d4163a40e45443e140cd82c6120c066416385e603341d1816306e24bc45434163819a001c17982b116ba0d840038aaf169e05ecace878703320de438992870566040c3f2923b064e14540b196aa85e703340038b5d019a0e8c17983710e4e0c8c3788a8705860e44b0c84f12b765f6c2b686d9000e0be42a78a6485f319d400385b3108e219c0c2844b28222f445ab42f3819a0ac41b08007169e29f4003854f0b662104081927316150ac6158867d05f10ac606683a305620dc47d28a868563033415883a30de2001c2d48a87072a05d49d3980b0efa4ea40e482f32ff246642c280e70a8624342a285b3109a1e5c53289f90eb22d4a158c361019a001c1588b4e85df001c5b742b1819a001c5ae80cd05f205d44ee86f10b520ac42b5800714ca2c8c5ac969b2c3d0ac69d382ef02ea0e5436695d7274e0b1c16297db0de2001c0c287b321264fb43138c7d16aa4a4c33082b127410be654380cd8ede00146848487019a18c40a5816d0dfa4bc45718377072e07145a840cd800a342468586f1090e18dc066861b090e18c437882f906c22f8464883b927f219d40a58b510322195c2a98309225a211c43386a50552312a1dcc3770bc90e5e6038b1325ce3072190c5471b6d0be631891b30bc903360028d09090e0c84066898f12f20d8464888d30372227c0439772819b0614378839706e232441dc82f90d860334acd93f92b8e318a361c4870de20be42b286d9192218c42d480050c525bc436487110662609cb5985c521021b0c29896d68e231bc49fc87052ada5042364c4eb1d1a04047b943b987720ddc31885e597ee07145b843b9890e1bc42b2894105f20e5c1b886f127f21c14ab68c7d0c8e121c8408c91302a552c0b582f12d250e5e1dc8321864618c41cb8323090e0864318817b05c20dc413881e9029646cc7ec8f9706421f8c3dc9515039a17947998ff307be3fda33ec39502d21bf45714631890e05a400286f10c6219f46c7836107264a3c9be882305e21b3a33ec48711be18c433e97ed0d9119f60ed81d90cf91b265a88d0b19e228241b081b9192119f636789788c6300143188d088c6f15944a04631890e237c0a5863125ce2d42318c0051b9a18dc4c581972fda628a2dbc6572dc244b22c8d22f2db915b61c897ee8ad713cc2ab82bc8aa7195c06184c327e11546a15808e8a9720342454523830a31f228cc6db2c8913c63649386890f1dbc0028d090ede121a252d5730b65127e0c29292890f342c55d84871922153c2d98843243648f432b87350ad606a45a8448b8aae4cccb8a448786ce2d441b08367090b523c6784483800a26aa225cb3906c22d3a1dcc36119e104861dc84f10241112626584c51b650ebeb6e84b928b10ea600288528707) (q (ReplayFast.packedGroup 6 0xdcc2e0955903a10cae2b285cb0dde125a192d4cd0246049c01a9761064a0cac6eb838710420e568e5858c870f00d419a83b32e350cd61b9945531610cae9ef847723960f743e59793314a3cea192d70b2b8645d48c9872d0b1a110417886f3308d0bc62ed91310bda0dcc0e8425b8de64c9a0ffc54702d2052c0a080cd123e00d42b295710b5a605446381990ee627d410781db0b8e173c0ea81d90baa17641ee95590a1a1df4342915d1086548c25481d1038615dc2c484a3077e11d4880847283a3048c10e8c428397215c09041af830a53ca090c0070242338409092490f261bfc090c76f0ee6072c0d7812103fe481c421921b311e32746768185070e0d74b44833503a2054a0ffc1af0302284a0d7c1ff03960e1c09092071086486c0c0833504b61dfc439988f2e921adc96d81af030a24fc64a81d119c9096e12d8335030a248c0dc8c8b199e07461ae855709e60e1c0cf85ab02ea1bd418986f90ad647040e8425b866a054a0ffc1cb070e04849038843247a486c0c0833503fe28843bf887325ea1cd435b92db035e195452a41ff839604840ff887325b60cd40c083870efe1adc0d79207108648f41928a0c83ff060419a8a0283a34e7c3c841cb824207fca1381d1066a096c6b08db1071605d43bf88730ace1adc96d81cb1b45096e090942719fa0e340ff812110e64b6c3bf86b7240e210c91e8325284e0cd42ab8cdf19ea05d443c97ba83ff0cd4667838b066a07fc96d8cdb066a048466781752f760aec9038843247a486c42087e503020bc45e4825b0f1a334212dc1752f76155c3e441ffa5ce33420e8c121240e210c91e8181066a280ca138a3d1476288c3bf8873064a0e2c0ba86b725b628dc0e5d7bb0aae21e20e3c4f31a1d04863b78773158e071c0e5949102424b6a0d7c5570b2a06bc01094a882435134421923d0ace06e45648121070e060419a920f0d6e2a7c1ae9689157e06be2ab84f3033e16547d388f5295205bc292843a82431dbc09041ab8ad60c4a090cab90ee606bc0cb81cb20e204845688ad513421402090c1c7039606bc1c581750dea5eec18982bb032e41c42ab8335228651340908843160a2be491e8595302649a2090c71903fe16ac4d383e1032e155ca26884110861f9490d923d065606ac04f8ac703a216740908f7d241e194c328825b0d6e1aec3e7870b10a2186c37586790c11072e0c089b4835f071c96d854725ce2b9ca16877315c906060d787790a1e0cd40c08c53000e1bc40e59207284e2104421881f243648f46aa819f0ed24a3c6b686750efe21cc0d492f50d6e35a42b4873509e619546b2859525164b446b195671acd06be92481ae8397143c37f41af83021bf41ca833518a605d428780070ed20dbc0e59207284e210c6c8921b247a4bd40d481af2db61cd40c780b91922193c3ca41cb83021da41ca81750ef2143c19a800715e22b64389923115da155c3cc80f5039644ecbdd857712651e662d5817503021bf428780070ef21da4578871324622bb42ab84f3032e2bac2568ae91342251a3bcc33510ba143e3b78180895b225c28793c4838f0cd455a4181838e060441c41c7a49206043c98007157606063b98335095a1de40cf83872492250c95581c702b605cc0739207108a4a6c421923d1082153c3cc95070302018c67780fd0f6a35f44b38c5d0f8632f4a2081eb19691e6669d87b51a6d1de625683350ef21e943cc44ad895a1e6c3d347ababba084427983d68f4f0cd42568ab70f4b16ac1c581750dea5f0c93198a929265eec2c28963075a5c9c09f81eb00fe478c3ced60104a912b63ce819f070e250c0e380e715922b0433d84b909591e761b996548f330e2c924837307691e560e5876701da206a38ec6d50e3a1c7c3be8c7d03e230ba19ac7951f920cd441c4795866a1bfc3c9c007284e33c23c7c18525b10ca690d87e7247a0ca23c6c19728a21c4c39a88ab06551e1e257983e809b042c026456d915215b23c1c0cd13391df606690908ecb0ef4a514759820e24123a9c0cd10b110ce06684328e97015c4b6406182ee0182395c56113f91c968448a0a8e2f4b6c40e4715829661ea388c0cd25a91b26066926a8d8703347334301819a0c021b9c0cd06e50dd6066837486db03341b6436f819a0dba343c71d0d0d1ae6066874a8d4b0334493467d819a1f32326c0cd1c8908360ec820c86c30d8438a45258b4e149231cc919029d18de29986388c63170432646058de649c22f4c2e1233517962bb97548baf03347a1459f819a1e0a2b6d73b0bd114360668716894b05b462a4499ae76167a24bc4f90e49062e01a818a890f03348d044858e5641b2225d8432a650f5e3798496840f16ac10343d3800a3ef21dcc5d7195d0ebe29b8498875b0e2c83e439785c23fc21b5c1ff07a50da63468c7d0e150d8e3f7878c86531c3c06681971efa0ca4327825726010cd61c68307819a0ed2178d207108648f40c181b90f8628f2066c00505e203341b489bc854b0df415242f185e21da406642f1819a0da41b5839717fa537c003836312220eb41dc8a8705e20e747df42f1819a0bc42ab94fb09e60dac1b181750dea1ae428c83af15c61cf420b87650622252c0ca9877060e10f419a43af819a165c27986f529f6155c1d78519082e18121dcc7f924fe5a621d7c0cd0b321bd4ac484f30aae) (ReplayFast.packedGroup 6 0x5f940d6c557093903ae1bf86db2516069465c844319e615342d784c927fa2104422880d01d6122c37a8cde81d749442a6870f0322167429085170a3e0f8c1f29365102a1d4404e80eb0c6a0d8a0d2c18306fe155c03e81a513ca304c47981ad26e630242a685af0992210c422923d101a483c35b9715078211245fa41ad81b20dfc2ca807d14fe481c421923d0e1e50a47be85690c9e4f2cb2e8c0c834b0dfc7d3855709e601f40d2814b029206b44f888fd18064dcc37a816d2b020f345e141ad80fa06b45ee90cf13bd06b61bf8595032e155c03e85ad07c227a44f1854d0b5e132442188452f5e486c91e880d0c9e06b493480b90d6e5bbc1e0844887c3155c1f0854d0b5e13244218845247a203493486b72e2a0f045ee84498dea4c549fb43e18292052c7d3855709e62fe437a816d2b022ef41e6c1fb07633aec281986d1795069603e8bed06fe01f44d081a485fb0f2c945872b09be0b7e36383cc834b3a7c2a6854f1505060e1bf8fa70b2a0dcc0d2818303220bf46d8897d12fe28f465f865705be50a457388f7106a3fb4b87946c85fb0dfc0d2818306e6155c03e85ad0762280422482fd16760e5cac08cba87630dfc0d2818306e611241d8844d13420f82226c59511ee05242ab84fb134a297c4d78d5313ea20d41cb946d300a050c62243e1adba221493f85af1a290ec61bf83e113420ec21f0c44d07c22c1426490e2889b5b74a1388852ce62bd2224c14b0db650ac94582dda2a62bd20c1c07d182a31044f9890117b25b740c18885151e49fc9b985af185506960d28cb9191e0b741bf4431a8522b6a16eccb900fa50ac55c82dd19e64a2c8f381c506ee1bb49d842dd997216bc421923d0f8633f20d2c37f00fa06944f28c1311e62f343e1888524fe481c2d78a7f26e630220d2c07d178e01f45f6843117b606941b9837f02860b7435b9269110a49fc4ef8bdd0b5e028216ec59511ee515c16e85d1104a09a480f41a580fa06940c18a7a88630dfc0a586db251610c465c942b157110c603e84310f5249e46098bcd14fe302438786570a9e309a218c07d109a11421bfc773062b4b6caae92db062a52440ac4315862a0dfa1c0d2510cf652249e5875108620e0437586e90fd9110665c8d8887c332e46f243bb99722b2a1bfc37f00fa2f6c90581d086ff4b6c03e92e717bd0d9e2cc969e864316bc61442c9819a0b220e8c07d17b906a61bb930b1571069603e94271519056603e8bec8243433c615411da19e345207ec56513ea5604b9d97b30dea006c00680230276032c1eb821281bf01f45ef40a1a19e2f8a03ec0a10332001c03e87691a1901f60cc85ad024201f406f80bd8ffa1dda050c0bd01fa1104050812127d6131405f83211085028605080bd0882066400397331a0503f605e812103521d3c0cc800703a2052448481431272067c1b340bd87765d2407e8199017903f61dd80a10352110c184844101fa45342a384cf023903f60cc800703521d3c6708199000e4b5c073837e81431d3c0d480a101fa05640d28007033211242da8843024206640038d0303a202fc190c6d307c10696279874f086a558c0e8415982b206640038d010332001c68393e31a05064e2e685d30d0a46d20acc007033202840d4844102b2110c1848321023a4b5c670411d8b6621343cb819901ce04748af896a823b001c08e8c9082b316b49d640fd81420664083800702b216b4275874f0332001c34488af200102860d481990242001c0c981a90e9e04840cc80072d9e02844c4898129ea5efc62f81a5108102861dd8121029203f40d4819f02860cac05044418e9e07421ddc74f07750f862ac9853078211321ddc1990242001c0d48193035204840cc97bf01ce001c1bf436794120cae0b4931e8327064c50441a9800e066403e8cf082b35bb4b7940a18332028203ec07d032e056437883670ed23b240cc8197024205a40038a4725ce628c4d091c7148212b4521415980fa065c0cc800703a2056419583bb2e660f840d4415983a204842b2819702d216ac37a836702b210ee27986d329f6105c38543e1a436210c51293eb1ac90eee0cb815883b7076c0ea8300871b1c0c9874387a96a0a9a0acc1a902b2628a1b3c1990657001cb78984c83a3066425d407d83a21da40cc8121000e257c0e8812106460664003832b066a15949e4807d070e0e641b3438780460eeca7d8156866b05a492e85ab094a494c24c432b9f9e2584bf641d18332001c49c812102d206642d687772e0e60542b281d1094e0c8cbf6819906de04840b48007118e4f24aaf97850336070c07a81232d9e5d6c9dd833483331dbc1c6812103324cb40c78ec8864b002400a863885e31a3c85e41ffa1ba08f485641d18b563a6c4cf95dc83975d743e28041298906663b981210396066444d889d30e5066609081cb03a206640a581ff25b5074609082e102d242342d581210aca072c0b498150f5627d4404925d123e00d40e8814310ea597c2e385cf2ab208744834199923e05a417881c30336255c0cc42f18b5605a42b289f5123e00d4bb094a5101249740e8892310e9074648f8123024e03d4404816924ba231cc0a80350aca55c42d585ad299a055c65e976b06560c942cd81d108ee0f743e597930b820874bac83b3188507462b2970b2b8645d40e886f330ae1c2a0e8d13105e2)))) (q (q (ReplayFast.packedGroup 6 0x160c2be946525c100663b98018872f1f1402095b106090e064e4807d14590d86268886e86a7171c0ea81d90baa19ac14f40198eea0d4c00c836086a722cc1a9436189322d721a9c01919d90d3e12683d72b350bee5b583151a9d096e42a826e840744648b040198eea00620e9c7cb08e60a649ef41a9b17206a41a7417da2ce46f4012835305aa1e4203bc0773181007e8de916904be315a00cc17d003e00643b784410242074c67d401f9166007a0e9c71304065fac93c401f82fa007c0908cea803f33ac1ae817d00320dfc279801f008e07a40a586db1c860ed41a08343068a114414e91d72ff656fca20959b0c524dea00fc17d0032096c03e876f003e074c0ea836119de0dfc1d1870f168a0bea1b0c07d142a1c3c5a289e283a701f41bf876f03a618a45a3959b034a29ec37991e10d6e1dfa0e9c07d19de1c3c0e98b4513c62f8cba4854d109e132c90792b9108a1adc373851f0a962fea12dc17d06fe01f43b7835d00320e8c1bb9689003e096c502880f05f701f4ba4944d17ca210c17d923d2fca4a2a12dc76f04b50bee38785951f4e155c279807d06462f6c5f188e911ca153442782fb1082210c35b86bf24365c2454d838125a22f9a12dc07d142a203c5f742038e26065c0f480cd2b920a7c05c825729da514435b879f06021f94ae541c982760c020becb5b138a2d343b7820304b605d41c586f500324634bdd885714ca44a4421915d0392479c5329129108a4a6c40686f523c22d4c9bd80691e9239e40be41c994ca153c5a781c92b524f1496d86b70c1e2d5212dc9c516b62c2c5af8bff169d080e4598b4c83cb44b4421915d03932d2c0f28a648333158412d40ff81fe277208fc76f16bd03feb0c951925ad006624b801911662c8c3ba843080331dd407f876f092e00641c581990915006607f801902421dbc21983e11f7900661cb80ff092e047c5f683851a560d8400c837e823f0e5c24b80ff06ba047c905849319b206945ed411f84062b1207fc775094a128c3b78497093a27141c581750dea0c4c0e492630b12480c5ad80670a9e16cc426879700b2546407383bd233e03fc08f83ed28c51296459849689470e5c53244978eea0e5c6758b4d00fa2f740d28cec891710cc1da4397872e1dd424588570ede22cc24b8121190a2f04643920918d9125e5998b27166e5074583448b988e0e5e3ba8397092e1dbc459812100b60f842454397892e1dbc42b839706ba12768db8b5a872f2d6c24b876f10ae22cc1de83970917011c7179329006a1bd40b68565057a252c04985e105ea08721cbc48b161650741cb8b6c89330484695449799da2d3424b835d02421dbc219449799d62d341bf814b0ede0ed40cc8377092e2ac42f48bf0892f17a469d438d871a5fa2245c39716c11146ae78300889b3fa4224c6a11fd51106090805a8863048462843e580fa016a1f1c5890aee11d414c847287c30ad450843cd897e28421dec2b513890eee42f89da874f1184c494363b1765c6a1b0cac730ce336a196ce1b1c050c1e25c84cf13a5080e4598120803f007c82341a583220694a148ab6834b0dfc09081a506ba080c35b870527de4d643d48843110e16d439b82df8d361a7c85742038dea155c1c2835d035a1c2c2ba8595294e080c130804100765f5c15341ab8dea06aa0d2c37f0296069216ed6892b6907d68398129077a424a0d2c1a509fd07ce3818611042e017402f89a680330b0c18581f3003257a20f9c6c904c2097c16183a703e60c040a681450dc63c120f9c6c904be1b0c066968903e607d443f8360835311ccaa38474834b04841bf8183870a0b0c18586c309e61b6c28c89a9060104863b780de81d7130c9f4934481bf048467e812101d6037c03e8bdf05ba07446ac40df834a060c075812101be06a416ec32d1b4506a60c886f506fe155c075870f196e0ddc67a82dd05be12fc0d442df8dea05b4189855705be27d4ac0893a85bb05b41bf84f3219e4c6470097491471069609080df03220d8c075812101be06440d281d1898606a62da8afd10850696a148adc83070dfc09080df029606a41834121830632e40908d2e83070564090c0eb0242060c0cb90711972346a0c1c0eb0242060c65c93ed1af5060e65c942703064fb452a90cf22a6376a0c1d3ed15f104860758121032e41c403e8be4824303ac0e8942703061bd41bf855700fa04842a693c517c9048603e81a5024227ca0d2c16d06fe13cc03e8be3219e4c644f58e0113d9060e03e93ed150903ae0c1880f01d5060e03e8bdf309e03ae3b780eb19fe01f41bf818301d6069416e814b1f4e0f3452f89af26e60eec22043cd86fe052c7d389a1079a0eec8a98a4e879b268474f854d1ae90eee1bf82df06ee071216ec595182a31044f9890101b24dcc615854d0b5e1324bd78843108a193c91e880d2cba49a461b86b707c65c5424583c126aa4f320d2c0eb034a064416e8363a8522b9a16ecd2f06fe2684a1382dc834b01f427340eb8306069465c80eb19fa32e40c8870f196e0ddc50385fb06fe052c7d382df0fd6355a16fc5570dea05b4ac086ed0276479c7c688be81d7069465c8cfd034a32e40c8818301d60b7ca1489b885bf0dfc47a8cb90322165406c836308620f2c945872b09be5b1c16f4363832216bc421923d06c650a41dd436383221c3c65b837706fe) (q (ReplayFast.packedGroup 6 0x125e00887730ce1124e52b8493097212f4529449394ae29442678de688fb153c18c944a88a3110400388ca8883110449c444b83b20754aea946d06510a7e14f901f06511106008832903b20754b5985d50b8e00443b9866c886325ac194440b8b7e3522202c6430c6110062ba949a87c306140ec9430878721745a5432583ae0ec41074017802e0c921d8c011010e0c941d883c328810f268f395df0d661d321e1d5a72e210c960c2801306490ec6129971304950eb6008899906510a8ec1582a306510e2e1499346870b01247f68fb30fbe3ef21bec437232611ca1b1cbdf19fe0df4678435da5924c121a9c7210da653ec3a691e3281d0cb60b692ec8653326c59c8007192205346464321a71a473a0ddc1bb03950c5620584190a850bf632c82f19b82001c5d042c5800e2e7a15dc5970db90a3e0ec945284af034421c954c844f2eec0038b0683eb0a3ca1241e594c6312a0edc1d3217242fc34890c083a7074c34d86952185074e17890ba8397445c34c869f223906ee34b86a1223506e610495d082b30b9c7c9414d8ee6053409081b8829b1dcc0138b5d004e49240a68ac7240e210c90d93ef17d905360ac816d302a0e141da801124165a8c0b68027193a1bd437698a7067613cc1c283b50cee2244008814d2a7a18042e241598ee605640dcc02716b905663b98011004e32740ac81910f62284a0d6c1ad16d90696ae385ed2ab1009e0d2872f004e0c5496d81b90b222d3a0dcc72f0372215c01392db062a00449c081e483731cbc0138315002206e459c41a5804e1cbc18a81a483731dbc39780270372482c18a91b68373009c96d872f062a44b4421923d2e2e2d2a0d6c70f0b6d069ea7591f7203d060ea9f901e829b19dcb59411da6864452061c13b1d8902862a7854d14d9009e050802701860e2c42b92610359030e27980a102ea16ac2ab838b0dea0c4c8e097bb2fb6617401386d70d8e176c92491fd24c502863b78011029a0284061811d032250a454f411d804e1dbc0a680c3032202843978121070a195c2a994290376592c7be86b70c1e2be2061c0a1004e1dbc0a6872f02420e143b780110306030c35b85bd2c9502863b7814d0142004408e81a70d6e06e4b4381ca837307449f78c9524364a2c4219740834f047400881a7193d04760dc865703763df49f7921b108616bc08e8a1481431dbc0a68011178e1dbc0dc8657014216bc421923d1efa2fba050c0a113bd072e008944d0b5e28048678cc0834f06ec907418397b229e43bf81d10d6e183c5e740c38cae1cbc09083850ede06b42ca81831862154c06184c3089d060e3e1888524fe481c0e88a84829b060c0d286570aae1bd42798b5f02da3df4442927f0b5e2d4c8679319029906960088b388307004459c865716be3df4442927f240e29920a6c3070b6903de7d38934804f155c37a84f30db6076c0c185ab071605d4c2e97bb0626150c162805f0356009c0a680f683071cbc0c181ca827f41d4853821b044a089c8268f0f2ece43ca008c7730021007e3a083008033068c12f988a802300443b7801f08660694008c1d3034e007c1ae80cd003216ac1c583ad02ea498cbe197db2926480c4b180112f76161409f9727293e1bd48f081eb0f39079e06c859505f9074e00f835d03971dbc09091b6834f069c3b7801f000a10cc5bd41a7803e0d740908b4c834b079c00f41938b2a0c1200fd655003d047e8ae921b034e56148ac40e9895e1e1c33d88630d45037e196821c81630f2c39540478db65c5200fc76f076a011c00f83770eea127406f8d2b016233ec9048bea81632c0c42f8c3e808f0ed41c28775008e33aa011c00d004604ec065404787c20ed41c2801f06ee011c563930b1805011e0d28bdc803f011c0a1814b09e613ec00f8565003227d43b78775076a09c41d086f52e7605b49fb90cf2b0207d4bad812f0162110c2ca8fa709aa072c34483b1074e5c548f3894b08fa3b041e48e6a816313942d3894b2f821af4aff404780321dbc00f80b101be1dd402d81470282011c96d8565076a0ddc1d086f52e764fdc92990cf1a5a34ac03180e91a22152408f880b111a4d7468c851f07861304200411fa2ba0ca4a2d8d9e81d327d401281f502da630c023843901d251cc09386bd03a615c44a540e98f42135438788610eaa22341948cfa81631dd45ad8193003e047c0748b5d0032051c0a0804725b615944fa83b506ee1dbc3ba83a131861bd4b9d816d27ee494c867806303ea009412b84a90f4251cc9f086bd129602c41df857127bd095e023925302da5cec37a85653186151c4fa952328c2210442188450a3e1f948ae880d2b8a1adc385861b089610141888b81162a0bd412b4193803e00641da876f01fa0e8200fc76f0862052c1f0805b0292050c0a584fb00320ed41c2856513ea0ddc3b782bb06a6007c0c990470952039c2208aab08a222da15dc0d90bf6575415d80e7088211441b184a909aa2aac61a97a106410d8eaea819302660094043825f06c511463878b4517b911060e28bee803f05240a1814b004a424c12f829d2e360a8c0f695bf2b72448c00f44318eea0ed41c283e1062a33aa15dc0d9057604aa1f0c3b5070a2d320b8c4f902e20b144a542bb81b2411c95791bd04be5bda12bc1c90602424c15d829d04ae57321e6c75907990f5e3118252877b) (ReplayFast.packedGroup 6 0x11443b9804d002e39cc6fe8329035a13ccb8a80f7106a05240a184912a960f8447c41ad8ee600441b9804d04323ec40668329035a077c10a88b1055240c210ad54b066e40c449b899681fb1dcc10c80111f621274066832d0c221c1407b80fc830700440c18328840b053c0a9804330a507ce0029534839b1d1c00441778a7e14bc98d40e195260c5c18d8acc81bf30640038b16813f5b3c6dc84b51b8d01b637893f88013033400481530aca0134002806d030a033400481533102027c0268375052e0a441b78451000a0854629870b0d6e1ae42fa970b2e6256e4367844301be1d9cb139213237a00d412a8e87043a0384598922d1665037e1b780cd000a0ddc1c8834f01be03840e78b311652496c59940e1800a001c0708c788013013400280090b521dda004c1f3013e0134002800900db1bc43bb4009830a155c279804d06ea0a5c148829b06de033422880050e161b1c28585090eee0814629913100120ddc19983910ec60e4c2c692d101be115421c806d04aa0934a7c83d080db13cc06695dd0c320fa41f8810500da07340a180950256313c4fc406d806a052409687af189e0eec4da4009819a314c27987670c2a184c340824d0a8604dc03691230d9e589c0d181cd001205240bc406d826e03344ee911302ee45f40a78105006a04ac6278fbb1dc65e045f9806c83e706142ab84f3013e01341ba8297053609c41b780cd08a200143bb85a918a61bc438586c70a161424102913103e60e44244822f0c2a18143408339059e087412689dd02da05dc2c6917d029e1154082803502660fdc4fd8bf3113108be18582092f9908162d495a10666319a0f9c4f301be56fc65981f281bf086406f41f389e607cc0e68015026e050ca52824d152507ce0a493b3152507360c28451029e00941f8830c813f061404f860b0c76073422885ed2372176a0e6c185013e182c06684510bda18ec2ed94ff009a0dbc8b3951b09ea0dd414b87051362495419c813b0e1246b4b8a988102ae00d40e641cf96e20c5c59241cdaa3646b430585ed01925104968862b08ca222a09fd6f1275a291204fc705013e01341b780050eee1ca437b9255065e1d9a04fc185009a0dd414b829106de03342288005050e448c04f84432262184430687052062128c3bb85a918a61b3c3b383330e1246b431194652e2a2484a7c813f06d64114117823b1ddd04fe59180e1800e0c24aae8bba813f17b40268005013e1ddc378959e813f17b4335862d019a0a1c891804d06de0c8c1ba829705220a6c1388005066608542d484872062128c8c9859b0a0e038409f837d05c60ba4117908721ae073404f825c827f13ec09f903b20363cf481a903d0bce00bc12c87cf0d321dec40081f3206e0f1c80783f50446081470c84ed1de6049c7bc413f85ca3d1c811905f013e39fc3e7877b03e6181c80c40e181c240748268f3f208640cc825809f0d5a0edc2f38e7f0fa6073c0f9901081c340c423f813f05ce038486690c9013e39fc3e787bb03e6073410d9044827f033484590f721da027c73f87cf0f7607cc09f81cc8947122c72d8ea705ce3a4a245c48b1cae39b2245c2e305d23a5a243c0cd0d72134cb854287809a0dbc00296190eed08560028777009b004402692850c82085497b8011050d0bee2b2870a850f17141944203a926492416d86ce809b4bdc0268005040605345ad42038022571cacd82fb188d01363b78011009a08540138329019a080c14342fb8432084410e42038b2a155c08e85c4809b08540088027019a43bc320936d0cda1dbc7d38373066e0a1c0d6903102a6159438593cd006a4b6c008832905520abc10189d7009a2cd2101c0cd000a1b04b8b8885106661143fd8b3304062e6a0d6d2db050e004419480cd000a0bec0d68b6888ff0df47af82e71ea90df617182e91eb10856aa3801106fa19b494280cd28be009c1d995c706e63e9ca61988102a661ac09b9575302a085410e8c4686fb00441b980cd28be11fc35281850c7a009c238846f08d20044066845106fa449c0d0803b0c72531a23fc0112a7a0ca2143c37f0865038617482e72109009e0138011000a0ca40708849029a128a070c02700220ca4066849d01c201041af94d1009107463178fba81c3532438a917c812303348304027892e009c7ef404d8022477cc02402780221274ab7801106521dcc1b98027092e402c1728fd3009a0cdcc0b404d893a00447d880cd01c2623481c92912d0612dc1924027892e00440668773194e3f1c24b8027009a0044066877321c9013600880910939009e0088329092e009cc0b8497004e013400880cd0ee6329c79b404d819a1a8430d801106520abc24b849d004e1dcc653800513063ffc411804d143a287c50d81d10ede2882026cf75019a00140958487265e022c7d684e508fe0132013c3b30ee60334245876f19b600441948773019a12748d490b7283217cc05c8ca7268607740138d4b1efa2214441927f0faa16bc1438d45055e4cdc0458a1a804f06140088773019a1274a0c85c3007a329c22884c306e660ecc4694cb004e46f416d83590aea1c3439a888524fe52eca918545023a4b6a245c0cd000a0ecc3b7848b16d1127624b80110652127436296b28947196432b8d78893b125c1d6449984ee3952042d031126e42540428f5f05ce3cfa249c4931fa1))) (q (ReplayFast.packedGroup 6 0x1242050c4ad0cd1004e0ea85ab0f9613cc43685950eee1b4c4f081850026006c21c819d2ac60cac2c6870d0e76095c1b884a903b6081434481e90522268c10781cb057208a44908181014216c448a8b4316bd08a6783906b0452311a15ccc5f000e2d7c532831d0571072e1cc8689039642748528ae118bd072e1cc892103022454874869321cd06163e5886d13c21ddc2ff81d50b560c940e5818508a6171427f8c6105220bd41e386870e22069432e83f10d71114e4f086d30b2a12b406c845310e21c443e241858da627842ca85ff03aa11840ed84530f8a03343888519030a1c2a229c01503d26104a5441db89e6114cab1846113c207542d585c509fe1c4414883c68397075419287cb10da1ddc27985ff0b561e3c03285c503f6066c09d84ad0c021a1c2e486b90a46505c35d84530377076c0dd869d03951aee43687770da610c406c84ad0b565fd439e826f054517262e4843704b91ae61a789a68d67186401246ad8b8a11ca33fc07d1a110d5e2d5913d03aa01941ab804508e919ee2ab8c668cf308a483146718d92097c13245198dde1bcc10880fd0e990a467d386db0aae13cc0ba8519030a5194148427184e257da048c27101210ca613891be8033006419442bb85760ca2336d3d706510a3e147832883cf079c194411d84e204720d3c271034d05f60be83288cd345ec19443e387c60ca2333d4730651034e0698328870f0e1c19443a7874e0ca216ec2dd065100460088328877f0efc194466584e2285a330c2711469197e13895388cb309c4412465384e21c52328c271271518e61388806836b06d419443a187420ca22a0c54106510836106832887130e241944637ac160ca21bfc37f065118d61388930830f09c40c3462f8e460ca2316c2712d85187e1389038803b09c400e461584e21c92309c2712a21183e13895e68c1b09c4a63460984e250ca303c27112c91816138867e8c035a9419445fb8dc20ca22f4c2711de9179e138917e8bb709c494245d984e23ca22ebc2712e85174e13893be8b9f09c484045cd84e2187a2e2c271268516f69ed83288b6f09c4a0c459d84e25d5a2cdc27128051646bb883288ad709c4a0f456984e2519a2a9c27126d9153eb1f83288a9709c4adb454984e2578a2a2c271109509a613483288a4b09c4a68452184e2547228fc2712a75145e13888228a1f09c49dd450d84e255ba283c27123f11406138920089ff09c48c040fd81fa0ca227dc6610651139e32f832889a709c4892429985320ca20f5c1eb065107f613881fc852b0a54194436586ca0ca2145c28b06510a4e149832881b7036c194428d851a0ca2144c28906510986130832884c7098c19441e983d20ca20fcc27103f107de13881f684cf09c413340e384e2038a136c27104d90a9e153832885430a8419444c58cce0ca225fc665065107b60f68328853b0a7419444bb84e219b21b9c27106e50dd6138837486db09c41b640cf819e0ca206ac0d50651097e12f8328896f5b9419444ad8cd20ca206cc0d90651129e29184a5869e1c2a24ece2b1d1209cc72f44918b261d32247c2e51f4512260088329090f3fb47ca82811f7910fe9ca91ee8857191c01243bd8dea09941894185830a0ef2147c185051d079e0c281e682fb06140be432b830a0caa069c18501a50d9e0c2836687a30614a5c42dd830a0b721e3c1850e390da60c2836886e306141b843bf830a23ba065c18501950eee0c28972876f06144b743b1830a0f420dac185036909f60c2827c82ff06140bf43a1830a5ae207cc18501f108360c2820c87130614898437f830a2a421bec1850c6d0aae0c282aa86af0614554434f830a4a62199c185293d0cb60c29640864b06149af431b830a5fb218bc185091d0c360c294bc86170614bc242f9830a5e1a14dc1852e110a5e0c292b4852306142eb4287830a3a82135c1852ba509a60c2909284cb061443f425d830a4e4a12cc185237908fe0c2842a842b0614a084211830a4b820ffc18524d907c60c286d083bf061496141ad830a45a20d2c185227103f60c29134804b06142ed4017802e004419480250ea60ed407e876f30820e8207ec017010e4ca2012c185002e021c8a281670aca01dc99493cd2ee600441d882f9288203340f891bd004a0bd4ab7970906d209941ab4017802e03f40a697f081fb005c62340fb8a4e14d40c640f782ce471200bc0f704320044b51814703f217cc07e88030112052c2fc85c1002e0ed41bb83290eea03ec0d284a9025224b4151826904d60e243b9856512aa14f43738827055206b468888610c3a43020d6d2db06fe151ca91884124a22d7c3ab95a528ed06960c280170432004407b96a3028e07e43ba85f301fa200c0448071230217e40ea856502822554957853d1c1e06b41df81a4835b06143d140fb8ec603ea0d2c1ff20f503f607b821900225a8c0a381f90be616fc00b8f0d047d03de00b8011065203dc14f94eb015209ac2e085c90152076410c856513ea084c10e862b2ab24b1421f817723f103de10c80110ee6571c07b821d305e084207bc1850ce2571c94281a50bda18ac2b285d5031a137cbce918f02ce58bc0124017876608640088fb101ee3a4410e8773019a127400b8325030a1594008837308a205b4bbf86f5314e22441e840f7830a1c143b7821900223ec407e80cd093a) (q (ReplayFast.packedGroup 6 0x37423880a7224e099e39d863481cb15ac1a3856b0b36039413343ff87fe2d8a1e1c64106f9078e1e181e3029a333a14dc451053506e622881b8877b5f6c1de447f88a21292101c3930405008e00d8022822f045c5a84467aeda0a7222ed4e9053d114e25588308013002411442ab83b20aaa215c66100210246048828880330d9400c43bfaa960a821bec9ff00210a76a36829c836b13cc0da43218432140a0dbc1b704510b2e1658590854f12fc1df42818a720df208cd4eb054d003e005800f001a0c82089ce5f1d6e0a04744410f809e0f82085c10b021e3c6c08c8f6e821f044ca8b410d9dae3f0c7b9810f1dd104260848ee90856043476d4117800e2a245af41098212045a05dcfbd01763cc221cc4ad08ed10ae215984b1dd110b62b5858c8857612c55342b9833e0db2155c60b085502c605882b9065a0aaa207c6f505f50ec61d8860e87e31da41f243d78ad611e20edc33d03b50d462eb812c84e73e4417482e31fa9094617182e90916515c128803b20620a0413990d9210e0e2c1a891f3067e475a1d8c5970c3d094617182e904a2426219dc33b05d20b8c74c433b9cde0b9472c42f79d520b9c72e425184fe11fa029c01107e203340cc856502da5d7437a822905224fdc02980352ec208bc15e4053865e1bd40b68291002206642b293f72eba0bdc1eb8053042606660e680cd08a2001400882510aca01dc0cc874306de0cbc19b833b0d621bd40b693f7059e0c4caba842d010614243bb8065048616a489382a084a30dc4008874316a200144de86b715761dfc2a8422f9c4a38dc1718e3283331c140e6801103320a240f5822f0aca01dc4c1801104a20ec41f8c74306dd0ec6002801106ca1dda128c4510ed20dbc3b182592c4d08be066800502a64e14369836f0eee589c3b1898283331c140668451000a004421c83f122fa4e5427986c70aae1b4c36b850906de1ddc2d4819904aa09349d98333270a04dc11794a483330334228801108720fc4369836f000a1c143bb85a90e0208a436b86c7272a07341d8819904a2586410a84e9092509462ab84f304520014a3589a7294a09449bd840f238e124a117c5a907225864117817e8333142c28485570d8e13cc9ca917d08a25bbc2f282ab03325e04a35803504c90ec62ab80cd22fa114401d911f049a053c9c28137076110e61148705019a114400280110aca01dc2298f01027e3f4427684eb0872169c21a86a501a6119c09c858d18a61cfc3bb4453a2c202340b391c5292d10e622186b7039a00140088cc72dde14244de922d186510b62bc85310a6a062c8a243f1819a054a1ebc16d06261b3428181e4878f390471f4371800e0dc21b1d313060902561fa8094858b127c3b3411b80220dba088c05f29490436089810d1da904260888108822f3c8c08d811682c70d8c70f816303de2fba062c0c5224104fe002813f03de0b1417943a396a20dc60f78b0a86bb2c1c0f78b28839b07341144357a6ea128a0accfe302b23f3211cc239042d0cae2d3962c8653400c7ed82e91f350c76232929e86373ff40938ef082173f0c79a810b1ee50c462c1970506b10b1626784c913d10a9626184b9058a0a92185c005178207bc63c42bf813e001c0c042b98d8e4a2a152c4c3097236fa0fac0cd0b6e17040fa41ef854a07bc19183a30ed20dba152c00716be07bc19183a306de06c41ce848306f208a41ae87e905ca1d0c7fd41ef83de120a148d70d062107be0f782910ed22a2a148c1ef000e2d74035800706ca0ab41528b5e83df0a440f741ab82da1bd41898565244206acc4087d685231cbc1d180050a3907be543806b03de001c5af856d000e08a4a488b5883df00144d58a7d03de08a212bc14300c908a60028229019a3362114c0cd0452334c0a680cd199d08a61d180cd07850426c258f2302123d42107cd8f000e2e1a0fbc5f9097505760ae8b7083b7121430341cb8bf20ca20dfc47708ea17e421b84ba8027004cb2a801303aa0ecc0c2c0412d6106060308ba7096a2e6a030c4c909722e62009c04100c2004c26f85610302061436a81bf09fe022c99c41bf89be061436a81d5037e20ec2fc81f8830b171415f81f68303137c2cc81d50b5612b42fd86010cda095c2ff8581086e0c941a78199082e1a0c0dd406191da1dda009c01303aa16ac2cc94fb00c2060425680d90c0206fc23d8477138216042168589086e10e419281850e9a56c438381f123820f5c1998127239906160ea836507ca076c0c287090616244c4de8b5914ca60e41e1418587ca07540e581fb0b7e061407380f1125a084c4018b37165e2cccc1e8b3083b72dfc5c98b9713362e3a0e5d84102a5060600994fb03aa06040df81f73082054c0dfc599019a1b543a6929d0802270409280d1030b0c940e14181802653ec0ea85f903e619743a0873b0a9607e40dc818108ba10e422a818500ca0ccc078812c830b07542a585f903f219741a781b903020c6c1668523030a12920c0c5990b5606042c6819d033601920dcc52709ee129a0c0c31b29c102861cc96b080c353ec2cc81d5000a13842dc95052d62149c295852f24ba02840c085f90e821cec0fc81850a520d5cab181bf00e601841cc41858bf207e42a5852f24ba14b40ea96b10b12070c07880650ad60b340d288c9311606e41cc41818142138400284010a1a) (ReplayFast.packedGroup 6 0x62c02b8705013207cc002877706ca09e41b280ff02430cdc81340ff86ca08a4002903130fa0ab4141869f07622ca4bb78226814b409c114848f21050266381818b01324fe494783770a7102663b4818b0e061c1402b80850ec6048407f91a3033e03341ba860b043e0c4404c80090d9e0a8409d845104d2034c0529498843f0a3c19b9254843703d48b680c9040504863b180850ed200240c583750e061c1402b85a9019a04844d882ab054206ac8ea97cc8243468c0668c5304521bec0ac91232e0a07940648527043d015e066805721b502de23b952f0a6e0f9ca3d40578242178c14a81cd051203340c58005048a07ac02b8629016e1c1438487030eee1d2439e836504360a1ca558152850f0d94167421b819a4dd4bb385ab02ea0f942a19329019a5d9c228800529561f2c16a982304360b4c47d801309ca10f414342d5800a11dc09983cd2aaa144a167c16d2dd502de09080570bc6062c002877706ca5f7a02bc5e303d60914090829505120334bb3818b010a11441a2860b0ebe1d8c38287090ed218a41b7833900ae0b3cb8282db05aa03241958495091a02dc032816b1d890b6eb8285a908a2085416d8015027a501a167c245059e0c4c0b68ec480af16a422883a100ae0b444ee83bd0a5a0854c4481330201015e09e853f0a6a033422882db00ae0eec21e80c880af14fc228839b00ae01941d18e0f01910e8e09f8fc31fea55547ed83a514110e8606682912e0a150c8cc937d073704b4084836b905e07bc5044345824201b42a8412183160334020976502420dbc2f18289000a18a43bb86cf07460c86003800517c234043f589bc824303340209765048a178c0e682892ece062c22887430e921cf4384870327ce1da43148523064204842d593c92ec24e1420281528643114405180231d890486066845100825d949f385230c520d940e682892ece08a41cd805521aa425c349869f0242086c888412185120734020836507360154190822921aa425c34f80cd2ec20a54002864502421f2cc3c847b0c86169c2728ebc82430d9402a839b028611440c6807718b214ec03297f5015a0e840908a3086430334bb0938502a618c471f864285ef001c002867e845f18a43e5421b88a2001431485232e6a6314272418b8022062c2f1877302360cdc252418b8e0a00442f1821b0451037619d82f6810b08a406685f30bda17bc0c5822f00221dcc1d9811b068a0cdc04295bb0d8a00ec054899501ba005c0a9422f831617c42f785ed0be6170c2df80050e121c0c31386250642001c2b5836b0b2208bc1d88c730fd62eea2c8c5f30bde15e60ac822886d7033408d95df29f6054cc40821301450c862e18229019a00141b5835d0642046caef876920620acc5c98b13172e50745bf432186d60d74114822f09d240c2117c22f065e0cdc0b68313077e1a94190436b8452033400280ff0eee53ec0a9836b066a243481840ff8ed203fc1b7456b819a0f9407f85518ed2046a0acc159091e3e8c1718272845f033411795de86d7577c4588337077d08be19b91d5077d062e2f785f30b86033411491230316086e008822f02b208a20c5c2290bde17cc06685c3224640c42f685bf0e121c0c31386250aa2062c10d856a85ef0bdc74a421b894640c410d90450c6637fcbc8418b845240c42a884a3019a397482491c3208a15ac1b594fd13de10fc0c583f30d261a7c825832b202915ae62d800716491546251848f067609cc0e791c305c6001c526901882c30e6c02a8160886710cc5c94539800a0dc46848b51038a2f82296c45113620a4401285350f0503a6387865501d1123e17482e5091d01b6197806c8a4f53e4bf1451d816645da28acfef1fd61a5c7de4513824227621d8cc79000e2cca13cc721045203347528ea320921d0c3a490f505ce432c19b813b067209e42e683b12986064c8e941db86620cdc0ed448180061f421e4d14907910e060ea81d9053d0dce47380070c71046e1b9811a86bf1c842ce42b18e721cb20d9c1211491053678186792135048628e812103660ac40a69249105e07bc4dd942b13990ac60d9851d000a27241c089e3285626da0d9c1210a3a27dc29381b30562289428e812113ee149c0d982b106be28ba158c07d029a20bc523955d141e0d94329816d0dea19dc3a396b2836714743a7872f0366053415841b393ee2894293870f0a3a01f400889e3032259ec51496850f5a210c44685b30b6a1454289854d03664e3c51384810cea5b54515452793ee14744e6814d13910486293800502420e044f141218242149c28e8cb91391048628e89cb129a1dcc090452793f2053428ec0050e9e10cc4ea4509952e08a2281ca4b019a38ea274c2b316a109d67158e1304ea3a2225ec4c3099e2742247c273206508be1178251091e09ca245c54b0d590f4624584a5068a0a743a08011304a11a481285d90e0a13a48474385a8ae0f421a2c011094a122c14e84ab097a127473083b50c1a162c3ae873b09fe57841a28301070913fe25591930c6a19bc39d91d689d31a5435090b2897b129414e8017007626b43b980110916129414e982508de5c52255c74508e26092252c773009a122eb59801087a30c040f1423fa9260f4411f430789160c1c25e8ba6892713e409c91ac892344cc4c68324850314a4140870a89170c1c4ea4485b042))))) (q (q (q (ReplayFast.packedGroup 6 0xc6445e406d80b61dcc3a1800900da103c5b8406d80aa1d0c004840f02c5015602d804900aa0a241b287730e8e1cf43a48743001208a406687690142245407f905900da0b5c818869d21a903fe3b9876900920d940508398816f0ccc12740a180aa05d402483650ed61d1c004898280db16ac27c819b0729016e0bf800700920d943b980cd00da1da402d812102c20282036c76900920d94003813e80ab01b405b80ff0e860024207804906ca1dcc3b4805482ff03341f840ff8ee601b45a840b78ed201b43b98005086601b402483650ee6001405080ff016e29ac0b0cad919722a0207fc04900da1dcc1b280ff024303341f29427024102865798d93284e2e5a036c04906ca1dcc114800701421da40b0806d02da05fc3ff8a7682ff1dcc02483650ed201b4570877300920d940b68007045205fc3ff8a6882ff1d1c0048719056e25dc958416d800e00141078bb114e61c641bd850882c30584050876900920d943b987470012035406c81ef08a225dc241816d064e05fc1bb96b082db07bc003845102da0ddc1bd96b1162105b6003822902da600c23e8a6882ff001c1148a77174a130c92b416d800e08a4449889524fe4afcbda83ab063229ba050c76902c21d0c004817f081e01241b2800703de1dcc193816d122a02849e8806c814301241b2877308a202820bfc00700920d945a781610e86002420781ef000e2c3c1bd816d00920d943b9845127a201b4050c0d5014105b63b9874300120014207835a82c31dcc00289bd0ed204443a38049054205843b9804906ca05b43a18009019a59140a9416d800e24541778b7d0e3214245334161800e01241b287730e860024207891527a205840364163800e07bc587416180121d0c207804906ca1dcc2288399030a0dc2088c1110ed203fc0248365027f1dcc3a18009081e0156066805b07ca01540e28bf6822303fc02483650ee60014088820f15b201f4090d42b180d044608880050ee6509c68441118ee6001405b8a8115de32e43b48af281ff1dcc5a84049822203fc3a380cd00922664269812082231dcc1b687490e7a03fc0888049027e388c71281da827f03fc0fa8048824303744ff4091866e0242088c0ff04f61dcc3a3836d024203fc13d87471f6e04443b9836d0e7a1d243a182290d4a076c72782e71c65048619b8fb682231dcc1b680ff050a07743a38743036d03fe07f87730e8e1cf43a48743045203348058e491c8e3e7c1738fd30242552c89388b10222141c1b6850523a104863b9833706d9044606688b1060a475207fc7470e921d0c7ef900b019a171411482e51fa6010409d85ba81bb45f432994c8816f29ac03e8aee814b342403e8b508133052412b4085807a17cc0fe4083845e1f12036c513000e06ca02bc139298500360ef876680131c243828057013201b400487470e921cf40068339066e0d9429d821e801b04f40668a5b02da0812004c09900da04f400686290e121c1402b818b010a0dbc1ba800905360cdc19c80830a7614d422883bf014a02dc134807300ba092a05bc229000a02da052c22901b2115c09f832881070cdc09e845102d205d40b983bf288209a406997fc80db026400686290c461c0c384870500ae062c04280cd08a20014041836f2a2600243bb8337065e01b4052937d2332150c27b9705042a463410d949d077d02961b7806d001218a422880a50ae203744d88291042a464206ec57101fe0dbc19b8009019a0efc45891d50b2a037207fc1110a85037611480050496021c05bc13f09da0ca2052c3390c46033405297052fa60bb42a140a5866e11444d885230f061a941df40838132003438187090e0a015c0c58085019a1d1c3a4873d014a0d94041813b24fa081405b9779014e02cc15040b7824218a431180cd02fe01dcbd9854307e6071c1b1408386ca04843148623019a16ac2a1813b2bbe49f4102833501060ebc0e14083810601dc1f94083833a0fbc1dc8083031902960bf828706d9026638280570af10036384870500ae062c11480cd0132046c3a48769001a04dc128950902da029416b816100aa123c13982e320b5003602b87050132048408d87030e12021411480cd016e037400640b781fe015c38280990242046c3b4873d0e92062c0e68085019a058c05b417f8452393c71282e91c6d058e114839d02c6398c74e82e91d7d02deaef85cb0c5617443818709071a10ec20b840d299261e445880b681ff015c3828099024202143848703023603342d5800d801a03fc2f0862a824308a4066835681ff08a406685cb28ca577c251400d840a054c00684f929f610eca1a40a582d25aa204cc7090e0a015c0c58085000a02640f987770e921cf407f951b014a0cbc19c8337019a048427c831103565422090c0a50c161e0c34240a586ca4f9c15580a481ff062c00280990eee0d9439e874903e61c0c384870500ae02140668451045203fc2d582b907ca067c0e782790242128c9f3825128ca150c315817f04fa0f9c20683310c1e0bf4152893c84a305bc0b49508833f4b5c0ba838f2f2a0c4a07fc18b000a02643bb83650e7a1d240f9870500ae08a407f819f051e123c128905f20ba1a4c818428f86ca067c143c3370672087e1df80cd0d4a22c42e694fa833f08a419d8337033e39a41748ece833f067c24c8e52833f0ba413d8e8481ff) (q (ReplayFast.packedGroup 6 0x3aba134c0051ec1095e0028f8284a3001487c424b800a42aa11fc0051fcd08be0028eac845b00143a64229800a440a113c0052211087e00290b28437001478c4215800a4432107c0051fdd081e0028e5e840b001482b4203800a413a100c0051d1107f60028e8a83ef001487d41f5800a38120f9c0051c0d07be002835483cf001478841dd800a42ba0edc0052051074600290ac839f001479841cd800a41420e2c0051f51070e0028f4e837b001478141a5800a3e020ccc0051f09062e0028f2082cb00147d94163800a3b7206ec0051ef502de00281f721de18f431f8e1504ea1632047c65702dd00ee05b8270803f010406e8524801300ec0b281990012007a01dc1650daa0724002829d08a200140c581650306023c23487710e7600ec0b180650c2a0afc812408f8cba198c1a7846f29f611a439d86d50cfa16640478621034a59f401d84f7224e0be20dbc005220905960028165053906ce0b3806482cb001414f800502ca035c0c586630e8211bc730849d09fe04e40884165831616640c1873b02c906ae0028fe882cb00140b2829c833f00140ce8469053d0676002829c8333001480f818a832700147eb418d800a38ea0c5c005095a0a7a0c2c265061d05ce00290b1043205cc78b90e1047a088c8858c4d20f105ce00281732161060e002829e830300444fc417f8a3e0a2a0b9c23b21c105be0028fec81630014058416d800a3d8a0b2c0051cc212743064163800a02a40538e61093a475a08ec0050b2e5fd4294864d023a39820b0c0051fd5056e0028ee482ab00140b24149800a621a0a2c005070904fe00284868233001408c4121800a0a8a08dd1ad2d7d044e2748b228223053c0c98156818b00b406241018b96170c10884b681ff171c2ea866b0701038632084ba81bf157c0c640cd93de0192061c22120d102f605e823130dd02f68518235205d02de2e0865e80570b7c882869d2159005e01e85f9090900460088013800a3ef2008c0b70056551c05b802b015207640088005090e38ec01e94cb0c12005c0098e3d076a0df405e86490c96191c066967d0272115c0618fff20564022066c595028a0d1ca6e40c38d263fba05ec01107860df42698486805702dc008800502ca125c23784691f7a62147ca8fe91fce405c0158ee504921122015c219000a3fa44b4802b07f602f47d4804b040201ba05ec005048a112205bc011000a02dc05dcf3130523ef205bc005002238ec71e80b1017643bc00887450cc902c67f68fbd05063cc2049c2f52d7901269e792fd0f95004e18680128013012417a8008809300242a4801080130044002800900920a7408c80618c821d042a9404980920014244404d800a02ea004c0090ee6004432c800507a219041da834108560b62024d54707a1009e2c5857f0b0a15dc1a585e6801f1c9c2ce4009800a0a7c004834b069a0464054801102263ae401d86510a0e005c4d68595085900260c18005800a01842528049009a009c0088009001e0cf419f80930d4a02a432880172a6e115ca9b833d067e03340a981c708a2260c9958517049a04c4058843e812701341d64061800a0044024804d00c20014008850d019a1714013806d0ca2005c048d71502a501b68be8193299101862868229302e024403040558132156403b4053806e152a002c05500a6030c02a80930a1a01b400281988127015402480b70092046c02a804906ea01b40f6804100a603340a99385017a024c03640bd800a00242ab892e816f0dd414440938aae0a6c1ac40618126018414181d11e5a0b9479c40619fa6402c1728fde80ab0184036800500a6002412a8035033208a4066805502b249f4b228154813f09bc345947880db027c0028053001201b4bae8f9c813f01840298009013e003c02ac1cd019a15e48ea8054813f03340e6822902a63b1409d8093013e02867ee869d1fbd027eb2280e081273f2c18f8fba811f1584385406d86160d7411381ef28562a52030c04906e9016e29884f70d65015619b82a0801f012408d4005801e0014024877731a2046a007c2f7000a01243bb86f100a60334004805b0a5e05d40b78173001e046c1ba815d251e0154378928f0e163f6ca818495185901569ee80cd08a203b407a80c904060a2418d80b703c9003e02d82f7000a01243bb8053001201b40e081bd0a6a056c29786f1019a1144002811b06ea314c94781cd00c2003c07a80550301003e25489d5060e131c266823f05e2003c5cd406186ea07342d5845104520014267808f12f601844d98a0f2452275a030c4a901ea5ac40078060811f001404780f501fd023e18381c7097901b602d81c10a5e0bdc2288009000a2e4c0e684a9098612e42678a0901ea5ac404f800f1b7d016e00280490eee4adc08d405581da046c22880050a6a14fc1928081084e153c1e7820680a7016c02483750012014c02480050eee01b40038383001201b402483750de20154050836b039a08a4a26884324364fbc2b28007011e089c2b39491056a037c184814901263a340808f6e812713cc37885a906c25774049822c814301b40508009075202f447188b481ff114400282bf03ce0a9205ed3230641028641b806d96a207bc585805b8092046c00280bc80ab066417d405380a6103a024c76900aa016c02483650ee608a4036811103de05b45888a611642) (ReplayFast.packedGroup 6 0x8b438f847e801f005c058801f002e0c8400e81a70ee2059400b8033045a003c0aa4033803e005c19086d50ad1005e06885450066005c00f81650e4202cc02985f906da035c02d827519664814337405b8346014c1b685f9006e07e412182ef0c8202d42c6853300b6174c030828081af061c068c017017502ce00b80b28067005c00f816501a1005eaa3801f006600740b280d7001211a40f98503002d035e00e982081a314841cf40ab84d2080c13f824a814f1884108401d803a055400e8149014e532c09f40a7815600740a480a701a21b541d740ab803a0552053c14901ae007406880ab014e0eba055c149003a05940c1850d0b8a08b41368400814f15a409f401d8292029c0688187014e052433180d1003e00cc094801d02ca002480b81f3066613e409c84fe814f052400f803301c60e2c137852128be0db405380ab02ca1cec3a091270a523292137c16506090076137801c829302c4026816504e2052405d427186da1522137c1d503b20022136c129003d05962cc81650e8a02c20b2c74502ca0552115c22b16b9099e26b82f084bb158c178417d852a05f2126c007064e0d742588364847f095411b81e483931c140e440cd823204a40d58183023202a409f80d506120db411f8fc71c8e1a840669004847f0db434d869f1c5e3f14066c7050e061c240e480cc8403093416c41f589660bc20c6cb57000e0ce20a4c18d0cc9003e054800e823b47ac1ad40859206001c1bf40278b0615f4013401f803e02140a4803f08de17dc1ef801d01c60e2c05380ab304a184c108811c82ef109c1784149810a007c0a4945f06da17e401e81d5095607d40ad823f031a13fc2c5862d08d206ac1fd82f102ee0cb4962833c8293021400f9547029107f61b08007174d07d600982af030107ce2bd836d09150216042816f0626007c2808154810b021409f41658152141a042c01302de1a4c13b85f3003e021410781650556191c28687030d1a09c2007c00f06be0d6a072c77106e5007e058801f0175009e2c58266803f0ec41a8801f076207f4232846109be0bc401390ef01ca199413d826f07fa07ca072c1f5045e0ff413c40278762009c0fe82df04020d6c320846505220392100c465073d07f6c1294e301671d141cf402789c21dc4c12401f8762175c09681fd0c82176c39d85ed0cde018422a82ef0e12009c13680b30552079431181b904ba0db400f8290804f17b41778641069e19bc03085db0b320aa40f285230c460da49f38027052e152414841fd8c82176c39d85ed0cde16640fe82010c0d0ec60c080b107ee175c05d43af8b320d7c1164115822a073a1d6c75b06b50eae38d822c87531a740b743138626401a1d0c15b02c20ff411f42cf837a0e840ee40e581ca0b3a1d3c1190bea0e72085c12f021606021d2c11922ea0672095c12b07ee0602110c60304424762188c3110291099629782652f21087e1d2869f0d22087a1d2c1d10d26089a1d1c23b03250e861fe824a860b54f4182873b224d08a60e881dd07f2092a10dc21b04520ff410a40498ce601221cfc19d05220b7c332439d823257040ce407b80f60bc21cdc3e705e10e66287809f04c65d621cac55b05e10e3e25484c1065109ae130825f04d50d8e1b1800716310e1e5618354870b05040a3806480230044706411d802204721c1c011078d0dce008837284570044115438180220ffa179c01105e50576008815c822f004408b432780220c9a1bfc01118bd0df6008891286f7004447042bf80220afa1bac01112bd0dc6008859e86df0044afc436d802219321b5c0112a250d9e00888ba86cb00446e243638022306a1b0c0111b8d0d760088af286b700443bb435980220e721abc01119a50d560088d0286a70044684434d80222aea1a5c01117c10d26008839e85bb004468642c985920b721a2cef1067f093c0f2401b8c8227fc2eb800b00361e0204cc1430b2a02640699186867b04e4b3e433b8ac244ba19cc0111a090cde04482f0866b114c415868f10590cc621282f0865f0234178432ba5fa0bc2194d3f505e10b6610e81e480d700440358cf082270044089420d86520b0c1a484f105b20832194c67124990bc652e80111a010ba639094fb00861b4c2cb86f50d962494178862305d1079600881e4814b00440524321806600dc08c431f8022338218dd71505a50c6600889bc80c314340ce806102310c5e0088b5086271a4c4b84311a02e0552080c523069e0bea002c00502010c3e00290fc861b0014226402b800a00aa05dc005017503fe00280fe84eb001413a430b800a1452184c00507010536002814c860f00141e44305800a127217ec0050a310be600285bc85ef001425b42f1800a0d4a177c00508950aee00282ba834f00140d3417d800a05f20d4c00503510bb6002866685d300141b342e5800a0e1a171c005074d0b7600282dc85bf001450c4237800a08da16dc00525390b66002837e85af001431742d5800a622a169c00513590b3e00285e88597001423342bf800a233215cc0052fb10a96002831685470014bc642a1800a0b2a14fc00522910a760028efe85370014b464295800a5a22148c0051d550a3e0028e4c8513001448e4287800a3d92142c00508b90a0e00292ca835b00140d6427d800a384a13dc0051d6509e60028eb084e70014829426f800a))) (q (ReplayFast.packedGroup 6 0x1b6c5eb98c681f3631c071835481bf01e491281750abe114406f803502821bd407c80850d12083a086c0b305f501c60b58071228902962b98587045901e60038353014a0d2c0878355021a631c03c806b19720b7408a87690455045603c806b1d3e15340d388d52e29043600383530a8e0294086410f800e0d4c261800706a602942da884324364fbc1a5410da7fe0d2a085c4cd035503862fc80e1051902f62fc8461006653fa04ac46112a5017e009811502b501763058dd880a3022c099403d89960c62012c1e50023004c1d1803d03e608640ad805d004a060c09085f3002204a44a48095056a0144717838c80230044012817280230044009869f1f56088c7ed40258432009480b810c80bb00447144025802607cc0ad803d033a5d9c1b6803705de17b40088219056a017c02e892b0c1618ec04a810b1bb207fc012834f009e05c414f8543021e04f4163806501da05e202ec01100be07cc0ad821900ba02f41118faf0d323eaa05ed68f1fc101760aa809500ba376202fc0bd1c4d01760f9803d033a5d9c1b6803700be0172087c2ef0bda182c31d802524aa46e201ec03d02b600440e28225002500f601e810d80220a8a054c0a91cc900f60088095007a389c71780bd844638d204ac70903e500f60f98219006e5d9c2f9836d007a01746ec805f8312519202ec1f30432025438189ee807b07ccbb3836d043205fc01b85f302aa042c087813703e608641c6401183e602f40f986110432467c0f9812b021a004409f8219299e17cc32f803d0c22376415a812d030e033c1b681d704320174381805e827f07cc0088e2f1c6226a205ec611043239d2008c1f30c2208640088f8f1f7608d473a8ee0802307cc3088219002202f473a810c817b24a40f9401183e600440c185ed033a0864141861103ae091c6ec82b5030e04b406780d50e0637fc02e805f84ca0baa02ecdfb047638d2008c1f30c220864bca80110256042c0b28154802302f409f8293043207cc30895331cea084c008828500ba017c2e091071bf608c471140bd83e604fc1308611043202a410982b5047a17bc02e9533052602f4150856f0ae21bd438482bc817b08ac10c81f30c2204fc73a829301b20e1c32a80bd02b508f630882191cea39ec27b8dff048104360868130827f07cc09f864104ed07ce0098193047a05820b2c1190bda3762083c39b030e07ca018c03929ee0594083870300610b6614e82d885d309bc0b742e5828a150a16fc1a729f50b6606c81328577003c06c827885630e6c0fc42a981660a9e096839b040508461cd84a0820f041cc0f4181820e0842099c133030104be0978180826304c40c041a3834606020c3c1870301020604081808117022c0c0407580ea060214fc3370301036606c8180853b13840c0429789aa060214ac4db030104960928180824f049c0c041298252060203fc07f030101ce03981808247048c0c040f181e20602079c0f3030103d607a818081db03b40c040cf819e060206ac0d5030101c6038818081df03bc0c0426b868209aa05bc00f016d0a4629b890e837f09fc0df401b83b2006a080c4510201009e2ba802685070c4405d42818d5e0ac2011c1d909210086010802280fb087414e407980fa01e201dc03b051500160078004802300441c140e1801e038213fc00f0871072e00781ca84f7003c17c4279843a553213bc00f0bb509d600784ba84e3003c218426f801e6092136c00f05ed0066007801884d3003c2e7421d801e12b2108c3f509d508261fa83dc840710a417841f988420bc20f9c42305e106d626882f0835b104c17841a9882a0bc20d3c3cb05e1068e26f82f0830f1364178408181020bc2045c08b05e105c620882f082cb106c1784155883e0bc203ac07505e105261f582f0828b0fa4178412d8ac20bc2084c451004903f61b38007114d038e389844481af0db40b840d1850606a203cc007063e034403c81910b5a0d6c00394290ada0d3203cc0d1001e1c8415d86cb0b2e001c220854129f60ba4369834d0086079421880792916619c1ed8033002e188470581b506ad0346003834a819b096410481ac816b0bc48b88180816718a417840b18ec60d6a053c2f109c60602043c087030102360078599095a0eaa044c4dd05e101e6007821101fa08b2015c02b02dd00ce9e786d30066011403c939b0f8901e602285ff1df600cc8c481d5001e0bd403c822d05fa18841534079a31200cc2ff81d5014d00ce0ea85ff279e011477d91890aaa00ca030c10900b704b40c04033801e1b4c17e870a803b04841f0812a802f00e400b801d0bfe4f3c8c48efb029602341cb401da2c6005c00e814b12a200cc2b88583045900ce00b8189002e00e400e814b07b2023420c807906da539418a81e506da1bd4af5821c803b005ca72800f0066139c25f89510ab20072019c0170072003c019808905c900ce9b88597060e051200bc05b02a6005c01981830b2e016c369822d053e15f42cb84f305b645f412d405b8066005c01c800f06da016c1ed934f26e20aec16d84f30b2e1c8406697fd14b2096c1df405b802e00e402d91a70dbe2324180405b883200cca7292ef0e221c7c00e403392a260c42aa800f097e139ca72801c802f539400785ff279e46242aa801709ce0076369847e802f462401c85ff1df64f3ca7286d30aaa) (q (ReplayFast.packedGroup 6 0xae2ff804500f6031401987c50a06075401582990a16082404198812e3a0cbc10186af00c214dc0d7811a80571f1c06287c500c600ac2ff804500f600cc28181a7065e02ccb8e82a704061abc29b8157027211b40dd916d02410076031832b00c60074b1941098056042423c401d80c617fc0228209018a1f1403d846108c6142c0ea814300aa01dc00e82490242098c23f4109886e0422031c0c50f8a17fc022895300c503fe8f6835a80c70cbc05993cd22c60bea019c005006500f606285ff008a1f141e08063010e0cbc4a9803d0952118418c884f108a203407f83a9002500f6043832f007a06aa087c2b302990406090876b04b6117c2ca813329ee06ea07fc4030a22101a062c1e90049001e00380c481fb001c08940f3800e0572072c007022d037e003894e818f001c06340db800e0df2066c0072391000600380008197001c5a640bf800e2de2051c00711b9025e0038a6480fb001c5af4079800e2d62036c0071615017e2fb827480af0c3c0db8697044d00c6047822a80570204305802a8033001c0664009899207f2002c00700320e040048599043a003c228803101b2015c002826d060e1c7c02f815302160b7a02fc10103da056202bc00f0062036cbb0801900121da42cc821d0da61ce438387010e0a054c02b80a325a2017c239857b0a860a440dd405f88b61f1c2c6832f0a6e080a018c009043a114403e827f04f253240a99881008616042bd8437014a159403281f10e021f1c0b382e48033001c1c080090ed2166410e8451003201f413f9321299262043e2804300ca04ec02f4019800e0e040048599043a0064136830700da100200cc007001e036cbb083810ed2166436987392bda22c402b92d100bd002600c80092eba001c03c800903ca0e0400c80310ed20ad4382805f036a023630e81dc8013006436980090b32003c39c87050ee2054c05f80d901b6015cbb0825525a20604197405f810a1a241474009803200242cc821d001e114414585fd0a0607ac02f81a3011a1b4c104847b280215ec21b87070e0a07c4129820b238204dc032408d80be068c00781eb003217f4004828b010e090c00380190062166410e84510da60824a008701019605740c9405f801e002414580190b320874046847b086a017c36987710302037a02fc009001e0a2c02f408d8032142c3e391c502a606a409b914480f709742ac8208807725642a140198012006403d827100761f1413d407b800e00c40ac838080db1f140ac401984da1c7c2be8583043a0b6c1388451000a00242cc825b299201b48be83d50201002600784510012023403d800504da1c7c00c81ed012d038e0038316812f04040a940198b320874004807b014a025c00c800f03f65d943e2873301b2079430e82b503b901ee10e800f05ae00242fe808d0032003c0f5820900f6166410e84510e721dc40c0843508f6620406984f900ae4b42066c2b7062d02362ab821d0da6614c231812080f7087400780d90241006616f812d001200c42cc821d08a20234138801905aa16240d0809700ca56c40a4807b0242118c3828176811b1da404640a3826e055a046c1b5011a028c10e8451019a002404481b5011a5d740518599043a0afc0a2812108c605dc06fc32f02a50236004821d08a20014046826d014a1c7c06f871f001e11440f684a681bf166410e8009012e07ecbb285bf309103360f886892e6902fe10e811881471c7c38d8280806300c4369821d1162024c08c4079843a003c034c0d9023100c62cc821d060d001e00384fd00f1001e03c8069000e0abc1e940078062001c1a5807900ce009405f80df00f21db42ae8007069a0b7418f86f5028e1b64904806b02820b0c10680a3032a033206fc00706ea03f205fc00700620d2c071806901be02fc0c8815f22aa4692071c06901be02fc221803102f601e4071818d0eda1dc4217822b049a50bc3878787102d038e13384c70355037e0188079000e157406f83872c6e06341a5841d00d1037e03c800706560d52040c21f02dd01a603c8069053a001c1aa807900d2029c14a80790eda037a034c03100f2001c33980e506960d54c6385a301fe08ac079806901f202d4040829f00ea15d41a6885f01c60ddc164806a81ff01e42c980b501f313040d540f3800e01e433998c709de00c41a581910b4603941aa84510eda1dc416e822b0e1e126c0c680f900b6039c07780f3070a0d3408f87ad26cd03e609880e500f201a406a80cf000e00c41a581910ce6631c27787710eda0b741aa822b0e1e126c0c680f3003e03fc012806503d2072412a40e5818201e206fc18d00f2001c16e887d00cd035e2dc857301ea128429f88f080d301e407282e8806300c4003831e80cf1dc411540478ffa01aa018c0790eda01a4033877104563f240358197000e0dbc06f950d2ca61bd403c855d000e0d341aa810f244200d40188047063607a406b815080d33f2403580790ee208ac3b680df02ea001c1a682dd0b4201a414e811480d3001c16e85a1045601e433980c101f1019e06f800700d207941a6813d056a019c0de413d800e01e43b681750ee208ac00f8fc900d60b742d080df027a0d32034c0790eda1dc4115801f1f9201ac0ba80df000e07a41a682dd04aa16840598069027b0b6408ac355107e038cc63406980d2056a087c0070d6e) (ReplayFast.packedGroup 6 0x56f404d8011115a314c170802300aa073a011c27303b61a5c1d682048023081c117801104f9007e0ec85a90e4e097c004807300fe096403284f90639006e00580090036068a00ac00b0012068c00a801b81fa02340f240158456002400a81e901ee195c7e3846901c202ea00ac01b006207ac0f680150de2075400f859502a5007e06c8009007a0484005847b239600ac07980a11f75006e62980150b52002423485f9003e04ac029803709f6006c9ad81b8803f00242fc8461002a049c00f81eb0122002462985a926b6006e9c2831c802b1bc40ea85a9001600240d18087228a0bec07d856500ee059c3e3850d00820bfc069815700ca314c09596a1015a0c72008c5eb000d003603883848017002414b80110c9e186c14e84a90346087411580bd001a002c18c94f1108e219c35180850b52210c91e80fd01b20bbc27d85ed08aa119401e834f0c46148c27b8049093e1c14028831d0d6a5c540cf834300f207a4035942103c50046008801b00460104bb28a4b0012003401e82970346188c38287090e060dac0888015026e00ea011c00d018a006e0068068802300240068005807a036413d86d50009003630d800903460a74254800f045603dc32b800b8d5621ac93f94f10631002600480c10149002605580090b520bbc005812f026603c4076803900ca0c9427c819b256e04041d2846b016e0072005c0ab05de11dc0088027033a006c2628de10c82013c0ef80090046002c04f800d00be0112006c19d05de19040ef800b013e003402d92d700fe1bec02e8200804702ac17784770022009c0ce801b098a3784320804f001a077c004802307321d9404a932b0401008e02780ab004e06740118008809f02ac0088477004e067400d800907260bb40974027815602a423b85f9004e013c0558009026607042d4876300420924384838c809f02ac09740278156018c23b80e100120bbc0138037009e0182031c577037e0f8a030d6f7076d013e02780ed29260192013c0ab0265002605580110012009c030805b008a01ac176801d01c601b41bc81e703ee0fec128404585de011426284fb03be1c9c9fc806301a202041f1828d03dd02060ce823f00ba0aac16891ba80c71c9c1778045098a13ec0ef93f90b5211ac22c801d033a08fc27a82ab26fe1c149f3406181560bbc0138045098a13ec004801100c2067400e83e31bc207bc006806b0106038c00e822901fa07a4043809700da485c0f1406181560bbc0138045098a13ec0ef8009025e0e6402780af27f20784340817d00bf01fc0124027801202ac008801f004e11dc08c810b271a17fc2ca8208804f006c0ce85f90396009cc4c401b8c82038413b805f00c5002605580110ec61db40308009003e0084040852100360672004c009021101863b1876d0ec21d742d4809301120084055819d003a02a4022864f0022186c38287092e2a018404c8105021a03f40f494c8821b55a418c40998156067400e80a900c20f8c022805b2dee00dc1248098811302ac02280e1021a1c14384812f011202bc8ba8105068201841809760821b02ac089804501c20bbc008810d0712045430b8200822b02ac30c950f025d043627b810d0a861c1c9f383030401044e3a5812e821b13dc2e5852b00c22562049c0ab008a1d8c3ae82ef2dce4d341f68389012603848ba83412c324f9c11c87050401024e055804505de4d341f68389033a00741f181c700421c1404993e6821704841eb804480a30d1c45640118156004402881e481930c6425c818c814b0d6c15d8005043a1b5405240bd8c16251204ac40b0192182c1558945012a11da055c0d9017a02aa084c0f703a102f60d580d9017a181400f40bd896a132406c800f0456195c05e816f04d211c4b7396d303f902f606c800f017a11bc01840bd81b203dc11480bc81ef0ab407140bd81b202ae012808b003d02a62b8858108e9026617782cb00ca0b341c4813728c901160228476812b00741df4009896a0022044d54f006a016a041c60b00f709246ec406382da02ac1fc828680c327bc8f4805a80af097c0354055800220143c4404983be0b1201fd24900d500f601e801d035a06a411f403d808600fc01e804300924d2401f801d023204a411f4049803a0b8a01ec01d05c600f2022c01d023100fe2fb8094807b04640c1803f015100ce08c8183130604a49958344803b17fc022801d007a00cc4a9829d00aa038a019c03d003a0314019808904ce029c9e7876d0456012402ac2b707a5012616e83550e620ce201ec0490039008602b830f0d421a6410a401d803a0314019835a803b00f402285ff067603143e286f118a616a4010801d0e164e6c05980830b2a042ca5494ab01b2124c92a8108807b0084382830d00250086062801d004203cc0c9402b854a097c13583910309008600e80450bfe0314019833b0dea1f14010870502c2004c34e869702de02f41074021823a0914010814e803b00ac062801d007a03dc8a2402b818a1f14031802b08be118c230801d0066140c0ea80ff010604841ad836b18a6147402a402b805617fc022807b018a1f14030832f0166043429e820280c303143e2806300c217fc022807b03aa082403b809880c300ac00e8063018a17fc022807b0066140c0ea829909f611ac22c834f01fe5d9c1b5835b00c247a462981af0b19)))) (q (q (ReplayFast.packedGroup 5 0x200dc0610561005e14f93c88003005c3788027003619d401b865501d600040b7401781c600dc37884c30caa0adca26884727da219c00b403baf6a00da019c6f10ed2013a00bc0170d4d00be0c3810702460842016c51b006d00ae3a7802b300500a607a80290b120a54b5680d680530a5407a890b01ad006600281aa802f19d400d4007806e130425784c3031a00cc18c4003830e0ca2000c055002e177c02f82330002000c14981ce80070274003400180be1a5c0008003024e3ddc00180550002017c00b823303ca01fc0398127052603840ec801900ae019409a818b0cb600ec3db81990fb604ec01781a48033000c000805f002e08cc2ef812700aa0a4c78d800701360062001c055000200f401f800300520ff412b4029800200fc0b1400380aa0a4c02f8697002e08cc000803d007e01642ef8187265600a47688ed9005a001c00182208053177c35480290f7a1e14031806f00963c7202cc61b1dbe3e1c7c48f250902037a01fc055007a017c00b82330d2e038430d80af00d607941279021043601640c38105007e085c30b81f4800300040d5402f85ce0b0200bc001002e03840e6401780be1a5c0708fa100d2190400b80e11f3201c402f80550526038403a8f8b005e3c9a03ac0e100d2049c7b64071a3fe1d8c14d80e280d74a5419f402f805e3d34066405f81c2076c02a805f05263caa02fc00103a2017c2ef80e100aa186c01e8237037a0b3c1258481000d017e2ef805500be0274b68800680bf000406e812703a100ee3a0805e80031a84000803b0c8201ac00b824a80d700ec034c61b01c208fa01dc69b02dd0006350869b095201a400081d30a2e3dfc06385011ea5000601d80690d361a842ee83f900023d4c145902f0952074c30d83c1066201d404581e51c22030a034c05505261a842ee83f90386000601d8447005e0f148c2800080670e6c0194017802e17dc02240638f16001a02dc5a50aba016cb85922080c317dcaad80490651004e15b8012801f003c020822a800b00143ec4017800a005a02fc005074d0176002839c80b7001433d4055800a09ba029c0052fad014600295be809f0014acf404d800a56e2024c00529fd0116002866a80830014137808e8077131c01b4039800a23aa01bc005070d00ce1ca81f8806318dc035402b8646036a013c2b900d5008e1b8806a803f5584035401ba51e01aa00cc3230d1500560f7806a80230c8c1ac400ba28a01dc0d94005800a002600c8012800b0024005800f0009002e004829d06b6002c0048297002a00cc234804d0036002414e81a30016005414b819f0066118423483a108ca08642d48443003e) (q (ReplayFast.packedGroup 4 0x38c01b8013052a029c19a818c800300dc000818f0aee0024005876d2da601f414a870f031a0214725849a80231db4005400180361cbc02280010e5e190431e804d00161db42ae8011002a008c1bd834900b61c2c2c786e48023038c00580010eda004414d401b81c606ac00980370c36002c14a818d01d21022005c0370caa1cbc0b7800b004e006c2f68053009218fc0e88037098612bc1c78d1e803700dc005865502de1cbc01484c1098612bc096801b1a3d00a6013800b03a1009e01b80e3001619540b7872f004e00840588049051217dc0034027801606ac07180370566130426180b318a1002e0718013063200dc07180290caa05bc3978027008a1904028803f006a002c0f2919f021d002e01b865502de1cbc01380450c820144014803f006a04940ce835b00660ddc07387090baa000402081eb016600142d780ef1082002c08180972df601b201fc12902aa01ec0ce403581c600dc397865502de009c022829b06ee00a438485d509520004020812b0172033c06a8025089e01b400592a5012d00a601b872f0caa05bc01380490615009e01b865502de17d439785ed023a155c09680ff0bf2010401e82d3006a0e82000c0370caa05bc071872f0002004c014802700a245cc042820e804f1db4000c3190e5e16b41ad803727da) (ReplayFast.packedGroup 3 0xc9c01683628043061c003401d8006007418c801b007621040d8807d01ca0214a8f401d8006003c0008007007a53ec18c8079000e002400a818680371da4000c001045500569f180368027130401b4011a9f600dc18c93e300f1002e000822b001e165c0a581e329f61b4c00e8159008600e41834007804a001c004808b0551001e07c80368007019c000c0370016000425486730e5e010432a816f000600742fb83df00b9000e071800b00020a6c01b84c1098e02d42b98395095212bc0c68007000600bc8cb91f50c760482000c0370caa05bc3978051000218ec00886848003002c00085f50bee17b4aab80790042))) (q (ReplayFast.packedGroup 2 0x2e25480070191001600e8003001601b40048169003e011c07a801701921a2404280052001002e011800b0632003c00081690012004c00380f5002a503401e91cd29f6028c00697b3017d004e00980188017008c179800b002a1c5a00bc009002d008e000800900421da400b802305e5005e12e80168047) (q (ReplayFast.packedGroup 1 0x240028007004200f40084005800a0c6401d884124a2006c042802b00f90016000800f001606ac01e94fb001a00140a9400d8002003c36a80310049) (ReplayFast.packedGroup 0 0xc065800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36752 : (runProg 6 (evenMask 217) (s36752,get4 s36752 0) p36752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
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
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h46 h56 h64 h74 h78 h80 h87 h88 h92 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36752 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R (R Z7385 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z4812,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1859,(R Z5253 u27 27),Z1859,Z1859⟩,⟨Z2575,(R Z5984 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z180,Z3876,(R Z7574 u88 88),Z180⟩,⟨Z1108,Z4927,Z1108,Z1108⟩,⟨Z2006,Z5396,Z2006,Z2006⟩,⟨Z2830,Z6428,Z2830,Z2830⟩⟩,⟨⟨(R Z350 u87 87),Z4250,(R Z7774 u30 30),(R Z350 u87 87)⟩,⟨(R Z1355 u92 92),Z5046,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2178 u10 10) u46 46),(R (R Z5542 u23 23) u87 87),(R (R Z2178 u10 10) u46 46),(R (R Z2178 u10 10) u46 46)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z6819 u88 88) u92 92),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z4554,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5139 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2322 109),(R Z5696 u27 27),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,(R Z7119 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,Z7419,(R u65 Z31 65)⟩,⟨Z993,Z4837,Z993,Z993⟩,⟨Z1884,Z5275,Z1884,Z1884⟩,⟨(R u124 Z2662 124),Z6156,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z206 1),Z4012,(R (R Z7647 u88 88) u92 92),(R u1 Z206 1)⟩,⟨(R Z1144 u88 88),Z4953,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2044,(R Z5431 u27 27),Z2044,Z2044⟩,⟨(R u56 Z2859 56),(R Z6552 u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4369 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1439 u60 60),(R Z5072 u78 78),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2223 43),(R (R Z5570 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3141 109),(R Z6892 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4670,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1624 u87 87),(R Z5167 u78 78),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5730,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3452,(R (R Z7304 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3758,(R Z7445 u92 92),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1009,Z4860,Z1009,Z1009⟩,⟨Z1939,Z5312,Z1939,Z1939⟩,⟨(R u113 Z2714 113),(R (R Z6268 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z263,Z4100,(R Z7679 u88 88),Z263⟩,⟨Z1279,(R (R Z4972 u23 23) u87 87),Z1279,Z1279⟩,⟨(R u56 Z2061 56),Z5480,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2965,Z6644,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4392 u23 23) u87 87),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1503,(R Z5094 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2240 107),Z5607,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3195 128),(R Z6937 u30 30),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z767,(R Z4752 u78 78),Z767,Z767⟩,⟨Z1731,Z5203,Z1731,Z1731⟩,⟨(R u113 Z2507 113),Z5763,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,(R (R (R Z7336 u16 16) u80 80) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3823,(R (R Z7502 u88 88) u92 92),Z139⟩,⟨Z1077,(R Z4904 u78 78),Z1077,Z1077⟩,⟨Z1981,(R Z5361 u27 27),Z1981,Z1981⟩,⟨Z2770,(R Z6316 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R Z297 u78 78),(R Z4188 u78 78),(R (R Z7737 u30 30) u92 92),(R Z297 u78 78)⟩,⟨Z1307,Z5006,Z1307,Z1307⟩,⟨Z2090,(R (R (R Z5522 u23 23) u27 27) u87 87),Z2090,Z2090⟩,⟨Z2991,(R (R (R Z6767 u16 16) u80 80) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u43 Z521 43),(R Z4476 u27 27),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1550,(R Z5116 u78 78),Z1550,Z1550⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5662 u27 27),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u128 Z3244 128),(R Z7002 u30 30),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z904,Z4771,Z904,Z904⟩,⟨Z1784,(R (R Z5225 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z5806,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3581,(R (R (R Z7359 u16 16) u80 80) u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R (R Z7392 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z971,(R (R Z4816 u23 23) u87 87),Z971,Z971⟩,⟨Z1866,Z5259,Z1866,Z1866⟩,⟨Z2600,Z6008,Z2600,Z2600⟩⟩,⟨⟨Z185,Z3880,(R Z7593 u92 92),Z185⟩,⟨Z1126,Z4931,Z1126,Z1126⟩,⟨Z2021,Z5417,Z2021,Z2021⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z6458 u30 30) u88 88),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z354,(R Z4268 u27 27),(R Z7784 u30 30),Z354⟩,⟨Z1404,(R Z5058 u78 78),Z1404,Z1404⟩,⟨(R u74 Z2200 74),(R (R Z5546 u23 23) u87 87),(R u74 Z2200 74),(R u74 Z2200 74)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z6839 u30 30) u92 92),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u74 Z593 74),Z4562,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1602,(R Z5146 u78 78),Z1602,Z1602⟩,⟨(R u109 Z2326 109),(R Z5707 u27 27),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3375,Z7164,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R (R Z7425 u30 30) u88 88),(R u1 Z38 1)⟩,⟨Z997,(R Z4841 u27 27),Z997,Z997⟩,⟨Z1888,Z5283,Z1888,Z1888⟩,⟨(R u124 Z2674 124),(R (R Z6240 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4052 u78 78),(R (R Z7652 u30 30) u88 88),(R u65 Z226 65)⟩,⟨(R u56 Z1214 56),Z4958,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2049,Z5437,Z2049,Z2049⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6564 u92 92),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z392,(R (R (R Z4373 u23 23) u27 27) u87 87),Z392,Z392⟩,⟨(R Z1490 u30 30),(R Z5078 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2227 107),(R (R Z5576 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3150 109),(R (R Z6919 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R (R (R Z694 u10 10) u16 16) u30 30) u46 46),Z4704,(R (R (R (R Z694 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z694 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5176 u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5738,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3458,(R (R (R Z7311 u16 16) u30 30) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R Z7449 u92 92),(R u1 Z89 1)⟩,⟨Z1031,Z4867,Z1031,Z1031⟩,⟨Z1962,(R (R Z5329 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u113 Z2725 113),(R (R Z6280 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z270,(R Z4124 u78 78),(R Z7690 u92 92),Z270⟩,⟨Z1286,(R (R Z4978 u23 23) u87 87),Z1286,Z1286⟩,⟨(R u56 Z2066 56),Z5498,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u124 Z2976 124),Z6680,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4402 u23 23) u87 87),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1507,(R Z5101 u78 78),Z1507,Z1507⟩,⟨(R u43 Z2244 43),Z5630,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 Z3200 128),(R Z6961 u92 92),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4756 u27 27) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1756,Z5209,Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z5772,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3506,(R (R (R Z7340 u16 16) u80 80) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3830,(R Z7508 u88 88),Z159⟩,⟨(R Z1090 u87 87),(R Z4910 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1985,Z5365,Z1985,Z1985⟩,⟨Z2780,Z6336,Z2780,Z2780⟩⟩,⟨⟨Z309,(R (R Z4199 u23 23) u87 87),(R Z7745 u92 92),Z309⟩,⟨Z1322,Z5013,Z1322,Z1322⟩,⟨(R Z2099 u120 120),(R (R (R Z5526 u23 23) u27 27) u87 87),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u43 Z3011 43),(R (R Z6773 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4490 u27 27),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1558,(R Z5122 u78 78),Z1558,Z1558⟩,⟨(R u45 Z2310 45),(R Z5666 u27 27),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7006 u30 30),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z920,Z4775,Z920,Z920⟩,⟨(R u107 Z1818 107),(R (R Z5229 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z5830,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3595,(R (R (R Z7364 u16 16) u30 30) u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R Z7401 u92 92),(R u65 Z23 65)⟩,⟨(R Z984 u87 87),(R (R Z4821 u23 23) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1873,Z5263,Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6044,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z189,Z3884,(R Z7601 u30 30),Z189⟩,⟨Z1130,(R (R Z4938 u23 23) u87 87),Z1130,Z1130⟩,⟨Z2028,(R (R Z5421 u23 23) u87 87),Z2028,Z2028⟩,⟨(R u56 Z2843 56),(R Z6476 u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z360,Z4294,Z7805,Z360⟩,⟨(R Z1410 u92 92),(R Z5062 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2212 43),(R (R Z5554 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3113 45),(R Z6848 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u45 Z622 45),Z4584,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1611,(R Z5151 u78 78),Z1611,Z1611⟩,⟨(R u109 Z2357 109),Z5715,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3393,(R (R Z7296 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R Z7432 u88 88),(R u1 Z45 1)⟩,⟨Z1001,(R Z4848 u27 27),Z1001,Z1001⟩,⟨(R u45 Z1904 45),Z5291,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2687 49),(R (R (R Z6248 u16 16) u80 80) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4067 u23 23) u87 87),(R (R Z7656 u30 30) u88 88),(R u65 Z233 65)⟩,⟨Z1218,Z4964,Z1218,Z1218⟩,⟨Z2053,(R Z5443 u27 27),Z2053,Z2053⟩,⟨(R u113 Z2928 113),(R Z6582 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4377 u23 23) u87 87),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1494,(R Z5082 u78 78),Z1494,Z1494⟩,⟨(R u107 Z2232 107),(R Z5587 u27 27),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z6923 u16 16) u30 30) u80 80),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5186 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5752,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3464,(R (R (R Z7320 u16 16) u80 80) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R Z7455 u30 30),(R u65 Z116 65)⟩,⟨(R Z1039 u92 92),Z4876,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1968 u46 46),(R (R Z5335 u23 23) u87 87),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨(R u56 Z2736 56),Z6296,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z277,(R (R Z4144 u27 27) u78 78),(R Z7701 u30 30),Z277⟩,⟨Z1293,(R Z4994 u27 27),Z1293,Z1293⟩,⟨Z2076,(R (R Z5510 u23 23) u87 87),Z2076,Z2076⟩,⟨(R u124 Z2983 124),Z6713,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R (R Z4416 u23 23) u87 87),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨Z1514,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1514,Z1514⟩,⟨(R u43 Z2251 43),Z5646,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3232 u64 64),(R Z6976 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,Z5215,Z1771,Z1771⟩,⟨(R u113 Z2515 113),Z5778,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3524,(R (R Z7347 u16 16) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z172,Z3854,(R Z7525 u92 92),Z172⟩,⟨Z1095,(R Z4914 u78 78),Z1095,Z1095⟩,⟨Z1989,Z5372,Z1989,Z1989⟩,⟨(R Z2784 u120 120),(R Z6356 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z331,(R Z4208 u27 27),(R Z7759 u92 92),Z331⟩,⟨(R u74 Z1339 74),Z5019,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5532 u23 23) u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z6781 u88 88),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4508 u27 27),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1569 u78 78),(R (R Z5128 u27 27) u78 78),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2314 109),(R Z5675 u27 27),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z7060 u16 16) u80 80),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z924,Z4782,Z924,Z924⟩,⟨(R u107 Z1830 107),(R Z5235 u27 27),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2551 113),Z5846,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3614,(R (R (R Z7368 u16 16) u30 30) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,Z7409,(R u65 Z27 65)⟩,⟨Z989,Z4828,Z989,Z989⟩,⟨Z1878,Z5269,Z1878,Z1878⟩,⟨Z2626,Z6112,Z2626,Z2626⟩⟩,⟨⟨Z193,(R (R Z3996 u23 23) u87 87),(R Z7641 u88 88),Z193⟩,⟨Z1140,Z4945,Z1140,Z1140⟩,⟨Z2035,(R (R Z5425 u23 23) u87 87),Z2035,Z2035⟩,⟨(R u56 Z2850 56),Z6528,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z369,Z4340,Z7834,Z369⟩,⟨Z1425,(R Z5066 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2217 43),(R (R Z5561 u23 23) u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3121 45),(R Z6853 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z634 45),Z4620,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1620 u87 87),(R Z5158 u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2363 109),Z5720,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3432,(R (R Z7300 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,Z7440,(R u65 Z65 65)⟩,⟨Z1005,Z4852,Z1005,Z1005⟩,⟨(R u109 Z1925 109),Z5301,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2700 49),(R (R (R Z6257 u16 16) u30 30) u80 80),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z247,Z4078,(R Z7673 u88 88),Z247⟩,⟨(R Z1222 u23 23),(R (R Z4968 u23 23) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u56 Z2057 56),(R Z5449 u27 27),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2952,(R Z6588 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4382 u23 23) u87 87),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1498,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1498,Z1498⟩,⟨(R u107 Z2236 107),(R Z5593 u27 27),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3185 128),(R (R Z6930 u16 16) u80 80),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4740,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5197,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2483 u80 80),Z5756,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3489,(R (R (R Z7332 u16 16) u80 80) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3784,Z7463,(R u65 Z126 65)⟩,⟨(R Z1064 u23 23),Z4887,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1975,(R Z5352 u27 27),Z1975,Z1975⟩,⟨(R u56 Z2750 56),Z6308,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z289,(R Z4158 u78 78),Z7728,Z289⟩,⟨Z1302,Z5002,Z1302,Z1302⟩,⟨Z2082,(R (R Z5516 u23 23) u87 87),Z2082,Z2082⟩,⟨(R u124 Z2987 124),Z6734,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),Z4468,(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨Z1518,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1518,Z1518⟩,⟨(R u107 Z2272 107),(R Z5655 u27 27),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3237,Z6990,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1779,Z5221,Z1779,Z1779⟩,⟨(R u113 Z2519 113),Z5791,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3547,(R (R (R Z7354 u16 16) u80 80) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z176,Z3868,(R Z7535 u30 30),Z176⟩,⟨Z1101,Z4922,Z1101,Z1101⟩,⟨Z1993,Z5377,Z1993,Z1993⟩,⟨(R u56 Z2792 56),Z6376,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z344,Z4232,(R Z7769 u30 30),Z344⟩,⟨(R u74 Z1350 74),Z5035,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5536 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3041 107),Z6788,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z559,Z4514,Z559,Z559⟩,⟨Z1575,(R (R Z5132 u27 27) u78 78),Z1575,Z1575⟩,⟨(R u109 Z2318 109),(R Z5685 u27 27),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z7071,Z3317,Z3317⟩⟩,⟨⟨Z932,Z4788,Z932,Z932⟩,⟨Z1849,(R Z5249 u27 27),Z1849,Z1849⟩,⟨(R u113 Z2555 113),Z5862,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3618,(R (R Z7374 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R (R Z7386 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z4813 u23 23) u87 87),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1860,(R Z5256 u27 27),Z1860,Z1860⟩,⟨(R u49 Z2579 49),(R Z5992 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z181,Z3877,(R Z7576 u88 88),Z181⟩,⟨Z1111,Z4928,Z1111,Z1111⟩,⟨Z2017,Z5407,Z2017,Z2017⟩,⟨(R Z2834 u120 120),Z6432,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z351 u87 87),Z4252,(R Z7779 u30 30),(R Z351 u87 87)⟩,⟨Z1397,Z5050,Z1397,Z1397⟩,⟨(R (R Z2180 u10 10) u46 46),(R (R Z5543 u23 23) u87 87),(R (R Z2180 u10 10) u46 46),(R (R Z2180 u10 10) u46 46)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z6820 u30 30) u88 88),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z4556,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5140 u78 78),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 Z2323 109),(R Z5697 u27 27),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R Z7138 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,Z7421,(R u65 Z32 65)⟩,⟨Z994,(R Z4838 u27 27),Z994,Z994⟩,⟨Z1885,Z5276,Z1885,Z1885⟩,⟨(R u124 Z2663 124),(R (R Z6234 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z213 1),Z4030,(R (R Z7648 u88 88) u92 92),(R u1 Z213 1)⟩,⟨(R Z1145 u88 88),(R Z4954 u27 27),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2046,Z5432,Z2046,Z2046⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6554 u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z380,(R (R Z4370 u23 23) u87 87),Z380,Z380⟩,⟨Z1466,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1466,Z1466⟩,⟨(R u43 Z2224 43),(R (R Z5571 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3143 109),Z6895,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z664 109),Z4676,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1625,(R Z5170 u78 78),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5731,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3454,(R (R Z7305 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3759,(R Z7446 u92 92),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1018,Z4861,Z1018,Z1018⟩,⟨Z1943,(R (R Z5313 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R (R Z6272 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z267,Z4104,(R Z7682 u88 88),Z267⟩,⟨Z1281,(R (R Z4973 u23 23) u87 87),Z1281,Z1281⟩,⟨(R u56 Z2063 56),Z5483,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R Z2968 u60 60),Z6660,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4396 u23 23) u87 87),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1504,(R Z5095 u78 78),Z1504,Z1504⟩,⟨(R u107 Z2241 107),Z5609,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z3197 128),Z6940,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4753 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1742,Z5206,Z1742,Z1742⟩,⟨(R u113 Z2508 113),Z5766,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3500,(R (R (R Z7337 u16 16) u80 80) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3826,(R (R Z7503 u30 30) u88 88),Z141⟩,⟨Z1078,(R Z4905 u78 78),Z1078,Z1078⟩,⟨Z1982,(R Z5362 u27 27),Z1982,Z1982⟩,⟨Z2777,Z6320,Z2777,Z2777⟩⟩,⟨⟨(R Z298 u78 78),Z4192,(R (R Z7738 u30 30) u92 92),(R Z298 u78 78)⟩,⟨Z1309,Z5007,Z1309,Z1309⟩,⟨Z2093,(R (R (R Z5523 u23 23) u27 27) u87 87),Z2093,Z2093⟩,⟨Z2992,(R (R (R Z6769 u16 16) u80 80) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u43 Z525 43),(R Z4480 u27 27),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1552,(R Z5117 u78 78),Z1552,Z1552⟩,⟨(R u107 Z2277 107),(R Z5663 u27 27),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3246 128),(R Z7003 u30 30),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z905,(R Z4772 u27 27),Z905,Z905⟩,⟨(R u43 Z1789 43),(R (R Z5226 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z5810,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3582,(R (R (R Z7360 u16 16) u80 80) u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R (R Z7393 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z972,(R (R Z4817 u23 23) u87 87),Z972,Z972⟩,⟨Z1867,Z5260,Z1867,Z1867⟩,⟨(R u113 Z2602 113),Z6012,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z186,Z3881,(R Z7595 u92 92),Z186⟩,⟨Z1127,Z4932,Z1127,Z1127⟩,⟨Z2022,(R (R Z5418 u23 23) u87 87),Z2022,Z2022⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z6460 u30 30) u88 88),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z356,Z4270,(R Z7787 u30 30),Z356⟩,⟨(R Z1407 u92 92),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u74 Z2201 74),(R (R Z5549 u23 23) u87 87),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z6843 u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u74 Z606 74),Z4566,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1604,(R Z5147 u78 78),Z1604,Z1604⟩,⟨(R u109 Z2327 109),Z5709,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3388,(R (R Z7293 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R Z7428 u88 88),(R u1 Z39 1)⟩,⟨Z998,(R Z4842 u27 27),Z998,Z998⟩,⟨Z1889,Z5284,Z1889,Z1889⟩,⟨(R Z2677 u120 120),(R (R Z6242 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4056,(R (R Z7653 u30 30) u88 88),(R u65 Z227 65)⟩,⟨Z1215,Z4959,Z1215,Z1215⟩,⟨Z2050,Z5438,Z2050,Z2050⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6572 u30 30),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z4374 u23 23) u27 27) u87 87),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1491 u30 30),(R Z5079 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2228 107),(R (R Z5579 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3151 109),(R (R (R Z6920 u16 16) u80 80) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4706,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5177 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5741,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3460,(R (R Z7314 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z7450 u92 92),(R u1 Z91 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4868,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1964 u46 46),(R (R Z5330 u23 23) u87 87),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u113 Z2726 113),(R (R Z6281 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z271,(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z7693 u92 92),Z271⟩,⟨Z1287,(R Z4991 u27 27),Z1287,Z1287⟩,⟨Z2067,Z5501,Z2067,Z2067⟩,⟨Z2978,Z6684,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4403 u23 23) u87 87),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1509,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1509,Z1509⟩,⟨(R u43 Z2246 43),Z5631,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3202,(R Z6962 u30 30),Z3202,Z3202⟩⟩,⟨⟨Z776,(R Z4757 u78 78),Z776,Z776⟩,⟨Z1768,(R Z5210 u27 27),Z1768,Z1768⟩,⟨(R u113 Z2512 113),Z5773,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3517,(R (R (R Z7341 u16 16) u80 80) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z160,Z3831,(R Z7509 u88 88),Z160⟩,⟨(R Z1091 u87 87),(R Z4911 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1986,Z5367,Z1986,Z1986⟩,⟨(R Z2781 u120 120),Z6340,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4200 u23 23) u87 87),(R Z7746 u92 92),(R Z323 u23 23)⟩,⟨(R (R Z1332 u10 10) u30 30),Z5014,(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨(R Z2100 u120 120),(R (R (R Z5527 u23 23) u27 27) u87 87),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3016 43),(R (R Z6775 u16 16) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4492 u27 27),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1563,(R Z5125 u78 78),Z1563,Z1563⟩,⟨(R u45 Z2311 45),(R Z5667 u27 27),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3294 128),Z7023,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z921,Z4776,Z921,Z921⟩,⟨(R u107 Z1819 107),(R (R Z5230 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z5831,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3606,(R (R (R Z7365 u16 16) u30 30) u80 80),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R Z7402 u30 30),(R u65 Z24 65)⟩,⟨(R Z985 u87 87),(R (R Z4824 u23 23) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1875,Z5266,Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R Z6066 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z190,Z3885,Z7628,Z190⟩,⟨Z1131,(R Z4940 u27 27),Z1131,Z1131⟩,⟨Z2029,(R (R Z5422 u23 23) u87 87),Z2029,Z2029⟩,⟨(R u56 Z2844 56),(R Z6494 u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z363,Z4296,Z7810,Z363⟩,⟨(R Z1411 u92 92),(R Z5063 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2213 43),(R (R Z5557 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3115 45),(R Z6850 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u45 Z625 45),Z4586,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1614,(R Z5152 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2358 109),Z5716,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3395,(R (R (R Z7297 u16 16) u80 80) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R Z7434 u92 92),(R u65 Z62 65)⟩,⟨Z1002,Z4849,Z1002,Z1002⟩,⟨Z1913,Z5292,Z1913,Z1913⟩,⟨(R u49 Z2688 49),(R (R Z6252 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4068 u23 23) u87 87),(R (R Z7657 u30 30) u88 88),(R u65 Z237 65)⟩,⟨(R u56 Z1219 56),Z4965,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2054,(R Z5446 u27 27),Z2054,Z2054⟩,⟨(R u113 Z2937 113),(R Z6584 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4378 u23 23) u87 87),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1495,(R Z5083 u78 78),Z1495,Z1495⟩,⟨(R u107 Z2233 107),(R Z5588 u27 27),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z6924 u16 16) u80 80),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4733 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 Z1655 128),(R Z5192 u78 78),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5753,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3465,(R (R (R Z7323 u16 16) u30 30) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3771,(R Z7456 u30 30),(R u65 Z117 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4878,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1970,(R (R Z5338 u23 23) u87 87),Z1970,Z1970⟩,⟨(R u56 Z2745 56),Z6300,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z283,(R Z4150 u78 78),(R Z7702 u30 30),Z283⟩,⟨Z1296,(R Z4997 u27 27),Z1296,Z1296⟩,⟨Z2077,(R (R Z5511 u23 23) u87 87),Z2077,Z2077⟩,⟨(R u124 Z2984 124),(R (R Z6715 u16 16) u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R (R Z4418 u23 23) u87 87),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨Z1515,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1515,Z1515⟩,⟨(R u107 Z2269 107),Z5652,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3234 u64 64),(R Z6978 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z5216,Z1772,Z1772⟩,⟨(R u113 Z2516 113),Z5782,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3525,(R (R Z7349 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z173,Z3855,(R Z7526 u92 92),Z173⟩,⟨Z1096,(R Z4916 u78 78),Z1096,Z1096⟩,⟨Z1990,Z5373,Z1990,Z1990⟩,⟨(R Z2786 u120 120),(R Z6364 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z333,Z4210,(R Z7761 u92 92),Z333⟩,⟨Z1340,Z5020,Z1340,Z1340⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5533 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6782,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4509 u27 27),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1570 u78 78),(R (R Z5129 u27 27) u78 78),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2315 109),(R Z5678 u27 27),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z7062 u16 16) u80 80),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z926,Z4783,Z926,Z926⟩,⟨Z1833,Z5237,Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z5852,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3615,(R (R Z7370 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,Z7412,(R u65 Z28 65)⟩,⟨Z990,Z4830,Z990,Z990⟩,⟨Z1879,Z5270,Z1879,Z1879⟩,⟨Z2628,(R Z6136 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z194,(R Z4002 u27 27),(R (R (R Z7643 u30 30) u88 88) u92 92),Z194⟩,⟨Z1141,Z4947,Z1141,Z1141⟩,⟨Z2038,(R (R Z5426 u23 23) u87 87),Z2038,Z2038⟩,⟨(R u56 Z2852 56),(R (R Z6536 u30 30) u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z372,Z4350,Z7837,Z372⟩,⟨Z1427,(R Z5067 u78 78),Z1427,Z1427⟩,⟨(R u43 Z2218 43),(R (R Z5565 u23 23) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3134 109),(R (R Z6885 u16 16) u80 80),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4644,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1621,(R Z5160 u78 78),Z1621,Z1621⟩,⟨(R Z2381 u78 78),Z5723,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3433,(R (R Z7301 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3739,Z7441,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1006,Z4857,Z1006,Z1006⟩,⟨(R u109 Z1930 109),Z5302,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z249,Z4082,(R Z7674 u88 88),Z249⟩,⟨Z1254,(R (R Z4969 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2058,(R Z5453 u27 27),Z2058,Z2058⟩,⟨Z2953,(R Z6592 u30 30),Z2953,Z2953⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4384 u23 23) u87 87),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1499,(R Z5089 u78 78),Z1499,Z1499⟩,⟨(R u107 Z2237 107),(R Z5597 u27 27),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z3186 128),Z6933,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z750,Z4741,Z750,Z750⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5198,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),Z5759,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3491,(R (R (R (R Z7333 u16 16) u80 80) u88 88) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,Z7466,(R u65 Z127 65)⟩,⟨(R Z1065 u23 23),Z4896,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1976,(R Z5353 u27 27),Z1976,Z1976⟩,⟨Z2754,(R Z6310 u92 92),Z2754,Z2754⟩⟩,⟨⟨Z292,(R Z4160 u78 78),(R (R Z7733 u30 30) u92 92),Z292⟩,⟨Z1304,Z5003,Z1304,Z1304⟩,⟨Z2084,(R (R Z5519 u23 23) u87 87),Z2084,Z2084⟩,⟨(R u124 Z2988 124),(R Z6736 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z512,(R Z4470 u27 27),Z512,Z512⟩,⟨Z1546,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1546,Z1546⟩,⟨(R u107 Z2273 107),(R Z5656 u27 27),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 Z3239 128),(R (R Z6992 u30 30) u92 92),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4768,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1780,(R (R Z5222 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u113 Z2521 113),Z5795,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3553,(R (R (R Z7356 u16 16) u80 80) u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z177,Z3873,Z7552,Z177⟩,⟨Z1102,(R (R Z4923 u23 23) u87 87),Z1102,Z1102⟩,⟨Z1994,Z5380,Z1994,Z1994⟩,⟨(R u56 Z2795 56),Z6380,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z347 u87 87),Z4236,(R Z7770 u30 30),(R Z347 u87 87)⟩,⟨Z1351,Z5040,Z1351,Z1351⟩,⟨Z2155,(R (R Z5537 u23 23) u87 87),Z2155,Z2155⟩,⟨(R u107 Z3042 107),(R Z6794 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z565,Z4548,Z565,Z565⟩,⟨Z1576,(R (R Z5133 u27 27) u78 78),Z1576,Z1576⟩,⟨(R u109 Z2319 109),(R Z5686 u27 27),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3322,(R (R Z7109 u30 30) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z933,Z4789,Z933,Z933⟩,⟨Z1850,(R Z5250 u27 27),Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R (R Z5966 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3619,(R (R Z7375 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R (R Z7388 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z959 u23 23),(R (R (R Z4814 u23 23) u27 27) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1862,(R Z5257 u27 27),Z1862,Z1862⟩,⟨(R u49 Z2586 49),(R Z5994 u30 30),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z182,Z3878,(R Z7578 u92 92),Z182⟩,⟨Z1114,Z4929,Z1114,Z1114⟩,⟨Z2018,Z5410,Z2018,Z2018⟩,⟨(R (R Z2835 u87 87) u120 120),Z6444,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4260 u23 23) u87 87),(R Z7782 u30 30),(R Z352 u87 87)⟩,⟨Z1400,Z5056,Z1400,Z1400⟩,⟨(R u74 Z2196 74),(R (R Z5544 u23 23) u87 87),(R u74 Z2196 74),(R u74 Z2196 74)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6824 u88 88),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4558,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1599,(R Z5141 u78 78),Z1599,Z1599⟩,⟨(R u109 Z2324 109),(R Z5700 u27 27),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,(R Z7143 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R Z7423 u88 88),(R u65 Z34 65)⟩,⟨Z995,(R Z4839 u27 27),Z995,Z995⟩,⟨Z1886,Z5277,Z1886,Z1886⟩,⟨(R u124 Z2668 124),(R (R Z6236 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4032,(R (R Z7649 u88 88) u92 92),(R u65 Z221 65)⟩,⟨Z1146,Z4955,Z1146,Z1146⟩,⟨Z2047,Z5434,Z2047,Z2047⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6556 u92 92),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z383,(R (R Z4371 u23 23) u87 87),Z383,Z383⟩,⟨Z1477,(R (R Z5076 u27 27) u78 78),Z1477,Z1477⟩,⟨(R u43 Z2225 43),(R (R Z5572 u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3145 109),Z6898,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z665 u78 78),Z4692,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1630,(R Z5171 u78 78),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5733,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3455,(R (R (R Z7308 u16 16) u80 80) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R Z7447 u92 92),(R u65 Z71 65)⟩,⟨Z1019,Z4863,Z1019,Z1019⟩,⟨Z1950,(R (R Z5327 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u113 Z2719 113),(R (R Z6276 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z268,Z4116,(R Z7683 u88 88),Z268⟩,⟨Z1283,(R (R Z4974 u23 23) u87 87),Z1283,Z1283⟩,⟨Z2064,Z5487,Z2064,Z2064⟩,⟨(R u124 Z2973 124),Z6664,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u74 Z495 74),(R (R Z4400 u23 23) u87 87),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1505,(R Z5097 u78 78),Z1505,Z1505⟩,⟨Z2242,Z5617,Z2242,Z2242⟩,⟨(R u128 Z3198 128),Z6942,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1754,Z5207,Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z5767,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3501,(R (R (R Z7338 u16 16) u80 80) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z150,Z3827,(R Z7506 u88 88),Z150⟩,⟨Z1088,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1088,Z1088⟩,⟨Z1983,Z5363,Z1983,Z1983⟩,⟨Z2778,Z6328,Z2778,Z2778⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4197 u23 23) u87 87),(R Z7743 u92 92),(R Z299 u78 78)⟩,⟨Z1311,Z5010,Z1311,Z1311⟩,⟨(R Z2096 u120 120),(R (R (R Z5524 u23 23) u27 27) u87 87),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2997,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u43 Z530 43),(R Z4484 u27 27),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1554,(R Z5119 u78 78),Z1554,Z1554⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5664 u27 27),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3255,(R Z7004 u30 30),Z3255,Z3255⟩⟩,⟨⟨Z906,Z4773,Z906,Z906⟩,⟨(R u43 Z1793 43),(R (R Z5227 u23 23) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2529 49),Z5816,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,(R (R (R Z7362 u16 16) u30 30) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R Z7399 u88 88),(R u65 Z21 65)⟩,⟨Z982,(R (R Z4818 u23 23) u87 87),Z982,Z982⟩,⟨Z1869,Z5261,Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z6024,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z187,Z3882,(R Z7599 u30 30),Z187⟩,⟨Z1128,Z4935,Z1128,Z1128⟩,⟨Z2025,(R (R (R Z5419 u23 23) u27 27) u87 87),Z2025,Z2025⟩,⟨(R Z2839 u87 87),(R Z6464 u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z357,Z4278,(R Z7788 u30 30),Z357⟩,⟨(R Z1408 u92 92),(R Z5060 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2202,(R (R Z5550 u23 23) u87 87),Z2202,Z2202⟩,⟨Z3105,(R Z6844 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4572,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1608,(R Z5149 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2328 109),Z5710,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3390,(R (R Z7294 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R Z7429 u88 88),(R u1 Z41 1)⟩,⟨Z999,(R Z4844 u27 27),Z999,Z999⟩,⟨Z1890,Z5287,Z1890,Z1890⟩,⟨Z2681,(R (R Z6244 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z231 65),Z4062,(R (R Z7654 u30 30) u88 88),(R u65 Z231 65)⟩,⟨(R u56 Z1216 56),Z4960,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2051,Z5441,Z2051,Z2051⟩,⟨(R u49 Z2902 49),(R Z6574 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4375 u23 23) u27 27) u87 87),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1492,(R Z5080 u78 78),Z1492,Z1492⟩,⟨(R u107 Z2229 107),(R (R Z5580 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3153,(R (R Z6921 u16 16) u80 80),Z3153,Z3153⟩⟩,⟨⟨(R (R (R Z696 u10 10) u30 30) u46 46),Z4708,(R (R (R Z696 u10 10) u30 30) u46 46),(R (R (R Z696 u10 10) u30 30) u46 46)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5182 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2435,Z5742,Z2435,Z2435⟩,⟨Z3462,(R (R Z7316 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R Z7451 u92 92),(R u1 Z100 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4871,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1965 u46 46),(R (R Z5333 u23 23) u87 87),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2731,(R (R Z6284 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z273,(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z7694 u92 92),Z273⟩,⟨Z1290,(R Z4992 u27 27),Z1290,Z1290⟩,⟨(R u56 Z2068 56),Z5502,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2979,Z6692,Z2979,Z2979⟩⟩,⟨⟨(R u74 Z505 74),(R (R Z4404 u23 23) u87 87),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1510,(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),Z1510,Z1510⟩,⟨(R u43 Z2247 43),Z5642,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3209,Z6967,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1769,Z5211,Z1769,Z1769⟩,⟨(R u113 Z2513 113),Z5774,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3519,(R (R (R Z7343 u16 16) u80 80) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z161,Z3842,(R Z7512 u92 92),Z161⟩,⟨Z1093,(R Z4912 u78 78),Z1093,Z1093⟩,⟨Z1987,Z5368,Z1987,Z1987⟩,⟨(R Z2782 u120 120),Z6342,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z328,Z4204,(R Z7752 u92 92),Z328⟩,⟨(R (R Z1333 u10 10) u30 30),Z5015,(R (R Z1333 u10 10) u30 30),(R (R Z1333 u10 10) u30 30)⟩,⟨(R Z2101 u120 120),(R (R (R Z5530 u23 23) u27 27) u87 87),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R (R Z3021 u27 27) u60 60),(R (R Z6776 u16 16) u80 80),(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4494 u27 27),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1566 u78 78),(R Z5126 u78 78),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z5670 u27 27),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7053 u16 16) u80 80),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z922,Z4777,Z922,Z922⟩,⟨(R u107 Z1827 107),(R (R Z5233 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z5837,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3609,(R (R (R Z7366 u16 16) u30 30) u80 80),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,Z7405,(R u65 Z25 65)⟩,⟨Z986,(R (R Z4825 u23 23) u87 87),Z986,Z986⟩,⟨Z1876,Z5267,Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R Z6068 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z191,Z3886,(R (R Z7633 u88 88) u92 92),Z191⟩,⟨Z1138,Z4942,Z1138,Z1138⟩,⟨Z2032,(R (R Z5423 u23 23) u87 87),Z2032,Z2032⟩,⟨(R u56 Z2846 56),(R Z6496 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z365,Z4310,Z7813,Z365⟩,⟨Z1412,(R Z5064 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2214 43),(R (R Z5558 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3117 45),(R Z6851 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z627 45),Z4588,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1617,(R Z5155 u78 78),Z1617,Z1617⟩,⟨(R u109 Z2360 109),Z5718,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3397,(R (R (R Z7298 u16 16) u30 30) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3716,Z7437,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1003,Z4850,Z1003,Z1003⟩,⟨(R u109 Z1918 109),Z5296,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2693 49),(R (R (R Z6254 u16 16) u80 80) u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4074 u27 27),(R Z7660 u88 88),(R u65 Z239 65)⟩,⟨(R u56 Z1220 56),(R (R Z4966 u23 23) u87 87),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2055 56),(R Z5447 u27 27),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2942,(R Z6585 u30 30),Z2942,Z2942⟩⟩,⟨⟨Z406,(R (R Z4379 u23 23) u87 87),Z406,Z406⟩,⟨Z1496,(R Z5086 u78 78),Z1496,Z1496⟩,⟨(R u107 Z2234 107),(R Z5590 u27 27),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z6926 u16 16) u80 80),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4737 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R Z5194 u23 23) u87 87),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5754,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3467,(R (R Z7327 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R Z7457 u30 30),(R u65 Z118 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4882,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1972,(R (R Z5339 u23 23) u87 87),Z1972,Z1972⟩,⟨(R u56 Z2748 56),(R Z6304 u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z285,(R Z4152 u78 78),Z7708,Z285⟩,⟨Z1299,(R Z5000 u27 27),Z1299,Z1299⟩,⟨Z2079,(R (R Z5512 u23 23) u87 87),Z2079,Z2079⟩,⟨(R u124 Z2985 124),(R Z6719 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4420 u23 23) u87 87),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1516,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1516,Z1516⟩,⟨(R u107 Z2270 107),(R Z5653 u27 27),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3235 u64 64),(R Z6982 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4763 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,Z5217,Z1774,Z1774⟩,⟨(R u113 Z2517 113),Z5788,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,(R (R Z7351 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z174,Z3861,(R Z7529 u92 92),Z174⟩,⟨Z1098,(R Z4919 u78 78),Z1098,Z1098⟩,⟨Z1991,Z5374,Z1991,Z1991⟩,⟨Z2787,(R Z6368 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z335,Z4216,(R Z7764 u92 92),Z335⟩,⟨(R u74 Z1341 74),Z5028,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5534 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6783 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4511 u27 27),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1571 u78 78),(R (R Z5130 u27 27) u78 78),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2316 109),(R Z5679 u27 27),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7064 u16 16) u80 80),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z927,(R (R Z4785 u23 23) u87 87),Z927,Z927⟩,⟨Z1837,(R Z5247 u27 27),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z5855,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3616,(R (R Z7371 u16 16) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,(R Z7413 u92 92),(R u65 Z29 65)⟩,⟨Z991,Z4833,Z991,Z991⟩,⟨Z1880,Z5271,Z1880,Z1880⟩,⟨(R u56 Z2647 56),Z6144,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4004 u27 27),(R (R Z7644 u88 88) u92 92),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),Z4950,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2041,(R (R Z5429 u23 23) u87 87),Z2041,Z2041⟩,⟨(R u56 Z2853 56),(R Z6540 u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z377 u16 16),Z4364,Z7843,(R Z377 u16 16)⟩,⟨Z1430,(R Z5068 u78 78),Z1430,Z1430⟩,⟨(R u43 Z2221 43),(R (R Z5566 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u109 Z3137 109),Z6887,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4648,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1622 u87 87),(R Z5164 u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5724,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3434,(R (R Z7302 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,Z7442,(R u65 Z67 65)⟩,⟨Z1007,Z4858,Z1007,Z1007⟩,⟨(R u109 Z1931 109),Z5305,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z261,Z4084,(R Z7675 u88 88),Z261⟩,⟨(R Z1276 u27 27),(R (R Z4970 u23 23) u87 87),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u56 Z2059 56),Z5459,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2963,Z6608,Z2963,Z2963⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4388 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R (R Z5090 u27 27) u78 78),Z1500,Z1500⟩,⟨(R u107 Z2238 107),Z5603,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z3188 128),Z6935,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z761,Z4750,Z761,Z761⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5199,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z5760,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,(R (R (R (R Z7334 u16 16) u30 30) u80 80) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,Z7484,(R u65 Z128 65)⟩,⟨(R Z1068 u23 23),Z4897,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1979,(R Z5356 u27 27),Z1979,Z1979⟩,⟨Z2768,(R Z6312 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z294 u78 78),(R Z4166 u78 78),(R (R Z7735 u30 30) u92 92),(R Z294 u78 78)⟩,⟨Z1305,Z5004,Z1305,Z1305⟩,⟨Z2086,(R (R Z5520 u23 23) u87 87),Z2086,Z2086⟩,⟨Z2989,(R Z6739 u30 30),Z2989,Z2989⟩⟩,⟨⟨(R u43 Z516 43),(R Z4472 u27 27),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1547,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1547,Z1547⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5658 u27 27),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u128 Z3241 128),(R Z6997 u92 92),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z883,Z4769,Z883,Z883⟩,⟨Z1781,(R (R (R Z5223 u23 23) u27 27) u87 87),Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z5796,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3557,(R (R (R Z7357 u16 16) u80 80) u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z178,Z3874,(R (R Z7568 u88 88) u92 92),Z178⟩,⟨Z1105,(R Z4925 u27 27),Z1105,Z1105⟩,⟨Z1995,Z5381,Z1995,Z1995⟩,⟨Z2804,(R Z6416 u30 30),Z2804,Z2804⟩⟩,⟨⟨Z348,Z4246,(R Z7771 u30 30),Z348⟩,⟨(R u74 Z1352 74),Z5042,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2176 u46 46),(R (R Z5540 u23 23) u87 87),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u107 Z3044 107),(R Z6796 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z573,Z4550,Z573,Z573⟩,⟨Z1582,(R (R Z5137 u27 27) u78 78),Z1582,Z1582⟩,⟨(R u109 Z2320 109),(R Z5691 u27 27),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,(R Z7112 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z934,(R (R Z4799 u23 23) u87 87),Z934,Z934⟩,⟨Z1853,(R Z5251 u27 27),Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R (R Z5968 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3620,(R (R Z7383 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R (R Z7389 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z970,(R (R Z4815 u23 23) u87 87),Z970,Z970⟩,⟨Z1863,Z5258,Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R Z5996 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z184,Z3879,Z7586,Z184⟩,⟨(R Z1121 u30 30),Z4930,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2020,Z5411,Z2020,Z2020⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z6456 u88 88) u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z353,(R Z4266 u27 27),(R Z7783 u30 30),Z353⟩,⟨Z1403,(R Z5057 u78 78),Z1403,Z1403⟩,⟨(R u74 Z2199 74),(R (R Z5545 u23 23) u87 87),(R u74 Z2199 74),(R u74 Z2199 74)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z6826 u88 88),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z4560,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1601,(R Z5143 u78 78),Z1601,Z1601⟩,⟨(R u109 Z2325 109),(R Z5701 u27 27),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3372,Z7155,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R (R Z7424 u88 88) u92 92),(R u1 Z36 1)⟩,⟨Z996,(R Z4840 u27 27),Z996,Z996⟩,⟨Z1887,Z5279,Z1887,Z1887⟩,⟨(R u124 Z2669 124),(R (R Z6238 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4050 u78 78),(R (R Z7650 u88 88) u92 92),(R u65 Z225 65)⟩,⟨(R Z1147 u88 88),Z4957,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2048,Z5435,Z2048,Z2048⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6562 u92 92),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z386,(R (R Z4372 u23 23) u87 87),Z386,Z386⟩,⟨(R Z1489 u30 30),(R Z5077 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2226 107),(R (R Z5575 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3147 109),(R (R Z6917 u16 16) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R (R Z693 u10 10) u16 16) u46 46),Z4702,(R (R (R Z693 u10 10) u16 16) u46 46),(R (R (R Z693 u10 10) u16 16) u46 46)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5173 u78 78),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5736,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3456,(R (R (R Z7310 u16 16) u80 80) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R Z7448 u92 92),Z88⟩,⟨Z1025,Z4866,Z1025,Z1025⟩,⟨Z1956,(R (R (R Z5328 u23 23) u27 27) u87 87),Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R (R Z6278 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z269,Z4120,(R Z7689 u92 92),Z269⟩,⟨Z1284,(R (R Z4977 u23 23) u87 87),Z1284,Z1284⟩,⟨(R u56 Z2065 56),Z5489,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u124 Z2975 124),Z6676,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4401 u23 23) u87 87),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1506,(R Z5100 u78 78),Z1506,Z1506⟩,⟨(R u43 Z2243 43),Z5624,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 Z3199 128),Z6944,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4755 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1755,(R (R Z5208 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z5769,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3505,(R (R (R Z7339 u16 16) u80 80) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3829,(R Z7507 u88 88),Z158⟩,⟨(R Z1089 u87 87),(R (R Z4909 u27 27) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1984,Z5364,Z1984,Z1984⟩,⟨Z2779,Z6332,Z2779,Z2779⟩⟩,⟨⟨Z300,(R (R Z4198 u23 23) u87 87),(R Z7744 u92 92),Z300⟩,⟨Z1316,Z5011,Z1316,Z1316⟩,⟨(R Z2098 u120 120),(R (R (R Z5525 u23 23) u27 27) u87 87),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2999,(R (R Z6771 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z542 107),(R Z4486 u27 27),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1556,(R Z5120 u78 78),Z1556,Z1556⟩,⟨(R u45 Z2309 45),(R Z5665 u27 27),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3263,(R Z7005 u30 30),Z3263,Z3263⟩⟩,⟨⟨Z907,Z4774,Z907,Z907⟩,⟨(R u107 Z1815 107),(R (R Z5228 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z5818,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,(R (R (R Z7363 u16 16) u30 30) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,Z7400,(R u65 Z22 65)⟩,⟨(R Z983 u87 87),(R (R Z4820 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1870,Z5262,Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R (R Z6040 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z188,Z3883,(R Z7600 u30 30),Z188⟩,⟨Z1129,Z4936,Z1129,Z1129⟩,⟨Z2026,(R (R Z5420 u23 23) u87 87),Z2026,Z2026⟩,⟨(R u56 Z2841 56),(R Z6470 u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z359,Z4282,(R Z7791 u30 30),Z359⟩,⟨(R Z1409 u92 92),(R (R Z5061 u27 27) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2210 43),(R (R Z5551 u23 23) u87 87),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3108 45),(R Z6846 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z618,Z4582,Z618,Z618⟩,⟨Z1610,(R Z5150 u78 78),Z1610,Z1610⟩,⟨(R u109 Z2356 109),Z5712,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3392,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7430 u88 88),(R u1 Z42 1)⟩,⟨Z1000,(R Z4847 u27 27),Z1000,Z1000⟩,⟨(R u45 Z1892 45),Z5290,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),(R (R (R Z6246 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4065 u23 23) u87 87),(R (R Z7655 u30 30) u88 88),(R u65 Z232 65)⟩,⟨(R u56 Z1217 56),Z4961,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2052 56),Z5442,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2924 113),(R Z6576 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z4376 u23 23) u27 27) u87 87),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1493,(R Z5081 u78 78),Z1493,Z1493⟩,⟨(R u107 Z2230 107),(R (R Z5586 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3158,(R (R (R Z6922 u16 16) u80 80) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R (R (R (R Z697 u10 10) u16 16) u30 30) u46 46),Z4730,(R (R (R (R Z697 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z697 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5185 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2456 u46 46) u64 64),Z5746,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3463,(R (R Z7317 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R Z7454 u30 30),(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),Z4875,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1967 u46 46),(R (R Z5334 u23 23) u87 87),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2734,(R (R Z6288 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z276,(R (R Z4142 u27 27) u78 78),(R Z7697 u30 30),Z276⟩,⟨Z1292,(R Z4993 u27 27),Z1292,Z1292⟩,⟨(R u56 Z2069 56),(R (R (R Z5509 u23 23) u27 27) u87 87),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2982,Z6696,Z2982,Z2982⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R (R Z4414 u23 23) u87 87),(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨Z1513,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1513,Z1513⟩,⟨(R u43 Z2249 43),Z5645,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3211,(R (R Z6973 u30 30) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,Z5214,Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z5777,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3521,(R (R (R Z7344 u16 16) u30 30) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z164,Z3847,(R (R Z7522 u30 30) u92 92),Z164⟩,⟨(R Z1094 u87 87),(R Z4913 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1988,Z5371,Z1988,Z1988⟩,⟨(R Z2783 u120 120),Z6344,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z330,(R Z4206 u27 27),(R Z7754 u92 92),Z330⟩,⟨Z1338,Z5016,Z1338,Z1338⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5531 u23 23) u27 27) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6779,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4496 u27 27),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1568 u78 78),(R (R Z5127 u27 27) u78 78),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2313 109),(R Z5671 u27 27),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R (R Z7056 u16 16) u80 80) u88 88),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z923,Z4779,Z923,Z923⟩,⟨(R u107 Z1828 107),(R (R Z5234 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z5845,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3613,(R (R (R Z7367 u16 16) u30 30) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,Z7406,(R u65 Z26 65)⟩,⟨(R Z988 u87 87),Z4827,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1877,Z5268,Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R (R Z6108 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z192,Z3976,(R Z7635 u88 88),Z192⟩,⟨Z1139,Z4943,Z1139,Z1139⟩,⟨Z2034,(R (R Z5424 u23 23) u87 87),Z2034,Z2034⟩,⟨(R u56 Z2847 56),Z6526,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z366,Z4318,Z7833,Z366⟩,⟨Z1424,(R Z5065 u78 78),Z1424,Z1424⟩,⟨(R u43 Z2216 43),(R (R Z5560 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3119 45),(R Z6852 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u45 Z628 45),Z4604,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1619 u87 87),(R Z5156 u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2361 109),Z5719,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3399,(R (R Z7299 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,Z7438,(R u65 Z64 65)⟩,⟨Z1004,Z4851,Z1004,Z1004⟩,⟨(R u109 Z1924 109),Z5297,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),(R (R (R Z6256 u16 16) u80 80) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z244,(R Z4076 u27 27),(R Z7665 u88 88),Z244⟩,⟨(R u56 Z1221 56),(R (R (R Z4967 u23 23) u27 27) u87 87),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2056,(R Z5448 u27 27),Z2056,Z2056⟩,⟨Z2946,(R Z6586 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4380 u23 23) u87 87),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1497,(R Z5087 u78 78),Z1497,Z1497⟩,⟨(R u107 Z2235 107),(R Z5591 u27 27),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z6928 u16 16) u80 80),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4739 u27 27),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5196 u27 27),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 Z2475 128),Z5755,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3488,(R (R Z7328 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R Z7458 u30 30),(R u65 Z125 65)⟩,⟨Z1042,Z4884,Z1042,Z1042⟩,⟨Z1973,(R Z5340 u27 27),Z1973,Z1973⟩,⟨(R u56 Z2749 56),Z6306,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z286,(R Z4156 u78 78),Z7716,Z286⟩,⟨Z1301,(R Z5001 u27 27),Z1301,Z1301⟩,⟨Z2080,(R (R Z5515 u23 23) u87 87),Z2080,Z2080⟩,⟨(R u124 Z2986 124),(R (R Z6732 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R Z4422 u27 27),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1517,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1517,Z1517⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5654 u27 27),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z3236 u64 64),(R Z6983 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4766 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,Z5220,Z1775,Z1775⟩,⟨(R u113 Z2518 113),Z5789,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3546,(R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z175,Z3866,(R Z7533 u30 30),Z175⟩,⟨Z1099,(R Z4920 u78 78),Z1099,Z1099⟩,⟨Z1992,Z5375,Z1992,Z1992⟩,⟨(R u56 Z2789 56),Z6372,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z341,Z4220,(R Z7766 u92 92),Z341⟩,⟨(R u74 Z1343 74),Z5034,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5535 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3037 107),(R Z6784 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4512 u27 27),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1572,(R (R Z5131 u27 27) u78 78),Z1572,Z1572⟩,⟨(R u109 Z2317 109),(R Z5682 u27 27),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R (R Z7065 u16 16) u80 80),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z930,(R Z4787 u27 27),Z930,Z930⟩,⟨Z1841,(R Z5248 u27 27),Z1841,Z1841⟩,⟨(R u113 Z2554 113),Z5856,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3617,(R (R Z7373 u16 16) u80 80),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3680,(R Z7414 u30 30),(R u65 Z30 65)⟩,⟨Z992,Z4836,Z992,Z992⟩,⟨Z1882,Z5272,Z1882,Z1882⟩,⟨(R Z2652 u60 60),Z6148,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4010,(R (R Z7646 u88 88) u92 92),(R u1 Z200 1)⟩,⟨(R Z1143 u88 88),(R (R Z4952 u23 23) u87 87),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2043,(R (R Z5430 u23 23) u87 87),Z2043,Z2043⟩,⟨(R u56 Z2856 56),(R Z6548 u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4368,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1437 u27 27) u60 60),(R Z5071 u78 78),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u43 Z2222 43),(R (R Z5567 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3139 109),(R Z6889 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 Z660 109),Z4656,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1623 u87 87),(R Z5165 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5727,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3451,(R (R Z7303 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R (R Z7444 u30 30) u92 92),(R u65 Z68 65)⟩,⟨Z1008,Z4859,Z1008,Z1008⟩,⟨(R u109 Z1936 109),Z5306,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2713 113),(R (R Z6264 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z262,Z4092,(R Z7678 u88 88),Z262⟩,⟨(R Z1278 u27 27),(R (R Z4971 u23 23) u87 87),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2060,Z5463,Z2060,Z2060⟩,⟨Z2964,Z6624,Z2964,Z2964⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4390 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1501,(R Z5091 u78 78),Z1501,Z1501⟩,⟨(R u107 Z2239 107),Z5606,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3191,(R Z6936 u92 92),Z3191,Z3191⟩⟩,⟨⟨Z764,(R Z4751 u78 78),Z764,Z764⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5202,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),Z5761,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3496,(R (R (R Z7335 u16 16) u80 80) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,Z7486,(R u65 Z130 65)⟩,⟨Z1076,Z4903,Z1076,Z1076⟩,⟨Z1980,(R Z5358 u27 27),Z1980,Z1980⟩,⟨Z2769,(R Z6314 u30 30),Z2769,Z2769⟩⟩,⟨⟨(R Z295 u78 78),(R Z4172 u78 78),(R (R Z7736 u30 30) u92 92),(R Z295 u78 78)⟩,⟨Z1306,Z5005,Z1306,Z1306⟩,⟨Z2088,(R (R (R Z5521 u23 23) u27 27) u87 87),Z2088,Z2088⟩,⟨Z2990,Z6745,Z2990,Z2990⟩⟩,⟨⟨(R u43 Z519 43),(R Z4474 u27 27),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1549,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1549,Z1549⟩,⟨(R u107 Z2275 107),(R Z5661 u27 27),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 Z3242 128),(R Z6999 u92 92),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z894,(R (R Z4770 u23 23) u87 87),Z894,Z894⟩,⟨Z1782,(R (R Z5224 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z5797,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,(R (R (R Z7358 u16 16) u80 80) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z179,Z3875,(R (R Z7569 u30 30) u88 88),Z179⟩,⟨Z1107,Z4926,Z1107,Z1107⟩,⟨Z1996,Z5389,Z1996,Z1996⟩,⟨Z2827,Z6424,Z2827,Z2827⟩⟩,⟨⟨(R Z349 u87 87),Z4248,(R Z7773 u30 30),(R Z349 u87 87)⟩,⟨(R u74 Z1353 74),Z5045,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2177 u10 10) u46 46),(R (R Z5541 u23 23) u87 87),(R (R Z2177 u10 10) u46 46),(R (R Z2177 u10 10) u46 46)⟩,⟨(R u107 Z3045 107),Z6801,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4552,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1588,(R Z5138 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2321 109),(R Z5692 u27 27),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R Z7114 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z936,(R Z4801 u27 27),Z936,Z936⟩,⟨Z1858,(R Z5252 u27 27),Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z5972,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3633,(R (R Z7384 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36752 ok36752)
