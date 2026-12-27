import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s26015 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 7527109350565335220276) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 16375906340) (lf 1630279) (lf 1630279)) (lf 7315693605)) (node (node (lf 2885787659) (lf 918844288233209928) (lf 2885787659) (lf 2885787659)) (node (lf 16040419495) (lf 14966669354) (lf 16040419495) (lf 16040419495)) (node (lf 8707854107422429315212) (lf 130857453863016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449927759)) (node (node (lf 114908697043081) (lf 810731499300388888) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702859460757) (lf 134155989573736) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206549) (lf 1099005863836581930) (lf 134705007206549) (lf 134705007206549)) (lf 208915397443676)) (node (node (lf 10671579283) (lf 109964048269376) (lf 10671579283) (lf 10671579283)) (node (lf 12953575611) (lf 8707655913298387664908) (lf 12953575611) (lf 12953575611)) (node (lf 2056403) (lf 1062977068025610344) (lf 2056403) (lf 2056403)) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 7822320309438543102010) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 114360618450986) (lf 114912455614661) (lf 114912455614661)) (lf 16577798375)) (node (node (lf 95117487743115) (lf 94567664025616) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416605713) (lf 950350791846445092) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125265038) (lf 1098971778572959780) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7315726385)) (node (node (lf 46730922074117) (lf 7822347312344609701912) (lf 46730922074117) (lf 46730922074117)) (node (lf 855785096216887446) (lf 16375676936) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 974871) (lf 1062952877964492848) (lf 974871) (lf 974871)) (lf 9445881521099733975230)) (node (node (lf 303139) (lf 123159127523406) (lf 303139) (lf 303139)) (node (lf 1564831) (lf 101164599672846) (lf 1564831) (lf 1564831)) (node (lf 123160135106764) (lf 140753864867950) (lf 123160135106764) (lf 123160135106764)) (lf 3506497))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 8265096218100487585864) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 129754318340146) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108541542600)) (node (node (lf 43432789794823) (lf 954842291477217296) (lf 43432789794823) (lf 43432789794823)) (node (lf 92487031319405306755432466) (lf 1071972720931880998) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436448785) (lf 1153022670682914852) (lf 5436448785) (lf 5436448785)) (lf 134706416615604)) (node (node (lf 10671562903) (lf 12482723880) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 140750105935880) (lf 12416622745) (lf 12416622745)) (node (lf 6510288981) (lf 134153036513330) (lf 6510288981) (lf 6510288981)) (lf 3547567)) (node (node (lf 125906229502117) (lf 918833285130780712) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 17181081620) (lf 141300197744817) (lf 141300197744817)) (lf 141302345441489) (lf 3359055))) (node (node (node (lf 40134926016521) (lf 13423108168) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707655931444491223180) (lf 134154579722254) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 1999036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 893035)) (node (node (lf 1187857) (lf 8265069165716397735952) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 1071972722139840568) (lf 101716973740197) (lf 101716973740197)) (node (lf 941365585509941392) (lf 140753864278054) (lf 941365585509941392) (lf 941365585509941392)) (lf 206716105719864)) (node (node (lf 10330573028832560988168) (lf 139649520484396) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227824150619963546) (lf 6272631652368769122316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761931) (lf 1098992670636376120) (lf 761931) (lf 761931)) (lf 3473695)) (node (node (lf 22542605918217) (lf 927853678659469352) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 134153036267540) (lf 46734412161093) (lf 46734412161093)) (lf 1876131) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 9371810779537410097204) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 12617826342) (lf 13490512007) (lf 13490512007)) (lf 15638241477)) (node (node (lf 11476770955) (lf 927853686511222860) (lf 11476770955) (lf 11476770955)) (node (lf 16040583335) (lf 14161477688) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465358) (lf 16376496236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040943823)) (node (node (lf 7674638247921714299016) (lf 1143997876691861528) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9002857884217955877012) (lf 17181868243) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 6789203556619568693296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 25502253148)) (node (node (lf 12550627467) (lf 123158187999296) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 1098976175008923660) (lf 1581247) (lf 1581247)) (node (lf 2056347) (lf 17181868220) (lf 2056347) (lf 2056347)) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 7822320312737077985344) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 101166881374256) (lf 128106595147913) (lf 128106595147913)) (lf 16040911047)) (node (node (lf 112709673787525) (lf 109960827043856) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362477609) (lf 950363985986175012) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412365) (lf 846773497975144484) (lf 53331750412365) (lf 53331750412365)) (lf 1657385143260479536)) (node (node (lf 99516071190675) (lf 94568603549726) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974287171734) (lf 846766899026231304) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1777815) (lf 8707800048277673082928) (lf 1777815) (lf 1777815)) (lf 141304358772929)) (node (node (lf 1351843) (lf 139653010145376) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 129751902421006) (lf 1581121) (lf 1581121)) (lf 778271) (lf 3227973))) (node (node (node (lf 9597689991) (lf 1335336) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511141) (lf 950340894362599432) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 104465953177656) (lf 5302231115) (lf 5302231115)) (lf 7449960491)) (node (node (lf 87420906365063) (lf 6862999522521609830416) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816485367955) (lf 1062965522348212272) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510223377) (lf 7674728330355460833316) (lf 6510223377) (lf 6510223377)) (lf 134705476960436)) (node (node (lf 1237139) (lf 13825065000) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 78074720927756) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 1153052358436831282) (lf 6510288969) (lf 6510288969)) (lf 3440913)) (node (node (lf 1026915284114751620) (lf 900822184887795752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197695665) (lf 1153011674492731412) (lf 141300197695665) (lf 141300197695665)) (lf 1153045214564942032) (lf 3490127))) (node (node (node (lf 110511187370119) (lf 13826023502) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879669927) (lf 950360686377500692) (lf 11879669927) (lf 11879669927)) (node (lf 130305886871693) (lf 127556100358206) (lf 130305886871693) (lf 130305886871693)) (lf 7315497005)) (node (node (lf 26939175854089) (lf 94568200896536) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702859460787) (lf 116011631607876) (lf 134702859460787) (lf 134702859460787)) (node (lf 696403) (lf 1098975077510545450) (lf 696403) (lf 696403)) (lf 2056315)) (node (node (lf 101715094446217) (lf 112162266251316) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399665325) (lf 8707601870102859120652) (lf 103916399665325) (lf 103916399665325)) (node (lf 1007699) (lf 8781713129760258621496) (lf 1007699) (lf 1007699)) (lf 3195173)) (node (node (lf 57727649128487) (lf 1144027563506122792) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 1153051256911921172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892515) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 7600977391653600460852) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 40136939708425) (lf 129753513033766) (lf 40136939708425) (lf 40136939708425)) (lf 15906676901)) (node (node (lf 13624270987) (lf 5829855753602429288464) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176731369638) (lf 15839420524) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405666967695) (lf 2097396) (lf 131405666967695) (lf 131405666967695)) (lf 1144045712696983758)) (node (node (lf 3422724115) (lf 9371720692151699734552) (lf 3422724115) (lf 3422724115)) (node (lf 12416606359) (lf 90169080578056) (lf 12416606359) (lf 12416606359)) (node (lf 729159) (lf 846777896827027504) (lf 729159) (lf 729159)) (lf 14093884496544365527102)) (node (node (lf 10551960982613777399830) (lf 116561655005256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 1153022669072302092) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 1153049061915164752) (lf 6510321741) (lf 6510321741)) (lf 3309875))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 8265069192104676802624) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502109321) (lf 114361021104176) (lf 119310502109321) (lf 119310502109321)) (lf 9076870068535266164902)) (node (node (lf 918813498284261508) (lf 123154966773776) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953460909) (lf 134154579902500) (lf 12953460909) (lf 12953460909)) (node (lf 5436465225) (lf 1153018272636338212) (lf 5436465225) (lf 5436465225)) (lf 16577896691)) (node (node (lf 117110136316053) (lf 109961766567966) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 8560036922513145774088) (lf 4362543157) (lf 4362543157)) (node (lf 1827015) (lf 1099005864239235120) (lf 1827015) (lf 1827015)) (lf 141304291655872)) (node (node (lf 1351717) (lf 7822194193255813709854) (lf 1351717) (lf 1351717)) (node (lf 175926223028272) (lf 1153051256509267982) (lf 175926223028272) (lf 175926223028272)) (lf 1826975) (lf 3408201))) (node (node (node (lf 10134610055) (lf 12080930868) (lf 10134610055) (lf 10134610055)) (node (lf 130304812916909) (lf 116011094343692) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 130854232637496) (lf 13893197963) (lf 13893197963)) (lf 15906726059)) (node (node (lf 113810124972175) (lf 7600896307069098344464) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929061900174174208146) (lf 1071972721737187378) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573321) (lf 1153049058962374692) (lf 123709085573321) (lf 123709085573321)) (lf 974951)) (node (node (lf 1253401) (lf 98967589650476) (lf 1253401) (lf 1253401)) (node (lf 103916399648939) (lf 96766418878476) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973286937) (lf 1044938479991849016) (lf 5973286937) (lf 5973286937)) (lf 3408153)) (node (node (lf 1324080283297005574) (lf 900825483422728232) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1153027620231151792) (lf 1098975076034150420) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 942181) (lf 3473749))) (node (node (node (lf 110511187435657) (lf 14228676692) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819243175) (lf 1044951121959649300) (lf 12819243175) (lf 12819243175)) (node (lf 130306155323533) (lf 17181425726) (lf 130306155323533) (lf 130306155323533)) (lf 130307833233612)) (node (node (lf 44533509398541) (lf 109961363914776) (lf 44533509398541) (lf 44533509398541)) (node (lf 103916265447589) (lf 16376291516) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728707) (lf 8707691958588081111082) (lf 1728707) (lf 1728707)) (lf 1007675)) (node (node (lf 828746454143238280) (lf 139650057355316) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916332548268) (lf 6789167508031340363788) (lf 103916332548268) (lf 103916332548268)) (node (lf 1007643) (lf 936853188714823742) (lf 1007643) (lf 1007643)) (lf 3162407)) (node (node (lf 31339370061861) (lf 7600869300864496861228) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377215173) (lf 96768029491236) (lf 125908377215173) (lf 125908377215173)) (lf 1990851) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 102815948431499) (lf 9371954894725486215220) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877828) (lf 96768432144426) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1892455)) (node (node (lf 1155085) (lf 7822104113566684741648) (lf 1155085) (lf 1155085)) (node (lf 1071961176328683662) (lf 1999071) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405532684431) (lf 6494019616045590200356) (lf 131405532684431) (lf 131405532684431)) (lf 7449944145)) (node (node (lf 12013756563) (lf 7600923333064909127704) (lf 12013756563) (lf 12013756563)) (node (lf 16577454265) (lf 104462731952136) (lf 16577454265) (lf 16577454265)) (node (lf 679959) (lf 1098979475959775280) (lf 679959) (lf 679959)) (lf 141304358985919)) (node (node (lf 999903581552459926) (lf 116561923440716) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325179) (lf 1099008060846604300) (lf 17114325179) (lf 17114325179)) (node (lf 761933) (lf 1153051262549065832) (lf 761933) (lf 761933)) (lf 3375425))) (node (node (node (lf 10000375941) (lf 837748699420712976) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 8265060189303468556360) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906121) (lf 16376004656) (lf 128107668906121) (lf 128107668906121)) (lf 7047028777)) (node (node (lf 918828891648401540) (lf 837748699420753936) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105564995944592) (lf 116011094556710) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436465169) (lf 846777896021721124) (lf 5436465169) (lf 5436465169)) (lf 9224480056519836713138)) (node (node (lf 954862087049461892) (lf 123155906297886) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543145) (lf 1153018270757289992) (lf 4362543145) (lf 4362543145)) (node (lf 1630359) (lf 140753864359984) (lf 1630359) (lf 1630359)) (lf 3285391)) (node (node (lf 88255274378863047984037892) (lf 8265069173412979130398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691421873) (lf 12617678868) (lf 106115691421873) (lf 106115691421873)) (lf 1585320401457348696) (lf 3539273))) (node (node (node (lf 7305658333200028598407) (lf 12885426211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 950350790370050062) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 13960183888) (lf 59928820162629) (lf 59928820162629)) (lf 16846250155)) (node (node (lf 10671480967) (lf 7822320286348798918672) (lf 10671480967) (lf 10671480967)) (node (lf 29140480991253) (lf 950363987328352312) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724066449) (lf 6789194543922755797030) (lf 114912724066449) (lf 114912724066449)) (lf 2089207)) (node (node (lf 10330428896601853558792) (lf 112161729380396) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001394393259) (lf 114358605185036) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368537) (lf 8707718987882426777656) (lf 14564368537) (lf 14564368537)) (lf 3522841)) (node (node (lf 1368199) (lf 927851479636181032) (lf 1368199) (lf 1368199)) (node (lf 1614019) (lf 1153019371074240532) (lf 1614019) (lf 1614019)) (lf 1892581) (lf 3424599))) (node (node (node (lf 900803497552822404) (lf 17047249022) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040583345) (lf 14161313828) (lf 16040583345) (lf 16040583345)) (node (lf 8707854109071898132676) (lf 129756331606096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1067481769849749676)) (node (node (lf 79724190736521) (lf 123155503644696) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 1071972722945146948) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200349672429731908) (lf 140750106214442) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 17114816699)) (node (node (lf 972878684850667656) (lf 113262180548666) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 69823350956091) (lf 1153014972490792972) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 936856487249707076) (lf 2056413) (lf 2056413)) (lf 3457321)) (node (node (lf 57728185999397) (lf 8265060173910305767468) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377182341) (lf 104464611000356) (lf 125908377182341) (lf 125908377182341)) (lf 1876069) (lf 3375473))))) (node (node (node (node (node (lf 90119) (lf 3506545) (lf 90119) (lf 90119)) (node (lf 57728185999369) (lf 7600896326860307644468) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 17181212708) (lf 5302198343) (lf 5302198343)) (lf 6778560549)) (node (node (lf 2885804043) (lf 927851487487967304) (lf 2885804043) (lf 2885804043)) (node (lf 16040583339) (lf 14161412144) (lf 16040583339) (lf 16040583339)) (node (lf 8707854109071898083468) (lf 16376463464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523735119)) (node (node (lf 114910844559501) (lf 864774695634141208) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322458773) (lf 1071986467847127148) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1099008062859870250) (lf 134704470204565) (lf 134704470204565)) (lf 25502367852)) (node (node (lf 10671579275) (lf 112163071557696) (lf 10671579275) (lf 10671579275)) (node (lf 12953575611) (lf 1098975075497279500) (lf 12953575611) (lf 12953575611)) (node (lf 1728667) (lf 134155989385320) (lf 1728667) (lf 1728667)) (lf 3260715))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 7822347331036307374138) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 129753781469226) (lf 110514274869385) (lf 110514274869385)) (lf 15638257863)) (node (node (lf 112709673787531) (lf 98965710602256) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362477613) (lf 950357388916310052) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092016033906830) (lf 1153014974101405732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7315529777)) (node (node (lf 46732801155093) (lf 8265096191712208519192) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974287270054) (lf 17180983304) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103367511432038938879508502) (lf 134153036496944) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9445881521099197104318)) (node (node (lf 319523) (lf 139651802185806) (lf 319523) (lf 319523)) (node (lf 2089151) (lf 12617629710) (lf 2089151) (lf 2089151)) (lf 794719) (lf 3522881))) (node (node (node (lf 13221798021) (lf 10940039198) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059277) (lf 8265069198701746569292) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443769480) (lf 16376021042) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638249672)) (node (node (lf 87420906365067) (lf 1008885487810969616) (lf 87420906365067) (lf 87420906365067)) (node (lf 12550840499) (lf 134154579918886) (lf 12550840499) (lf 12550840499)) (node (lf 6510223433) (lf 1062952877159186468) (lf 6510223433) (lf 6510223433)) (lf 134706416484532)) (node (node (lf 10268893319) (lf 12885426216) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 1153035862943596552) (lf 12953526425) (lf 12953526425)) (node (lf 5973385289) (lf 1153035865762168882) (lf 5973385289) (lf 5973385289)) (lf 3244301)) (node (node (lf 125905692565637) (lf 927840484519739432) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557171377) (lf 6493992585651732906004) (lf 106115557171377) (lf 106115557171377)) (lf 9445746397716005191888) (lf 3408207))) (node (node (node (lf 40134926082057) (lf 13423370312) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486540) (lf 140751649488910) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323595) (lf 2097340) (lf 130306155323595) (lf 130306155323595)) (lf 7315693645)) (node (node (lf 9346855575561) (lf 9371873810140984098832) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025331) (lf 134154580066360) (lf 134702591025331) (lf 134702591025331)) (node (lf 1008921229322190992) (lf 6789194546121779052586) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 206716105588792)) (node (node (lf 10330573028832560971784) (lf 102266661453876) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224227823600260169882) (lf 6493992581253686394892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007709) (lf 8707908139066776682552) (lf 1007709) (lf 1007709)) (lf 3490079)) (node (node (lf 57727112241189) (lf 1008918473160097832) (lf 57727112241189) (lf 57727112241189)) (node (lf 55530505183301) (lf 1153035863748902932) (lf 55530505183301) (lf 55530505183301)) (lf 1925351) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 10994520700901422022666) (lf 7527172400960118521908) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893165191) (lf 104464745218086) (lf 13893165191) (lf 13893165191)) (lf 15638241445)) (node (node (lf 13624254603) (lf 1144026468625399884) (lf 13624254603) (lf 13624254603)) (node (lf 16040386703) (lf 1728700) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929432590) (lf 17181802604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114718439)) (node (node (lf 936845489248256140) (lf 6641602569237720039448) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857885867424645268) (lf 17181868255) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 8707664940288851722288) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089087)) (node (node (lf 837756402512576650) (lf 139650862661696) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575583) (lf 846777894411108364) (lf 12953575583) (lf 12953575583)) (node (lf 9224371956932425629850) (lf 8707800055974254477374) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162419))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 8265042170506912530496) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013061) (lf 12617908272) (lf 119311039013061) (lf 119311039013061)) (lf 16040911015)) (node (node (lf 112711552868493) (lf 112159850332176) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670225) (lf 1044951123033391140) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 8560081973902582349860) (lf 5436465229) (lf 5436465229)) (lf 1657385143260282928)) (node (node (lf 117108257235091) (lf 98966650126366) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989973884518550) (lf 8560027915313891016712) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1728711) (lf 1098992670099505200) (lf 1728711) (lf 1728711)) (lf 17249059040)) (node (node (lf 1368227) (lf 864777994169024542) (lf 1368227) (lf 1368227)) (node (lf 35738356228145) (lf 17181032462) (lf 35738356228145) (lf 35738356228145)) (lf 1843423) (lf 3293509))) (node (node (node (lf 10134560903) (lf 1597480) (lf 10134560903) (lf 10134560903)) (node (lf 97318390243469) (lf 950360685572194312) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 114361557975096) (lf 13893214411) (lf 13893214411)) (lf 16040960235)) (node (node (lf 9731956871) (lf 7379508356586416799760) (lf 9731956871) (lf 9731956871)) (node (lf 12550824083) (lf 134154580000816) (lf 12550824083) (lf 12550824083)) (node (lf 114912858317001) (lf 8560172045895129923620) (lf 114912858317001) (lf 114912858317001)) (lf 2023543)) (node (node (lf 10671546503) (lf 14227767336) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 1098959682334261260) (lf 34638576115755) (lf 34638576115755)) (node (lf 794713) (lf 140753864376370) (lf 794713) (lf 794713)) (lf 3457297)) (node (node (lf 1026919682161262724) (lf 918836583665713192) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 869299194305118384) (lf 1098971777499217940) (lf 869299194305118384) (lf 869299194305118384)) (lf 1153045214564909264) (lf 3539279))) (node (node (node (lf 84122371432581) (lf 14227767331) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819243179) (lf 116011094409236) (lf 12819243179) (lf 12819243179)) (node (lf 130306155323589) (lf 129755123646526) (lf 130306155323589) (lf 130306155323589)) (lf 7315497005)) (node (node (lf 44531361898505) (lf 98966247473176) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 127557510332520) (lf 99517816152213) (lf 99517816152213)) (node (lf 942163) (lf 1153018273038991402) (lf 942163) (lf 942163)) (lf 1040507)) (node (node (lf 119307280490633) (lf 113261777895476) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115557138605) (lf 1098968478427414540) (lf 106115557138605) (lf 106115557138605)) (node (lf 679963) (lf 1099008063799394360) (lf 679963) (lf 679963)) (lf 3227941)) (node (node (lf 31338833174537) (lf 1008922871206674472) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 140753864130580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1990891) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 9371864822732938641460) (lf 12550774955) (lf 12550774955)) (node (lf 57729796874309) (lf 130853024677926) (lf 57729796874309) (lf 57729796874309)) (lf 16443547845)) (node (node (lf 11476885643) (lf 6862873421732043227152) (lf 11476885643) (lf 11476885643)) (node (lf 1071953479747289230) (lf 15839518828) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405532717255) (lf 6494001601647080685604) (lf 131405532717255) (lf 131405532717255)) (lf 7449976937)) (node (node (lf 10134659219) (lf 7084360455804573614104) (lf 10134659219) (lf 10134659219)) (node (lf 16577405107) (lf 96766150443016) (lf 16577405107) (lf 16577405107)) (node (lf 974937) (lf 7674674293757002055728) (lf 974937) (lf 974937)) (lf 115457101795695841518534718)) (node (node (lf 10551960982613777399822) (lf 123158724870216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117023) (lf 1062952875548573708) (lf 140200686117023) (lf 140200686117023)) (node (lf 794717) (lf 1099008065410007120) (lf 794717) (lf 794717)) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416781) (lf 8265096213702441074752) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 127555160834096) (lf 128106595131529) (lf 128106595131529)) (lf 1908841)) (node (node (lf 7527046280383705464964) (lf 139647641436176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 140751649669156) (lf 11879686289) (lf 11879686289)) (node (lf 44535523123217) (lf 8707664933691781955620) (lf 44535523123217) (lf 44535523123217)) (lf 16846332147)) (node (node (lf 117110136283269) (lf 112160789856286) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825639465) (lf 6789194527430081380360) (lf 3825639465) (lf 3825639465)) (node (lf 2023647) (lf 1153049059767681072) (lf 2023647) (lf 2023647)) (lf 141304291655872)) (node (node (lf 29140078370853) (lf 9371720695450234617886) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047669808) (lf 90169885884436) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1843297) (lf 3424585))) (node (node (node (lf 11208351879) (lf 13087703092) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577741) (lf 140752454778892) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634004080183119200394) (lf 16376070200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846282987)) (node (node (lf 13892722831) (lf 7822257235954015617040) (lf 13892722831) (lf 13892722831)) (node (lf 1482805) (lf 134154580017202) (lf 1482805) (lf 1482805)) (node (lf 114912858284177) (lf 1099008062457217060) (lf 114912858284177) (lf 114912858284177)) (lf 17114783987)) (node (node (lf 31337759301653) (lf 102266124582956) (lf 31337759301653) (lf 31337759301653)) (node (lf 103916399648923) (lf 101164465455116) (lf 103916399648923) (lf 103916399648923)) (node (lf 729113) (lf 1062952878501363768) (lf 729113) (lf 729113)) (lf 3424537)) (node (node (lf 1324114368224616482) (lf 954868679756480552) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1153027620231119024) (lf 1153018271562596372) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 876647) (lf 3490133))) (node (node (node (lf 684626317392527492) (lf 15033720928) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637135) (lf 1062965520469164052) (lf 11879637135) (lf 11879637135)) (node (lf 130306960629957) (lf 16376168516) (lf 130306960629957) (lf 130306960629957)) (lf 130307833233580)) (node (node (lf 44533509398537) (lf 112160387203096) (lf 44533509398537) (lf 44533509398537)) (node (lf 103916265447573) (lf 1062965523287736382) (lf 103916265447573) (lf 103916265447573)) (node (lf 1990867) (lf 1153022671085568042) (lf 1990867) (lf 1990867)) (lf 8523833403)) (node (node (lf 972861642219094152) (lf 105565599039546) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565801316524) (lf 846770197829599244) (lf 105565801316524) (lf 105565801316524)) (node (lf 104576584825608356753915930) (lf 1044939579771912254) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211559)) (node (node (lf 26940786647049) (lf 9371756731943835041836) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 97867541135396) (lf 117111478853765) (lf 117111478853765)) (lf 1990819) (lf 3539297)))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 7379562422871689527354) (lf 12550758539) (lf 12550758539)) (node (lf 99135754527523827993837576) (lf 101166478721066) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7047274535)) (node (node (lf 42334217707533) (lf 9371630615761105649680) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 2097235) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 6789167521225479897124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449944113)) (node (node (lf 7748434236364146507923) (lf 7822320290746845429784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416508055) (lf 114358336749576) (lf 12416508055) (lf 12416508055)) (node (lf 778263) (lf 1153022671488221232) (lf 778263) (lf 778263)) (lf 141304358953199)) (node (node (lf 999903581552459918) (lf 123158993305676) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819325087) (lf 1153051256375050252) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 140753864818792) (lf 15101305045) (lf 15101305045)) (lf 3408193))) (node (node (node (lf 11074117765) (lf 837748700024881168) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 7822347338732888768584) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769540) (lf 17181311024) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7047028777)) (node (node (lf 1171471) (lf 900799095143464976) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 950363986120392742) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 8560118002699601379364) (lf 53331750395977) (lf 53331750395977)) (lf 134706483601589)) (node (node (lf 954862087250813060) (lf 139648580960286) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543129) (lf 846777894142672904) (lf 4362543129) (lf 4362543129)) (node (lf 2023575) (lf 8707691962986127622194) (lf 2023575) (lf 2023575)) (lf 3293443)) (node (node (lf 88255274414891845003001860) (lf 837768490630152232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197744829) (lf 104463537258516) (lf 141300197744829) (lf 141300197744829)) (lf 1585320401457348688) (lf 3391821))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 950360685974847502) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 15570796648) (lf 59928551661581) (lf 59928551661581)) (lf 15772246187)) (node (node (lf 13892706439) (lf 9371846788543219826704) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 1044951124375568440) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 8560081975002093977638) (lf 123709085556881) (lf 123709085556881)) (lf 2023655)) (node (node (lf 10330573011789929414664) (lf 113261241024556) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7010609527555859234970) (lf 129751768203276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272265) (lf 1153029269094957112) (lf 15101272265) (lf 15101272265)) (lf 3359007)) (node (node (lf 1892519) (lf 954873077803057192) (lf 1892519) (lf 1892519)) (node (lf 1630403) (lf 8707691946493453205524) (lf 1630403) (lf 1630403)) (lf 1925349) (lf 3490135))) (node (node (node (lf 900803498022609030) (lf 918841537910636588) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040468623) (lf 14966620196) (lf 16040468623) (lf 16040468623)) (node (lf 8117504253868195217548) (lf 16376266832) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130307430383788)) (node (node (lf 97316511015049) (lf 139648178307096) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702591025301) (lf 1062977069569114216) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 7674728333653995716650) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846315707)) (node (node (lf 972878684850651272) (lf 116560715481146) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 69823350956063) (lf 6567833600744187363340) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 1044949475376562256) (lf 1810587) (lf 1810587)) (lf 3522857)) (node (node (lf 57727112224777) (lf 9371864818334892130348) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 114360215797796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047258181) (lf 3408241))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 89464347826477860678582280) (lf 7379562419573154644020) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13893181639) (lf 96768163708966) (lf 13893181639) (lf 13893181639)) (lf 15906709733)) (node (node (lf 9597722763) (lf 1008916280780783688) (lf 9597722763) (lf 9597722763)) (node (lf 16040419471) (lf 14966718512) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 17181769832) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13503584176538450182222)) (node (node (lf 114910844559497) (lf 900803493189976088) (lf 114910844559497) (lf 114910844559497)) (node (lf 6936804533563976614036) (lf 134156258009196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 1153051258388316202) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 25502367836)) (node (node (lf 12550660251) (lf 113262583201856) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 1153018271025725452) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 140753059151976) (lf 2056395) (lf 2056395)) (lf 3309867))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 8265096210403906191418) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 16375955498) (lf 128107132035271) (lf 128107132035271)) (lf 15638257831)) (node (node (lf 112711552835723) (lf 102264245534736) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288702993) (lf 950360687451242532) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 6567833613938326896676) (lf 1712209) (lf 1712209)) (lf 7047094321)) (node (node (lf 10182836929063844724740) (lf 9371954879332323426328) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107989974287270038) (lf 6125057697579801018376) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777863) (lf 140750106263600) (lf 1777863) (lf 1777863)) (lf 9445881518900173848766)) (node (node (lf 352291) (lf 123159530176596) (lf 352291) (lf 352291)) (node (lf 17114325151) (lf 104463134605326) (lf 17114325151) (lf 17114325151)) (lf 778319) (lf 3547567))) (node (node (node (lf 1105927) (lf 13087522846) (lf 1105927) (lf 1105927)) (node (lf 130304812884139) (lf 9371900864724097204300) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443753096) (lf 17181327410) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15638233288)) (node (node (lf 9731956875) (lf 1143993478645350416) (lf 9731956875) (lf 9731956875)) (node (lf 12148170899) (lf 140752455024682) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 134153036398628) (lf 53331750363153) (lf 53331750363153)) (lf 1103514964915290292)) (node (node (lf 1253527) (lf 13422362664) (lf 1253527) (lf 1253527)) (node (lf 106115288703129) (lf 8707908112678497615880) (lf 106115288703129) (lf 106115288703129)) (node (lf 729173) (lf 1099008063396741170) (lf 729173) (lf 729173)) (lf 3293453)) (node (node (lf 810742502000967812) (lf 954862082686615592) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 141300197728441) (lf 846766899831537684) (lf 141300197728441) (lf 141300197728441)) (lf 1013431976714764496) (lf 3440975))) (node (node (node (lf 84122371432583) (lf 13691805772) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709974640019669132) (lf 950349691261059092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 107764890763326) (lf 114912724082829) (lf 114912724082829)) (lf 893005)) (node (node (lf 26939175854093) (lf 86871619387416) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915996995749) (lf 140752455139384) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229322158224) (lf 846773498377797674) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1693418338057388088)) (node (node (lf 101715094462613) (lf 105565196386356) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115557187765) (lf 6567779557548658819084) (lf 106115557187765) (lf 106115557187765)) (node (lf 761883) (lf 1099005864776106040) (lf 761883) (lf 761883)) (lf 3522847)) (node (node (lf 31339370061863) (lf 954876376337989672) (lf 31339370061863) (lf 31339370061863)) (node (lf 42336097181701) (lf 1099005862360186900) (lf 42336097181701) (lf 42336097181701)) (lf 1990887) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 10994736881380184383522) (lf 7600959377255090946100) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8486430125394151096454) (lf 114360350015526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443613413)) (node (node (lf 10403045515) (lf 1144030866671910996) (lf 10403045515) (lf 10403045515)) (node (lf 16040583311) (lf 1827004) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644899552838074382) (lf 16376512622) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16040911055)) (node (node (lf 936845489248256136) (lf 7600833261072361553944) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12819308723) (lf 76974940848136) (lf 12819308723) (lf 12819308723)) (node (lf 9003002017000365523092) (lf 1098976177424842800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902529118)) (node (node (lf 1302559) (lf 112163608428616) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 8707691942095406694412) (lf 17114341567) (lf 17114341567)) (node (lf 1810525) (lf 1153049061109858372) (lf 1810525) (lf 1810525)) (lf 3227955))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 8265060184905422045248) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 104465416306736) (lf 128107132035269) (lf 128107132035269)) (lf 16577781927)) (node (node (lf 112711552835717) (lf 113259361976336) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477585) (lf 1062965521542905892) (lf 4362477585) (lf 4362477585)) (node (lf 44535523155985) (lf 8707655926492527198244) (lf 44535523155985) (lf 44535523155985)) (lf 1657385142991847472)) (node (node (lf 117110136283283) (lf 102265185058846) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 1153011673687425032) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 1153035865627951152) (lf 2023635) (lf 2023635)) (lf 17249059008)) (node (node (lf 1400995) (lf 7527046288075924013086) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 6789194530728616263694) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1827023) (lf 3342661))) (node (node (node (lf 11208302727) (lf 11544059948) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 116011094310920) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 127555697705016) (lf 15772262603) (lf 15772262603)) (lf 16846266603)) (node (node (lf 113809185431687) (lf 9371756716550672252944) (lf 113809185431687) (lf 113809185431687)) (node (lf 16308986035) (lf 950360688390766642) (lf 16308986035) (lf 16308986035)) (node (lf 123709085573325) (lf 1153035864822644772) (lf 123709085573325) (lf 123709085573325)) (lf 974963)) (node (node (lf 1302679) (lf 15033172008) (lf 1302679) (lf 1302679)) (node (lf 105016045559987) (lf 90169349013516) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288921) (lf 882808893406216248) (lf 6510288921) (lf 6510288921)) (lf 3178773)) (node (node (lf 8412526040113556504708) (lf 927843783054671912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 6567833605142233874452) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 843877) (lf 3391829))) (node (node (node (lf 110510650499205) (lf 14228414548) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879669903) (lf 950363984912433172) (lf 11879669903) (lf 11879669903)) (node (lf 130306960662733) (lf 130854635290686) (lf 130306960662733) (lf 130306960662733)) (lf 130307900154029)) (node (node (lf 44533509398543) (lf 102264782405656) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573477) (lf 129756533588076) (lf 134702322573477) (lf 134702322573477)) (node (lf 679955) (lf 846777896424374314) (lf 679955) (lf 679955)) (lf 1007731)) (node (node (lf 119309428007061) (lf 116560312827956) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565801365684) (lf 1153011673955860492) (lf 105565801365684) (lf 105565801365684)) (node (lf 1007691) (lf 1153052358839484472) (lf 1007691) (lf 1007691)) (lf 3309861)) (node (node (lf 57728185999399) (lf 1144037459110920232) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 91270471270436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925315) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 9371873829932193398836) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 16375922726) (lf 44535120437257) (lf 44535120437257)) (lf 16443547813)) (node (node (lf 13624500363) (lf 7526956208386795044880) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176731369614) (lf 15973638254) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 113813078204559) (lf 6789149506826970382372) (lf 113813078204559) (lf 113813078204559)) (lf 7449976913)) (node (node (lf 10403094675) (lf 7379562404179991855128) (lf 10403094675) (lf 10403094675)) (node (lf 12819308711) (lf 101164197019656) (lf 12819308711) (lf 12819308711)) (node (lf 729111) (lf 8560118009296671146032) (lf 729111) (lf 729111)) (lf 141304358985975)) (node (node (lf 10551960982613777367054) (lf 139651399532616) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564859) (lf 140750105968652) (lf 1564859) (lf 1564859)) (node (lf 6241820749) (lf 1153051260938453072) (lf 6241820749) (lf 6241820749)) (lf 3244351))) (node (node (node (lf 11074084997) (lf 10939924496) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 9371900858127027437632) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 129754184122416) (lf 128107668971721) (lf 128107668971721)) (lf 860233)) (node (node (lf 918828891648401546) (lf 7600770206279531741200) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953460881) (lf 140752454975524) (lf 12953460881) (lf 12953460881)) (node (lf 6510223439) (lf 1098976176619536420) (lf 6510223439) (lf 6510223439)) (lf 16443662515)) (node (node (lf 810731505810817156) (lf 113260301500446) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 846773496096096264) (lf 3825639449) (lf 3825639449)) (node (lf 1826967) (lf 1099008063262523440) (lf 1826967) (lf 1826967)) (lf 17248813248)) (node (node (lf 88253503491431971867082756) (lf 7600959365160463040542) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926222979120) (lf 97866467393556) (lf 175926222979120) (lf 175926222979120)) (lf 12986944728738600517712) (lf 3457353))) (node (node (node (lf 13355835527) (lf 12483584058) (lf 13355835527) (lf 13355835527)) (node (lf 103915460010125) (lf 950340894765252622) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 17181376568) (lf 1679437) (lf 1679437)) (lf 16040943819)) (node (node (lf 10671480971) (lf 7600923328666862616592) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 140752455090226) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573265) (lf 1153051257985663012) (lf 123709085573265) (lf 123709085573265)) (lf 2023667)) (node (node (lf 31337759301641) (lf 105564659515436) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393267) (lf 12617613324) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272277) (lf 134153036562488) (lf 15101272277) (lf 15101272277)) (lf 3473689)) (node (node (lf 10847144904496058220550) (lf 1144019866924613672) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1153027620096901296) (lf 8707664924895688933396) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 942187) (lf 3359063))) (node (node (node (lf 7379382255801213173892) (lf 15033983072) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468647) (lf 1071972719723921428) (lf 16040468647) (lf 16040468647)) (node (lf 130305886822541) (lf 17181474884) (lf 130305886822541) (lf 130305886822541)) (lf 1067481769849749676)) (node (node (lf 10035389090457605750796) (lf 113259898847256) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702859493557) (lf 1071972722542493758) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728659) (lf 1062952877561839658) (lf 1728659) (lf 1728659)) (lf 17114816755)) (node (node (lf 972878684850667668) (lf 109963645616186) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 8707628891700623392780) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 1071961177536184382) (lf 1810643) (lf 1810643)) (lf 3227943)) (node (node (lf 57727649128485) (lf 7527109346167288709164) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 101166076067876) (lf 125908377247941) (lf 125908377247941)) (lf 1597603) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 15772115115) (lf 7822284280641524072506) (lf 15772115115) (lf 15772115115)) (node (lf 99135754527527676485877768) (lf 12617859114) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7449927719)) (node (node (lf 9887652990688889487364) (lf 86871082516496) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055115281) (lf 2097363) (lf 26941055115281) (lf 26941055115281)) (node (lf 8191291231262545068174) (lf 846770199440212004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7449747505)) (node (node (lf 1220629) (lf 9371846792941266337816) (lf 1220629) (lf 1220629)) (node (lf 16577405095) (lf 127552476479496) (lf 16577405095) (lf 16577405095)) (node (lf 974919) (lf 936852088397889584) (lf 974919) (lf 974919)) (lf 141304358887615)) (node (node (lf 999903581552427150) (lf 139651667968076) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325179) (lf 140753864065036) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 1153052362329145452) (lf 15101305037) (lf 15101305037)) (lf 3440961))) (node (node (node (lf 13221601413) (lf 1144021517400522768) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 8265069196502723313736) (lf 103915460059301) (lf 103915460059301)) (node (lf 7969930299079227113608) (lf 101167015591986) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108541542600)) (node (node (lf 43432789811215) (lf 918813493921382416) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289668610479358230546) (lf 1044951123167608870) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 5436448841) (lf 8707691955289546227748) (lf 5436448841) (lf 5436448841)) (lf 134705544077493)) (node (node (lf 1237015) (lf 11543085096) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 8560117987306438590472) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002143725928598) (lf 1098979476093993010) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3318163)) (node (node (lf 88255274414894044026257412) (lf 864790088797028392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691389105) (lf 129752305074196) (lf 106115691389105) (lf 106115691389105)) (lf 1585320401457315920) (lf 3440973))) (node (node (node (lf 22541666230281) (lf 12885450816) (lf 22541666230281) (lf 22541666230281)) (node (lf 6936768500368374268044) (lf 116011094360078) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 15839232108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9224444023324234301610)) (node (node (lf 13892837519) (lf 7600977371862391160848) (lf 13892837519) (lf 13892837519)) (node (lf 1387139475112869908) (lf 1062950674377629752) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 123709085524113) (lf 8560118003799113007142) (lf 123709085524113) (lf 123709085524113)) (lf 7986815033)) (node (node (lf 10330573028832560988180) (lf 116559775957036) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227824150620029098) (lf 16375709708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272217) (lf 8560226100085774745656) (lf 15101272217) (lf 15101272217)) (lf 3408159)) (node (node (lf 26940786663461) (lf 1008916274136809512) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 1098979474080727060) (lf 1663171) (lf 1663171)) (lf 1990885) (lf 3359067))) (node (node (node (lf 900803498022609028) (lf 954868685058244672) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819194023) (lf 14161330214) (lf 12819194023) (lf 12819194023)) (node (lf 8707800064226900869260) (lf 17181573200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1957999)) (node (node (lf 114908697059465) (lf 6346391613663047041048) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915996881045) (lf 1071984262045827155) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200349672429731860) (lf 8560172049193664806954) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 16846250171)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 6789194529629104635916) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826971) (lf 1062963873886077008) (lf 1826971) (lf 1826971)) (lf 3162411)) (node (node (lf 31339370061833) (lf 7822347323339725979692) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 127554355527716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047258149) (lf 3441009))))) (node (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678565896) (lf 7822284277342989189172) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15503794375) (lf 101166210285606) (lf 15503794375) (lf 15503794375)) (lf 16443580645)) (node (node (lf 10403029131) (lf 1144024269602144328) (lf 10403029131) (lf 10403029131)) (node (lf 12819161231) (lf 14161428530) (lf 12819161231) (lf 12819161231)) (node (lf 100948774286038799349235726) (lf 130857722298476) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114718443)) (node (node (lf 792713258540826760) (lf 954846689523728408) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9002839869819446395028) (lf 134156392226926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 140753864310826) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 208915397443676)) (node (node (lf 12550627475) (lf 116561118134336) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117051) (lf 8707664920497642422284) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 140753327587436) (lf 1663131) (lf 1663131)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416811) (lf 7600959383852160712768) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 17181261866) (lf 114912455614601) (lf 114912455614601)) (lf 16577847527)) (node (node (lf 95117487743109) (lf 105562780467216) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416572945) (lf 116011094540324) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523156041) (lf 6789194542823244169252) (lf 44535523156041) (lf 44535523156041)) (lf 1657385143260479568)) (node (node (lf 10182981059645284720658) (lf 10603528222) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1107986675349635222) (lf 6493992579054663139336) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2023641) (lf 8707718983484380266544) (lf 2023641) (lf 2023641)) (lf 9408965512754617893054)) (node (node (lf 417827) (lf 139652204838996) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 114358739402766) (lf 17114325151) (lf 17114325151)) (lf 1040479) (lf 3178821))) (node (node (node (lf 2617368583) (lf 327715) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 639585919447449608) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 12617973816) (lf 1663051) (lf 1663051)) (lf 7315742763)) (node (node (lf 113809185431691) (lf 7527046280379342618640) (lf 113809185431691) (lf 113809185431691)) (node (lf 16308936883) (lf 116011094638640) (lf 16308936883) (lf 16308936883)) (node (lf 5436416017) (lf 140750106165284) (lf 5436416017) (lf 5436416017)) (lf 1103514964915290292)) (node (node (lf 10671546515) (lf 13690830888) (lf 10671546515) (lf 10671546515)) (node (lf 105565532881048) (lf 1153049057083326472) (lf 105565532881048) (lf 105565532881048)) (node (lf 5973385241) (lf 1153051258925187122) (lf 5973385241) (lf 5973385241)) (lf 3375377)) (node (node (lf 1026919682631049378) (lf 1144013269854748712) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197728433) (lf 1098968478964285460) (lf 141300197728433) (lf 141300197728433)) (lf 1153045214564942040) (lf 3457359))) (node (node (node (lf 110510650499207) (lf 13825761358) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709976289488437388) (lf 950350790772703252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 114361960628286) (lf 130305886871749) (lf 130305886871749)) (lf 892973)) (node (node (lf 44531361898509) (lf 10200875032) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915996995733) (lf 116011228954686) (lf 103915996995733) (lf 103915996995733)) (node (lf 1008921229187940496) (lf 8707655929791062081578) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 206715166064696)) (node (node (lf 101715094462601) (lf 109963242962996) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115557187757) (lf 846766899294666764) (lf 106115557187757) (lf 106115557187757)) (node (lf 680011) (lf 1153049060304551992) (lf 680011) (lf 680011)) (lf 3178789)) (node (node (lf 26940786663433) (lf 1008919572671741992) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042054213) (lf 1099008061383475220) (lf 55531042054213) (lf 55531042054213)) (lf 1892547) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 10994736873683535806474) (lf 9371846808334429126708) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1646665) (lf 127554489745446) (lf 1646665) (lf 1646665)) (lf 15906676933)) (node (node (lf 11476787339) (lf 83572547584016) (lf 11476787339) (lf 11476787339)) (node (lf 855780697633505422) (lf 14161526846) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405666967751) (lf 17181818990) (lf 131405666967751) (lf 131405666967751)) (lf 17114718415)) (node (node (lf 936845489248239752) (lf 7822194189957278826520) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12416606375) (lf 78074452492296) (lf 12416606375) (lf 12416606375)) (node (lf 729171) (lf 1153019372953288752) (lf 729171) (lf 729171)) (lf 14093884496544902398014)) (node (node (lf 10551960965571011592206) (lf 113263120072776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 1098979473543856140) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 8707908152260916215888) (lf 6510321749) (lf 6510321749)) (lf 3277107))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 7822347334334842257472) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 107763951239216) (lf 114912455598217) (lf 114912455598217)) (lf 15503777959)) (node (node (lf 774698310208405636) (lf 116557896908816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215908654132547092496) (lf 1071972720797663268) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412361) (lf 1098975077107892260) (lf 53331750412361) (lf 53331750412361)) (lf 1657384043480219696)) (node (node (lf 117108257235077) (lf 105563719991326) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953542169) (lf 6494001586253917896712) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728663) (lf 8707908134668730171440) (lf 1728663) (lf 1728663)) (lf 141304291655872)) (node (node (lf 1466531) (lf 7600833264370896437278) (lf 1466531) (lf 1466531)) (node (lf 175926223028280) (lf 1098979473678073870) (lf 175926223028280) (lf 175926223028280)) (lf 2089183) (lf 3375433))) (node (node (node (lf 13355786375) (lf 13087637548) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511117) (lf 134154579673096) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 129754720993336) (lf 13758980235) (lf 13758980235)) (lf 15906726091)) (node (node (lf 10671497359) (lf 7379535378184181071888) (lf 10671497359) (lf 10671497359)) (node (lf 16308920467) (lf 116011094655026) (lf 16308920467) (lf 16308920467)) (node (lf 114912858316945) (lf 8707908128071660404772) (lf 114912858316945) (lf 114912858316945)) (lf 1040503)) (node (node (lf 1237127) (lf 17046683688) (lf 1237127) (lf 1237127)) (node (lf 105016045559979) (lf 93467883945996) (lf 105016045559979) (lf 105016045559979)) (node (lf 729161) (lf 936852088934760504) (lf 729161) (lf 729161)) (lf 3293461)) (node (node (lf 1368103) (lf 1008908577555300392) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 6789194534027151147028) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 876645) (lf 3424597))) (node (node (node (lf 110511187370117) (lf 14227767363) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040468651) (lf 950367283447365652) (lf 16040468651) (lf 16040468651)) (node (lf 121510062301325) (lf 16376119358) (lf 121510062301325) (lf 121510062301325)) (lf 130307497500845)) (node (node (lf 26939175837705) (lf 105563317338136) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573461) (lf 130856045215854) (lf 134702322573461) (lf 134702322573461)) (node (lf 1745107) (lf 8560118005998136262698) (lf 1745107) (lf 1745107)) (lf 1007723)) (node (node (lf 119309428007049) (lf 123157382692916) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565801365676) (lf 6494019602851450667020) (lf 105565801365676) (lf 105565801365676)) (node (lf 614427) (lf 140753864425528) (lf 614427) (lf 614427)) (lf 3326245)) (node (node (lf 57727112241161) (lf 7527082324569524437036) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 93469494558756) (lf 117111747322053) (lf 117111747322053)) (lf 1925283) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 9371900851529957670964) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 17181229094) (lf 57729259970569) (lf 57729259970569)) (lf 15369543845)) (node (node (lf 7453250302387237781643) (lf 7600743184681767469072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731336846) (lf 1999059) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405532717199) (lf 8560036937906308562980) (lf 131405532717199) (lf 131405532717199)) (lf 7449976881)) (node (node (lf 12013707411) (lf 7527136356769936703512) (lf 12013707411) (lf 12013707411)) (node (lf 12819308695) (lf 12617580552) (lf 12819308695) (lf 12819308695)) (node (lf 680007) (lf 8707691961886615994416) (lf 680007) (lf 680007)) (lf 141304358985967)) (node (node (lf 86441664369572064459407374) (lf 113263388508236) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819325087) (lf 1153035863212032012) (lf 12819325087) (lf 12819325087)) (node (lf 761941) (lf 140753864622160) (lf 761941) (lf 761941)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 7600977402648716738632) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 130853695766576) (lf 128107132035209) (lf 128107132035209)) (lf 860201)) (node (node (lf 918828891447050372) (lf 8264852992934283558928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751766673) (lf 950360687585460262) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412305) (lf 1153019372147982372) (lf 53331750412305) (lf 53331750412305)) (lf 16846315699)) (node (node (lf 954862087250813074) (lf 116558836432926) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953443865) (lf 8560081958509419560968) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023623) (lf 1153051258790969392) (lf 2023623) (lf 2023623)) (lf 3252619)) (node (node (lf 88255274414894044227608610) (lf 8265042151815214858270) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691421881) (lf 101165002326036) (lf 106115691421881) (lf 106115691421881)) (lf 12986944728738600517712) (lf 3490121))) (node (node (node (lf 13356032135) (lf 13087752250) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 14161133582) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710789) (lf 12752224318) (lf 59928551710789) (lf 59928551710789)) (lf 16040943787)) (node (node (lf 13892706443) (lf 8265006115321614434320) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 116011094704184) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085556937) (lf 140753864261668) (lf 123709085556937) (lf 123709085556937)) (lf 17114783975)) (node (node (lf 31337759285257) (lf 109962706092076) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399583387) (lf 104463000387596) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368585) (lf 140750106329144) (lf 14564368585) (lf 14564368585)) (lf 3490073)) (node (node (lf 10847144904496058220550) (lf 918844280247222312) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 565315) (lf 1098976175545794580) (lf 565315) (lf 565315)) (lf 106994141370981130044981282) (lf 3408215))) (node (node (node (lf 900799099506311300) (lf 17046986878) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243151) (lf 134154579771412) (lf 12819243151) (lf 12819243151)) (node (lf 130306960629901) (lf 127557308317776) (lf 130306960629901) (lf 130306960629901)) (lf 130307833036972)) (node (node (lf 10035389090457605750792) (lf 116558433779736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101716973625493) (lf 134154580115518) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 134153036447786) (lf 1744981) (lf 1744981)) (lf 17114816747)) (node (node (lf 7969822186296669536392) (lf 112162668904506) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244511) (lf 1098971776962347020) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 140750240579646) (lf 1810635) (lf 1810635)) (lf 3424553)) (node (node (lf 31338833158153) (lf 7822320301741961707564) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 12617809956) (lf 117111747289221) (lf 117111747289221)) (lf 8929278100447367282850) (lf 3162479)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 9371810782835944980538) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485861384) (lf 104465013653546) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040927463)) (node (node (lf 81000834017446539126980612) (lf 9664004112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703017) (lf 2097375) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 8707628904894762926116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7315726417)) (node (node (lf 46730922074131) (lf 7822338305145354944536) (lf 46730922074131) (lf 46730922074131)) (node (lf 16577355943) (lf 129751499767816) (lf 16577355943) (lf 16577355943)) (node (lf 581655) (lf 1044938479454978096) (lf 581655) (lf 581655)) (lf 140204578824383)) (node (node (lf 8191210140077751713934) (lf 116562057658446) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 96766553096206) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 140753864851564) (lf 14832804045) (lf 14832804045)) (lf 3473729))) (node (node (node (lf 11074183301) (lf 10939990040) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 9371873840927309676616) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 12617924658) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15638249700)) (node (node (lf 43432789794827) (lf 927820693310341136) (lf 43432789794827) (lf 43432789794827)) (node (lf 11289920812058490978322) (lf 1062965521677123622) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 6510223437) (lf 1098979475154468900) (lf 6510223437) (lf 6510223437)) (lf 134706416615636)) (node (node (lf 2080579607) (lf 12080021544) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 1153022668803866632) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 1153022671622438962) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 99517413499013) (lf 900818886352863272) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744825) (lf 16375775252) (lf 141300197744825) (lf 141300197744825)) (lf 141302345474257) (lf 3490125))) (node (node (node (lf 40133852274697) (lf 13087801408) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709976289488486564) (lf 1071972719321268238) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 15973449838) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941613)) (node (node (lf 7600770206283894702214) (lf 8265060158517142978576) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916265447603) (lf 1062965522885083192) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008921229322191048) (lf 1153051258119880742) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 206716105719896)) (node (node (lf 84628054252196339615170568) (lf 123156845821996) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227824150620029082) (lf 17181016076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 8707800052675719594040) (lf 14564270233) (lf 14564270233)) (lf 3440927)) (node (node (lf 31338833174565) (lf 1144024264971190312) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 1153022669609173012) (lf 1613893) (lf 1613893)) (lf 1876163) (lf 3391835))) (node (node (node (lf 1006739467) (lf 954870336271843392) (lf 1006739467) (lf 1006739467)) (node (lf 11476983951) (lf 14161362986) (lf 11476983951) (lf 11476983951)) (node (lf 8707854109071898132620) (lf 129757942218856) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449960527)) (node (node (lf 97316510998665) (lf 6641539518842936737816) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702859460773) (lf 1071984268823871592) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771093) (lf 1153035865225297962) (lf 134704738771093) (lf 134704738771093)) (lf 1144052310303654074)) (node (node (lf 3959676955) (lf 139650460008506) (lf 3959676955) (lf 3959676955)) (node (lf 1432213955031851066) (lf 846773496364531724) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1728715) (lf 1071971073140834384) (lf 1728715) (lf 1728715)) (lf 3195179)) (node (node (lf 57728186064937) (lf 7379535397975390371892) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172895966150788) (lf 129753378816036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315693637) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p26015 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6140cf4eff8c6a1072771c5af1dc53bf6225858a9dc70e64771430986160c3c1844ec78b46164c3758ec68f9b165c3e64efb9c761b8a721c3810b561ca47214ef9903a2022191c35b04d20c86190853b06451f3637586cf09d215143e64ec19d821b7a6d9cdb303213bde0a28ef58ab205d2779c7e9103a206c7474ef18af215ec1af44fd89d213f2777c3991c853bb636783791cf53bae0c88e5107653ba617983469dcf169c36783790de60ab43878ee59c9e0ec2771c7351c853a0e1cc8e829dc31cd46314edf80e2371a3e6c4fd0f9a1f4c40e87f1101220ac41186df0e1a1a4c3804edd9b86202276dc06b00ca008276cc6f11cd93b5e3678e629cb3168c2a585931cb13b5640486e29da71a1c3694ed19d0a201a3eac8290faa148a369c6d30dae17da3d1c7a50f453b3e41787c790021f1a766c05f02c13b2e15683b49d930d140b84ec78e1e3a1c2dc4dab8b620e7c6d5450982621422762c54f0c6a1b922dac549098616d2761c0d11b7d3b0628e841c82b7017c0ad4ebf8c16071a1c2c5b107093af62d8838b1c8e01240ce4e478b620e2c7458e47030200821c2c3851b553aee0698dbe9d2f1e643d088290fe21d6c3f78e97032138a62778e288ecb1e943b24eb98b3a136c2e24eb78fd63ad640687529d67207440d87069d631e643d088290fe21d6c3f781910aca16e2729ce530321393e72788269d5f16c4756c39b1c913a5674a83d29d5716bc1c981990b121c82754c6f70dea17da753c039026a006405b4ea589de167c2844ea389de1422282c3ef0a093a8630286729d3f13bc2824e378fe21fba03ec64b1c6d01ee03d800700f93a763ad88290f320ec274dc61f0c8318143204e998cfa1ab274bc5150b713a5613a83289d271a1c34585f69d230a041ad4e8f8de21c12746c38d079d396e2d38e5a9d1716c41c5814d0331396e2dc87e710521d6c4138e5a9d130ae41568c2a9cbb151c2748e5c9cbf397c3e64e878fce3a1641488269d070b0c1924e81872e39fe2d8814d1b5539f62a685b89cf71c3c41388291cf31e641d74e7786f616a42c98e4b1cc6206c289881d0fd216e273ac405088539ce6e087049ce3207440d4e6f8b520ddc0bf81909cdb1f4c3f888230e0939ae20f8e698f9a399e40e87b08f9f20343e74e6589d2150427e8dc51b51398e2d386eb1c961c3c730c81b1cbf20744154e5d89fa05743e6881d0ea1396e0c885210e1d396638285b91b83370440d4e57828a05d23b1c7f10ec539563f787f11021394e1d78e518eb6393e41487989c9b051436c83249c971bac3824e49828236aa6f2c5ab1bc9391e0c18198837300bc0dc4e458b3e0fbc283462f8676154c0b0462d8c5e18b429e4e438df2390636c87209c7f00e405b4e3d842e17da71dc8111c731fc43ab478b8f161d9a717c6131c5d38de30286749c6b06b40448243043d38ce11086729c6318343394e2f8a061b223bfc6510112091c10f40b98c1a19e205ac0b5001202e23b9c6050ee3189431f42ef835e0bba2e6c6130d81075602381a10ee207542e685d3036e388c715477183421dc43b98815102e1d9c3bf81b70b9e38aa716c0510a790bbe08b82ef1bd938ae041820e9c53166c2844e2787ae116c1f64e258c0e1b02711cdef0ecd1eae3f287aa9c4311a423b858a9c3f00e409a4e1d8472087a70dc409004138662ab853c9c2f181431f4e158082140c09c4e138c0e18fa708c64b0ce5383e0c48187004118761c1835a83a7068c30e81d29c1b18443394e0b835200fc17e81cc88e711cc233858a8e9b1d343c5c8150f151d660b087418e821d62704c58508fd381e02a853c87ff0f641ff4e05835200ec12a81c48efb1df440a87a69c0720543b84e018352010c30b81ca8eeb187c31f47378e6e1dd224cc3db00aa1264314840c9bff191c1064dfd8ce237ee326864f0b1537e635a86c09bef0204112820a9beb044415e478f8ca219ca39cc7390f1d37ce1ec80430c2e0fea6f8c3d90086185c1fe474f8346074a39ec73d0e9d37be40a877c890714a4194447d890615dc23e47458fca1d123d4c8050f5137b635a82d09bd706a4021861703911dae402876a9bd3180401581bc9bcf196c04a821e9bcb166c2aa85c48cf7096c33bc6770bb619ea6f1c1a5008e07526f0c8290eb536866d08d9a9b1f12f431a8d8e9b43367c3498da09bbf182c31e4ddd812a162a6edc6070d7d37661d98dd7901620343ce4dd5901e374e40087b48c8b16ac2ad84dd0b89190e32285d90c8537462d584ef0aaa14f26e7c1e903ba2caa6e6c5ab099a112c24e4dbd8b5a36f26e5cdcb0d4a1a8c6b14dcb9a2a1a7c68b46fd8ca61a4232ac6fd0df617da222c183004110fe2228525087d194e32a86530b1537262af81769b8f157c0bc4dc58fd2370e40e87cc9b8320743f4445f8892117a3e4c5af0a7a1c542c5473f8e7e1f2228dc5210a361c3a6dfc5ad080a112c265849c9b7b10142504dbb880a16ac268849c9b731be43914db78b56135c2ce85c29b6b16bc36c86f90e4e0a141b046b78df21adc1684db38e1e0d763b187f1106105ee32d858a82e305ec294817081270d5c049821e86b70d742c4835a9b63051c0c0819e9b5f181c31e4dad86620eba6d5c185033136a62d185410b1e16e26d3c5a3099215342de408b810e022c2c54da5834206e26d1c0390161) (q (ReplayFast.packedGroup 6 0x6140cf4fa3803204d27d0c6071b5e179435f411b8292046a7cfc75f0f8a373a7cec6f30ca71b3c38744978ca6125c2294f9b880a12727ccc3e11b893b1e3678ec69f2f100c2434f958c6a3b026f4c14f1bd13e4e069849e9f23034c0864f8f8dd61c026e2c58f1b52371427c4f8d9bc2063a7c5ce870b713e267a28f87890a1a9c39fc73f10051d5e20c875708b93bfe2018efe9f0b1b3c375870e9f0719943554f81812e008208dc2c502353dfe30983fa9efb3b7427c4ed58896126a364c40309151b0e36485dd0d8539762a3859709fa39746e185211da93dee2b784869ef3163c2db8dc509f93dde00285d69eeb1b643904f738c120fea76dcedb0dbd3dbe3ee8ebc9ed7010c30b81cc9db7147420c4ebd8c6a1b9a758c44909093a5e16183209ccb01041fd4e5b819e3c02723c683090938ae7b7847a9c4f00cc01b85069c3b053c6ffc04f0a7937de2cd85c29beb00fc2854de9829200826e7c5a51ed520a62ac8eda8e9312cc3a4481d829a391a40bc14d1d79168e2d18eb0902b168c74b441b82fe106a406c17f1cb5202e2c78e648373180c0dc4801835a38720d1c1a31c551fde2ff8e268feb079c6e741a7834e37d23f8c1a51bed1f8e0d28dfe8f4b06846f441938b52064a0e8c1a303a116f62d185bc857f069c15f42c1834e0b0215ec1a70579083e0d2820e841706941054211834a0842106c1a504190fa61eb83e887d70f5c1f543ed87ae0fb20dbc1a1036d06f60d081bc890f169424344f989d213e22ddc5a30b751c3e2d3870e832f16a40cb418f8b52063a0cac5a903291c462d387108e1b169c38647138b4e1c4a246c5a50919122e2d2848a890b169424244898b4a12220ddc1a1037506d60d081b48ef71e943bd47938f4a1e4a3efc7f10fbd1f6e3f887da8f6f1fc43db4769902e1da23a5c8010e951de640087788a4720342914777901a1dda3eec80d10151f6640e87d88f7720743dd47ad90521f723cbc7970f591f8640a87f68baf1fd42eb45738fc215ca3efc7e30ae51f763ee85728fb31f7c2b945238fb2148a3edc7db0a451f5e3eb85229b671b3c379817f1b653dc630d81d78346075a2dac5a30b6906462d481908b6f168c2db45058aae167c2824eb98b563ae2724c5b11c9137b60d78dec9b7316bc6dc46b7835e1ada0e6c1a90399072e0d481ca87fb0f641fe46b989e61ae2049c1ad0125046e27a811a838f06a40e341c9835207220e2c1a9038917262d585c88b8f16ac2e345c58b5617122e1c5ab0b851436277850c8a0f13bc283450b89de142a229c3dd08a50fee1ec83fa893b16b424e45cb8b56172a206c3db0819087e0d6821e893f16b424f449b8b5a126a250c5ad0941128e2d684a28e4f16bc39347238b5e1c8a168c1af05a106762d8819c833316c40cc419b8b62066a390c5af0e411c962d787249cfb156c73e4f01872e3c023bfc1ad0efd379e0d68de69b6f156c6db4db18b6236c27b7c03700f13db61d0819f8b62067a7b5c18f0ade121a7b4c6770cca322a7b3c44b08fd1d663ac87f29ecb3b443714f638bca18fa788c5930dd61b3c7884f61824639720acc63b02b13d7e2d684050a793b6e0ba817902563b6a79ec05b07be10f273ec5ab1ebd1ece15586ac8e771cec3d94e6790461efe3f887be8fdf1f4c41147579cce1eea3a9c5a31cfa1fbc3f587f1101a20443a98f3c82b3018c2a9833d02b21484064c1610eae1fc440886e68187030c06480209e7b154c19e80630c763cf27afc59d09ae17127aac1411b5516e62d185b89e23152c7aa47b58de2396220dc13f1e2105662778553067a18ec7af86e50a3e203c40888010fe21ed43ab841b02b20f7c08e85069ebf154c19e80630c7638ee0b08e3b0dc93d762258f5b8b3a133423c4f598b5639227abc5451eab1b8c7a9c8091037207440d87049ea3202436f4ef7868204c477b4f4f8b5204fc0c84ebf83523afa7a6ceb502c1393e08e81748eb70ddc72985150eb50eb672783ac9e97133c23c4f49901a1eca79ecf3d02c13bb62d386f31dd9209e3728807100b20a42d388270e1d1e36402878c9e8f39543724f458db216bc33e83a30e4d1d2603087489cb7152c379837d1cb53cfe0a085b1074a3cfa7a1c5b11e8539062d883a51c813d0e1d381989e8302a401044fb89d213ea79fc0cf03393c8e0b08f230ea53bae2d48eea8eb716a41d987990f3a20a4406875b1016064479ec5210dc93cee154833907651d2678e80f70f6620343a44f398806107279bc6af0fcb202c39dc80d0ff9001600287e50e753c661cc8f189e6b0e546384f338c0a17da798c13f02b93cbe31b86e69e5b01740b04eef8b5e3bba795c1450a793ca62af8071021e043404280b7007a00e421e853902e53c9e6e987549e4b202c791c80d1e2d3c860698dba8fa71fc43e947c18c8632120b1c8290f8105660b1851502b13ab62d58eac9e3f3a143fc450589de1412722c4ef1c893c7631d854f00c2100c259841c9e370aa41da47ff90021ffa78cc2c31e1d3c5e3ce83b49e2b1a0c3564f138fde1fc43d083b49e231bc43678db29ca716a47294f0f86823932284c4ef0a113c367258f0b8dc63be677c881a9ca30ddc09f83af1ca239ba784ce710f3536d61cc81851b6a3c026d9c37d0b4e36ca783cedd0dc539ee2d38e7a9e0b1bac72c4f0385020c82780c5b1029a) (ReplayFast.packedGroup 6 0x4476711820ea23715742e351198446008e0118da4a22f009c6d25115885e37ca889c081041d44461c79094a21f157475c510d8aba05d2885c0dd1e01442615a83caa20f0b6c16b8ca49a7734ec16d82d7196534ee65e82d91a7528de25f8a36947312ac2588a38946f12d42618a36a20b192c33851039782300c16d8c54a2030fd423c40378866182401b83fca1ff152425785b6a1fb04540468020a1f70da48144d5f829a422a6aecb7f195208d46904d139abe344c3508d5ca1f318dc31a89dca1ef321c61b86a1190143d631a88629da31b3c76850f38ffe1fb2597c40f0c792c9e31b89da964b18dc4a249bf8c6a26fa0f7c1ef03ea07a41008b2483df07bc0fd81e3165d07be0f78b26a1e32c7460781e117f943be019807899f333e466350e3a1de438c5b9822b16cd438e11690e2a1df2e4c661822919e943b600d800f016d221631a8884a1d7062c2c54015802a005c36950e9806a439e30881c8a1cb13342e14cf9972a08a467c41c78c2a071a871c2351939438601d81c499a7022c7d94ca19942334c1138cae96d72dac6698233195d437e6588b6d0466335286ecc8b045a309a86dc2d5180507be0f78c929e8f152c31b8f470b71351e6878cb70462351a69ec019027132d6045803d015d2f5e69e8cb505b62f5a86cc611038d435e01c8138a1ab166c2aa85c6a1a7047422250d18b2216da867c591097e16da866c6332145432e01f80430a0d43266f7820ca18f199c33289ee8ebf1d843e3875f0b5202f420185230ace121a85fc599217d43162b68484a18706742c38539094543063ee8ec4a17f1bac3328fc3217b3acc415500d88921a0c230900d0e1942ee35a90b98c1a1b0285ace9f216a3a8a85bcea31d3e045c85ac041026942ce2bc857b06c142c6109825ea15f1bac768c6e31da21c32722c4e509c611162ab8e44807b00e401e85068187427c061814ba13e06740cd814b088942b63698724818b03140658020a0bf00ec82f50ab8cce3222854c2a51869429e7548ed38e423b4c39150a58a9a16e2851c5290a721102205c4d9087d033620580cd0939428606e899ea13f06040a38198a13b1dbc1f4509b8dc63be438450998892122284bc21306b5391e25e84490806391a84ac0cf0335420e2ce9082a12713542e450918a8a153c48d4eab8e523aaa847c38f019e0672755d08f0b8e149c2948eaaa11f15ec2bc83931f9e0e4c390508d8b4e1694471508b871e0672844c55b09ba172a843c635141d41661b39058a10b1f74372508389b61722840c6650de21c1a83fc6650e0d41f606e819a9e0f3c1c27c507b8e52324283cc4530b1541de1c88724a0eb164c78550738fbe208a838c6c319213f261c883d09cdb39b427e4ed98a8e165c76c8fc8a0df19ac3835069a0d241c48378ce4a0e3088c1178b72a0df08a45bf5069995241a464e506d844608c467a506b84563482834c22516cd419e01f90658c2a0732491c54b1245418e2b185b8924715142a989228c47188c310853ca0c3069411181b8a0bf184412c81cca0a71b3c8294fdf8b2a3f7a82ecef91c953d963758f650e1d416e3718e550b6d020e041820aa0b30e0c82bc21306c14156109825ca0a715142cb8fde8f271e4c4094f0b9e163a3a828cb49161e03bc5cf504f899216ea81fd03f08753bc61c0836505863bc209dc6eb1cd904de09d800b026d413606e8dbea09739c43ae5049801201d2191c381067e0b0c1b28322a08f00ec0575045811e0082821c38b06ca0cfc78082c3064209fc1ad4e0d8ca23832820c5770b853cb619e8f2ca07f00dc1ff503d80b610fa81dc4f907be11ea81cc58f0b6d40de266895aa06b0e443478724a06707640105031867a18dc155805d040940be01d81cca05b1b3c371502b8c1a1eae32585f6879b0e44390432386460f322ebc5d70f560fa2814c2c30df20d7a813c05d1e5e0cf440890259c720582797c33d1e5d3f9e05e8fe70911408e05e818ea04339c480fc5970e0940763328958a03707cc68d47978c6e24f23b7c7970edd406631a854f0d9e169c22484030d0612143e287c7027a20bc2b4870ca02f19dc62e50158f6e208a809c40d0a7940463618d88a01f2064380500d8f7e20c23ebce710fad3ff637887ac827b1f747a485230dca107409e832d1ff9402e3ed88109fd73fac0c750098816036c6e650078c0e36bc802c5e50d81400e2278480a0031acc3604fff8df21c9a7fec05b02f13fee0a281789ff3101424d40d9904638dc2dd40d581aa03640104ec180c218ec7604ff780b60cb40b84ff5859a1ae27f9cf490fba3e527f8c61707fd3fbe3e387ec9fdb05040bc4feb8a3e121a7f4c6830916122428f8fe78ade063a7f2c2ab12793f8e74281631fc31bac341870d0a3a122a735c3350dc513ee1f085951cd613ea7efcf0709f93f76367867d0e193f6e01e83fa9fb31fbc3804fd7890a3b3c3864fd59d6a3e7a7e9c74110493f466e184fc9f9f14ec0cc4fcd880602f47cf8fcb9e9210727e4c597024613f27e3c6d9074a1c9a7e2c51d0dc53f0e3758fb58d9e3ed26e7c0bd1b9d3f0603a8fbf802604d27dec6f90e413eee3e387609f731bac386415d866a05747dbc5210dc53ed6341870c9f6700e40574fb18daa0b1c35c4faf8ada1c327d6c5710e1d37de2aa8df69f571f1c2444fa98dd63e9e367870c9f4b))) (q (q (ReplayFast.packedGroup 6 0x485e2178e2707f535966b58d190d423592334c669242b0a9404d8b80a427154c09f815e9bcf379c2c55211835206b412e517f8e520e1c8bf85c6a41f3c7c357520d855618dc3575157a2ae20821eac3d507960e1c395520b87aa0f2c1c6872a937f18dc4df4f73885a3dca3aac6af0ffe1d52904c8091e5d0d7e08b835ea40f151427e5205861e0a3a901c60f0c9e19c2900c611039547fe3478ffea3fb194433851fb8c0e47e6802863ea3ef181431e91f58bc619c28f9c2b1206547c6293852906491ace35986fea3df176c2f586c0a3db02f424351eba38e42e28f4c6b30dfe176c80051e7809201ca8e6c6eb239947963948f75871a3dd28f1d1df189d47862ed85eb0d7d477e5de8157163d47760f88d2ea3b7093433b4d699a2e358c34d8d68a3b30a9468b51d7a38e46e28eac13f20452f5616a8bd4a3a7323c61d869b1909474636c8724a39f1bc47fe900e9adb346c6b6869b1acd473685e8f84a3971ad48d651c98c1a183c28651c78bba17ac33851c585620f2a8e1c4c118f13ff62d48ffc948315142a78a40a38312a486841cd8c2207328dfd18b0dc546f6069810a843308641b051bb8c2a072a7b2c6cf1ec946e630686bea36f084c14a40db81b600828dac3871b7146ce3ee902ca35346a440c51b18446300a837c6f120dd120e29384829f3b0df47ce503387120f2a14bc29720660a5281ec3df0c6640f28d7c54b0b721fac3ee8eb502b945fe2938fbc88af39c46e185990a8a13e422b917ea35b185436051ab86b60c3c14844e78d1e1c9c2c2849f0946101427351a99d0a3e126eec5af0df237741b051a78cd61c0a775c3351dd5115e22b8700a34b3cc475b90a4a347389c0b951a1a322467e77c86e0a33b1ffc3cf4fdf875e394c3cd857110353bae7ef85211dd5466e78483b09ceb156c2688e748eb705fc3ad5199889202f40c78fbb090d465e79b86e4a32b0aa4151893c9e9f3c241da4e7986f639e46f08e851e9d464e15083b49cf30cec73c4eeb8b2a3d82402c6cf06f60ecc77587990ae220128c8c6650e053d3e1bd86530ae23d3a1d6c3ad22b9463e2a9833b0dc938ee2a98e3aa2b705fc1bb915aa31b1b7c8c5cef90e014626224840322e92b265648afb0d362c0a8c3c21f0bb607328c2c0a1014e00827bec5451ef909c613a82710e4d328665091850462088c68151859a6a08ac6745183835e06ac1935181888610f430483fe91c3130425f84ab11c145fe27485950fb145f6436887100412c9631a8b24a24b05148924663897a198c1f1845c8dc31b8428986e689f712f431a84fa9cc71b3c2cc8e62a2f716542a2863507c23df67be86e69ffb05fc7fe50cd8a8a13e437383df219945e62a28fd8a2e30de48b851778d9e0dec7314f9b81a6134c7cd51758d9e1bcc3418fd6a2e7199431a84bd0892100c7c351718d9e1654731516f8ab613442e24f078b320f847834fdf8aa6048c7ef516d833a066c294857b0b8945ae0a683a1033945a626a84a122cf14942e244a181a61a3c2504419a1ce0f7c3738dd50831446626a85c50a4a14a424e85871ed9372e2f481ab035a17bc3488290920b18dc31a89049a27372c68950af8d9e42ba840c59921013cb62a98f2c9f3315247cc4f2f8aa63cba27dc54309f53af62a48ebc8477194411d5113844a444a51cc4b5147143ee0f99118a0d70e6487d4dc5844641aa2a0c5411b8940a61cc9028a2cb187c70b50e58b3a43928b1c1410331458601a81c4a123154c84841b9829a3d0a0d0c1a103711fde01487f68f9b169c3e6515f82820e12873c55521cd419e1819066a2bb1bcc1bc8652a21b0d0c0a2910ca2b73a740c951598b6a130c3f691578ffe1aba70cc4ef1c31125e2c58091092d3a0e36c8e829e1b1b3c7864d71809e108c2064d4f9ae20eac6a7514987b20f6c2f385df0aae45228aac3830795454e2f385df0c7d21ee332866710f54036255900c9eb70f641ee8f5aa2a315542cd8e9ea29f0f741ed84d5229b034c24e514b87b20f6c2f385df0ab613748a4c63f087545162ce85c6a2870e441e94bc789b24512598c3d90be2177c2ac85071d3e04c436047f597ae2f7416a8bc683df07bc8a187f5192e07cc598514786fa1c3e387852103213cae4448cf10462338a444c2230456345a441c5af09e20f6c440c6d91e5512be25784a90976220a257c889095e22028a2c3d907b601c42af843c96e32df45c6822716e1450e0f78b371956078466d488d824621c233ac14d065108ee11d86749117222c44383e111194506118822b046a34446768b8b10030224400473b89623ce439d86ae818f031c228849c9fb3165c7ec84fc9f0713047c150e78b36141a384c2a521cd1c0e38185630e11439e33386aa9ef3152c7bc465d8cba17da3c5c78b05812a0601d90e694f729ec542822315012b16305803b03912a4e53d8a9304622a12529cac50452294a897d12f0f0144fe0fa822f127944f6305913b806a072289cc2e7064944de1788324a25b44b41475135886e01da819c21520650afe3b5878d037a174415f51338c8e083a71dc13f1c7544c601980769f0307647c0512f8e6e1d3a896c62b0d2144ae324820ea253013401050c98c8e43243b351278ece380c0e85125868205e2891c66d0bed3dc60238f70917f22fc25a88c2a243152c2de50398a8240e288fc0270369) (ReplayFast.packedGroup 6 0x3f7c73e88f30aa63cc408e90e71c520f64309842107e61b042f986b50d6237440a78de91c1e086c1b14fdf8662379481f8fdea5271d4475a87411ce21e74409928f8e060ed493fc6a10dc140fe09f84a51ca60dd419886d91ffe19f494784cd207e0ab406483b5131e1e646f081631fcd40fe2cd85551152056444f4fdf9bca129437c888f11e20ab49268635139a19f43fe86ac9f6f40fc729c331075e1e743ee8fb71fbe15947294fb78a2a3eda81fcde509ba135426d84a507660dd419886d91ffe19f44c68997207e2734201856124fd40fe198898d132e273420187c5103e40fc2424f17855a3c5a948c5af0db205147ff9287891e14f281fc56d0e093f16347924c938b0ea41b689c49e8b0ea47a245cd8a0e17347514f4586da3b821d9c3b307520db422a8c6123d628663328c5c87673d141d483b324861cbc7e28599250e40fc50c4f459fa23f147a283b2a51f1a3c2704f458cca379425286f9251e228c15692510ff63d14355528f8cca3794252859b0df21354322896b12ce3e2622484030c6a3e22946c13f031d4a2e332854f0c6a1efc3815289a4f220227e2c5991f8a4a1e2a585b9250b49e43f44fc59f8a16648bb83b30752490c4d4528398762c8c0f98c02a4ff1f142424fc587663f441cc86d91ffe19f41989281076a3f141988b2523413f166f284a509ba1344941927f08920cc48c882ad1032207c44781630fba12142a98fc4a5070ab4456527f89a2129436c81451ba249fc2008449090a49e43e152818f3649e67389190a4c7126429e49cd8c6a153c4e652559ce242021d9c3b30d860ea41b68c60938b0e8c62b43b38766271281fc37b1e693f461d48ee29b2712f493949c58d862714641c643142f2c9464149c5942e25b44e286c307520cc454c4a17938a1b0c50b83a911d60cec54cc34718a5285e2ca85451dd60cc478688f911f60e6436c8fff0cca464493191a11b2619f484d88190d4a495447a49c59fa22a6493c89c524ea285c1cc86d91ffe199431b82a90cfa40fc35452758d9e0dec3758e7a95333f441d486c319220cc43968a99152e157c0a283990db23ffc29e8f5f0cfa10048c89263234218dc40c86a524ea27927e8c6c31fa22a5c64885450abe0ea40a2872d0db23d7c49f896b067219942558ddc9fa31b0c2a28a97153232442ca855f0752051439683990db214f47af8fff080219f493f844925021294213848502e61f0c08e8fd0a50312ac63d527f92920aa493143b38d860ea42d9927f19210a9e19c82a7076549fe771872ea4fb0ccc932527b84fe09828cbc54f232d2c9e31a8b26a3ff0e648ff527986720cc44e24a05940a0ccc4e852778c6e18d44e84f3787c23cda402c37b1009377615486371bb949d60b18eb0a4e716541f086350fa149662249258a4e318dc6414f378a8a165427c4ddd9e6e1b9a6eccddd0b15201636788050a2a3762937c6d924db0e647ff475b855218dc19c875a9b9316bc0a286d9068238642118dc88fa3153c3e8525f866205fc1bb925f0a2a394a92fc37702fe0cc46d68e5324be1e72935c6cf06fa1bcc3299269905a499e3ee86dea017156c26885c29db737cc80583fa8fa313e43e88dc31ba6202476d52658c6e1b826eccdd90dc5491e1bb8e8f1e120eba6eec6f91bba0d8432dc65b08a5364e33284d1080a156c22a82d30662491c8d086c30c661a946c98f8d0c1e10ea931c331248d49861bd8f84a4bf1f747db525d8c6a31fa92dc7fb1f05496625684868f7f100c22484bd1032208c41081630f7e1edc3ff848708c23ce435780bb0132016c14d8106a4af1554714525582c6147475852538ab61014268843c9c370f6c70d52519ce21c0a805c60f04bd3cf627485531e7a1b8c200900aa47f19f491f519d81362e6a81fd19d07693e3626884050ab640fc73a4f3d8aa61b8c40488111b8638e427c8f3d02c127363ee86e68eab3cb431b875491730cec728866524a2494c45c8f8d139922e619d8e511171494e15486371e6e3cba928c4c10956234281ec33b0aa61f0c3e28dc30fba3ad427c86e7207a18ba927c4d10d1e3fe42c2924d8db20e8c393524b8c6a1aba924c05f017a100c7ea862e8e971d2c07b52479e9e46428ccc5a92331145e28b87d8a333112405e84ad2332063c28b87d90eb9491622491ce819b135406651bf817636ea7c6c599027e154c05e92450a3a46fc37185711f1a201a922c0bd089216648cc84870ae23acc3e140c98aa6017c31a80c89cdb048c73647258db20e8c39252438e5a435250fc6eb0de2287a8cbc635232d41be2cc906ea4831e6c2b88eb2a47f12ac75850858e6a1c826dec4d31b7928ce3538f870ffa147484247e58dc21f9435347ad8892058c3d685171d6128965198377144948f62f0923b8be61b02802c5d9200948e62ef85f10d8147d62ec91f4a46f177c2f3863ca46b188c31e52338c8631da918c5e10bd218fa917c5a902fe1bc422b522b86520c8436a82d0920f241c030889891b748b491588da9fe3010c7f8522d918a277c02f8b22a45718ec0318b46a4531b3c379837d104d489e17b9225807e072a11dc60d047538ee02e8e3aa44710dc3214f9189a63e42910c6371899487e2ed85dd0dfd487608b82d0a437345c65e822f17193bee2a98efb2425109621286429ee73dcc8039150a43315547148f7f21cd)) (q (ReplayFast.packedGroup 6 0x3bdc1a0897b134e0ddc1d1894b06723122206c2ad07610b0602b80c90752104416084f70752103436646e789820ce46ee42bd82220af43a681248d9b1cb445c899c8ba3047420ac3411cad0b06064805707520b04208c59d22363c6439642c18582015c1d4840d1d3a2912206c0c91e32015a160c0c91dee015a0a7cb2518b5048616085d1037903260648e79029e0324930882b1ce204842cb8e8f11d904860649261105e1ffc20680c924c220ac73886eb0e160ea439690d5024110361d4870b248639f448d859d0e5a420c2e486351132129426682ad1e2a24821f3c59722ed053e064812d86f61c2c1d4872d1e69048648f859920fd03260968e7d075203243969083024201ec3218b23245a017446d4121923a047e31a87c0819339f420690910822288c63d833b1ca2053c2cb813f1cfa032420a88cf204e2722064c33b1cba047c090859709d2394409f85a9094a1334469863501921f443738839107623441f3880910221f742018e710fb63e7c36886cd018202fc7bb86ef0cc21c02469ce7d12e9053e73e8a2111a618d40a74c7b8822288c2068e7d11e23cf44478635099a131c7d04a23882239f4206909118f60cec728813f09b639f45118597082a25d2511c4db0b3a39f45108635246612c48b48a2298f7103420888f70b2e3ae4294852709b639f447888ed22b6491c47a832d096231ea208ce7d081a424402b84111d0604fc19d859d1cfa1b641cc8c831ffe14a433e85c5094a13347be863501921b9c7db88ac9efb04fc454902712893a0e02b8e7d1d7214a46414415867618d47be86e7102238e431784151f41320e7418b250c86320c17a8c5aa07b38e43174411a07a39f4848859d0db20e6447b88f1111e3ffc2cb8635098e0ab433e87d10d5a1fe43fe8de102c61f747f986e70dbe104419685211b9e3a0c47a8529141940f673e903c829f131c0a79233099a288a63dc05718b20e8c19282e918f540f681e8eb89f4331ec7d08c76a2b716748b4503d8a52149c1cc82c31ffe0cac140864306b60da4482919504ea30ca206ce7d1bca136c206833b1ca240f409f833b12ea0324452503d9bca39f426d805707520e641618643164a425c15c9195186510366f284cd09b6129473e840d1e7b23d444788ed017a0ab48ad440d91ea23c444780bd08060ab431a840d0cfa49ba096c12d1e7a267280bc395212d3cf609683a90e5a435445c4e9d8e5a318c1b48f689173199464591d719211e4e1bb87928833199c381412d825a106447947558ab63cf220cc33b1ca225dc02b83990586425c4ac8667202d04b674e916706763944332813f0b3216a4096897b22f625d420c924f117110662ad833b09ba191481e8f3d0aee15e428e8f21249a48fc4bc412d8aa604fc19d80571bca129409688a5055a1d544a0412d894a215442b84d509ba25e44ba8449080618d44e6841914661ff47cf812d026619f435780bb05360a8c1d1829712a5459e74e833b0cca405e02b82c30732425c33b9167202d425e1b49096a4ff00f40584e9d9d3a41ae19c88e69d3b1994928879b076a0aa447341919d3a0642814d06b205219dc8b3cc4f05ea322281fce932499015e8b38057207e49844188e3712de49d62a58a98a4bf167482d52498b2e481a02bc05722ce25c28cdc63b0dc1102e1f780710815459e02b903f0662459c2a58a990fd21fac3f98e710fba1e8c9475167866249d41f989eca26349fc381503f80ae0ea492186c3207d416e396911aa07f0ea481dc72d19213f7e39690829cd3165c201854f1fbe1b84196817502f2047402d92071cd210727efc5970a9e20244078dc31ba6481c79c811d00b605ca7e8c7d3088e40ea7a2c0bf1eed36be055847c94070fbc21f4a018cce1b844ffcef90e05271640f87dd24f926ee2cb8e8e919318dc31a89d68f270e8c63840578f26015c7a247498de2466c38243b38b3a13348b38ed480af0ecc02b8793138a0ddc5008e7d0b3a27fc3a48de50b8a1b0c2928c7b098e12c446484a114051d2626d84cd1192280c15680bd0e9226ea3c9c7931fa1283626685c4938313746f248cb8aba17123c9c9c1073231bc3618de5200a1b647ff80570d1e1e4c73e84db1b5e31a431a8a0d11960ab405e8c2d04f62e924e0c9c11fa13cc61fa915093833cc41ba805707661b647ff89c11fbe0cb419c833b0db2103c480855d221e05140bc8175065207648984fdf86ea1b647ff867d1e62015c347863512d61b842588fb788063eda4e0c67d0d1e18d450884b108063edc370833913813ede403880902c639c46eb84849e63015c3c98e7d12cd1e4e02b83b312d1015e3c980571e893c962c285790a0a0fbc800860d08f138a63748e589baf15b42b087049533164c2dc49cb8b261cfa3c9c0571fa11cfe2a5905a881b1ab439f848a829f04fc924405787660ea492f805707e6272c73e814e87e70cc493e82a91e490b760918e5c829f0db44ba8c610c6a40146d78c5a80af0ecc02b86c318c2053c1f982dd1cfa320a1f9d10f07520dcc1598947055230e20a7c3a90662015c3618a9880af394c1ba83b31f6e053c02b8e7d05bb0cc445582ad128e0ed46eb927c80af0cc42aa8de509de16bc36c814525223ffc6e88629081a387402b81730656047415d8b2505ba1e4c370414f9f6e15546f286f91ca60dd419883b32526) (ReplayFast.packedGroup 6 0x3a1471b82bc90bb06bc0d5832a8fa309ec92647bfa1e61ab23dec815075d14c616190168a1f1a74625445d8c6e0aa4356440b92e2048c4d3411f835e06b41ad40bf8af21c82032c065017e443c08f85450b2e015c48f840b1302130c2da8f790fd604743ee8ff31fee3af2205c0710abe15142cb8145224a05cc4a18965023a49f476e84fc82531bc4810411f80ae02fc4c380650252443c39a8057023d04a626c8445025e04c4282840b0252181c91d41298ab2167c277844507de01c4792812b087a14c470d808b089e1f42032c05713061ef46c987bd0a9e103c22e80bf0aba143c02b89d3164e12f409480650e5a28d42e5901909aa28ba094ca07018f4a2493e4065897a199443e887f0aba166478c9125082a287402d806b00ca04a437880210e0e208c3df87b7145e107426a8401018d1ef622e80bf00ae21743de47558d9e18dc3aa485d8a8a15740a28599130201c476f8173065a047427e8dc3101221663e586e08fcb1b641cc8fff06560a041b147cb8c6e250a3dec0bf028a143c02b89d3145218dc76f832d234102fe05f805711dd1d562a2873f93fe1b7a331c6090c7d143e02b898308ba379426a84dd094a490c05f80570b32198c39f850f0a9e289c3328449239e286c77b86d9073227445028fff0c6e19f43f2473f80ae02fc22e86631bca129426e84d50b3226044c286650c6a1124201875707be4544873812f02623dcc8f58c7e8cc7379426e84d50b322454945891888bb015c22e8663145a1cd445c466380ae260c05f845d0cc6015c2c9854b130e1cfc038855f097e16dc7bc87e90fd604746e187dd02e605c419690cc8cc71cd402b88b9122d15ce3978c628943183c3068e9e88bf1cbc62a445d817e015c47789830e6a19946458ef723d632420afc15f1e4e3ce20c7c7cb0eca063a22bc60f0ce50f9637586cf231902fe22f8057017e3ae48418e7d09b614942aa872d130218d47d084b10942261205fc45f00ae115c4c3898307ca137402b8457130e117c05f89731dd6259422e832d05860f9484486450e5a15e42bd83990db20d8c7818ffe87cb0f9425e898088bb117c02b8457130e3bac4b28665017e25cc3aa8921131619142bd902888af015c22f80bf12e6379492184a509ba135437c89830cca26047c4898487cb49cc4c040bf88be115c26a84dd094a1bc40bf80570976260c2a9813f0b521664332885d10b226044c28635139a11242018a330f7a3e7c2b986630d0219fc22e80bf018213ac27683e51eed115e02b845f1bca261c378817f00ae16a44c1894308ae4822490d17b1301117e22f891e8eab015c22f891f0d9e37944c18553027e16a42cc89871e0e1d544c0491f80ae262208fc643023e321431b89d08fab08841b7445f8b66154c0a880571532117c3f3891f0e6a2a6c3ea8eef13151f567428553027e16a47e186cf130a1f54267844b0802453248fc55315321fa473880570b263a3c4b947bb8fba3cbc4a1445f80ae23bc22f80570e6a315425dc33d1285117e25d832d0b26152c02b898311de42943f487eb0fba117c4c3922f0dc625cc3678ee31315117e2a5832d00ae23bc09f8593214a1fac75a816100b61d3408e845f12e60cb42c989430e6a3bbc7a386cf1315117e2ab859300ae23bc85287e91ce21eec3f38de1027e05fc6d9906f031e262c4aa80bb0f260acc7c88579020e04344c285070132117a39fc9871f32260225dc32d0b26015c4c188ef130212ec852873f0fd21b3c738898b1d1e3b8c4b945e38bc619ca467c8cf10212476199919a91b7194404948d39f0a397c92448d19046233e71b92749133199c27d85b49077197c5b8822d0466338a41cc5971cd91f4626c83ef08f5015602a8e2c8f9f208c71b85b48d771aec7d84791867e482a22fc3df094a117a3a6c59323491cf62a286e288230dec772915c857b418c329412789b63792092c5771b7503262c4879280af015c1d480c9024a1c2c3979261106238dc93a882b1b860b4c09381511dee1cf420a8bc1082214fc1a482c3134a31142cb82bd09f11cf608e924913491046930882b1ce220c471b9275024e3bdc1a08c550672273c4dd89ea824f49844188e3724ea39e447c4125824a1044064805707520d04093872f18aa0ce44f64127824a032409383391299049e208805706823c6477b81250192049c2cb924712f9049e1d48a2507463122092c4110192015c1d48ef70f6a1d3478c82c30e5e31142a58a990fd2370c2c9815105a6049490389a6824b069c08887910e7a049c092802d0a811d363a684108f83177c010474d8e9a0ce43da89408f271b641d190848e9b015c3da8ef70a962a643f587dd0fd2370c2c9897b240e1b8408e84150abe25d431d89408dcf1fa473886cd8b263a3a15ec02d057910461d480c90e6a1b3419d8c5500ae104463146cd8d9a0ea4064873511da1e4c47d447f8896133c23f46cd8752032439a80571dde318c1b486cd18c60cec2088c548d9b249448885d18a962a6433384fba4a21fa2208c2f519210b062cb85d1240d0326160870b01920ea4396911b0b1a45da160c2c10192015c20885970aba44940a28415023a481c3e7881f1d1e13ec4bb8e7d0b3a443c4ba85c5114a18d426384cd1cd225e227dc597240e1f3c40f8e8f00b6151433284fb12ea01c44a086e71149104616080c900ae)))) (q (q (ReplayFast.packedGroup 6 0x68a8b3c6050ce1456e2cf83ef08f13b5e2cb8ed6a2b31bac77286528f6718dc3d9514d89c614142724087810e02c288ec2d51a893c763238fad01024472168c4f305a137566ea8f1c8f631a5c38144878f5e1ec40b18e71090e1584747514796a2038c58948818b5e22026ffc1431bfd41b68368bf0993308b464c45e38bb2178a836cc1904522d4271dd1e11c6137160d581ad0525330e31b833d1c75327664e906d1b8a339264ecca91986089c64e418383063db210cc0211c1e0862514c4b914513fae12491609f5b180411a91168dbb153c2598f491d6a3ce436e8ecc9f171a0c7f58fc29f071a0c25c86eb1f061fe4763c1631d0a3ac428e870c941b16745064e7b87020d9419f8e9705860d6c13483ca9b8f149c8134dc19b82434248dc54b1d8d125e24b8726920f15744838f7e8fcb1be493786d9072e3c040c2814d05161f9419482c3068d241e8138198902b152c7c5915c8a371e6428d88151d0a144c7d64069828601a46e348d98d9e0cec73d478b85860d8a2ebce27122d02b62cd8e27243102960e0866f04c2029405680208bab0f5c2eb45cf8b9e17543c581bc8cbb13c4279857f0b021972460c9071182018c02e88d8920f241c48d512f8aba172a3c6cc5706963072090c7810ed61e3409051198102191c10847718c161dc287ec22b0f4943ce12882b8a19b090489e50b197ee30ac0ee8c089a8333145f082d91a81422e0738b50886b10d43215085801208540e441bb8bfa06ea83fc589033d3b362a88ecca0fb0e3c83e5077823a44320c0c1811ed934fe06e916a81a313540684bdf82e2485c6f24bd997b20b6c16c8d3e97b32f7c16a8bd897832f0416c8c44880f101c22050638012418a08ac115031541d68fa8e168b7b0e0c2de4713828a1c4a831c08f16cd41561e28c8a9f2b0d9c1ae4ec980e23b227c8cf911f2940e6897820a9837312460d834b187940a64118e372071409e0bc8175009200cc87e47c183521f040e55021806a406630581caa02f13d42778138a027404c69986991a59404e34e869b1b213fde13983d29feb05048454ff38ab204bc8d14feb9d9e122a7f3c0a9021d3576181922493b735744ed4dd9873e061437c85af1bb1147e28a851f083905562a8851f02aa1072284c5590a113f6e0f2874e8cb3196410f4e87a2423a1c8ae4a2782c63a145134fbb87160cfc1e74fb78e5243527bec2e5047a0d447be82d10032461a7d7c2f923753e860fa91169f33329c65d81e919293e565f88bf503fe2ff26aecf951aba08bc5c94f95846a08c45bf49db9986276c6ae4f919f2207d40f88c4c9f2330cc0fc8c28900718b480945bd85620d9c1e545bb8ff2200c0b18e370b7616f42b0851109093e265f58d6f05b6335a775c11502693b7e36c8726944f122c244851d1f5d034606891190aee15ec24e85391ed91c4e1a18ede891b12dc51487e7144e3baa0cac1950326147c290856f0ae2123476787129eff05040ce4f7d801600241a8823d043e17ac1684f7b98aa30a41e38c469ef30ab4789904e9eef152c83a4f73828a0d0c6e3806f102d3dbe39483ce9e8f3f5c79ec56702793cd6754903e9453058c6f08a289dd716ec2de85611dd53a661bd85a3896e3a643f385a29e4f164c6414f258daa3fd2520c54b1481119e2339202827b153c09e4cb589de32d2760c54f1d813c562a18ff282bb154c0ae475f89661d7a22bc45708f53c1e2c98ddc9dfb05fc7428de10de6451a2d1c0bd096e168c2de85650ac214440c98fbb23d93bae28a818e944f15942dd418f817a063c24447a1817a12dc2d185bb06ea1f9c3938de102c619f451345a3896e16ec74c87e68a370dec3cc87a10b463a1471b90630a352d9e131920104b9276e1198b669183230402f89da8d8f18343634edd846224f275ec2130566098a6dfc3dd07b2120224fc68f093d28966df827b144927fe26189fe9d3b15343a64e9982c6378405e81950326147c7bd4e838db20e8c42e903e9cf314e41944e6d8c6e0aac74c4e6986760ed2227c44f012d397e36c8ea507ea14a442e8ea89caf0ce49324e55899216f2728c6350d4d391e240847d08961392716cca319aa08b45b644cf8b26392a24fc0d3099e112c24f4ddd9b821c1a641c6f10cce1c1a371c3310dc531ee19a8f10989716b477e4a9b896e02f40b18de10ae215b47f543f787ee141a522c0bd1fd128d622282ef0a0928ce2a589191ede1faa06dc47108d2126a06bc0d701b5289e51384b71fcd28a605e8a28945f0cf47a34a2d80be3e52514cfe7144f147c24546af8cce0a943574a258896132c7fc4a23873a3b4a510c6d920ed287605e8fea943740e472a891c940f0e8c1388328940b18d48ac49ff896a289a1aec2b32161065e1ae819693db188c31f443d8a724604020843c93d7395493e49d38d0626124dec4bd1c8e1a0c22484030f8a3f5c2b4852292273a8c28685571be5163e2c78123235d0ffe30783fe920726f44818333122526f619a833d137927461158c1c939f12ec47749c99806077460b492581563f6a490c2a30761247e11a8c349233130c2de49178a0e3dfc7514915872a46da413c6cf104d240601f81c4857b0dec15e83ae829f190c0a748b986620ce419d890083c32c8c60181e1182d02460488106857b152c15e487f8566084c147487d8566415215ec7990f42) (q (ReplayFast.packedGroup 6 0x206c41547618b4a1bcc3b04885868a4632373c39322c512be3da84af0dce452c43a46e7895e217c43486e7110e21d42d2888510ca11242ca91c30fbe21e40be81b92399221e37384af10be21c443a888510ca11541ec915121ce17b42f885df17ae19c4360866510820bec180833b1aa522162ad83d907b6135c8a9843a8dcf152c41b86e71ca920f637983790d063b92257c5f10bbe20f442f8735095e1afc91b8887110a366a443c86910be20f439a84af096a29042c988839de616da257d2371106167c43a90f5095e137c6c8488391062cc44204883867621d45198862907b48dc42f83d9001e007c41e8883110e439c8a8813505f60c0487a884106763542443d0f5108221c419d919f137510f637885a5089210f241ec85f0bda179c3489237069221a41ec872d252a221c25886351b2236346c2836f111620f427082ad0b3a34cc128824f1b7d222e84190d511154a563418c8e968f01d402f8b46a52733545cd82291a094a46415928f9ce24a2e2cc8e4aa5130de476b5273844a2d7a92ac59f1661493e27883db0ab22202923d0e720ce45427a8c7051ce23d4283fc3a51c82053483f51d582fe475261ec2db1879474615a9142a39b05fc4225199871e458a862c13f233141ce432910f106d40e61bc8f1b8de61a0c3884337866e3c6a814c5471071408e367873c9107157444141298e7a04a44044cbf97ae003c00f910d1cf604e25ebc59b16611fd65eb87f505ae0b6465f49d193a22fda036c0a900da043a7b0c3351ec12426199833512114036124923a9f9b04fc7e64fab86ce19da323c64722253e9e2c990291d1d150e2a186350dbd2c360728b0c9deb04c477a4bdb9a762f6a413c635104d3d0e30d90389e77387471380729e53190c3cb8c849d2f100c2588683218a3e9a745c05f0c6a131c762880f1022374c71c851e9b6b20bc7d34a1983be34520acc15912791e2e780818524de1be46da82850f160dca064c3a5029a03240cc4a078daa0b3419249af86863fea463c6d9140d1d7e1b2838724de0b0c19f8e911d2d0a9e79d893c84f312e48394195854e24f20bcc75f12ae39f40ca81790cee256445086650982322c63c87290b7e3eac4b0419592ae1d7c46389af1cfa25640ca864509ba15dc33b86651d1506564508e7d12b225541bd84c1032a256c268916f18ce47342bb82791ff126be4aa8e7d1e5226bc2cd9022935f25544d788a11cfa25648b7895b055a3e0a4d7c70b0e5a4222463c9570ebe231c80686450af642244d78f430e59231e4ab875f1cfa403450c88c69d133abc1b74a199cfa19dc794836f1431231e4aa89fb135a231c7aa836f1d1147361568c30a0e70dec0ca4f299d5e24a26beced7115d26be322857700e2137473e89ad0cee35f479089ae9afb19942ae84ab1afa44941b945178dd61b3c25584491f861a0c28b8fd6832702f41be817f03251d8634187611f4d05e64e08178887b41cc84041799cfa157426e90891e5201c41e48179087a05c28e1d15d24aa20aa811c95912a645c44ae4f4382823d0a3b0d1750a2f145c41541938ec2064a0cac6830ec202f40ca500d80ae25523afc75f12ad3fa63478fc69dcb3b94388475f9cfa1d7c7f486450cee25544ac88a1055a199415c8c349fd339f433b857712b2199464585bf23862284745cc7909563c844ad475f92ae39f44ac875f1d5625847d5857b1d153eae36786650dd616642ad916f0b8a19144ad84a511423da67e184490d0640347c1882f01ca3eaa3afc9291cfa256447485990ebe2284844864513821ca44ae89610f9a19948e6922d06fa3bc44a9475f9cfa1d7c394867712c213043328c7909a2256c05e8fc30ec220bc3e38fe88ebf39f47b4456b8ebe148c2b5902282b715440ad4fd5874a4742766c0bd0966100c09f8fd51d99419686590649f9b154402f8fcc82f705ec1b1524387060f4a607cc0f03f22fb291fc38907a548ee17f81c69f8300cc7e04d59871a0ca266ec6651ab1336666e81f519b148ce08e8ec89d2b14a474a522da45a254218ec31b063a200a916c12312b9489618e853ca42f103c3214ac584422b12904c5591d3d481e1108deaa3db47b45aa49d193a23172612c169068d2fbe1108c2517de08b4114867717fd2fbe612822117de08d433b8c22a1e70f0c8795203983a08a45fb50dd91e6026c4474c25a34a088461291c523da0bfc86e83c706e5480601f82fd038930961108677191208b461251ed98ba08b460e4b4fa3da2d3c1118b4ca3db08bc1128beea3af2d541128c1ca34b46948e2c2210ced46de17f86c0a35f088405a51a58442468c05a8fe0a347468c119822d1831468e611822518693f865a88b5b044e2d3a401c1d91005147e28f8ecc90670ed43d188131cad1d963d18eca8ec31d9441987610f8e02f47f050418ab613448208ff887d7180c1f5876f8ede06828d0cc2d078e315a7e3c1b90b123f1a8cdc0cf22d545661a186d9065136ae1bd91588a77100c259848a892f15147b2419b9b560e7c37c853b092e066a733ce670e0d46361b591c4a30f15741a28131015a05c28c0c375056a0f4a3efc6f109d21f7c41189ba9cdf1a3c39145159d1e20644118de11c6e39bc28a8a98a2f7026c5ad49078282241a4f6c60b13d9357630a8d5ca2d314f421481789bc706bc0d583208347380c6f78de30ba6) (ReplayFast.packedGroup 6 0x29ac3c18111000a06c415d822501020b4c53483071b921d9c7018def225629d404b8a67035618ac1eb913314e504460028027044a02041698111024244ac15f878082430694002812107fe2a541a581d5034e2b641468a5a834f08940d381b104120a6c04c83b70cbb097449e43b7951e0edc146871d14c5069e0ee81a7157507560ea81f503ba2af455b8ab916ea2b0a0eac22505a607542e7cab715720bd456143ff834a04841a583ff15b22b9c17a8af687ff0694144831515c106960028027036204841a582bb044a020416984f309de0cb46e483070ece1db47018def0e8a44ac0d2913307fe0a248dc8b0287ff06ac57a8af30c560f5e27984f1205506960408225225644cc10785d31fb62b0455d8abf0c1a069407281a7851a29620d2c2250102027c22a9104800b29e4090834b000a069455485cf000a069419682bb0a5a14bc17f8d21160d06962e7832d0576069a04bcfdb0ba6444a002c5cf044a020489587810e6e00146e281e503a50016040822522561e1433e812106963b3c0e081bf000a189473582570d361a5c57d40058352020410481a50132160c2bf84f309e213bc27a85f70cba19b412b83ff14d62b9c574802502220f5c0028045012e0082767c225127a07fc0fe8ecf227a293417f8a4e9d9f2bac17f8b009cd71a6c57545cf9cd6173a554cae705122bba2e7c5cf02420d2c55283151551173e76785ce9de707a45554ecf857638340d3c52d0a5e0c9a090c1a70242173c735ce0d1cbf2b5c17f8ae29c1b0bc453bc2f915e1173e5528211954e0bd45584121834e089404082d3004e04840888a7714d104862e78121042129de535878385ea29da39cc7830ecd0a1e52582f11499069e112808105a60a1c39c81a6850f0b4c11280810f061d9c14347839bde082a39cc7390f06082a6e4c02703e206d26e2cab915860bfc550428794d60a1c53881ff223e299417f8a76850f29dc27984ef1bb5025e143809694af039452b4d2185120c92362c4f309de185417f86c496eb0bd45ba4cf1820a04041304ce5881e01ea3d5c61f0f551c7638e872c8f5713cc27886050f55327e207807696ff00e480b4b7589e638925b8cd2116fe08b4672483b90762dc41128cf096d320ec68b4b6196c208bc1198225193d2d865b08b6904462dd25b0c22704622d826b0c22f04662ab26aecdf31aba3a7a2a3c339129d14ae2a38fd8892b16b429584950b152d3e5a7906c99b73a147d4451b86f6146a511c6f914450216042906280db136403643eb805e0faa66cc14522b102b62aa80ac997f08bc7d043ed8c060fb264bc2411c192a068a7848a91b700d47d7465b848a236a12cc2591501025604a865a992b3d6c2454c9387b2397a516c54f14590a5e6e28296937b169c4de415f8aa2057a3d6c5a50f5931ce1ca91aa987b12ac8c449198aa639aa481c1311b9115262a489188e1b22e448143ed805e0fb229dc70d1d9e14ea5e3c1db06512d3637d8f2495fb090c05a4a9b807e0bdc0e24a478aba1cd2000c0030002449c6d24a4585d20d4c08c8dec943308c41198b4c911b0b6466b43f78b3e0fda445c4e1228a1392434c88b10d23e640f281ed1955222e4458cd903e207e466d488b992a324c0ff8c9690d307740f18a1890a7194405c46019d1e25fa011c6010045212e87b882990521a5c34d8c7e905330d43498c328ec70b6461e474d829a48aa291cc8f18fa1a5464545138bba3d8a257c4db22d9129e09c8021028620a21e7c72b079d122e779876310c612bc245874d10ea21941ec800f0be2007c00d85df002e129c1c182b50a26454463983e122f9144e35f86c121ce0d9417d83ca894f3bcc245886510d21d8c43184a70806144c257874d10ea32fc420813f0aa606342d2800f0036005c06f883700ea02f402f8f9f0dba291c29147638e9a21d424588650a26063443485ed0036177c00b86712296199406f8837017a2ea23a6c869091621942a592852381122e2458763091621d443484b51de6122c43a8513111621042a58a4510c6212c196833f0e9a48e442985051119212e26c91490be2177c35f8d61067a212a522c8410b261d4c425488b9de6122c43a8593095e21a43b18bc710c643fc3f587dd07060d0c884836510962474429476390ea144c4348a9b106d122e22a8ef3095e144c434859d0ec641cc73e917f017a122a3b1cef30a2621a42f685e71082222c2a9813f0e5221e434886eb1f6a2bf4417883122961f1c3b1883709722912779cef310bd0a861508daa948b291441b4afda46e169487a887910c61a0c36784030f8a2bf42914a9b896a152c2c985b70fce2a6c72c4ef380ae144a772c5f10bbe1afc648448b90f2218c341848a9d63439c17d91508917100c7d4882f0f8e12c424547c58f8a20b474b4e4f865a393a6c6ce9f0606141a646c9db127916461ec800f003e04d491c850a8a27211474084af895e215a254c4a90b22144c28e85b71fde3ac2060c0c11e892d1e31c8f38895f1ed42574a418de63ed2443cfc705160672257c875095e21a4007801f0036005c4438a411082154c8be8fb70b36155443c86cf1f8620b43ee85c5217e1b7c43284d721e929065eb88709117210400780171b6e48dc43190f50962364426d8b47106d221e27b85f10bbe12bc35f907b10d217b42f3869110f21a0c646481b9f86))) (q (q (ReplayFast.packedGroup 6 0xdb408888ef0506217c42d86f50dee16042d78145047a09f431185f70c0e3622141c559202109f61b68d84847b04843e541d38f6a26220d2c0ab09010446090811112ca38a44b787291d5624ac37c896321aa1b0c4b6893f0c6e3cbc6cd88090c8648bc6db8968822302740888e290dea1be42c28579034a24e44be81d30d82184c303860d129a49f431b80c7100e202411e899b1bc239c43478481083226844af91d5015622c211ec3350dc22024738841912be0ac44148c8083a7074c08881a51c5224e419a823d023a253419a927d018e20444cd8e390a0a484c0318992847b0e3436c86f50af2173428685250aae264c31a86e1101239c48c8899b1926076c34586430c61074e0d28e290aa61ba441c89a4834b0694361907b022106967db81119c52054409086f906da262419a81d3068e1b6437c86f50af206d490e855509ee054437b81a51c4e04d408981110649074e0a8813703a6048c4c3421b867a24fa108c33502462f72107c7292235082630486071d3d07561a18cd904ea0f4a0e9c6c306da2f820dec6d92069048604e812102ef015c495415d867224fa090c6f907520db40ae8331075e1e6c73887030f3a1f7409083a306621b843498d7482bb16240dc86f900ae24b40bb81d30dea075490e811d037a0dd41d4836d0dee16143748579187e05746318c610f1a166438b84ff0a061b0449984a10c0e1204400884a82bb1c14411881f1c721f740ae41d58b1206e40de81d50df2015c49687b51271075637a8579036906f62c481b902ee1be41d4836d026e06f43618be10246074e476837711c906f64bd8377126d06d62aa85cc82ef015c0bb858903721be449641778df20ea41b686f50af205dc90e81a70d8631820d3c5590b9905de0a286d906ea1be41d4836d0dea15e41958145187e1e3463086c324721b048d686070c1a15642e68ff302562fdc62d8c5d04d205dc13f8281052e07d476e41a59676355471786c1235a181c3068d4d197235446a9841703f645041f5419f881e0faa0bbcc3f185609a43c641218e3e1c5c6bb41118e32355a04fc4570ced02762c481b880ff13d416840478742241a01bc66522ae4202012c34102ed0016002804715221a5c54a4005800a29fc04e8025006e091449e4037813e076c03f8037013e001453f8651035a13cc27885f70c1a0c2204fcab902220b4c012807f0242027404f81b50ece380c02381d30e9e186c57f4111800a29fc03f8037034a189430c82d3004a048404e809f036a1d9c701874f1571027e03f804703aa01fc04f80470411027e03f8005033e29fa04ec07f000a29fc1108d61013e08bc03f804703a901fe012800514fe01fc04e823d05fe2c14119893c813b01fc01bc04715da1a5c5774025800a29fc01281e503ce044404e8241006d0276088802503ba001453f809d033f2a9c122809e822300940ee8047041200940f481e703ca001453f8287022229dc56b4111847a0bc489e8ada813f18143c74037a1d20a1a012c025006e2afc0238697158100de01b807f800a325c53f4037804a2a840f885ce804b011c0028a7f05a613bc0888025033e069c0de827f0c4a06946b0820f03e207cc108803704361e9434b876d14be2be43a2807f01ca116c04f421b95be0bd4582421194960bd4527420f8c4a0694104caaf0d2e2ab20d2c1ad09e613c40d241bd833e069c02381bd03ab2abc34d8aaa837b07c40fa8adb05ea2c020d3c19f061213cc2778aa703ea376c575419f800a29fc0d681a7033e09f4842861515e213cc296852f1efa44da0d3c1a7149e069c0fe8af105e22b8a0d3c2ff05f229340fe8ad6833f13c427a803522510446169800514fe069c0238111149207f453482f114d504460d680990b0616042bf84f109ea14b42978575006a0134010827f04fa086c10a90850e4e067c5368deb0c2229cc0888481046627d44d6837d13f5069e0d684f309e213bc0908a65045e07d40f98a71149209fc312803714aa29bc03f80e50c0606f43b68745013e04440d2c6511e65011e0028a7f050a011a04ec1dd1de5011e04e800514fe011c0d281a705ea0a0456141a785022ada023c1a70242001453f8097008e0774108404785a60754553804714b9075616982f503aa2ac4023c047045e449c0da41d585ea29820d3ce0d013a397a0d2c28115710446539845b14dd0276196800514fe025e296852f05020a0c194402790d224f2002c027000a025c08882e502420ba41728ab105d2089404082d31b9207c43b3876d0ed2380c6f787450f12083c2e9874f013a0abc561828b14ad0276156809c82230264013832d012e0894104829b05a60444185825d154e37243b38def0c8e2bb43258e30822304440024027800a009c0d282e505be2a920d2c005004e2b5c1708aa6804f001404b81a7034a29ac01381af044a02041698ad705c607543d58fe505761d0c3b590fd16090aee04f866515d9075689f8aea834b069400241a783620014104829b013209740d2c2df15110486013802514c900160028a8682230bb45784097800a025c08882e305be2bc2088c005012e089404082d3022206941748b0715c6048455841a5844a02045778ad7154e04868958e231b91044617682e515e1025e112808105a62b44567912b0f021dac04b8acd1b922a8c17f8ad2812f0bd456940058222) (ReplayFast.packedGroup 6 0x43bc13389db1c3a24444d986cb1df529264e085550b36049c169891f21aa37947db876f1392292c524925d13bd292e1e48105078e26bc4848d52949318dc6978b4503e6333a50ccd63078a36024face27102d27262cd8555200e08241f549c58d061bac2cc86651d8e403a4d6c55100c62d1a48fd0cb1aba46ec48948cb8bc248f41f5476f8aaa47ac25083ea82e715740a0817287db1dbc1f6461d835a06bc30e465da0d2197245ec03b2031222608680310215175e2ac81690bad220e444888304624472444c2d516d512062408d4a91072d946528233196512062408d6e907720ec6608cb103fa2cb241dc83b167e07c459c483b83ee406a41ccbf7105330741118c2a8f1b02243c6481196e220444148225172520a667a88118466089c5b947cb8032002c05b46b98be61b5401082cf0d711ef649e8c3b182e1eac0f48ebf19091eae4e48c3a8f5338140e28035020d1b5e006801d0271083636b820c8f4b199c627414b81aa052a106c20d194d1e3e01c803b0fe91e26199894080d70714900806a8f0f199c3c4878718691e3601880b68f13199c611478784462ffa3c2c78514322ffc1178b5a8f0b2fc448f8b508adf2d842b7453b8d0614ea3c1cce916ee1de61198d028edb20ec5b44769a0ca3a7a08cc11903151d3e111822f16f117e62fc8cb08adf15bc3a7823519311d3e5b1822b16dd1b5e7958c9b044e32f2343c2311a762f545ed420597b208145e4466384622e1c16a8b8c8c9308c45f446098c1219245e782d91a11192616d82d5179918266539107178517ee00c800b015d17e667582291709174e69b8235170913960048d3c88b3022471f443396da32c41128ca2855f08cc65e421d8c16382a10ac615205d08364448ce283bb0ccc4a741d7809637420dbc29b21be08c41178b9a834308541304093834e3bac83c408399160f1c61a402b85f2071a014c3870c7e1dd436b8ffe80070e1c01480030056199c635402b8052000c11083870e9e30b433b802b17f2325c60f822518ae2d5c1b2905e80572a3c37c85af044608bc62b8c1f16ae0d5c7104029870e1d140148c690c7e181c6374029870e1d143a78c2d03ba302c0ff8c491dde49bc18783c51d21000e1c3874f185a1d141a4809318ca020c6348003183e084c10e86a118d6325c5fc802b0ece380c014869b18d900a6140828518163dc45d240038bf60ea400187670f0e1e9c83082af17f2038434d86a50d4231c46368c6718d61ca4343868f0c2219c4272845508e2103c0148b5681070e1c0498c650e9e30b43a283490106307c001876720c20d2c5fc40938e8a198c1c3874f185a0ea41a48c690106307c0018787055e038434d86a50d42024c6368c6718d6185c23591048107084c49e402b834231940418c690bfa06dc6d282d300562eec7178c6e8107068463286090c7a19cc635843300462c62001ce031bde082c041820d00062e942e9864903ae31b41458c0a81270e1c5fc874f185a1d141a48093183e088c22c8c6903ea24f41b38c5688b3088c321863f1c2e182420785f918d631943f1802f0f021dac3d490fb07d22c6422c922318cd024e1c3874f185a1d14109821d012631a470b8c6b046224f463881f118920f1462b4093870e2a3c37c85af03ea44fc49e8b570462315c6358afd012638823a7c29b070e46841c38c7083bb07740f48bf9069631a23a2c68b0dae49b23a1c38d19b11c7e38f8c0f180d1c7e38f8c4d03be2ff238fc1e303da2fd238ecc47162e080c62d471980ba23c238ac4cd0b911b9e2ce88ca8d6f1b640a68887065100060008f428d2b311c5fb82db17711a4e26484bf117901ae03581708c8f191c0fb81fd1955191e68a81f31975186e39685c881b3164c84084bf01b118662cf90028c2742044e6881e822b160c08a808b011a041a2e7c44b1e9516067dc8f1f0d4d15c637c83628adf2d846568ce704522e02278c5970dd60cec3678f5689371a5434e8c3489030b5466b44618126379a22bd1a31fc1105e68c8d0d05aa32ba1ffc17f06ee1ef21f5d1511cca495a079c3c5187500a601483e881d703ac07680f3161d03ae58980eb173d0f5e2cf8c4a876f0c5c29e434b8c1618fa185c48b214e1a42184c61104ae382a183c56f0ae2399c23042f18d7a3a8a172c4d51f250b8e8a88f3107e21382168c6f50dee3a4c85642bf882e0faa15dc78d187d0a5e0038fbe840b330416b8cb683ab12fc6e09080834f00247d141218c5a0caa088c6f903aa258c090811111da08144be85890dce24b437a86e90b0215e436c838d028a0d0c72686b7243a004c00c81a70d860a5c4ba855f0e263d7c452897901be250405e8333175d0a5e2c982ba850f271436641d582220a1c090838d0db2081437a86f90b0a07540a28343052e1c5c19285250a7e157c2ac921d02e2016c15f89a5132626ec40f8f15094a12c424d89a0857f164c44184a5098612d424d898e83ab075451042bb9ce616d214bc6f50df20e340a283431c9a48740ba4287840a0a0e3da88f8847b0ccc47342058242074e3948fb720e10486090823d0df225cc4b281d305061c6438a811111de0514726832b065a073c4a18637018e49f44c1880f221e1de445382ab040a018473e8980850704844b286f912e6044447786f50af248740d389871376207c3ee827da4fa250a11ec1210df2)) (q (ReplayFast.packedGroup 6 0x10602080c1915e030447b86dd0e522262060c93702fe1bc410789990b3223dc862899f083606f44d340418dba24dc0bf820f133216642d48041211219143948577134e0df428b8197237e267a020c20f1332264425e88f70aa2199436e80c1133e1354069810b0c6a010439489a706fa48a419681d9071219ec6c540c18dba083c4cc80c107120f4c3948c3d134d0306201820f1332112425e88f70aa219940bf86f10b3204fc437886b065a252c03189ad0c721ebc0af875702c63ff43d6802d07c63e5c27584ed0cfe1a0406049e589a2172a4efc7290d1e46d24e1c4ab0cee31e24d8ce430db91d8622487608d531ca4510838d1362422433e829b164e1aa24d9c9990cee02d43328b9a93631ca42a4833f07a5247e3758f068dbb23dc4d2820f1332153436e90ce8a9304447ba420f8a9239f4107891f221e157488689af006639ec09c801300ed247e2a4820f0b3a45fc47b89a70d9e247c7d4882d0fba246473d896c923f19f434183b3133d243e2c2858720b10f363678cc31295083e4bd820f0a9216741e6855d13650f36107891f0a92270c73e88f712ba269c4c8836b0de6424431a896d24d60cd449b8ed10716053434190a10339083e2a487291b6e16741078eab123e270c2e385c92106149c25284cd115e243c1b581110799243e4fb89b1121e27f431a8fcc937f0dac0e948878c6a221a48fc5490b3a277c2a489e5134e39f44c889bf123d12be06784ae93cb152439482210b3a270c1a486d9071a28841b8833f1d2a171a4f0c4b11ca1270e2a4859d1386277e2ae820f1367171473e84a5099a26ca4e3c8210ffe1aba048c3430716378c04849c5867e07624e1c5491cfa26444df8c63123e1ca44d349bf9d5605341c589a7033a1bcc36780bb23360374457853b133d226644c89a68a9311542a489a49367269c4c8899f0b4e1b3c31a87c508063cf48ba419791ee24dc40b813f02fe065a48fc8f71133106c49b488791ee24dc4c88fcd133d205e7ce89a68ebf1d6c4a546ff89923a1a0ecc3892211035684f80d5033902960ec86d91dbe09c47418281014915263da85488cbb1b3c51745498b66266437f897b0cba261c2a58549115e39543f38e851dc6269c9308fc3126e442c4cf45498b66261c75789370a921f9c7428ee324c2269a2a4d1210a9212d44c88ebb133d197637f897b22be24dc40b88af0a9639543f587ed0fba1ffc32e89a70b261d7a32ec6cf0cba1b7a40bc3430e2616f44c8895d0b2622623d9c38906861e862d982b50e560f4a3afc6f90db249bc3d0867d0d1e279426487b28947128c24546ff91ee153454c86dd8fd61f74797894a8cbb18dc4a546478d2e3ea22b5cf2d0a4228ba2b4c4b5144d0c8e191875f0e55028e0518f4087d714e47d24393829a1b6419f8d590726221a1dfc39f1cfd0c763338c8a85a702f409f85a90aa2017c25984031f3e1b742b541158ad226fa061d0c10f8902561568f12812315744d7881700664432020cd9123ee3652013c9c10aaa166c0938027138a247a013c2b51382166c3218de509aa4354093855509de16ac0488e27007a041c01380950186041402083bf06390416133810504b902562cd83c500820dac3b7927a8083190c33b827f0ade24f43cb8647166e2cf40f88b2a804f166c2aa80911c4e00f4083800b008227043218de509aa049c86a84ef0b5607bc06183c50776045433b80270ade0254169835106410b4e00580090cb2033c8754115a1aa0eec1e2836706d637b419040c38cba030c1338105894247f2061c677191902464e0812724320104082859b1bca135427785ab0122030c8f789b281872704093921900820bec4e340919bca13547db859b0bb6010435e860d0bba27040939219020a0b4c25286fe8083166c7db8a811bca13540938555138213bc2d592571d3e0fac02085db0bc2277c4e18e7b243e030c08a858b08a6022c04849c38aaa166c09389c107d612842ee85db1d3e495c020810505a6379426a84a51f6e1bfe27785ab01261bfc7ca89c31d4e276c1ac856e93bf379426a8fb70b36049c4e083eb0bb615542f08e9f24ae01040828a810b5601e4008801308a6205c85a84ef1cf6487c87549c7860240ca4e2cdf31b19270e4f789f3138a27c24d9d001012504161a189c1024e3edc2cd8de509aa0b4c8c3876f1392155448f89b30b4e129408288c91416284436786eb0f8a1a0c2018f46937f159c7eb41059382049c7db859b1bca135416991870ede27242aa891f136626fc85f89c30cca358c33289af199e04148ee49b3942a421c5098a0f138e19942a78d63199e07c40fb873a81870e3c061431d87960c740f742d39bca13542528127138226cc37586cf13be0b4c19989e10b32271438089d9103e153c31a926693c31b3c46489e10d061602169c9c10b36049c16989df136627243b78de509aa129486a89e9119228624f4c6eb0b322714380881f0fba273493e89d893bf26cc4e081271bca135433286cf1192277c19989e113ae153c93387c493bf199437586e1100e3a147da89969367049c7db89b30cca26724d9c9c10aaa166c86a8de5024e3edc169876f1392292c4658a8109aa129427785ab123e292402d80ad0202389c40b89b3149a0ccc4ef89e90a9e18d479c90150e0529366b28d6923de401434849b3823a016c1968343078a) (ReplayFast.packedGroup 6 0x2b4e11081c895a310dc568404d809a2b4a3bac60b0ee9094e081825301692b5e2168df295a700c40809134849b1844126913a95a3187c6ef486f8ce2459c4374a3d913e239c02f894493a7274c4c547218af615e41d38fcf0e4127962ad89e48f1705043c54a39947228f425e8a42959f18d44984acd933a0f844ca4ac3855a227a560c4c1006e18dc4934abf8eb6253255ec17f08792aee452875b113d2ae68f2833f02212ade49b8d9312610cde19b892693f316647c745a9889216a240ec66720391ace333866513f1087e0a683211bc62074029819c811f4784359821f0b56118404785bf02150bf617f82fd12252abe2ae8aaf141a122a2f5c5eb22a12abe2ae8907141a372a556d0e70bd711ac6f245dd8bba17ac3394a1d8d9e1bac7a847d985fe47843c38e350f091f0e1e690808ebb15740ba45a98b521f643ae87c314392aae87385550b362f7a0bac14102e90d7e09a8eeb06bd2aa63338c5c954f30ac5aa822f17ed26f662e89bd17ed2a965c58cb9046a354a551c22105712a86250867293df12844f74a9584662d4a157c22f055d27de0e389f703890a760d9829d17e12a4636d8bc68fdf1fbc79b4a8f8c6a3d42543c2d516f529e63358b9a94ef207c20c4a75a366207a2e6c4ef0b9929ce1b391548a2f1a0c28b48878b3a0944127888694bf3fdc3a6476189561d824eac44b22b524761e48c628a77375448e441d8c6a153c26386cf0a761f142018a5f1e9203a420e413da4fa275208ac6cf0d0604f42018114827b1b3c2d386350f8a100c09e4a71871e0f4201ec6d504fe42e401e4a6f871e41f406e90c294db1a44248828e94d71564598902685bf05341d286d905bd29a685d8204899f1fa473884ce94cf02d42cf8cb494cb082431f45698d0615a2531c4b114bf18d452f413b8a8a04ea0bdc2b302f52986258924a90670aa44194675898e3c5216fc2df0ce920ce19c88328f171e2c88d4a5f8d061ab43fc81631d0a3a5a52ecfc1015903560a280d481e70f0c07946b7874a1ada52dc22b1e39057e1c6815e88b3090c22c4a5987424252429c24510a50bb617691ca94af17f465f49878082261a52ac55f22d128b62638a2c8c2b18548db4a4f89663f32526c81f2101292e828914701d22c32524c50905ea3bd247fc59b0aaa099c12f808924fd1aee198833b11fd1736045927e837f1114180850482f7425c1b48213059206fc14a4121830a166c2aa85ab09de0b0c0a683970b9a048437d86ba824305ec36d8120804b05140124a2f87463c3a513c7dd0dc1286670e80788b9b378c2e6811e942b0e9c16842e785ce0ba492b4a138d7a3cc20cdc1850335173617985cc826704cc1fb45cd85ea495a177c6b505de173201ec03d21960982353c3db07ba128a168c2d11da509ee13d8d2c82f719540bd85f68adb1a9c7c387fb0ada3aca508c4ef1e750fae1cd80dd07d61272507c16324b1282e27784a11bf927f624e848a93ef3dac6fa450b87e2142a4f8c1ab035a0a3a4f7cdfb0ce527a6375902893bf0da40df49c389160312023c341008d06fe06580c5230a06fc43e49bd846a2d524d9c61f05250496092900a9363133476a479f830a0e6c82b44fd89b636ba09dc13b09f91d2e3a5879e935b19bc89148bd80be12cc5a14451874a114244cc59d110f13347b3486f8c1e10fa16fc2df065519d636c83a50ce921ae1d38fe9213e122c0a547cf8a4e14a43e7446f874e0a52232c46508de162a40bc25f117a098a3e7c7210b1206623d7c68f09163a4a06ac3a701a91e2e2bd8f6c813b02747204757896226b236ed11b0af6458a07bc05f096603da354c637006d1a063e88c2a8cff167404885c48cf71cd47ea45819d963a2c02f879d0a423d3228bc4ab213113b626387c51e920302275c14d1e021266145834706511146298878a841f0cec15483b50f3a1f7479741978c6e3cb4290918e8183154c02f8efe81230e940a686d90b5e135c0dc8fc7033a160c2c484991c82170429e4041841e26642cc8041032e24dc8af897b10da21c40488f73134a03044c843e38a3a3f2a0cbc20f133201040cb834509d5065e22883e30b7a065c457820f133219944ae8677016a026c5c94197915e083c4cc866506ce3eac4ae8197016a026c15283c717010f8e22883e3041e26641b284eb92da031c4a5445192f61144457820f1332130437886650b321c1c41087ff241a252a228c97b00821c4c4c886f1041e266433285990e0e030440c8821134a3a143ff86a9102d0f8e1c19108879b39847ce42e58af20e44737415f86863932060c7cf210101060208e8112f61b740208eab134e083c4cc80c1115e057c0de899f20fa15ec8b741bd8d9e130433286eb0b323da20afc6dd00823aac4d3820f1332264461e90a122d503068cd8041926e0304457804112f623dc36e815f05ca1ca40de42e5870622bc36e820f133226c44d3819706ce084c859894b20160aac7c1899e82bf24dc06088af008225ec47b86dd02be277c0dec3cd134d065e457899912ba026c4d9415f9322083c4cc84c1110d0306020897b126e0ad436e80c1132219142bd85790aee137410789990cca3c8482c89c3133d030647b813f041e266425e88f70aa21b7472189a70cca0e0c31a86cf137a16044cf867d09aa034c1728295021622242288213016d010602082b50181))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc4f74133a15e1ec4404403d873e04cc01e869f0e2e0db4104c8ef0aa616ac3a684ef0b3608244538847130239f48b78983033626142cc8665232224bc05e909b1032147450748479bca12942aa8635139a1b8440f880f2322374c4c180c1141a26123a6c8ef12ca0b744c34717807a1cb234fc39f007a1cb4099836d1eaa24bc4b284190a77260c063894288330194453855d1cfa28344c089850a76250a177c55d1ff500f609983c50e5200f401380410d861bbc121c137043f2bcc47d840b17b900f60998729078a0f1c1dd86ef007a22cc1218367043e2582121c8fb12e20dc44bf86f1205201042aa859b04860bbc629403d8dde00f41b387170aa62bcc0208de5205a42bc40486831ce21c0c3339037103900f61b886ef08321a7c57980410aaa166c84f90b51bda164401e469f8d9e24ac472874d15e624642a98367008242bc40485550d0639c449a8a0d16c5106642383670e2e154c34f88a114ea106234fcf7b0d3e2c52423c6cf18920df44b188ed1232154c40490af1ef61ec673887b08e9b2274494821f8cce0a9468c8d1723de38c201ec14d0e9a087c192803d22d51eee0b985ea8f6f155459542098b3613bc2d580651382049c49789811306066c4e68a4d12e504ce1cf82090266466c2f5c065125d0bce4c385971d1e208c3e98b27249104ce104839f02660bd41799257130e165c2f587b7057117ae2cb85eb0f6f0da44b98e8f103e1f7442c45eb914e25541528c3882670824396839f114e2d8447787bb0f6e17ac1288c4f0cca260c73e8887026626044c28ecd125d1ede5b088ef114e261c2cb82b906d209444b98e8f1046207c3db87d30fba4924516811d1302478c73e8665130504ce2aa885b0265090e6148b15183603bc1218b528f77229c61482ab12851e963dd881e826704cc43545eb92aa0c043d2420986ca0dac1e287290412009c020859715e625844bf86670de2320c8bc881f023a1f745b086e111f618d48f18af51cfa19da104c729078a0f1c1b5884702a2082445989610cce0a9468b8b330cee39f4571420986d62bcc0208301041222843338d17053e227a104c36b15e6010418083650412199c8ec43018cee2ab418085ea8413166c2aa84ef0aa616ac4a98179081e18d402f9229167a24a4104814d2469052e84f814a908f0dac377871791d2223c33382a51a2e19dc2f18e7d0c82241468a46ef8aba26ba376c4db1fcd1a7e15289f8880320cc473439f87520e7c03284010bab20cc4934485866e1e6c3ce8e710fba26ec49b81bf159e1b82200d19b073f0ea43968b510e2e0e7c28f8b6b08020cc40ae44018db20ea41b6814524de19f41568455076a1e643cd879d02c6370c73887dd0baa375c38186e10c6618d434f868f0dda37442008485131e135c50146ed926e28a44cf45d58b2e1514924901f0e7a13e441987030dc21bbc37686d1005a17fc31a88470ba90e7e1d4871706da0ea4396839f1eaa1b64275926e8e2f2d441d4872d0e2e27f478c851f80ae2bf428f889c93fb1c5c5a883a90e5a27f455d889c93fb1b645ab851f855a0cec02b83b51cfa1e744988f491d6a147a38bc3a90e5a11445a883a90e5a02961d4836f05be3f1c14586d9029a0e9416f8fc70e2e2da40d5809113fa02925b6cfc70e2e02945b4cfb1058e0bd419240a5874a05341458db101492d465a883a906da1cb4937867d16d22dae45183f3113d2da65b4896907e6251a5b4c2ad24f2496a35dc0570d7624cc5b2d2811d952d862ae912496a30ea45a8872c96af2bf42ae8b5696a32d845b2836924de207433b80b516a22bdc5ad8c3504de2fba5b2c05715830aa444e8933158224b2354c4c10d512d8e499908112592d861d4817308a20b7c0e78b6111e6223c47684c1055a00dc31b88e696c31ddc1548e688eef1e6c7388777232225da3bbc79d0eee1e6c7389081115640c44a34b57828a00941d1892185e644e20c8c667054624840c8856524812d4615182ad11412d1e33b80b522f52d164ce896911560cbc76587991e02442c05d8b37132d2d0e31a84bd006d2b0e7a789ba93f3017c0bc47098d0612e4384440d881a19943cd8e7113f10aa61548ac28ae30e742b84b3789723f8a061c97f12ea25e436780c2876f2674776897686330c641db4b2d91f623c447a82a314c5147e19d863500be131c28f4b058d9e25944778b0513052cae0988024964f04740124b198fde392a371c6eb0d9e3d4c3714b0f91ee4a244764b0d91ca13c449b4b078fde41ba582c9190b324172581c59913310a86150895c96032274451837b1ca52bfe4c18f37130105ce2ae817305e63fb257ec05711c92be64598af9111d2bee2a9833b027e3c8a57cc4f1115d1c6631d871911512bde02b892895eb2644811899495e7165c2a28f0c84a711c41294a398442178a18dc31b244928de51b8a38830300d40e54147828e06024fec3db07ba27f2563c011209100160028ac695e3480c5aa4aef846a2e52575caeb162d2bb6044823f208d2bae5aa80e317452ba601a91ba95cf088405746598af23822135c26f04d646d432c44a38be20f743d784a28e4733b46a9822b1971196632c872295c723ec02f899495c3167c1044adb9bd20c9a528c9b10a4a4392028c0df00a2381a002c00514a1014602880de89470f6c25143fb881e0fea56cc40f0c81) (q (ReplayFast.packedGroup 6 0x18d440c81791d0a199c7d48fb50cfa1a6c34c80930cee2b2469a8d2905fe0404047856e812739f417740698e520684121806903ba25c2034c729048606841e283c7077600f4375811503260d9c034809300821b0c2cb8545203e287440c8e851f521a6c61c4069836a15748b1875d02823dfc84f857b006604e42e2806914d6134446541b5836a4a2c40c8e85043e3e744958333124d087e3c4896283270454375824303420f1c3678193016a087c4518333113d087e40e8677242a06d64b48333128d064e0bc89590a9e18d42cc8f50822b1bac394824303420f141e383bb007a39f410f8367022a3f040da82f2822b39f42ce855d155e28342e284a50326229408a88a883271bac16289751262064c4c742c5822a10744bc421f9cfa087c162807a85e701042cb85450d9e1d847a842c58cce39f42ce855d141a171425286cf05e6263c2a786350e7d087e4a8821f066a23a2121c729078e00f402d836b048625844598667058a19dc05a921513390b1615286671cfa26542a78635098e1abc39d87fd13463c5450685550081090e1b583650e520f141e383bb007a090c1fb8677058a0dac40e80b506ca1184020859b05fa1e12230c4f70fb23222162c953109a213c47482c50836010449485550b3627d21fbc3bb078e0f14394836506d6090c1cf803c85df0ecc4c742c582f223a42a888588487090c0eb804120ee1f32121c55d0b3a39f45578a0d0b8a129410f866705e622b44bc898f126a0a947ce8635241d087e2ae859d0b8a129450682ee83af15742cd813105e22aaa0d0c729078a00f40d082c508c20d9c0eb809300821b0c12140938b5613bc52e85550b363794713916f085e454487391ef23d2024a0ebce7d1f8206d402086c3043d06d673e859d0aaa0fdc92b90e7036a283403a90051ae21ac40eb446183420f1401e839f0a210b1639483c5078e00f41b584610cee02d427085bf0082166c17e82c512c113861b58461016a19dc0d083c5078e00f457980410b360bf41628ce502f1118601e81a1073f39f403d41a18e520f141e383bb007a0e7c230851106ce068427091630eba05047bf909f0af600cc09c916f119629aa270c4e112e217364ce80c7129d1386243859b22de27243b784e112ea24c44c6837d19b913864e68635105a358c3238d148343122c03481a10eba1b5c48341a1808213a424389a3133a24ec4bf8599157901a6245855d0b36379471384e1085e01a42ae85ab22a2439c91e91e923d646ec09580210b9a0682288c677103a313a230c39f0e520f141e3803d06d619dc05a84610bb6461c02085110b7f02d433b85bf05fe44f46b245db881e45bc26881790aee1db47fc82851b7514468c3848688c314441cf836b016a19dc39483c5078e00f42308d131bca44f402085bf858a05e46c989fa88c30e7c1b580b50cee0d9439483c5078e00f42d585bf09c2103c0bc876d058a199c89d8adf0bb6487c23045118a2237942434511873e0dac1e283c70b7e1384207817906d602d433b82c505fa121e5798040873f157439483c5078e0eec01e805b0b3a39f45068aaf0b8a12941cf83670a2222cc49d897f132a268c05e854f0c6a100c2438f388a23030c08a89311152263c1be80bd1eca14447c541158a9e045431a926b12690e7e2ae85c5094a0e7c4b08995139a29da1cfc55d0d9e0bbc33382f3115a263c152919685e704547e188a9105e1ffc38442ef8aba05e408a895a858b199c90d421b8de213a42cb901f239e3f44411410f8dd6107201ec03d065a0e7c087821b12ca0cd417788ee84370e7c087821b007a1eec4e7410f843600f41dd83c70e52009c02082f30f6e221c1b2836b021e207433b91df023a225a087ca8109b63ae4087810d01560cb41628370912f20743e691790de225fa3dbc8fb0dd6225a183c06513550b1629485271bc647c419482c500a6028a180c635143908f61998942843708f410d803d0e1a0bce19682ee847b086c1cf803d09760e7c10d88ef04360e7c396823d1e3225ca11ec55d0f6e0bca10dc03d060e0c0410d832d047a15747f64301878e1ca4183803d02e624241b58365067a24f433389c1133e2414459897f0de245e4020830121512706152889e920b0dac4cf87cd1209267e0ab8b1292130dac1b2888f11da23ec4748667054a1bcc44b890580820c0404148978b2e1c142a28a1d103218cc4828e851cea3f0c47a46ef8c6a153c7a84307807a1bbc183823d04370cd410d423d847a23aa183c30706d60c041b286ef0e520f1c1dd89091382267c459889712c1270644e89290cce42a24cfc41b12a6225c4524909911e239447688fb11d20df433382a51a4d225e33382a501051bbe1838555135d0c1e0208729007a0c1c37788878b2e15144438a1d1c9618cc3b088191cea3a147e188f5112b0cd44b54887921225c23b0c9050c6a0cd44b3430780821ca41e3803d06ca0dac4cf86ef0a8a19dc1968597110e216433390a90e06208c3e9924909f204741ef91e324a6225486e889b1126225c3b084ab060d267e1b5836500821ca401e8e7d0dde221e848832d10b2199c38188230fa6492408e888702ae478c71d8b20910f199c38188191d0a239447d8f9d11d921662cb81790c6a28744b04847a3aa412c64147b1a33e407a3a6cb13186607ec5f84717962a2d4c0718ba08d3f) (ReplayFast.packedGroup 6 0x479437a811106d6256c35787fd0f5e3c54509804081833aac25982d3159e03047a487fd0d5e26fc494409180d201d42a9859d012222b484688b30c6a100c25886cf0d061f143758fc31fae1f747a488310ace3b140aa87da812300540488161126a268c20d86cf12f23a2c1b2889482c318d42768a4f127502462a985c921aa171c25280410a52165c1c280910602268a048c59700be3c54276881f0c0101d600a8db71152263c03a89951d5624c40488153a1aa0102048c13f0b2e3d844b3836506d625d4423895680eb1b3c7e1882d105e1f743ff89190e12259c1b5895680d300540348153012200546db8075130223bc453898505a624ba03ac07506da01a4061c0150185024603480150122054e3478a50812301d41b6848b00d200546db8057012222744478835114a22a431a833b0de21ec44578a131429024600a809101862bf2048c51f0676154c2c08090822b131c7658e8b0c6a0f8c3ce4091867636dc4ba8ecb0de21e6c738901f132202446fb40c39faa41fc14582de80eb01a400a8eee80d3167400a871500d2262c034801500ea43544c340758dd6165c38288191d0a274c7d4404f809e23ba034c59d002a1c5400a8db700d2129408a807501860cec4768ee7111d030e77680c2822b265447d88b31346030419d87650f7101d603a801521a901d600a8db70d9e01d41b48af902c22cb44744069802a36dc6fb811500d206840a9406980b6068447d89a700d225fa0d0c6eb161e2364278837912f5045603d81530552190c08a8369057234cc59c8719147901d63678af900ea0586278833b1d1626420a9c99511f622cc45e89a2822b22e41a38af311822cfa056c5971605029620181530fad024e8968294811f0ab43a583b080eb23dc475833115e501be150893680d3154c19d89bb0252208c2909024809f262c4c384bb15e500f62ae81b5203d0056027801500d200f41b68e810ba900f60498e8101260da40278015125200f449980ad1df2469a01ec1150126013c00a86d906d224a4333808f00de00f402d85ab0b3a029449b84ef0aaa01d2052c5530676165c84d87030a4240f441140938126466c027808f002a24b40528b63104a1e8c19b40ad9cae249a052c33b0909023e047804e81270454034809306da0e6493786d9009e005403784eb113a147c35d4093809e02b419d8115002a01bc034809306d21144494889d0a3e464c94089328127045402780ad06760054037806906de024c16f81cf014a05843bb82a90769058641b81150db20e940a6885d16da0b7a052c11500de005402780ad01260b7c0e7833b1d9602943bb409386762274765851f012502b608a801500de01a447287e5009e01bc00a88e5022a01a401e836d11da1b641d2814d124241ac0a686d9111e0ab403d80ad158623da056c4450159013e03780690e5a23bc027896506da0cd4104404f802a01a4497919b002a01a4497872d08a201a4037872d007a16ac027806912e61bc403788ef130e165c3d28704809f15542cd804e802b00540b0833b027e00f402d862f0e82204c3a88e7122622bea0b0c015011f01bc200401580de01a401e805b11de154c09f801512ca0cd40b08741102609f200ac06900ca01a4037803d114e00541b489550cce0e7c0d0401580de01a445388ef027e25cc00a89832102208c71c8f2d128500560348973022a0dbc0c6806f007a0054047418b89623c5203ace27037e2862027c6d9142100562cd85551c4e13bc73e8a13158e01d4009804b009e062c3e48dd1089a00520d0cb47130501be037806906da1cb47aa81a10baa015c0d0c06f00d2068429d8964834301bc034836d0e5a3d544b28419125d0456034872c80df01a401e872d00de01c4887811500ca3cfc0c9c931126e364c499406f80d21cb478c806f0326068410d81d712ee1994381881f0fba395c4a041d783ae084210dc1410b362922108c2a9133222bc354894a83bb26644578991055a2d0a0ebc55d137606d641187d3058102b62d590e7015a108c70c419383260b9c0348a2f0e59064e0c9806f126e1d7c4bd419380de20cc493806f1066165c4a0837705521d22037c06906de1cb42ae803d12e6064c497867f1306420441187d3036a217c42d898700de2bfa0c9c069114e1cb401e81d703ba064c4c341dd9306420441087ff10461f4c40c84c10b3205fc2748aff087a3ff44c28447128613447368ff883af01a4453855d007a016c2d5859d011e13bc7138131037e439c4c083df0a9e18d4263841f1ba6203c36f86cb1bfe01da047c59d0de201a401e805b130e13a42a28597203e2064411881f1ffa1f4c22384f907be023c25284d71e2a26020dac59b0a120bd40eb406f80de03520d0c0690e5a157433f41938262439c48180ac822b443c038859b0bae075a049cf0916c5023e23c825b08f501a639483c5078e01a40138041011e1b0c0498971022a443c2e6411592e223ec09b821081271b0c2a286eb0b2e287480f863510323a147d48fb50d361a6469584d509ba263a047c069004e010439483bb007a0d941b5808f12fe25842cb85451906199c411881f0fa61f7427c8093159a1c4c4a78f2f11f5024e2a2805b0b3a136c75c8e7d095e14944ca893b1e2a086c25880f91b9a268a047c069004e0104394836506d615141e3803d0dd6165c50e901f0c66))) (q (q (ReplayFast.packedGroup 6 0x199c1a2815102e2016c4a6829f1d92264c2a790f90e7626846c9849f1335054e37880b9002a22c405286f1002a199c0a8834502e2016c0a981559dee26920a9c0150b2e1c1440f86751326157c20a4151823a04c48bc804082770a7c50240a5814a04561b5836512a61bc400a8e5912bd02960528115002a23e4472836511da152c2c98f2703aa208c4798e370b6e16d426484b511e2223c76188f4822b02941b28115072624b208ac6f1014a02e400a8939002a020c8cd88b0811f309c1e38c188107199c1b582a5010619dc0478e3b022a04961e38c90811f00540df89930c6a131c04787fd0d5d045671d8c38814b0d9400a80a511f200f447640a5814a0d9419f81251281029608a86f10172005405283c5129a049619e829f1ef5045600a813f06ca04544be88a524ea1fac75a8f2d1281045637881150173164c05c4115802a22c415280f31ef60cf44a640b98cce02b66ee9274814b0cfc8e840918aae142a047c7dd1e9228b2034c08904d500f64688f26802b005401e811123ca0054056836c802b0054047908921aa02e4052803d00d202441b2836b0082207408a82e5212504562ca84e91b2625d4922898e8123023c03280b8811f01a4047836b002a0242047c08f002a02e4052812512e605fc86a89870b2a13a46c9843d0229023e0528069002a0d941b480b5011e049602b80b881831a3c392408f811e229a05cc01521aa029401e80b92112030455b4115930227944c240c398ea116c64540c1874e1c843e785c6817302940348015018202e4497889d06d602d408a8928818302b40348ac10173030c01e40ad802a3bbc01e40a580d2005401e809d1266015c4c1836b0121026e1be8892808f011c51e806111e1024633b881d1915023e08a895480df0de4206404f813629e2023c15100ba28f201ec01521aa01bc027803d00d200540208047211202944ce8d931329011e45988a3008e27a4447406f802a01a401e804f011e024486a80ad0bd601bc032893a80df4224032806e812322cc58088a6811f013c01e919b00d222ac45988a711460db42cc8e630dc60dd42a98f59111d013e01e8069002a023c027836506d6024484480270752261c052899d12fe25845838994814b0ea44c380ad0dd6392c5798819065a3a148c08652812322ac44e88b3114222941e6906e809f005486a808f007a01a400a804f012244bc03284dd0325024644e88b3114e0f9c457404f811e0244032803d009d023e00a90d5007a01a400a80ad011e0ea41b2836b130e02941a2912f0f1605cc3ae80fd023a04ec45940a5807a01a400a80b92112034405280c112fe26543f78e8e8183392c40c88231d0a1f4c79b89751482263a052c54509d22674479898d132e169c367813b15e6029472540b980d2005445580b5114219ac6488b5f1916214c5f7408f807a0054047912f0dba1e2c0b9837501fa35f4459408f807a466c027caf9114d00f600a90d5007a02e2023c01522361634047403d80d200f4023801522361634020812501c20dac05a804f01822c640bc4125933a023e83b813a808f023c023801501821b0c09b88fb08162faa060c03d01c201a41b580b5009e2582047c03d0082011c01e808f01731b0c00a8c90811f1654070806906d602d4375870510461f4c79b8179009f01a400a808e808f01a44ce8069002a011c36789990a8a1bac0568f5113ca2322023c069132e1bac056881a807b011c4c58047002a01a401e8df70d9e260c37585991c9620647428fa9009e1bbc4c0404f89a2274a01ec04f008e030405c8973130e1bcc01e40c1808e261c4b2823d15e502e6023836900d2038400a80b512aa260c047c09b0cd62e745cd91e10171011e00a90d5008d01be498892b0a9e1b8a023c08f008e01a44ce89951b26269a023c08f009e038403480c100de011c0a981dd12f5011e00a804f00de0db436e83751dae21b4438804680df01a402780150182023c756806f0a8a16540aa83691b261b8c4b3406f932201bc2cc854f06d21b8c4b6408f811e20cc4a7408f809e01a40608125011e470c4bd408f809e0db404781538b2a45c48bb892c811f005489786dd0f1605cc25283750176016c0474125809e0494756806f126e0da41bd8e5312d90496034804f002a030415684c11d5a054c09284d104f641020a9d0bf02a5055607080b5022a0f9c494415387ce24d2060c55d133202b409d8af322ee047419681751265013e0aa88ef02aa262c36781530182055400a804f143e26042cc8553151d013e0278df709a206f44c2415382a60556060815511f623b48ae882b1ce201a494588f282ab01a4060833b16ca0eda060c0c100d20554582898a82ab01a40708369016a03044aa801502a60456335811482a701a44c140c181c201a406088b90d762d945a288f2822b19dc8ce40c1855a0384034801506d2207433b82b91a6d01a62ce8015223600548418068812324bc586893a80eb0e8c168405f80be154419d811480d301a42ce80150e2901a600a8db700ea23c4034888f11ea024447d8635096620fc245839105a203040208a1303a503062cb81d306ca0dac47688e9138e3a3a048c0151b6e043c478407580d2005403a8091018222b431a84030962054c00a85971442479433e81110ada0dac33388a0818300546db805f0182219c26386351442) (ReplayFast.packedGroup 6 0x4cc16642c9855622ca15cc2ab1145033631b8d2323f6347a062c2b1018a22c419f80cd0e560aac31b8d3923f634ca066c389067e1b642a48111078a1c9c15586370d16348c7098d1e818b000c1c480c506860cfc00187b511da25fc63d8962818b0cfc19681111dbe031433e85930a960aac066427b8c6e09ea0e1cda71d6e15aa0bdcf1112fd033631b80cb899209ea062c8a50b263a3c77c9264800f1d340038b1104022ff2042c94d14662512028c2f71225000e1b3838304260d6c158890f0c3a000c02883691502021416482e113be05ec12e825f10fe4614325862b019a1a42042c00306ce0ac41c1821315020d6c30e8c7305960c3c14780850196070c06291851d7a21f488282b90dd90146740836d06ce0e0c109835b0562000c1968343067e31cc189830f0cfa0a3c042805100820dbc47d804106de102c72e436f8a8a42ba028c5ab09de15546f2849100a10db6721800286d30e1c39483d08587125c4a741858c6e43c202ec4a91395000e0c2805d22be000c4d482b1042623e41b382c2830b01740018185065a3c420c2c1852222457c47d894f116649d43f587dd1d6a3cb42908919208625c2166c6cf123101761b3800304260ac402e82cc84331b3c3758218859b0d0c47c89a905870cb42a98c730cfa42ba02ec00300ba253c19f8343052f24fc63d88e680bb0cfc02e4219a3161cf202ec34306ce0e0c109835b0562000c1968c7305960c3c166867d051e017410c893a80bb0e0c1b3861d00ba08662a590ae80bb164c43c88fb1d3a017408e840b03861b04161405d91f6017445941d189be28dc1b4418980660d7a022c01b0022002400c821880070d9c37c879f067e000a003c74d03ea07cc58e40038df241640c38367070e084c1ad874505620a5c08f86c30db23ffc347848b00062d341878f3503860a3a001c3870df241641b3821306b61b647ff868f09160a5c36181890e8a0ac408f870b06920ea45a6830f051e000c06f837f000e01143ca8b6701621cdc4d6881724e2074460a435d896a13244564345808236a451387ea852f0d9c37c879f06ce0e1c08f86f9067e0d0c777926f0792243c109868f20b242cc1ad848b0312061c18782cd051e40fc0e180df000e0a5c5b391c91c8a440405841c3819603148c281c310f9017602e835c866f166475942f1a4fe0412043c08714150b0e10990b30a1a380419b421b868a04c42ac82c31de2009410d82f122750d9632180290bb20d921b5ce1b14ca11021b4cc77181a07a46184219823e08621b2c0291c2602421aec54d027e1d6485243378a1a3a8c43e835d0c1e155c49242e78916034c17342ff871a044417f8ede860b16cc0d24301a50a49d217fc7430db216bc0a2871305e90bf61c4833f010616cc1e742f58d1e200a179cbf305ae2fd2177c083067e3a32131ca911e6907061338263038238f2174c4c51d8109ee3df85b881e70a7c079827a85cf177c251427b853e09ea172c34322110b8e10881d885bf0e5c08f42dd83ba3b82169c5b5098618e43df42d19fe621aa162c0f304f50b0686d8c4482970e3c0a542b9806a1f020f0c27303c10a860038013037d08f61c5819d213e1cac11e8a5e84fb13bc1eb427b923a30aa11cc33505b901a611c806884d700545384243802a1cd211ec0831f75087e0418e248437020c182421181060dc2104c08306e50776041836c83af020c5bf41d581063faa0e9c0831c09073e0418a8c837f129c09a41bd8536220a000c1e3000106d62cb87de834b020c3c841a181061ea2035c08300d5066e2d8819a8327005462b4175802a30aa0b9c5f10d710556171914c82a70dec0aa4151878e2d3a09dc1b70ba6437a08ac5f90e9e10ca052cb79046a328a041c083002a02940a889a8810705cc041815102a605d408a813b054636aa0bac151010605cc0a9813b002a2afa0b9c3650106054400a897d06d6005449c895f0cce3e74928882a8107020c0a8817302ea04541108e8882eb05cc04181510282005409d83791f0a3b5c41589a51ce22924945859f133505ce0418141014a00541a2872b071e3fd48cc83d301ba09cc2458de31b8e0ca20b0ccdb1031020e0a8801501063a044be4083810600540a8898911f21bac1bc85531dae0cec8ae8827134a20ac4c98e71037e4a2c4cd408386d6054400a895f002a05448cd88f9010622c20aac7990a36378474285650ac61c3a0a8cf05014a05443da897f06d22584151854b15321fcc3d185470769054605287b513160d944bf4115802a25f41b4895e80eb01d4060848a815b1dec40940a5815a029400a80c8815b02b40a8811512520da449686f11cb20552056c0a502a2055493a87e91ce202b42c980151dc61b640a283410f260e8c19285790dd20ba4284901f12f6252c19c83fe815b02940a8811502aa015c2c9892911ca0da493a833b125a1fa43f986f11ce21e8c05689bb0cbe24dc765889d002a1e4c2c285791086211439a807516c60fd40d2415580ae054e00a893882a3029400a81511c521e4a0a8c0a5027700544c44115814a08841b780b9802a3b8a052c115014a0d9400a80b912fa164c3338151114a054c02081311d92250409d897482a7164c38188231c6e1f4c2da9249246625d20a8c66706ca00544be854b0b26132427d85b681730294378815301721bc400a8155002a)) (q (ReplayFast.packedGroup 6 0x1b60798188807b086c0368175007a258a036c3810076086c2c9800300da14fc2ab848315321fa43f58e710fba057c937867d05160a0403f81d105363dec19a812283a3071400181d11022438464e41d1800606843c341c58cbe1c0a0afc6430b661cac0c4815f067a2c946b3415f850623ea036c00313ee00ec2d9806d056a49bc2d7815e83130a5c4a740299ed61da2003c00313ee044436c85af070213bc2cf8029000e062470e8e27088a01e20e1c6770b3e16442ee85e32172128485b90b50bee19540c3865106c506960a88af082bf0e0400183cb04c601ec3c38fab08ee192c550407b86a23c0a036c3810f4200ee01d821b0b26000c49e88a1038623a201dc23d043600ec2d9832300da1fa473881a505de0cfc04186d9071a000c03d8557038a37ac6c685790b3e231c3e882c309ce138c29c843a80f7190c0af807b0e39071600185af0b2616cc0e285790dd2162437b869f13a220045fb8b55046a1c1a0e2c38d0b5e0a7c76f403b847a0e340888edf0a921b642d780030b6609c41e483c504d63dac54d89f7038a43640e38ebf0a1a155c01d84570b3e057c140828509ce0742135c67d0b2616cc164855702be01fc14e826a8593299c83487850cae19dc33982b78b3e1282138c38d02223b7c33e85490b5e164c00185b304e20a7c2ab864302be01fc7c883c705910a7e0018a67056e0a7c1e542b780060adc10842c998c213fc34a42719dbe1b647b589f71202071c28684830b3e0a0413891a4856f000c5338263078e0a7e1378af084c7000c1ea8785169e3eac1ab859f0d3d08f610d82fd0ba216cc3958a9f09de164c001893d1e52155c4fb8c03047a0ccc6318c55058a0f0c0fa87bd25063214214831a847b242c32e89f28437174410d8ef702223bdc2ac8003047a27dc3a184ef0db216bc0a28343000624f41388a551f2108f61c68edf0e8613bc2ac86d90b5e051417a421b8ba2000c7828960843309bc13686a68003335c6cd8ce11a0e17f4000415f8b26227c4a280cd8cce0a9450240cb9b0e2bbc66340c79806322c11a8b5e81230d0c1c08de3028a281c001821b0ab213bc2d781110db20bfc927815f0e86098c93788c714ce1a3c1408803018e14140488677120215ba063c2ed217215ba036c59300d901fe4a8893f12ce0a7c169406d819642944474003819a08f40368015056e000c395923e80db03348cd823d00fe08640418003071a378c36c8367002a033415b88f9129a25f44b788751db2031c0208f2f1336203c24f8dd313421d5c4c98a35088a01b419281a71bd1086611e808300fe0d9c00a817504310b0e3ba834b0c421c9a03fc23d010603341b3815f00fe0bfc2ac87130c86020c3618a168573167c90442b181a6270a13dc4d322910866088838d1dbe19f4495896f11d6258c2c986f124ea05fc3f3868f12d612d43d68969127e164c19e86370ea63a741a290d312cd05d63da88ed12820cd40ba4123a4fa239a082c4cb13a9021e091852a8013166c2aa8015010e002417840878b3600542d588ff010e04120b1d1a90d99032e2649120805b00b476f867d0d1e0862016d2750fd61f744058f4905d21fa47388541005a165c2a2870b0dd21c042ff92750fd61f743f381631bc218dc26480cb0cc2199436f83e90a42147436887a71b9e1f84342426b9162152c15c42198b26152c1ae827a819b08f400a8003019a0ac4539826a819b000c10c80cc850723ac1998f1082f700547b740cd819a000c0bd828305860ac4155833d18510b0e45287b511610a0e14188ec857322c445189eb15310a1e2ce85c4847b000c8f9417b82f60ac4066800307120f2c00a826a82f7000c0bd8219802a47ca0bdc145019a000c0bd86b7047905ee1c4817b0432000c4428287127224ec49586cf06663dda143c7b5135225bc1be8333189108663a1817b00060ac444281111dbe19f4347828b043224e4143892a843318dc10c82ab019625bc4d08333017a2eb2065c54b0b26032a10cc8b1050e228a0bdc0cd12fa229410c888512c60ccc0bd4219a4ea1fb43ff80030c6e132415586ad0cfa3b7c8c68110819b000c2de402995c200a2062c6cf24d23e12001c32d018a0ae406680030432251401380410586364c4a342c3804e01048418eb90e5214a4161894f06fa423c4934219804e010484486451cfa1ca42c689470432253a066c003018a0ae40138041065a1bc40664003867e000a10cc6650431000e06282b9004e0104001832d12c60d0c4768ab90246414c4bf42b9867e03148cd834305720b243da896f135223e449c82cd1dfa201a164c3430572031415b832d0a920f14164894d12de23e43789029018e4994020899b1012203c055859f1ce2374c381865f08fe099c4d08e010eae11f426c899285931ed415cc00312fa000c4a0832d02eb233c93240c585720314001894102ea2ae44a786cf0aa60cfc49f832d0de240a420d82cd1eca42bc0208f0b124e201c1ba867d1bca15842cc814d02c6067453784a5128e02ec4a484d71f2e251215cc003018a09ae4a087b5129905d61a188e6826730ec60b87ab03ce2ba459140cd8c6e1ec2062c2b1067e000c0628015026609ac1a183890a9205d40668d251aee0df4155889c819b0b24066417591da22944bf892d0d9e330a099c32d018a1ca41a1817505920ae4155888f0aa6) (ReplayFast.packedGroup 6 0x22345f540b390e6005405881a9035a013c06186d70aaa166c05940c3802a21440d481af247a3502059c5ef0bc217142388670816306b40d4921120d200da027c25f193a00da00dc1ad0356006a00bc017002a001c439401b9b96034c1474017800600dc2f781ad0352178433989d0802300240d69044801f002400882a08013177c2f38009002e18f406685ed0ce202cc24588650cca218c0078d8f09aa1cd200bc01704f6122a007c5e70bbe18f487a8d988013177c06685ed0ce202cc00b800f0be2006c0048bd7016220dc43a873510ca036402786651b3e215c01b85310d8100262ef80cd0bda19c400b83d90036030c00a855521ce45442c88da30606031c09180088187177c06685ed0ce202cc39a80cd07b2003c00d80b110ca030c5af40cd802e122c06685551419033600b80b30b3e122c1ec83dd0bce041406d847b09961cd432080cc81b7041443a801724aa21042a9848b07b6036c33e8a990fce3a147d4868f10f1041605980170916179c2ef81050e6a18f4066d0f5190902ce0598007000617b42ef867921da21d4063c01707b20054923814a8167000c00b848b07b2003c2f6801b0bbe167c05980af0ce6173a059c0170bda177c2cf814e803f000c01b8155078e031a00bc0170166177c2f6867102ea054a00bc0b3192a005c0669236802f02cc64a85df09163e3443180b3192a2194007801f0036005c6c9917c82a702cc24585ed0bbe167464a84cd0ce6000c30d40cd8bbe02cc24591531f1902ce05987351dc902ce43a8003006e199c05980030bda177c33985f502f20b9c39540b3800617b42ef8673006e003c00d80b3015e164c24583d908fa132c41b80cd10c502ce001801b001e02cc2f685df0ce600dc0a980030bda177c339801b001e02cc43d8179078e057a0bcc5f10bbe1afc6cf4175891617c42fa83db0bbe1ebc4d8415f8392052a0acc2b3006d05560018785006d054e41b866910c9048e10c8122829f19cc6df414b806e048c10c89da824709948718036823f11346fd8478821f164c28a40c582a60dec6d640c19782300a01bc0c1006e047c0a54037818200dc8cd8928806f00dc1ba800712be03140918960818b0304003895f02f2103c01380c511d200dc1be89531cf604dc91686c30c861e5c5f240c5806e0dd406080c512aa001c1a1895f01e7005488440c5818a258401b837b06f224a47578952818b03cc0628af712a903160628953000e390c4af40c5806e0dd4060834904220b9201bc10f0182053c4af8179006e18d46c9854f018a25644b087292105053e003810f821e257c0a7895b12aa03040aa910f11d20cec0ac86350dc2203c6e9875712790566087817912bd0556087895f006e25646c98178829f043c4af80c101a2052e0328928823f466c060410f821e03040328929018212d425f84c312b625647618956821f255489087f30f460a9a079cf3f0183043c4b0811f018203ca087c10f12be22840a58929000e25541bd81530329052e087895f1142001c74089550dfe254a08fc10f12be047c08780f307521ccc0a58fe91251052e0a589530eb624f20a5c6d923fe03ca087c0f3021e258437580370d9e05e46c9854312b2201c1d98e851fb9043e079810f12aa1ca401b81791b2625642ce8714821f03cc0a58929021e3fa44b0410f829e254c1bc810e829f052c494910b01e5052e0c68af6821f3b5c01b40f381e62554419893c81e703cc4ad88a1021e0e44091cab902f5043e0bc810f12c103ce4af80f3023f001c4aa40f39142257c4ad84b722421f9c742811f12c203cc8ae895281e7256c450895f01e63a04494411f9142256c4af80f31252047c33e8fc6823f256c450895f096e16ec22e893c81e7123474c85a30cfa25841bb926f12a500de4ae811f0aaa166c277817921aa379425280f31d72009c4aa872d033625644a98635232a00da079c0f31141047e4ae80f315ee255401388a081e703cc494811f0b3605047f98123109a21aa091c11f0b3605047f98b3102462554426814a824705e42a7840f0b3605047f985550752497c4b08959122e166409886e312a1047e0bc80f3023e048c7558928824723a402f8954823f03cc09188fd1a7e047a091c5550b36056208fc911021e2432079c05712aa03842aa859b01e61ca41c691e50a922ae42e18a211bc61bd406087af0d7a0552079c9610d9e1bac2aa81790c6a153c20e895b0dbe2834404881d066e256205bc6d9028a460c42e8341073248f40ee8c60815325144a48a63129d021636d85e506520c9c1a6921c80ff294c55a4041a4e6309a016c45b07d9001e016800701062712003c02d0ba2000c003804112a201fc2c788e880ff000c38989570986286c49e406d8f6600b202ec00305c500f61588294805b001c0208003005a17444508e8112a613247d3402d800e000c2e888a1125200f44b0838d008224f4155802c807b001c02084cf1b5100ee1168cea800f00ec15a83050436000c003895111d249d419a87eb0fba499449e4007843600f4003817501e624fa003c21b007a01b42a483c5000e155c0a74007870200f410d806d0a920f1408f926f0cfa0f24196803b000616cc4fb81c30f0e1e140448281050a1a3c0038ea7016e1e341b2888903de12944a4805d128d001e2a483c5079204441c0832d000e02a41af84450109)))) (q (q (q (ReplayFast.packedGroup 6 0x20600a800f0412095c398803d01061b0c24081dd06aa0d4c1a6807b169a002412880830d86139409b8245001a00544d681450b42014c2bf864f0a7a114c24a8493052901ee04180150b5e1cc43618b0a807b0024017800f03ba0d241048257048a094412d822101060034121807b23ea47ac2408d39069a0d4c1658eef007a192c88286910c1e0204386812f2412035c2bb8f81051d02066b38cc119e62e4452b80810e7100f66b684811a72020c386812f007a07c40ff8cd0807b0774165834d007a0aa44a1403d8106003401e407b8012003c121802f0412095c12881dd010600342cf807b135a42e4240834d06a60d54047862b012e0ae42338052812f1c346b6408f810602142418145216d01ee004800f041219bc12181dd01060034511800f0412096c12b82430cda077437d81230bca167c01782510d22025c04786b50a0601ec23d85871ada404c05782d51a91025e007820904b6095c12181dd0b3e0914128846308d62d340ee86fb09de1ac435a84ff00f6162c00480a303ba0d2410482210106003400a857d012e20ec0198e1d1c1d048e0ee827d06a6047e1608c54805f0024017861f0c96020c00686050a2617da082c0b903b900be01785e51c2d028e6588d1b05aa343a04bc731012e33046798b911ab602041058e2320c1025e39882c0811f003c5a681dc811700544938943129e39dc4a6402f801e082412b81dd010600549378731005e0d3485c848080f72b9455a82d515a900be00781dd24de00ba029cb0b1612162a017c015001e1cc410481dd005e324404191ea805f002412b82510442020c0068455135a18940428321090614bc29a814506a60d54239813709ee167c85b8c75180604cc1f6400f811e000c00a82110e56003c30886730c9649ba007c08f000600bc0078151006d00be0018211011e0054395926f011e0eec03d400f811e0eec05a801508ee11a4007865b0efe0d64017872b0b5e3ffc04b858a805f14b42998e20801f020c82f80b508ea11c403f800300a638c4750800f016a11540458c2f17e230c46148bd11a620b6c017408b816a115400180370116028c1118c21020a1a94677410584462f2c16d802f1a01028e5fd86a517f9022e0458ccb0d4a3322045c22319fa1a9467d400f8106023c00a800f02221caa007c009000608440eb80390106417c05a847700fe0034091800e80a7020c00185dd2172002432680b508ee000c03f808320be014c108800d0246022c01c81d7001f334c710800f1c1d022e041905f159638841a987f501060054003896e80a7000c108808320be023c1dd807f000600dc082812300a629fc1118ab080a7002432680b508ee192c23a84710006020c006811f01160d4c0c38053007206fc66940538012020c82f80b5000600dc00687f5054a0a5414880530146228a091c00314f600da082c0030bba020c85c40af956632c4668858b0d4a118c666408f800601fc92182108083010461d402f8c0600bc0fc8413213a06ea03fc0030bba020c03f86c7024901fe00185dd016a020c2cf80af00fe472408286731ed61944047407f815e02d42cf83c7000600dc184812300fe13fc092407f89421a7c339865100fd048e18480af0cb6023e1e3829b000600dc5af8c030452023a082c59f21721432057c083016a11d42cf80030bba42e428682b90072069c15a80ae816b041405a410f952a30a206dcd6b17ce0b5c6a240b5818a322c1e28c4f000600dc10883c701b602d40628083021e08548338457177a0d4416b8c40821f031464441058006005408740db800602d491d8083000603148638c88816b031400f80c501b6041409180b5000600dc0a58003010600dc8638ea70276477c3c687868277020c475412381b6031408280030106431c627410581b6000c04190c7018a415206dc0c5002a000c06680b501b60414087c0070d6504160018037021e04141e28122820b04ec69b82231a0a0d4422c81051a8d043e65e83c519a9036e06d80b5018a000c01b832d021e052e3c384590f1a05c206dc0b5018a000c01b8785000600dc06280cd016a053c0aa80db06a2052c0418ea717660b5c5f94155818a02d40a9c0030f0e00da0a7c0c5000600dc1e2831c829702d406680c5000600dc10680db17e9048e79580db86a2036a05ac2b5018a000c05a801e821f031400f410585b219245e940db81b61164082810f046a2a1c5be410f9a160b5468b4105845e198a06dc6870c1103661e183c7090103360018210818f105c0de82af171d03160018676816f238405b84b50972237a05bc8e111ba132452140178a4e14dc220846b0885003600b800d10b502ce2c9854b0dc5006e6138c0304522d7a006c851001a164c059801710aa031441f854d065e16e47bc87e70fe620d46f087a3076a0ebc14d837513e2006c05d80cf016e210c0be928c818b03147578842818b16cc77180c510ed02de0d681af0ae102ce059801d0166003405b816310ed02de1bc801d10ed02ce006810f1085025604a8e54801b0034439401d8db206ac0d783a5029a0caa006c0150be606a400e800d0bc206bc42880b3026a1b046a040b38166005c05b40b3802e216c43b80c710e602cc066884310a20a6c1988804819b214400a829b05be215419883ac818f21dc439801710b606b40d7801506ea0d6c1bc88548187) (ReplayFast.packedGroup 6 0x28e08f809480f3103c03c40818ece445a03ac4ff0d8500be1888a45061a0662000c00100ea02040b480330172091c017846b08aa05e40dd81b30106000c0ee8137026a3bac27b81170ae21cb46428c3b180631d40fa83ec810302e412381bd02a206cc041800d0006028c0ee80810491028e000808300060d1c0d981bb0172030c0f7800100ea05940b68003048e06f401781050e5a11ac041800d040a028c34884f30daa066a102c0030d1a101c445919b060e022c493419b8b5a4a1a061c00100ea05b40178247037a0544041800d00060a2431580a30186090c18540c389e616b4247831a817302e4048c08323f500be01781790376066c0d98015000607741a480911dc6030a048c24702a200bc041800d0006090c04891f90495030e3968ccd172e33fc6968d9114ae388c3f840758006090c12381bd02a205e40dd81b30106003404a800304a2093c0618df91f1208142f2830f00ea0c345364205848e09440418151000606ec12780c31bf200343d7903a818711b42358083012a081412a80c2849f091c128846d08d606ec04a8003049e0814061808304ab1b0c2838559068d093e0bc81bb0366025412a86b5049d0956123815102f206ec0d98083012a1b04127c24f1f1109461238151005e06ec0418095199a2f8c16c8d971bf2350a127c30f061a0a42125c72d1b2d091e83a82470366000c0ee926f04931cb48e94247a20a183405cc00303ba02e481d40c38186352a116c4f500410006000809481cb30c45ac80e5174d0206040926c805f000c0ee802f036649bc3968c8f0d3a30ea017c247045a00bc252819b0366132426191bd000622a4124889d0116229a124d04d1155091e1168003005e129400a81dd13362624225808b07d624e2116c02f097e130425e80150006058c4c4899301163e6c1168938816f022c4c4402f800612940cd81b3012a020c017828d016e04241288015048902de049839b03b900be05b802f0c961a44001801504921cc40cd81b3012a020c8028247173a34e407888b0848f132425a80b311c5024e00a82490116091c26484b5116900be0bc80b70c9606cc04986910c52187c3138003094a020c067802f0496157c29480030931092e041809504a2110a05bc24b016d09261248a310972235a124c4c9096a2352123c2490972091a125c003048502de347864b094a025404180150006093c0a8824b146e02dc128c071068e0002127c083001a01d2017c015005e022c00a824f049212c44db424f898612d44da424b82a221bc51b4249802a26e40458a30848f005445b808b11ad063604a80150e6203020b1c0151161022e0b183a9002a1cd4777818d075202541f9808a82c70ea40ee415d82c601b204ac095010600544b740958106001c04a815d1e0a28220aec0070209033606681dc812b0ea4041801502ba077404a8247057a3b8c4b8409587520774041815d0a96396c04a88a282bb020c0ae4247810624aa120c6110481091612289a10962264a122c4c3096a263a116c58714b108863c18d35045a2e0a015c221005509061108e1080530884014403789fa00da022c045006d000e001803680fb088403e423f8442177211ec221120108de1108fb28147028c01b42358f3e00da118c2210f95068611081a0843b088410e421584420852117c221208d08ae11085fa84370884750409f8442027a10cccf1006d085e110923a8427088489d421184423daa106c2211d7d082e110902e8413088471841d790fa00da0e8c915006d073676d8036839308840e641c7844244f20e1c22122c1070611090d8837f088483341bd8cda00da0ddc257006d06ce1288036835f092401b419b84b600da0cac255006d062611f8036830f092c01b4183849e00da0bdc247006d05e6122803682eb090401b416b846e00da0b1c217006d057e133803682ab098401b41518cde00da0a7c25d006d052e11082088143028401b40a7814e00da055c0ab006d00260048036827714c401b4133872a064a092c59b05a1048e0c1802082430c8424182eb082903ce62e8bf7046230aa004c0090381035e0048f3481ab002456d40af80120352052c0090241028e00489ac812f00240df40918012288a047c0091bd1020600486d280f70024754406d801217da010c009004101769498e2d04560292013c05d067e01b4013894f00d623ec00a8003006e04dc4b8840b03662f140e38be080db009c02e832d090d01ae1a1806b00f60174036894c80bb03cc1c1805c80d70e4403580b5221101ae15a910f000601ac108920a80d7450c887800307aa01ac00780810e8501ee15a807a810b07ec5fa407b868640cc1c4800300d601ec434800f07a6020600182110106005401b872b24de024414086c3194101ee389864280a7084c01b402f93fe28ac2588a30800300bc000800f0412095c041824314d100f601e876305e500f65da8bb705aa2eca017c001001e082412b82431f110006007820904ae09440ee8083007a04dc0008527148e05ac361883b09020d347de8e490115000601e802f001e082412b8245002a014c36c873103ba0d24104822101061b0c240831f0001014e01e800f0412095c0ee801500a61cd40418fbd0d860d342404053801e082412b803d00f6020c09b81dd002a1cc4361848106a60d540408145010a18b42ba857f00a5)) (q (ReplayFast.packedGroup 6 0x1834630403d8052005c001801f155220a412c8bf68053005c001801f0072007c00180170052325c5534039a3ae30aa014cc5d185608cc5aa40279fe239f46f8401f848600a401c82430052009c1e2800f0776005c00f8f03109500a601e8243002e000c1e2800f018e00fc1218003042e020c10883c5016a0eec0828237012e01ac08b8028820b069c15c84e4818f085c0634029826e47c4014403d84860f140078243078a000c04a8105007200f2082c2172155036e6298bbf05ae310a063cc39191208cc5ae40c380a6033205bc015016e24e205cc71b24c5026e0f18a5a81230244648801f803e090a034c0150172262200fc09b0106000c00b80cd00d2007c1a880390416085c0828220807303341a88026803f01a406683bb078a000c04180950186087c10b801f004e022401e8039046e025c0898a06803f000c10b801e818701a400b83c50006026c04a80830186087410580db018e08cc09580ae818f04845a540c3812a0f14061409b812a020c30586050c0e04f40a9824300060eec066809b06a21fd406391f108b21e3c0448ae115ce01ac09b4153878a090a061c0c318a504f600a80170e6904be0db812f172a085c5ce412f8466361c10b8d9e82572f4416b8d0c8053167c014412197120b5c5c74105842e041409082271731048610b8782820b08943bc407585f647bc196813d024201d400183c3020a1e1203ac0751dd1048603a82fb1c3e04ac115812082570bec03a80391dd6387c8f7813d0d86140427790051c5e04ac0df814b04620f141e185cf0296033409e878715260d6423285231eea1bf2095c0750243000c774407585f61b0c28090051c5e47bc03a8015001a05a4095812f027a054c1a1814b0e6a060c0ca86c309ee31d40908c032506067c803415389ee00540a980b500d618641b58e4682a703341a4801502961cd40298c27191631d45af87e30efa1fda090cc0318ea4a0c59182bf1909040e0d481ad009d018e4c184ab1309011e023888f1152018c51e40e79622080c5fe4007800e22ca065c20f113d031640a88a4800f058c0628007029602e2062c16301660252002c083000902fe54586c5152d027e36d8e790c61026e00b80270006348c67b82231989009e0138069878a003a013c153002f000c3338027002e01a415a83c90006026c06284b90992131c04f89dd144a279a04fc003079201a400b84a5013e28e40658e17017d032e03483c9078e039a062c00307920ad40348017004e0f1c06280cb013e039e321871f049a1c72065c15f1175031600183c9056a01a400b80270136289445f8003079201a400b84a5013e040c05fc71f240e093421f409b8136471404fcc4f1822031406581df038e2ffa013c01700d20ad41e083c900061ca404f8667094a379445780270b2e23142a286eb07ca1c0434c8160813f000c3338729002e01a415a83c10792000c04f80bf02ae04845ad826d01ce2ea204fc4c7098212943218165013e275c2418a0c813f031438f91c504b2027a0b2c4c7097212946f28a3b13b21d5451f4121856a0f1c00180bf02ae47b2013c003004e18dc50040279bca22bc2cb86370a8a0ccc19e83e5119a226c090855d050e009a0afc4c3098e230a04dc69313c6130446140178136040c00b40a98ca2086a00bc15f01360f241e3800302ca2bc4126871d0136000c0af83c702ca2bc403483c1048218448ed8a39047e093490383c90152428c00b832881530a6c0b68729076602a20b6c3c70e56000c57881a901ad059604d8651000608241e38c6082bf0f1c04d825318b1055e0af80028207000c51c8e16818b031462740cb989e30440f58b1e818b30440f68c7e817f39f48d7406980d2026e1e38aa9000501a613480bf078e000c034824d15e101a60018a39078e02fc1398aeb04d206ac15a83c107920a6c0018d5f234206946238b1703821844034823f177205c40ab8e7b01ae224404d889a817f09d41e38c5f018a11c462c86990ee6316a034c611007e2b4a013c003002a032c0b2806907921ca48e28027235e2a92034c17702ca032c00180bf02da000c00a8069018a1c8a05fc17702ca000c1de8179235e040c2e585c90a4e02fa0bcc17702da000a0bbc003002a03144de4165800600540b2800302ee46bc00a8fc9004d05de001872902db009c8d740cb865a032c00a903282cb471407540cb800600540658729238a009c0b240cb856a000c06591af002a05dc11d816c82ef33e4001416d802a3622065c003002a032a0b2d1af137905360a6896482bf39f48e2409f8b3a22641d9844b0d12027a0a6c14d02ed05460ac81d082130a6c15180ab021105368cd88a307420534740819d12c602ec06e896b097205444b883791e361a0c7f1882f0fce1f1c24486c9213215844b38969209e39f44b74151829a0e840cc8589033a466c45182ad012a1a02057c2c51ef5007600e80ae80cb01ac032414f8ade055209ec209000103c6834814e81db12b42d44097801a025a075c9db02bd011e07080468023012400840e581ca03ac5a480f1173d03ae076908a81d303ac6188ba701d22c6a065d1af0195043e24b8e4f11a504160878083042a0f14082813596be322c1198c3a821f020c10a8105021e313a082c23f0c29030e60082d5188502e600a800303ba1cd477780951e0a49d43f587dd0279) (ReplayFast.packedGroup 6 0x253c3e1894080df005c4a182a3007e029c02e806b128e251414d84d500a6038c037894b0e5a37da037c4bd07c2031a035c0d309aa16748878ebb015640242258e2b0211017600b803f1fbe01aa01fc01712860aa402e8aa30e5a00fa02ec06f002e01744a389430552227c4a78949097209e43418927014a3c0475680bb11ce2cdc3a387f901ee03d435589450132197c26b86590229029600b8943129e252441e894080df005c02e89470b3a133430d405d802e250c154889f129e3e0c4a4805d01ba249c1bd84110266250202ec0171286227c4a7805d128e02940378940814b005c4a18f01072a249c1bd819280bf4a3c3fd405d802e16746e68525099a1cb42e1401d929600744a5859b065a3ac41a08121124e017474086451282047c6f2405d802e239c0908927113e017c05284511e020fe41f8872d23ce011c02e405f802e250c4a0805f1d9625143cd83ef1ce242044a34121802e015c4a1401d802e250c1a3801d00ae249a00ec017028a166c88d8ff3003a1cb208fc01706820cb44a2894311ce017c309889f09b6251a07fc01701fd045e0038039802e1cd200ac259002900060008038820700040814115800208d2058c00101610026000800882270004858404580020112082c00115d503fe000857281f7000415d40f380023762075c00101d503c600081d681c700040e640db8002353a06cc00101e103360008d72818f00046bc40c3800235fa060c00117ed02de0008b28816b000465c404f8002013a059c00118ad02be0008a8c814700041b0409b8002360a04bc0011aa102560008ca88127000468e409180022d52045c001181102160008c2a8107000458b408180022cd203fc00106b501f60008ba280ef0004688407580022cea034c0011b0901760008b40808300046ab40178002005a01fc0011a49005e00b8c62807b00046bd403b86720cf44774033800235da017c001188d00b60008a8a80572b140c4402980023172011c3a900ae032444e401f913e0ce400f88b320b615ec2cd9163115e0dd424b401f913e0ce431b883502823d5445286f10f620494457401b8002316a00ac0011551003e0008838801b000407940078002318a001cc4d010a2c52000c00323360002001c00700060254006892f016e007c0ee80b31dde24ea006c0070006022c03440078296001c00a807f0106417c0164007803e0c74015801f00fe045410b8d391a0e08945ce4001801e0034015801f16be309c59180cd0692001c07180ef175630ec011801b1806000464591190f021dac0f08fac8047007c0078b5f001a2c8c066800701de30ec01181ae800f007c77780068047003c011802b003e2a8c02040238056007c001804100fe0c72007c0cd0692003c017800d0056007c01481830002309c601928319164324011402f82960652014c14b001f000c115800f001a020c01490d70ab226ba007c083001e000c1158e1f0053000c00f809501060c7482f80292205003e00f8083001e00bc0ca905f063900be00f809501060d1c8814023801a007c59180010046322a007c00d003e020c0d38137046e368c27b8183032a11549418c0319220fb42818c74801b003c048800d0002060c01e400f801e052a00ac01f0639003e007801f063a000a007c00f001a074c00a800300530f0c0164015812a003400a801f03a60304006802901fe03e4015830d240900b6015801f184e00b46014029810600a41a3402d844630ea014c00d0052074c00a801f012a00b401780c0805b059c0b7800d03a600c400a801f012a030454e8a9f0626387429e8077080a109c0498c7c801b003400f8b5e802b05a4041834701060cb4015801f0006070c61391b1015d0036041800d00060054612802b001a000401d80150122007c04a8c27190a322c60180c1061e026c60b40158076007c04a811f00521ad400680010006024401d801f0106005401f8033243a045c7778e150272117c27b8c8518ea322c60181f9005900fe00f91030129003600f803b0056026402e8115001a43cc0078aa2801b0034000801f00ea322a006c081007602640158083001a007c08a805d01f6181401f87730532192c03e861f1d3628941854081812e00ec00f80810452300a040c09700ea00ec04c802b003e00040aa821919aa366407d8d950bfa2ec434c8d9d04ea337c0f181a30101025e03a803b013200ac00f8d050036000203ac03b0056026432f814f003e01740ac403b806a020c04c81d500760004810803d803e00f4645403b81060724015801f025e34dc01d8b848057030c063802b00fe02d2015c0b5012a03341a8802b012e028c06c402b81b6007c0668351012a00ac03a811e805702d4015801f019a0d3c1378db901b60d440c640dba01a02d2015c0cd016a0f0c1a882170055031e04b87d4816b052c0668029042e0d4400f8095016a01d406040b5869e007c1e940a3812e000c041820d016a0a1405140b5803e3682051c09701460f0c00181a10006007c576813481470d4404a80db0106025c11e8002812f052c0294089899a112c2ce8e011eba417c23d406b928e252485f894e807f0ee40a58158807b32143508c3a8057007c0514029803e324200bc03d003e005c328803f1c66000a00bc017003e000c079802900563182014c01f000600a401e8089002e03cc0ec822e807f))) (q (q (ReplayFast.packedGroup 6 0x2ac041800901b2408406882e1000a01fc81081cf242e030c062831880572b441468080802749bc04d40098012020c006808b03ce0212004c009001a044a008c00d002230140f88bec802307940ef8bf0801300340248011001229f454181e5151100460559217018500260559021039e00d43058009002605140084013815601e402580118c462cba004c0ab006a00ac0608081002243340d68149015640840e781c70c1600343118013001101260559223015640841a08035039e00ac0408049002201e427a8149018627b2006c0ab0ee2003200bc13b013500560188145011e01cc007400d810a02ac0068773009d0036055862504fe003400a8081015e0302006c00d050205ec0558017009a01dc351869d190d005e055827f002e01d421a84250059005e0748016801b02ac054800c8157021405580eb01ee03d407d82590c2203e4000827f0426005207cc17501f103ee07a80f710960a24140807e81f30c5403f40f581ea021207bc08501d60c3c07ac08b03d2006a075c085005e07fc00d407f81f601fc04d40af95b203aa016c0af005a0c6a079c03d0b9503be00f80ee812b02546f2409b80be026a078c5591655037606e86e681df02542e2402380461272070c0e1193d01ce070807281bf038406f40e581c2339200bc10d002d019e033801680bb017400b40e382b2005a06ec4db002d036e26a801681af03f400b40d58202005a069c0d3002d028607c8016801f028400b4001801e0002068c60b244d033e20783fc806710b401940cd885e00ca065c3ef006503262118032818f108401940c5885200ca061c4390065030621b8032817310ac01940b7886200ca033c067006502d62ab80328167102401940098206002204ac03309ba005a00cc4d10065004e36a80350026006416780d511b6060491381730b12046a049c55f006501de03b8c78812303bc048405185f20142040c10b01ca005a00ac1071496005a007c015001d01de0498697018501d603a8077010207dc04a407783fa07c405b407580ea02d40f98076815703040fa801a80f7051c09140579bca009a011c4050065005e03d802300ae005c44e403f86720072011c02300f622cc4588593018a008c03d88b31d020e5401f889c8047008c03d40178196005c447401f8ab600ca00bc017003d00ee00b803a80c7005c03140a7802e053204fc01713a5027600b89848137005c4b94099802e2622044c017130501ee00b88a680e3005c477406f802e262a035c017068d01a600b892e8017489c005811b0395019636785970dd642f47dc405d80e200ca023ce7d006500de7fc8032805319940144033806e01744ca8033008e015c02e403380ba015c498803700ba26547f48032808f24c47f4804680bf20cc00e403780ba00dc740812d126100de02e897506f2005c02e870b0e5a00dc76b90d51321017600b92770c86006a01bc9930b26246c40a837b12ea24c48858036808f005c4c7899300ba1f9c02389950fda1ffc122867b0cfa117400e405d9326091489040479d0a15a481c80bb1e0225d201bc0331262005c01b80c9132900de4c98593102a3a044ba4033931e16ac0198931132200dc478855d0282011c04e916b03723f1c2c180b8808f05042ae8995007a043c1ba86dc806f264419d8037132a1a0c1b74037867600dc4ba86f1137604a43d88823104a148471c87a3067618bc1da8201003900de00b845104720532019c0330b3623c443089310282446c7f9886b007900ce2aa859b0676218449890d50066263401e8037104a19943d180291d9647148e391f50942441445480cf02b20574237403d802e1cb201bc98d0b3613bc079908112e900ce19d812711523c5c09388a90fba3ad40cb801d802e00dc01e894f008e25041bc801d129a164c406892707421cbc0194047806e00f44a783951d02249c01fc37b016500f600b801d00de0b7201bc0171285007600b803f003a25244a180571fd2249a00ec017128600fc01b801d00ae1adc493403780ba251c73e805d128e017c03280290cce15142cb89411376208c3e984f907be00dc40f84f700d625143218b25031601a404d803d00b6011c36185c12249019600b806b007e250c02f89410de2197c03289bb10421ffc1d1807b128a190c5928a610f620eac066407b80ba39f44a3406b80ba251c2ce84b109722514322889e80cb01744a3894b0aaa0adc01f801d0cbe017c424870310421ffc03286f500f60e8c3d781db0642027c51a864280cb005c01f89430746493433e89e10d56251415484dd01b5017601f884908aa199401491f5238e01744a5859b0aaa128406b405d80be250401f9081103211242cc85a509d206d47fe817d0372249a01fc05d007e005c4a1894f00be2504068892700d6104202fc06f00ca005c037803f00ba01ac4a1894f01320dec4a2805f128e443c473813f032202ac09d808901e1017e22a8665097a017c052d1c50051017e332805f0d5619f4069815081333a04493406f82420efc4934065807e0174068892700de0194473406f802e250c4a7803f00ba0344493837b027e06440298f9b072a16142c380a280d7005c4a1894f007e0174068892706f61bac15180d300d6251c0378dbd0cfa4a44388406f807e017414d84d5013201bc8de4099802e250c01f805d054601ac4a380d1124e) (ReplayFast.packedGroup 5 0x261c6c980650032027a003c70b01fd000600080708007008426084bd0056007c06980228003000c034813f1b660084019800300d21c2c33286eb000e029c04380011bca261a003c70b002e00f4013831c800300842cc8665027e00540438001130e439c003811d0032036c3808fd302b500ce04c8021097e15348688665123d000e69f8002804700642e285770045000e00186f30e16027c04e802122d602ec28b87c71b69008602f8020805f00a40178039008100be01f8301013100a602f8029005e20241969265003900be73881c4805300a4010402d803200da003c035000d00ae01a8062804f00d48e24025806a282a010c0350111005601a801480370efc04d4011808a026a005c6f901350026051809a80073a0404d4001803a006c01980cd00020614000801b0172033406380330016002458e81f70005002e0738003805a000a004c1fb010500060008e00800f01bc04490bf01390006003803900023fc4004859b0c2e010c1fd80b5017e002c88a80c90b86220401e400b80023fc40788009803a00ec0008117003a3fc42cd805700a22b5c91040018086185c000804b0012013401340098002011c90b8025003a18e4002c03b012d00060158025000a010c0d48001001205ac00e803b005e002c13b8717062a0c5c041801100f5002e09d800902d600940028001003a00ec01780430c2e012413b802f03521c5c227800b01060c5418b802100230184008402f80fe0b84017404982d60014082808d023209dc03f4009800a0024000c02501ca073c05f80b7008601cc70e80cb1246016c0d886cb003a000401d829b0c6e0122002c1870009012610380ad0dc9009608b80250c2e010c02480dd008e033c070804d02863bd2012c1170c2e010c02480250262009a026cfaf244e3a92025c01f0aaa033a024c0930ab2033a01ac117008e006e00e863b242e006a018c39d013500ae0718004802b199c052401181660162007c0530135003602a80de801302140488082800b0074000c085000200340f3808a80030024000804f010602ac3ba922300ee126c61b86a3190d00060559217000a002400080110556003c0418031001a02ac0339231045a0aac02e80d50c0a459431f8049002a073c0354011800a09640088083006202ac302800900022a145418c29244630c401580c30c7e188431180151c3a059c039401580ce030c2f480150c4500ae00280ab0c0a020c004800d098e2cbc05089b2800b021405580830012036481080b10c0a001401a861f0c9601b4163802b00fd00d600682ab006a012602481e518261a7460640498a1e314201ac0830012003406b8292800b)) (q (ReplayFast.packedGroup 3 0x403780050cfa000c347809d005211248b98599000e1bc435b8069001e0254010844902fe03b428c818e800f0084002867d000201bc347809d22e6007c1d186d90b5e006c0058069002a0044003857b0b0603bc05e800d00f90016010800100de3f1c0098069000a02742248009001f00842cc8665130e13a48e740098042493408885890af2004c3328599005216bc2aa80251dee007401d8add239d0016000806f005200246f280191f8a18d4088801d242e3bdc00240098042000403785990cca3f1c0348013130e13a46c991cf088e00b2003c00b001e00c400440018002001c2ae80210cca1c2c079803d21aa) (ReplayFast.packedGroup 0 0x17c010802f0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26015 : (runProg 6 (evenMask 217) (s26015,get4 s26015 0) p26015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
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
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h56 h58 h60 h62 h64 h78 h80 h84 h87 h91 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26015 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1008,Z5600,Z1008,Z1008⟩,⟨Z1784,(R (R (R Z7305 u16 16) u58 58) u80 80),Z1784,Z1784⟩,(R u49 Z2529 49)⟩,⟨⟨(R u1 Z200 1),Z4592,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1187 87),(R (R Z6244 u16 16) u80 80),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1994,(R (R Z7389 u16 16) u80 80),Z1994,Z1994⟩,(R u56 Z2793 56)⟩,⟨⟨Z392,(R Z4939 u84 84),Z392,Z392⟩,⟨Z1352,(R Z6682 u58 58),Z1352,Z1352⟩,⟨Z2200,(R Z7625 u58 58),Z2200,Z2200⟩,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R Z5148 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u91 Z1599 91),Z6978,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2323 109),(R Z7787 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z5719,Z1095,Z1095⟩,⟨Z1864,(R (R Z7326 u16 16) u80 80),Z1864,Z1864⟩,(R u113 Z2603 113)⟩,⟨⟨Z276,(R (R Z4753 u14 14) u78 78),Z276,Z276⟩,⟨Z1215,Z6294,Z1215,Z1215⟩,⟨Z2047,(R Z7421 u58 58),Z2047,Z2047⟩,(R u56 Z2853 56)⟩,⟨⟨Z474,Z5036,Z474,Z474⟩,⟨(R u91 Z1407 91),(R (R (R Z6777 u16 16) u58 58) u80 80),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u43 Z2224 43),(R Z7656 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3260⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5173 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z7058 u16 16) u80 80),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7852 u58 58) u64 64),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4052 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z5802,Z1128,Z1128⟩,⟨Z1887,(R (R Z7349 u16 16) u80 80),Z1887,Z1887⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z318,(R Z4793 u84 84),Z318,Z318⟩,⟨Z1279,Z6390,Z1279,Z1279⟩,⟨(R u56 Z2065 56),(R Z7452 u64 64),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5077 u14 14) u78 78) u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 Z1442 91),(R (R Z6855 u30 30) u64 64),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u43 Z2243 43),(R (R Z7703 u30 30) u58 58),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3339⟩,⟨⟨Z927,(R Z5344 u84 84),Z927,Z927⟩,⟨Z1660,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1660,Z1660⟩,Z2478,Z3680⟩⟩,⟨⟨⟨Z160,(R (R Z4154 u14 14) u78 78),Z160,Z160⟩,⟨Z1144,(R Z6162 u58 58),Z1144,Z1144⟩,⟨Z1967,(R (R (R (R Z7368 u16 16) u30 30) u58 58) u80 80),Z1967,Z1967⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨Z353,Z4884,Z353,Z353⟩,⟨Z1335,Z6558,Z1335,Z1335⟩,⟨(R Z2098 u120 120),(R (R Z7566 u58 58) u64 64),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z5101 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1516,Z6933,Z1516,Z1516⟩,⟨(R u45 Z2299 45),(R Z7757 u58 58),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3464⟩,⟨⟨Z992,(R Z5390 u84 84),Z992,Z992⟩,⟨Z1742,(R (R Z7263 u30 30) u58 58),Z1742,Z1742⟩,(R u113 Z2510 113),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z5616,Z1042,Z1042⟩,⟨(R u107 Z1819 107),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z226 65),Z4624,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1192 87),(R (R Z6254 u16 16) u80 80),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2020,(R (R (R Z7393 u16 16) u58 58) u80 80),Z2020,Z2020⟩,(R u87 Z2829 87)⟩,⟨⟨Z402,(R Z4951 u84 84),Z402,Z402⟩,⟨Z1358,(R (R Z6710 u58 58) u64 64),Z1358,Z1358⟩,⟨Z2204,Z7633,Z2204,Z2204⟩,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u109 Z664 109),(R (R Z5152 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z6990 u58 58),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2327 109),(R (R (R Z7796 u30 30) u58 58) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,Z5755,Z1101,Z1101⟩,⟨Z1873,(R (R Z7333 u16 16) u80 80),Z1873,Z1873⟩,(R u113 Z2613 113)⟩,⟨⟨Z286,(R (R Z4759 u14 14) u78 78),Z286,Z286⟩,⟨(R u56 Z1219 56),Z6318,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2051,(R Z7425 u30 30),Z2051,Z2051⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z488,(R (R Z5058 u14 14) u78 78),Z488,Z488⟩,⟨(R u91 Z1411 91),(R Z6784 u30 30),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u107 Z2230 107),Z7674,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3300⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5186 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,(R (R Z7064 u16 16) u80 80),Z1625,Z1625⟩,(R u45 (R u43 Z2395 43) 45),Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1132,Z5962,Z1132,Z1132⟩,⟨(R u45 Z1892 45),(R (R Z7354 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2694 49)⟩,⟨⟨Z331,Z4827,Z331,Z331⟩,⟨Z1286,Z6478,Z1286,Z1286⟩,⟨(R u56 Z2069 56),Z7468,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1466,(R (R Z6885 u16 16) u80 80),Z1466,Z1466⟩,⟨(R u43 Z2247 43),(R Z7731 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3394⟩,⟨⟨(R Z932 u84 84),(R Z5364 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1669,(R Z7201 u64 64),Z1669,Z1669⟩,(R Z2485 u80 80),Z3686⟩⟩,⟨⟨⟨Z176,(R (R Z4164 u14 14) u78 78),Z176,Z176⟩,⟨(R u87 Z1175 87),Z6194,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1979,(R (R Z7372 u16 16) u80 80),Z1979,Z1979⟩,(R u56 Z2750 56)⟩,⟨⟨Z359,(R (R Z4906 u14 14) u78 78),Z359,Z359⟩,⟨Z1340,(R Z6574 u30 30),Z1340,Z1340⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7576 u58 58),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3105⟩,⟨⟨Z605,(R (R Z5119 u14 14) u78 78),Z605,Z605⟩,⟨Z1550,Z6942,Z1550,Z1550⟩,⟨(R u45 Z2307 45),Z7763,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3489⟩,⟨⟨Z996,(R Z5402 u84 84),Z996,Z996⟩,⟨Z1754,(R Z7289 u64 64),Z1754,Z1754⟩,(R u113 Z2514 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1067,Z5625,Z1067,Z1067⟩,⟨Z1841,(R (R Z7316 u16 16) u80 80),Z1841,Z1841⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z233 65),Z4734,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1196 87),(R (R Z6278 u16 16) u80 80),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2032,(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),Z2032,Z2032⟩,(R Z2834 u120 120)⟩,⟨⟨(R u1 Z414 1),Z4965,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1389 91),(R (R Z6764 u16 16) u80 80),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2212 43),(R Z7643 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z5159 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1607 87),(R Z7000 u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2331 45),(R Z7836 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z5769,Z1108,Z1108⟩,⟨Z1878,(R (R Z7337 u16 16) u80 80),Z1878,Z1878⟩,Z2626⟩,⟨⟨(R Z295 u78 78),(R (R Z4763 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1229 87),(R Z6342 u58 58),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u56 Z2055 56),(R Z7433 u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u113 Z2921 113)⟩,⟨⟨Z501,(R (R Z5064 u14 14) u78 78),Z501,Z501⟩,⟨(R u60 Z1426 60),Z6801,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2235 107),(R Z7680 u58 58),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z883,Z5216,Z883,Z883⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7169 u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u109 (R u107 Z2421 107) 109),Z3653⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4138 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1136,(R Z6066 u30 30),Z1136,Z1136⟩,⟨(R u109 Z1931 109),(R (R Z7359 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z335,Z4852,Z335,Z335⟩,⟨Z1305,Z6522,Z1305,Z1305⟩,⟨Z2080,(R Z7482 u64 64),Z2080,Z2080⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z565,(R (R Z5089 u14 14) u78 78),Z565,Z565⟩,⟨Z1497,(R (R Z6920 u16 16) u80 80),Z1497,Z1497⟩,⟨(R u43 Z2251 43),(R Z7736 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3433⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5373 u84 84),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R Z1675 u80 80),(R Z7236 u58 58),(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R u49 Z2492 49),Z3712⟩⟩,⟨⟨⟨Z185,(R (R Z4168 u14 14) u78 78),Z185,Z185⟩,⟨(R u87 Z1179 87),Z6214,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1985,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1985,Z1985⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z369,(R (R Z4912 u14 14) u78 78),Z369,Z369⟩,⟨Z1344,(R (R Z6594 u30 30) u58 58),Z1344,Z1344⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7593,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R Z612 u80 80),(R (R Z5126 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1570 u78 78) u126 126),Z6961,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u45 Z2311 45),(R Z7770 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3498⟩,⟨⟨Z1000,Z5436,Z1000,Z1000⟩,⟨Z1771,(R (R Z7295 u16 16) u80 80),Z1771,Z1771⟩,(R u113 Z2518 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z5646,Z1076,Z1076⟩,⟨Z1858,(R (R Z7320 u16 16) u80 80),Z1858,Z1858⟩,Z2575⟩,⟨⟨Z247,Z4745,Z247,Z247⟩,⟨(R u87 Z1200 87),(R (R (R Z6288 u16 16) u58 58) u80 80),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2041,Z7411,Z2041,Z2041⟩,(R u56 Z2846 56)⟩,⟨⟨(R u65 Z449 65),Z5014,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1393 91),(R (R Z6771 u16 16) u80 80),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u43 Z2218 43),(R Z7650 u58 58),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3241⟩,⟨⟨(R Z773 u80 80),(R (R Z5166 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1611 91),(R Z7032 u58 58),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7845 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4005,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,Z5791,Z1124,Z1124⟩,⟨Z1883,(R (R (R Z7341 u16 16) u58 58) u80 80),Z1883,Z1883⟩,(R u56 Z2647 56)⟩,⟨⟨(R Z299 u78 78),(R Z4788 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z6366 u30 30),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u56 Z2059 56),(R Z7444 u30 30),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z2942⟩,⟨⟨(R Z510 u78 78),(R (R Z5068 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1431 60),(R Z6828 u64 64),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2239 107),(R (R Z7687 u58 58) u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3324⟩,⟨⟨Z906,Z5293,Z906,Z906⟩,⟨Z1653,(R (R (R Z7179 u16 16) u30 30) u80 80),Z1653,Z1653⟩,(R (R Z2458 u16 16) u64 64),Z3660⟩⟩,⟨⟨⟨Z139,(R (R Z4149 u14 14) u78 78),Z139,Z139⟩,⟨Z1140,Z6114,Z1140,Z1140⟩,⟨Z1955,(R (R (R Z7364 u16 16) u30 30) u80 80),Z1955,Z1955⟩,(R u113 Z2725 113)⟩,⟨⟨(R u87 Z343 87),Z4870,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1315,Z6538,Z1315,Z1315⟩,⟨Z2088,Z7502,Z2088,Z2088⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R Z586 u16 16),(R (R Z5094 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1501,(R (R Z6926 u16 16) u80 80),Z1501,Z1501⟩,⟨(R u107 Z2272 107),Z7744,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3439⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R Z5383 u84 84),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7247 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2506 113),Z3719⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4188 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1183 87),(R (R Z6234 u16 16) u80 80),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1990,(R (R Z7384 u16 16) u80 80),Z1990,Z1990⟩,(R Z2785 u126 126)⟩,⟨⟨Z380,(R (R Z4916 u14 14) u78 78),Z380,Z380⟩,⟨Z1348,Z6642,Z1348,Z1348⟩,⟨(R Z2176 u58 58),(R (R Z7604 u30 30) u64 64),(R Z2176 u58 58),(R Z2176 u58 58)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z616 u80 80),(R (R Z5141 u14 14) u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1576,(R Z6970 u64 64),Z1576,Z1576⟩,⟨(R u109 Z2316 109),(R Z7776 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3512⟩,⟨⟨Z1004,Z5483,Z1004,Z1004⟩,⟨Z1777,(R (R Z7299 u16 16) u80 80),Z1777,Z1777⟩,Z2522,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3831,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1009,Z5601,Z1009,Z1009⟩,⟨(R u43 Z1789 43),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u1 Z206 1),Z4596,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1189 87),(R (R Z6246 u16 16) u80 80),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1995,(R (R (R Z7390 u16 16) u58 58) u80 80),Z1995,Z1995⟩,(R u56 Z2795 56)⟩,⟨⟨Z395,(R Z4942 u84 84),Z395,Z395⟩,⟨Z1353,Z6690,Z1353,Z1353⟩,⟨Z2201,(R Z7628 u58 58),Z2201,Z2201⟩,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z5149 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1600 87),(R Z6980 u58 58),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2324 109),(R (R Z7789 u30 30) u58 58),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1096,Z5732,Z1096,Z1096⟩,⟨Z1867,(R (R Z7328 u16 16) u80 80),Z1867,Z1867⟩,(R u113 Z2604 113)⟩,⟨⟨Z277,(R (R Z4755 u14 14) u78 78),Z277,Z277⟩,⟨(R u56 Z1216 56),Z6306,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2048,(R Z7422 u64 64),Z2048,Z2048⟩,(R u56 Z2856 56)⟩,⟨⟨Z475,Z5042,Z475,Z475⟩,⟨(R u91 Z1408 91),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u43 Z2225 43),(R (R Z7658 u30 30) u58 58),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3261⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5177 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,(R u45 (R u43 Z2383 43) 45),Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4122 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,Z5818,Z1129,Z1129⟩,⟨Z1888,(R (R (R Z7351 u16 16) u58 58) u80 80),Z1888,Z1888⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨Z328,(R Z4794 u84 84),Z328,Z328⟩,⟨(R u91 Z1281 91),(R Z6394 u58 58),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u56 Z2066 56),(R Z7457 u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 Z1445 91),(R Z6873 u64 64),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u43 Z2244 43),(R Z7722 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3375⟩,⟨⟨Z928,(R Z5345 u84 84),Z928,Z928⟩,⟨Z1662,Z7190,Z1662,Z1662⟩,Z2482,Z3682⟩⟩,⟨⟨⟨Z161,(R (R Z4156 u14 14) u78 78),Z161,Z161⟩,⟨Z1145,(R Z6166 u64 64),Z1145,Z1145⟩,⟨Z1972,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z1972,Z1972⟩,(R u56 Z2746 56)⟩,⟨⟨Z354,Z4888,Z354,Z354⟩,⟨Z1337,(R Z6562 u58 58),Z1337,Z1337⟩,⟨(R Z2099 u120 120),Z7568,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,⟨⟨(R Z591 u16 16),(R (R Z5116 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1518,Z6934,Z1518,Z1518⟩,⟨(R u45 Z2300 45),Z7759,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3465⟩,⟨⟨Z993,(R Z5392 u84 84),Z993,Z993⟩,⟨Z1743,(R Z7282 u64 64),Z1743,Z1743⟩,(R u113 Z2511 113),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1063 u23 23),Z5617,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1828 107),(R (R Z7312 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z227 65),Z4648,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1193 87),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2021,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2021,Z2021⟩,(R u87 Z2831 87)⟩,⟨⟨(R Z403 u80 80),Z4953,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1359,(R (R Z6712 u58 58) u64 64),Z1359,Z1359⟩,⟨Z2205,Z7639,Z2205,Z2205⟩,Z3211⟩,⟨⟨(R Z665 u78 78),(R (R Z5156 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1604 91),(R Z6992 u30 30),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2328 109),Z7804,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,Z5756,Z1102,Z1102⟩,⟨Z1874,(R (R (R Z7334 u16 16) u30 30) u80 80),Z1874,Z1874⟩,(R u113 Z2614 113)⟩,⟨⟨Z289,(R (R Z4760 u14 14) u78 78),Z289,Z289⟩,⟨(R u56 Z1220 56),Z6330,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2052 56),Z7429,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z489,(R (R Z5060 u14 14) u78 78),Z489,Z489⟩,⟨(R u91 Z1412 91),Z6788,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u107 Z2232 107),(R Z7676 u58 58),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5198 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1630,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1630,Z1630⟩,(R u109 (R u107 Z2409 107) 109),Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1133,Z5990,Z1133,Z1133⟩,⟨(R u109 Z1918 109),(R (R Z7356 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u87 Z332 87),Z4829,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u91 Z1292 91),(R Z6486 u58 58),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2076,Z7469,Z2076,Z2076⟩,Z2999⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R Z6915 u58 58),Z1477,Z1477⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7732 u58 58) u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3395⟩,⟨⟨(R Z933 u84 84),(R Z5365 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1672 u80 80),(R Z7225 u58 58),(R Z1672 u80 80),(R Z1672 u80 80)⟩,(R Z2486 u80 80),Z3688⟩⟩,⟨⟨⟨Z178,(R (R Z4165 u14 14) u78 78),Z178,Z178⟩,⟨(R u87 Z1176 87),(R Z6198 u30 30),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1981,(R (R Z7373 u16 16) u80 80),Z1981,Z1981⟩,(R u62 Z2754 62)⟩,⟨⟨Z360,(R (R Z4908 u14 14) u78 78),Z360,Z360⟩,⟨Z1341,(R Z6582 u30 30),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7577 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z606,(R (R Z5120 u14 14) u78 78),Z606,Z606⟩,⟨Z1556,(R Z6944 u58 58),Z1556,Z1556⟩,⟨(R u45 Z2308 45),(R Z7764 u58 58),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3491⟩,⟨⟨Z997,(R Z5403 u84 84),Z997,Z997⟩,⟨Z1755,(R (R Z7292 u58 58) u64 64),Z1755,Z1755⟩,(R u113 Z2515 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1070 87),Z5631,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1849,(R (R Z7317 u16 16) u80 80),Z1849,Z1849⟩,(R u113 Z2556 113)⟩,⟨⟨(R u65 Z237 65),Z4740,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1197 87),(R (R Z6280 u16 16) u80 80),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2034,Z7399,Z2034,Z2034⟩,(R u56 Z2841 56)⟩,⟨⟨(R u65 Z434 65),Z4981,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1390 91),(R (R Z6767 u16 16) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2213 43),Z7646,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3237⟩,⟨⟨(R Z748 u16 16),(R (R Z5160 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1608,(R Z7005 u30 30),Z1608,Z1608⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7838 u58 58),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1111,Z5774,Z1111,Z1111⟩,⟨Z1879,(R (R Z7338 u16 16) u80 80),Z1879,Z1879⟩,Z2628⟩,⟨⟨Z296,(R (R Z4767 u14 14) u78 78),Z296,Z296⟩,⟨(R u87 Z1230 87),(R Z6346 u64 64),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2056,Z7440,Z2056,Z2056⟩,(R u113 Z2924 113)⟩,⟨⟨Z505,(R (R Z5065 u14 14) u78 78),Z505,Z505⟩,⟨(R u60 Z1428 60),Z6819,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2236 107),(R Z7681 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z894,Z5221,Z894,Z894⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7173 u16 16) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2435,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4140 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1137,(R Z6100 u64 64),Z1137,Z1137⟩,⟨Z1939,(R (R (R Z7360 u16 16) u58 58) u80 80),Z1939,Z1939⟩,(R u113 Z2718 113)⟩,⟨⟨(R u87 Z336 87),Z4853,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1307,(R Z6526 u58 58),Z1307,Z1307⟩,⟨Z2082,(R Z7484 u58 58),Z2082,Z2082⟩,(R u107 Z3037 107)⟩,⟨⟨Z568,(R (R Z5091 u14 14) u78 78),Z568,Z568⟩,⟨Z1498,(R (R Z6922 u16 16) u80 80),Z1498,Z1498⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7737 u30 30),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3434⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5376 u84 84),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R Z1676 u80 80),(R Z7237 u64 64),(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R u49 Z2495 49),Z3713⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4170 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u87 Z1180 87),Z6218,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1986,(R (R (R Z7381 u16 16) u58 58) u80 80),Z1986,Z1986⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z372,(R (R Z4913 u14 14) u78 78),Z372,Z372⟩,⟨Z1345,Z6614,Z1345,Z1345⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7596 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z613 u80 80),(R (R Z5138 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z6962 u30 30),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u45 Z2312 45),(R Z7771 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3500⟩,⟨⟨Z1001,Z5442,Z1001,Z1001⟩,⟨Z1772,(R (R Z7296 u16 16) u80 80),Z1772,Z1772⟩,(R u113 Z2519 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1082 87),Z5708,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1861,(R (R Z7322 u16 16) u80 80),Z1861,Z1861⟩,(R u49 Z2579 49)⟩,⟨⟨Z263,Z4750,Z263,Z263⟩,⟨Z1201,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1201,Z1201⟩,⟨Z2043,Z7413,Z2043,Z2043⟩,(R u56 Z2847 56)⟩,⟨⟨Z455,Z5023,Z455,Z455⟩,⟨(R u91 Z1394 91),(R (R Z6773 u16 16) u80 80),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u43 Z2221 43),(R Z7651 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3242⟩,⟨⟨(R Z774 u80 80),(R (R Z5167 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u87 Z1612 87),(R Z7033 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2356 109),(R (R Z7848 u58 58) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4007,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,Z5796,Z1125,Z1125⟩,⟨Z1884,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1884,Z1884⟩,(R u60 Z2648 60)⟩,⟨⟨Z300,(R Z4790 u84 84),Z300,Z300⟩,⟨Z1254,Z6370,Z1254,Z1254⟩,⟨Z2060,Z7448,Z2060,Z2060⟩,Z2982⟩,⟨⟨(R Z511 u78 78),(R (R Z5072 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1432 60),(R Z6839 u30 30),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2240 107),Z7693,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3325⟩,⟨⟨Z907,(R Z5341 u84 84),Z907,Z907⟩,⟨Z1655,(R (R Z7180 u16 16) u80 80),Z1655,Z1655⟩,(R (R Z2459 u16 16) u64 64),Z3672⟩⟩,⟨⟨⟨Z141,(R (R Z4150 u14 14) u78 78),Z141,Z141⟩,⟨Z1141,Z6130,Z1141,Z1141⟩,⟨Z1962,(R (R (R Z7365 u16 16) u30 30) u80 80),Z1962,Z1962⟩,(R u113 Z2726 113)⟩,⟨⟨(R u87 Z345 87),Z4875,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1321,Z6550,Z1321,Z1321⟩,⟨Z2090,Z7507,Z2090,Z2090⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R Z587 u16 16),(R (R Z5095 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1513,(R (R Z6928 u16 16) u80 80),Z1513,Z1513⟩,⟨(R u107 Z2273 107),(R Z7753 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3460⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R Z5384 u84 84),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7253,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2507 113),Z3722⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4340,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u87 Z1184 87),(R (R Z6236 u16 16) u80 80),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1991,(R (R (R Z7386 u16 16) u58 58) u80 80),Z1991,Z1991⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z385,(R (R Z4920 u14 14) u78 78),Z385,Z385⟩,⟨Z1349,Z6674,Z1349,Z1349⟩,⟨Z2177,Z7612,Z2177,Z2177⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z617 u80 80),(R (R Z5142 u14 14) u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1582,Z6971,Z1582,Z1582⟩,⟨(R u109 Z2317 109),(R Z7782 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3515⟩,⟨⟨Z1005,Z5487,Z1005,Z1005⟩,⟨Z1780,(R (R Z7301 u16 16) u80 80),Z1780,Z1780⟩,(R u49 Z2525 49),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1014,Z5608,Z1014,Z1014⟩,⟨(R u107 Z1815 107),(R (R Z7308 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z221 65),Z4604,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1190 87),(R (R Z6248 u16 16) u80 80),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2017,Z2017⟩,(R Z2813 u23 23)⟩,⟨⟨Z398,(R Z4943 u84 84),Z398,Z398⟩,⟨Z1354,(R Z6694 u58 58),Z1354,Z1354⟩,⟨Z2202,(R Z7629 u64 64),Z2202,Z2202⟩,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R Z5150 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1601,(R Z6981 u64 64),Z1601,Z1601⟩,⟨(R u109 Z2325 109),(R (R Z7790 u30 30) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1098,Z5738,Z1098,Z1098⟩,⟨Z1869,(R (R (R Z7330 u16 16) u58 58) u80 80),Z1869,Z1869⟩,(R u113 Z2605 113)⟩,⟨⟨Z283,(R (R Z4757 u14 14) u78 78),Z283,Z283⟩,⟨(R u56 Z1217 56),Z6310,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2049,Z7423,Z2049,Z2049⟩,(R u56 Z2859 56)⟩,⟨⟨(R Z480 u14 14),Z5050,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1409 91),Z6779,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u107 Z2228 107),(R (R Z7659 u30 30) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3262⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5178 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u91 Z1617 91),(R (R Z7060 u16 16) u80 80),(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R u45 (R u43 Z2393 43) 45),Z3620⟩⟩,⟨⟨⟨Z88,(R (R Z4124 u14 14) u78 78),Z88,Z88⟩,⟨Z1130,Z5827,Z1130,Z1130⟩,⟨Z1889,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1889,Z1889⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨(R u87 Z329 87),(R Z4798 u84 84),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1283 91),(R Z6448 u64 64),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2067,(R (R Z7459 u30 30) u58 58),Z2067,Z2067⟩,(R Z2996 u124 124)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1451,Z6874,Z1451,Z1451⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7728 u58 58),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3378⟩,⟨⟨(R Z930 u84 84),(R Z5346 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1664,(R Z7193 u30 30),Z1664,Z1664⟩,(R Z2483 u80 80),Z3683⟩⟩,⟨⟨⟨Z172,(R (R Z4160 u14 14) u78 78),Z172,Z172⟩,⟨Z1146,Z6174,Z1146,Z1146⟩,⟨Z1973,(R (R Z7370 u16 16) u80 80),Z1973,Z1973⟩,(R u62 (R u56 Z2748 56) 62)⟩,⟨⟨Z356,(R (R Z4904 u14 14) u78 78),Z356,Z356⟩,⟨Z1338,(R Z6568 u64 64),Z1338,Z1338⟩,⟨(R Z2100 u120 120),(R Z7569 u30 30),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z594,(R (R Z5117 u14 14) u78 78),Z594,Z594⟩,⟨Z1546,Z6935,Z1546,Z1546⟩,⟨(R u45 Z2301 45),(R Z7761 u58 58),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3467⟩,⟨⟨Z994,(R Z5397 u84 84),Z994,Z994⟩,⟨Z1744,(R Z7285 u58 58),Z1744,Z1744⟩,(R u113 Z2512 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1064 u23 23),Z5618,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1833,(R (R Z7314 u16 16) u80 80),Z1833,Z1833⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z231 65),Z4692,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1194 87),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2022,(R (R (R Z7395 u16 16) u58 58) u80 80),Z2022,Z2022⟩,(R u87 Z2832 87)⟩,⟨⟨(R Z404 u80 80),Z4959,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u91 Z1387 91),(R (R Z6715 u16 16) u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2206,(R Z7641 u58 58),Z2206,Z2206⟩,(R Z3232 u64 64)⟩,⟨⟨Z724,(R (R Z5157 u14 14) u78 78),Z724,Z724⟩,⟨(R u91 Z1605 91),Z6997,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨Z2329,(R Z7826 u64 64),Z2329,Z2329⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,Z5763,Z1105,Z1105⟩,⟨Z1875,(R (R Z7335 u16 16) u80 80),Z1875,Z1875⟩,(R u113 Z2616 113)⟩,⟨⟨Z292,(R (R Z4761 u14 14) u78 78),Z292,Z292⟩,⟨(R u56 Z1221 56),Z6334,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2053,Z7430,Z2053,Z2053⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z495,(R (R Z5062 u14 14) u78 78),Z495,Z495⟩,⟨Z1413,(R Z6792 u64 64),Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R Z7677 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5214,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1647 u30 30) u64 64),Z7108,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u109 (R u107 Z2419 107) 109),Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4130 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,(R Z5994 u30 30),Z1134,Z1134⟩,⟨(R u109 Z1924 109),(R (R Z7357 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2712 113)⟩,⟨⟨Z333,Z4837,Z333,Z333⟩,⟨(R u91 Z1293 91),Z6494,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2077,(R Z7478 u64 64),Z2077,Z2077⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1493,(R (R Z6917 u16 16) u80 80),Z1493,Z1493⟩,⟨(R u43 Z2249 43),(R Z7734 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3412⟩,⟨⟨Z934,(R Z5366 u84 84),Z934,Z934⟩,⟨Z1673,Z7227,Z1673,Z1673⟩,(R u49 Z2490 49),Z3708⟩⟩,⟨⟨⟨Z180,(R (R Z4166 u14 14) u78 78),Z180,Z180⟩,⟨(R u87 Z1177 87),Z6202,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1983,(R (R Z7374 u16 16) u80 80),Z1983,Z1983⟩,Z2770⟩,⟨⟨Z363,(R (R Z4910 u14 14) u78 78),Z363,Z363⟩,⟨Z1342,(R Z6586 u30 30),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7588 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨Z607,(R (R Z5121 u14 14) u78 78),Z607,Z607⟩,⟨(R (R Z1568 u78 78) u126 126),(R Z6945 u64 64),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u45 Z2309 45),(R Z7767 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3495⟩,⟨⟨Z998,(R Z5411 u84 84),Z998,Z998⟩,⟨Z1756,(R (R Z7293 u16 16) u80 80),Z1756,Z1756⟩,(R u113 Z2516 113),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1071 87),Z5637,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1850,(R (R (R Z7318 u16 16) u58 58) u80 80),Z1850,Z1850⟩,(R u113 Z2557 113)⟩,⟨⟨(R u65 Z239 65),Z4743,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1198 87),(R (R Z6282 u16 16) u80 80),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2035,Z7401,Z2035,Z2035⟩,(R u56 Z2843 56)⟩,⟨⟨(R u65 Z437 65),Z5012,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1391 91),(R (R Z6769 u16 16) u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2214 43),Z7647,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3238⟩,⟨⟨(R Z749 u16 16),(R (R Z5164 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R Z7008 u30 30) u64 64),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2334 45),(R Z7839 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3978 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5778,Z1114,Z1114⟩,⟨Z1880,(R (R Z7339 u16 16) u80 80),Z1880,Z1880⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨(R Z297 u78 78),Z4777,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1235 87),(R Z6348 u64 64),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2057 56),(R Z7442 u58 58),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z506 u78 78),(R (R Z5066 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1429 60),(R Z6820 u30 30),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2237 107),(R Z7683 u58 58),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z904,Z5278,Z904,Z904⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7177 u16 16) u80 80),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R Z2456 u64 64),Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4146 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1138,Z6102,Z1138,Z1138⟩,⟨Z1943,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1943,Z1943⟩,(R u113 Z2719 113)⟩,⟨⟨(R u87 Z340 87),Z4861,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1309,(R Z6532 u64 64),Z1309,Z1309⟩,⟨Z2084,(R Z7485 u64 64),Z2084,Z2084⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z573,(R (R Z5092 u14 14) u78 78),Z573,Z573⟩,⟨Z1499,(R (R (R Z6923 u16 16) u30 30) u80 80),Z1499,Z1499⟩,⟨(R u107 Z2269 107),(R (R Z7739 u30 30) u58 58),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3436⟩,⟨⟨(R Z959 u23 23),(R Z5381 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1677 u80 80),Z7244,(R Z1677 u80 80),(R Z1677 u80 80)⟩,(R u49 Z2499 49),Z3716⟩⟩,⟨⟨⟨Z189,(R (R Z4172 u14 14) u78 78),Z189,Z189⟩,⟨(R u87 Z1181 87),Z6222,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1988,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1988,Z1988⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z377 u16 16),(R (R Z4914 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1346,Z6618,Z1346,Z1346⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7601 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z614 u80 80),(R (R Z5139 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1572,Z6967,Z1572,Z1572⟩,⟨(R u109 Z2314 109),(R Z7773 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3501⟩,⟨⟨Z1002,Z5456,Z1002,Z1002⟩,⟨Z1774,(R (R Z7297 u16 16) u80 80),Z1774,Z1774⟩,(R u113 Z2520 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1083 87),Z5711,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1862,(R (R (R Z7323 u16 16) u30 30) u80 80),Z1862,Z1862⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z268 u14 14),(R (R Z4751 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1213,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1213,Z1213⟩,⟨Z2044,(R Z7414 u30 30),Z2044,Z2044⟩,(R u56 Z2850 56)⟩,⟨⟨Z459,Z5028,Z459,Z459⟩,⟨(R u91 Z1395 91),(R (R Z6774 u16 16) u80 80),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2222 43),(R Z7654 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3246⟩,⟨⟨(R Z775 u80 80),(R (R Z5171 u14 14) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u87 Z1613 87),(R (R Z7036 u58 58) u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2357 109),(R Z7850 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,Z5797,Z1126,Z1126⟩,⟨Z1885,(R (R Z7343 u16 16) u80 80),Z1885,Z1885⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z309,(R Z4791 u84 84),Z309,Z309⟩,⟨(R Z1275 u27 27),Z6382,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u56 Z2061 56),Z7449,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2992⟩,⟨⟨Z512,(R (R (R Z5073 u14 14) u78 78) u84 84),Z512,Z512⟩,⟨(R u60 Z1433 60),Z6843,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2241 107),(R Z7695 u58 58),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3326⟩,⟨⟨Z908,(R Z5342 u84 84),Z908,Z908⟩,⟨Z1656,(R (R Z7184 u16 16) u80 80),Z1656,Z1656⟩,(R (R Z2460 u16 16) u64 64),Z3674⟩⟩,⟨⟨⟨Z158,(R (R Z4151 u14 14) u78 78),Z158,Z158⟩,⟨Z1142,(R Z6134 u30 30),Z1142,Z1142⟩,⟨Z1964,(R (R (R Z7366 u16 16) u30 30) u80 80),Z1964,Z1964⟩,Z2731⟩,⟨⟨(R u87 Z346 87),Z4876,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1330 u30 30) u58 58),Z6553,(R (R Z1330 u30 30) u58 58),(R (R Z1330 u30 30) u58 58)⟩,⟨Z2093,Z7526,Z2093,Z2093⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z588 u16 16),(R (R Z5096 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1514,(R (R (R Z6930 u16 16) u58 58) u80 80),Z1514,Z1514⟩,⟨(R u107 Z2275 107),Z7754,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3462⟩,⟨⟨Z990,(R Z5385 u84 84),Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7255 u58 58),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2508 113),Z3733⟩⟩,⟨⟨⟨(R Z193 u84 84),Z4566,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u87 Z1185 87),(R (R Z6238 u16 16) u80 80),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1992,(R (R (R Z7387 u16 16) u64 64) u80 80),Z1992,Z1992⟩,Z2787⟩,⟨⟨Z386,Z4922,Z386,Z386⟩,⟨Z1350,Z6677,Z1350,Z1350⟩,⟨(R Z2178 u58 58),Z7613,(R Z2178 u58 58),(R Z2178 u58 58)⟩,(R u109 Z3151 109)⟩,⟨⟨Z618,(R (R Z5143 u14 14) u78 78),Z618,Z618⟩,⟨Z1588,Z6972,Z1588,Z1588⟩,⟨(R u109 Z2321 109),(R Z7783 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3517⟩,⟨⟨Z1006,Z5488,Z1006,Z1006⟩,⟨Z1781,(R (R Z7302 u16 16) u80 80),Z1781,Z1781⟩,(R u49 Z2526 49),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1015,Z5611,Z1015,Z1015⟩,⟨(R u107 Z1818 107),(R (R Z7310 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z225 65),Z4620,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1191 87),(R (R Z6250 u16 16) u80 80),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2018,(R (R Z7392 u16 16) u80 80),Z2018,Z2018⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z400 u80 80),(R Z4946 u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1357,(R Z6702 u58 58),Z1357,Z1357⟩,⟨Z2203,(R (R Z7632 u58 58) u64 64),Z2203,Z2203⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R Z5151 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1602,Z6988,Z1602,Z1602⟩,⟨(R u109 Z2326 109),(R (R Z7793 u30 30) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1099,Z5754,Z1099,Z1099⟩,⟨Z1870,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1870,Z1870⟩,(R u113 Z2612 113)⟩,⟨⟨Z285,(R (R Z4758 u14 14) u78 78),Z285,Z285⟩,⟨Z1218,(R Z6314 u30 30),Z1218,Z1218⟩,⟨Z2050,Z7424,Z2050,Z2050⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R Z482 u14 14),(R (R (R Z5057 u14 14) u78 78) u84 84),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u91 Z1410 91),Z6781,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2229 107),Z7663,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5182 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1618 87),(R (R Z7062 u16 16) u80 80),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u45 (R u43 Z2394 43) 45),Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4125 u14 14) u78 78) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,Z5957,Z1131,Z1131⟩,⟨Z1890,(R (R (R Z7353 u16 16) u30 30) u80 80),Z1890,Z1890⟩,(R u49 Z2688 49)⟩,⟨⟨Z330,Z4805,Z330,Z330⟩,⟨(R u91 Z1284 91),(R Z6458 u30 30),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u56 Z2068 56),(R (R Z7460 u30 30) u64 64),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5080 u14 14) u78 78) u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6877 u64 64),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2246 43),(R Z7729 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3392⟩,⟨⟨(R Z931 u84 84),(R Z5351 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1666,(R Z7200 u58 58),Z1666,Z1666⟩,(R Z2484 u80 80),Z3684⟩⟩,⟨⟨⟨Z174,(R (R Z4162 u14 14) u78 78),Z174,Z174⟩,⟨Z1147,Z6178,Z1147,Z1147⟩,⟨Z1975,(R (R Z7371 u16 16) u80 80),Z1975,Z1975⟩,(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨Z357,(R (R (R Z4905 u14 14) u78 78) u84 84),Z357,Z357⟩,⟨Z1339,(R Z6570 u30 30),Z1339,Z1339⟩,⟨(R Z2101 u120 120),Z7574,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩,⟨⟨Z599,(R (R Z5118 u14 14) u78 78),Z599,Z599⟩,⟨Z1547,(R Z6937 u30 30),Z1547,Z1547⟩,⟨(R u45 Z2306 45),(R Z7762 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3488⟩,⟨⟨Z995,(R Z5398 u84 84),Z995,Z995⟩,⟨Z1745,(R Z7288 u58 58),Z1745,Z1745⟩,(R u113 Z2513 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1065 u23 23),Z5624,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1837,(R (R Z7315 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4733 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1195 87),(R (R Z6262 u16 16) u80 80),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2028,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2028,Z2028⟩,(R u87 Z2833 87)⟩,⟨⟨(R Z405 u80 80),Z4960,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u91 Z1388 91),(R (R Z6732 u16 16) u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2210 43),(R Z7642 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5158 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1606 87),(R Z6999 u58 58),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2330 45),Z7833,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,Z5768,Z1107,Z1107⟩,⟨Z1876,(R (R Z7336 u16 16) u80 80),Z1876,Z1876⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z4762 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1222 u23 23),Z6338,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2054,(R Z7432 u58 58),Z2054,Z2054⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z500,(R (R Z5063 u14 14) u78 78),Z500,Z500⟩,⟨Z1425,Z6794,Z1425,Z1425⟩,⟨(R u107 Z2234 107),Z7678,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5215,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7135 u58 58),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u109 (R u107 Z2420 107) 109),Z3652⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4132 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1135,(R Z6022 u58 58),Z1135,Z1135⟩,⟨(R u109 Z1925 109),(R (R Z7358 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u87 Z334 87),Z4850,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 Z1296 91),(R Z6498 u30 30),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2079,Z7479,Z2079,Z2079⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R (R Z5087 u14 14) u78 78) u84 84),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1494,(R (R Z6919 u16 16) u80 80),Z1494,Z1494⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7735 u30 30),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3418⟩,⟨⟨Z936,(R Z5368 u84 84),Z936,Z936⟩,⟨(R Z1674 u80 80),Z7228,(R Z1674 u80 80),(R Z1674 u80 80)⟩,(R u49 Z2491 49),Z3710⟩⟩,⟨⟨⟨Z182,(R (R Z4167 u14 14) u78 78),Z182,Z182⟩,⟨(R u87 Z1178 87),Z6206,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1984,(R (R (R Z7375 u16 16) u58 58) u80 80),Z1984,Z1984⟩,Z2779⟩,⟨⟨Z365,(R (R Z4911 u14 14) u78 78),Z365,Z365⟩,⟨Z1343,(R Z6590 u30 30),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7592,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z611,(R (R Z5122 u14 14) u78 78),Z611,Z611⟩,⟨(R (R Z1569 u78 78) u126 126),Z6959,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u45 Z2310 45),(R (R Z7768 u58 58) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3496⟩,⟨⟨Z999,Z5435,Z999,Z999⟩,⟨Z1768,(R (R Z7294 u16 16) u80 80),Z1768,Z1768⟩,(R u113 Z2517 113),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1072 87),Z5642,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1853,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1853,Z1853⟩,(R u113 Z2558 113)⟩,⟨⟨Z244,Z4744,Z244,Z244⟩,⟨(R u87 Z1199 87),(R (R (R Z6286 u16 16) u58 58) u80 80),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2038,Z7406,Z2038,Z2038⟩,(R u56 Z2844 56)⟩,⟨⟨(R u65 Z440 65),Z5013,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1392 91),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u43 Z2216 43),Z7648,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3239⟩,⟨⟨Z750,(R (R Z5165 u14 14) u78 78),Z750,Z750⟩,⟨(R u91 Z1610 91),(R Z7026 u64 64),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7842 u58 58) u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3980 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,Z5789,Z1122,Z1122⟩,⟨Z1882,(R (R Z7340 u16 16) u80 80),Z1882,Z1882⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R Z298 u78 78),Z4779,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1241,Z6362,Z1241,Z1241⟩,⟨Z2058,(R Z7443 u64 64),Z2058,Z2058⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z508 u78 78),(R (R Z5067 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1430,Z6824,Z1430,Z1430⟩,⟨(R u107 Z2238 107),(R Z7684 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3322⟩,⟨⟨Z905,Z5280,Z905,Z905⟩,⟨Z1652,(R (R Z7178 u16 16) u80 80),Z1652,Z1652⟩,(R Z2457 u16 16),Z3658⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4148 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R (R Z6106 u16 16) u80 80),Z1139,Z1139⟩,⟨Z1949,(R (R (R Z7362 u16 16) u30 30) u80 80),Z1949,Z1949⟩,(R u113 Z2720 113)⟩,⟨⟨(R u87 Z342 87),Z4863,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1310,(R Z6534 u30 30),Z1310,Z1310⟩,⟨Z2086,(R (R Z7488 u58 58) u64 64),Z2086,Z2086⟩,(R u107 Z3042 107)⟩,⟨⟨Z579,(R (R Z5093 u14 14) u78 78),Z579,Z579⟩,⟨Z1500,(R (R Z6924 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u107 Z2270 107),(R (R Z7740 u30 30) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3437⟩,⟨⟨(R Z960 u27 27),(R Z5382 u84 84),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7246 u58 58),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2505 49),Z3718⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4186 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u87 Z1182 87),(R Z6226 u58 58),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1989,(R (R Z7383 u16 16) u80 80),Z1989,Z1989⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R Z378 u16 16),(R (R Z4915 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1347,(R Z6622 u58 58),Z1347,Z1347⟩,⟨Z2155,(R (R Z7603 u30 30) u58 58),Z2155,Z2155⟩,(R u109 Z3145 109)⟩,⟨⟨Z615,(R (R Z5140 u14 14) u78 78),Z615,Z615⟩,⟨Z1575,(R Z6969 u58 58),Z1575,Z1575⟩,⟨(R u109 Z2315 109),(R (R Z7775 u30 30) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3510⟩,⟨⟨Z1003,Z5475,Z1003,Z1003⟩,⟨Z1775,(R (R (R Z7298 u16 16) u30 30) u80 80),Z1775,Z1775⟩,(R u113 Z2521 113),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z5716,Z1093,Z1093⟩,⟨Z1863,(R (R Z7324 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2602 113)⟩,⟨⟨Z270,(R (R (R Z4752 u14 14) u78 78) u84 84),Z270,Z270⟩,⟨(R u56 Z1214 56),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2046,Z7419,Z2046,Z2046⟩,(R u56 Z2852 56)⟩,⟨⟨Z463,Z5030,Z463,Z463⟩,⟨(R u91 Z1401 91),(R (R Z6775 u16 16) u80 80),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u43 Z2223 43),(R Z7655 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3252⟩,⟨⟨Z776,(R (R Z5172 u14 14) u78 78),Z776,Z776⟩,⟨Z1614,(R (R Z7056 u16 16) u80 80),Z1614,Z1614⟩,⟨(R u109 Z2360 109),(R (R Z7851 u58 58) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4050 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z5801,Z1127,Z1127⟩,⟨Z1886,(R (R (R Z7344 u16 16) u30 30) u80 80),Z1886,Z1886⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨Z315,(R Z4792 u84 84),Z315,Z315⟩,⟨(R Z1278 u27 27),Z6386,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u56 Z2063 56),(R Z7451 u58 58),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1440 91),(R Z6847 u64 64),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2242,(R Z7696 u64 64),Z2242,Z2242⟩,Z3337⟩,⟨⟨Z926,(R Z5343 u84 84),Z926,Z926⟩,⟨Z1658,(R (R (R Z7186 u16 16) u58 58) u80 80),Z1658,Z1658⟩,Z2475,Z3677⟩⟩,⟨⟨⟨Z159,(R (R Z4152 u14 14) u78 78),Z159,Z159⟩,⟨Z1143,Z6158,Z1143,Z1143⟩,⟨Z1965,(R (R (R Z7367 u16 16) u30 30) u80 80),Z1965,Z1965⟩,Z2734⟩,⟨⟨Z348,Z4878,Z348,Z348⟩,⟨Z1334,Z6554,Z1334,Z1334⟩,⟨(R Z2096 u120 120),(R Z7563 u64 64),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨Z589,(R (R Z5097 u14 14) u78 78),Z589,Z589⟩,⟨Z1515,(R (R (R Z6931 u16 16) u64 64) u80 80),Z1515,Z1515⟩,⟨(R u107 Z2277 107),Z7755,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3463⟩,⟨⟨Z991,(R Z5389 u84 84),Z991,Z991⟩,⟨Z1731,(R Z7256 u64 64),Z1731,Z1731⟩,(R u113 Z2509 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4568,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1186 87),(R (R Z6242 u16 16) u80 80),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1993,(R (R Z7388 u16 16) u80 80),Z1993,Z1993⟩,(R u56 Z2790 56)⟩,⟨⟨Z391,Z4924,Z391,Z391⟩,⟨Z1351,Z6678,Z1351,Z1351⟩,⟨Z2197,(R Z7622 u64 64),Z2197,Z2197⟩,(R Z3153 u126 126)⟩,⟨⟨(R u45 Z634 45),(R (R Z5147 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z6973 u30 30),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2322 109),(R Z7784 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3519⟩,⟨⟨Z1007,Z5599,Z1007,Z1007⟩,⟨Z1782,(R (R Z7303 u16 16) u80 80),Z1782,Z1782⟩,(R u49 Z2528 49),Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26015 ok26015)
