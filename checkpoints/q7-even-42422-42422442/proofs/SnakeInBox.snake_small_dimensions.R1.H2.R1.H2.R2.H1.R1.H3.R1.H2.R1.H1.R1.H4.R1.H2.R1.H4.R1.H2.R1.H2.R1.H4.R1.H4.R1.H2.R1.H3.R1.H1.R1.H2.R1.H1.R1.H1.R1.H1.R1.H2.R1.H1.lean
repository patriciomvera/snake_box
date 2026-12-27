import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s14954 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 1044949469739221004) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 59926403915789) (lf 9003002017000365523092) (lf 3547567)) (node (node (lf 9887652990688889487364) (lf 17181425726) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 135802505322663) (lf 1585320401323098192) (lf 116557896908816)) (node (node (lf 12282175639) (lf 8560172056890246201400) (lf 12282175639) (lf 12282175639)) (lf 105015911309471) (lf 16846250155) (lf 109963645616186)) (node (lf 1384489) (lf 7315480645) (lf 1007723) (lf 130851011411976))) (node (node (node (lf 13221798021) (lf 8560226076996030562318) (lf 13221798021) (lf 13221798021)) (lf 2886000655) (lf 6510288981) (lf 3473751)) (node (node (lf 927828394254614662) (lf 6789167521225479897124) (lf 927828394254614662) (lf 927828394254614662)) (lf 101717107875993) (lf 1876069) (lf 92369177608216)) (node (node (lf 972861642219094152) (lf 1153052362060709992) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557171377) (lf 131957436268774) (lf 116562057658446)) (node (lf 57727112224777) (lf 8781650092566125297806) (lf 3162371) (lf 8707691939896383438856))) (node (node (node (lf 40133852274697) (lf 17181212708) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446929) (lf 761931) (lf 3285391)) (node (node (lf 96766755192968) (lf 1153049058962374692) (lf 96766755192968) (lf 96766755192968)) (lf 7010609527555859234970) (lf 7449944167) (lf 102265185058846)) (node (lf 120958896783508) (lf 1630279) (lf 132507192107185) (lf 8855446071655795523656)) (node (lf 8560118009301034123428) (lf 7583965201) (lf 3277077) (lf 11811553292))) (node (node (node (lf 110512261177481) (lf 107763951239216) (lf 110512261177481) (lf 110512261177481)) (lf 102266796662930) (lf 1728667) (lf 3383707)) (node (node (lf 10268876947) (lf 8781587021274110623786) (lf 10268876947) (lf 10268876947)) (lf 4362592311) (lf 108807456308923179341512744) (lf 105564391079976)) (node (lf 10773348923201055662084) (lf 99135754527527676485861384) (lf 16846332147) (lf 1044957720908464176)) (node (lf 26941055131661) (lf 1080987069898670280) (lf 3162407) (lf 1071946878649925644)))) (node (node (node (node (lf 1204359) (lf 1071984262045827084) (lf 1204359) (lf 1204359)) (lf 130304007577771) (lf 1540279456575832086) (lf 3408201)) (node (node (lf 5301739535) (lf 129757942218856) (lf 5301739535) (lf 5301739535)) (lf 1515577) (lf 1013431976714764496) (lf 100065222246416)) (node (node (lf 12282159239) (lf 8707908142365311565886) (lf 12282159239) (lf 12282159239)) (lf 1581121) (lf 131957302051044) (lf 131953878499386)) (node (lf 57727112241189) (lf 7315431437) (lf 138004951548090) (lf 6789140484234552836104))) (node (node (node (lf 4764803079) (lf 8781695092272004923406) (lf 4764803079) (lf 4764803079)) (lf 7449436175) (lf 6510288969) (lf 3408225)) (node (node (lf 26939175854089) (lf 6789194542823244169252) (lf 26939175854089) (lf 26939175854089)) (lf 105565532897432) (lf 7315693637) (lf 131951596797976)) (node (lf 1269787) (lf 869299194305118384) (lf 1974385) (lf 123159530176596)) (node (lf 57728185999369) (lf 5436465225) (lf 3350935) (lf 1153049057083326472))) (node (node (node (lf 84122371432583) (lf 129753513033766) (lf 84122371432583) (lf 84122371432583)) (lf 106114751766673) (lf 1007699) (lf 3539313)) (node (node (lf 114361021636744) (lf 6789194543922755797030) (lf 114361021636744) (lf 114361021636744)) (lf 9224218816401005428890) (lf 16040927463) (lf 131951999451166)) (node (lf 1288063580369010710) (lf 13893181639) (lf 132507191877809) (lf 1004399483054063624)) (node (lf 8560118009301034107016) (lf 62128917192721) (lf 3490073) (lf 13959299084))) (node (node (node (lf 7379454317793297612932) (lf 130853695766576) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 34638441930791) (lf 1810525) (lf 3506559)) (node (node (lf 117108257235077) (lf 8560118009296671146032) (lf 117108257235077) (lf 117108257235077)) (lf 4362592287) (lf 1080992019110461640) (lf 131952670539816)) (node (lf 125355869667493) (lf 114912455598217) (lf 7852679253) (lf 9126903816)) (node (lf 59926403964965) (lf 696403) (lf 3424567) (lf 846770192460890124)))) (node (node (node (node (lf 1409359877) (lf 114358739402766) (lf 1409359877) (lf 1409359877)) (lf 846773498580123812) (lf 1777815) (lf 3408207)) (node (node (lf 113809185431687) (lf 134156257230956) (lf 113809185431687) (lf 113809185431687)) (lf 3825655849) (lf 1594336947366314084) (lf 8855337954478412857360)) (node (node (lf 10330573028832560988180) (lf 1153035866970128452) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1441187619047702576) (lf 131957302001836) (lf 116561118134336)) (node (lf 31338833174537) (lf 12322920481182758551622) (lf 25636487230) (lf 6494001586253917896712))) (node (node (node (lf 10134610055) (lf 91270471270436) (lf 10134610055) (lf 10134610055)) (lf 3288702993) (lf 5973286937) (lf 3514795)) (node (node (lf 44533509398541) (lf 8560118002699601379364) (lf 44533509398541) (lf 44533509398541)) (lf 34638710399027) (lf 15638241445) (lf 109961363914776)) (node (lf 1269899) (lf 1613893) (lf 62129856913457) (lf 1966192)) (node (lf 97318121824393) (lf 53331750412361) (lf 3227913) (lf 936826793187459084))) (node (node (node (lf 110512261111943) (lf 107763548586026) (lf 110512261111943) (lf 110512261111943)) (lf 132504104607913) (lf 12765696388744587329562) (lf 3424633)) (node (node (lf 12013707411) (lf 6789194546121779052586) (lf 12013707411) (lf 12013707411)) (lf 173726931304492) (lf 16040911015) (lf 7600923336363444011038)) (node (lf 105014031999119) (lf 1035941177416278150) (lf 141303419347153) (lf 15839420524)) (node (lf 102266125508746) (lf 114912858284177) (lf 3473695) (lf 16375513100))) (node (node (node (lf 11476787339) (lf 127555697705016) (lf 11476787339) (lf 11476787339)) (lf 101717107957911) (lf 15101305045) (lf 86871082516496)) (node (node (lf 2080579607) (lf 1153025970023153712) (lf 2080579607) (lf 2080579607)) (lf 4228341791) (lf 1080992019110232232) (lf 102266124582956)) (node (lf 3691323431) (lf 8560262138234951729288) (lf 16443654356) (lf 91268592222216)) (node (lf 33538393350181) (lf 1728659) (lf 3244349) (lf 1071950177184858124)))) (node (node (node (node (lf 11074084997) (lf 8781388847497343172622) (lf 11074084997) (lf 11074084997)) (lf 1062952877965025444) (lf 1630359) (lf 3391829)) (node (node (lf 711647915559436422) (lf 6494001601647080685604) (lf 711647915559436422) (lf 711647915559436422)) (lf 3825541145) (lf 1925351) (lf 8855446040869469945872)) (node (node (lf 101715094462613) (lf 1153051260938453072) (lf 101715094462613) (lf 101715094462613)) (lf 106115691421873) (lf 925807) (lf 116561655005256)) (node (lf 26940786647049) (lf 114912858267791) (lf 17248944320) (lf 6789194527430081380360))) (node (node (node (lf 13356032135) (lf 103365099356196) (lf 13356032135) (lf 13356032135)) (lf 7583703057) (lf 14564368537) (lf 3178857)) (node (node (lf 97316511015049) (lf 8707709969688055742500) (lf 97316511015049) (lf 97316511015049)) (lf 94905178124558541550600218) (lf 16443547845) (lf 92369580261406)) (node (lf 12550660251) (lf 125907571875973) (lf 62129454063665) (lf 113262180548666)) (node (lf 128104984289445) (lf 7583965257) (lf 3326221) (lf 9932275724))) (node (node (node (lf 92919001325701) (lf 97868346441776) (lf 92919001325701) (lf 92919001325701)) (lf 1080969475564863656) (lf 2056413) (lf 3187075)) (node (node (lf 46730922074131) (lf 8707691958588081111082) (lf 46730922074131) (lf 46730922074131)) (lf 12953559213) (lf 7584161895) (lf 131951999451166)) (node (lf 999903581552427150) (lf 57729259970569) (lf 141303419314353) (lf 1044957720103157796)) (node (lf 128655344099466) (lf 132506252353737) (lf 3227941) (lf 828752495148040204))) (node (node (node (lf 909820593553129611) (lf 114361826410556) (lf 909820593553129611) (lf 909820593553129611)) (lf 101717107859607) (lf 1827023) (lf 102264245534736)) (node (node (lf 3691241495) (lf 1153051258790969392) (lf 3691241495) (lf 3691241495)) (lf 516127) (lf 15906726059) (lf 105565330604086)) (node (lf 100066833784966) (lf 647243) (lf 7852597305) (lf 104462731952136)) (node (lf 59927477755949) (lf 119311307415701) (lf 3375425) (lf 1044936275599491084))))) (node (node (node (node (node (lf 1106053) (lf 1062963868517138444) (lf 1106053) (lf 1106053)) (lf 59927477723149) (lf 729159) (lf 3195205)) (node (node (lf 1171471) (lf 17181474884) (lf 1171471) (lf 1171471)) (lf 7010591510958326464662) (lf 193520556802136) (lf 123154966773776)) (node (node (lf 10671546515) (lf 8707908139066776682552) (lf 10671546515) (lf 10671546515)) (lf 864796144299327646) (lf 15772246187) (lf 113262180548666)) (node (lf 26940786663461) (lf 7315529797) (lf 1007675) (lf 17180983304))) (node (node (node (lf 882795696851320965) (lf 8707800029585975410702) (lf 882795696851320965) (lf 882795696851320965)) (lf 7449436199) (lf 5973385289) (lf 3391835)) (node (node (lf 1187857) (lf 6936741473815424745508) (lf 1187857) (lf 1187857)) (lf 106115288604825) (lf 7315726437) (lf 100065759117336)) (node (node (lf 972878684850667668) (lf 1153052362329145452) (lf 972878684850667668) (lf 972878684850667668)) (lf 141300197728441) (lf 1080995317913796814) (lf 123159127523406)) (node (lf 31339370061833) (lf 8781650092566125265038) (lf 3195139) (lf 1153022668803866632))) (node (node (node (lf 40134926016521) (lf 96768163708966) (lf 40134926016521) (lf 40134926016521)) (lf 106114751766697) (lf 1007709) (lf 3375473)) (node (node (lf 114358941237384) (lf 8781713118765142343716) (lf 114358941237384) (lf 114358941237384)) (lf 9224227824150620029098) (lf 7047274567) (lf 105563719991326)) (node (lf 14765490330) (lf 5302198343) (lf 132507192074449) (lf 8855446074954330406990)) (node (lf 8560081976655523119240) (lf 62128917192777) (lf 3293461) (lf 12616957964))) (node (node (node (lf 110512261243017) (lf 114361021104176) (lf 110512261243017) (lf 110512261243017)) (lf 133053122240658) (lf 1663131) (lf 3408255)) (node (node (lf 14295408787) (lf 8707908131370195288106) (lf 14295408787) (lf 14295408787)) (lf 4362592311) (lf 128108608430249) (lf 109962437656616)) (node (lf 95119098552453) (lf 114912455614661) (lf 16577880243) (lf 140750642372676)) (node (lf 59926672416811) (lf 1080978823360086160) (lf 3260711) (lf 140748494503948)))) (node (node (node (node (lf 1204363) (lf 140753326931980) (lf 1204363) (lf 1204363)) (lf 130303739125925) (lf 1777875) (lf 3424585)) (node (node (lf 5301854223) (lf 130857453863016) (lf 5301854223) (lf 5301854223)) (lf 35737953558553) (lf 1153045214564942040) (lf 102264245534736)) (node (node (lf 6715326495144419672198) (lf 1153049060707205182) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738222010417) (lf 1080994218402152620) (lf 1523770)) (node (lf 31339370061863) (lf 12249124504285802479684) (lf 25636585582) (lf 8560027915313891016712))) (node (node (node (lf 9597689991) (lf 93468420816916) (lf 9597689991) (lf 9597689991)) (lf 7449403407) (lf 794713) (lf 3440993)) (node (node (lf 44531361898505) (lf 6936768495413189017636) (lf 44531361898505) (lf 44531361898505)) (lf 101717040758936) (lf 15906709733) (lf 1245208)) (node (lf 3959676955) (lf 1153027620231151800) (lf 62129856946281) (lf 131955623329876)) (node (lf 97318121824421) (lf 6510223439) (lf 3547567) (lf 9529573388))) (node (node (node (lf 92918464454791) (lf 17181229094) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607917) (lf 1007691) (lf 3309941)) (node (node (lf 3422724115) (lf 8560081975002093977638) (lf 3422724115) (lf 3422724115)) (lf 1548349) (lf 16577798375) (lf 1294366)) (node (lf 1288063580369010702) (lf 15503794375) (lf 141303419347177) (lf 1044957718224109576)) (node (lf 1400875) (lf 101553901350691461298454544) (lf 3522841) (lf 15570108428))) (node (node (node (lf 1006739467) (lf 134152230699056) (lf 1006739467) (lf 1006739467)) (lf 11437260579666835947542) (lf 6510321749) (lf 83572547584016)) (node (node (lf 14295408773) (lf 8707691961886615994416) (lf 14295408773) (lf 14295408773)) (lf 34638576148511) (lf 1080992019110461608) (lf 1376296)) (node (lf 1026915284316102788) (lf 128107132035209) (lf 7852564565) (lf 78074452492296)) (node (lf 33538124898317) (lf 942163) (lf 3506487) (lf 936842186350477324)))) (node (node (node (node (lf 2483101701) (lf 17181032462) (lf 2483101701) (lf 2483101701)) (lf 1062946280693907620) (lf 1728663) (lf 3440975)) (node (node (lf 113810124972175) (lf 17181802604) (lf 113810124972175) (lf 113810124972175)) (lf 3825655833) (lf 1892581) (lf 109960827043856)) (node (node (lf 84628054252196339615170568) (lf 8707908145663846449220) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1441187619047669808) (lf 1957999) (lf 123158187999296)) (node (lf 57728185999399) (lf 12322785372643846045710) (lf 210014909087806) (lf 6789149491433807593480))) (node (node (node (lf 11208351879) (lf 93469494558756) (lf 11208351879) (lf 11208351879)) (lf 7583703081) (lf 729113) (lf 3539297)) (node (node (lf 44533509398537) (lf 8707691955289546227748) (lf 44533509398537) (lf 44533509398537)) (lf 34638710399019) (lf 16443613413) (lf 8265096191712208519192)) (node (lf 1532059) (lf 5704851525) (lf 62129856716849) (lf 7822257256844736544822)) (node (lf 128104984289447) (lf 62128917192783) (lf 3293449) (lf 1044913185854963724))) (node (node (node (lf 84122371432581) (lf 129753781469226) (lf 84122371432581) (lf 84122371432581)) (lf 132503030800529) (lf 1827037) (lf 3449251)) (node (node (lf 12013723795) (lf 6936768498711723900970) (lf 12013723795) (lf 12013723795)) (lf 106115557187757) (lf 16577781927) (lf 105563719991326)) (node (lf 999886538786652302) (lf 1646665) (lf 141303419347121) (lf 2097375)) (node (lf 128655344107691) (lf 132506252353743) (lf 3490079) (lf 2097164))) (node (node (node (lf 13624270987) (lf 129754720993336) (lf 13624270987) (lf 13624270987)) (lf 135802102669491) (lf 1843421) (lf 7379454313390888255504)) (node (node (lf 3691192343) (lf 1153035865627951152) (lf 3691192343) (lf 3691192343)) (lf 4228309023) (lf 1080992018976014504) (lf 1409068)) (node (lf 6912663591) (lf 8560262142083443769480) (lf 16443539668) (lf 93467615510536)) (node (lf 26941055082509) (lf 1744981) (lf 3277117) (lf 828759092217905164)))) (node (node (node (node (lf 13221568645) (lf 1153011674090078222) (lf 13221568645) (lf 13221568645)) (lf 7449485351) (lf 2023575) (lf 3473749)) (node (node (lf 927820697673220230) (lf 8560036937906308562980) (lf 927820697673220230) (lf 927820697673220230)) (lf 11511056563710617518104) (lf 1990887) (lf 86871619387416)) (node (node (lf 101715094446217) (lf 1153052360450097232) (lf 101715094446217) (lf 101715094446217)) (lf 141300197744829) (lf 7584211023) (lf 123158724870216)) (node (lf 57727649128485) (lf 131405666967695) (lf 17248813248) (lf 8560081958509419560968))) (node (node (node (lf 7305658333200028598407) (lf 114360215797796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605713) (lf 15101272265) (lf 3211625)) (node (node (lf 114908697059465) (lf 1153025969217847332) (lf 114908697059465) (lf 114908697059465)) (lf 105016045559979) (lf 16443547813) (lf 92369580261406)) (node (lf 12684845205) (lf 116561655931012) (lf 13577312605488242360368) (lf 116560715481146)) (node (lf 101716168319113) (lf 5436416017) (lf 3375377) (lf 11006148620))) (node (node (node (lf 110511187370117) (lf 101166881374256) (lf 110511187370117) (lf 110511187370117)) (lf 1080961228892078224) (lf 1810587) (lf 3219847)) (node (node (lf 46730922074117) (lf 8707709972986590625834) (lf 46730922074117) (lf 46730922074117)) (lf 105565801365676) (lf 7584161865) (lf 94569274638376)) (node (lf 1351717) (lf 57729796874249) (lf 141303419117745) (lf 140751649669156)) (node (lf 1417261) (lf 123709085524113) (lf 3260709) (lf 846766893925957644))) (node (node (node (lf 1140957195) (lf 129754989428796) (lf 1140957195) (lf 1140957195)) (lf 135802102669479) (lf 1826975) (lf 105562780467216)) (node (node (lf 10268893331) (lf 1153052358302613552) (lf 10268893331) (lf 10268893331)) (lf 106115691405495) (lf 16846282987) (lf 131953610063926)) (node (lf 126456052383911) (lf 7181262859) (lf 206715971371064) (lf 114358336749576)) (node (lf 59926672416781) (lf 9003002018649834406084) (lf 3440961) (lf 1062950674377408524))))) (node (node (node (node (node (lf 1138821) (lf 1071971067906097164) (lf 1138821) (lf 1138821)) (lf 97318390292645) (lf 729111) (lf 3162439)) (node (node (lf 2080514063) (lf 129756331606096) (lf 2080514063) (lf 2080514063)) (lf 9076653869361651925158) (lf 193520556802128) (lf 131951059927056)) (node (node (lf 10671546503) (lf 1153049060304551992) (lf 10671546503) (lf 10671546503)) (lf 105565935583390) (lf 1941613) (lf 116560715481146)) (node (lf 31338833174565) (lf 5436383245) (lf 16846315707) (lf 6125057697579801018376))) (node (node (node (lf 1006706695) (lf 8781587005880947834894) (lf 1006706695) (lf 1006706695)) (lf 4228210703) (lf 729173) (lf 3318163)) (node (node (lf 9346855575561) (lf 7674611236765148987428) (lf 9346855575561) (lf 9346855575561)) (lf 864792845495894168) (lf 7852597349) (lf 102264782405656)) (node (lf 972878684850667656) (lf 141300197728433) (lf 131957436268750) (lf 131955220676686)) (node (lf 57728186064937) (lf 8781650092016033906830) (lf 3260675) (lf 1153025967338799112))) (node (node (node (lf 79791760605864921497911300) (lf 101166210285606) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390276241) (lf 761883) (lf 3457393)) (node (node (lf 114361021636750) (lf 1153051257985663012) (lf 114361021636750) (lf 114361021636750)) (lf 9224227824150620029082) (lf 7047274535) (lf 109961766567966)) (node (lf 14765490324) (lf 5302181895) (lf 141303419363537) (lf 1004392885984198664)) (node (lf 8560118005452542083208) (lf 53331750363153) (lf 3375385) (lf 12751192076))) (node (node (node (lf 7379382255801213173892) (lf 127555160834096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 133053390676114) (lf 2056347) (lf 3441023)) (node (node (lf 10268876933) (lf 8781713122063677227050) (lf 10268876933) (lf 10268876933)) (lf 4362592287) (lf 128108474212521) (lf 113260972589096)) (node (lf 125905692598437) (lf 119311039013061) (lf 16846315699) (lf 140753059340392)) (node (lf 33538124898341) (lf 1080987069898670224) (lf 3326259) (lf 792726996127137804)))) (node (node (node (node (lf 80273610948740) (lf 96766553096206) (lf 80273610948740) (lf 80273610948740)) (lf 103915728511141) (lf 1777863) (lf 3391821)) (node (node (lf 87420906365067) (lf 17181769832) (lf 87420906365067) (lf 87420906365067)) (lf 4362543159) (lf 1153045214564942032) (lf 7600923328666862616592)) (node (node (lf 1253401) (lf 1153051259730493502) (lf 1253401) (lf 1253401)) (lf 11806208975238779568176) (lf 131957302050988) (lf 109964048269376)) (node (lf 26940786663433) (lf 12249052440094292082700) (lf 25636585534) (lf 8707601867903835865096))) (node (node (node (lf 10134560903) (lf 96766955749396) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 6510288921) (lf 3473761)) (node (node (lf 26939175837705) (lf 8560081973902582349860) (lf 26939175837705) (lf 26939175837705)) (lf 105565532782744) (lf 16443580645) (lf 100065759117336)) (node (lf 1302683) (lf 1153027620231151792) (lf 62129856946257) (lf 1736788)) (node (lf 128104447402149) (lf 7583965263) (lf 3178761) (lf 738668406630367244))) (node (node (node (lf 92919001325703) (lf 96768432144426) (lf 92919001325703) (lf 92919001325703)) (lf 132503030833297) (lf 614427) (lf 3252619)) (node (node (lf 10134659219) (lf 8560118003799113007142) (lf 10134659219) (lf 10134659219)) (lf 1423172670715281452) (lf 15638257863) (lf 6863008537417445982238)) (node (lf 1288063580368977934) (lf 13490512007) (lf 132507057856721) (lf 140751649439752)) (node (lf 3959791659) (lf 123709085573321) (lf 3359007) (lf 15838576652))) (node (node (node (lf 2885787659) (lf 17181311024) (lf 2885787659) (lf 2885787659)) (lf 11437260579666835849238) (lf 794717) (lf 86871082516496)) (node (node (lf 954846693886673028) (lf 1153022671488221232) (lf 954846693886673028) (lf 954846693886673028)) (lf 4228341815) (lf 8855486620552901755048) (lf 102265856147496)) (node (lf 125355601207428) (lf 7969930299079227113608) (lf 1675403390463279188) (lf 8559928836122088685576)) (node (lf 59927477723179) (lf 1745107) (lf 3277113) (lf 1044928579017981964)))) (node (node (node (node (lf 4630585349) (lf 7674584203072756809742) (lf 4630585349) (lf 4630585349)) (lf 1062952877965025450) (lf 1826967) (lf 3457359)) (node (node (lf 113810124955787) (lf 17181818990) (lf 113810124955787) (lf 113810124955787)) (lf 4362543145) (lf 1925349) (lf 8265069165716397735952)) (node (node (lf 10330573028832560988168) (lf 8781695128555888640080) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1441187618913452080) (lf 62129856929871) (lf 1572928)) (node (lf 57727112241161) (lf 12322920481182758551566) (lf 141303419248833) (lf 8560036922513145774088))) (node (node (node (lf 13355835527) (lf 96768029491236) (lf 13355835527) (lf 13355835527)) (lf 4362477585) (lf 15101272277) (lf 3162467)) (node (node (lf 10035389090457605750796) (lf 1153022670682914852) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 33539064487979) (lf 15906676933) (lf 123155503644696)) (node (lf 10671579283) (lf 11953940565910847266820) (lf 62129722695729) (lf 102266795671606)) (node (lf 128104447402121) (lf 53331750412305) (lf 3244301) (lf 1062927584632881164))) (node (node (node (lf 92918464454789) (lf 134151828045866) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607889) (lf 1810643) (lf 3506553)) (node (node (lf 7748434236364146507923) (lf 8707655929791062081578) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953559227) (lf 15503777959) (lf 109961766567966)) (node (lf 999903581552459926) (lf 57729796874311) (lf 132507057660081) (lf 950356289404665892)) (node (lf 128654404575370) (lf 123709085573265) (lf 3522847) (lf 765702099425329164))) (node (node (node (lf 11476885643) (lf 17181376568) (lf 11476885643) (lf 11476885643)) (lf 105015777091735) (lf 1810645) (lf 7600815242275805528080)) (node (node (lf 2080563219) (lf 8707908134668730171440) (lf 2080563219) (lf 2080563219)) (lf 516151) (lf 7315742763) (lf 8855337969871575646252)) (node (lf 10847144912192706764806) (lf 8560262142083443753096) (lf 16577880247) (lf 96766150443016)) (node (lf 59926672416805) (lf 64327135043605) (lf 3326269) (lf 846773490995822604)))) (node (node (node (node (lf 11074183301) (lf 7674611224670521081870) (lf 11074183301) (lf 11074183301)) (lf 7449485327) (lf 9076798002143725928598) (lf 3359063)) (node (node (lf 927828394321764490) (lf 1153012775078117412) (lf 927828394321764490) (lf 927828394321764490)) (lf 106115288719529) (lf 1990891) (lf 7600770210677578252312)) (node (node (lf 119309428007061) (lf 8781713156148537688168) (lf 119309428007061) (lf 119309428007061)) (lf 141300197744825) (lf 909391) (lf 131954818023496)) (node (lf 31338833158153) (lf 8781650092566125297862) (lf 141303352131776) (lf 6936804508817045258248))) (node (node (node (lf 1122313) (lf 127554355527716) (lf 1122313) (lf 1122313)) (lf 62125695672337) (lf 15101272217) (lf 3309929)) (node (node (lf 114910844559503) (lf 8781587017975575740452) (lf 114910844559503) (lf 114910844559503)) (lf 105015911211163) (lf 15369543845) (lf 94568603549726)) (node (lf 12617728148) (lf 125357748953220) (lf 13577312604388730732592) (lf 131953878499386)) (node (lf 128105521225897) (lf 7584096337) (lf 3457297) (lf 11140382732))) (node (node (node (lf 92919001391241) (lf 103365904662576) (lf 92919001391241) (lf 92919001391241)) (lf 1080969475564830864) (lf 1826971) (lf 3416479)) (node (node (lf 1243006692703223812) (lf 1153025969620500522) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1564735) (lf 7584161833) (lf 100066832859176)) (node (lf 1315075283132653572) (lf 99135754527527676485877828) (lf 7852679219) (lf 140752454975524)) (node (lf 26941055131685) (lf 132505178546321) (lf 3309861) (lf 1044925280483049484))) (node (node (node (lf 1140957189) (lf 17181409340) (lf 1140957189) (lf 1140957189)) (lf 105015642841255) (lf 1843297) (lf 109960827043856)) (node (node (lf 10671562903) (lf 1153025970157371442) (lf 10671562903) (lf 10671562903)) (lf 106115691405471) (lf 16040943819) (lf 1490998)) (node (lf 126455112851590) (lf 13893197963) (lf 206715166064696) (lf 127552476479496)) (node (lf 33538124849165) (lf 8117540287063797563540) (lf 3506497) (lf 1044938474622779404))))) (node (node (node (node (node (lf 1138823) (lf 1062977062656868364) (lf 1138823) (lf 1138823)) (lf 103915728511147) (lf 581655) (lf 3293511)) (node (node (lf 43432789811215) (lf 17181573200) (lf 43432789811215) (lf 43432789811215)) (lf 9076653869361651826838) (lf 193520556769360) (lf 1179664)) (node (node (lf 12282224791) (lf 8707908141265799938108) (lf 12282224791) (lf 12282224791)) (lf 105015844192414) (lf 7584194605) (lf 123157785346106)) (node (lf 22542605918217) (lf 7315529741) (lf 16846250171) (lf 6493992579054663139336))) (node (node (node (lf 2617319431) (lf 8707908115977032499214) (lf 2617319431) (lf 2617319431)) (lf 7449600043) (lf 5973385241) (lf 3375457)) (node (node (lf 26939175854093) (lf 8707628904894762926116) (lf 26939175854093) (lf 26939175854093)) (lf 105565532897448) (lf 7047258149) (lf 105563317338136)) (node (lf 972878684850651272) (lf 141300197695665) (lf 131957436235982) (lf 1687630)) (node (lf 57727649128457) (lf 1712209) (lf 3318163) (lf 1153035862943596552))) (node (node (node (lf 79791760605869319544422404) (lf 127554489745446) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 132503030833321) (lf 680011) (lf 3482023)) (node (node (lf 936845489248256136) (lf 1153052357497307172) (lf 936845489248256136) (lf 936845489248256136)) (lf 9224227824150619963546) (lf 7449927719) (lf 113260301500446)) (node (lf 1302559) (lf 12027736546106405347334) (lf 141303419363505) (lf 950356287525617672)) (node (lf 8560118009301034123400) (lf 62127843385361) (lf 3424537) (lf 13153894412))) (node (node (node (lf 7379454313395251101828) (lf 129754184122416) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1089973376620322962) (lf 9224371956932425629850) (lf 3473791)) (node (node (lf 14295441557) (lf 7010591507102250238000) (lf 14295441557) (lf 14295441557)) (lf 532543) (lf 132506789159081) (lf 123156577386536)) (node (lf 94569275629700) (lf 128107132035269) (lf 2007157) (lf 140753059438696)) (node (lf 24741897609229) (lf 1080987069898621072) (lf 3359031) (lf 828755793682972684)))) (node (node (node (node (lf 872488965) (lf 104463134605326) (lf 872488965) (lf 872488965)) (lf 130304007577765) (lf 2023641) (lf 3359055)) (node (node (lf 87420906365063) (lf 130857722298476) (lf 87420906365063) (lf 87420906365063)) (lf 31339772715033) (lf 1153045214564909264) (lf 8265042144118633463824)) (node (node (lf 31337759285257) (lf 1153052359242137662) (lf 31337759285257) (lf 31337759285257)) (lf 1441187619047702584) (lf 130307833233580) (lf 113262583201856)) (node (lf 57727649128487) (lf 61028331806735) (lf 210014909087806) (lf 1153011673687425032))) (node (node (node (lf 11208302727) (lf 129752305074196) (lf 11208302727) (lf 11208302727)) (lf 3288703017) (lf 729161) (lf 3490145)) (node (node (lf 44531361882121) (lf 8707655926492527198244) (lf 44531361882121) (lf 44531361882121)) (lf 1531963) (lf 15638241477) (lf 102264782405656)) (node (lf 1269907) (lf 1153027620096901296) (lf 62129856946225) (lf 1835104)) (node (lf 101716705222823) (lf 5436465169) (lf 3211529) (lf 765690004797243404))) (node (node (node (lf 110511187370119) (lf 103365502009386) (lf 110511187370119) (lf 110511187370119)) (lf 106114751733905) (lf 1007643) (lf 3375481)) (node (node (lf 10403094675) (lf 1153049059096592422) (lf 10403094675) (lf 10403094675)) (lf 173727132655674) (lf 15638257831) (lf 102265185058846)) (node (lf 10551816850382935736334) (lf 13893165191) (lf 132507057856689) (lf 140752454746120)) (node (lf 102815948431499) (lf 132505178595529) (lf 3440927) (lf 15972810764))) (node (node (node (lf 2885804043) (lf 17181327410) (lf 2885804043) (lf 2885804043)) (lf 105015777091763) (lf 761941) (lf 7084261372214724771856)) (node (node (lf 1237015) (lf 8707709976285125509168) (lf 1237015) (lf 1237015)) (lf 516155) (lf 1049465172316979368) (lf 100067101294636)) (node (lf 125355869642884) (lf 8560226109437932765320) (lf 16443654372) (lf 90169080578056)) (node (lf 59926403964941) (lf 1990867) (lf 3391803) (lf 1062942977795899404)))) (node (node (node (node (lf 10000343173) (lf 8707601871202370748430) (lf 10000343173) (lf 10000343173)) (lf 1062952877763674276) (lf 2023623) (lf 3342673)) (node (node (lf 113810124955783) (lf 17181868148) (lf 113810124955783) (lf 113810124955783)) (lf 4362543129) (lf 1990885) (lf 8855364976076177129488)) (node (node (lf 84122774184073) (lf 1153049061915164752) (lf 84122774184073) (lf 84122774184073)) (lf 106115691421881) (lf 7584211023) (lf 113263120072776)) (node (lf 31339370061861) (lf 12322920480632667160590) (lf 17248944352) (lf 1153012773199069192))) (node (node (node (lf 11208417415) (lf 101166076067876) (lf 11208417415) (lf 11208417415)) (lf 7583834161) (lf 14564368585) (lf 3342691)) (node (node (lf 10035389090457605750792) (lf 8560136017098110894116) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 34638576115755) (lf 15906676901) (lf 131951596797976)) (node (lf 10671579275) (lf 117111478853765) (lf 62129722499121) (lf 109963645616186)) (node (lf 97318121808009) (lf 6510223433) (lf 3293453) (lf 1071934784021839884))) (node (node (node (lf 110510650499205) (lf 17181261866) (lf 110510650499205) (lf 110510650499205)) (lf 864788446778294416) (lf 1810635) (lf 3539321)) (node (node (lf 1220629) (lf 1153019372550635562) (lf 1220629) (lf 1220629)) (lf 12685107373) (lf 1908841) (lf 123155906297886)) (node (lf 999903581552459918) (lf 57729259986953) (lf 141303419314385) (lf 1004399484933111844)) (node (lf 1053944578930204810) (lf 132505178595473) (lf 3178789) (lf 792723697592205324))) (node (node (node (lf 13624500363) (lf 104466221613116) (lf 13624500363) (lf 13624500363)) (lf 135802505339063) (lf 1843423) (lf 100065222246416)) (node (node (lf 2080563207) (lf 1153049059767681072) (lf 2080563207) (lf 2080563207)) (lf 4228309023) (lf 16040960235) (lf 102266795671606)) (node (lf 100616656707719) (lf 1663051) (lf 135805928259766) (lf 101164197019656)) (node (lf 33538393350157) (lf 102762089264516544363790356) (lf 3350935) (lf 1062946276330831884)))) (node (node (node (node (lf 13221666949) (lf 8707628892800135020558) (lf 13221666949) (lf 13221666949)) (lf 4228210727) (lf 1777753) (lf 3424599)) (node (node (lf 927828394321764486) (lf 6494019616045590200356) (lf 927828394321764486) (lf 927828394321764486)) (lf 106115288719513) (lf 133056612319460) (lf 86871619387416)) (node (node (lf 828746454143238280) (lf 1153051262549065832) (lf 828746454143238280) (lf 828746454143238280)) (lf 141300197744817) (lf 1080995317913796814) (lf 1638472)) (node (lf 57728185999397) (lf 8191291231262545068174) (lf 141303352131776) (lf 8560117987306438590472))) (node (node (node (lf 22541666230281) (lf 129753378816036) (lf 22541666230281) (lf 22541666230281)) (lf 62125695639569) (lf 14564270233) (lf 3342697)) (node (node (lf 114910844559497) (lf 8707908128071660404772) (lf 114910844559497) (lf 114910844559497)) (lf 138001528610987) (lf 9003074085041038983332) (lf 100066161770526)) (node (lf 14765211796) (lf 125358554259588) (lf 132507192107217) (lf 109964048269376)) (node (lf 6789194545579406164104) (lf 6510223377) (lf 3522833) (lf 11408850956))) (node (node (node (lf 110511187435657) (lf 104465416306736) (lf 110511187435657) (lf 110511187435657)) (lf 1378164162030886930) (lf 2056403) (lf 3359103)) (node (node (lf 1243039678052057092) (lf 8560226092389193351210) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 4362592315) (lf 7047028777) (lf 102265856147496)) (node (lf 1315106069726691365) (lf 99135754527527676485877768) (lf 16577896691) (lf 1044951123838697520)) (node (lf 33538393350187) (lf 132506252353681) (lf 3326245) (lf 1062939679260966924))) (node (node (node (lf 3020038157) (lf 129755123646526) (lf 3020038157) (lf 3020038157)) (lf 135801968418983) (lf 1585320401323098192) (lf 113259361976336)) (node (node (lf 10268893319) (lf 1153025970560024632) (lf 10268893319) (lf 10268893319)) (lf 106115691372703) (lf 16040943787) (lf 105565599039546)) (node (lf 126456052375686) (lf 128656686538890) (lf 2056315) (lf 129751499767816)) (node (lf 59927477723173) (lf 9003002018649834406036) (lf 3522881) (lf 1062952873400696844))))))
set_option maxRecDepth 524288 in
private def p14954 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189617a85908b5f145c1c845a38022036402285a30b5d188e00b801b07f9188621589d88c3f11e43184183831a060a2d8c64d0b61168e32d85a28c07196c30145bd8c8e16f2302c6530c09185e329865088a31974228460d8cba18322fbc5f70c7d181e2fb86168b4b18942d245b38c4a16ca2f6c6410bd9170632085c08923196424843478cb20d1a2d0c6590b41124631a849088a3188c22844098c421022302c61f08110d1e30283468b4b181c1a340018b4a00024f9c583025627ca50ec4c502e9286e09680fd02a9282621f8a0893170fb44c544f388f613ca4a6c47b129928662688586927f11e449f40d587e20352246c4770919122e23b848a891311dc244440187da10021fec3ed07f90e7e23c839e891f11dc24743a188f20e821cec47907390e8e23c83a2874b11e41d2415988f605620a9c47b02a5055623d815482af11ec0ab4967840a259a50bc00d132e03ec09049d588e6275250ac0d7027d24be23d892e942711341c94a1186920f441b94a0f801203b223fc42d022a272423f456d885a24c42b68632938f03c44e34a0d88ea03ac09f413788f604da047c08d011e00320a4c0f10291282e06b83fe8c17194c3054a0981fa017c09049e98b0627a2503c57d135e193a502c9930af9280e2c182ed0b19275623b89d4936710ac2c182f11365270e23d834907a2270a500c2910af90fde1f483f693ff0a5418946f589ba137c37a49fd81e204424fdc03f0229198617b892c8c8706a43c74601883204822dfc6010b7d183e330860e8a77146429d8591134e190a4fcc5e70bf10c562ff83148c8b191c322493b919606a449d49f782e209b24fac3cf127927ce17882c2850b10cc14249f1888616324f7c44f0b190a1608889870af50a0e141841b05090b0e161814893db039c0808439024527ae22c845b0589267e23d899e93d30b7c4cd498f8292263c18949e78cbe0c424f2c05f128d278e23b859513a927864a4813e80a7014c024800c93bf0954197496387da258a2f7c65d0bdd179e33085e693bb11cc096847b01fa10f4497848b0636050a2d3c5a70bcd1876330861d081126ae4d5831292c30fb44b049a1889e26822ffc6010bfd268e2fc85c5061e044416589a293b7199c30ac6470c2927662c182ed1365275e4d4848293ab0f7c24649d3885e274626d857c939f0bec16a8328936b04b44da49cd87de119a4dec017009224d64a481428c630f5c1d1462f88f60bf449a45cd8bf217f433086310b9a18bc4de81488bab26740788633029218042ea45e98ca617a24e5c111139318ac2e3c6530b8d269623983fe932326440a44999888a120a4c6c2e31332269232fc98d0cbd26de4db85cc938f10b4095893992720522291c39b0a4527161db84809387024c1cf43ff87da0ffa4e0c0d702210fee1f683fa937f18c4317493992720442289c5130a7526f62028482937708dc18949b98a32163a4dbc6610c4d26d623d82ff020e05524d9c4831363189c4d7c6610cbe1632279c10509e504de09b808d02a526b6498830f135718bc31885fc9353189c4d3c6610cbd2696171858c9347035c0a04139827211ec49a82c50206041c13149a185ee16324cfc301020e24d24cec42d0905266e2c689998cbe19842fc830e932f0394070800c8c3311dc239848a8c130d8430c865d0c11265607e81228ba718c42e949938c5e18c432a4991861e263e2e6898d8cc217e2288c4770a21262e21b847507f9135626a84d30839262627f852080730a9c13d841d09aa00e24c3c6550b9318c42e44985895613aa2d5c4cf0b5501d603a8466930713e40e942cd855e0b324c0c4f7042d06ce26781b312e125fe018841c8be719042f94039807205f24bec0ed12f711d40a1497980e207522f8c56504c5176624b826285a3176432685f105a125de17886c28c970d3400645cb886e10722d5c03302fd169e330864e8b43168400045a38b460002285c4b70a1515b608a85ab0b95037e2b680df0b4e192a4bac4b702d925ce01c841c92e300cc0be45e18cb2178231bc021097a05b22d4c4910b5218da4b3c1ab12e205ac249849512cd25c6001800502fa25be24c81d492db13e40ea496b800a05ba2e1c021097a0cf22d3c5a70b8525a6258816892cf05f400381d492cb104414345b78c4a16da4b1c43712c311d41ff495f8c9a17624aec50300ee075a288c471086a1222286c50d092a144204fc6610b99027604e8007013d256e097813304c9256603b846692af01c427c81d892ab0c4c32886530bf5254e12680c492a311dc21d83db0911253e36284db0d9113ce047894c89e313cc24984f08307063c0c1878a929b04b40a9493d88f224f22c3c4ff0a45147e28081d489f713ec28f45858b0e161424f4375826e00321b7c375081a0dba4a5c4bd02dd13f6042894a89f713f427d84669297022434e4949825e04c40064947887e04924a2c65d0c31250e09b807892830de41c6493f86fa0e9249ec349074524ee3c8879903261e6a293c4ff03b1149629384990a4924e62e686610b890b0e2c685d30c6219a2093c1d103aa04cc280850308cd047e0938411023d0b061618465058124de25684e8926b04e40aa493388660a4c2bd4931884211ac241492f825a0552496c0f9029124ae1e4842d090d24a623683bf08ff10b423f4927803a05ba492c0d104c5) (ReplayFast.packedGroup 6 0x10424389c913b12506079843709b224a631589288cc318f42704625803a00841fe45ad8a2a1cbc2d08a6e8b4711b424145a181f210ac17b8a610adb2684241456b89ce018452d44d98c2e171c26c45698a0e1bca28ac029086a11c424585950e620a2414e82a3005210d4238848b0dfa0c74288851507aa0f34355871f0d0e10cc4c345658266050a28ac511074e145438f83db0ac9136621984d9126515963938687066e145c1bc86250cce18541ca8083010e0564365451593a6193c30789a70e4e145c1a18a2689b3282c08844c3896615ba1bdc45908b60b1a1bac317059d0d5623a8a68828b11d40758144868f04b40a1408f94ea023a1a2c2c70aca0b02167c94912f5023e047815994ea05640ab810506e904f623a812d027d0156098812f00aa012c0064129827a116c0a24029825200a439740db847a219a06cc52b072900a61448a7d0e5a0a7437e80f308d60fa406c842d0302293c498856d0ad215ac31386290c56183c30e860d0c2e171c0148a2113a2044426c80db07ea0b3c02285a30b5a12441a3837b0a2a0ecc1ca806b07190b3e396893101b2189c04f82cf068a1b2c1aa832305b21bcc11e832110d90d56096813c868b29f414e86fd01e624b206cc72d126218ac30b86290c1a189c4d3809f07d229f4216829d0512060437e80f31266288430e856b01b20d142088a7f0cc21b2a1a2c34109ae11ac540871f06aa2a0a06cc4c30e6211ac1d38a850e3e13841ee83cf0c721a1c39383451476036c06c83f50b4201ec4a04a85874e2a0e1ab847e95030dcc01e856c94ff18bc501870a8bbf13842fb85de94fb0a8c3554a7b8b060cb242cc85910ba0ad44264a79882210641b84a4f949e24ca53bc3ab0d8d0bb603082ec947711ac2108a3a8c8f0f740644135826a191a081c1030c5d29d6081892e94e704b40a04a3b877e28ea538c3790729196608286588b5f0ee41bc83430b5d19461ea848c82ab10ec1ec848e82530b3c0aa8a6f14e211cc09f81290ca21b2a538c47314d21c2a0aac473025a0504191815494df0a7437e4a6982660b540a04a3f81420f5404c436f8422255c10c42ed89ce0f741b742cf85da0a7416782a301ae0a24396870b084a0fa437e86ab140603cc3318665128a185c2e386050afa044c1a084d7007a0d5c38f843b06e211bc51f42ed859e1c2c14e82a301ae0a24266872d0e5e0fa423586fd0d5603cc2c182ed14060cb43318665074e251430b85c70c0a0fdc2be811306ae0cc426b803d14c70dbc38f4a0f85da0bdc36049b19362298c50788d303fa1f92531c1dd03e607c43f44a0f83ca079c3fa49b1936222ac3eb81eb113d26c64d887d503ee228a4e5c1dd03ea07c446d49c783ca07a447749b183c2077c3ed4939819a042a44bc003141d21de00e84bb02dd1b3617c82ef0d99194607c86508d67001400580ec8beb0bc44e344cd885613322d4c0f11271162e00f833e8b03110c24144cd884a10cc35944cb899a132c20e432d93621202167c2a305aa0abc14e8289061215c419682dd05fa0c7443b889701ae1aac37e872d0d960b3c21980f30ad215ac2c58a630bea09b42c081730b510cb615182d50266035c14e8289065a0c9c0a1847313d6165c06880ed002e1aac37e872d0e5e10cc0798a69139624a2536c0f3022121de43b831d10f929ae19983f694d31a1c32e80c913270f7438f49259326120228fc56312490cb615182d502660a74196824314d2050a162c2c50a3e0b02534c13308b227ac163892501a212740768a67800a0752532c3d30919298e07981110b8a027c2f389a7029a09b4115859294c3111422182c2850b03cc1424a5f8876122a0aac48b062e10440aa4a5d86b2220a406c7ab0ed602b44064a5b86920f3c1b9498b80c60a840808946866f0cdc075898a94b3133c0bf4065800a019252bc0710019142e27c850a94ab160c177858c93f70a644fd49a19342189a527c993126128e62358480930f010426d898693730bbc4dc492d85e602140a642eb85d604ac313809f125917a6281807703a9162e2f585e90ba619943304449825628e21afc4db085e0de41a185170722184c30a835f0cce11242c5435186a21072515c0f91455252e043894a86bf185c30586050afa0d7c0778289149d24de256893714a7126c2b74a51937e120a2b0c5610add293e01e8124949b04040924a4b809a03fc0904a49881e106c0904635868618d232ec46b08420edc199865c8af315e443949b7936e1202523c05d023d04de07e813709e6265a289c0830152144c1d24a4589ce0f74129836f0392007c521c4bd067d18b630a862c948303fc50b4a3f86620fda51ec6150cce1642304c33308de18241fb4a3b9396120251cc2f1029115962b28924946f0e444ed858a946b188c0e44a33812e2532518c62b0c160d82517c4730285287e1e78a1e945b0f64239843b091128ae0958650945318542e84a278722112c2c549a1813e269c330c9a10cc1261e4ec89871441289600b80649447160c2c64a0b8ace282a510c2930af9287e1a4839e93b303cc149811492970d0c1c9465d87ee251431484808cb711cc4f04659820600322b9c411129912e625c833c8ae315cc24b85708ca711cc24446518b060bac161464d86f20e4a323c10301a91906257833c8c7f00844a5463586f20e42318c01f0679)) (q (ReplayFast.packedGroup 6 0x12ec0b6496388ea10064b184008b9f173c2e389fa953711d4233466184aa0ca22d2c5a50cc12a6652a86ce952f0b64094467d876e0efc33e4a0b85b2282a4b2c2ef0659103e207896494470bc45114a958b060efc1964a9381262532548c4b50b152a3e0738128951b296c4a44a8b897615ba544c3a1074a0d241f34961805e05fa200c5c308011a461db86908df710e44b046a98d520a4c37d4a87885a11b44fe8a8593922672541c46d13652a0607388bb14e3188c09049f982660b5c0a1465f81e227ca11bc2370a320b9c32f451b8a3629c24cdc31313f209aa4c8c09f134e2a02227c2e91322113c4cd40eb81c603ac006498f85d20c4c4c785f9135f113c4d74a8185d229fe2c6844f029127be04f89a713de052a53ec433052e15f251bc379068628da53bc8af138e2352520c131028522ee2b58439097225821f0c41114810d3e1a783e081ab03ec06a47a58f4a242c0d088ba94eb04c41be80788c0310343004a6f85d20b7c3604a6986e60db4257833e94c310fc090812300c60a9a34ac3c1077a0eb434a445187d211bc22845178a2e16444ed8a7094b703fc027812092c3039c4b04a378b06145c51b4a4f88760f342444a3d87aa12242068411073e118c0a94a2188de29aa4fdc43313f518262118608924b067c492488f89f2223a4e3c1dd138d24b607c892c8d9b283c36649d98866288246ec43313b119462398650805b00b446e46f586fa1bd2089c019022528ee03881d0947308244c1462f81fa18ba513c47312a11d6621a87589423160c16f858c8f230a7c08087908b970fb42e54a0d84920b6410a4a0b8492086244dc2cb025115ae23a856a8ec310d423883fa830706dc0b5415182a21d840c1889b03321e5249cca79128d11fe01f847e82b7056c19881ff06e90af615e84668ad710e42b548cb8fe61fec0f187e68ec305443cd88ad030e232a3acc47107f91d5e23989388bab110c22785d48e9712d419f474983a2074c002874a8337066c3a4465f8626197c2c8474b892a05aa3a2c02f0185097e2ae825e8bbb01142d985dc8337066c3a581990eb1066e0cd87448e931d5c3a481a10ec11d160d38744940700cc0bc49d3805e05e24e8c0a5010116de2ee85b7010106c60d8802f09a205f20bac02702e92716051809c938311e429249b98496165a4bdc5450a4925c60388526929f108451c494389a225c24a0c0710066028249cc43d091524960cd81a10f31237608b89389133004c0b0488f896e082c287452389f208244bc44f789ee134429f85228b1f14742c7488b86860ec41c943b38a360ecc1ca4791887a048a3c2c4f70a111bd604a89428dc710a424346c58b0626e21c8c6670cd218544df8391080612022d7c517147a16ba30ec0e708ea04fa2d6c7f51156080447745a3911e21a429a888a8ad7039c1fe45158dd2136c371415182a2066c0c781a70f0905460a881a103121e420a8c1510f0d111e37a86da87f3005c034438b8fa607f4420433187160cc43f481e90fb50cc60f7833087171ffc45c81e711b50dd61ba81eb03fa229a1bac7ef03ca1f7a15ac2b511b90506148814086af1efc0f287ba86630804451431d80960aaa15bc2b710ad0bb6492857c850b13fc0e94151832a22620a0c42b09ba28142414113836e059a088c4b7124d036625b8168818f11c421a848a80970a8c02586aa811f10ac241404b8a2a1cbc21685ad00520a74144804b0d7e023c33b83bf090e189c31589a70b8e05440778110809716b406385150e5e10b40258289053a00a4142866d028218ac30b8a2109ae18a430686270c1e093c198846d02261b144e8806114221b1c53b83790716032406083dd0106036436441138a2a1cbc06385ad085a03cc144829d00520a1433681410c56185c51085c70c4e269c307824f06a60edc4a782ed01ae044c01e83570c3a111c06480c107ae020c1c986c685db16b4014835514061b020a0c5ad0a2a1cbc014814108da27144e8414188da12041db83bd14ee1b142b586c882230504088408f825a2834279808e8283035c09e408f86ea023a063c0290096031c07984750a2a1cbc216828909b218ac2d140c7825a11d420883f9125e0c5c0a0404b8a2a1cbc2d68029053a0a2402580c7050b250435f40c7805211d4144812d050a031c208892f062e050a142c02908ea1454397804b085a0a7414483bf090e189c31589a70b8e054420880ef13820ff20a8c92f0c5e0b7451186f6818f0ff41fd80d70ace0a12025c687005211d418e83fb0ace0ff407580d70a2a1cbc21685ad05460a74144824f05da054435f89391266012c0188655018e26fc1d385c988da12020a8c0ef0ace10b42bd864f0caa269c4df85c9022600f404782dd02a2031c1d3876393e21202176c5ad05da0c5c49786ca85db0a7401485ad12f611d418e83fb0ace1454397842d126619544df876314161b1417686c908da0ef4240476388ea0d1a18ec29d005216b4208897b086e11d428a872f085a0a244e9866d0cfa24bc096862f062e0c740a0867901ae280c3b1866493a700a420885ad13a61b2a505c46d13891d8e07986170b8e2884089835906ae1d8c30249d3925e04b42798317141a0b3a4bdc97b0d7d274621b84110d8a25ee497812d062e25ea04bc097012a00324d0c0a9102525064c386c508ea25024c3c42d078a) (ReplayFast.packedGroup 6 0x284a1bbc3770d4d01ce2ea80f1085601cc1f444678792121a20bc94908cd00ee20b803a893f127c2c289cc8c3b111424042b98572198a30dc46d154117be26e8a00857317bc15c46138d4e0a64370430b861621d2308c17700751836272830e8b53080443343c3878616a2185c86d061621f22d4c6270dc50ffe2d489fd088a2a121fec3fd09720ffa2feca510bf9182e00e81668c130a5414b86a08c0b1e0c42081871095028606080c907a20282272c42b0bf217f44d389bf09c9170600e84ba8b57000438a40f981f20bcc4fb4581896a12cc1fd457b8b3621d22bac05d04a6032229dc4630285145e28288cb03de07ec46844e9806a25fa1aec35d0e6d13962c0858c893301741228125039206fc07f8a58816f08d405b409d813a204a1d4c3a90c6911be21582e901e226442ea83e98c4e2664161431587b6144210ec3150cad0006184800108fa10ac23684830c4e18cc4d385ff0b360ba44f785910a32087404287310d0e27fc43682530dd50a3614682970d450cde1d5864c80f7000419b402f8ad622ec073801b023d0006017807b0e5e1d5c2cc83e90002113e14686fc800301ec397843d08e612241ec80010e5a039c54080ef02520b2c22743e980f61cbc21e847309120f640008101071b2a043964337805e1c52119c08513dd000603d872f087a11cc2448757005e08cc03d872f0eae00bc2cc868700f61cbc21e847309120f4c1ec810d0e3e0004393411785421b9a07bc24d08a103d6325837080fb10e40738337151a187203dc02f022e1cba000c46f084a0fa41d7837906860ccc24c86110c2618344a28605071a29ac07a80f700fa01ec0004117822e1aaa26dc9550af5132e1d7839289330eec1bc894a88bf0aa443a442f88e627e21f1c56910e509c6138841c86fb10d44d2411795761c5414b813301e210cc239811686ef0a4c37c436b80fe202a1aec3330e750d062fd831284670f7c2cc40dd92b2049a000c0010b8203720a3c4ab09d1045e17489a300e7027c4d38a7e80c7149c03b813108cd016630a861a8087124c529402f86ba1cbc3ab847300860c8c2b2875700860ddc1518289005e11cc21e8489074e165402c8951149e1cc4375851709ba018a02cc731154e0164031c42515961c2a02cc7190e0a10bc565404388e62acc239843d09121d5c2ca805900c6010c039804f06d614ec16c8ab70c1101ce3ab8595005e01640318473087a039409280ff126a0b6455b87310dd615a437e829110e5010e03180e701ca01643ab859508e610f4244811700e629040218147017e0f8c38582f10465051e3ab806301ce01642ca802f01ca045c0a342338d0e1cb438583410e3d04ee24984988087039c06b89970092010a039c7570b2a016403180e701ca01cc08bc33b09e20b641928ab702ce1cc455386eb0ad2182a031c43d0246047c07f806300b6196a031c1290eae165402c84f105b22adc2ba873080b311cc02c8063022e013429d411780c60164039c43d024a03fc07284731269018e02c87570b2a11cc21e848908ee0b6455b813b00e6045c031805d009a0f8c39883610ad2136c44482330ea2119a1b0c37d132d08ce22f84ca80e7016409d87570b2a0c9416c802f01ca0d84239843d091211dc09280ff00e608cc5698a7909ca138c0b7817f037d145e39086810e66145a119c0e507c608cc0b781bf0392133c274423381fe104c2c4899706fa119a039c43d024a03fc209813b0eae0c9416c80e508e611dc060899700e6119c2c4816f036b06fc2d581c880b310f408f8a4b00b2196a017c47315661e44070829f020210f4092847309121d5c2ca81b504660c7c143802f0a75182639886eb0ad22a9229dca41132d08ce304843d0eae11cc24485950f2206d414f83a706520b7439886eb09ba08cc29d40438d0a1cac37480430e39182621e875708e612242ca8791036a0394080829f024a013449a44cb8996162427441b581ca038414f8101024a0b64192831b156e0a1c0da81670e6218241b4836b0ad21bac26e860b91ea240c3fc83891201182639884f10aeb2a9c2b48888836b0404092898b036a1cc42b484db05f2242226dc4db0e3d144e26f871a8087010c1dd84df0c11051e1948147060d0a1e14382830aea0992228c05f0c8d0dde1918a8e86c3039c2b582a3023e018c00d88ba86bb2b3c397434186660ee426d84250256160c2c686630cca199c33484510c1619142e9837706ba0d841a084070a26053a569c36906ce0724521c02114852b4619d801f02512b3e355847315662aea566c2930df92b2e2c182f1140d2b2600e816c8b13125424b8588958f03441324ac58b861d82561c4930aed2b060bc817b006e135255fc435134a12e43ac4517810e145a55ec6ab157703c44f9870a80ef01dc0ec45cb869a172a55cc4f903ad2ade16c850c8e670bc417b8732956b165c1974aa78a522a9a320c3670c812ace16a85648a1313e42844ab1895613a424cc4990a1126863c189a110d92abe23982d90ac92ab62ca824b065d2aae24a849d0add2aa6043839289872a8c2614aa789ba1452087c10f10e52a9626e8888905f0a6443a47a1920622cc0d087a0821f20bc087877e91eb22fc0cb88f492c307044b081c89547125c24e850895430de41d5851d153f0e442c845c987561722522c06114892a7625b816e8977))) (q (q (ReplayFast.packedGroup 6 0x3a602d805901fa25340418a1b05ba04b4074870f0e2604843868a090cf604fc1da851d08d203ec54f412188560ec407d888b0c1e185431386670ec503ee215844b08820cb2074c05b00b203f44a6808314360b7407480fb0e461c6c28e834306f20e5a07dc05b10161c9a074c05914360b7421f899502520a2407d82cb0e5a26b4397405b80b21cbc07e894d012a198c4cb805b143603f44a680e9024209bc04982dd14c20f4c34340e981fa11d407386fb0ad603a408b8a61097109be38a81218242286c16e858d0cd226fc137893101fa253404983bf0d0109be50d82dd0242163433489bf129e1cb2090c62f0995045e23a80e708721cea06ac4e50625016e150899f01fa253404a866300b2286c16e812d05fe1c1c4cb8583132a0484144826f022e03ec06a871d001a281c02d851285ff0a8450d82ff01fa253404980950cc60164096847b132e265413b813f08aa10742cd83990d0e0efc44342a181fa253404a8663132e10fc21c82a1133e01641c687190e361c04235848e871b0a844cf80fd129a024c02c8a1b05ba113c2c186790e0e13941c6444f887e10e407e894d0126016450d82dd0b1a19a44df844f0d061a0433e894e889f19a44df8635078b016439742a1933e286c17f80fd129a024c02c82dd0e2619ec37f85830b1a19a44df82a1087210fc388870d078a253a150ca1b05fe016438980fd129a025433189970856267c37f858305ba04b44ca812105120a841378a070dc2035426f800d00b61c321e9c71f089e18d411a89aa871b08d444d831080b30f4c02c8473087a03f41c6405980b20f4e516886e80b3126402c83d310dd016624c80fd129a020c437871f0e4e0f7c1a180590d0d132e2c1870a80b30de43228059099521be4ee87388c8b11cc096864490170b9c30d474b81e20a5c4c743418b8e0d0239cc5990ead12c623683ab09610f861f081248e6701f445d459385de14742c185928d930e6c29246c786f61592331c0ff14650fbe4ae84f900ea075a132c3ef04c9192e3e080a50ee9180630088348c4707bc44f4601909a079c3e045cd8b9a272c4e388d28b9b22ac45c81e31145146e0dc896882270834089403980722b02281c29f139d13ae17c807282ab16540aa432189d60c8418c831711d90c8627588ff064223c2275c32306360c9447344b18a3a0de41c8858e893310f4329448f8856275c508444d8bf226bc2e643fd820e24ba027c0ff009e251a1d9c28b13190dd631183fc86db10f42474355892a148201cc27900710cc653786fe80cf001c0028066856f0cc41ba820303da1f52109c28b14d9053e2ca8a64827b0f5433140fb81ce04f207bc0e706a903d644082b710dd028629885351245008e02f843f049201f407a82a3004618bc16980f7018203bc0508003006a03fc1b6814f0e960dc2077c0050961008e02f824901920f6c06080f701ea0a8c14f80ef087e0ecc50485030c02048407d86e700461b1c00280a08047008c0bc815080470d9c0a7802314ae084a1d9c0f505460464124805f01820b64072836d12ae17520a7c13b130903d602f894701fe03d421f84ea81eb017c4a38101083203bc03e843f0932058c53483db0e5d03be07a805f049201f4014811f148a251c07f80ef0e6603241e8842b049203241d380c10106047c23e880b0a360b64072894902860ca423482dd0902189c04f860f029e1134095873d07661ce228dc42b01060b640728949028611a424086270c1e146a07ac05f087e03d407f84eb8492030454b82d901ca12c450b40f580be10fc09080e500fa017c124843f01ea0db43a58371069a0b6450b80c1096301c42ea436d80be10fc09082491416283407080c10d8e01c432540f581ea12c42558a0a81eb2794144805f087e048403e858b01ea0d2c1b8836d09ae0e9c23682ec81eb017c124843f024201f42c582d901c203dc06085d509d601c407a42ed88560bb2363c63702da12c41b8451b8d92146c363480b85a62ad23fcc007059d1ca64ba821502cd1c76212842b0e511456553851509be1c72074c43901d229c2322ca150c8917161b7801d12ea05b410a84950b5b01c40ec44178b5a171220ac11f024a0394209841501fe105a3edc0e502511d4614f89ec8e77286c53983171329055e09681568b5b1cec2d681f103e61ffa2d6c73b0fee07f42d6473b83fe08040fa87f48b8b1cec2e287d7040616b22e2c1f90b891cee45787df03ee22e21a8c4d506a1140628081d28e6703f44a3448588da0efc24246f985c226ea374c3bf136e24b207cc29101f11a1618e82a88ccb04b416a81428cc7024c51e845708b60e7c32dc41902a5195e14f89e4872f16444ed839689df12b402184ee8c9b04cc4be464784162a7230ec47313c50fa627c8978829705340a584050c39021e1da83e90c4e021a28dc3ad0a3519162118a208a0710fc52d40778a0601da26cc29309b10d7e1d6835e859f0514167423385f208ca316c9a71445121e1448312810f021c1da862d090e11142208403029628a45544635878a1b8a316c3b5090a0fa4313462b934e16422eac21512ea08422e2c1fb0fb515b62588926872717142e3809f0c5615b2147c62d072500fe01f828e8b0b26fc2e9856d933a11140a442c3885a03c417b856d0baa1114161428f851e04521f4c60f013e021c0a6814b080e) (ReplayFast.packedGroup 6 0x41c07e82a5032221d20f3c1ef11b20d440f388b289c3024c1eb82550189116e04983d70742187c231865a8593116c164444f8546291a226ca0313a6030203cc45708b601e20efc5cd089a113c0ef81f9114d113e45781ed113d11362e689cb03fe29da0f1c04b065d078622681e309c2078422744e183c6236c0fb87ee83c707e40fd81e30fd1134635086e700e61ae215cc01510e507a600a8852831b07a40c6883f03e61f320f4c8350b521f020eec1dd03d107362c181cd05de0ae452a444b83a6074424a896a83eb2a7422581f483d313440f482010c4507a63eb81e90fc90bd617782f50ded0ed61da86e4847b06b44b441858de608f4343411d830a0474422418589c221c40c2883c89c306240c9883689b3031c3ab80ec858f025449f424384861baa0d1c2c10be20b1a0ccc199033a068c456419991d2066445844858c4e1212268c1dd115e23540f387f6899708d4170899a83df0d440f7820111410df63b0863106f91316431877b015a1f220b0c4a70342058213ac275083912e65458ac4895f2804256c5a701f10fee25784ad07f512a60808656893b0a5c355426587e20992248c5ed0bc5123e1cd897a891b14fc3c244878ab60e720a3c54d028d113e0ef87fe889b113422787e503da1fd2227c20303de234a226c7f711aa07ac477444b8a2e232c0f088d883eb145c47541dd83ba07cc0fd81e1114d07760fa87df03ba1fba0fac1e303ea1f52220c5c30b820fea218c89906b6177a1aac49306a910a61f68a9a884f0f041de868e881314844c48980857f01ec34d415d8026057215ec2bf05790d061a0840911520784450440983e6079c46842ff85fe18021ffc2e908990fd6105850a80c713fc03143ad875a28da1f5c42d07fd069621689fc83231824309418f88ea0cfa0c6c1f503f61eea0c5c18b031a24ec0d281a30f2906360c587931192069c466418b831606440c6818f0f3d06460c58799032a23a20c5c18b032606443cd43d387561a5a0acc00500e205621e2c5a3078a14bc2988888878b219c2958864875319340944397887618621cac51d05ce16421c8c1a5033e1e1a1b6c59507be0db21c1c42b0b0625921c0c75910ee1d8215bca5d1119056e0ad82b686a31f643f381e90ff5053e239814e814f029c3b4434388e612321a0c7f30fb207743f3433585b22ab2162c5830b1a26a40474263858a075424e826286330bd430d425f8cce18541d4411581e60104218828b0682045211bc297046d096614f8a4c844f10f42ca8618844b0c6c1a3421f88fa01ea0bec97306a10476423819f1061046617d832a822711b437440fb88c2050a05ec01f067500fe079803e816b047408c841c802b097c1c881ef0f7600541c881ef072e1f1a00ac39103de097c3dd8015072207bc3e5839103de14140ed851b01f5005612f8391002a0d0a023c55b0b3d005600a8359078a0e440f781e30f82044c3b44015872207bc0f187c1016a0f141c881ef09ea078c0ed821f0f8a0c6412b8259017a1ef4262822104461eac05c8769002a065402340bd817a1eac11487cf09a215243a2817c817b02f41c187c8843f087c11382250f7a1f3c4a187aa816b0e440f7825f016a00543dd833503de06dc3b4433583de078c3e040b584be0e440f181ef016a1f043dd84c5066902d61c881ef03c61f0405a839103de0cd412f8391068707bc3dd433583561ef205ac181072207bc27a81e304be088411180470ed21f040db87ba808f12a401383430c7218ec31e85e10922180c2d9817507d60e0c19a8047008a03cc2838381084e02d42dd85bd0c1e0e542d28408868712a41a143c58a0a045a1d8c5f709c10e660ed816687230e4412f8833072f076c31f439190a20e243df438d8032059a12fc1e904021efa065c0cb04bd0d0e28384e0822f045c3e187bf03da1f320c1c01903050cb6563895b027d0a86150883303fa213a150c1eb03ce20e2090c8910af2222208bc11710a607ac43d4117840607bc427407f83b6045c03f82ff096e0a844938021003204840f0882b10a21dcc056832d10aa0fd44b18680865b12dc196412180fe0bfc08b84b703b604843e8832d9556143a090c07f05fe0a8400c876900421f1c0ed8117096e249c3dc83f5065a1a0411e80b30f920484395432d8ace12dc493896285ff0bfc3df81dd0f750bfe0f981e110650a860ed8a9d022d04862a887d280ff045c42687c103ce20d40ed84b70a1e12742b787c103ce20d40ed8a9d10d61f040f3883503b612dc4938963105a008443083f500fe1a0208bc11701f5037e065855d01bd045e08b81fb03de213208bc85303c2219a07dc7c10f9a078c3df40e981e6136205bca25027d020e32c841c80b7093c02e80c080b30f1402c8a1b05ba186a02cc0e900b2039c02d80fd129a020c50d82dd0e2e1c8409b867f022e03ec3878235016d03ee08b805b00b2039c390846b0842286c16e80fa822f016c02c8137077e19fa05bc94f0c6617fc2df80b7007a121c4a340e980b603a402c80e70e42035c32e40fb8c5e29ec38140e981fa253404181211435016602c872f01fa03a408b8a1b0c5e016c4a6808305ba09bc07d842902421c0c2c183b70659048616e812081f703a408b826f00b60a8431787010e2e286c16e851d0756164c07d83908543286c21f8995062e04a2137c46b0e59)) (q (ReplayFast.packedGroup 6 0x5ca093c85f0f8a02b43bc40cb807e004c191873105b22adc1f140ab84ee09d2046c07b0db100fe2cc8013802600fa035c77510c20d6443240138156016405580130196165424e82cb011a0b5c035408d893a0b6c379899f0552023206ec07b0d95032e1ef80c8815716542d586ca811b216c11d868681131274100406f893a01ae4f4870a8027004c01fc5950e29004e239855b0932004c2ac85530b2a11dc035812d0912102c01f8253049a023409f81270c160ab437986ab052e079a01fc22d0932010416e8a2d0d0e14a403782470de611cc244840b00820b74096849908ee0b2c18885f9134e28442c6857f01ba005444488850efe0d6c3588737007e0c0437e406f845a0b2c12b82d70c120c342fc89a714221c2a035c55b045a01ac12980890596081c365406b8ab6165411682cb0156289c329841f00de0a54035821d0af902ae24c822d0596095c16b86090112081c4f486ce81131264044404188e624bc20884888027156c2ca8013004a11f403d86d2804b11cc2b984888027004c129855b0a8e0b2c24c8473035e28b401284890822253405580010196010436a420785d20c4411985f88113022433841af88e6156c24c801304a6151c01284890822253405587810ed608ac3b881af0eee0a5c27e40cb81961a72044c74b0cd5004e2ad85950026022424c82ad0c121dda055c0010ce1009601283a281131654370855b0b2a151c2ac8013018628b42398489081a10441d1894d01121db426f873e815300543bf406f8b561aea035c5ab09be1b52012c3a1081a115c24440138026156c06140138026165412b4013841a081c12681db0ab615642a9854700d6106c14d806f0156004c45e891506a22012009c02505de1f84404801303420d6c2ee80a885df01bc177838712390bbe1a8838711850a6e41488250f6e206403680af06a101ae2ad85590aa6151c23e806b0452156c2ac85530a8e0bbc1c783cb0f5a1ecc0d0835b0a3a0a6a1e5c00f00da02042da895f07960e1c41343cb81520e1c40b438f8f622054410806d06a10bbe2ac85530a520bbc05787ad0f661ed40d084a3098210c2177c55b102101ae2948405083a01ac1c782ef0faa1fb40d0835b05350bbe00782ef0b72181c1e5835b070e238a035c8a511be01ac3f5441d903e20741c387ae815702ac0528804883723943f8838711c1101620287eb01561eba202c0a5015e207214dc67313ea19d213dc4910535082e10583e884f309e413d440187a61a62035c06b06a1034e0698260803300640b64065800e01921fdc2a10f8507560ed81d485c7150c171403b883600ea1f3c35307cd0b8e26482e282cf05a40b3849514cd0ef62b283bc87af27ac2b243bd9482149a1d9c3c7084d05be25e802102da091c0b743b18c1604a21cac17902f6001c4b7438d89922622034c007000a01a2041c47b01050e0632c894c808b003c02240b181621dea1bfc12f01d90cf61a9833c86fb028c04c435f82360fe21a8c0130b6e02a213dc27b08390c561df8314830712dc1078182869f076c54e4315877a1a42189c4570a750be608d8128817f02fc1f342ef80d62742175c26914390b8e1cd858685c31254564408981120214045868c811319bc04486d0854b13e403b807503b10a2e00a887a83e707cc41c411590f6045441c426d871a059c00e811e84bf26e4195422585a60bec19442138a321474392417385de05ca0b0c3ed0b960d3c20e40fb88aa03ea054c01302c1029e406864b0152029a100c9e90d5d032e17382350195077e39385af0e3d05ce28e825f0b1d045610087c28197279c1ca40438516010a01fc23508660a5c17080f3022a0c4c26584db0bf217ec2f386170b8e09b453e8213007e05cc25280cb07621792092c46d08562a5207fc0ff0249074e00c821083832a241f2417d85d6119a0bbc62d0c4e119c20289f280870b8c216830f00860eca02ac2f90a3218aa021c4430bf900b618a843508e200b41a8831508e2278c01684f10a22031c0218327017e0c94124850d00aa042c0bb86ea8217042c0be88b704061f720bec1ff04021ff20bbc4f102ee05f40cf81a103fe1e720bec83703521dba0bbc7a10352067c3c6410b900e22fc0fe890680ab13c436d84470efa21c40ce883c80870c540be847113c614441ea83ed08ee01541528aab0086158450586f302ee042c1bf8133093d01560be8495096601520bec471062a0df421a858107da11dc50586f302fa0b543fc81de82fb12541f68589021605de09880dd03b9042e0eb81dc80ab282c379841703ba0b540e9402d862a11c44f1824f00960f5c01680550392071c2e1838102ee0b641674055805a0c5423889e306be0a94127804b07da11dc4e78a0b00aa1bcc0ee850101b900b618a843508e2012c12789e307ae0fec55f851107aa031c1f68477021602ec1af81c1080205f4016822502ad05f60be84d50aed100624d896086bf0c5423885c307020b6402a814282170c5421a84710096093c4f183d707f62afc1af851107aa0fb423b81c9038e170c25c83810ec2157c0be80e305b200dc1a3810a86bf11c44f18731062a14441ea8727086a0d7c38f43fb8c4a28d20efc12703bd0f5e2388435126e0fec1be43518c4a110425d8400854b10d4261858106f907be1db86e281fb116c270809307ae03141298547129a) (ReplayFast.packedGroup 6 0x28340198071132d006600c802380d201ec19a40198032015c10e401980d20044124807b00460b6454b805700a608942e2811b0031015e008824905b201a403d8661152e0bf402b4053802201a403d82d90cc20b7454b80d709a2050436583eb0d55008e16c801100462a5c09b805280470044124807b065201a417d8023152e039c2e2826f12a60e9c1c1870480470044124807b06520bec16e806900460fcc210846b152e035c2e28953074e253c314894507ee29ec1ae40538022092403d832900d20c1c4ef8a970fb6038422685d5039e014c064855703161baa043c3b7010d01a616c809880af04dc27982cf0d6606341fc85c500ae0e0200cc0190319015602a83c2803301a40e981d909f2125400c8218813302ec03d8011152e0924239814308c6119406e80cf144e00b404c80ed003a005c505818d1562072206ec473087a26f420a40bb802201ec1248ab481330044124807b085e2ad2027c04f062a1a0a043c42b05da110c503404f877e021a008c011136a1b2c10f804e809b10f40268996810f04f41dd8740809f00444da82d900f6037c10e842b0e62092c19489cf05ba021c3a8804f04de026410080bb0d9d026634980f10d15021e07480dd090a269c0398a98809f0b6403d80df0e62092c19482dd0022273c4da821d085604043a8898b087e013c137812301321a1c0438a950d9d021e02780870e4e0d8450f40f1876e0e0a074c67109d619aa06fc011136a0b6403d85290b2e037c08c882f02ee14a42cb8011023226d410e842b0ea209bc34383c90902189c4d3812b03ce1b3a008c2d9002211cc1a386cb043e004206fc07b04860cba008c0ff08ea0b641a3821d00221afc00880df05b203a416e807281d301ec07840df81ee1ab2008c0ff08ea0fcc0a480110ce2261c36a843701d224a2008c0f305260b6403d88750b2e092c19482dd072616141f588dd0caa17ac00889d9126609ac25280de829303dc2d0869e81ff03dc03d80ff0496090c2cb814110e903fe16c807b065203fc17e872f04de068c38540ff81ee133410e826f01fe19ac34482c30ce1050614c82910d4503de07b82d900f60524125859702820caa0a4c2d900f60ca407b814180b20c1a07bc62f01ee1a1c10e842b04de03fe10086ca809b013407f412b84661a1a092c8c1120a06743d4411980f60b4c08c40f184be0ca2077c5a10ded01ee025807a81bb19ac35781250d6901ee0a0804b0dd61b2c14480dd00f6187454b80d701e21aac077870b0bea087208dc3dd12a503c612582d9152e0604077811a80f71b2c095807b01e20a7c541814881e304ac03d818101e20aaa0a4c1a5057d03c6541817c80f703bc1448149053e1abc078820d00f5052607787350b4201ea095c0ef0d160bc42c1812b0b1a19a42e98a2b0d120a7c0a4866a82fb0374113821c82ef1ad4357869f02ee19aa06ec0dd00b226d43424141936a016415540dd82822a5c06b80dd053e0a24355821d150e1b2a0a0c141152e092406e829d053e00b451386b3112e0d7c0608a3f0191050606e829d0dd603740a0817d01de1a1c38581a50d9505f614f847d057d05060be80dd053a03bc144821d028219c436c822b0d750506078865f0d161bb40a0873c82fb037414f80ef0cd61ad4357869f02ee1ada0a0c9fb139224aa06ec04b05560b6454780dd05460b64077824d0dfa09bc0a0842b0d961cc40be868682831b7c37b81410e1109361248a970237046c0c6423b8d420a7c36e422d856a23f2115c42b09ba281423341a5889203c42e740ef955e069204cc0ef0131074e0e985d4834b0694397421d80f61b5a0d2c1a5136a18bc18e41a58d96087414481a4843b087414f86aa841b11b410641a5952e27e406b8469150a069210ec6fd0b421b2a106c3bf08fd081e25685ee8403120c0fac2330c4d079e36286d883bf0bd416241a38c421bf20c6c5c5018106263c1886d015a1f4a0b9c263034504fe1468376827b028c1d941098212184206dc0130251032e00a887e80df0ba403740bb877e0e0a05bc1db05fe2ae40c6408d83b621344c1818c81130b7c4bb406f8bf20ffc4d389f0804b06243cb4013804a004c16a839700de1a1c4ea86510e621c7c39383ad0e1501be03780130ead01be23e807b004a004c30c82d908221bcc36589b5125e061416e8231064100960098757004a1c52032c2cb01110096012871508fa01ec24e801308be267c3654013811a004c38a404180021b2a009c08d0b56004c3654025859601ba009c059002604f451380250e3e1c9c0b9870a802711cc046801300ca28b42cc402580b202342cc8a2d133e0b5c096847300260aa4146806500820f7c15d8025017204fc00b86f303ea0d02032c12d016e0194001802b070102362ca87310636004c23e808d01ba01060ab80bb0081023616c82d50b2a0c8c192808d156e032c4da80da830b2b3435540db8ad21aac0c28acd11d5032e55e86ca811b0c6c50d803f88fa0372009c03f0196004c23e831b05aa036c0ef81e707fa02320efc47d03be0ff406e41df944e2b3435586fd0932286c50783d503bd036e16c832505aa0c6c0658013156e036c39841e78d52286c04640db88fa079c149856904020ff410380db024e1bc417886bc840f01ec33642018dde036c33b41e788fa1aac50d80dc835f10f452641738b06)))) (q (q (q (ReplayFast.packedGroup 6 0x704026805b009e05040b28147009a0704442404f88e6013c04c406780220a0c207825900bb0074068864d02f9013e2b28131021501361d3804d127a013a025c01d0251010625b801d0231008e0b282bd004500f601e81b4804705940b4807502150066232801902ee014a005c0430082004400585950046012c06c83990236001424a81c7022d012e021825103c5008e02180410022033c005859502aa008c0298041001616542aa83428047028c021832f036a03dc025802300e2019c053402389f2071a005c0410022002c02e804300450176020801100ba044403fc0430251017600580410022010c08b400b8082004403f804b02ce002c02180528017002c020807f0096043402e80cf010a1b9c11d86b90856044a042c04100fe012c00880d9010a154c04740858082004403f804b010a062c020801100fe012c06c800b00860be4302407f8082004403f825102ce02140c581650086014c291804104a2004406780430aaa15042a783a1023a03bc1da86e680ff0104008808f019e010c118807f030e0014323408f80820044046c043032d017e02183288017010400880cf0462010c02f807f030e001400583a880ff0044029816704a221743e0820310cd017e0be816300a5017602180410176004406782310146017401180df04a201fa011c15b0542008c2a9805f10f901760e5817d00ba0232042c041136a023c3658041019e02142ca80a3029e0272047c21d0d960104081875104de023c0fa80cf819e01060208714819f1a1c30e802d0086033c07e89b50d0a198416e872f0c361c9a067c13f0c3a087423680ce827f010c30e80bb043a00b4081c6cb09d61aaa05dc103136a04b4008866505fa02ec0ac8172808304fc020868681ab06843ad40418082016424e814b046a0b9c06a413f8082052c07e813f0e4e1c2c16f85830961052e0d3872e827f01cc02c899f0d0a0c2409f857a813f010c43e408b86f20eac172808b013e05340a58407051d072639481b48327064c17541c783aa00420dac9b101e106be139851e81ef105c07b41a780e600fa0cfc19f01e1069622c82c8834726c40cfc55300f5065e0cb802303ee07ca0cbc02310ba07f441a40ef90f21f240fe883a813f027c31385d10c2a17242018336810f021c29985371245021e48c852f123501be0cb879a80cb066403281a1115101960d3819880930f043984043810e010c38a82d50e160194024806f0d96288c0cf86690ea226fc137808e80cb01bc365806501dd01be3858049136a01960ef804900220b2c22281cc80931c54021c1a30612004c02180010d9601644cf86850af5010e0d182cb0086019402c86cb14de01ba021c1a30596010c23789e90d961bdc0838049125d068e14b804100b21aaa0cfc1a5033e068a0d2c6cb05aa2af20d1c6c309d61a9a0cfc6cb08de1aaa0cec65902a500be0ed802e831b0dbc379401180221bca0b9c1db02e5059e0ed81668317076c1ca418783b625b20bec1db089505de0ed83ee82e31024379416b83b60fa20b4c1db0a0105960ed85e88223076c088416383b6260a0a4c1db0e91051e0ed8284828b076c2b440d983b603620a0c1db147504f60ed8876826f076c493412b841e1bca092c1630de5048e10286f2823f0824379411b83b605a208cc1db02d504560ed825a8217076c0e84101848e1bca07fc1db0a1903e60ed81d681ef086437940f382ca1bca078c2110de503a612286f281cf1f040fc87cc805f059c01740df80220ec206ec12501ba067c0d087a281bb190c45a40d786a613b2067c70b13661b2a043c0130e5d017602e805280bf21040f2885680bb28e400c405380a6045202dc87904061f22026c695009a0ebc34a8400809b1d0c1df83d280930b74306403d8aaa01ea017c0d900f900b6017828905460a7c37586fd005a1cbc01e825500b21b2c228871f05ee137c043403d805e00b4397842b0e620a7c37e82a30dd61374500864f0bce016407c86ca805b00bc15180110de6004c016836d144e143439687310a2a13c438f85070666244c31f810a805f0044026826d0dd60164365803d0dfa0bcc0248731005e1cb421282068093089c3978255009a1bac01e86fd02e2016436582f300221bcc117826d005e1cb421084af052222a446489d3124900f64f6872d09521c7c211804d0dd601243c8811f007a1cba024c4a9009227b406b80e512920264397805b0e5901264f68049023e06bc06b872f0e5a12a402dc65d0e3d013600886f3049e113c02e805f009a072406784cf0a0612a4064805b1476051c0ee404d80ba004431f824f089e017c11e89390e3e249c24980e7009a05fc0648503035e0e9c385872f04de0e0a026c44f01ce1cb406b8007009a197439740cf80ba093c0da805a80bf071c2b681be807b00f402f871f09be07bc19983b7146102ee17e837a8133004c517407d83c20854379407b842e056c379406f80de0c3a017c0e7089e1bec21c847500fa1ccc0178375028a0c8c18b84ef0f4901ce2398013068d01a63d48187119d015e3ae876703421d3a029c05303fe07f43e640538f76080c41f40238f821f0c0f887ba80330a841ab83fa8023008c397801100d201ec00c82d90cc20b7435580730d9603f44da872706321bf200cc01900d20044124807b089e017416c832f0aea016c2ab8551038e) (ReplayFast.packedGroup 6 0x210c263883500a6032c05481bf0512135c282808d00560e9c29e86490bfe01142eb85db0bc217cc0ba86f9059a03ba022c15902b900ae3ba8027847202a200dc169016202bc05980c8802f04e453181c3019e290a007c169001e004c00b804d077603f40244017801e004c3a981690fa601fc08a80f10192031400b802b00c22524214801b070a220a007c16b001602243c180b90fa6030c007852310ae017c03680e90256020442085b506a216c444684ab0366212c3028223004e011444a84c901ad02e60b48893070e1f4a044c16b02d21f4c04483871125022605c88130306022408f8857045222540d88221109505ae05483c102d3221c0b3c00b00c905962c5807e8087010c000404d809a02a2058c7690eea02c406440af815e03220b1c971073905660c08012826f0f140544015802a000205fc473017d000609b80a9046e000200dc01b028902fe01c815880b302fc28840018d4a04dc02c80010d81056e2ad813c82b302fc24440a381460f9a0aac0a307c9026e051809a827b028c09e40c981921a1a061c0c30d0d03160628686821f043c343414d93261a1a030c0610d0d03a607486868123024434340b981721a1a037c06f0d0d017e02f809e81ff039c19640fb81fe03ea0a2c353067504e61b9871e82370f3c38f411986ce1c7a089c3690e3d043e1e8871e82070d8c38f40fd89ce1c7a030c0610e3d0396271871e81c30ce438f40df86ca1c7a067c4370e3d03061a6871e813b0d2c38f4075938213ea034c09d0f4d009603a80690342009205fc71f07b61a1a05ec3d90e3d02ee4348781015a1f3a05bc27304e102be3ba84c5015e1f02053c14d0ef1027648b83591221026605280ce8127286403e4079879a1c7a037c13f025a016c23a809900fe03c404e8a93012603f40aa8419073e0e94090871f017a0d543c280a7017e01e4037807a80f3027407e812d013203c4549841901260e7c02d847502aa04841d28355014e02fc03f80bd0e3e007403c806f871a01ba053c0130032044c0dd814a813b002c096809902421494109889480df0adc3c1404d90da221c29c888c805b0134016819900de1e2a044c38b013d0216044814480cf04b403f8017011d012e01480a880830dc438f402f847e090409c4013801600bc0098121022604fa017c02f021e04a2017c04b0252006403f80e101ca010452b8035005e0214073813308a6019c05d810304ee046a042c0ef05c216b2017c02f02d6032a025c013027e042c089404181be012c05a401981820062009c09908c20104099847308ee1194009809c8033029c343401380fe012c2e0816d0096004c23984bd0ec20062020c133026201fc05b804b00820464042807c82ab03c44e1414f8a22290a0a6c80f014a1f120a5c0cb0a1202d2028c0510e3d05261a4871e807310ec38f4011802200e20a3c0110321011e008804681130044044414580220cc20a1c0110af504fe0088714827b004412e413980221b8209bc0110dfd04a600882ac824300442ce411d80220c1202fc05f0fa5008e23a802282370044153411780220c0a08ac45908ca016a085c00b0b2d010e08580e6807b010c01e40d180860342011c04300450066021801880f3010c03c411380860c2a04ec043013904460218a8e821f010c17c410d80860d1a025c0430095042e02181a48207010c1eb40ff8086068a07dc043033d03e60218a40805f010c01740f780862162078c043062503be021818c81d7010c1de40e78086159206fc0430391036e021817080fb010c03e40d980861b1a065c04301ed031e0218344816b010c0da40a1808604e2047c04312f901ee021807a80a7010c42e401580860b02008c0150152004402981451125019e02181290286115405a4065802a1662026c065019500a60148921123e14bc47b4029814223e4295853511f5004e009808e804729040758128803304a41bf81428027004c07d84730046004423b81290286159409b80188047005401180db003a019a011c053002a00a40638473002603ec2b884bf0016008a014c0c708e6297c0098ad0804700540638a5f0022004c23b84f1005201340ad8023002100560218011002a014c068c0d110f6219c0fb87cc81a3034410180e681a321740fd87c28073114c22a8038819f200c400852b1009032e3cf89250f1101e6096838100f2050a05dc1af149102a60058730810f021c47c88fb0a5a23ca04ec0f1054a03da047c00b0e71021624a80f880eb230444e81950f1d019e26c812f0131017e0f5885680bb0fb4521405b8086050a029c011009f002c07f404d80be0054195402d83520e4200ac015002200b407f4015802200541928052805b005419280110aa6014a00ac325002a154c027801104a2059a00ac011005a01340db805b01520c94193831f005a013402d8067035606dc0dc8181002201d404281ed0572212400880cb004e0044184801500b9021602d8011064a00b41454075805a016c0f4801080cf06e400881e900220a2c00881ed11110176134827b0325016e192804b069e004200ac05b027a004400a812080b70054087404f822e0042026c32501bd00b618f832500220134016824f029204a402e83d6809b223c4b3831f064e0c940088115036e04a4033804d01c205f409b85d907ad0136027812902ca01741eb81470282)) (q (ReplayFast.packedGroup 5 0x118422e802b84f22b02014c01b0232044c000802101d200a401286ea8053006c0a681208043070c009401b800201fc00f801b00f600a407c80e703b21254010402988ea0512010c07f003e0cf200dc4b506790066099801788ea016a006c133025a0472000c017001a223c01084bd031e002c55180e700b603fc000812d023a048407a4017948612f4010833d00b201cc006812b0c6e008c0a7805100f2271400c400d897a008419e8a43001a016431b800d01d201f40218021097a063c5218053067a00a452b8091018200cc00b80e501fa04640908587010e02a200bc017029a006a014c637008600340748018803702a40908028801b010c01084bd031e290c029833d019e18dc02e801b02de048c0dc81ab009a00c40158a7502920034084803b01060112015c0a902aa012409c80350ef603044a48075005500c6018810d138900c602980cf08f2025c01180e70061013601084bd031e18dc521833d0086006c0dc805301f20132029c00901c62782026c073019e0034060813900f22714084804581ce045c36680a68037006c021ca43097a008419e863700a2008a014c525005100c60198001023a042c01880f480570264021401d82ae0134000805300e601144978105020e033420c8a1b00de295c08a8067003e0074050849b02fe017c005849708321044015814b027a06f40c2814280bf0484078805f0196004c2a581c280bf151c243404d80a601cc022892f020a041c0668419055e055c52b8141003a0134077804705ea2202029c07300a6011449786f50cb2007407d812080a724bc083812d018e034c07a8000808b24bc08280cd143604b40378157013600140474015808a0052026c07702c5011611682b30562235a021c825104214ac41140419282006201ac09d027100ae0548041078e028c034401b8036004c01580450086013405d803500be0344079812500c2014c05e833d00d6155c0c44061815a086c3de405f806a017c00d4035802600ac00d80a9009a02ec0218045006a03441e2812500c21f04433864107122182030c0ad0a5e1f3201ac0a907ea00d4120813e80a7002c029405f8aa20622029c121031100d64268223108500c61328009006a00c413080b7050d013600d8019091e0622021c01b00320624021839b0a8a13dc0494043802601140d6802b0176006c0c4804d0aa202a402f80190416014c426806d00c203dc021406d824e0acc06c800080c300cc13e813b02fd017e05685310f9501360098045035a04da022c01b0032023405a8071008a00cc077837d133e05fc2498189019615440a54045803202d400d81590026070c17180bb004e) (ReplayFast.packedGroup 4 0x2c00381550016003400d8001003e040c03d8077074a149c0028355067d007e0058009003b0abc090809f05a2057a008c00b000e05540088164802b206c3c780a50fc50046096801b01c2004420983f1012e054a008c3550002006c06f811302060464003800d02420384008812d058e0672008c39b012e02540258083027a004400e81c5050209fc00a401d84e609dc00ac01d0269004604184971585003600f800d0036046c090400d801a2a4403f400d801a007c00d8103002e118c00883a4801b008400d801f0236001c09e811f07da044c04f84790232040c06f800100460714012801702620034099812f06fa00542748563016e099a012c4750219008e01980228043006c00f811b096a00040a5401f8036044c00381550aaa154408c8001134200f4038809b00660082009c90b121e14ac4864011896a1232004c00700360464089800103020044003801b0232040c08980df00020024000801b022604640cd802d0302001c08180df015208fc015875f0eaa06843a3401182a2056c0124009830204f42ad80dd00ae00ac3b280d50e99001e00d810f029a040c08980df000201bc03f801f0052001c07480410169001e0098011000e29340a3804710e9001e03f817902f6001c004803709a60f84076808f08ba0582008c01100b6))) (q (q (ReplayFast.packedGroup 3 0x14a40aa40058a52036a001c5290275000600d8001017a037c23980650915000600181110002001c00580a9027a00bc0948121028e23b2000c0010036044c0818119000e0034001847507da032c03d810102aa00140e28023002e11e423184650266018c1d240058006000400680cb0202044400380030036055423c80a90002003403d847507da046408180df0d0a02ac00c802501d60214090801280070594005801b094204640008005000604844604005800a002c054800d000e006c08980010242231429588c70d920052002c4a700070014008800700160034004800100f601c41be8003067e125400e81d8800b) (ReplayFast.packedGroup 2 0x1f4c00780010019003e027801106d500361c488828017003c0b5800b017e042a005c00d02d10026006800902d1001e0058006802f009c4364007800e05a2004c0090151001e00380a8802b01540544005800a02a2001c0030151004e28c80a88023141c054400d877202a2005c3c10151002629480a2800f)) (q (ReplayFast.packedGroup 1 0x439786cb00061c9a002c4730072059c2454003811604fa000c00b00f2043c085800f0002000c00b812b000a004c44a40018016043c03c810b1126) (ReplayFast.packedGroup 0 0xc039806f00120002001c03f0e5e000400a86ca80030014000800700de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14954 : (runProg 6 (evenMask 217) (s14954,get4 s14954 0) p14954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h63 h64 h70 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4461 u26 26) u62 62) u90 90) u126 126)
  have u81 := (R (R (R (R Z4462 u26 26) u62 62) u90 90) u126 126)
  have u33 := (R (R (R (R Z4463 u26 26) u62 62) u90 90) u126 126)
  have u97 := (R (R (R (R Z4464 u26 26) u62 62) u90 90) u126 126)
  have u23 := (R (R (R (R (R Z5519 u26 26) u62 62) u87 87) u90 90) u126 126)
  have u38 := (R (R (R (R (R Z5630 u26 26) u62 62) u90 90) u102 102) u126 126)
  have u60 := (R (R (R (R (R Z5650 u26 26) u62 62) u90 90) u124 124) u126 126)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s14954 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z7022 u70 70),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1114,Z2206,Z3620⟩,⟨⟨(R Z268 u14 14),(R (R (R Z7376 u16 16) u64 64) u80 80),(R Z268 u14 14),(R Z268 u14 14)⟩,Z1404,(R (R Z2457 u16 16) u47 47),(R (R Z4832 u26 26) u90 90)⟩,⟨⟨(R u107 Z548 107),Z7749,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1610,(R u113 Z2725 113),(R (R Z5599 u26 26) u90 90)⟩,⟨Z989,(R u38 Z1949 38),(R u63 (R u45 Z3119 45) 63),(R (R Z6776 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7158,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u23 Z1160 23),(R u43 Z2243 43),Z3721⟩,⟨⟨(R Z352 u87 87),Z7413,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1447,Z2522,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R Z613 u80 80),(R Z7847 u64 64),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1662,(R (R Z2835 u87 87) u127 127),(R (R Z5632 u26 26) u90 90)⟩,⟨Z1005,Z2046,Z3317,Z6844⟩⟩,⟨⟨⟨Z159,(R (R (R Z7306 u16 16) u64 64) u80 80),Z159,Z159⟩,Z1221,(R u45 Z2299 45),Z3823⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z7482 u64 64),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,Z1513,(R u49 Z2576 49),(R (R Z5236 u26 26) u90 90)⟩,⟨(R (R u78 Z720 78) u80 80),Z1784,Z2870,Z5807⟩,⟨Z1037,(R u38 Z2065 38),Z3417,(R (R (R Z6920 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨Z186,(R (R Z7336 u16 16) u80 80),Z186,Z186⟩,(R (R Z1301 u81 81) u90 90),(R u109 Z2324 109),Z3881⟩,⟨⟨(R u78 Z486 78),Z7620,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u23 Z1577 23),Z2651,(R (R Z5342 u26 26) u90 90)⟩,⟨(R Z906 u17 17),Z1863,(R u113 Z2924 113),Z6476⟩,⟨Z1098,(R Z2096 u102 102),Z3498,(R Z6943 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7028 u70 70),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1125,(R (R (R u43 Z2225 43) u47 47) u59 59),Z3653⟩,⟨⟨(R u23 Z310 23),(R (R Z7388 u16 16) u80 80),(R u23 Z310 23),(R u23 Z310 23)⟩,Z1413,(R Z2483 u80 80),(R (R Z4847 u62 62) u126 126)⟩,⟨⟨(R u107 Z558 107),Z7808,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1625,(R (R Z2781 u102 102) u126 126),(R (R Z5604 u26 26) u90 90)⟩,⟨Z993,(R u38 Z1962 38),(R (R Z3153 u126 126) u127 127),Z6783⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7164,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u23 Z1164 23),(R u43 Z2247 43),Z3759⟩,⟨⟨Z359,Z7424,Z359,Z359⟩,(R (R Z1462 u90 90) u124 124),(R u49 Z2528 49),(R (R Z4987 u26 26) u90 90)⟩,⟨Z618,(R Z1672 u80 80),Z2840,(R (R Z5638 u26 26) u90 90)⟩,⟨Z1009,(R u38 Z2050 38),Z3328,(R Z6877 u64 64)⟩⟩,⟨⟨⟨Z172,(R (R Z7316 u16 16) u80 80),Z172,Z172⟩,Z1241,(R u45 Z2307 45),Z3832⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z7502,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,Z1517,(R u113 Z2602 113),(R (R Z5243 u26 26) u90 90)⟩,⟨(R (R Z747 u16 16) u47 47),(R u107 Z1815 107),Z2876,Z5984⟩,⟨Z1041,Z2069,Z3437,(R (R (R Z6926 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨Z191,(R (R Z7340 u16 16) u80 80),Z191,Z191⟩,Z1365,Z2329,Z3885⟩,⟨⟨Z500,Z7647,Z500,Z500⟩,(R u63 Z1582 63),(R Z2675 u124 124),(R (R Z5348 u26 26) u90 90)⟩,⟨(R (R Z931 u81 81) u90 90),Z1876,(R u60 Z2949 60),(R (R (R Z6715 u16 16) u70 70) u80 80)⟩,⟨Z1102,(R u45 (R u43 Z2103 43) 45),Z3575,(R Z6962 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7062 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1142 u70 70),(R u107 Z2230 107),Z3682⟩,⟨⟨Z333,(R (R Z7393 u16 16) u80 80),Z333,Z333⟩,(R u60 Z1422 60),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z4872⟩,⟨⟨(R Z588 u16 16),(R Z7822 u64 64),(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1649 u16 16) u64 64),(R (R Z2786 u102 102) u126 126),(R (R Z5611 u26 26) u90 90)⟩,⟨Z997,(R Z2017 u47 47),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z6794⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7293 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z1204 23),(R u43 Z2251 43),Z3763⟩,⟨⟨Z369,Z7448,Z369,Z369⟩,Z1467,(R u113 Z2552 113),(R (R Z5027 u62 62) u126 126)⟩,⟨(R u109 (R u78 Z653 78) 109),Z1731,Z2847,(R (R (R (R Z5648 u26 26) u62 62) u90 90) u126 126)⟩,⟨Z1021,Z2054,Z3353,(R Z6895 u70 70)⟩⟩,⟨⟨⟨Z177,(R (R Z7325 u16 16) u80 80),Z177,Z177⟩,Z1245,(R (R u45 Z2312 45) u47 47),Z3860⟩,⟨⟨(R u65 Z440 65),Z7568,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1544 u14 14) u26 26) u62 62),(R u113 Z2614 113),Z5270⟩,⟨Z767,(R Z1833 u97 97),Z2880,(R (R Z6278 u16 16) u80 80)⟩,⟨(R (R Z1089 u81 81) u87 87),Z2082,Z3464,(R (R (R Z6930 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7357 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1389,(R u109 Z2356 109),(R (R Z4782 u62 62) u126 126)⟩,⟨⟨(R u43 Z519 43),(R Z7666 u64 64),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u63 Z1588 63),(R Z2679 u124 124),(R (R Z5432 u26 26) u90 90)⟩,⟨(R u23 Z941 23),Z1887,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z6765 u16 16) u80 80)⟩,⟨Z1106,(R u109 (R u107 Z2141 107) 109),Z3601,(R Z6968 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7079,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1147 u70 70),(R u107 Z2239 107),Z3708⟩,⟨⟨(R Z347 u87 87),Z7399,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u60 Z1433 60),(R u113 Z2511 113),Z4894⟩,⟨⟨Z594,(R Z7839 u64 64),Z594,Z594⟩,Z1653,(R u63 (R u23 Z2796 23) 63),(R (R Z5619 u26 26) u90 90)⟩,⟨Z1001,Z2029,(R (R (R Z3312 u124 124) u126 126) u127 127),Z6819⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7298 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z1211 23),(R u107 Z2272 107),Z3793⟩,⟨⟨Z385,Z7457,Z385,Z385⟩,Z1490,(R u113 Z2556 113),(R (R Z5195 u26 26) u90 90)⟩,⟨(R u109 Z660 109),Z1773,Z2859,(R (R Z5736 u62 62) u126 126)⟩,⟨Z1028,(R u38 Z2061 38),Z3380,(R (R (R Z6901 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨Z181,(R (R Z7332 u16 16) u80 80),Z181,Z181⟩,(R Z1249 u87 87),(R u109 Z2316 109),Z3866⟩,⟨⟨Z463,Z7593,Z463,Z463⟩,(R u78 Z1559 78),(R u60 Z2633 60),(R (R Z5308 u62 62) u126 126)⟩,⟨(R Z775 u80 80),Z1853,Z2884,Z6332⟩,⟨(R (R Z1094 u81 81) u87 87),Z2092,Z3491,(R Z6936 u70 70)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z7364 u16 16) u80 80),(R Z244 u70 70),(R Z244 u70 70)⟩,Z1394,(R u109 (R u107 Z2419 107) 109),(R (R Z4827 u26 26) u90 90)⟩,⟨⟨(R u43 Z531 43),(R Z7684 u64 64),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u63 (R u23 Z1592 23) 63),(R u113 Z2714 113),(R (R Z5588 u26 26) u90 90)⟩,⟨(R (R Z983 u81 81) u87 87),(R u45 (R u38 Z1892 38) 45),(R u60 Z3067 60),(R (R Z6771 u16 16) u80 80)⟩,⟨Z1110,Z2196,Z3614,(R Z6996 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7023 u70 70),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1115,(R u43 Z2212 43),Z3633⟩,⟨⟨Z300,(R (R (R Z7382 u16 16) u64 64) u80 80),Z300,Z300⟩,Z1407,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z4833 u26 26) u90 90)⟩,⟨⟨(R u107 Z551 107),Z7759,(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z1619 u87 87),(R u113 Z2726 113),(R (R Z5601 u26 26) u90 90)⟩,⟨Z990,(R u38 Z1955 38),(R u63 (R u45 Z3121 45) 63),(R (R (R Z6778 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R Z87 u70 70),Z7159,(R Z87 u70 70),(R Z87 u70 70)⟩,(R u23 Z1161 23),(R u43 Z2244 43),Z3735⟩,⟨⟨Z353,Z7414,Z353,Z353⟩,Z1456,(R u49 Z2523 49),(R (R Z4979 u26 26) u90 90)⟩,⟨⟨(R Z614 u80 80),(R Z7850 u64 64),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1664,(R Z2836 u87 87),(R (R Z5633 u26 26) u90 90)⟩,⟨Z1006,Z2047,Z3319,(R Z6847 u64 64)⟩⟩,⟨⟨⟨Z160,(R (R Z7308 u16 16) u80 80),Z160,Z160⟩,Z1238,(R u45 Z2300 45),Z3826⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z7483,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,Z1514,(R u49 Z2578 49),(R (R Z5237 u26 26) u90 90)⟩,⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R u43 Z1789 43),Z2872,Z5843⟩,⟨Z1038,Z2066,Z3418,(R (R (R Z6923 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨Z187,(R (R Z7337 u16 16) u80 80),Z187,Z187⟩,(R (R Z1304 u81 81) u90 90),(R u109 Z2326 109),Z3882⟩,⟨⟨(R u78 Z492 78),Z7623,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u63 Z1579 63),Z2664,(R (R Z5343 u26 26) u90 90)⟩,⟨Z921,Z1864,(R u113 Z2934 113),(R Z6649 u64 64)⟩,⟨Z1099,(R Z2098 u102 102),Z3503,(R (R Z6945 u64 64) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7033 u64 64) u70 70),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1128,(R u107 Z2226 107),Z3654⟩,⟨⟨(R u23 Z320 23),(R (R Z7389 u16 16) u80 80),(R u23 Z320 23),(R u23 Z320 23)⟩,Z1419,(R Z2484 u80 80),(R (R Z4857 u62 62) u126 126)⟩,⟨⟨Z559,(R Z7811 u64 64),Z559,Z559⟩,Z1636,(R Z2782 u126 126),(R (R (R (R Z5606 u26 26) u62 62) u90 90) u126 126)⟩,⟨Z994,(R u38 Z1964 38),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z6788⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7175 u16 16) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z1167 23),(R u60 (R u43 Z2248 43) 60),Z3760⟩,⟨⟨Z360,Z7425,Z360,Z360⟩,(R (R Z1463 u90 90) u124 124),(R u113 Z2549 113),(R (R (R (R Z4989 u26 26) u62 62) u90 90) u126 126)⟩,⟨(R u45 Z634 45),(R Z1674 u80 80),Z2841,(R (R Z5639 u26 26) u90 90)⟩,⟨Z1016,(R u38 Z2051 38),Z3339,(R (R (R Z6885 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨Z173,(R (R (R Z7319 u16 16) u64 64) u80 80),Z173,Z173⟩,Z1242,(R u45 Z2309 45),Z3848⟩,⟨⟨(R u1 Z414 1),Z7507,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1519,(R u113 Z2603 113),(R (R (R (R Z5245 u26 26) u62 62) u90 90) u126 126)⟩,⟨(R (R Z748 u16 16) u47 47),(R u107 Z1818 107),Z2877,Z6012⟩,⟨Z1042,Z2074,Z3439,(R (R (R Z6927 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7341 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1383 u59 59),(R u45 Z2330 45),(R (R Z4749 u62 62) u126 126)⟩,⟨⟨(R u78 Z503 78),Z7648,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1584,(R Z2676 u124 124),(R (R (R (R Z5350 u26 26) u62 62) u90 90) u126 126)⟩,⟨(R Z932 u81 81),Z1882,(R u60 Z2960 60),(R (R Z6732 u16 16) u80 80)⟩,⟨Z1103,(R u45 (R u43 Z2114 43) 45),Z3578,(R Z6965 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1144 u70 70),(R u107 Z2234 107),Z3683⟩,⟨⟨Z335,(R (R (R Z7394 u16 16) u64 64) u80 80),Z335,Z335⟩,(R u60 Z1423 60),(R u113 Z2506 113),(R (R Z4874 u62 62) u126 126)⟩,⟨⟨Z589,Z7823,Z589,Z589⟩,(R (R Z1650 u16 16) u64 64),Z2787,(R (R Z5612 u26 26) u90 90)⟩,⟨Z998,(R Z2018 u47 47),(R u63 (R (R Z3237 u47 47) u59 59) 63),Z6796⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7294 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z1208 23),(R u60 (R u43 Z2252 43) 60),Z3764⟩,⟨⟨Z372,Z7449,Z372,Z372⟩,Z1468,(R u113 Z2553 113),Z5042⟩,⟨(R u109 (R u78 Z654 78) 109),(R u38 Z1742 38),Z2850,Z5657⟩,⟨Z1022,Z2057,Z3357,(R Z6896 u70 70)⟩⟩,⟨⟨⟨Z178,(R (R Z7328 u16 16) u80 80),Z178,Z178⟩,Z1246,(R u109 Z2313 109),Z3861⟩,⟨⟨(R u65 Z446 65),Z7569,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1547,(R u113 Z2616 113),(R (R Z5275 u62 62) u126 126)⟩,⟨(R Z772 u80 80),Z1837,Z2881,(R (R (R Z6292 u16 16) u64 64) u80 80)⟩,⟨(R (R Z1090 u81 81) u87 87),Z2083,Z3465,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7358 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1390,(R u109 (R u78 Z2359 78) 109),Z4790⟩,⟨⟨(R u43 Z522 43),(R Z7677 u64 64),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u23 Z1589 23),(R Z2680 u124 124),(R (R (R (R Z5441 u26 26) u62 62) u90 90) u126 126)⟩,⟨(R u23 Z954 23),Z1888,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z6766 u16 16) u80 80)⟩,⟨Z1107,Z2155,Z3602,(R Z6972 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7081 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u23 Z1155 23),(R u107 Z2240 107),Z3712⟩,⟨⟨(R Z349 u87 87),Z7406,(R Z349 u87 87),(R Z349 u87 87)⟩,(R Z1434 u26 26),(R u113 Z2512 113),(R (R Z4924 u26 26) u90 90)⟩,⟨⟨Z605,(R Z7841 u64 64),Z605,Z605⟩,Z1655,(R u23 Z2797 23),(R (R Z5620 u26 26) u90 90)⟩,⟨Z1002,Z2032,(R (R (R Z3313 u124 124) u126 126) u127 127),Z6824⟩⟩,⟨⟨⟨Z139,(R (R Z7301 u16 16) u80 80),Z139,Z139⟩,Z1215,(R u107 Z2273 107),Z3794⟩,⟨⟨Z386,(R Z7467 u64 64),Z386,Z386⟩,Z1494,(R u113 Z2557 113),(R (R Z5206 u62 62) u126 126)⟩,⟨(R u78 Z703 78),(R (R Z1779 u97 97) u102 102),(R Z2865 u64 64),(R (R Z5741 u62 62) u126 126)⟩,⟨Z1029,(R u38 Z2062 38),Z3392,(R (R (R Z6917 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨Z182,(R (R Z7333 u16 16) u80 80),Z182,Z182⟩,(R Z1250 u87 87),(R u109 Z2317 109),Z3868⟩,⟨⟨Z474,Z7601,Z474,Z474⟩,(R (R Z1567 u90 90) u126 126),(R u60 Z2645 60),(R (R Z5314 u26 26) u90 90)⟩,⟨Z883,Z1856,Z2886,(R Z6346 u64 64)⟩,⟨Z1095,Z2093,Z3493,(R Z6937 u70 70)⟩⟩,⟨⟨⟨(R u38 Z251 38),(R (R Z7366 u16 16) u80 80),(R u38 Z251 38),(R u38 Z251 38)⟩,Z1395,(R u109 (R u107 Z2421 107) 109),(R (R Z4828 u26 26) u90 90)⟩,⟨⟨(R u107 Z542 107),(R Z7686 u64 64),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1599,(R u113 Z2718 113),(R (R Z5594 u26 26) u90 90)⟩,⟨(R (R Z984 u81 81) u87 87),(R u45 Z1910 45),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z6773 u16 16) u80 80)⟩,⟨Z1111,Z2202,Z3616,(R Z6997 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7024 u70 70),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1122,(R u43 Z2214 43),Z3642⟩,⟨⟨(R u23 Z308 23),(R (R Z7384 u16 16) u80 80),(R u23 Z308 23),(R u23 Z308 23)⟩,Z1408,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z4834 u26 26) u90 90)⟩,⟨⟨(R u107 Z556 107),(R Z7762 u64 64),(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R Z1622 u87 87) u127 127),Z2734,(R (R Z5602 u26 26) u90 90)⟩,⟨Z991,(R u38 Z1956 38),(R u109 Z3150 109),Z6779⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7160,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u23 Z1162 23),(R u60 (R u43 Z2245 43) 60),Z3756⟩,⟨⟨Z354,Z7417,Z354,Z354⟩,(R Z1460 u90 90),(R u49 Z2524 49),(R (R Z4980 u26 26) u90 90)⟩,⟨(R Z616 u80 80),Z1666,(R (R Z2837 u87 87) u127 127),(R (R Z5634 u26 26) u90 90)⟩,⟨Z1007,Z2048,Z3323,(R Z6862 u64 64)⟩⟩,⟨⟨⟨Z164,(R (R Z7310 u16 16) u80 80),Z164,Z164⟩,Z1239,(R u45 Z2301 45),Z3829⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z7485 u64 64),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,Z1515,(R u49 Z2579 49),(R (R Z5238 u26 26) u90 90)⟩,⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R u43 Z1802 43),Z2874,Z5972⟩,⟨Z1039,Z2067,Z3432,(R (R (R Z6924 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨Z189,(R (R Z7338 u16 16) u80 80),Z189,Z189⟩,(R (R Z1305 u81 81) u90 90),(R u109 Z2327 109),Z3883⟩,⟨⟨(R u78 Z496 78),Z7627,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u23 Z1580 23),Z2670,(R (R Z5345 u26 26) u90 90)⟩,⟨Z922,Z1874,(R u113 Z2937 113),(R Z6686 u64 64)⟩,⟨Z1100,(R Z2099 u102 102),Z3561,(R Z6959 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z7056 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1132,(R u107 Z2228 107),Z3672⟩,⟨⟨Z328,(R (R (R Z7391 u16 16) u64 64) u80 80),Z328,Z328⟩,(R u60 Z1420 60),(R Z2485 u80 80),Z4861⟩,⟨⟨Z565,(R Z7814 u64 64),Z565,Z565⟩,(R Z1647 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z5608 u26 26) u90 90)⟩,⟨Z995,(R u38 Z1965 38),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z6789⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7176 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1201,(R u43 Z2249 43),Z3761⟩,⟨⟨Z365,Z7429,Z365,Z365⟩,(R (R Z1465 u90 90) u124 124),(R u113 Z2550 113),(R (R Z5000 u62 62) u126 126)⟩,⟨(R u109 (R u78 Z648 78) 109),(R Z1675 u80 80),Z2843,(R (R (R (R Z5641 u26 26) u62 62) u90 90) u126 126)⟩,⟨Z1019,(R u38 Z2052 38),Z3351,(R Z6886 u70 70)⟩⟩,⟨⟨⟨Z175,(R (R Z7320 u16 16) u80 80),Z175,Z175⟩,Z1243,(R u45 Z2310 45),Z3854⟩,⟨⟨(R u65 Z434 65),Z7526,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1540 u14 14) u26 26),(R u113 Z2604 113),Z5247⟩,⟨(R (R Z749 u16 16) u47 47),(R u107 Z1819 107),Z2878,(R Z6026 u64 64)⟩,⟨(R u23 Z1044 23),Z2080,Z3460,(R (R (R Z6928 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1385 u59 59),(R u45 (R u38 Z2331 38) 45),(R (R Z4771 u26 26) u90 90)⟩,⟨⟨(R Z509 u90 90),(R Z7651 u64 64),(R Z509 u90 90),(R Z509 u90 90)⟩,(R u63 Z1585 63),Z2677,(R (R Z5371 u62 62) u126 126)⟩,⟨(R (R Z933 u81 81) u90 90),Z1885,(R (R Z2971 u26 26) u62 62),Z6743⟩,⟨Z1104,(R u109 (R u107 Z2129 107) 109),Z3585,(R Z6966 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7076,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1145 u70 70),(R u107 Z2237 107),Z3684⟩,⟨⟨Z341,(R (R (R Z7396 u16 16) u64 64) u80 80),Z341,Z341⟩,(R u60 Z1431 60),(R u113 Z2507 113),Z4884⟩,⟨⟨(R Z590 u16 16),Z7834,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1651 u16 16) u64 64),Z2790,(R (R (R (R Z5615 u26 26) u62 62) u90 90) u126 126)⟩,⟨Z999,(R Z2020 u47 47),Z3310,Z6801⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7295 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u23 Z1209 23),(R u107 Z2269 107),Z3765⟩,⟨⟨(R Z377 u16 16),(R Z7452 u64 64),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1471,(R u113 Z2554 113),(R (R Z5049 u62 62) u126 126)⟩,⟨(R u109 Z657 109),(R Z1755 u33 33),Z2853,(R (R Z5661 u62 62) u126 126)⟩,⟨Z1025,Z2058,Z3375,(R Z6897 u70 70)⟩⟩,⟨⟨⟨Z179,(R (R Z7330 u16 16) u80 80),Z179,Z179⟩,Z1247,(R u109 Z2314 109),Z3863⟩,⟨⟨Z455,Z7574,Z455,Z455⟩,(R u78 Z1548 78),(R u113 Z2617 113),(R (R Z5283 u62 62) u126 126)⟩,⟨(R Z773 u80 80),Z1843,Z2882,Z6302⟩,⟨(R (R Z1091 u81 81) u87 87),Z2084,Z3467,(R Z6933 u70 70)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1392,(R u109 (R u78 Z2362 78) 109),Z4792⟩,⟨⟨(R u43 Z525 43),Z7678,(R u43 Z525 43),(R u43 Z525 43)⟩,(R u63 (R u23 Z1590 23) 63),(R u49 Z2688 49),Z5477⟩,⟨(R Z960 u17 17),Z1889,(R u107 Z3041 107),(R (R Z6767 u16 16) u80 80)⟩,⟨Z1108,Z2175,Z3604,(R Z6973 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z7101,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u23 Z1158 23),(R u107 Z2241 107),Z3716⟩,⟨⟨(R Z350 u87 87),(R Z7410 u64 64),(R Z350 u87 87),(R Z350 u87 87)⟩,Z1444,(R u113 Z2515 113),Z4930⟩,⟨⟨Z607,Z7843,Z607,Z607⟩,Z1658,(R u63 (R u23 Z2807 23) 63),(R (R Z5621 u26 26) u90 90)⟩,⟨Z1003,Z2043,(R (R Z3315 u124 124) u127 127),Z6839⟩⟩,⟨⟨⟨Z141,(R (R Z7302 u16 16) u80 80),Z141,Z141⟩,Z1217,(R u107 Z2275 107),Z3799⟩,⟨⟨Z389,Z7476,Z389,Z389⟩,Z1506,(R u113 Z2558 113),(R (R Z5209 u26 26) u90 90)⟩,⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z1780 u97 97) u102 102),(R Z2866 u64 64),(R (R Z5748 u62 62) u126 126)⟩,⟨Z1033,(R u38 Z2063 38),Z3395,(R (R (R Z6918 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨Z184,(R (R Z7334 u16 16) u80 80),Z184,Z184⟩,(R Z1252 u87 87),(R u109 Z2321 109),Z3875⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z7611 u64 64),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1572,(R u60 Z2646 60),(R (R Z5340 u26 26) u90 90)⟩,⟨(R (R Z904 u17 17) u26 26),Z1858,(R u49 Z2902 49),(R Z6348 u64 64)⟩,⟨Z1096,Z2094,Z3495,(R Z6941 u70 70)⟩⟩,⟨⟨⟨(R u38 Z260 38),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u38 Z260 38),(R u38 Z260 38)⟩,Z1397,Z2435,(R (R Z4829 u26 26) u90 90)⟩,⟨⟨(R u107 Z545 107),(R Z7711 u64 64),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1601,(R u113 Z2719 113),(R (R (R (R Z5596 u26 26) u62 62) u90 90) u126 126)⟩,⟨(R (R Z985 u81 81) u87 87),(R u109 Z1931 109),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R Z6774 u16 16) u80 80)⟩,⟨Z1112,Z2203,Z3618,(R Z7004 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z7027 u70 70),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1123,(R u43 Z2223 43),Z3649⟩,⟨⟨Z309,(R (R (R Z7387 u16 16) u64 64) u80 80),Z309,Z309⟩,Z1411,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R (R Z4836 u26 26) u62 62) u90 90) u126 126)⟩,⟨⟨(R u107 Z557 107),Z7787,(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R Z1624 u87 87) u127 127),(R u38 Z2750 38),(R (R Z5603 u26 26) u90 90)⟩,⟨Z992,(R u38 Z1959 38),(R u109 Z3151 109),Z6781⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7163,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u23 Z1163 23),(R u43 Z2246 43),Z3758⟩,⟨⟨Z356,Z7419,Z356,Z356⟩,(R (R Z1461 u90 90) u124 124),(R u49 Z2526 49),(R (R Z4981 u26 26) u90 90)⟩,⟨(R Z617 u80 80),Z1669,(R (R Z2838 u87 87) u127 127),(R (R (R (R Z5636 u26 26) u62 62) u90 90) u126 126)⟩,⟨Z1008,Z2049,Z3326,(R Z6873 u64 64)⟩⟩,⟨⟨⟨Z165,(R (R Z7315 u16 16) u80 80),Z165,Z165⟩,Z1240,(R u45 Z2306 45),Z3830⟩,⟨⟨(R Z404 u80 80),(R Z7487 u64 64),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1516,(R u49 Z2588 49),(R (R Z5240 u26 26) u90 90)⟩,⟨Z724,(R Z1807 u33 33),Z2875,Z5982⟩,⟨Z1040,Z2068,Z3434,(R (R (R Z6925 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨Z190,(R (R Z7339 u16 16) u80 80),Z190,Z190⟩,(R Z1306 u81 81),(R u109 Z2328 109),Z3884⟩,⟨⟨(R u78 Z498 78),Z7644,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u63 (R u23 Z1581 23) 63),Z2673,(R (R Z5347 u26 26) u90 90)⟩,⟨(R (R Z930 u81 81) u90 90),Z1875,Z2946,(R Z6688 u64 64)⟩,⟨Z1101,(R Z2101 u102 102),Z3572,(R Z6961 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7060 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1134,(R u107 Z2229 107),Z3680⟩,⟨⟨Z331,(R (R Z7392 u16 16) u80 80),Z331,Z331⟩,Z1421,(R Z2486 u80 80),Z4871⟩,⟨⟨Z579,(R Z7816 u64 64),Z579,Z579⟩,(R (R Z1648 u16 16) u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z5610 u26 26) u90 90)⟩,⟨Z996,Z2006,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z6792 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7184 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u23 Z1202 23),(R u60 (R u43 Z2250 43) 60),Z3762⟩,⟨⟨Z366,Z7430,Z366,Z366⟩,Z1466,(R u113 Z2551 113),(R (R Z5010 u62 62) u126 126)⟩,⟨(R u109 (R u78 Z651 78) 109),(R Z1677 u80 80),Z2844,(R (R (R (R Z5645 u26 26) u62 62) u90 90) u126 126)⟩,⟨Z1020,(R u38 Z2053 38),Z3352,(R Z6888 u70 70)⟩⟩,⟨⟨⟨Z176,(R (R Z7323 u16 16) u80 80),Z176,Z176⟩,Z1244,(R u45 Z2311 45),Z3858⟩,⟨⟨(R u65 Z437 65),(R Z7560 u64 64),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1542 u14 14) u26 26) u62 62),(R u113 Z2605 113),(R (R Z5266 u62 62) u126 126)⟩,⟨(R Z750 u47 47),(R u107 Z1828 107),Z2879,(R Z6028 u64 64)⟩,⟨Z1076,Z2081,Z3463,(R (R (R Z6929 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1387,(R u45 (R u38 Z2334 38) 45),Z4774⟩,⟨⟨Z512,Z7656,Z512,Z512⟩,(R u63 (R u23 Z1587 23) 63),(R Z2678 u124 124),(R (R Z5431 u26 26) u90 90)⟩,⟨(R (R Z934 u81 81) u90 90),Z1886,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z6764 u16 16) u80 80)⟩,⟨Z1105,(R u109 (R u107 Z2140 107) 109),Z3591,(R Z6967 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z7078,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1146 u70 70),(R u107 Z2238 107),Z3696⟩,⟨⟨Z344,(R (R (R Z7397 u16 16) u64 64) u80 80),Z344,Z344⟩,(R u60 Z1432 60),(R u113 Z2508 113),Z4885⟩,⟨⟨Z593,(R Z7836 u64 64),Z593,Z593⟩,Z1652,(R u63 Z2795 63),(R (R Z5618 u26 26) u90 90)⟩,⟨Z1000,(R Z2022 u47 47),(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z6805 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7297 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u23 Z1210 23),(R u107 Z2270 107),Z3774⟩,⟨⟨(R Z378 u16 16),Z7456,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1477,(R u113 Z2555 113),(R (R Z5052 u62 62) u126 126)⟩,⟨(R u109 Z659 109),Z1772,Z2856,(R (R Z5723 u62 62) u126 126)⟩,⟨Z1027,(R u38 Z2060 38),Z3378,(R Z6898 u70 70)⟩⟩,⟨⟨⟨Z180,(R (R (R Z7331 u16 16) u64 64) u80 80),Z180,Z180⟩,(R Z1248 u87 87),(R u109 Z2315 109),Z3864⟩,⟨⟨Z459,(R Z7587 u64 64),Z459,Z459⟩,(R u78 Z1553 78),Z2628,(R (R Z5305 u62 62) u126 126)⟩,⟨(R Z774 u80 80),Z1847,Z2883,Z6304⟩,⟨(R Z1093 u81 81),Z2085,Z3488,(R Z6934 u70 70)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7362 u16 16) u80 80),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1393,(R u109 (R u107 Z2409 107) 109),(R (R Z4826 u26 26) u90 90)⟩,⟨⟨(R u43 Z530 43),(R Z7681 u64 64),(R u43 Z530 43),(R u43 Z530 43)⟩,(R u63 Z1591 63),(R u113 Z2708 113),(R (R Z5587 u26 26) u90 90)⟩,⟨Z970,Z1890,(R (R Z3047 u124 124) u127 127),(R (R Z6769 u16 16) u80 80)⟩,⟨Z1109,Z2177,Z3613,(R Z6978 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z7103,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u23 Z1159 23),Z2242,Z3719⟩,⟨⟨(R Z351 u87 87),Z7411,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1445,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨(R Z612 u80 80),(R Z7845 u64 64),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1660,(R Z2834 u127 127),(R (R (R (R Z5623 u26 26) u62 62) u90 90) u126 126)⟩,⟨Z1004,Z2044,(R (R Z3316 u124 124) u126 126),Z6843⟩⟩,⟨⟨⟨Z158,(R (R Z7303 u16 16) u80 80),Z158,Z158⟩,Z1220,(R u107 Z2277 107),Z3800⟩,⟨⟨Z398,Z7479,Z398,Z398⟩,Z1507,Z2574,(R (R Z5235 u26 26) u90 90)⟩,⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z1782 u97 97) u102 102),Z2869,(R (R Z5759 u62 62) u126 126)⟩,⟨Z1036,(R u38 Z2064 38),Z3399,(R (R (R Z6919 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨Z185,(R (R Z7335 u16 16) u80 80),Z185,Z185⟩,(R (R Z1279 u17 17) u26 26),(R u109 Z2323 109),Z3880⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z7618,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R u63 Z1576 63),(R u60 Z2648 60),(R (R Z5341 u26 26) u90 90)⟩,⟨(R (R Z905 u17 17) u26 26),Z1862,(R u113 Z2921 113),Z6474⟩,⟨Z1097,Z2095,Z3496,(R Z6942 u70 70)⟩⟩,⟨⟨⟨(R u38 Z263 38),(R (R Z7373 u16 16) u80 80),(R u38 Z263 38),(R u38 Z263 38)⟩,Z1401,(R (R Z2456 u47 47) u64 64),(R (R Z4831 u26 26) u90 90)⟩,⟨⟨(R u107 Z547 107),(R Z7747 u64 64),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1604,(R u113 Z2720 113),(R (R Z5598 u26 26) u90 90)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z1939 u97 97) u102 102),Z3105,(R (R Z6775 u16 16) u80 80)⟩,⟨Z1113,Z2204,Z3619,(R Z7005 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14954 ok14954)
