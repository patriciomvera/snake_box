import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s30899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 10551960982613777399830) (lf 1008918473160097820) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592313) (lf 1098994316951322636) (lf 4362592313) (lf 4362592313)) (node (lf 778271) (lf 96767761825806) (lf 778271) (lf 778271))) (node (node (lf 79790579942186610048679940) (lf 138549405138974) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 12482723880) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 1004407181648838694) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 1071947981517602854) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301854223) (lf 1135007171319611408) (lf 5301854223) (lf 5301854223)) (node (lf 92484965266054652776169490) (lf 102266795671606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092016033906830) (lf 1062965524495695952) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 8781451909986754379812) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371454885892) (lf 109961363914776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772715033) (lf 8265096221399022469198) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023641) (lf 1098953083654176776) (lf 2023641) (lf 2023641)) (node (lf 3293449) (lf 1071984266475061352) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 106113677910169) (lf 1008893184392364062) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115943859833552900) (lf 950352989795991572) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 8781695092272004923406) (lf 942187) (lf 942187))) (node (node (lf 900803498022609030) (lf 12080144436) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1417261) (lf 6715425585324827770924) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 1062965521945559082) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 127555161292904) (lf 15906726059) (lf 15906726059))) (node (node (lf 9346855575561) (lf 116557896908816) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 7527136375461634375738) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223433) (lf 792711608869699592) (lf 6510223433) (lf 6510223433)) (node (lf 139104664461525) (lf 765703199876530214) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080579607) (lf 105557411561500) (lf 2080579607) (lf 2080579607)) (node (lf 105015911276699) (lf 1004392885984198664) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288921) (lf 738678309214519308) (lf 6510288921) (lf 6510288921)) (lf 3293461))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 7527136360068471586846) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 122606956314666) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 8560027921910960783380) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 13423370312) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 113261241024556) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301381) (lf 127558315540584) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127393965) (lf 1071961175657136190) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114909770817679) (lf 8264852997332330070040) (lf 114909770817679) (lf 114909770817679)) (node (lf 7852171301) (lf 123157785346106) (lf 7852171301) (lf 7852171301)) (node (lf 1008921229187940496) (lf 6272631650169745866760) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980599027) (lf 882802295396925482) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573011789929414664) (lf 927840484519739420) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3959791645) (lf 1044957718224109576) (lf 3959791645) (lf 3959791645)) (node (lf 1827037) (lf 7674584201973245181964) (lf 1827037) (lf 1827037)) (lf 3162407))) (node (node (node (lf 4764852231) (lf 13087408144) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682161262724) (lf 864790088797028392) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455614661) (lf 1004393987374891044) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 765702107344224292) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552868493) (lf 864770297587531792) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449436175) (lf 105565196386356) (lf 7449436175) (lf 7449436175)) (node (lf 1695823) (lf 129757338239032) (lf 1695823) (lf 1695823)) (node (lf 131407344877774) (lf 8707610890496253411364) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7674638256168252850312) (lf 7379517368183718068248) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638441930791) (lf 116561118134336) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307415701) (lf 7674611221371986198536) (lf 119311307415701) (lf 119311307415701)) (node (lf 16913268928) (lf 114361021104184) (lf 16913268928) (lf 16913268928))) (node (node (lf 1269787) (lf 138550947823644) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 116010289037324) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 936845488912203788) (lf 1810525) (lf 1810525)) (lf 3277113)))) (node (node (node (node (lf 155659) (lf 3424585) (lf 155659) (lf 155659)) (node (lf 88521357615247) (lf 13825064988) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575585) (lf 1004393985898496014) (lf 12953575585) (lf 12953575585)) (node (lf 1843297) (lf 792723703900438542) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869320014209030) (lf 102265520603176) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 1008916274136809512) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 1071979318001647654) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 855777398426681386) (lf 7047028777) (lf 7047028777))) (node (node (lf 87420906365063) (lf 102264245534736) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816619602099) (lf 8265006136212335362102) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523155985) (lf 1062977070374420584) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724904574675183108148) (lf 1044925280483213348) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136283283) (lf 116558433779736) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953443865) (lf 16913121358) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728663) (lf 8560226073697495678984) (lf 1728663) (lf 1728663)) (node (lf 3244301) (lf 1071954575231483954) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 8264916051025648255006) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 116008409301012) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 96767761874964) (lf 1925349) (lf 1925349))) (node (node (lf 2885787659) (lf 138550948683834) (lf 2885787659) (lf 2885787659)) (node (lf 3020251149) (lf 7822230229749414133804) (lf 3020251149) (lf 3020251149)) (node (lf 59929625468941) (lf 1098994318964588586) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250155) (lf 97867272749106) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389073414974177288) (lf 83565568294936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638579221) (lf 1135012671696404538) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858317001) (lf 792714907404632072) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298262528114529304756) (lf 1044931881714122790) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10268893331) (lf 116553870016540) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 122607358771208) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777877) (lf 87970325921804) (lf 1777877) (lf 1777877)) (lf 3522841))) (node (node (node (lf 10000375941) (lf 3506545) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 105563719991326) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 14966587448) (lf 15503777927) (lf 15503777927)) (node (lf 7047258181) (lf 96766955814932) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 13826023502) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 8264961099116549947444) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 130856850423918) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413930401964) (lf 1044949473497514064) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114908697043081) (lf 864774695634141208) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573461) (lf 7822320312737077985344) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728707) (lf 8560027915313891016712) (lf 1728707) (lf 1728707)) (node (lf 16846250171) (lf 1071953479746830378) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520954929301) (lf 837769590141796380) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557138461) (lf 950337596096102412) (lf 3557138461) (lf 3557138461)) (node (lf 1810587) (lf 792724803277864972) (lf 1810587) (lf 1810587)) (lf 3244331))) (node (node (node (lf 13355786375) (lf 100060054863900) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 837769590141796392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614601) (lf 122607359000612) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 936838893184614436) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046280383705464964) (lf 810727101253877776) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600015) (lf 8265060178308352278580) (lf 7449600015) (lf 7449600015)) (node (lf 100949364644900102929465358) (lf 1004417078864248894) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315726417) (lf 7674611236765148987428) (lf 7315726417) (lf 7315726417))) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 7600977402648716738632) (lf 105015642841239) (lf 105015642841239)) (node (lf 8117540287063797563540) (lf 882802293115224072) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3219847) (lf 134152230699064) (lf 3219847) (lf 3219847))) (node (node (lf 3959676955) (lf 927847081589604380) (lf 3959676955) (lf 3959676955)) (node (lf 4228309023) (lf 116007872430092) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 1098975075497836556) (lf 6241820749) (lf 6241820749)) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 87421577519247) (lf 138553498271772) (lf 87421577519247) (lf 87421577519247)) (node (lf 1614019) (lf 122607358820366) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 882802293517877262) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187370119) (lf 1597480) (lf 110511187370119) (lf 110511187370119)) (node (lf 102815948431499) (lf 13690830888) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772262603) (lf 116009885696042) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 1062942981286101034) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113810124955783) (lf 1135012668877832208) (lf 113810124955783) (lf 113810124955783)) (node (lf 133603213615283) (lf 109963377180726) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412305) (lf 720652915320127496) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664576213) (lf 9002866882067200196644) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283269) (lf 927828389891653660) (lf 117110136283269) (lf 117110136283269)) (node (lf 1531963) (lf 14161412191) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 8781695088973470040072) (lf 2023623) (lf 2023623)) (node (lf 3162383) (lf 1062963868517138488) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 864779649745617040) (lf 1135006072747491358) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412670172896167502018) (lf 1062965520469164052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1044923084413141012) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 13087752250) (lf 11476770955) (lf 11476770955)) (node (lf 7315234853) (lf 8264961094718503436332) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947084) (lf 14966718520) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 104464342564920) (lf 7315497005) (lf 7315497005))) (node (node (lf 79724190736521) (lf 864774695634042904) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852171315) (lf 109963645616186) (lf 7852171315) (lf 7852171315)) (node (lf 123709085573265) (lf 747685508200841224) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880247) (lf 1062940778772758566) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546515) (lf 918828887084204060) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 122604673761288) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272217) (lf 1044923083876270092) (lf 15101272217) (lf 15101272217)) (lf 3473695))) (node (node (node (lf 13221666949) (lf 3277173) (lf 13221666949) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 116558836432926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 122609506451536) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 1071953478270435348) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017453136398098442) (lf 138553499082848) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693907596) (lf 1135009372758818868) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 1044957721042681906) (lf 130305886822541) (lf 130305886822541)) (node (lf 909419) (lf 1071984265401319528) (lf 909419) (lf 909419))) (node (node (lf 97317584773257) (lf 138548665974808) (lf 97317584773257) (lf 97317584773257)) (node (lf 134152566751380) (lf 7600977398250670227520) (lf 134152566751380) (lf 134152566751380)) (node (lf 64327403610181) (lf 747672308692598792) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549869) (lf 8707800044979138199594) (lf 16980549869) (lf 16980549869))) (node (node (lf 119307817394325) (lf 927841584031383580) (lf 119307817394325) (lf 119307817394325)) (node (lf 1423169371576303644) (lf 116009215295500) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1826971) (lf 765688906225369100) (lf 1826971) (lf 1826971)) (lf 3522863))) (node (node (node (lf 11208417415) (lf 116561319460892) (lf 11208417415) (lf 11208417415)) (node (lf 126455045701766) (lf 138550679355432) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455598217) (lf 1044957720103157796) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 1098968479770247204) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 1008885487810969616) (lf 1171471) (lf 1171471)) (node (lf 106114751766673) (lf 113261777895476) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858267791) (lf 1099000917376532542) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 855780697230000164) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 7822257240352062128152) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161174) (lf 1135030264822235208) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729159) (lf 1071953477465128968) (lf 729159) (lf 729159)) (node (lf 3318163) (lf 936856486444400708) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 12885426204) (lf 12550627475) (lf 12550627475)) (node (lf 105015911309471) (lf 950367282910494732) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305037) (lf 7674728317161321299980) (lf 15101305037) (lf 15101305037)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104910) (lf 837756396002148382) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 1071979316391034894) (lf 46734412161093) (lf 46734412161093)) (node (lf 8302034753247350751392) (lf 1071953477867782158) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110511187435657) (lf 11544059948) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944578930204834) (lf 14227767336) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8634004080183119200394) (lf 950367284923760682) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 11812470840) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394321764490) (lf 1135017066924408848) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 6863008549520194945170) (lf 116560447045686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535388905489) (lf 630578718380752904) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980549813) (lf 8781695104366632828964) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230218758660702340) (lf 10603446300) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959840811) (lf 950340894362599432) (lf 3959840811) (lf 3959840811)) (node (lf 6510288981) (lf 7010402336126691033100) (lf 6510288981) (lf 6510288981)) (node (lf 3522833) (lf 8560226103384309628990) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453030032) (lf 7084387480700872769566) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670172895966150788) (lf 122606553661476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 792723704303091732) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 12885426211) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292621) (lf 1135012670756880428) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 122608701276228) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 129753110380600) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 88520417992841) (lf 1008889885857382424) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852204085) (lf 113262180548666) (lf 7852204085) (lf 7852204085)) (node (lf 123709085524113) (lf 936836692550746120) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007273) (lf 8781587019075087368230) (lf 2007273) (lf 2007273))) (node (node (lf 12282159239) (lf 837768490630152220) (lf 12282159239) (lf 12282159239)) (node (lf 4362559533) (lf 950373879711924232) (lf 4362559533) (lf 4362559533)) (node (lf 761931) (lf 6125057699778824273932) (lf 761931) (lf 761931)) (lf 3227941))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 810742494416699432) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135164195684672269221896) (lf 129757338665068) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 1098959680723943444) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787531) (lf 2064579) (lf 112709673787531) (lf 112709673787531)) (node (lf 2886000655) (lf 7600923348458071916596) (lf 2886000655) (lf 2886000655)) (node (lf 8707800064226900869260) (lf 122609505796152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040935654) (lf 792724804888477732) (lf 16040935654) (lf 16040935654))) (node (node (lf 6493974569610265067656) (lf 6862999526919656341528) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1499191) (lf 8265069192104676802624) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 8781397851398063046664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2072801) (lf 1062947380406353970) (lf 2072801) (lf 2072801))) (node (node (lf 972865490711134356) (lf 918836583665713180) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362592315) (lf 950350790235832332) (lf 4362592315) (lf 4362592315)) (node (lf 2056395) (lf 8781415867995595816972) (lf 2056395) (lf 2056395)) (lf 3309875))) (node (node (node (lf 22541666230281) (lf 16913031196) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 927843783054671912) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 1004396186532397094) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 855775199403425830) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789811215) (lf 7084360451406527102992) (lf 43432789811215) (lf 43432789811215)) (node (lf 105564995944592) (lf 16912908340) (lf 105564995944592) (lf 105564995944592)) (node (lf 8781650092566125297862) (lf 1071979320014913604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 1062946280089419812) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 7600923333064909127704) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813353) (lf 116561923440716) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038938879508502) (lf 936823494652919816) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3383707) (lf 1044949474571255888) (lf 3383707) (lf 3383707))) (node (node (lf 1946329101) (lf 138551887462428) (lf 1946329101) (lf 1946329101)) (node (lf 105565935583390) (lf 1044951121422778380) (lf 105565935583390) (lf 105565935583390)) (node (lf 16980353229) (lf 9002947933666353479692) (lf 16980353229) (lf 16980353229)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 10551960982613777399822) (lf 138552155930652) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028280) (lf 1099000914021089292) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 87970460139534) (lf 1843423) (lf 1843423))) (node (node (lf 79791760533807327459983364) (lf 138551552622622) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 918839882200645672) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 950367284655325222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 96768433061930) (lf 15503777959) (lf 15503777959))) (node (node (lf 81605370651179753903570950) (lf 100065222246416) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 92487031319406406334308386) (lf 7527136373262611120182) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1712209) (lf 1071972723750453328) (lf 1712209) (lf 1712209)) (node (lf 64329148440629) (lf 9002812838871671652388) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 83418980840616371656237060) (lf 1135019266484568088) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737953542185) (lf 116562057658446) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777815) (lf 7674701293364533772296) (lf 1777815) (lf 1777815)) (node (lf 3326217) (lf 1099005864239333480) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 123705863954585) (lf 138549068627998) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747322053) (lf 116010289102868) (lf 117111747322053) (lf 117111747322053)) (node (lf 942115) (lf 8781713106670514438158) (lf 942115) (lf 942115))) (node (node (lf 900803498022609028) (lf 878307492667850806) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3020251173) (lf 7084360466799689891884) (lf 3020251173) (lf 3020251173)) (node (lf 44535388872717) (lf 1062972119015325738) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 129754184548460) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898509) (lf 1135030261064138768) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 7600923351756606799930) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 639585917635510280) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664461493) (lf 96768163774502) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691192343) (lf 109955994943516) (lf 3691192343) (lf 3691192343)) (node (lf 138001528610995) (lf 950352988990685192) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973286937) (lf 747685508469276684) (lf 5973286937) (lf 5973286937)) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 7600923336363444011038) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 14161412256) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 8707601874500905631764) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 13691805772) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390243469) (lf 116559775957036) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 129756533489772) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 1098982773421408318) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114910844559503) (lf 86871619387416) (lf 114910844559503) (lf 114910844559503)) (node (lf 7852171285) (lf 16912957498) (lf 7852171285) (lf 7852171285)) (node (lf 1728595) (lf 792723703497785352) (lf 1728595) (lf 1728595)) (node (lf 16980599019) (lf 936845490925469738) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330573028832560988180) (lf 1008905279020367900) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362510381) (lf 1062965519663857672) (lf 4362510381) (lf 4362510381)) (node (lf 1810643) (lf 8560027917512914272268) (lf 1810643) (lf 1810643)) (lf 3211559))) (node (node (node (lf 9597689991) (lf 89620398440472) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 1008905279020367912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147973) (lf 950352990869733412) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 96768030408740) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 918813493921284112) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228177935) (lf 7527172400960118521908) (lf 4228177935) (lf 4228177935)) (node (lf 61028331806735) (lf 130856849883192) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976937) (lf 8781397866791225835556) (lf 7449976937) (lf 7449976937))) (node (node (lf 7674638256168252833928) (lf 7527091320773662916632) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93694038668630720082395158) (lf 1135030264285364288) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 801737499822407688) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 127555160834104) (lf 3162371) (lf 3162371))) (node (node (lf 2080612379) (lf 12482723868) (lf 2080612379) (lf 2080612379)) (node (lf 4228341815) (lf 122607358803980) (lf 4228341815) (lf 4228341815)) (node (lf 6510321749) (lf 1044931879969292300) (lf 6510321749) (lf 6510321749)) (lf 3178813)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539273) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014166282395) (lf 1008922871206674460) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953460897) (lf 950352989393338382) (lf 12953460897) (lf 12953460897)) (node (lf 12986944728738600517712) (lf 792724803412082702) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869320014209028) (lf 107215269134376) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 10920940896786378440740) (lf 138551887462440) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1663051) (lf 116010289283114) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 882798996190953514) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113809185431687) (lf 7379562399781945344016) (lf 113809185431687) (lf 113809185431687)) (node (lf 100617462112403) (lf 1135012671427969078) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436465225) (lf 1071984269629177960) (lf 5436465225) (lf 5436465225)) (node (lf 1675403389523623988) (lf 1062939679261130788) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 99516071190661) (lf 123155503644696) (lf 99516071190661) (lf 99516071190661)) (node (lf 94298575369917379513745432) (lf 123159530176596) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827015) (lf 8707800026287440527368) (lf 1827015) (lf 1827015)) (node (lf 3260685) (lf 1098976173398360114) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 106113677861009) (lf 94568603549726) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377247941) (lf 1004407180440879124) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 801728704534691860) (lf 1990885) (lf 1990885))) (node (node (lf 2885804043) (lf 12482723875) (lf 2885804043) (lf 2885804043)) (node (lf 7315234859) (lf 8264952087519248678956) (lf 7315234859) (lf 7315234859)) (node (lf 100344827939109294114947140) (lf 116010423550002) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 855781796473192498) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225023080250851340) (lf 810731499300290584) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64325255864371) (lf 105565599039546) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085573325) (lf 7674512142180183867400) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023667) (lf 1062946280223637542) (lf 2023667) (lf 2023667))) (node (node (lf 10671562903) (lf 16911761436) (lf 10671562903) (lf 10671562903)) (node (lf 138001260109995) (lf 950357387037261832) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 855771899526365196) (lf 14564368537) (lf 14564368537)) (lf 3391773))) (node (node (node (lf 11074117765) (lf 3178869) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 8265042151815214858270) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 122608298491966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 936845489449074708) (lf 7047258149) (lf 7047258149))) (node (node (lf 80999653353768227677749252) (lf 1008922877850550356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 100067638165556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323533) (lf 134154580000884) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 1062963872007028816) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 97317584773261) (lf 900803493189976088) (lf 97317584773261) (lf 97317584773261)) (node (lf 134702322458773) (lf 8265042170506912530496) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 8707601867903835865096) (lf 1990867) (lf 1990867)) (node (lf 1135045111048913082) (lf 1098975077511102506) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 84122774184073) (lf 864791188308672540) (lf 84122774184073) (lf 84122774184073)) (node (lf 11658630516849915559964) (lf 1004380791624548364) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1827027) (lf 747674507715854348) (lf 1827027) (lf 1827027)) (lf 3260715))) (node (node (node (lf 10134610055) (lf 107214597963804) (lf 10134610055) (lf 10134610055)) (node (lf 127005875298439) (lf 864791188308672552) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147913) (lf 122606552809508) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 1044925284241702948) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891648401546) (lf 837748699420753936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1360121175145234446) (lf 1135019268363616308) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 100949364644900102929432590) (lf 1044957721847988286) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 202317522370640) (lf 8707628904894762926116) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10403094675) (lf 7084387477402337886232) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322675) (lf 8265060189303468556360) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406036) (lf 936845488643768328) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227907) (lf 936853187909517374) (lf 3227907) (lf 3227907))) (node (node (lf 10671579283) (lf 954868679756480540) (lf 10671579283) (lf 10671579283)) (node (lf 106115691405495) (lf 122604942196748) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241820701) (lf 1044912086343680012) (lf 6241820701) (lf 6241820701)) (lf 3309885)))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 1335429) (lf 1335429)) (node (lf 105014032031887) (lf 15033171996) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 122605076414478) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 936845489046421518) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432581) (lf 810742501865848876) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167038635) (lf 1008919572671741992) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758980235) (lf 122606955462698) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1071950180540858410) (lf 1925227) (lf 1925227))) (node (node (lf 711647915559436422) (lf 105562780467216) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 102816619585683) (lf 1135019268497834038) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465169) (lf 6051162634893771505672) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576181) (lf 8560226089090658467876) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810731505810817156) (lf 954849988058529820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228341811) (lf 950336496316022792) (lf 4228341811) (lf 4228341811)) (node (lf 1630359) (lf 9003056017858387312648) (lf 1630359) (lf 1630359)) (node (lf 3375377) (lf 1071971067906097208) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821472912) (lf 98966650126366) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7822338331541218279556) (lf 1062972117538930708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 1062937482922655764) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 1008911880586788928) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 100067101294636) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 116011228856382) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429720636300764741676) (lf 107762877497400) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 88520417992845) (lf 918817891967795224) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987412501) (lf 7600977394952135344186) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556937) (lf 765699906710355976) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 1071947978161717286) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 1008900880973791260) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 1004407179635572744) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777865) (lf 1062937482385784844) (lf 1777865) (lf 1777865)) (lf 3522847))) (node (node (node (lf 13221798021) (lf 3309941) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 1135030262003662878) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 127557510103144) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 801722101290909716) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017453136196747268) (lf 15033720928) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062944631225090188) (lf 102266661453876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 1062965522482430002) (lf 130306960629901) (lf 130306960629901)) (node (lf 909415) (lf 1071986464424575084) (lf 909415) (lf 909415))) (node (node (lf 114909770817673) (lf 10200875032) (lf 114909770817673) (lf 114909770817673)) (node (lf 1098977826827436180) (lf 8265060184905422045248) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972254741) (lf 7674593206973476683784) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549853) (lf 97868346490930) (lf 16980549853) (lf 16980549853))) (node (node (lf 119307817394313) (lf 954863182198259740) (lf 119307817394313) (lf 119307817394313)) (node (lf 1423172670111186972) (lf 122606285062156) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1728715) (lf 7674611223571009454092) (lf 1728715) (lf 1728715)) (lf 3162419))) (node (node (node (lf 13356032135) (lf 123156241842204) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981061849222) (lf 12214255656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 1062972118612672548) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 765703206855852070) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140973579) (lf 138548129103888) (lf 1140973579) (lf 1140973579)) (node (lf 105564995944592) (lf 116560312827956) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405666967695) (lf 950373883738456132) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679219) (lf 882802294994272292) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 1135009370879770648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 123158724870216) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974937) (lf 801715504221143048) (lf 974937) (lf 974937)) (node (lf 3350935) (lf 1044942877501489220) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 918844280247222300) (lf 12550627467) (lf 12550627467)) (node (lf 864796144299327646) (lf 1004410478438940684) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16980386013) (lf 8560226075896518934540) (lf 16980386013) (lf 16980386013)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843072142) (lf 864777994169024542) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412128261) (lf 116009215361044) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 7674701296663068655630) (lf 843877) (lf 843877))) (node (node (lf 684626317392527492) (lf 864790095440904244) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053936882281627786) (lf 138553498271784) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1679437) (lf 950373881993625642) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 104465417109566) (lf 16040960235) (lf 16040960235))) (node (node (lf 927828394321764486) (lf 7600977371862391160848) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8929061901273753084066) (lf 123157516910646) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510223437) (lf 7010393326728413020168) (lf 6510223437) (lf 6510223437)) (node (lf 16443547861) (lf 9003056033251550101540) (lf 16443547861) (lf 16443547861))) (node (node (lf 954862087049461892) (lf 98959536488476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959775259) (lf 116009215262728) (lf 3959775259) (lf 3959775259)) (node (lf 5973385289) (lf 720657313635139596) (lf 5973385289) (lf 5973385289)) (node (lf 3178773) (lf 8707800059272789360708) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 7379535385880762466334) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 116009618112550) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 6567779561946705330196) (lf 1925315) (lf 1925315))) (node (node (lf 11476885643) (lf 12886237248) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577771) (lf 105564659515436) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 116012436815952) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 134151156957240) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 97316511015049) (lf 138548665876504) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638464533) (lf 1135023666812846138) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229322191048) (lf 1044923083607834632) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007257) (lf 8781695105466144456742) (lf 2007257) (lf 2007257))) (node (node (lf 1253401) (lf 864790088797028380) (lf 1253401) (lf 1253401)) (node (lf 4362559517) (lf 936823495659749384) (lf 4362559517) (lf 4362559517)) (node (lf 761883) (lf 6272631652368769122316) (lf 761883) (lf 761883)) (lf 3260709))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 810742502000967812) (lf 918828887084204072) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135754491495030974873608) (lf 130856044986478) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443580645) (lf 8781587009179482718228) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835723) (lf 83572547584016) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449436199) (lf 7822284277342989189172) (lf 7449436199) (lf 7449436199)) (node (lf 8707854109071898132620) (lf 127557509644344) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877774) (lf 747687701855387684) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7674566190327676371080) (lf 7084360455804573614104) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638441930803) (lf 113262583201856) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762089264516544363790356) (lf 792727002032717832) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072769) (lf 1071954579661111346) (lf 2072769) (lf 2072769))) (node (node (lf 972861642219094152) (lf 927843783054671900) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356244511) (lf 1004393985764278284) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 96766418944012) (lf 1663131) (lf 1663131)) (lf 3359031))) (node (node (node (lf 40133852274697) (lf 1335324) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241189) (lf 954865381221548072) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 116010289250342) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 936839992696242214) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301739535) (lf 1135006071807967248) (lf 5301739535) (lf 5301739535)) (node (lf 12886352016) (lf 7084387493895012302902) (lf 12886352016) (lf 12886352016)) (node (lf 8191291231262545068174) (lf 1098994320709419076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880243) (lf 1071953479344177188) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 7822284261949826400280) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 1135030265090670668) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777875) (lf 1044909887320424456) (lf 1777875) (lf 1777875)) (node (lf 3178761) (lf 1062963873080770640) (lf 3178761) (lf 3178761))) (node (node (lf 10478164980977407000588) (lf 13422362652) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105565935550622) (lf 1044957718492545036) (lf 105565935550622) (lf 105565935550622)) (node (lf 1135030266232471756) (lf 8707908114877520871436) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 10551960982613777367054) (lf 13690830876) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691323553) (lf 122606285078542) (lf 106115691323553) (lf 106115691323553)) (node (lf 1827023) (lf 936836692953399310) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605864921497911300) (lf 13087522846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 954868679756480552) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 1044957720237375526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 801734202898137130) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 7084387473004291375120) (lf 87420906365067) (lf 87420906365067)) (node (lf 92487031301390908245950482) (lf 7600923349557583544374) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412365) (lf 1098994321514725456) (lf 53331750412365) (lf 53331750412365)) (node (lf 1675403390463279156) (lf 855774093315080228) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 99516071190675) (lf 112160387203096) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953542169) (lf 1135030265224888398) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728711) (lf 7674728314962298044424) (lf 1728711) (lf 1728711)) (node (lf 3178765) (lf 1071986465498316908) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 106113677910161) (lf 10603528222) (lf 106113677910161) (lf 106113677910161)) (node (lf 112713432342661) (lf 122607358869524) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 738678309751390228) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 12215148598) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 7379508371979579588652) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 1071972721200316458) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 130853696176238) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 123154966773776) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639475) (lf 7822284280641524072506) (lf 3825639475) (lf 3825639475)) (node (lf 5436416017) (lf 7010402333927667777544) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 855780697364217894) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080563219) (lf 112155286634524) (lf 2080563219) (lf 2080563219)) (node (lf 105015911211163) (lf 1004396184519131144) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 765699906978791436) (lf 15101272277) (lf 15101272277)) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 7822284265248361283614) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 14966718624) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 9002749779680795328532) (lf 1876069) (lf 1876069))) (node (node (lf 42333143965709) (lf 13825064995) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577765) (lf 123156845821996) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 129757338796140) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598572) (lf 936856485370658884) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88520417976457) (lf 819738698689347608) (lf 88520417976457) (lf 88520417976457)) (node (lf 99517816152213) (lf 7527172407557188288576) (lf 99517816152213) (lf 99517816152213)) (node (lf 696403) (lf 738665109437841416) (lf 696403) (lf 696403)) (node (lf 16980598971) (lf 1044931881982558250) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330573028832560988168) (lf 138550545121308) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362510365) (lf 1062972116733624328) (lf 4362510365) (lf 4362510365)) (node (lf 1810635) (lf 8707601870102859120652) (lf 1810635) (lf 1810635)) (lf 3424553))) (node (node (node (lf 10134560903) (lf 13087473688) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 138550545121320) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1004396186398179364) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 801730904363253796) (lf 15906676901) (lf 15906676901))) (node (node (lf 774698310208405636) (lf 9663905808) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600039) (lf 1135017069340327988) (lf 7449600039) (lf 7449600039)) (node (lf 100949364644900102929465414) (lf 134154579509304) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976913) (lf 792727003911766052) (lf 7449976913) (lf 7449976913))) (node (node (lf 1204243) (lf 8264961083723387158552) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 123158187999296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 96766150508552) (lf 134704470204565) (lf 134704470204565)) (node (lf 3187075) (lf 129754184122424) (lf 3187075) (lf 3187075))) (node (node (lf 1946378259) (lf 900825483422728220) (lf 1946378259) (lf 1946378259)) (node (lf 34638576148511) (lf 950357387305697292) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 1062946278478807052) (lf 6510321741) (lf 6510321741)) (lf 3195197)))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 88521357582479) (lf 138552692867100) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115624206496) (lf 1004396184921784334) (lf 106115624206496) (lf 106115624206496)) (node (lf 12986944728738600517712) (lf 792727002435371022) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 84122371432583) (lf 16913031208) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 1008918473160097832) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 122607359049770) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 936842191719497770) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124972175) (lf 7527136352371890192400) (lf 113810124972175) (lf 113810124972175)) (node (lf 133602945179827) (lf 105565330604086) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523123217) (lf 1099008065611399276) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980549875) (lf 1071946878650089508) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108257235077) (lf 16912678936) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511056563710617616424) (lf 16913170516) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2023647) (lf 8781587002582412951560) (lf 2023647) (lf 2023647)) (node (lf 3293453) (lf 1098982770468175928) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 123705863905425) (lf 6862999530218191224862) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289221) (lf 950367283447365652) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 87970862792724) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 12483584058) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 1135006073687015468) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344237589254090412032012) (lf 122607493316658) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 1062947379332612146) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023080250851336) (lf 819738698689249304) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3557187621) (lf 7527172404258653405242) (lf 3557187621) (lf 3557187621)) (node (lf 114912858316945) (lf 8559955857719852957704) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023655) (lf 1071953479478394918) (lf 2023655) (lf 2023655))) (node (node (lf 10268893319) (lf 327708) (lf 10268893319) (lf 10268893319)) (node (lf 855786745484361882) (lf 1004400582565707784) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272265) (lf 882793497290637324) (lf 15101272265) (lf 15101272265)) (lf 3440925))) (node (node (node (lf 13221601413) (lf 3195253) (lf 13221601413) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 109961766567966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 116011631378500) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1044931880506163220) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000833945388945089052676) (lf 14228414548) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 7084387492795500675124) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306960629957) (lf 116010422566962) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 1071971071261786192) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 114909770817677) (lf 954846689523728408) (lf 114909770817677) (lf 114909770817677)) (node (lf 99517749035156) (lf 1135017070145634368) (lf 99517749035156) (lf 99517749035156)) (node (lf 1728659) (lf 8781388844198808289288) (lf 1728659) (lf 1728659)) (node (lf 16980599029) (lf 1062942977796014122) (lf 16980599029) (lf 16980599029))) (node (node (lf 88520954929289) (lf 900819985864507420) (lf 88520954929289) (lf 88520954929289)) (node (lf 1423172670513905708) (lf 950340894631034892) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1827019) (lf 8560036924712169029644) (lf 1827019) (lf 1827019)) (lf 3440943))) (node (node (node (lf 11208351879) (lf 102265520603164) (lf 11208351879) (lf 11208351879)) (node (lf 100066766635142) (lf 918834384642424872) (lf 100066766635142) (lf 100066766635142)) (node (lf 119311039013061) (lf 1004407181514620964) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 1062939682751217700) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891447050372) (lf 918813493921382416) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1360147564766511142) (lf 112162266251316) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 114912858300559) (lf 1062965523287736382) (lf 114912858300559) (lf 114912858300559)) (node (lf 202317522337872) (lf 8781415881189735350308) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 12013707411) (lf 7379535382582227583000) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 112163608428616) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9002984002601856041108) (lf 1044931879700856840) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3252619) (lf 1062953977476120638) (lf 3252619) (lf 3252619))) (node (node (lf 10671579275) (lf 1008911876090232860) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405471) (lf 950363984375562252) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241755165) (lf 1062926485121597452) (lf 6241755165) (lf 6241755165)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 1597573) (lf 1597573)) (node (lf 8191075032088930599054) (lf 2064412) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663171) (lf 1004407180038225934) (lf 1663171) (lf 1663171)) (node (lf 15101304993) (lf 1044931880103510030) (lf 15101304993) (lf 15101304993))) (node (node (lf 110510650499205) (lf 878300894926897196) (lf 110510650499205) (lf 110510650499205)) (node (lf 129204227498123) (lf 138552290164776) (lf 129204227498123) (lf 129204227498123)) (node (lf 15772278987) (lf 950363986388828202) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 1098971778305130538) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600770206283894702214) (lf 7527172381168909221904) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133603213631667) (lf 112162400469046) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750395977) (lf 6272523563778688778248) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549861) (lf 8707800041680603316260) (lf 16980549861) (lf 16980549861))) (node (node (lf 954846693886673028) (lf 1008893184392282140) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228341803) (lf 1004379691844468744) (lf 4228341803) (lf 4228341803)) (node (lf 2023575) (lf 720654015100207116) (lf 2023575) (lf 2023575)) (node (lf 3440913) (lf 1071984262045827128) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453079192) (lf 7084369466302363254814) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412634141899923931268) (lf 1098994317488193556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1098966279941685268) (lf 1892547) (lf 1892547))) (node (node (lf 10403045515) (lf 138551351337024) (lf 10403045515) (lf 10403045515)) (node (lf 7315234829) (lf 8264979109117012951084) (lf 7315234829) (lf 7315234829)) (node (lf 114912724082885) (lf 122608298623038) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 114359947362360) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 97316511015053) (lf 927825091356753944) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639461) (lf 1135019268766269498) (lf 3825639461) (lf 3825639461)) (node (lf 114912724066449) (lf 96767761776648) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023669) (lf 8560226090190170095654) (lf 2023669) (lf 2023669))) (node (node (lf 10671546503) (lf 11543085084) (lf 10671546503) (lf 10671546503)) (node (lf 1126002723126591642) (lf 950367282642059272) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564270233) (lf 1071944681640542220) (lf 14564270233) (lf 14564270233)) (lf 3178789))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 123155906297886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 127558315409512) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 9002812830075578630164) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136398098436) (lf 15033983072) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1062946280693858444) (lf 7379562419573154644020) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132676) (lf 122608297689144) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909391) (lf 1099008062188847212) (lf 909391) (lf 909391))) (node (node (lf 114910844559497) (lf 6641602569237720039448) (lf 114910844559497) (lf 114910844559497)) (node (lf 1098977826827436180) (lf 1135019269168922688) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51132995510293) (lf 8560036922513145774088) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980484317) (lf 936846590839750706) (lf 16980484317) (lf 16980484317))) (node (node (lf 720660063086346376) (lf 12214255644) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564735) (lf 950349690724188172) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 8560054939110678544396) (lf 2056403) (lf 2056403)) (lf 3227955))) (node (node (node (lf 7305658333200028598407) (lf 123158389325852) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 864793387331960872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 1071979317867429924) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 96768164626470) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140973575) (lf 9664004112) (lf 1140973575) (lf 1140973575)) (node (lf 12886352044) (lf 1135030263480057908) (lf 12886352044) (lf 12886352044)) (node (lf 113813078204559) (lf 1062965523690389572) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332403) (lf 936845490522816548) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 16913072200) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729111) (lf 7674647250169005228040) (lf 729111) (lf 729111)) (node (lf 3514795) (lf 1062957276011003972) (lf 3514795) (lf 3514795))) (node (node (lf 837756402512576650) (lf 927851479636181020) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105565935583414) (lf 950373879980359692) (lf 105565935583414) (lf 105565935583414)) (node (lf 14832804045) (lf 8707800028486463782924) (lf 14832804045) (lf 14832804045)) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 900806791724859422) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 950349691261059092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 8560226076996030562318) (lf 876645) (lf 876645))) (node (node (lf 900799099506311300) (lf 12080021539) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 15033172008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551710789) (lf 1044951123436044330) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 107763951992900) (lf 16846266603) (lf 16846266603))) (node (node (lf 927828394254614662) (lf 8265060158517142978576) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929043885775664726162) (lf 16912924726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 7674476113383164837896) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443547829) (lf 8781713118765142343716) (lf 16443547829) (lf 16443547829))) (node (node (lf 954862087250813060) (lf 100059182333980) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8254873643) (lf 122606285029384) (lf 8254873643) (lf 8254873643)) (node (lf 5973385241) (lf 792714907673067532) (lf 5973385241) (lf 5973385241)) (node (lf 3227925) (lf 8707908152260916215888) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 8264979101420431556638) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 122606687879206) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 738671706507608084) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 109962706092076) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 122609506582608) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 936853186835775550) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059465) (lf 10200776728) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 116560715481146) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008921229322190992) (lf 1062937482117349384) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1908953) (lf 96768432209962) (lf 1908953) (lf 1908953))) (node (node (lf 31337759285257) (lf 900818886352863260) (lf 31337759285257) (lf 31337759285257)) (node (lf 3959857197) (lf 1004417075240370184) (lf 3959857197) (lf 3959857197)) (node (lf 614427) (lf 792723703766220812) (lf 614427) (lf 614427)) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682631049378) (lf 11543085096) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99135754527527676485877768) (lf 130856850292846) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 9003056024455457079316) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743109) (lf 810727101253779472) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228210703) (lf 8265006135112823734324) (lf 4228210703) (lf 4228210703)) (node (lf 8707854107422429315212) (lf 127558314950712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040935630) (lf 7674593222366639472676) (lf 16040935630) (lf 16040935630))) (node (node (lf 7674638247921714299016) (lf 98966247473176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339772796967) (lf 8265096213702441074752) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 765686707202113544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980385985) (lf 104465416306744) (lf 16980385985) (lf 16980385985))) (node (node (lf 972865490711134344) (lf 954865381221548060) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362592311) (lf 950352989259120652) (lf 4362592311) (lf 4362592311)) (node (lf 2056347) (lf 855780695619387404) (lf 2056347) (lf 2056347)) (lf 3424567))) (node (node (node (lf 40134926016521) (lf 1597468) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174537) (lf 1008908577555300392) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906121) (lf 122607359016998) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 1044926383753330726) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080497675) (lf 98965710602256) (lf 2080497675) (lf 2080497675)) (node (lf 105564995944592) (lf 7527109351664846848054) (lf 105564995944592) (lf 105564995944592)) (node (lf 8781650092566125297806) (lf 1044951125986181200) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 1098975077108449316) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801187861) (lf 1135012669414703128) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558569) (lf 123158993305676) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827033) (lf 1062924286098341896) (lf 1827033) (lf 1827033)) (node (lf 3211529) (lf 1071971072335528016) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 927853678659469340) (lf 1302559) (lf 1302559)) (node (lf 105015844192414) (lf 1062965519932293132) (lf 105015844192414) (lf 105015844192414)) (node (lf 794719) (lf 8781713105571002810380) (lf 794719) (lf 794719)) (lf 3195205))))) (node (node (node (node (node (lf 155655) (lf 3408201) (lf 155655) (lf 155655)) (node (lf 88521357615255) (lf 1008919572671741980) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575601) (lf 1004392886386851854) (lf 12953575601) (lf 12953575601)) (node (lf 1826975) (lf 1044923084010487822) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605869319544422404) (lf 107214463729704) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 12885426216) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 1062965521677123622) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 93469226237994) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431691) (lf 1135009370342899728) (lf 113809185431691) (lf 113809185431691)) (node (lf 92487031319405306755432466) (lf 7822284278442500816950) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436465229) (lf 1062977069569114216) (lf 5436465229) (lf 5436465229)) (node (lf 13724904574675183108148) (lf 936838887815708708) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235091) (lf 113259898847256) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638497305) (lf 123159127523406) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023635) (lf 8707745983091911983112) (lf 2023635) (lf 2023635)) (node (lf 3195149) (lf 1099008063262589036) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 123705863954577) (lf 6641602572536254922782) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377215173) (lf 950357387842568212) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 765699907515662356) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 13087719478) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964965) (lf 7527082324569524437036) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 1071979318270083114) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 134152231059572) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 16912613392) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579237) (lf 8265006138411358617658) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223377) (lf 7674485120582419595272) (lf 6510223377) (lf 6510223377)) (node (lf 134705544077493) (lf 936845490657034278) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3691241495) (lf 113254932480028) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610987) (lf 116010289004552) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 96767761809420) (lf 14564368585) (lf 14564368585)) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 8265006123018195828766) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 14161281080) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 792727002838024212) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217707533) (lf 13825761358) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577741) (lf 16912842796) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960662733) (lf 130856045117550) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 1062957274937262148) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 97316510998665) (lf 837753097467265048) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322573477) (lf 7600959383852160712768) (lf 134702322573477) (lf 134702322573477)) (node (lf 1745107) (lf 7674584199774221926408) (lf 1745107) (lf 1745107)) (node (lf 16846315707) (lf 1062946280492073002) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573028832560971784) (lf 12080021532) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362444829) (lf 1071979315988381704) (lf 4362444829) (lf 4362444829)) (node (lf 2056413) (lf 8781388846397831544844) (lf 2056413) (lf 2056413)) (lf 3162411))) (node (node (node (lf 11208302727) (lf 100066497314844) (lf 11208302727) (lf 11208302727)) (node (lf 3691323431) (lf 12080021544) (lf 3691323431) (lf 3691323431)) (node (lf 128107132035271) (lf 116010289233956) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 90170691354660) (lf 16443547845) (lf 16443547845))) (node (node (lf 918813498284261508) (lf 711647908646338576) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449403407) (lf 109963242962996) (lf 7449403407) (lf 7449403407)) (node (lf 100948774286038799349235726) (lf 134155384815672) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449944145) (lf 765702100364902436) (lf 7449944145) (lf 7449944145))) (node (node (lf 3422724115) (lf 1135007171856482328) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841255) (lf 16913006656) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 855780695350951944) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 130853695766584) (lf 3195139) (lf 3195139))) (node (node (lf 3959660571) (lf 918839882200645660) (lf 3959660571) (lf 3959660571)) (node (lf 4228341791) (lf 1004400582834143244) (lf 4228341791) (lf 4228341791)) (node (lf 6510321693) (lf 1071953477733564428) (lf 6510321693) (lf 6510321693)) (lf 3244349)))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1138821) (lf 1138821)) (node (lf 105014166282383) (lf 14227767324) (lf 105014166282383) (lf 105014166282383)) (node (lf 565315) (lf 116010289053710) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 96766553161742) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110510650499207) (lf 1335336) (lf 110510650499207) (lf 110510650499207)) (node (lf 90068884532266470469812234) (lf 138552155930664) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893214411) (lf 950357389318963242) (lf 13893214411) (lf 13893214411)) (node (lf 15638241481) (lf 1044928582776586282) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955787) (lf 8265006115321614434320) (lf 113810124955787) (lf 113810124955787)) (node (lf 102816485367955) (lf 1135017069474545718) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510223439) (lf 1099008066416705644) (lf 6510223439) (lf 6510223439)) (node (lf 16443662517) (lf 1098968476816965668) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136316053) (lf 918821190502694940) (lf 117110136316053) (lf 117110136316053)) (node (lf 11511056563710483300376) (lf 16913268832) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1826967) (lf 9002947931467330224136) (lf 1826967) (lf 1826967)) (node (lf 3326221) (lf 1044949469739221048) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454609) (lf 8264952079822667284510) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 950373880517230612) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 855771900063236116) (lf 1876131) (lf 1876131))) (node (node (lf 10403029131) (lf 12482797626) (lf 10403029131) (lf 10403029131)) (node (lf 3020201997) (lf 98967589650476) (lf 3020201997) (lf 3020201997)) (node (lf 100344827885064449117683724) (lf 14161412152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 1098976176351641650) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250834952) (lf 837753097467166744) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 3557187605) (lf 1135017069742981178) (lf 3557187605) (lf 3557187605)) (node (lf 114912858284177) (lf 738678308946083848) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023607) (lf 1044926379994841126) (lf 2023607) (lf 2023607))) (node (node (lf 12282175639) (lf 864785690750451740) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078634) (lf 116007603994632) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843417) (lf 936836692819181580) (lf 1843417) (lf 1843417)) (lf 3359007))) (node (node (node (lf 11074183301) (lf 3228021) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414894044227608610) (lf 113260301500446) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874309) (lf 116012436684880) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 1062946279015677972) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 14228676692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 8264979113515059462196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 950367285460631602) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1062977066146562152) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559501) (lf 1008889885857480728) (lf 114910844559501) (lf 114910844559501)) (node (lf 134152566751396) (lf 109964048269376) (lf 134152566751396) (lf 134152566751396)) (node (lf 1744981) (lf 792724803009429512) (lf 1744981) (lf 1744981)) (node (lf 16980599021) (lf 7674728333653995716650) (lf 16980599021) (lf 16980599021))) (node (node (lf 88520954912905) (lf 918834384642424860) (lf 88520954912905) (lf 88520954912905)) (node (lf 1423172670513905692) (lf 1004384090159480844) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 2056415) (lf 792727002301153292) (lf 2056415) (lf 2056415)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 116559171977244) (lf 13355835527) (lf 13355835527)) (node (lf 126456052375714) (lf 1008906378532012072) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107132035269) (lf 1004417077119418404) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 1071946882005975076) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401540) (lf 927820693310341136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1360147564766478350) (lf 7822347327737772490804) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 131405666967751) (lf 1071979319612260414) (lf 131405666967751) (lf 131405666967751)) (node (lf 202317388120144) (lf 96768029556772) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 12013723795) (lf 7527109335172172431384) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161190) (lf 8265069196502723313736) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002017000365523092) (lf 1062946278210371592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3285391) (lf 1071961176730878014) (lf 3285391) (lf 3285391))) (node (node (lf 12550660251) (lf 138551350525980) (lf 12550660251) (lf 12550660251)) (node (lf 106115691372703) (lf 1004407179904008204) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 7674701295563557027852) (lf 15101305045) (lf 15101305045)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104918) (lf 810734797835272222) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 1044957718626762766) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 1062946278613024782) (lf 15101206689) (lf 15101206689))) (node (node (lf 110511187370117) (lf 1008900885470511148) (lf 110511187370117) (lf 110511187370117)) (node (lf 837764100167843978) (lf 13825065000) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893197963) (lf 1004407181917274154) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 97868347342898) (lf 7315742763) (lf 7315742763))) (node (node (lf 927820697673220230) (lf 8265042144118633463824) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133602945163411) (lf 113261912113206) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436448841) (lf 792710509358055432) (lf 5436448841) (lf 5436448841)) (node (lf 16980549845) (lf 8707908128071660404772) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087250813074) (lf 138549068546076) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8254906427) (lf 1004380791356112904) (lf 8254906427) (lf 8254906427)) (node (lf 9076798002143725928598) (lf 792711609138135052) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3457297) (lf 1071986461069115448) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453079184) (lf 100066161770526) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670170696942895236) (lf 116009483894820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 6272631656766815633428) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 138551552901184) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292645) (lf 102266124582956) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 116011631509572) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639725) (lf 127554087092280) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059469) (lf 954846689523630104) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639445) (lf 112162668904506) (lf 3825639445) (lf 3825639445)) (node (lf 123709085556881) (lf 87970057486344) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023657) (lf 8707800042780114944038) (lf 2023657) (lf 2023657))) (node (node (lf 12282224791) (lf 819754091852234780) (lf 12282224791) (lf 12282224791)) (node (lf 4362559541) (lf 936823494854443016) (lf 4362559541) (lf 4362559541)) (node (lf 1777817) (lf 1098966279404814348) (lf 1777817) (lf 1777817)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 16912728094) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485877828) (lf 129756533358700) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 936830091722686484) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743115) (lf 2064547) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228210727) (lf 7527136372163099492404) (lf 4228210727) (lf 4228210727)) (node (lf 8117504253868195217548) (lf 116011630624824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877774) (lf 6272640672762163413028) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 114910844690577) (lf 94568200896536) (lf 114910844690577) (lf 114910844690577)) (node (lf 134152566636692) (lf 112163071557696) (lf 134152566636692) (lf 134152566636692)) (node (lf 64327135043605) (lf 8707610875103090622472) (lf 64327135043605) (lf 64327135043605)) (node (lf 1139548161054703836) (lf 1044932981896839218) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7969714099905612644488) (lf 864793387331960860) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356244535) (lf 1004392886252634124) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728667) (lf 8707628891700623392780) (lf 1728667) (lf 1728667)) (lf 3277107))) (node (node (node (lf 1122313) (lf 16912769052) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 918836583665713192) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 950352991003951142) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 91270202982438) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080514063) (lf 94567664025616) (lf 2080514063) (lf 2080514063)) (node (lf 11879678096) (lf 123157382692916) (lf 11879678096) (lf 11879678096)) (node (lf 131405532717199) (lf 1062972120760156228) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 1044931881579905060) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004497941) (lf 7527136356769936703512) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558581) (lf 8265069198701746569292) (lf 35737953558581) (lf 35737953558581)) (node (lf 581655) (lf 882780298319167496) (lf 581655) (lf 581655)) (node (lf 3547567) (lf 1071964475265761348) (lf 3547567) (lf 3547567))) (node (node (lf 1946378261) (lf 1008916274136809500) (lf 1946378261) (lf 1946378261)) (node (lf 864796144299327646) (lf 1004417075508805644) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16980353237) (lf 8781587004781436207116) (lf 16980353237) (lf 16980353237)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 88521357598865) (lf 927828389891735582) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681115941660810297348) (lf 950350790772703252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 8707908115977032499214) (lf 942183) (lf 942183))) (node (node (lf 900803497552822404) (lf 12080930868) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1053944578863022218) (lf 2064424) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710733) (lf 1044957720505810986) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 114361021759568) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 8265069165716397735952) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 7379562422871689527354) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436448785) (lf 8707493781512778776584) (lf 5436448785) (lf 5436448785)) (node (lf 16443416757) (lf 792727004045983782) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 102258474024988) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 950349690455752712) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 7674512144379207122956) (lf 6510288969) (lf 6510288969)) (node (lf 3277077) (lf 8781695128555888640080) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (node (lf 352291) (lf 102265185058846) (lf 352291) (lf 352291)) (node (lf 13893181639) (lf 116009886548010) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 7674584206371291693076) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 112161729380396) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 127557510234216) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 1062953976402378814) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 97317584773263) (lf 6862900447727854010392) (lf 97317584773263) (lf 97317584773263)) (node (lf 3557072917) (lf 1135030263882711098) (lf 3557072917) (lf 3557072917)) (node (lf 1008921229322158224) (lf 6125057697579801018376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 135256306680024) (lf 855780697632653354) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10330428896601853558792) (lf 918833285130780700) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959857181) (lf 1044951121154342920) (lf 3959857181) (lf 3959857181)) (node (lf 104576584825608356753915930) (lf 738667308461096972) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326245))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 1026915284114751620) (lf 837768490630152232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 134154579869812) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 747687708834709540) (lf 15638241445) (lf 15638241445))) (node (node (lf 112709673787525) (lf 837748699420655632) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449600043) (lf 1135012671293751348) (lf 7449600043) (lf 7449600043)) (node (lf 8707854109071898083468) (lf 129756532932664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040902862) (lf 8560036937906308562980) (lf 16040902862) (lf 16040902862))) (node (node (lf 7674638256168252850316) (lf 7084369463003828371480) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424767508531) (lf 1135023667215499328) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704738771141) (lf 7231889363602151653384) (lf 134704738771141) (lf 134704738771141)) (node (lf 1843393) (lf 107763951239224) (lf 1843393) (lf 1843393))) (node (node (lf 972865490711117960) (lf 1008908577555300380) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738356211743) (lf 1004396184787566604) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956932425629850) (lf 882802293383659532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211577))) (node (node (node (lf 40134926082057) (lf 954870333990141982) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999399) (lf 138550947823656) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769540) (lf 122606687027238) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 1062940782262845478) (lf 16040911047) (lf 16040911047))) (node (node (lf 2080497671) (lf 7084369458605781860368) (lf 2080497671) (lf 2080497671)) (node (lf 1466419) (lf 1135009372893036598) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 1044957723055947856) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 801730897383931940) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83417800140907063963435012) (lf 105563317338136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953558553) (lf 16913104972) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777863) (lf 1071931485487300616) (lf 1777863) (lf 1777863)) (node (lf 3227913) (lf 1062977067220303976) (lf 3227913) (lf 3227913))) (node (node (lf 10551960965571011592206) (lf 954875276826345500) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 1071979316256817164) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 765699907113009166) (lf 778319) (lf 778319)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p30899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe546c183671aea059c379800b0e0e408c3b1476586b2137c69586691b1e0e6c3b490090cbe120c8098645109e0f3c6c183670ec93fee121902104be189c3148ffa909f213c1cd8243047e09046b08d752042097c313862904de0c2414c5021801a003c13886310535402e1cd824307220e546b08299052e18a4007825e909f0e6c8048d8504860974805825a879f0e6c3b48243079e003c00b825f0c4e09c21e7c4df073640246c290211b1e0f3c025884ea0472164425484f9a56155c329803d081e1c2c428876f1002108469c849b0296039a1e7cd1d09be34ac1cd90091b0a40846c785570ca635e420081f9079e1f9c3b6884f0e151d966ba86f3202a1f4c3b2884b0e0d408626f8d2b073635e4121866904be0974007804b068e34746ba81f902ce0e4c1ad840106021f4c3b287e307960ad41548d8b1ac2406e350829aa02b059c18047d78ede1f5a55fd01f0fc51da63b48d8f202a19a41cd824304be362c02580531a3a361426c84a7056a2afa80acd530ed2363c334839b0ea240523b4cd53073635e43b483611b06101c17a50178822014c3358434a027153c2ab8d8513631044029866b086d1da63b48d528f4316a42b6476989be34ac1cd8d79201236143298557136236243b4870a8ee31dc43d0476984fe21343b487df071a0ffc17a49b189be0e6c80482430cbe097c02590131a3a34ac0fc89b11b09404e1cd90091b0a137c69585570cbe405c6ba824304ba097c0258d1d03f2003c32987011772406c6b080a90552404c24d86c70d360b6c6c6501f90b21f1a80dc6a10d8a0a743aa83090ade274a4d8cd8b09b2129c15a89b0a02f08f426f8d2b073635e40b386f306ba0c143e98765109640246c286530aae1c1a26fc39b0486013c26f8d8b0cca097a80ac6c50d361a846c682db1ac1137e027839b1af2090c26f8d1d202a0c8c1a2834b1aea363c12086f30c9a097c31386290cbe3624382884b0eca1f043e984891aa6405c181839107323584058829ca02f0d641374489848209fc1ae8488a02b013c1cd900f8486096a52dc14b1a71137e26f8d61009e0e6c15a900914b5122624480070609296e06086af0736090c6c284d9094e097c1cd8d790486189c314865f1b12296c13f8d531ff709c43bcc0170535137e05482ad202a0304027839b1af2090c131866b0cd236146c784a70ef1136626f85c509b11de63578339155a2a9c2fc84de8737090c16282c3056e362c68e8d61201e3fec6c2866b073609821cec20f04610e6e7fd8d850cd60b146c582c31a3a0adc6b0900f01521a5c1508323202a34ac80b8d75068e363c3268d8f1a5600d40fc80a90d2e08fc1508bbb176e2ee480d87650f8e0a3c1ce839b0ef2407635980d3103b20f43c6c8230f191de60fc8411093612a424f8435087216fc2d3881d0ad61de42fb85ef104a1844508501b806a07e420887851096034c24d84392033153c3855017806a07e420880a9047e0e640b3828f0f8e1d943c2879b01a6060424d854f087140561918697047e0d141a58d751b1e0e6432686f3051e1f1c3b2884b0e093fee1618d1d056e358405482c51b161a5c11f82a10c9e129c7fd90131aea0e6414787c70eca20e435950138072103c1a283471a56363c0fc855701a61084808c7890fff21543ff4ffb8586347401c82c51b16129c327840f056e358480780a90d2e08fc150824304c218ac3348d8f0d6620e441d87650eda1f1c3ff828f08420e441cc85571aea3fec695500f81521a5c11f82a104860044015805304ae013c6c28d2b081e193c25381f901a61e143c487650eda1f1c3ff828f08420e441cc85571aea363c806c6f9063d402e0278d2b00963474015800f081e090c31486450cca19a46c58d8f094e155c21087ff0eda1e2414d8d6101520ab40fc80d2a013090c029866b04bd401e0558d27026a401617c9003880a34e2800c8550f713ffe03682709ffb1aac05e829c9ff705b418f4ff985b2349a7fbc6a705351b362f785a50c311b2636486290d993fd63c9811b90be1eba08cc119002e046a720c341068639027f9c0bd0bbd3fc605a8fef8172177a7f6c0b70d420a7a7f5c6810d361b827f4c6030b5a14e430c4fe78c06151c2d285969fcb180c295848f09f53eee3028fba9fc73be42508ef488e711cc23185969fc31a9c36d4cb9997232dc2cb4bed97da2fbc2cb4fdf873e0c8431c829e9fbb1aa414d4fdb9ec61ba47b24fd987f631b27ebcfcd0dad3f563a487470c853f4e55a821d1fa307b401444898ce609a2241c4890afe120a7e7c4110aca199c21c4fcd8d4a1a8c2ef4fcb892a177c35185009f9316d40ed4fc78b6a07727e2c8271f87217440b481983da02fa3d6c81910ae1eb27e0c5e703f618347dfc7ab10ba209a409c4970a011dd63ba88129f7b181421f848f0a5213ea7ddc43f09fd3ee63a287569a9f353c6b2827f1ad91b7e353829e8dbb1b7c31886dc875f1ebc42f87a283bf16dc0ee41d583be160c0ea43ad875e17741d64ab5836207ac10e49df8d6a1aec32149b3956a277c1dc89b2956b0eec1e38ab49f6f147c062812a9f6b18040f18fac9f671adc35e86429f6307bc10b4faf881e148428d841c9f5b0f7c7d44fab8bfa16642f1860e9f53069c1004fa78bfa149c2d086129f4b168430540b3815e02cc2ef4fa382da0c727d0c23b04a1) (ReplayFast.packedGroup 6 0xe5c6c686950dc61acc6c4849b094e3614208865d09ee0e4442183d303f234e4695816d00a2072431f881f031e12a2421cd7917722ef41ff84011b061cdc40f81ab06d20fca40fc65d082211cc21884350b5601440ed44f78736351c1c58d610576362c32883971b1a08ec1508d79066a0ae468e803704aa1ee442a883b0dc6362434a86b3094e361432e841109361f9c0cc824917722ef483a83cd1a5610040b680511b0634e431f8435073e07240c7847309531bec18f449f849240621cbc38b1ac20a8415d8d8b057234740cc81bb09ee0e6c6a3823b1af20cd4328803704aa1ee442a87e710761edc42d87df0d6612a424f86cf1af20e6c6a3833517762edc5de90031b0610041e983cd03ce0e5c2df881f10ba210c3768285071d13de1c58d610d4e35e41cd8d4704760a8419a82bb1b16194415c8d1d006e09543dd884110a22ef431090031b06100427b87051b1d13de150838b1ac20aec6c582b91a3a35e41cd8d4704760cd4328803704aa1ee442a87e709ed400e3538249073e0a7c36c86dd016e02f433f84fa89ef1be46bc839b1a8e0cd4150824907a60f340fc83911a560a7c1a484de87170e6c1c58d5320e60b64693828d17722ef416d8d8d080e1db427b81350e131a6c169438b9af20e6c6a3824907160a146c4867d20561c2469382dd1b050e2e6bc839b1a8e0cd40cc81bb05423fe43db885b0fbe0e2c1cec249206609bc03686811b1a0b84693438b9af20e6c6a3833506b20d9c1c584011b0506661ce8d53200601b40cc8d6120670924138826d0d020d9c828502b8cfa3ffa801c39d1aa606646b08d2705ba0b846c18d8d0d021c227fcc39b1a8e08ec801439d83323584839839d1ff1400e127904f049a19446c790331b1513de81586d90dba0fe43b6862709ee0e8c1d081350bbe0b4c3aa86c30be21d821ced003073a34e2815c6dd021a1db2814c06b0b2d1fa642087e8a03305b41a4900c8edb101c17d470984920d9c137455f8d260e6c6a3823b051e0e546c1836720a50e7609f839c887317bc2b54199854209241cd82bb0572362c68e9079033234ac2af843906420c6c00f83570dbe3634371876c8c7f126c25390288abf07e41cd8d470476194401b8d79066a09543dd884110a21ee442a8789049218ac31c863f0de21be414f8d8f001e0294384902b01a510e615c8d1d1a5607e41cd8d4704760a8415d8d8b0ca200dc6bc833504aa1ee442a878904922ee45de9019001e008c052829509be034c1ab849b094e36143338439086a190c2af87330882121c2cb867d0cee0da46a98d8d05ca360a80cc2b91a3a34ac0fc82a10576362c124829f0dbe18a431d86931b1a0e6c6a3823b0ca200dc6bc833504aa1eec42088510f7221543f3883b17722ef41e986b30dc6100424d84a71b12360c6c2836906d611cc218854f0e721c2c6c741999af20e6c6a3823b05420aec6c586510572347401b833504aa41e43dc8855107609240cc83491b1e41ec80c4fdf84920d9c1908fdf0c66005c13a501982da0e6c6a3823b0ca200dc6bc833504aa1eec42088512032065283dc39b1a8e194400780511b0a129c3598693053d06660b682a10576362c15c8d1d20f20e6c6a3823b0ca200dc6bc833504aa1eec420885104920c7c80686390de2363c384854f0332003c14f50798736351c11d8651006e35e419a82550f7221543f38391073e360c20083cca0ef02dc14d5075857234740fc83d0a0e70b5c6c15039801a40e408950718bbe02cc25e80ec9007208c401506f87360abc6a3506d8c4e1b62835c0ed20d312fc26985dea0cf11042434a6184f6354a52fca6114be0eec4cd506582da01240c95063855e0a8c1588d1d1ac2362c05886a120b541860588296a0bf1a5c359505d889a1a2a82dc2b9053941662218028a0af02a40695055881e155c20f5053849218c431c827500320c82828cd8d05be360a819c6610736351c015803f007600dc6c28d2b1a3a10442b29032a09f08ec32a8341049d41360288565033509ce0398272a0971a0c2cb4fcf80a23f3a824c69b0d89411e0f981f1005141160b681928f0f216c3c347638ec6002a821d01b1b154106036829b0c6209d281fc1f1076140f611e835d06051d9e3b3800aa07719943625039841e34e281bc6a90bbd40d6208903389a210e2818c40f0ca6155c210502f8b4e15aa266c4cd0976177a1cdc39b1ad51f4e42c87d28eef07143bb87a8a05b176426d47718e1206043b88852a057126c815476f8ede1f4a815c54f0aae40a621c8d84a04f104421c502580e6165a811c6770db1404e33b8690a01720046bac84110a11dbe42c87e28e0f20043b788510e0d20fe136826f002e18c414f47738ee620fa3e0c8590f81213e12180530cd609823b6c7391b111da634e869f0bbd1d9634d86d884d7190c014826b0c8600a439981b906e9137e00f8291063d0f3e12186690df2098c008831c873735e426f8d2b066e0e6c12187691ff635841e78d830eca097c006826d06ce35d41cc839b0ed23fec6b083cf1b06090c3b2825f001a09c43408d8d0d3209b41b38d75009634740548359109e137c69590150faa1db415487c9051d0f3e3b4884f20160f3a3b2c4df1a5619a46c7839b0ed2402432f8483202619143138ffb1ac2213c6c2803d081e090c137827100ae01b469380ab0eca)) (q (ReplayFast.packedGroup 6 0x179c2db860103fa1c0438c87170e2a22545548d530a8a183c0ba8827200a076c42e8237028a054c04c8093102e2a9421b855908322a9c3a884d89a3b179c0f186011a3a2aca78fc41908ad347668e8fac9ac3013c0ca4851869e21441a847b38bce078c30087b295831c9484b4abd848e3fda2b5c5470bee15aa47bc1f30926177a44cc54502ea1572428c04f04bd21163008fa885d71d6417547998ff21e623cac7a70f2920be6c88d4d04f63562407c85f101d20b63a290328fbb010407241c7848e406a0dfc1c70aea06fa3edc547210d15ce28885e70bfa12343e387930f2e217c423880f1056139c2b8860c86cb15d42b983648f9b151c83647c7818a142409547a38a8e1f1a213c84710890d8e0d1907e867b3c7c70582e11e590bce213856685db151c2fb8725205d0bae3a28abb145607bc17583f107620c241e28aae85d72aec52e8ac505e6255c0f785e70e8a2acc19e83b107660bfc14681a30b420e242fe83dd04ce0d8c3ed87dd10be215c3d188250f9a07147d282eb05da01fc28180f10d9e138c55e8fbb15810cf655d82f312ae29741c485e70bfa35847fc90ba85e707bc44c874503560bcc1f890b50e5e0ec41d9837506264302179c1ab03de181c44c874515660cf4428821d0766087c05b90411576297417983dd1e490cf652e8abb15660df40d581ef0bce17f444c90bb0fea099c41782f5105a0cf4308821f0a4e23da841c5b70e5e0c2438c8351069e420c39f50878e2e421a860c0b700da40847ff8635005142662ce9098a12f151c2fb9096a17b06ac303821f042a07740ec8105217942fe33e873e9a9f3ca41448d4e9e4b099c792433d8c0e085419e8e74a17b061485147d18ff21f4285dc3d508051f3e42387cea17317e43ab50b78a8e425a85ac607036e07bc10e50b38b2616441b850b18bee1d5a857c0c503f50dbe24785de86db0db42ca836ea15b06bc855c5ab03b142a62e385c9076136163038d84a14f080452cca590805429604c8fc6a147024c0468028a143217c3ed509f9ff2100a2b5c5ab0ad542761968e668fef1fe43fb4811908e204284dc07b038942660bc81c29f530fa47d45097831e15aa305c59f0a42182a84ac10d1f79424e33e8690a12302cc014508f8aee0702846c65f04b942263039088a11716342ca908987da3ec2843c5f70ad542162f38d60a0971fbc3fa885f105e1ebc416904b0401420e32f818b04bd10e62d7854708711ece6b081a1106208043fc87b2a10317c429b8618a0ff179c2d08d61038641f641487a790ae1e9a83dc72d0e56190a803d0070f5d41e60248193003e03b283ac6590d211e862a387a0a0e7151c2fa856aa0df151c2b5506d8846159a831c52d091e135a830c6590d89414e2a38566a0a320bc416439d8d360e7218cc16d06310ebe1d781c2814706d422185968143028400680a2a09f180407b8204a09715d430750438e1e1c74321503986120eb2819c309076140662db81d8a00f217c41250058b6e2ee2801c1ed020a0852693c59d0a8a349a7fcc82d105e1fd26c6c5e31b193f7e39781b71b1f0c241b84d8d82f634aa6c5c17d1aa536161f881b71f6135862d0860e900f117c40b885d100d2eee2db8bba9aa717ac695c5450b3215747e28faa9a4f15740e1881710ba1e9268ec7af10be20943074bbb844206ac0ec4bb9835e07625dbc70d0e2a190a3d5c85d0f552a8e2938a5b80ee04b252cc7af10be1fba428c1ab1f611b3630186cc84a300fc12847c78bea108c2b447b981623fda3bcc6a70db109ce122868304e51b6e396904a8d3318f4318806704e1157e02480ec895302c407243a18fa61ed21cec6590d8d0e2e09a80e4867b01b413641998d4202c4160829c81df35ac6bc839b1a8e0cd41cd8d47067a347401b838b01de066411d839d07220e7c8378d61049a02a43da87b910b221543e38789051e1a4c34b86991b1636341d0849b019e047c80243a1a0da1b1a1cec3a1073a35821d0c0ef0332092414b8299003e02dc3538fdf1a4e36341738d52873b03bc203819905f234e409f8d2705b20b846a98d8d06ce414c34086d8872f02ec2ef433d84920e841cb824903320e848308d61067a04d4077819920090cf61ce8d8b07160e8419e8ff90f6a21643e380ef033209245de8d2701560b646a983670abe0b846c6868104ea1b6c00c8073064213ec31584bf0d8d0e760778249073a005c0568850873b06643bc80ef095203bc16c8d5306ce0e723bcc6970736351c328838b07420cf47fc87b910aa20ec24d86b287430e2c07781991af20e6c6a3823b07220e7c6b0833505463fe43da88590f8e0e846c58697200e0a3a254c7791a4d0e2e0778d790736351c13b82851aa60e2c6c443a1977a2ee407783a3074241a40cc84a890a3349c17082d91b1a354c340836704e91de609a903901d112a652d80ea81df12a41cd8d4705463584254906f1a3a0664124839b1a8e02c4158904281d703ac00780ee895312a43bc484383760e3a40fc5b30b2d1f9e5518aa106fa29623bccd83033235e42008aba8c7f1a04353877904e913de35082988953102c69c43978736418c6a3433d9af20e6c6a3833b067a34ac24f8d8e871709241b3867d04dd06660cc82a11af209241cd8d4704762ee45de83350716358415d82b91b163474328803704aa1ee442a883b0fce) (ReplayFast.packedGroup 6 0x3dc1014fbf9f7e183a895c0ad01c944a60d781dca24f14bc892c43f09f1448e87c8826a2434144308511f8e561bfa88ec59503b1446e2ed84daa233178c2cc85150832432a88bc10b005143368668544a22b10dc33184daa22743c43ab5111862a1bfa887c57f0b26076a83fc43d20fd44363359026a2173b2473d827b1cd144262ca81dca20f2044415510583560772272c50509c90f961f281e9215d440e25386eea20316f40ff50ff887e14f287ec4170ab543ee34d86c6a1f3031425650f78bb21d5a403c4190bd2201c2ad50f5809a10d2879c6fd1f45423e22f845d0aae423a878c5d909b943be30b8238a1db00640c950eb954e177a44cc701113112b62f687ab100a07ec2de84aca1d3012407250e78e620c3437f40e9816603a23a4c1ef061242341d883ad0e9241da872c3ab0bbd438e0f7821ca1c3007c0c950c38366430a86fc0b7157911662d482eb0e2e05d482981c1082e15dc22c50dd887e13ea86dc49309ad43660238432a1af160c10e50d58cc21cfa869c6610d89434624885de908f06e442350cf8342078c0ff4fc58236209430745599f8a1562866cfc3104e183a865c55b1f86209c30647758eea2122864c1b10051431e10a81ef07e943162d0855c9a5734ac24250c3861605ca860c667086942ee24784f8a0ff1b54275505b891a139a825c64b1f4140be3068fc50a8940860d8817281df03bc1cd834ea02b197421a4fd9816203b27e9c0530cd6098a7e5c11b104a1572272c48d09c93f06184836c9a57164439f4ab980a210d24d7c4b70bbd2176397873e8ecf1d9c3be485b80c601a427d41c58702071242cc043008e15a242bc0690b2d21562159052909b2ae44d74847836600a2420c5ab205d17f62fe907e907f17f482548378c0e3f4a419c5fd1f81208e2f18d2a904318147e5481b8c0e3f62128c65704a1028e30380a28c7f091c41f44f7848e13da309c24720b51806123863e89bf008426f4241848240522ffc2472041080e30082028abb17f4309430584820c12181c24106050c1e120830686030904180428f847e0a3a20ec40f0839107e207841e8843103c210424f8476093a12ac23b04a9139e2ff84e68a8b15142ae45598a8a1562308c5fd0c2107fe30081fe840b180410244eb8bfe13aa272c5ff09c913a62ff84e884a708ec129424d84760932005c85500151e7642a879c8eff21543bf476790b61d9a406c85b10991ff642d87fc8fcb216c3f247b790b61eda3cbc8470f2d15e642b85788f8b215c3e2480590ba20323f6c7ed106d1f863f688048f03208c3c0479f90821f823c8c8410f3d1d8e42c87628ed721643c84625906618922dfc8210b7d15e640d857880171dac00550b58ce609a611e82688c1717f430550af834e080630082008c1b17f430647cd8b4e17d43e650ad8356085a179c5f705e5420630190808633092418c5031807a40c283bc24720ed3ffe1228ffe8f73091c3dc4fed848e3fb2806c24920190f3e1a383cea14f1a047f04fdd848e3f72409c60510251b7e12386de84c7090c131426184860982218c411086110de20884368dff152c37f41738a9a05ca12ec24304b9097e121825e84eb091413a4297848e0a5a30cc6030c3109c6122827084df0914137426d848a09b22b7c5470add15a62a385688adb151c2b64499882a1262219c411086510d6208843489f7181427d444b8826112a14fc247053d0a661238298853b091c14e429b848e0a6a27ec60509f913e630284f889ff181427f45018c0a14026a3c39b1a8d0c7e124831e86430924190431d84920c7218dc24906353e8e1248fa2a12f06bc0ef421b8c0e086a10ac60704293ec63038fb0842f181c10b42198c0e08627d4c5ad1f5142361f890b48333091c0cc502b848a40aa7fec2471ff93fee15b8ffa956b181c55a5087808e026a83ec6891d9d0876303821c9f4b11042cb41c5834616842fe81c520fa3e92842c48f09b5420e8018028a0db14d424042f38a8e1c8417950418c0a10fc2cb502f83b207740c390a2a007181c801501b88d6165a7fbc3f1036e0dc2693c3810346349a7d6c55719952ae612d8ab89f53180c2f885330c310d8e2fe838106c504a606281289aa7197c3484d1d835e076a637c5fd2109217e082810900511ebe42f87af1089183e2fe860e9587078c4224ac1831e42b255dc60103420802558c24321192aa62f98fe8954f1d0c3a0864284b72aec12d83bb156d2a962e485dd0ead202642b88088ff341f40df47a98f5211643fc880a8fab21543ea4aa1818a36ba4abc14d09a9225e2d58ac09127037c014455b8a8a156a12dc75904b5205e30090a68fcf10f422e47db901e1e4a2b3c5ed215d096e12d8ac485d716a43ed425b94ba0bac55d825b078a18042b38aaf12ae1c64184838903420d440ba907e8acf0bac55d825b12ae2acc1ef87b284b70bac55d81e30c02297412d8897078a2aac8418ab106fa3eb41ef8a5884b716dc55d8a5d102e16642cf83c51a3a1f9c6a9872f035e224c5548aa50e7e151c2fb87db0f9a06342b38aa704b611bc23b84730a3631bc5de828319b11f9e40b859905d62aec1e28d1d0bce16dc0f187e7212e2b0a3f3c60115420f7c82587e69e4b0df420147e78fce100a68ec7190e2e2aa240bc2eb157634741e28817155e354e1849083112b090c1a74817835e))) (q (q (ReplayFast.packedGroup 6 0x206c2c7857d0296051c0ee8a9497ef3194302860718d20bc408c86dd180e0b8463a481b98ca18143038119180e0b74636881b17cf48dc1fc4bdf8d72190a54ac6030c0e08d461c4a93822a2f5c15c8c689447181485348eb8c0a1a9c33b86e0822b48bc08a47a58dba2ffa1c7c0b70dbd045691685d10b9e181c08a8bdf144601dc1c78175068a073c1da8be711d60e6450c8947034216840e087a50f56267c477c1e30bce07ea1c7c115144648b4301860715260e3c11982f117c50e3e91681151446170454983ff179e0c8c30285cd0c0606ec11588ef17ee0e3c29e853f08e213721c7cbeb0c0a180c29e853f0936130c226847b17e62fec01e8649083a20043cf838e91df2a4c5f1850317be18142e885cf0b9a181c2e082c5080a136c08c8bef076623bc5e5839524652a4e3018607046e05445f14a23822a2f8c08a8bdf245a17442e782c514460ed45f3839914fe173c301858f0c0e17042be87570696102c53bc1db0469288e5ca85cf0b1e17042be8345068e2f3c3ab81db24722faa475cbdf0ba2173c30183b514462f9a08ad22d0ba2173c30182c9058648c44758115247a0ed46568a23873229f208ac6070c0628843028a93028a23c407c8c11015a0452475c2c9058648c491686050b9e181c2e0923b11d60d1c91e8757028a288c47980f9152923ae30285d10b9e0ed46568399246629e4475814d01c232f42828a76a47b2ea42e7858f0b8215f41a28347184a1d5c65881db247148ee161922d0c0a181c6088133023148e60de8950a46f17442e792369a571c7c69551498b32452291bc309076948d638c8756a46718143038a1901f229e208ac063022923be302860311e223bc28288eca46348bc64682c317bd48be15b82bd17c548b65e982c3188948ae30286dca45300dc12652278c0a181c05b806d023948966588cc1050a31a2911ccb5191a0b7c6645221850e359290fc5b30b6e027a90ec34f0aca0d32066c039083a4044066521b80e601b427d52198d420aec83b5217810a48563f087829ca74854729833f1dfd4856197832d1c79484e0bb83870bf948462d8822d2101483e36a850f09d1483637c831c96d3146c5b4520b8a0e142c5b54b698a1e14845b451f380ca072c8f952098b5217dc38b9052a1d717e487551fd88ee197402384369a5716dc0c7907323fa15b23d6c5b31a5515162a287ad0acd481e0b580b5005148162cf855ca40706dc1f78225043548062d58093031a075a8ffc299053e02c416a503d8de640f28fec72f035e1cfc0ed8f2f808e197423b84349dbf1a8433282bf0d8d355615e804b01d935266aa8f091dbe09f46a44d559e5e09dc1418d549e5f35ec13c8f2ea3f7109c41551f98bee17e481351f79dee0a8c7a251f59bc60abc77b4d3b9a7639f413c8e6aa3e7010c04f51f1834645828f7c2a905463702775cdd3055e3ba26ebc35702da0c826e2cdc505520abc7754dc59bae0a8c6e251ed826a053c27d51eb801e007c0ca51e9801a00640ca51e7839e026a8f2cef105623db28f1c66504bd40be2cc902ea3c31e6441851df818a04ba8eec66904b9476e6d282a31b414766025900ea3af02cc87451d5803e066a8e9d05303354746332825ca39f01240cd51cd80a200a28e5c4e90b7218328e4c5e50c19471e2f2851b0c194716088810f0051470e05880e6a383013c2b751bf809e014c2b44aad95d61ac455651bd83de08ca8ddd06f20a605b40288192a373171c2e483b2a36f1b6c13a51b58b2606d427d91b3892e00a23d1c5a70f4546c62d38486a35f0124026856890bf468442f50f3876643cc1d6485f90be3f468d0821b043206d47e85175809645d28d6c0ad022d46ae74b83991d0546a62ec84d4a34f07bc10c51478b06164c24250afa28e42ba8d2c1a122c1468e223810b09f5462e8d1832f2315468e715833f1cc946860f581b1042d43362f190cca33f44cc20e502183d640828cec1b12111466e0d085fc89e713cc29e5199834617f28cbc04101cd46562829193891a13a28c8c6fd063943260da90c8875f05e42ce81e3075d463e36a8b82a31b18e4363518b865a38921d7c1a7075e42ba8c4d0010f11461e1658fed05a946168c282a3055e373a8c2cdbd05523b928c1cde905523d2a8c0c04f22ff19a4131517d87d20f8c51f517b83420ebc55d517980a2409a23cc47908ce165a8bbc67b0cf2165a403c517100d45d633282c904c545ce08682148387068c0e151718832156a8b7c3b11fba0eb28b6c00f053545ae16081c6a2d30a4c32151678a4e18428abc17722ad45961f583092151413e0d3904e833b01e40df4197833a00440cb51638a3a0314419516182f217f28afd10709d5457602580e4a2b702dc014474987de1d223d7c7af104940ee350903aa2b31cbc89f83090e7e0d441a7804f0cbe097a8abc37b03854556058829aa2a710542ef5151820207fa8a7c19f06e14536418914b8f3204b28a4c5e30c19451e8038faaa28b03dc0965143891e1372827c3e9209d450635580bd053544fe2c1858107d6363a89ec3e7040520b60f7882c9ac30c244168351069e05ac6b0513b8096098a89cc69b0c85189631288030839440607c910109d144de0f483e7157544d612f800d04e1071603c81c4a2671f843df51318cc610d2897c1ed021e0852100c1e30401112e2258596a25b) (ReplayFast.packedGroup 6 0x17442e682f10dba1a545de82df19c631d412b82c305d202fc6858289178e019c1368271013618d4014818521850ba633e8271003a005c006826f0c0a1b7412285cf0b9a096416286ad208629f49228b4885bf49044758323022a1a5430286dd05d2303416f8c1885d30c8c08a88eb0d2a0ba41708c97182f10146204bbd8646045434a86050dba092c6048bbd182e31e414282e1193d305e08a86050dba2ef433e827100ce305c1418c7985c2324a60bc2e117492ef65de8ce28d2b181436e82f105420adc15d82b90d2a338c63a8bbd850a0a0c68587df178d1a5634a840b18711a563028603177a33845f586950ca200dc12a87bf0ee61acc24d84a50a7a33625dec6050c060a141418bbd00ce09c433e8bfb1a1200dc34a865104aa1efc3b986b30936129429e8cfe977b18143018b95178a00dc34a865104aa1efc3b986b30936129429e8bbc9813304c60382850506305c3ef8b9691d7490408a860511d61b746044c19980a101460a4c09a486302460c8c8905b2329a604cc0905ce0b6c6064c0998120b8463c5243856e490c9248c0905d2101c640524985ce304c13b8c06a4873224671827718e923ae9208115182232c463e827f19820b9c16c8cc911d63232920c1150c0a181c078811905e232c49218c7d04fa4902923c58d0b1e0dd2036c06d04d949162e7858d0c0e439c37f831107f9490e3028607182204647ff867d198232c41449241975204e4622523f996a17442e78c8d07660e54911c81b165540ce30390331492206c1ee8bc1146d40ce30283e102022d6a421c84319012f062e885cf20652e865d08289050631c25d0cbc1050a2e82615c04301392f5e33e8a7c952f31a465882770506489463e87df1751287e0338270908709bc136867d00ce2f023f2c06704d91f7e03387a58cfa09c208ac7a5022a181420486dd18ba0b9630282d78daa2a5a08ac5cf0ba20b5c1d8830917ae1e941d986050c06181c08a8c4b04660bc417286dd19dd045615081150f4a0ffc16b83910b9e17441d8830917ae1f943ef8cd50646210a473c12100b202023f2c3230f6e1f9491483cb18da07e41a28c2a911b28941f48a7285af1e9416b8bcf0c0e488c60a888d143e239c1788cb4911b040444652238c0a181c08c80b705e21b7c1728cee943f181430380fb01ee287a16bc7a50c0a181c16b82f102321b74911923d85be30341748ca685bf0b7c16e8c18a447181c3028119192e30547f5c2e119dd0b5e08a80c105a2181465a8c8d05ae488c7f58c7ca47707e44d54b498b1a163c1b8830b061a09aa446c605152d1f66226853a8f4b2a1c44687d9022a03045a482cb24661e9465a5239880232c2919c607073e0fe25a4ca7917ce2d2267bc40118912d262e885cf076633dc5a4923918950b961728cb49693429c625488d911a2a1a53dc59f169122362e885cf14f6429c919888d076248e467b8cb4a47318140ab813f19ee1b746778ce9182a138c54b5237a312032a919c58d0b1e48cc1b852358f6a1f4c181523397ce1f641a787d9022a030453c82d5245b180c85fc7510ec1429e3018607046d29ee6248401189631145f38a79857619d2446c60707f51f6653c85d10b9e1f645f383b28fb31f6453c82570486173c2e082b7057e0a443ab8a7b195a0d141878c451a1e22340144d0f8c06163c303857d046a08dc04681da995b17442e7858d0b1e181c1d8837307f529ee2e787d914f20a4c12c82430b1a15f453d86ff217e29f6138801d0c8529ee2c6857d061242fc13747d994f20e4408a82a1064617442e7858d0b1e181c1a3834b076a0ec415b83fb06b20dcc91386030c0e32b46228c251822059c1808237006a07e405387d9023e1e340654a79950e29e41dd89ac94f333dc4cf860514f2181c50c860314fa1ecc0f1894714fe225c53d8fab104a046c080820299ef2a04543860707b62892619c629053d2ffe1f38a4897e7019c5f6c68104e12f6e30286070276046250dc60707f1206e30383e107b228fa3d2c60707c2289233ac5cf0c06170491a8760849b047c073411590360454191858b0b1a180c2c786070afa2fcc50d824d0f6a1f0461982b917da19d45ed840707f60d9c1a787190ec119d615c86050cea2f2c17387a48ceb0ae43028607016e046408e82f100ae0fec36e835917fe19d41344c3394362fcc302860718062fbc64b922b19de0b845498c149807101c5f3c60717ce0fea50dc6050c0e2f8c50d8c8d245633241708c11015a047403682db18f9286e5f98be310360a841608323198a194412787bd0f021ed43e98cb5180630cc5fb8607143530ce19186030c0e0ffc1fd83f906b20e441cf8cad060200140038c45046e08d408f8145037602045d44c0386463314328824f0f6a1f4c3e08cb50c0a181c60183ff07f60fe41ac8391073e32b418183010c3e001c1348c7d244e30440808a9698070c8c6628651049e1eec3f48cb50c0e30cc1c88c0298670c8c1e64c0387f22fde2048c4497e717442e783d5179e0ec41848bd794e6181c1f48a24979f2a041f3860714490b961728c7d244e0ba46084a9585ca0ba463c902b1819093611d82a104a2093412780310076192c32a8651152a2fdc1638bf3172a2f3c5eb8c0297ef2f146198d0f19ee2f5e2b291fc952b34241638bfa952704d408c481b822a2f5c5498c6917ee)) (q (ReplayFast.packedGroup 6 0x288e6368c6905460ac46468c7d19891b8608a830d0dc2097c027804514ee3112370c6690cbe3032271c077025d0c3608a8a230ba2173c27183d507662eb49238b9d048a16342c78371061a30e45e786e118120b746498c65050631c41428ba5193e1a6453e46e1944617442e784e307aa0ecc08a8bad248e2e74370923c973b2f6c5e78b9d1ffe40ac313825f17412eb63038c1322fa0f9c5804b9d8c0a181c006800f0239288e2718bbd175a138c5e58be7080a2e745118c04973b2e741548bd2973b04546028c4917b62e7452e828904fa31548158c3c979718143038c15023204fc6254bbd992e305c5f34bad89c62eb464b922b1fd52eb62718c02934f19f432f91348dc3181434082710dc200345e544e3822a269c27192190d4248ac14c829b1782005c5d68c1519de0b9c1368c80975b2ef427189a718720454350829b001e478c058840b1759138e5de840b134e04546258c591872138c15a8bd30162012c620cbcb053530e608a8607145604541f383e9156e2f045594c138c0e45f451b4b49868a0ec2549c2970532003c5e549a7934e10145de49a782ca04545498ffb134e101c271884c934f2a4c7fd811502ca13dc350829b002e02c413683eb134d2a4e303840707f248cc6564a238c0a181c54949a7975a21320b2c1651691138e62c82b1187105961ff90a7022a05940a2814d188232f40998c112456332427189a71446286c60949a78c0a29741e389a698ff092412383b498fb02c48b54c4182ca052c6204c7185460ac465146ad8d5a190a635c6310535318600980ec98830ffc8534c13a44a012c12f86691819301e6038c1318e209dc6424c1384fe0a146304c0798fe337413d8c6a97df012c8f14bcb8c52097a5cbcc4104a52aee05882969437197c3f5c04b04bd0ba60a2823682cb0ba455d8c1115762d2450d83ff02ca48e465a41658ba2173c3038c6d0fd6059453b4abb9692286c17483ff214e04fc5e58c1308020abc60a8abb180d286e1748c7d172e301462583ff0b1a163c3038a1b07f60c241b9922717cd2e5e63e82e907fe2e5c60887eb14ee32d42e885cf0c0e2fbc0b2c34514360ed4913816507f52fbe3f5811517dd2e5e1ff90a718fa0ba408a813f02a230546098b971576301c1418a5c98fb0ba41ff8cf72472429c09f840118252eb65d68bd298f319f41374c738de60c1a636cbe3055e31a2612c03710352f1600b829a94fb19f432c8a7c957717442e790a702a229dc1a28a1b076a3fec6564a9583d22aea33ac65f17ed0ba65a483ff022a19d417482430cca2fdc9168a77068a214253bc6030b1e181c2be8a7685d32d2454a8bc50cea2f8c1ff8c69055e0ba4303922d069e0d9c1fd42e9822a0ba452e467587fe19d2606c58d0afa1cfa5fbc04504bd2fbe5118a5c97d70abc6064bb386120fea5d0cba1176631aa54aca9517de10045f54a95952a48e454a8cb4978f2f1c3de4a9587fe2a548534bc78f0202025d9cbb1050e337254acbc702ae054408f832317ee092c01b8a95184a33a466a8bb319d62e8402c845524520214620c7810f7930961ff9032952b029c1ff922b0cea1ce432c8037023e04541918c250caa09543da87bb0f7a407c6ba878d0e0a033c065862109360eec14786c70d42329c54a8c96984b33c42008ce697ef055c0a883ff022a17342c5858d0b8215f433a922d0e7e19645fb90090902135c3488c198c621b1a5fbcc6d080231aa5e3c15702a20ffc301858f0c0e15f41578bc717ee30341a58a76981b0ad46394bf78b9e17043ab8a78978f04542e685c105522fdc2008c6d178e325a5fbc5cd0b82324c6358bc79dbe402426b4bc587fe2ef608a82f4975b0abc61c4b49988a0ffc3038c4914f210046258be724660fe46568ffb069e1d4433a4a798c061d82511ccb118d20a0c5d448eb88f60272421ccb118fa09fc660481ba46e09523f5c139214d1a566348ba9050e33021d0cfb30ead0ba66588c6904ee31f216fc06704e905962c6858f06ea0dcc9198be6822b0b7c1748be7022a29e4658411585be0ba45f386950b1e163491983731446091c30383f90526045412c82b7057e3324662816504e229f4922834b1a1e31120b2c67d0dc6330208ac16505be0ba45f386950b1e163491983731446091c30383f90526045454b834f18ea0aec639870f074219f43718c70874309c453e80670cb62e820b2c6950b1e163416f82e917ce48cc1b982470c0e0fe4149829107220d6408a82a10646092c1428283152e0d341a782bb057205945d08bc5175a2e5433e865b0ca200dc53e82550de248d20b2c067008609c431a867d005234245fd8cd102ca194401b830107420952174c69505be04542c6858f17821fac1ba82e919aa31b4142828319d61f7c5d9469585be04542e885cf0c0e0fec34a87eb10360ba453c83b2903733546368277050a0a0c42147eb8d2a0b7c16286748d2b0b7c08a85d10b9e170454b8cb1196a48fc15f922f08020ba41d88347068a1d5c61281f913dd0ba6303881b17fe488a16fd241022a0b7c6088a97245633241748cc105c2323415f86e319890ba616f922b1992045454b9241182223ac1ff82a1064616342c7867d04de09c40338ba905c248c4053802d02420f4c0fc8c25068a0ba41b843d387a6032c3c687ea85d32fdc16fc8eb048a490408a83230c0a) (ReplayFast.packedGroup 6 0x17ac2a251b5836246d2928d25109ad4aa638b87cca54f0d1c37c8728a54b1a043bc52a387c203dc17752a182ea208a94fd1fd008e10dc333873ea53b143c308529b8cd21ca2634c68918d14a66168911d05954a5e82790070c214a563308728a5270c4c1b8426b862a09aa948c54d0a960c72947c45318d1139e88384e69e03123c780528d9f7a2b625a3c521168d071629381c49f8b16a48394eeb8a5e3baa0f4cfc503d14a2e24980bea2a715248a9490b8a42149c485528989ba1364247853e82e70c4c0b94d9184923642943c0911f914a1624784fca5071b043ab528189b2136c2b290f6a4ff1e4440052418a9a152c19051cb891e4904280483589c6076a1b7c60506dd10b621685688ffb1ff441a510181f244042bb84ea9e6b01f46b641e983d23cd22ddc5bb0c1944f63d8811b102220948e54f3581ee44f23d7c7af0c193c4e6c48f1304f23cd293ec3c1164d3efe2f38fbf11dd2d1e2878b46a12316240d69090a4f711142cb520b80a21202884d20b104916062c09108a4f30f04426527787ce2bea93ac3e70f6549ce0098025032549c605980eca4df41bc2b785a7202d2d16290851b168949b63319026a4d705b4934c04f03352eb60288baca40b1fd48289204a4cf10644e752658a421572931c57f09f549860d783f6a18315a4860906e89cb10f49028825101e139292fc5f901c21b04922525d809e403a4b7d0e713be1d5a2dfc5bf12dd339e0c28ce680ab16d40c68054a22347ec37647118e22444292dc257059549661248247075948fe29a923ea1631c948585257a346411a92ac6630cc2414a3bac50b087a04043ba525380920652905c80f2415494633186c4a49f18c4362524d8c7a1b12814c06f20512cee0318028966b28344fc841914052cbe5978b3b1669339e0f88ce6a22b445426b41a787be069c40b524b8a6e1b32620c04b01620af46204ff59fea080a924c08d19d2057a923c62d00514916247852d09b5490e32582548eeb1b543ba51afa35e039a02ac42910b246bc8df8054a48316142ef523f81c2058a91ec5390d9948e62d88618885710ac61e5237815a058a91ac3c513c11dd6376877509d548ce1f0881689df13bc2cb523187c2080a82dc50520b548be3998fa481d30a84074522d8cc610c2914c43f0a5e331252cc1e907b6296410152278d56126282cc41320b11e1e3c3877c9677106459d52258d6212c2911cfeb05a93fd67fa812aa4430f7c58d4bb3876a2ecc1d947218e421af43ab4fbb8a5e3eea905c5070202343a8ffc04b1e3147be19f8f0ea3cf174c28050ff8c4e43fa61cc635082618ec20a8c38a39302b48e451e387d22c6a8e4c063022544361ba836d0e620c7a4b8c053221916fe20c89708af315e42df47958f2a04b28d9c04f04c1463602782629baf375c1a751818c5218ac3a5517d82da0c7a8b8c26d04de01c436d516b84e201c41b851578d62031c6f25135817a0a7a2dcc62b231912ce1218247059509ae124831304d512be25785b909653ac62038eb0a02b11bc80a44ed89da177a88ec66504c1445e35086c2a1ff18c436150cb8b02160c1b850a78dee1d2a3b7c76f1d7140f6334903585861faa3b7ce33037a34f21e5c76f07950dae16286c886d30dac1b48596a06715f42ef502f8cc2198c2b74feb8c5618e43614fdb8a0a4722131c66504c53e2608391169e770a441d94f198cd20982780c4470a013bce24290ff09053bae21f84968ab3145420c85590c19367627e8501087e15026c8c243069935561ef83db16010f5e1eb8a3e9a1f1b548c94d0b83d20f6c40b4d099d620e547434cff816200a267bcef905463d1a678c4130a92165a675c6b10dd533a606b80dd0051339e187817299c737a42ab8d9c82e706a40b94ce19de60ac47ba4cdd8af616240ec4cd98b02447266ac1ad00e93346124824506e50f5e1ed83d6998b121c240891f8cba409a438c51f0a36141c48f486b90de21c4014486790d6219c014408ba3261dd4376408981120004045488386ae0d3437c8320910322044418028997b14bc86e4cb58a6218642bf858309f6176c10a45e98bd245c21ebc3d7146d2f5e1228bd699633f6c7b04cad8346455a403c59b100d2f6e3508bda994f143c9054ca38086479a64fc28524410cae195903c992f178c8174bad8cce2eb2649c0b11aa93226022900e905b02dc14b425187e220b211dc23b04a132162cc85e3219531960d58c64977b16945de4c8186964602179c5a705e531c627f84fd088e46ca634c60b0a4220ac21386ee98cb08848444c5983de181c3a285f90bbd31560f782149897087c0d581dd2006428a451c3d907c6228a624ce9b08023a6261ec5a50bde414a60bc4150c76104c31a8531187920be60b882f05020a1c7714c058a6a301261ec6d909f130e636c8500982f364479d82791e3130568f78eea9827092c1588dc4981b0e942ef4c09a3fe0b32602c411082602642da8480980716a42b44be78b6e1524209872f035e165a5edc2bb0d8d2f3e5e78325065a3c325e7cf01066a3e22309c0b10c25125e083849709f52f2e77b83351ec52ef62f78568975b159421b4b9d8cee1a8c3214a238c22401c101430d822a2e7452e830d14452e9663482a319192e761868a9694fb31a41588cc48d2b31e434a4a77809a198c81a46e1861a04540b2884d0dc2)))) (q (q (q (ReplayFast.packedGroup 6 0x485e150866904be012c6d25055807a41526ffd35f1cc22a2e150900885fb4d7c73086af05420bf47478a1b1b490bf690b8d3326be398415090091d1600cc3278e830d5e114c6d28e87051237fc545875b05f94dbe2fa91c0a0174024745864f009640f48078e950646402a90bce8326be398415080450d5e36940a39216a4ff40c401e855724fd4d7e3578e90a5f7005c07252179e0603926ffc11f026a053c6ff8e8d00b2485c97d4c7382ce31ca1c5c0ad07151e0e3f08783010d36969af8da5055636ca9b6ce61055639b2748c2b105463a429b5c04722614da615482af1cc14d9e31c872893ff27fc0638920a6cb1d449b1c2a10d914d861548e8ea6bf0ad41548e90a6bb4d649adce830552369a9acc2a101d549fe93f81828ee3155c01e81670de60ccc3b85357a01215b29aac2271b094d4e3718ecca26744cc11d51c180a647029a8c239046e06ac87143af87be0dfc1d74815a192165a286c43d0a1a13aa3e8c7d110294816902840298f732bc655835d18f5439e3a090e6a69f05e42ad534d887e14bc9a5c5b3090143961d490e4837f168c38f8fe520a605d420b81be8a8b05e42ce8544a4f316a48294fe58e3e3f123d4c5eb02f207ea0dfc7a9037d10ae2f78547085649e41b78fe50cfe3f529a4c3ff0ec14d1e0f781ab043e085a9a2c5b703b54d0e0d5821f18a94d063048760a67f1c6498851cb8bf2472a99ec5b7217942de38f90b6a677105c0ba90f8a67345dc34852e38356087c80192e3214504ae0958610825f030c097512d87c244b2889c5f90d82444a962c669258a0eb48dc83470df2213c95f53378cd24b1299ac59708d60772999c249048a0db28b5c64922d5187e30f8268a66345dc23586909dbb4cc476e82811e254cc612582871e250bbe36a82eea65f06a40c29018a65b4614165884c8ff31fe4307532b86120fac7e083ad069e4ca67fd840c853b3ff435083970539070609081c0a64f078c0d344ab8a960c7a22bc4ab0dc6115a992c1af06ea07740ec8067185502e605c8116a647369c0908d34a02340440695321835a215a40dc2b30ca2206a927c2ad1dc94246313924e89db06a48484213842613b27efc3f11fbd4c7e33c917708e64c762d48436903f1a44397881ea637052c09a8214a6330434901531783da08528f7c3ed07de0c8271ece3d068647ba77fc3411dfd4c561988f0ea62705b47d183eb063d3cee04880970052411c79d53118bf21b047dc511f8c863f543878311223d1ff6017864708a6155c20f87fd0d154c3e0d5822318a94c363978370a61706bc1b853098a361842983d005212e010c0cd53058c4e19f4394873ea6074b4410d50d1a1a2190a93cc52b2509363e3978d8ea18301cc1384fc7835a02447e34eb18202386242cc8592181380e06d80e300510b7674c82dd1cce0ac415182af1d723a1c63e8da885bb49e46d482a9056a3a1c75c92191c060b7475852798096097c31486651d720aac15a8e8722aa36a2171c3bb24f10b7616e82e31d0e3fec73b502fa05e15bc83784d10b4e43d2356c5490a96174c2ea86aca6034c0471683391c694c0619b83431d754bfe329900aa5fb197421b52fb8942114420e52f988de10c2363c2a10d8d402e2ab905520161c2a383c5570e0e415297bc14f01d54bd61c983991d114bce34b828ea5e33a9470082e71ce94bbe07280af04293c0e00b800f01393956781833f06820cb472a4f03a5de0cbc1a18f02a5df38ec1988e44a5db048c6d352eb802e003c04d4dc59b8a0ad41558dba860b1bcc18242538c96094a974c27704a5070e1bf81c2a137168c84d52e78b6a4164014809109014b9603191aca5c704f486dc1eb042917a629885e88f4706b410f81090429015604c85b50bea108c3d1853500aa12040c3905901b2436a0bfc16702fd4b7e96f8ef30a814b861a48fa2a5bf16cc2d78540a5bb125428052d7801e4b5a96dc16b03e94b662f185e50bce27fa96bc0b725314b560f190aea5a70b343ab8fb90e860a7a959c5e711de1eac413861099ab45c466a46958d2a45c2511c1e314453fa61138fe8a3c31f6c095d1e1025548569598e62811319242298089242a1072968c5b7259f07740ec80630086481a923c243248e0982966c0452597197c13052c98a9a151c0cd52c78df20c6a962c34b2365461e8c3804f223a09841688629256f02dc14f52b5a56e4ad222ec5750aee117285bc5ab216d06060fc81809f171aa414e4f0f9e1e3c0c19a8f8a9e1f0c941968f0ea5871a8434e83b2a5832af400b8270a57f300c39452bd806a07e406552bb814e033a95cc067013d4ade15882af1bc94ad677c82b51b794ace75082851d314ac636d844aa55f1aa414c47db8bca147430847c7891a142407d84e90fb61f1a956c16b032545ee2a3854b0e51431e11181ab218e45ea955c3dd080517a608685e9044e17142e484fb0b2608528bdc1ab0446086a8b5c4530839396615f82629c7b39641a08e3ca17b42f40f58c4aa27b1a8483b510182f245ea7e5ca1f03b933461b686330e6245aa381c1af0e5e3342312c6530e0618922ddc205040615d42dd4d55901e046c8804d0f8f6244f4408857109d5215638d85a910a92a567e58a94996b141c68743d79aaa0f5a2f4c227196905ce0f881728b37166c2f451358d5644d222cc5f708b1423e2d1908e8a8b) (ReplayFast.packedGroup 6 0x16c97482531746195c59dcc9d23fa3262193c323064e4a44647461f8f3e0e32003cc9506c2161c2c4826506ea09dc2eb85d50a96153419a83b30642323c1c983010606001c30f40ad808215242a680ad16754eb62a3854d2757073c0ca53a985620a8c65053a78a8e15349295033984606f45d34bc78af640ca19dc27900620cec0de8bc725d14e969d282b50556373a9d2cde505523d1a9d1c259069d4e86202813f05f54e7e2538cf28227189c31486d88047129467a401d803a008c0894b6b96d6147c28d891696d724542938b6a89eb18142c284f50bbd4e762e984f8a62b2d3420c8b5e90ff4c5443f4e458c2e1502384c6d90ef21c2271ece3d066e0cd419c8e44a73711348984c0d874e30329cac02d271f049c042537b8ec21ce43ab537382da0652671cce31bbd4d9e229841ea5ff00f497f481b806e206a0c0c035030102260198088a5af02b496b423b807e08ea473c02d11cd221e2cc8886a69f14d49c747718ca61dc294ec59d269d15662f28558a077195c94e4c73857e40ea199c33318e54ae634d9060a39304c48e450558ca641523a3c04525711c463a38710987330e400a4c17982e00529a8c2c314352fbe1648beea44f02f491348558bea2152940cfff0c6241da4b7c5f912dd11662d18458a4cb17dc940408b8a0e022a398c59f24c91c463988710a53b00fc21051e18a3a4782925c7930f2e046c41585baa4630104895520f92ba05e44e351b1837a021a8cfc697100620f4359423b8cae467c11d50e7809a29dc26891b122613c2678482811db510b62fa842c9e533c9c77a827b1ef11c1e32987069a9f3ca46a78f231e533ca46b282811ec53ca613f827d1ad93b6676c90e71dde09fc77b4ed99db23c8c1428f28a1cf09ec87351c78c0e177c2c48216a2c318a49b3510d848e003c01180b71fa13fe64168ff8a2133b2c2538ec4a19b3a9475186e31d4142062b685faa0e316d404b81d69ff308640f682969b9337246f382e71b2d3af67958f8505ce385a3b5c76b0f0935560db910c980f3afc76086e51d79288e2f38a22919f0fb408691a6919316dc11091049187040491848c1a0a60d2c2b44891868a0d1c2b7488782f24332435c5f726e521969a891a68daf078c10144e5800a3a8a07cc5af2101005600a88d50eb2236200ac0f9002a221c46188cf10d6232431d86350dae141436a8891043e139443288c1180a16cc9ca88a6912318d400e8d85114e09d4448837d04ce3cca602c5a126f63fe48e348cf90d607bc464848d117e089463283ed0432219407885a1241e441c8e3488781f2221c461488b81323f22443c8c90a0a179444291090c2121861428d42802b03e446488610c1218ec31a853d0dae005401180e70a22230c43e80c50daa37da316c5b3090903e607c862d10c103e6464888710fa1b5407c4887910a41c4435462d8c5a21ae46788b08c5b21f4925886b035e16dc39786350c5a0fac1159129143e0dd2316d24b0e5e21ac5f381af180a005431a862d003a09c41b9830904c2301c44583c5110d301e31a862d0d22301a435c8c90c1221ac8b0887d253a209408d8d5510c91f9e34487e6a49721f48b081e3114e236446590af07be1d6c45f5161a0e222128a8c40122c1300e2fa8c02a0e310542a48c5911b135560d081e322a103e62f381e30a2203e46878d5520e13bfe2fb8411002a009c77f85689e1f087c0d590a49dff3bfc82944578a1e45244148809104e20142f1859f087a123420c845709c93bfe39281929d57089c9254dc581f604b22acc5990ab1304e97a8eaa9103304c6e2487f9e1e3bfc43cc3391e1d21d62088015004e008c00e887f24122202435c86b10ea17ac43c48cf919e22fc9ccc75b11b14206113908090d7179c2f1886a919f0eec43e48cb8822233c90488d890f310444689209119521ae2088015004e008c00e886b241221e25dec411002a009c5de8c3d0e3e064a9b9c74526e54e5e38f936ca6e7181c0f79152a6db16ac9b94e919d224db29cac72f0c0e06dc67853938baa173c2cb53918b82170c8bb538f81be02540b1538d8daa2d6a9c5c5f720a503ae0a680eaa7131da483052a78cd24a9a9c3c2b717ed4e16027825ea157063c8555383912a21428b7d16f053618e418e5381a2ee1cfa9bfc75b158d4df62fc836ea6f70dfc95547f38fe64aaa7fac51f1fe94de60788fb6a1cf09dc7b147138e26439a9bbc759158d3dae30b8f6aa6eb4cd439f5373831e15b27e5c3091f820dc43998fcaa6e3063c7f24e6187c239829afd1bf22fd4bde1078118a563409495852e184ce0df47914ff583c603dc7fa52178e5e165a8e6c6f925c139f673e82851cbd117622e8200a3833d8477a82771e4d427684e8ea8a2d718cc399831f06e1440604c90a51f8e07540d491cc8f5f179c0f187aea13700cc8b54ff5818a3fd2838c1ff104a402e2ba860c9ce714d426d4e6183c616748804dff84de01b41368635001a3f42425d1dd2382403a3cac07b0f2a426a244c4c520290c16026907085fb16ac829400585563a1c357935f1cc20bf42268dff1d16193c90b8e95054236940258a1b0672097c8078e8f1d06189c8058e27068a3a1437987051096214c3e087d31006122473992f7083a001401983051a660d6416f52f78d5e37fc74582a11b4a3a0c24d84a125ee3a32805c03d2015)) (q (ReplayFast.packedGroup 6 0xeec568479fa146075a3cec84f0cd24afa3c5c04f25951e0692886c88edb0edc91a44ab8a9a12aa3b2c339066e208a011c023273e3402345c20f028208da339c65d25f119be23890d88c3f30c4686855719e9186e2e985470b8625c44d8846f09b5152634092c089133b6452e43d38d3619843a886c4879700dc01a8c1c8727151c2c2857b24da48b402384868047128c011438d8caa09521a4c79d02fd0cee2c3873e864f000464542ff86b60e4c1e5824084d30d1c39f424b8a8e15340ca423d83f206f449440578a8e153493440018002318c11e82c519420b0c5ee80571746175c2ea85d30b8632441258ca90eae0ce41348a6505fe0d1464783b514fe0e4c64a848911e630fc0ab8c9b09b6129454742ff84d20004631823d058a092c2e185d50eae0b0c5ee923b184109a60008c63047a0b141258ca919220ce402b8ba305862f7401682a10486174c2c3858904fa0a2463b8c9d205619f432f8c0b0d5a0484053909318f209c4006826104d232541b88401068a0f4c0fc8c2084d31db465e86dc8497324402b8ba30002318c11e82c317ba00b415085890af64cdc61081db066e07e40de892b12520d1c13e8289191e31dc64e817f20561e44605878b0242092a11ec0571746000463185890af609a46408c21207a2f740fc8c9103b606f411e892884d332a4134800118c6013c2c3857b04be197c39f42699922015c61085890af6076c02b8ba3037a00046318547201232642ab894d047b09f41448c77134e327202bc00118c6161c2bd82ff00ae018c0008c63008a04ec04d823d19ba4e8464a8c21048602b45ee8c910bae17542c38589076607e41348f19068e323c1b8835b07262722134c05700c6000463180450276026c11e8cdd2742325464884011842090c0568bdd03f20b142eb85d50766170c3ab89e113de08841f38996847b015c031813b194630fa02bc00118c6161c2bd8057266e08f433a873e847b00046318057266e32a464880450486175c2ea85d30a92151c2a685c305860b1405f875700520ce4033826918ee32845ee8c910002318c2e985870b12170c64c84dd094e2bac1a28373191e0d745894057981632440008c63008a090c2eb85d30a92151c2a685870b12308419382a105860b145ee80bf1942029c01a81f90052015c0338c77047a0cec78c834706e6323c1ae8167133a21a4005827f0f12327406991fd094e326219dc5d50a8e170c65487571356283413f855716750c9e0008c630b0e15ec17fcbf70cea0b5e334873e84d325c44d8847109b5093e023926c8497029c95e4081889a0282000c001192100c633b80308003000464540318a96152432c9138800300c404085d30b0a00042008c3f192a4e8427d803f82ae0bea000c00118ee00fc6528681048a152c2a485870af6092c34d86430cb24352125c5850ba6020412593a9109a0b4c8f682fa810300fc36e8ca480bf050c17d403f8d9e02042c285d30a0200c401f85d70baa32541d9840116560f8c02f408181022e8c14182d68103000463b8a1f0cfa327414282d680bf0cd40008c770ba6161428084f92056050c64e82f90c960a14150824f0c3e1eea018c40b187d001e2c3857b0e7d000619a800104ee151c00387bd0f0200c432b86510caa192c64c8ca11952327453b91fd17ba2e8c01b805b09120214040844d037a2eb4610403180020c9c018403fa74230fa018c26917ba00c401f8145187d00fe645876d000100c60038031193200fc605805f000209a45ee87bd0f022e8c19d82ff187d0cee13b85470a9a047c19d8081184206ec92942ff9916101417d4269800e1eec3cf87b50f82000413b824b0182186c17f835904d10bfe61f861b04960d242a6854b05fe323c18e83570086151c9d543498496001c30d87bb055e0bfc64787e90a9615341a4838d18420d640fc832107220f421c6c24b04ee000400387b50f82186c3dd879f018209a661f838d07fe322c9d081511816017c17382f904d23294169866f0ec90d262a3854d00860d240cd42ff84ca175c2ea85470a9a161c2c482ff06ba0dcc1da86731842010c0ca81cf187d19ce2a6817503f2220c4db461b800e00c464c803f0f7a1e043c6800104ee2e8c02d8489010a30fc5d1845119361224060803f0496151c157825302ae4e844908c0b08324aea129c2cb14b900ee2e985470b86094a018c7bd0f0200c45ee861b0a8e00ec3398ba323fa11c486c8c9d086e130c313862919421b8c36c8ca48ce700dc00082770a8e153402d84890676020461081bb0329122609084888c37000413b804700a22e8c61081bd11ce12266058327987e4e84645403b80622f7401b8277193600ec02380511746308402d8127067500ee64d8bdd0f7e1fb43de87810ba6151c2e1803b193a19cc345844d04a74454219403b8a8e47f497e8ba3089a016c9c740318f7e1fb43de878104ee151c0268253193600ec64e91fd25fa2e8c226803100b6021c8d881bb274e3082129c04d0a8e12242628c9d086619cc82e403b8a8e29dc3748ca0800f00ec0034001800200ee32a864b19521ce464e400180021f0c3db85870b1209941ba8327000f4ba4015803100762e8c61093ad187d00062c3858904ca0dd41938c9506c209dc2a380070fa61ed400090b504d2327430d92e9007e00c464c91fd1745000613b85470002) (ReplayFast.packedGroup 6 0x582965c6b1158d4b060c58c36973f2f9c5cf4bd785262f5a95fc045059506761c3819ca3c303148f052b19b3a14f294bc5d90bb60ec2912c0c924494a4e11282f1251132861f58ca0a5130fbc20652878ebe08ca8eac527252d27ae8ea89eaa47f026491f5283821a005293cc6070e062f9c99e52778b6e1cfc0ed87df06e949a62f39166a4b718f40145251a382094a927c0990d2148ee12b88468feb1fd48c8923587762d82918c3bf15e51fd63fa8a0ea143087c6c247f5967a2de48c8934124622d8499f825a86cb0f74133837d1e4a1fbc3fa90a120a20d94307425b878e096a890d1210fe90b3e07086bf059d0b5e32f82d6a2a7454c3708be6a4632bcc1e28b60a45b03dc2939227818604aa909c0e324b546ce2fc91b2a3ab1d6c50651b386121c647dc93110d764e0a8d8c3c515e546463ad8b8c91270364449516b898a0b52467c225119d454e39785b7035e1d14184871906e60d441a7873f0cfa062c32f911f04be1adc14987570b922eca8a2d293260d3c5e1c49232951f1ac45474dfb9bf60ac415a8dc29bf737ec1578f16a27309ec6a8513385aa0b2c92a9116a0773f6495a4c0da44e303261fcabb256929ae0c68c369293361461f47e78b4601fc3f349458daa2e222d8c5b1044606ac0eb44f58be20dba05cc06f0b0a177c27a80b8916b44cc81d4877915221dc1dd88b492630e1456f4253a30a094a473c3bf14e91ed602592ca870b1ed44e2417b91ce05ec498437b86f60e141bb894486f729ac1bd8948a213468c24790ec9dfb005430291529c7338e41a18efc89133d0c1518ef4854f0a9c24450ed801a005c07650e185460cfc72350d58e8a0ed285acf450552378a77ccddf05523d02772ce6305463a0a27cc413082a13e400a4cf799ee3be41558ee499ef0ac467b509d9bb60ad47b25093932a0404503503f861e40fa841c745255d3f360588fcca0d745b412f45bf8b7e25b282ecf3d05463bba630c02118c1261e4a18985130e04047ed90070dad32365f182a91919402e00f801101d93f3602080ec9f97004c012819a9f4f0064006819a9f43001475c4f47a6664c6400a885e947316ac51c4ebb8a2e10642574eb7808248c49774dbd8176085251cc5f71fa64d7c9c542b3a6be414a0fac17103e90a9e51c82a70566493a153cdbd054e373a757c01102e241aa742c6db22ee3b6273ec01f0022039273bc1a12425399600791d49c5719a489d4d558b12161c1b84d31a1661402697c67d19bb287c84b4cc5998a39f473b4cc5998a3adc13b8e6a998b09ec13f8e66995334bc13d8d30994b149c8a68fa699471b8c6d84abf879a2afc9794ca1a27e06bc7e54c9d8be248e264dc5270ddd32660c781d4991f1b6c50f432f865e323c64c930100224832647c32f2626473431591b3191d0cbe197832519360cd419c8e65266e3aba197cea9213a0cbc1988e2d266e3aea64dcea9066e38aa64cd3011e32324264ac3ad23220eca648cc911cce0cfc7164c91866a0cdc7124c8f991e0d0419c8e66991f3aec19a8e70991717e49414c778eb62a7a631c077228923b6293851b11d9316e027917d189f18ac1304c1398264bd41ca8e84987f46840db821b1aaa45ac7ff4c3b95020f8c5394c378456024c0ea4c21835a4a1a60ec5f524f1306629a86c109b12f7636085f925112efe7b182831ded2e7e11081ab260642b25ccc1d5035608da5b6c5c51b391e5e3c98797023620ac80581fe94733be47a382a51bc928d69588372929f1b947514929832e4dcc1a747f38536450414c81f30bbd0f5e1eb87f307c60fa451c47f3a4ee28d23c3c5871f9a41ea3bfc223035640620e1c37f03861e9c3f9464b868e3c62322c64f007210721e5c0b7022d092e4a7875912a100062cb8bdd16da04fc2cb813b0c8a000402881dd049500060a181350ba6170c26d800100630b148044001827e170c09a81430ba6136c90c8327093604ec08f8001205600c41e580a918a630dc15289290c960a1c7d04031879602a45cf8b99177e0a94067878920020cfc9214001827e04ec5cd83cb027e170c09a81430ba6136c90c83270152126c08f877f006200ec2268c3b00b604fc0a1811f189e30dc00082790f0d00c61e59219064e02a424d8013006230ec02d8c4f186e0004629827908aa1e1e0678787272919165b6813f0b2e050c09a813b1832004c3228c4f094a315c90c8393064e40ac018877f98760b6c62d4645827e165c5b6854712e21914000cc37054a0acc000921918ad191609f8135028604ec60c80510056047c322878901aa07e460d4645827e04d40a1813b183200ac2a38971023e40043bf8b9b183a10c43138fff0c8930762a38971090e40ac322cc3b0c8a30da60cc547198a00ea322c05b04f202147d0844d0c8a10c25b6c13f0286165c5b68c4e9817189c60c4b6d8b2e2f7409a81430ba6170c26b813b090204fc5cd8c4d08a2128c5b64bdd826a04fc5e8470d8e1a1bfa5d1c5f909b52cee09a91ac95a316a42cb4a5d8bf2135a4dbd1091b5d269e71e917d10fd267600690ec929b038426d4929a312033a3ced3370f39239e0be817712f5220e00790e090d31e8c84147ed848619ac4d8922f0c851fa698f869082f705ec4f547c3877e2ca23e0c65d0cb6414a3d7c59f0a421eba3dfc0e121a51eee29389008f6f08ac0d790a48f6b))) (q (q (ReplayFast.packedGroup 6 0x1b3c36a8fb70d1e1a3459c80f10c8612546ce46d1877622b4458871902ca0c8c2f591031602322c1b28623166d156e0e182650e8a07bc63f86d104a206ac0f08fab1056109c41887990fee209c7e185990e3217ac46a931111b2100c46d852709c6156c3b1841706ca229c58a8fb723be446407880fb00ee0a245888b1725f21eb421f86cf0d1e1a3496e911e8ec7078413281c304a21d140f78c7f0da2235438c931111b60c8c0dd8a910c47208c2cc85eb1f56209c7e1855b0ca6103c29388310f321eac7db91df0ace446420d80f301ea0794043877b0efa1d8c40686230e09236e7d588310fee240c9ca88f491b30ffc1ea83dd10ca240c9bc8b1491ab0ffc12d46d18da24d0a462c72f26151b46941933c83c309940e181e10da11fbe39781af24ed1b4e38191528da347c452a88d307fe454c58d8fb502361fbc9ca8a9c83c3070c0f082648b371c6464586c10baa1d0c8bb864305f6096460441e1a3e2234c46a933d124a06ac38c83ff04a22c6c1e38ac526222df428f859b03c205d436893448b37094458d83dd0fe23c9454e41e18e324c445be892503c22c6c0b285b70bd60ffc3d588051f8643e40fd859b082e16f45b984b10d5e3ee42e186d30e7e2a7417d847906fa3d82369cb1b0b6e0ffc39b8ef30da32a7417d87e525c1078606180c5158a4c445be41c383c20d4c0f081c3261e4544312c3c5146507860e1826503c21c641ff82350a9e250c831898b03c60f843a285991f56236441283092366189408d8351130a261c367912d0dae05d488c88db01e23eec4c041e183864eac13281c303c11896397830906a20d3c027819503e206cc5d983731ff64a9475243afa1820dca0f0c54f03c23eac8a883af10621f3c3fb83d508060e2451241e194aa39841c48a9c838707849d681e103860d4e1e2895c8387483c2a781970bd60ffc0e183531f56221c41387011f864a7420784170b3a42346c28239028204e40868133027e1b746718e4b1a52394401684a30a42143c36986d115e22314312459d878a2b2a1a9c3ff163642346c28239021a04fc36e8b870daa39420f0c26521c64ec4831835307fe08e4831859d02f21c642f58d61077624245a0916710621fdc1e38ab7276607842ee916319162cda9d9c1b7042e0f54201838915010d4e0bc87190bd6153c6b083bb06a62d047d588271f864a7420b83c7156e3eac4138fc3116206dc389872f0e32181c9da9211276616cc2e485d70bba1d5c9178fb2a76b038488953b39f5620ac21388310fee209c7e18b372422146c2d9873f15021a1c1c486ed08061b541ea8b39021a08729d8c1c320c5438e13293b104a21c6458d89691f5620c43cc90e31206149c1e38ab326222c548ef807914e5438e7d588310fee2094407817904a21c641e38ab326222c5453983890bfa100c0cf83d521c603c40868cb5162d4ec60e1898b1f5620c43fb939512a54ebe33f8fd6906b05d40fc8834a2071c642ea87430e82375c12c8aa720f64e02515ca2b22062b129d6c3bb078a2b4a9d5d1f120c60eec8a88a3e875f0ebc46c5327828a054c6f04acf87760f14567530f878a2bda951ca3f1f6a2c0285dc18b2175222644483bb116149e60d6808d03b9486e1e28a2e8e1b1d1439583110e1947c61dd8b40a177095c1ab5063877625d27fac5f920c535861dd8b0095cb1a2478f48d99316250c8818968875f0ebc58d9151146d0ebe1d7837f14aa47c451b47cf8e323582132c265218d1f1e9b993208f274c5c0144265a4f24d24572939f124e143452b81e30f261cbc0d783091b1e0dcc1ea82651fea44b45bf87b10f9e4a8c85d89448f27295c3bfd3271639143667388d911ae16bc98781ab04461dfc0789105031601dc97a8b890dba251428987c7025a3b345bf87930a66203c2868b74a17714ac247921b04e2111434090ba913322641a653a98a5642ea860c5970db6430293cd27927523f7c9cfc3c515f14dde4948356a4f326340e18b1ca41f05f49075211966e166c5984a35835616dc3979279200a4c1c787854d02da28d2572cae5218f0eec5a14c178d223b62572d3490b5e305c863872f275606bc3819211045a077480290a5012602340ba8077078a4ddc3418a6515ca4e7c5754683a08e06bc1848ce706e600a450f82910d064e4c1da53aba692431c9aa93a9931a295c73093a787122a7a8a2c1af0e5e363c8a250c7a6920ffc58e81c3131a431c52b9327a64e0df454f50c7845a2c742f490c70dba25140368a9f04ce3a029cfc689100d2f7e344845e8d7f1afc5ef5377878e4dda9cac3dd1e494e3e2f8852b210936f6287910a871f1b7c1c78dbca5ab12e426485de8f6b0b343da82d0889700640d4844a8497092c1be896486a709240098025048606541a944e382ea07e4271934486ef0df41bb8a62a2070f8496a48ef8b3217ac307882b084e209c7e187ab1046156c47787010ca600e439f87630d0e1e143fd80cf1f5e440a444c21f0b6e42f4882862f0c6e0914121924f198a0eec44453738bae08529afc5c904294c0e0aa84d8838716740bc81c2a2a306848a887b2a5f3146c37652f5a25e04440144aef8daa03ec286480b8be618623f3c251211a03c4086918f18de20944079195078a2bba3bbc7e700fe1ddc40552ef8b6a48a604c9228a5d306bc1f58d8ea387470c1665237a46e) (ReplayFast.packedGroup 6 0xf141759273241210440288883108e4ab438b85f70b5246ec2a383bb145a1c441e38fb921aa289c92a82bb26223ecc1258ab886cb069c0b28365078a0ddc56783df8b5217dc38b872f0e7e1f04381920908220bac38893111f722ae43468fb286cb0bac9399209082201444418847255a1c5c2fb85a923760ffc11a83df159e0bac90480510e2e17dc2d485470e220d921efc3c506ef0f1c555436588224c447dc90d522623ecc15d824b988a48ba0d3c1652361067e03d934901fa05940cf86250b3a078c2f383df078a20fc7928a66833f486c0f18377078a069c564416582ca1c6412583650e5e10ac2a385a90bee0bac9048d2b10ba3bfc3e08175032210e40cf83bb12ea1434540419f8bce0eec50c893f071216843fc85fd00fe067c2398a3a88731c641848439270510ae1b283ff08561b4c2d1442b84960d9452889890f660f541ed87cf16790d96125836508560bac0ba88970ae517a683d88aa8ae7078c2f3857307be1fdc41f8f2512a515ce53989690a1b0e248cd442b912e0bac0ba8a370fee250a1b2c24b14a2179c3fa851b0c22209408d8fb51631092e38c824b171617dc695836503c610aa21cc71906123ee4988834f0d6e44c4121868d223d10ae4c58a9d03423c5a1b2c3ff046a250451083891d320eec1e38a3d14520c247dc82c5069d092e5c58a552442078c44b824b06ca092c0d3896486cb078c0d0881686a716dc38f818f26e24e5c0ea8cd906c9092e447824a84030634216407b84021d6407e83530402431c03d89270a1a4e7a0dfc2db1d4901ee5c6939f1fbe249c5de81ef131a2c7438f8c3d082e10e40ba837f034601ec5bf80c50a3e12b43f892aa80f7235c38f85ef0b5e1f345ba807b0a4a1e540df80f1087a10ac5c4420181fa08042b985a30bd2225c9d645e9906a47c22d1c3bb167915ce10090c686cb3cbc39f420186a6181c07e81ef06ca151c10087450bee1c5c17592090806177c0ba8417078a1d5c57b88fd0976179c57685272246459a100c3c5171e2be42f38fdf04022c7224ccfd521a1125607d857288b314144529194885310a42b643658da22e2c2f683c515e63f7c58c83651531100e435871f03de151c30387450fce17dc3e3435386a61d6420190c70eb24e7c9aa82270d9a140c91e85e90eb2227458e898d06fe068c5c48b750b461ddc54f440381fa0d4c3ac8b8c86a7116407e9349119622c424a85470b5217dc175920900a20d4c0d5821f030e400c24c84030e06210224cc1ab043e400c30381ef0e8a070c3d185df24b612621a9c353106b0bac90481750e2e16a42a38607106a1cbc0db873f22ee229e239865d0d210d4e17581750e2e17dc2d487e7237622bc1a9859c8fcf1d140f78c7f115912562f388cb0da223343f38495267a2a6458c88a703862e0c9ca850522411f9e1ff87e7246a2cf23f3c9890da2230c3f38b189187262460286d09163232c5c591f111a622b498748af8e5e3fda456c6070bee07bc2a382eb2412014438b85a90e1a3ee4898876924aa41ec32188ab8d1a1cfa453d231167920d641a9062914b441c30848a180a6120a44ec1ab043e42aa44cc4fb0029223e1bf838914dd116607c845891132c041df8aca906b1fdc6b0435386a61fde1bf919888b3126c07e84590b6e06ac10f93490da2232c2a3889705d6482495488552402061c42787f708061c0c62544038c0e0ffc1fa840322e2217c73c88a504ce223a3fbc1ab043e400c30381ef2142070c62c87a322e212d4014863711a6231c44786911b79116607e93490fee418c41a92a923e231bc41488090f4e0eec598852108b201fc540483589361b423fbc5f90936181c0f787450da2151c38b87c7a41213347dc477b8f9a1a423b1c7690d891b463fa8b8a8c47160c10a459ba6be18622adc899069d145639193a289c7145478f440387ba0f64580437786ee29bc1c18ac884cb06ac303912f25ea1f1c01442038bae0872100c365153d03f6132875901f90786173833c838704349a141a5995e45c479140fd84ca070c0f0840301f903fe148929881fb4c3c1e28fab104a046c27181af0e5e16dc44e88a11466078c1f088c30406080489683c715e203f407f81a511fa2abc477925f02ea07e457681d903b6146c0a8932689c70f145658fb51465100e0f08403275912560d586070b6e087c6258a3503d645ca201c1c3035607842db8265261e3eac41887990806423485080f1092a05d40be81db154623f224ac72f211a06ac1f883750b6e208c380902b0e7d100e7d588310fee06ac2db84030b3a3eac41887990fee06ec9ca83c5078e2abc47e8527106a208c311870126222bb2201d34707aa100c1e28acb06fa299a0f0c1c304ca1c640f0849509c63eac1dd83ff07f2209408d85b7147e22bc45592a303c60f8410182010e5e06bc89683c701fa03fc0d2927702ea23ba271c49503c2070c13283ff0da60fec1e3855b09c608dc17d8c4889c71c6485d931107fe1b4c2718fab10621fdc4148809104a046c2cc85b70a9e166c51b8b1503c6230c100851b162e15dc539922915ca2c422cdcfb5272a28922adca2b1565138e1f083dd146d12560f08fab10620eec2ad81c3035620ac2138799104e3f0c132871902ca16dc0dd83ff111222c445689090a4e0f1c55b84e30da21cbc389873f0d0e166c3768b372422)) (q (ReplayFast.packedGroup 6 0x260a458c02d11611fb68848a3c8f7746444c94787912e28e222cc4d11185112e20887ec865f0c8c197442b803e3aba1b0c54d08950bfe6978c7885bb16343c342ad88020bfa122c2ad233d0716396842a836b179422c40b98b1602e2097c75b025d069e38f9190825f04bc56381a7036a071458e41b5958e069c11282f1131a3a6458e8381153d069e30383ef036e4a4c3978375131a249c2938c6f10621e6441487a710122a7c56780791b8a464465291df1712221c56880f116fe3ef45ba412f834e06d409781c58bce263449381c5153d04be4b38c6f10621e6453889010f7604ba0dac2a10c0e0fbc0db87490e5e0dd456791911f5620c43cc83c1120e29fc4b98527025f01e409741a7962a08940d381b5119e0fb436e8245128a0b7476083611d0106d61e0897314fe0e0416e41a78da6089415083c115fe42248ce88cf21160fb40f78583036a49648d3885f081a050c0d38b3b0d922c4c064851b1545069e92c8893034e46444b48c6f110e209c3808fc30e7e13b420b84d92586418258ac22505424a246c283ef1e8e480c98c81b71ff2003459d872f06ea3ffc8488da4962316642d08936957316d455c4a49891e14b492291a311251e4e0d5932f0f251dde0d58777215926664cc807b1491291e03d89e2932b291c03d899496032d9c03d8a1495e7400c36990a295cb393c7ba85571f0d29ee2cc8a7a95a7091c8ad883695a301fc2908689211d2b3e2a385a921812b2e38f85a910b92b265e3873e8853169c2144ac58242303a55cc1af0316025c0ed48ef805e23ba42cc1cf10b12ade39781af06e52ace39686d8948b1a1c42e4993948a01ec4c948df920a01ec46f4aaf9126136236bc1e30dae07fc1ea914e8fe3151c3f847fd884a4d2a338c6710ff92aae31886330e9522ae03d88aa95471ac46fa44f589ea047254cc1271b2d2a4635082bb14a22f6c36285f915010bb635082bf0cca41aa0c4c18905d922ce10582348ae700cc2b948738c5a14ea20ac41510e5226609892e48dff2a9c37f8fb28ed72da43b5441580f622ca0d8c1b121b5104e209841511312a063508a8109ed00ee23b80470d2200ec8f983c685330fac14c4a818e8a1fca539c58903b529be32f881f903e31e252ac2bd1575207e33e87a500e6207a528c6270c522f141384a3d801a4bea51dc2a1053528de0a29196946b02c415e915c94670b0c8ae4a2d889a150242bc06510ad28ae0228f1881cb0a8407248db808a236c23d853f013a234c7804a29909e1c944b8467fa2821b743bc90df0cfd289e12e900f0c5245b2512c5a90b6626c2510c5c7205928662e390f09317172488d4989835608724c3c2390431207e038881e930b14fc78085408d4b19dc36e86d902261a9486e90128cff19fc27d49838a4a2daa4c0cdd7063510162028e9091ab02a446a497584de09b4313800d04bd2596136826f002e31aa4b0c54715a1256625388d483a7074c0e6859692ab1a9c7f08eeb053d254e00b800f013d205630388149287432410e494187561bf4190493f908e0dca06ac04b00a61372068c0d100060352042c02d0109249604e80a10b6e4c8248ac44d086923be0de817e854b0a9447749098d360aec27b87f30e8a044c3624903856e1a9c83548fd81520ab406948f58d4e23aa477c03720ad23ae15c915491a7018c46948db88f6233246cc041029223aa463c527118d235e33282c517ed235601c90110839234e09e809c919b19dc6a948c78a36231a465c1550a81231e29089149187198c87a48b1814e048406548af96a62d7420c8b4a87bb0f744eb83e3139522b64f888ab87b2278a1eec3d907ba27223b5cca716de145c5bb41038ed6040a452c5171239227636a8b86911f1b54504486ba26a40da41fd2cb16f520d66cd8dad0aae36da40bc62b0c721b123fcc6a90e951fde1508fb90eae3e2c67b42f985420be23f8d2550ec51f9e644900f009e07523e7ca9721811f1e1128d848f4714b4247925706dd1e7e35889828f2b05b48e740c380f6030c064890c8eff036442081a9035a224a3bbd2cf04351db611582f10e670fac2064711877607722f7cfd50bdd1c1e1f793330c0e2e7a369c015021a30e2322c18506164082312d13105a917f60e78cc48bdb258420c89628bd717ac2f68b7882c349240b045efa2d20eca0cfc48f033e43aa2d7c03d0e0d168e27c8c70870b1db41c2459d81c230622b9c64926cd13ce0a184f28a1b0d1462d44f1894e1912276c5eb253908062d5820088e7496479d44398b6a4cd2215c63326090f1e313931e878b104488043bb8b1e13b2109c60504250b7615082dc848b09146ff437780ee3b721b2c6052395096e9918e0084970c3c81041a7832210b20b9c18702e5067e302873324f50596278859681fb06ac10f90030f3d01ee07e819f00f6059438b8d2b273d05960cf872f01fa059403d81af1fce17bc2a385af0c0630f439f87c108c64ce203dc16500f6069c3ac81e3131a06849d39232834f1d6452b419f82ca067c3ac877e833f05943ac807b14ad03f60b2875901fa2e320b2d34900f603f40b2819f034e0d9412583c507762b4c1ff83df04b50dc623987e884970ffc11a824b078a1cbc17587170bee16a48dd9273241210440288883108e0dc41dd89590e220f1c4aa93111f7244c44558fb286e31ecc1ea83708497) (q (ReplayFast.packedGroup 6 0x9c55a80f105c609647d98aa70eae322c8fc847f0a0618444188799122604a45ab42658e6e406a0fdc1e7002a16dc0bb81ab0c0e18245f3872f0e062ae421e87190e262174347868d05f62a9c4b781fb05c63ecc9bd85c304360d141d7421ba3860b520fdc5b70e322174347870317ce1a3455387131a3a0d5c1a887ef08d619d41b48fb30b864dea0f3c015072205dc0d586070bce01ec4858611104e1eac7e1821b087a225c38c8a7b1226079c0ba826483cf079c2f3807b03f60b8c060856716ae1fd487e911284cb16dc9a2835706a2011404e80190642152c3959320843718240bb85e7027a01ec4858611104e1d843d580150b6e1c6442e87131a561c0c397860717ce01ec0bb890b03ce06ac2f38609043605d40c581fb25fa0b8c0608bdd0a820994860867d0b8617541d0426585f60dcc1a291c1150d086e2db885d0c8a34ac381872f0c0e2f9c68e83570fde4a7c7818045119a083c0148925130a01a42e98c2f1a0633cc27d8d050aae463a09ec0150b6e0e440bb81ab0c0e01ec80c81dd008610f438c821b1f8e04f41328dd704860e440bb801507ea0bec3bb88a31d3509962db81ab03ba4064021932f0c0e2f9c397870310ba099417d87930f4a22641e58373068a4cb210dc39109d20fd42db81ab03ba406410d8063185513a62db81ab03ba406439780430c0e30ac492806326e510f60bb934086c3182c290868922210b3e167839102ee005403d83610486190438183bf11361c646eb4361802a05dc03d8361071f0efc5704361917e4cf2167c01502ee0e4403d8877077e16dc56f88b721790a9e022924682ef00540d5822102ee16dc15381c5119201dc0988407002a319411081ab24d2149c418914b01e239d497882d9071e3a0a153c015119204c411081ab043603c403b92690a4e4532129c6e31ef90716303806d26e645c20ced337109e013c8e941318eb604c4493413d8a961cac2748924826300540bb82210356179c098813d215610f48c84131802a319419188c9044206ac098821503d62bcc1df88a88263181c00a85b702ee08840d581c524f21b4c8018bbb1192010c09881871082491c3178637048e067209ec8c9044206ac09e821503d6227c579413d8c0e06ac2db822124f22eec4648043259246dc36990030262227c4204131919204c409d813d021a1b4c0d582211e1e2eec02185b718ca181c3048fcb03364b4416782a70bf60d8426c843713624bf43148ed9256e094a1b0c5b7252a44747f683610e5a4e4439f43618e1e18a40ced24f03390b3e2db86330e560d82153cfcb026204ec09e804325921d9c1538b69059e1fe489a85de859f010c94c8c8924a10a9e88a84d9226a10dc4d892fd059e0a9a3b3d295223a3fb43b4870f0e5a4e02387c6430cb20672275c72d1f4913a62db870f0e564dd221ec599044206ac855932f1776232402185b718ca18247878af30eb649e413682490c5e18dc12182470c7a190421b924f0ab6375c36c8fc3104e4524281819d042a17242ed84fd0ed6135c3df84d4833b04ec0988ed904a505de383801481eb0f244264015833a13a427581770b42005403d843d18de0efc41388290f4e32b447f8afb0a4e0f2442680f516161d1438b92091916105c87c8b0281eb01ec21e84e909d631bc3048015033a168441487a7195a03d411c8197160e221c3809300833b182400a843d0472361427484eb02ee01ec63783bf105224143d3819d14e913ae03d843d12fd13a607a843d00f62b8221ec75b0879122e03c8ca4887b094463788290f4e03d421e8af902ee067454f443d802a249a201c29119290866397821884a31d6c4c64219959e0dd20dac15308fd00560da85a1002a03d463788290f4e086403d8ae1195a2c3210cc0f5002a06d49a081b718de2094407807b043242341f88d8501e2050409f810d0dba4e34128850f232613a46818b5709163162128c07b271a1b7456c817704a2396c0cb85a90e2e17dc8dd930c84a301ec28d8b4716a24aa40cb8e508433005407a807b15c20efc59541b580f625fc00ac75b044a03d44c685a118de209441487a704a207bc1f687c7119e086436e8b1d195a03c400a880f113e2bc442f86d50a1e06d42758ecd15da10f40a1934f15cd09464c680f504a203d42018c6f10521e9c2d08cad15f1100e07a8888838b45c4137854703890d8e8b78c9484a308941f78948834701ec4be419180f62d7a097c07b16a903d60c88973132604bc20180f504a201ec58640f580f60d8c5b040f3a3c2241c07a80f30ece021a0c8c12f12e606440d189928c4b01ec59544eda02e18920d1c07b09da0bac0ba81a3161913b603d8a39161a0d8e0bc81a386c62a1a0c8c973025e181c03d81b70322068c59541918e5e151c1759209159606441b8c65d06e1068e0d18993025e31bc415842710521e9c40488271f861eac0f3871900f62d8444387a909da030420b911316ae146c2538a8715a2260c5a74a3980f62d824c1c6ef0b6629124a2c07b1289068e097807b150e264c63788290f4e260c4b98403025e01ec51c81a3070242645b04a3980f604bc4c1897304a22c324c9c12f00f625fa4c1c07b025e21341e08b2a92e701ec0978b66928b0f045944511a012224207dc0fb0a22179c91349078a3a477a42cc5ab10b10ab619482ac9203104c8da48c3823e) (ReplayFast.packedGroup 6 0xdb61988f52838303dc293924b03810da63178243048e18f492c86c3080e0b321b2c9c5004e2bd218cc86b053d0c5643f83191c790bbe1ab816d069d0706293812c82ef05dc2c98447106d05de40985010bb6250a00eca9f0ebe0072073c5b309d5007650a8177171e007411985b7142a03d40be825101ce06bc1f5831506ca08642e0879d08162a5a073c01d0466102c50a80f502fa007420482510a8e16dc00e836907962a5c073838f1db2215410085f50e7241bc17e87cd03921fa200ecc770ebe285400e817782ee2e3a00ec01d124e2e3c4c6836d14ad007663b875f003905ce65a87d105dd007650a845d0e0e00740b980f5080604540e08c43200a425c021872f035e16dc86083af124a10e41a28ed882e70fac39981732289117650a8b8f02ee2c7449385e723aa295a132c265267110f654d80f5135510be13f8e748837294c0be89968827099c4ea441193aa0f8c4f14403967e0efc57a43e789f613f4222877887cb130c8b543cb83e6007c20143a1a57e4a621c7c7e50d290db607b848a86d316ac1c7836881cf0e84073836c874346bc89940e78bea42a48dc920d05220044073821b0cc20a2a1c7c84f266e3c642b48011241a42a21b6c5ab0bea42a41b6856d031a3e8c7f5821a86db0db4217804d05150db6073821b0cc60a2a1b4c5ab109e0bf42b690a9031a313c7d141738b561db40b981af081644a410c872f0b9e11cc992401d803a30e21b2c31504321cbc2e085cf0ba21cfc1ba83b30f822f5a18ac31519a10d4e0c785ab0e3e07ee1ab81fb06a109460c7871f06a642dc1ab83510812102c12891b885ff47240a4841319d10a2e16582d505261b0a128c29307520c4438f80b90b520d1412b8259057a3f142b684ed082217a42f741fb868a4d5a0f4c3eb06120db45e085470e3e2b2c537834e81eb2d0c0f485e701ea2dfc0fd8b1d07ca046c412930883f703d40be9275131a34ac0fd41e9968605f40f485f5216e07ee1df8af883d303d45a192751319079e54b87cf1d0a305a0e2c40b1bc105f63ad8027a322009c0be80f501f61d942f388230e020c8c08f80150c1207140f491910b3216dc0f383eb0e5e1fbc0d7873f06ea3e9c3d241e98466065c716402795f246442cc80fb004e00542f38a5703cf183c412811b209e2c72013c02725d207165a180f5232216642f381e901f5070620381af0e5e16dc46283750382127c42e840b05fd07062059004804f46442cc80fb01ea3eac0e0802712ba179c8c885990c12005407d811f04663eac4138fc3038a20940e081e30236079a0e0c8290f4e209c3d588250236078c0bc81a1219e07043d440fb8eb6249c07d80f3232207ec0be88230eca0d0419891a504a208ac7548e6724d638b20fdc75b01e62be20f3c84512d106e60c581b903a907961768a1f1f720d2c68e41c586120fac7e090392652156a0dcc04500860d5a09ec22b194103ce07d80f32322179c2cc8fab027a209408d81e3108a1d6c58e413d904e3f0c0e2882502360c241f5913f1f821cbc1d686d70ab6363c07882d7037230e41388631027a41aa0e2c2490486156a07dc01501f504f6148923a825306541a6410fa66e28ac0ea40fb8eb6295a079c0f30eb62d0a079c75b01e6249c8c8822b01ea3eac4128829023620241f28b1d0f6e425c03b8a9f16ea1a2429083e708b903d600a8a5681e71d6c013d191168600547d588250236295c89b898c802b03cc1b48027002a05dc03d843d112e1c5c57081fb01ea2d5a079c369004e00542db81bb02ee179c03d88b9117a2d8421e85990a4e1d14306882910621f143cc80fb15c205f41e48c97190a2134380841719162d5c20c849523be458c20d8b4f16b601dc0f287650682079c21f848501e62c343438267051503ee01385270bce1664306882b084e20c43cc8827038a009c0bb807b117610f438c801506d2339c3a28527117e07bc2db81ab01f62d6c21f810f02522d5c09e91df0d0e01dc7e4933b090903ee0bb807b01f612544268c8b16ad07160bb807b117610f438c801506d2339c01385270bce1664306882b084e20c43cc8825101e07bc5a78aef16b60714094813c838b01ec5a78689150d04f63a28527023e182464d86ed0d5e1b3c7dc836516d9009e00a85b70356009c0bb807b06d2244c09e9343043e42845ad81c5161a2a1c133850f0dba4e3479c81431e590da601381770c4907ee00a87db0a3a0314413871703f50b8e0be9118859f18d431d86d909f107ee2d5856b271605d420b84ac83cf16dc0d5908d0e5e0fc41ba811110461c043d2873e821f10fc2fc85291f7a0dbc088810f0a9a00a404b87fc81eb4c4407a41c38356087c434413d9656070c4894129917e06ac0788111021e00a40c58a5b2689028e0c78d90804f009c0bb807b071d009e167843d002a07ec0f3813d072205dc03d83f5004e05d40c58185039e0b8c38c80b9112e16dc30382fb01461cfc3d685870b22105c8b884871a9e140c6428a84814716dc347868d0e6e028a05cc2491129028e0d5860719e22a9c64590270146170c2a583a0814706ac3038cf108f2028c820859725ce20dc56991ad03da0b443aa80b8804f1c6400a85b7072206ac303934506a249041328607002a06ac2db83910e320d4492084eb268a025c03b83571b2205dc1fa85e700f61cfc2c8872b0642)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf140ea87330abd1db6115801d0eb642443b68ed919ba09ba3b6c5690d92424483082fd0cb21a442db863d03ba14d47e3934f035248dc0144767803a0b3c27447498326065c028938a8e67164c2c1906c8e430ac415a8dbe86f72af4169437986f60de41c1838712bd1c76520807b131d1c6e41f8a11003a1c4e03d8b62880b0b3400e840509d11c3e22686908b1f15a42c785890bbe0eec05e82d28e0f15a42c7858900d6411c7f7802889d713ac19c83351e211b6e5a38b4b0a162d62106c5690b2e205410688188daf0b7c76c46d38b6e1cfa2c6c5870b1a41a234cccb71f5a308a108d1a7238e08447d846959dda0abc6ec46459e2a0abc6fa4641856a36ba31dc6b11625009e4468027153918de00e8aba8c6b0074312c75b0d91178e43885e30a1e144c48e45e390e2246c2938b7681cf15a40738bb68087010c90544b3800a3b2a012c72f07e9008625982491175004e01280130042006c431870310cd12ce03d887a877b091c12184b3230a13a2166c2cd19ee13a2124c01d09d2227c2f18247049218941d683bd115118962f1801d09d218f412382430c5e18922f1c5e3113e101c00e84e9048e090c67b8243049218d22f1c24704920eb444f801d09d2178c1e4886c8bc7178c44f46358ea221fa312c6c5080a33da307d31109d1182e2e391a88c1315a4123915a8bff4744807804b0acd127e24f917d0dfa1d5a2f4c75b0bd117be6ac8f3305063b8a2f4c75915ba01ec4e145e3803a0ef427445c199ee102c7484569a73221f403d88be8acf4e94168c2d109d1156e96c861085830b047ec454f964a2c7c20c8b2085a70b4c44084e88a1b12443b484d489f328fc1f08b2a89db1c7416b835686c70fb41b144eb9e0a0d047c644e9936a01ec9bf884c895b119423a859689531ac424a437794be0ddc03d88e6892b2d4c03d8a00883701ec4fe44038bee1c821d3cadd077e2c9a1d2c3c9077a0f0c4eb43a181b2124c5d1438f98da29f45d2839f03310dde4d083b7133d094e1298f791efe1b947c0425384a61ba43738f8484a7094c7bd436982ae391217fc3771e2629846a341e983d20ac41578db283d3368415a8e6c83cb0aa472385571e8106ce7438e27037a34ca0d3cdbb1ba20a146ea413d8eb6009c1d341299cc60ac475140278eb6009c50a801d158e04f439783eb003a0c2489f90391f822f040f48a510bfe06cc12f8128827b0f2457c4027804e069c00e8ac7003a08ac09e87e7035e0fac3979097228a08641ba8155028e17042e68bd30d321e045f541a7804e08ac399402787d6007430482ff0e920c2481c8fc1004e069c119932b081a1c043928ffb23224a841a641a787d60c246aa916517823f0481c913f112e06bc8c886db0b32178c7d588271f8607942ad402787d60bfc1849039003a3f043a48609004e08cc995840d0e023fec1a681751046069a013c01d05fe0d4c0138a1485ff1d6c17f8a14865f0aa479f42ff8eb6007456382ff0bce005447d922d14610bfe1e48ac685fb424432c924e85e34ad42548cf6836b06d424242cf987e33da159d00911810a9e8fa8abb23ed09467e982b2845f007417b41e78bea49520d2d36923b5067642a877a803b1d6c00e41618ea20d3a098c1f30522435207fc5f505f900763af801d01fe2e3c08f8131142904560d289ac81ff058450a80ff003a08ac07a8027022a285407f801d0456263452b8af91cee2a7a0b0c01d01fe08bc5c7411583d22c7452b83e904a1043e1c78ed881ff1d7c5c78a15003a0bc420680ff07aa094207fc10f022a061c0c785470a9e03fc2db801d24f20bc43af840d05420ff43978703035e44a43db82ff230e057c0b0849b0bea2154296819d0dba079c1f28c1d093e0ebc1728cf9116a31d20b0c01d05e214ec30283af262614349114115803a0bc407f8a1501ea1d7c20192c1265e04548c885b7021e05d420683fd0e0644a45f387b700ee106c5b88a9b0d12201c3ba8b7b170a3e242968160823b1b745258b6f113a3ac207fc5b7003a49e408782f10ebe0a9c0c78187031a2854167811d06d2234407f411d8b6e49e407084b307420cbc29692d702390b3e0c681870a9e0074178840d0b6e49e41ea83a506d203fc1678c390a0603c45118874874b038491f84b3074a0cba1d0c4b3059e058c014829107410e9607885e7074a288c2908b74874b03c44428a4d1f12148430583a5149d03fe0c68187031e00a467480fe874b2094407907e865f03841d28158854f2854013828b8ebe2e3a087c75f06161d7c5c7832f021e0074178840d07aa2854128c98d0f66295a087c01d05e216a41288c3703aa076493c82a7013206a41b482ff09da15b438d810f05150cbe197848b8ebe0c2e1d38b8e836715340d9830b075d0e9e07a8a14865f1d7c1978b8f003a047c1d341a593aa24f42098381034903ce03b9191023e03cc2cc848b229220a440489ab13f22cd45ef448b8a062da4167849721450cbe00e82f10ebe10341f5832f06c90e9e0798a14874b038461c90a3208e0a4494542a7803a0bc407084b3081a16dc61b81d503b249e494c81a905220e9c1d282a721463bf416a84c7059d11e646188c7114a245a192ce53066a0cdc1928e3a88e7193c4ac432d9ae60cb46a2445d8baa173c8bb8aa68873271c00a8af6803b1d6c00e43cb8b56213c8df8f1905f9) (ReplayFast.packedGroup 6 0x13a243ac2a1156121c615091dc90db0a8489d486b85423e2a434c2a1255d219e96984e890c70a848a0485f854245fa426c2a121a5098e1508262908f0a848c644f7854213da2dcc2a10b7119d61508674908b0a8450d484385422a4a420c2a121bd20fe1508abc906f0a84895482d85423222411c2a115592066150882c902b0a84640481385424562407c2a120f1201e15090768abf0a842af4601854218023dcc2a10f71137e26f84e88ffb0a847fe43cf85420f3a3f8c2a11fb9069e0d384e88d731ae427446b78d6e13a2164c2c909d10b1616284e884af095c27442bd857a13a2161c2c309d10b1e16384e881c7038c27442bf857e13a215bc2b709d10aee15d84e885730ae42744293852613a23f4c2a113650a5614a84e881b7036c274425d8542097212fc2a104bd0bd615082f485ef0a8417b429785420a5a365c2a10d9503b615080ec85ab0b5427446bd8d7a13a212cc25909d10b2e16584e88d8b0a8436240d781ae13a206ec0dd09d10a4614884e88fcf322c27446c18d8213a2070c0e109d11f6e2eb85d10bba02bc8eb87dd03a915b600e84e90ada1e8a3e8d31700511f3e364873e8f8f0c9c1518c668f8b1fdc05882cc8f83051c3ee47bf8be61d5a3dbc309069d1eae3d581d5056a3ae4719876f1d7e0d6c0fc892c8f570ad475647a99a2e0aa46ad47a785563cfa32bc6571efd1e8e3c991908f3b20d41548e8b1c4e155c74a41e583ca460a3c9cae5056a338a0f2c1e519c51e061548dca8caf0aac7a243eb87d640e49948fc08ad3478c51740fb803a04a42744087803a13a467b92b50162047c7e6855f01da00ac0268129026605340438ce11a863bd47f1845115d226fc57180fb08521c5c5754087803a13a42b48ce11c9e385c7bd8d6f0cae01642288f65037a0a0c5cb80868ad3007415884e886c700743e381ef06c50dd6397849706e911762b4845c82ef15a40bb41c38ad2070a3bfc5691c051dd62b491c48edb15a452446ff8ad21bfa393c5690f451c862b4893e8e2315a440a44998ad2126207ec56901f9067e2b4819e8d0715a434146bf8ad21afa364c56920f50b762b482dc8c8715a486443bb8ad20eea312c569223d168e2b492e68b1f15a44b7426b8ad209aa24bc569108d10f62b48b9c880b15a487543538ad2481a172c569208d09ee2b48fd0849315a4420422b8ad22a9a100c569208507ee2b4883683cf15a44ef41a78ad23eca08ec5690c8500a62b4802881e71d6c3af80f3135607ec2b4801d045603cc08e85470b5649e41248a6b208e069c36481e70bea08041728762834f29ac124822b0b5649e40d3424981460922100c5690bea080411585ab24f2007482381a70fe248ac62e411d8ebe04720d3c1a701e626ac079875f04f607ec2b4822b003a13a42d5877f0bea4ad415987e684f708ac00e84e9023e09ec07d83530fce40ec67b427b8ebe03cc54d41a7834e1d7c07981fb01e626aa0fdc17d1535069e2b481a701e608ac00e84e90ebe326456085ab031e42ac04c8155028e10f40fd85930352411c393802917ee125c1a6864505a625043b585f50b1d069e2b4822b003a1f9c0d3814703aa1d7c13d85ab030e44a408e8029208e02c420290f284f708ac0a381d5033606a40ef41a78456007427487e703d1047621e80f384560074274811d01e616dc84b927903ba16040ea826d03521c6c38886250b461d6c2b4801d09d20abc151862f112609ec0d390610d4234541418dd08b4715a4312801d09d203cc11585b724f2075484b826d03ba06a42c0871b0e221d6c31788930b460aa439086a121a64184369462f8c5e4932390cd411dae09f47734625803a13a4079822b0b6e49e40ea909704da07740d485810e361894388c7330e42012438882b51e163b8413e8d4a8e670ac43998d7d04ee355a399c28304f23cc2390c5690eda1dd413e8f0b0e420aac3998ee68eeb15a477082b50556168c3998ed68edb15a46a582b50556168c6a08733848e33fa38dc2d727091c462d182b11a3e0a0c6f645a39a2636e413e8dbe85fb15ec2c481dc81e708ac08e80f305fa235c00e875b0e2109ee142827b1b950bf6079801d0eb60bf20d3cdc31bd62fe45fd82a304ee069c5488dcc81e71d7c00e84e9023a051c079822b03d103ce08e813b012602640aa822b003a090c8048bf7191219d420986270cd24db450f85b70eb60b5c99781130b22168c3b5873301e61c6a399cf9d1e6e09fc7c84711a122287c66246458c8a0ac415a8dc08bf715a40a380df0e21104e0a3930287fb3bdc1588f7e878b3d943ba8f7e85373dfc15a8de2823b15a41e2801d04561f9c960825f0cbe1ccc6a78099201219a49b686650c52090c3b6875f02260ff4971814911a6159c14d85b705ae16444098413023a22743448f80882705f444784131e590ff62b4822b081a00741e287e72582097c3af876d0cbe1ccc6a78099011a210c804866926da199412184e90eb616dc997933d05ae0ff485185870b22125c3bd876b0bf630343bb477b8ad22aba3bcc2ab1e811dde7bd82ab1e851dd613f8f2a8edb0f1400e822b0fce4b0412f865f0e66353c3328629081a0a6408985670292094a399c3c5003a08ac3f392c104be189c50f909712e90f16115801d09d21db416692b501620a6c31486310162091c2db927904e23b64348924f214a)) (q (ReplayFast.packedGroup 6 0x27de9ac80e509a602bc059874f0ec527d633289e3809e097a4efd3611d1e36c41518bef1cd50e5e6fe82af1e390a5e4318869072e0a5a4ddc9a71375272e8c88ada938b1d7c17a49c389ca3a0c15482a31b4e45d473149c1823e03922ffc041009207522ddc1c7001e3962282ccc514cd139e6d18d9505ce36d2102c5ff0595046e246850507c2040408d82050b7615dc27349bd8a36149c290850f137e23744de90951381269e03d89c6862b179498442ef85de0c52271c59f09c5250631489408f9f02e43e7490f8646269a477c3ff13e10ace092890e84a30acc12845118a22212a194c32911dd204e409801c8ff31bf43fc429985320072433ca3b00390b2e8c282ca8147028c01040b9817200820cfc605033d1fde3fb88668dff1af437f442b8a9a10aa428c0b910a10b5695a82d493730c9c1558cc28ef71dec3fe49b593f201ec5a649b380ea00a2454c0b3115126be6be82ab1ab926ae4d58ee705623d324d5c2a305563c2a3fcc3ab0ff1268663382b11985265e6ed8e0f02463d824c9c0630c11263e74f92ed1c01263618b839b121e34824bace9f1d46128474e43ff87fe0f844cc477b86124a5a27cc9751ef50c5e3bd84f8862b269c18a831710fd26166a489850e660a041448eda930b1ccc6a48d4504fe34fa4c1cd6f0562350a4bac2b11de925ce6d382af1cc5188636084d88603407c3e9830106060024310828e92df0b941da496990c6177a4b2cb93172a177a4b0cba9174e177a4afccbf1982177a4aec57b14e50f061d283d107820ee44dd495986120d32412c72f0da520465848015139500ee32e803a8f6336bc1578e688237046c41287b110223f6c2b8905a929b4cdc51581da929325247b28f590652393a4a4c949129a0ca472886e31c9925367b186e31ecd25267ad86e31ead25167a88dd3094e3d3a4a1c6fd0e9524f67ae82851de1027e226809e9243487c42e451d839e08e2284cb79124214742848b80921f048c68b477b824a1dea27cca991c250f6627c83d917fd1fd65df82871ddd034e01c801d2062155c3f0878f01a601ec3fa8b5c89df181427744c7898e26ba36dc51b0a3e243a20dc51b0a1e106c49e459d8db601ec2ce493d8a36143c5a8490b80f627520c3c187005122ae03d893c8fd321ec26e47a78b422a520e0c07703810f464dc807b15990f361e8807b07991dee70981211bc11db633286c48e271e9c7b6470d903a1aca1f1c3e3164d0e863f4927d13d90a2e3898a1084bb199448d40fd8c9e417a073c0e70eb62854073801501f31d6c14540e781f21d641d080e704ba27ec34489ac81cf03e4073805300963fd4904825d009e1c342ce8011048603e42fc92090dde1abc5098a190eae1c0438c873b01fa10e449e8d8d141d1c362ce8a13109241448a48a0e8b3b1674503850b13ed1676290850f13e9157637791fb0ab9097607c80e700a60114008800d0bf2090c29a8fe90b3a1dec24186650d1a079c12e870d074227c41dc89e2874301ec08ac01516c9039e07c811501ce2a2c3b640e78a6a17e412186070d82038448583a11442174c248864301ce1f9a07cc0f90ec1045608a82430bf2250c36080e11156286478c8756928704543b6c243038622ac42f85f90ed922ae2fc87190edb1d5c552860b143204dc0a680d90e93190c10a424ba71a01ec44741c38cca097a0dbc24b21860fd208ac2430c0e26c42a38eab0bea1d8438b8a251f8a250c00b801f0926036408281ed251631640e185df0e9e1db454582b70e921b740db895304da0fd445581151ae23dbc796827d187504569c6807b022922ae1fa86dd1eba3d9c455938c928726c475587610486190c4a18a8b0d82038451090b1109d250e38b8a250bea19ac12184c31516213c858872b08ba1cfa1d3c07b002a0e9a4a0c6310922101249fc6c912c1249e03d801516c5249643d84d48fb725144f783b913c119c67678ec71da634f471986711da91b2e92a86ca8e571cac396858f8456069c3ab41b790aa1c7c2d48547036e2b2c22e91770b1d0a8615087da8f830a843e0437b85420dea48ec2a12105246e15090488c5f0a8431745ff854217fa48bc2a123b11c6e150871a89d34cfc2744131826213a2425c2a110950b3e15082ce8807100c274490b929a13a2159c2a105650a9e15082a684a30a8412842f185420bc23bfc77f09d1086e10d84e88a230a8428843e587ca13a200ec01d09d1241e15090908fbb0a843ee467f854219fa2a4c2a10a9124161508a268dff1bfc27448ff854228f247dc2a115010a6615082988fd70a843f548e7854225d2469c2a112c90e76150839c902f0a8440b48d1854249723c3c2a10f0d233e15090e887bf0f7c27446838d0613a235fc6bf09d11d8e15087628a2b145427441c78542071a464c2a120d51ed63da84e8918f0a8493848c38542402a460c2a118c11fb615087ec917f0a8487648bda42613a245cc2a1181522de15091d6916b0a8471548a9854245723f9c2a10fe5229692f84e88b3b167427448a3854239f2215c2a10855227e1508ff8853b0a8414e489d8542418244dc2a11d6d22561508aba8e131c2427443d385420f4a449c2a125012226150938881d70a840754887854244f2442c2a121f5220615092b887170a841c5487d85422fda182c2a1060921ee1508fd290a30a844284877a226) (ReplayFast.packedGroup 6 0xcc19386a1119118be2c084cb005e14d41568c4113710ab607a82f881a70c9c019c2a917c100be15680570ba6170c01784dd0d82151c2a582ad252a00cc15f83270b0214cc24d854717a2313462f8c1b0152034a156c0330ba6170c01784dd058a090c2a586bf057e00742c085330a6a11342c285890af622f415690190d1a18bc24242ad8a8e15342c385890af606541a581dd11b61b4a019c5d30b8600bc26e82430a961afc00e85810a6614d42c2857b0066147434684848067160429a801d0a6608e40dd85d30b8600bc26e82c50486152c35f86b9057e1b04332849b0a8e00cc94a8c23196e332c5f0834303f249fa019c01d046e08e412185d70ba6151c2a6857b117a1a3461087cf00524a9c05f820f184632ac5f08caf196607e4156402f89361134121854d0b121dfc0178091268a0af419382c30592151c2a685850b0e16242bd91cf068a330c65c864f0d2e03f441c883b203e1ffc20e800300660a3c1cc8baa805f0af419382c9003a16042998535093611342a3854d0472494c3178c57189a306c5cd864f005e1074401883d01f918be11c8c4d0a8e153402288db032a314c60d8649085218bc1618c428c5f313424d85d30b8613745e882bf064e07e446a45818ba616142e1857b09aa135c240847f0cea0b22282d19112f601ec49b44f7827a0c72245c9a712b511165e88c47183607e419b89ba88530be4621441385462f52205c6d701d10f5627b801c87a7146c29388e2874747ac0e343639bb60abc77741c5838a0d8c37382af1df50d8e1578ef4838b379c37381c484cf07948c842518d2a0aa41518dc68433098c49240e985122182021c04301d2009c1658751003a4d8c265848907a6070639c91f7021f1b9c12840e98086007401387c704322e941b180e905961d7c08789f70cb24d6426884cb0812228c35d80e5015e101c05981c106ae073c2418267091107068c088251929043e013801d05964d64265848909a20104024910f0eb64d2c13340e986c600740218027059608643e38ba50bfe27dc01382cb06c617fc3af801d20ba010c20382190f8e2e94087874f0d7603a2087c659003a101c08788b701661f740ea410f804e10341ea91810b6e209436983a3021e160443c834f11d2285c0e08a6286c7009c00e80430596101c10c87c7174a102c2068363116e17743a783eb23020e8c1a789c288170864943425184a23d221f5c4070ed21d8c363874f20d10d8e1ab89c284a30a8c77d421984320d5c01382cb01e60124494875b003a010c01382cb06c64d8a10cc0f3004e010c00e83eb0086086412844078eaa134c9b143eb8596203c0cb836389a23072128c75f003a1d6c9b18af51f8a111210cc0f3004e0b2c0cec32310fe419471e4043859a009e00e840b01ea009c748875b09161d6c00e822f26c6241c317840b080e03d401383ad034a051c0a7813501b2037c26883eb0dba010c83a889d26961a742c5842b20b1010e00e89f90825009e11780f5080e102c00e8247004e4684886889f2112288c1b181c7147620fc8d385830b2618a43188143026a19141288dfb0e721a440218356804f1d6c11780f301ea102c00e802726c6241c0e386a1002e2274362884d04e221548f58e3d06ae1412013c0f5081600740f4875b045e1d7c07980f5080e102c00e8147029e02c447a889511d618a431882190d221ce4013819d0852037c49485119c7a0d5c1b2444582fa271a214c8bf0abe09c471e835710461ccc736419d833a03b42af84288433007444a80f3003a009c4c28ba111a609c4038813d0432363c8f48c9115e9009e0138c068827277c00e43eb891e4a1434d839789f613f422286d884cf099c293852516e1099e48c85211245094637486e7072d0846229909b00661e0a002c0050edd03e61a2917c81eb007417b80f30eb6084420380f901ea24ec203821101f203d42058251135a04f41c089d484a3007409e88e701ea1d6c00e8a8b04a22fbc4fa8d0904ce0fac4cf4267803a27d4684875b17de03d409e8a8b04ce0fae96291b90ade1e72133c9c904ce1e0479042519f42007207ac75b003a05f407a91b90a220eb2108c407081600744318413045e2a2c3ad8843120a27141f582510ce20f3c1d587ab1f6208442c190808f570074205822f108624141f5840701e631043ad84131dbe3fec51287ab111a2a3c75f47ab945e23c2338c40b080e08bc128801d1882210c48283eb08263b7c1a8866910fa240c39c87aa84a300740798843009e19c412f90a90c5228ec8f585a904a119c602783452089104e00e88631ff6101c205822f151631041768843120a104c26c84dd14320fac29685c90bea42a45a49191079e289c007825f0c4e197c7f08670944f007443184dd0bea464426c8535082628ec41f86290c621a44338c40b003a20d415a88f10ce11fa643185bb0fd1288e7d8910d0c85286e6268c1b0aae317a3d5c7ab144e36ca478ceb91cfe286c51182770cea39b2476c8ed151a147c478479d8f3a464251ec75b18e528e674682a31cd128c642b809a945f1e7c1c0863a944b289475c4a1b94363ae2513cca31b69289615a8da894473ae473f827d1a79286e73f827f1d9d285673482b11d9526ce2c485850a9a26ca500ca0105560ac47744a019ea20a8c78a49f993f20a8c73786e71cd127e674986e71d19))) (q (q (ReplayFast.packedGroup 6 0x175400e87e700ba332c6578cab19860ce415f81a680bb161c2bd803100b9015e0048a8b0d5e015c00e85d50b861d5c00485d7014a32ac003861b057a0c9c1da81f6814b00242c3857b00bb0b0c02e4057803a170c35780090a8e25c42e98057058639cc17d405780f617542e187570012161c2bd8cab00ae017630d873e80af175c2ea82bd064e0ed4017c39913c100262eb85d5005e015c1918009068a017400e80a50302059c6578cb7195606542538be1057a069e19383b507322ca453f83cd06fa0c043f1419596aa01ec50141818baa015c004805d0696170c3ab82430a96069c346800682cf029402e816703020c9a0b3c05700120d140b38359014a017412c834b064600bc6658cab19861bcc1cc82c906062f843eb80a90f960a3c34986c282cf029402e8195064e059c1648cc283ef0e645944195814a01740c0c2bf1985059e017805700120d1402e80a502ce0a3416885850af631e424290ff05bd059e00e8cab0baa175c14683b50732059c03d8c7b1391059e63d8afa814b015c02e8259003a00241a2834b009e00bc22682430bae17542c385890b860b0c15b82c5064e0ed43ab80a503020dcc0b38cdf19a62ff4643839906ba2bf4534802304fa11ec5e141818a8e15342c2857b0cfa1ab45f982fb18f212040ab91290329059e2c3858906e603140bf817b17ca059c5ec417f999e320c0b3c39906ba2bfa062cbe902f6335a052c5850af611fc2428155055a01762bd805700120d2c1a2833b0067197c428400b97c20ad46614009801219a402e87eb00ba00bc0058be100660ad41938edf1985002e02e8009001615ec2c284810cd200bc05282f902ae2f4415a833318ad02962bd85850016120402e802f014a0bda056c2ab05522ff2052c63502ae315c15a8bd080bb015c00e80090b12002c7e483470646175c2ea805d018a40f419383b5195e308c6558ba720660e644b5894700f60df40c0832880bb16240058fc9005e017415b82bf195e308c65b8cc317c240cc25381f9126501762eb8057003a00242c4800b1f9215ec2c28481068e175419383b500ba0b14317815721dd01766578c2319562f84819839903f224ba005c05700120d1c19185d70baa002c46b8caf184632dc655803d00ba0afc1648327076a2f84030c39903f2060a02ec0090cd221f2005c0090cd221f402b8009068e0c8c017844d003a002c19382b7018a32bc6118cb71956330c5f081f9006a129c27889a513ce20041c4879102fd002e2268057001201141a38701064600bc12185d70baa150c11f828d076a029481e80ad195e308c5c88cb71956330c6078167007a103c1cc864f01564bcc3e487d50ffe002c1208307083e1074030805d06be1bd42aa8553093a15e40fb8182814b17542eb828d076a0074191844d0ace09145f28be9179a2fc45fe8399007a060c03d81f7164211cc052815111bd02962a3801d00f62c942a6854512d6024401480a5157d060e00e8182848b175c2ea828d076a007419180a9048a30b467a8cd7199e07e401a869707320a3c4eb899f0f920e241a442458bae175414683b5003a0c8c01c817b0ce230c466f8cd30732060e4eb899f07120df40bf818186021e6a0bdc64f094e0914278400982f6002401785850af64d441618485028e4d620bdc009018a1a640bd8bef137105ee00e85d50a8e170c164848a818b00bc649403f8d0a1ab2004c057089a03141bf803f174e2f8466583230a8e00b46118cb720aa07e440087e113d605ec3c8878f13ba06040c183b900124af403c89a8807f00bc2a3837f16f215ec2c280c5090a197c01f8cfb1802129c1998d0c807f0dfc2a38057232215ec2c280c5090212140178323089a160432483f1007d192632f83328b032f3497f8bf089171d5c0c8c19114190dfe2bd8585018a121432f802f089a0dfc245802f0af6161406284850cbe120434c833307e2007401fc2b7007d0dfe34c8c0106660fc4324861e86672f6c16282a9064d031602b844d018a235c1918ccb18464bfc65b417b8722151c4f5832317c2332c6118cb720aa00d43fd88010fa61e44199818319560c24657837f13a5031601785d50a8e170c3ab83f1003a160403d817b16be2d5424585d50b861d5c2a3807b16be1a64062802302aa2442338cbfd03f230c22c0c5d50b861d5c2a38a0d07e2113430f8649091617542e18757005e0fc4501801d0046160434c464999f63004278864f094e091434c82b7064d0fc62ea85c30eae0fc4338861f0c920ad460046718a8e28321f8c5d50b861d5c2a3817b0c9246441f846498c3e0ad4245cbcd0aae2fc21f8c5470321015e2bd8057008a161c16b826082f730d40fc8c0080af0fc400e857b0b0a121439c805702f6151c1e889a714362b6a0bdc3f1003a05ea1f8c57b0b0a21d4242417b8af61614242873900ae05ec4dd83d187a230d419b8ce487a30ce41a18c2882f7015c2bd8585090216247e483770baa170c0bd87570c2e249a0bdc0570b123f2415f832702f60efe2eb85d50a9615341d983b507e20c721bbc2350a7208c20bdc07b0a96151c2a6831f06ee05ec2458adb07a205e41cc8c2682f701ec2a383bf02f625ac1c38c28807f0c9c01f862f889a11ce5e88c57189a306c05481f908e516060aa82fa855b007417d402f805e160429a85d30b8618bc26e82ad0cca) (ReplayFast.packedGroup 6 0xb12001c03d0005001e0a582f88007000c00382c50a8e00244d885d30b8600bc26b936500623b7c193402f81ea00bc00182c502ae0be2017c0f50006001c01782c50a8e00244d8844514361c643ed403d8006199481a402f80060b14017800f0096071c0038003058a151c00489b10bae175419383b500621d44953403185522fc402b8bcc805f000c0e182c4800f000c4fa82c48007151c2a680070062001c2a38009136217542e985c300060d1c3ab802f09ba0fc400e803d17e230b40fc8a0300460da4626403d936a2cd420c812e805f00f4121804b05860aac1938ffb016200bc43e89b3026a28d2017c0b11ff60b0c02582430c52201c3e089b2800700f400182c310da18a415588eb064d000e2a3800913620174438803d0a8e00244d885d30b8613742eb805d0e02175400392a70cd2152c3ad875900c202b432784ab0a9a0c7439c839104860adc19383b30d2e0d9c01780750d66125441c883b203e1ffc9798003015602a47d78bc909e62fd203ac00900ea106403f40ad985a0cdc66b407f80f627ea03ac547001226c403a89e51b162d2a03ac4190ab22fc461681f913d901864d38ad515ae156456e405d8b8617543ab83f1003a0f444d38ade80af155c600403d800e151c00489b119be00f430f92a7068e00fc61883370eb619c44dd403f916a0b0a01ec5470a9a00c602783450335001e0038cd319be151c00489b119ea174c2e1805709ba161c2c48031064e3fec1b98c8706ba00f43389267139900f615b85870af61c6a018ccd319be2ff42a38009136233d42e985c309ba175c2ea8585051a02b41cc83b5003a153c2008ced18ae0da49d0802309f63404596850b1665001e02b803f00624cdc00480070cfa354a018cffb064e02b42ea85d7076a174c2e18547001226c426e803100ba00f45f8405d803a151c00489b100ba01846168ccf19ae00d40b340618d2e193c01c84a70e1a23f202ec547001226c403d81f9185a309c1cc854e80633fec19380310cd2170c2eb80ad003a17541da85d30a8e00244d884dd0b9616142c385890af60c8c515917b1e3225343ac800d0e7203141bc8d5517da0bec1fc8001042a0e9c2808157111e1dac681403f807e174c2e18547001226c402b84dd0bae175402e82b7064e0ed403a875700c22fc45f28399165d01d602785470a9a0d2c0cd40618baa175c15b83b5064e161c2c483730ba6170c2a38009136213743ab806102fe335a030c039094e018202ec03f0b0e16241b985d30b86151c00489b100ae13742ea805d00ea03e440a835d0eae0ad42a3800913622fc45898419161d018600e812f11fa1e3c3b980fc807f174c2e18547001226c402b84dd0bae175403f80310cd228ac43e938706460c9c1da803f17e230b46678cd7006a01820b3c399030500fe00e803d094e161c2c4837302ce30a466681f9007d059e0b3807b03f22c0c60f835d184d059e4d289e706fa273a01ec01d0a8e2fa45e68be5007a0e642a7807b030501fe2e985c30a8e00244d8805709ba175c2ea895d02ce0adc19383b500fe2fc45f48bcd17ca25941cc81bd0b7d01fe02b85d30b86151c00489b109ba059c01887010bae175415b83b5064e161c2c48373030201fc6168bb5037a335a03fc2b7064e0074253817b0a8e05e44d289e7139e01fc1be8bae82f301ec2f581791606349c54141818b8600744ae85d30a8e00244d884dd0302129c499807b12ed06066678bb51906335c1cc827d128d031666b8baf19b6114c062416792ba161c2c483730bae17542e985c300ba01d407c835d02ce0ad45e681bd12c9059e2a38009136224b44b185ed01922fc207cc2b517d101d615a8be480bb0ad45ec405780ba0b0c02582430bae17542a685850b120ed402b8ffb016218a4014887d071601d202ec2c326a2161c2bd805d102a1cfa052c5870af64d4439f405d80ba0c9c9a88547001226c4052895d01f233d466f8c3119a6341c5e18453037a0e644b640f985560b0a052c2c3207a0d44416405d8586012c1218ffb0162184c40c862910fa26ca02bc5d70baa23ac1da40318b86175c2a38009136217542e984dd0eae0fc400e82b7064e0ed4018403f87322762018c547001226c401f807b16aa2ca498a8030807f151c00489b1166a2784018c399199d00be2c28587007d002602b873900ae00242a389710ba603e4017805d0d822e8c38c91fe805f002454580090a8e03e4018802f14ee029465f402f80ae0024335854b0a8e1ca41a585d712e203e401892a70baa174c2e184db057e0c9c1da8c2317c232ac0fc802e81f3015c2a3800912e214cc29a8471098a162407c834b1f92059c00e8239188e2e6c6298bd118360a2411e41678012151c4b884c50a6614d4261800b01ea08e421440f980121534826800910f600742a389710a6614d423884c50b123f2411c8444814b32ec3748cc28063151c4b885d30b8600c416184da80af001c2a3800912e2090c2a5805700ba059a02bc057014a0604004861b14aa002430d93510baa170c3ab857b00ae152c05281810a8e47f407c8d1d137200746579033034624ea0c0c0090612213a052c0570a8e00244b885d50b124a441a2800723fa3f2402e801d0fce029401882c30c35059e34686be814b32bc819895112ce0df44be405d9516002202bc00900ae2a2c2a389710bae)) (q (ReplayFast.packedGroup 6 0x11242cb80710d090f7619f83371e0d0bee36082d3003a038417d82cc84230a0410843d58dca35f21e8d1fd1fca3cba1c5c04b07150f3646482b6877f11345d643ab908a0af21d3c07b13e5060601382d50cbe007412f873d0e72013c2b6412f902a04bc0c082ca81f703ec0ce8409215107065d287c7116d02be05880af174a1f1c834412f8ea220543308c7d123604bc0e08488870b010c112c22503390ab617b82ac86d324c41c28368874708dc094438f879228421bfc02705e90de697587dc80af015c1bc42fd8fea0bf21bccd4906f244e46a24379850e3c220cdc4cd24d9064e3218c5481ff064c07f819a86e708d4073823886db08d464843698f8627ba1b3c6330c5608ac3f3435f8d420d7444e885c86bb19841284297803e218c14b87f103e2177a128c6a10d89092e36e824b04a10d2e190831d0522095c014434985fe0544885433b87ae0ce61ee807b002a0f8c4084333861e00a2197ccc3197e1b8c663418d856a0632194cebd056a3722183d2970ff90c163539022854f0ad468b42a18556391a14ecf8705563d2a14ccd9705523832133cf4305523782131c04b0cca27da0cec26704c6009c00e819d04ce098c00e80b110ce18a43f54267804e0074272826317de3b92131c027003a4d6c00e802718863114114897318e600743aa88fa84533a8c15a8da684430d14935421d92e23ea44d841c5838a2fbc04341c58eb603ee00e8087151603ea0dec32f1bb903ee0de8087068a007431a80fb038a009c00e919118e607920e2c5f5112106f631a8087003a03ec131936f108e21ec01382670b76007207dc8150df20d1c3a8929b10f6300a043c027003a021c07d819585960b540c0c6a10ea2213207dc0870df2009c00e819501f61d44206838f18fa010c1f691ef030210aa07dc02701f6065600e81bd004e18d416680b101da01349ac80eb010e1ce40ca41bd810e009c00e81c5059a29f44d080b104420eac1d4821d1475065600e802707fa13e4060875f01e608940a28983090611540ca89a31512252c50e8cb10b4206f47df421d8d4e0872110c027038a18dc166421d804e4b5439c8252838b021c37c8027003a1d4426984d1099607140cc8ba500861f1c11288a306420874834850d214d087609e819900860894013801d20ba1d4405787dd0e7208a4013801d054e03a454d41c5803a071414e81ef00850716043875108120074961884c833b31f40944087810e18d4013801d033a151c2fa8299081208743038225038a0b2c268902f009222dc82988370bba435a0e2c299043a10240438635033a17d400e829d0442414c2c181c4843b06740438043043a088600e829d0c6a17d42a3802709a212ec63685df07560f5210ec043003a0c140ce80870c6a17d4829857d003a010c35085470fe50716443821c833b08843af8087004e00743ad881705420a640e28043059608940ce88a324a60d5c27b8af4838b1d6c00e8087120e18d4350829d0ff222740e284bf0b1a2b220e2c635004e00740178c6d23ea0dbc7eb84c703890a66043875b003a205c013840d060e010c3508298860f0fb41f78980853310341cf829913010a8604382210ebe1d6c28880270c6a134c00e83a3059508863af80870c6a009c00e82210eaa134c2fa82cb0d4222748fa8825102e0d8c4c0839f081a14440e780e9153605f44d64221804e007411082cb05420c161d588688543021c110802705961a8400e8c6d005e1fca110c08718fa18d426584d10442009c00e8ba500861f1c2868c6520d21d3c4a1422181e6009c00e85c9053a010c165822105410a762ee85d10bae17241d4829c810f009c16682d501620074182875d0f8a17e42af93591c7a0d5c0434305804e0b34183839f07520eac16a80b1003a268453e83050092233c2af80f3125217d44b44305804e00744d08a7d05aa0ca42e283050ade1d7c288432986ae38f400e8027081a268453e82d50bbe185457a832901e616dc9ac89c720e605f2194caf5138e05f400a8fc5010e08ca183c0270ecd0596302816480af35241428056860737d46f986e31bed0bf66bd8c9f1a890b4600a89ea848b1d6c17c418d8dc6379a0c3c18d030d090613c8d7e847f05ac8e7423d835649820fbc9950a361c720d3c0390c9e129c80e41a3829617ea0cac0e90fe9064645a8566830702ec7f941818d3a1d2a039c07300e2485c8b8417f86720db20bccfb9093d059e1218247059904be265936281fb144c4c840f98e72120a07ac045114102160618084818b1d1443540ad877e12aa055c74d0e9502962ee829c810b238406389e6810734641548d5c80eb01f41cd406197324d1202ec2811cbd015e13f82891a7d00f605880ec8063053c9ac402f97c20abc63340239e860e647aa40058b6e1cbc27681af268a1c0c1848959156e011443e80670d05000e0418389010900062a38003232200240008005028e3c0c5194005800200140a582f90585001600082c300460bf400082c3005e000c2a38c41000a1412011c81501490006001854700021d640c840018a8e00244d88003005e174c2e184dd16f2008c2e585850b0e16242bd85410a76000428088cd0af6161c0048547136200bc00185d30b8613745bc80230a82055c46582fd0e7e1d8438c8505032e1dbc62684a717a1008e0118bf117fa12845fa402f85ea) (ReplayFast.packedGroup 6 0x78c2f38d0f03fe15d42bb915f0c1909ce7b58e9a84733b640da4233803a26244c34211915e1064168407f80fe0842117c3db0f4d089600e83f4842300745a741c5803a08e20dac1b500f626b20dac01d150d068e36e8f7c833b010402282d4832b007428989e8831b00741744181835e06a418e417d803a279c00a849482c306b4812413d835206140ed412f803a2d1428d8521074d044e00e859c81f7082c882405b80b60842079c01d01e642fc2b340f3832a2a2c07285f90ea2218c26e40e5803a1d82057c01d046e4d6a043c29b031a379203cc01d0fb5010e00e83f2804f0d24794401d815e1d7c0d18079010e07141d6875b18e61d7c03c8087003a068c0e290a9252e009c54584dc804f01e400e8a8b0c6a1d7c0d18087038a4a5c1d6830b008603cc013819d01ca3f0489f90b3112606042a481b502261d1c09740e5833a1d7c0d180270c6a021c1938079003a2a2c0e29297075a010c07d811302a60504072812f04e60ca2097c50110e50396072801d0c020a82089c6350ebe068c03c8087038a0eb400e867f04a503ee3af8079010e0c2c00e865f05be097a043c3a500f31d7c01380af00f203ec0b081a300f203ec3a2903f008603cc16a90b124a6021c1a640fb833a010c07d82d5029a00744d082cd00f202c40d1830d008603cc00e808721524a5c1a6855f09aa487414b925281f701e400e80fb06ba021c1a740fb870a010a072c225008501e605781a300f2067402180f3003a021c8549297025e21fc19282d5032e15944ab880e80f31d6c57c40438ebe1d6c0d18043045e06748de8113003a02bc04383ad21520ec42ea85cf00f20d8c16a835d120e04bc444834f23ea03942058a6481cb432c1af4079834602bc0898087075a010c117801d0162233c192834d00f218d42658907033a044c00e823311fe2bd400a813d137a266c13a91c080f3044c043801d045e06740d180af075a02c4467834d064a010c119837915ea260c00a892b133601e446e4043803a0bdc2db81a318ca044c00e804301ca0b5435080af010e1d6c07d88c5025e1b141ae889d24aa0d3c8fa82fb15ea24f40be899a81cb068c63280430b6e044c00e935901621f7446780e503b610b40d78c7d015e00748f28087069a0c9417d40438086044e013801d0226197c12f838f05bf1d7c39c83648227044c1d282df003a2a2c51e80af0ebe07140d183072152137216fc2df074a044c00e835b1a9e15241c088930c6a044c1c7801d015e1d7c0e2877b1a620bd21c0c01d02260b7c1ad88d31a9d0d6e31a82df074a0074545875f25be23b412542df874a044c1c7819d003a2a2c3ad887d0c4e1994334909d015e1d7c0e281a3060e42a41a8881309ba073c16f838111e62a3c8ab8f591eda0d6c536438187920e043cf83c4879318ec1e243a59882044a150cd4f1119044e00e875b015e1d7c1d287eb004e0e3c0d183ad068a2fbc15092c5053a2a2c8dc8891108a464432b855702262b943718f76874b068c0e283ac871f00743af891706150d96025804f038a0d421a9cbef09c90c9e013801d034a377217ac53d05e907161858347068a009c0e2801d15161e843d1430b804e1d6c1a9830b071e0072185c353061646443ad801d064e1d9484e4327864e00721a9c30b0eb60d92193c87b108e31cc3b6916103c90c2e00e875b064e0d4c09e830a86a70e3c57a430b8616007443d83cf0f410c9e468801c8617007405781a32152212a17dc9c702fa15a217ccd6f0556356a150c2a11c9d0a9e1538d6e85eb178c125cf7b056a37820d2c2b51ed9068e3ad830a825f0c94097887e815f10240ce4007800e03fc0578161838a0582057c429000f03fc38c80070d760bec3a780af0496068a057c2fb015e06920d1c1a505f502be07f87190172001c268920901fe1c6435d86b50d9202bc369925306ad02be17d80ff000e0bd4268920909961d643a787190bf21cf41ab9253009202bc467802903461fb42ce8488815f02bc06c82f885eb1ad435d86c909a24824265874f0e320c342fc82f50d1a0d5c0f392530092152c05985a285eb16cc369848308fe01041bc80d920b1092e186854d07d60c340b5842b06a9001e16682d305f6001c20641c18b661a3483341a585ea0b2a07fc75903820bec07f82cb049630540ab81a4849703fc169874f0ea21ad417d832703820fbc01085031c7a092c24791a31fea4df40288353072d092e17d875b049603fe3ad82fb01fe1d141e040ff81fe0bec0e082cd07de00842fc87570e761c5c0d189ab032e103a07fc1c101be0fbc17d86bb0ea21d3c26883a5174a1f1c1f583f101fe38f21d2c75b097e132c3a781c107de008417d85f902960f0c1e483a513da0fb44f4850f14710fb606f91ed0b0a1c9a0e0c3ef05f617e420987510e9e0fb40e090e11c7107060e082ca88270b341f6c75b07d90fbe3ad82fb07de0be42224327864e0aa4209444587de1d643ad82fb05960b342658489134e2b7429388f887df1d643ad82fb07de0b2c16684cb0912269c56e85210a1e3b9456a8ad902663ef21f7c2fb088a04d40a58e910eb60bec26583ef147111163ad82fb034a04fc0ab83ef182910a62e082fa881f0cdc19a8e43055638da206ce9105f50fc6215816b1ca90fbe2f489a70a42143c9468ad487db0be417d43e39f263e543748f9680e3)))) (q (q (q (ReplayFast.packedGroup 6 0x2034382408588560334229855c80b7030415382b512e210b4061808513fe031c09083c307721e4c4df89d91d46385c2048b48807b030406189ff0f26122c11440338eaa00c4060837f049500c62f985f70bf21724019805b26b2021c0be80310eaa04ac0a3931b007a160c2c986b1090208447cd40318bf24d640a680310eaa17e412240878eaa17e402d9359060604ac0a5808686071d542fc93590be6053401884e500624d640a68c9301620c342ff80ec848b13940f4cc93025104ae27c8c930eed00f69ac814f12e2013401e8a0080b70e0412280330be617dc2fc85e10b8a016c4f5835f06c6452435888271056201421384b11d761bac246807f0d9e449c1e7405b80b617cc2fb85f908261ac45bc85f70bf217842cc812b0eaa1d4c0ba8303106a25c40f44381806617cc2fb85f90eaa0b543a989711bd2377c6f284130d6205f4239835f16f2155c959412b802a45247df8833104e11cc2de8805244900ce2fc803326b217cc1c0842d0eaa14746f285671bc217842e285c305ea150420985b50256369c07882371b3a06ac3538ab309dd0e0601982f68093120c27940338bf200cc024814b029e1d54043ca15192612ca024c0330eaa01ec02485f91926021c3bb404980920f0c24e4087829a1392019c5f30bf200cc209805b80b61d546f281571be900ce2fb85f900662de41c086b100b71d546d940338b3217dc2fc8087006636bc6d387550ea6050c0f48da512e23fec41a91eb107e139a019c599010e06ec03d85f70bf236bc6d387550ea60f0c0aa81e91b4a36cc24e8d1112e23fec35888351b5a368c1a2805b006636c2043c07b010e17e45024381860605d42f985f70bf22de41c08a0b082e087c2b444178be617842fb830302ea0e0450586111056109c41388050bf22de43a98235039e1ac404384af0dde167c20b86870f5a01fa1c0c07b0702005495987ba8ad32c44043c5e10c2220ac21386b119d6021c2ae43038bee17e42b48b790be617842b68a0b0c2220ac21386b119d61bbc043c6cf0d0e1d541818157010d15b603d85f7070915a63a9856902ae37e46cf87550aae19145458df08ad317dc2fc875505aa25c43c9455f86920c241a644cf8d1206d2244ce77036908b6116842c87fb16d403f41e7859a039424481e708350e8e28f851313f90d3e79e8e0f05c23d9a17ec1b501d30bf40748bbf1ad901e633d867709fd012616a82cd0092260c05885690fb9012616a8049059a02c402680ed098a03ac39c807881d70b3416a87b904a501e616a8049059a02c402680ed13420fd42b68079099e12f4872834e809301242b680e480930ff40758c3d05aa0e8c2af80491251157e075835687fb03ac16682d50162233c1ab43a3845a04a2075c07719c20ff42b6873901d504de0f783a281d701e48a3848301d614cc07240eb859a0b5405893590abe03b407581370a7241c462a830c87fb01fc229873907f915b638c82cd05aa02c406290b90abe0d5a2b4c14502510aae22a844f1b0e0aac6af45658c5a01fa2aacf7108a63de22a2c44d093615122a9c11f05ed152605885488a9f055c0f4440d911e01ec2064485890a01fa20dc41b0856141c1c7c38f00f6281a2a6cc7d000d08662e683f50431152e11590b88a930314072454591721a422a1c5c70d3a08ac365453b8eaa00ba290c5f9018a1d5a28ec1c50451101e16a866109ad0d4e0af898f085905660ac825b08590b061a98ee481670b04076840726c62e943e3874f016514463bc8f748a1b06c43e8411380fe06d434481131d910e361a0838c8a1709f40da44f78baa0c62279c45300fd00be1658c6d005e23ea278d2cd0f16076a26bc2d5222e0b2a26ad09f218912a621f807e885b12a403d88e487b716b403f43d7885a0f6c29383d684d70a4c148826a874f0e9c03d899089a7011450f8c8f0c4e0fd41304379926601ec1bc43c5941201ec1e24339859a051c1694223844648e200ec01d06710f6600e83d88677007419d43a3803a0e8a1b9c01d06e507de00e81f689770074459423d803a08f21b6c01d06d9018600e806086ef00741bb4085803a0212254c01d1225127600e89ba892b0074580448b803a14721e0c01d078106de00e81b688e7007438e4445803a2652216c01d0db5106e00e841a874300741d0428b803a0a2a012c01d0049105600e84148857007424a4429803a23ba209c01d0951103e00e8998881b00749c6440b803a22b2061c01d01850da600e836888130074345405f803a017a1fdc01d26f50fe600e886487ef00745d943f5803a1b821f9c01d14f108de00e8236846b007411a4231803a08c21f8c01d16190fbe00e8b5687db00745a843eb803a2b5a1edc01d16a50f5e00e890c879f00744f443c9803a2b621e2c01d16b50ec600e8978874f007452143a5803a2c121c7c01d16b10e1600e8b60870300745ae4379803a25da1b2c01d12fd0d8e00e89ec86bf00744f3435d803a27c21adc01d11750d3600e83f8869300741fd4329803a2b82193c01d16c90c7600e8b2a80bb34ec143805c861b007411a8128861716cc98e43078a8e00244d842fb85f639c41a18e2485f70d0419f8e34842300740be821100fd045600e811513e10ba604c807e85bf1bdc37e835085a309f479342a1803a0f5c1fb8712852f00744ed807b164509d67d4807e83ff) (ReplayFast.packedGroup 6 0x2cc02540bb801600c41bf8edf003a02bc059c61726b5012e005803106fe3b7c64680d3000619943638769003a10b44c6935d04121d64057400b80620074216837f0ace0a9c00588410096092c0938de50dca379a025c03106fe012c044c6170451012e001803106fe159c00580b7018a1d5c00e83fb0e3221ec96f400b80620074216837f131a096c30b800b0cbe19ac96f400b806200741bf842d131a096c30b85670016176c05d883f2561002e018801d085a0dfc4c6825b0c2e150417a843f0016000c4108031003a10b41bf898d04b6185c2a082430006031c36492df10f61c6436981c4806300749ac801d085a0dfc48b83f50062132c13180091976149403f4031922e0fd4064801d06fe000c4dc80310e9a22a2018c0030eae012c018807f01121f343d6804b048619ac0d281c1045500c6064837f003a10b401884c50a4a1dda018c0c906fe0be42888453108a195a015d359003b02cc018801d0cb20dfc07382cb040a097c54589f5064600ac77c875123060794329870b10a6200c20f85450841039e001803101660dfc075802e81bf014c172819a816700c45f7803101be22e4018801d0166053409980df01ce0e7432c84fd0d3e1b1a073c2110062007406f80b3029a19641bf86c70b721a843ac81e681bf1534018401d806202cc00e814d028a037c22c84d114ee013433190e70726162c22088c10b4e000c2a188c681bf02cc00e814506fe0534241807f01be039c2aa8d6a81cf113c22a8d6881bf120c06f807e803b0dfc00e8003005e00c200ec0310cca21f4018875101f2039c1bf80f50a6a3b7c3d4801d1df242d48c186470386013c0f28573100235d410283230e150076018837f0a6a3b7c64680090006199436387690d3e0ef40598053038e1184236887b112e0ddc25d820d03de06f4397801c81eb00c4073866501e903e607380310cca14e407a40e780fe133c07340ed840e051a06fcf7901be35b2073c37f216a000c07387e906fe42d41fa803106fe000c65f88fa81d70bb401840e780620dfc76f90b481bf11447b940d98cca21f2063c3fb01871a34115403186fe00c406180cd05a9030e1bf8031018303042b340898cbe097a018c37f01120b340188719032100c6018837f01120b340018fb901ce037a044c03101b2148406380b3029a0dfc075803101b20222018c0b3028a05341bf8003025600c405880c5192603b43ab8983009a338422880f900fd00c61bf80b3117e0b3402580c30062089c06fc34d07b21c4a018c37f059a012c05980ed029a00c409540b386fe02cc06f84e481870dfc166816700061d147dc80c312dd00c60188eeb083504a639785b30e35037e05981f901be0dfc0f440df825202cc0fc80df01b21c64290412981660dfc27240df83f20dfc06f80b301b206e40948520837302cc1bf8003059a06447dc83c08253217c09440b383f206e40594211810a2302059c0b30422001a059c0b303f20dfc076804b1dc902ce0fc837f001e0364059821197de07e61bf822906fe000c0fc935b188623ea101c015081606f20fcc37f1889071e261926c837302c40e341a5898a409a07ac0f504bd05f6185873e828f082410581fa814b181c1fc8233014a04be2c48202819b1c6443840c98006247463e8757018f1c6445a40c3868e217a060c003123a1d5a044c7390a41021e5458a5c810b090c123800680670f3c2878362805b144c28f83a300f60fb2001c37f0eaa17dc2fc803312e2000c01680c1010a01fc14d844f010d02162fc8003006617dc4b88755005a022404285c50be60304114813900b503063aa85f9000600cc2fb8971005a02240428c93028a1392044c503090601fc0448c930556195a044c08708a20a9a043cddf056a3dd2016c0330cbe1d542fb85f912e2000c422825f009e1d4c3c9802d16f2377c2508de4810b1d542fb85f9006625c400185030be610b49ac808500fe0bdc28e87530b6a021c33a865f090210fc28489e30f25021e216808500fe4d64281897105ee14742da847f0b221b4a042c5230a3210aa019c755000617cc2fc8033007b10b41eb851f00f60f4c2154033807a000c2f985f90b8a00cc16a8167059a230c45f8133028a02c40148983009a3384228807f00b732f420d403d807a1d54094403d8eaa000c2f985f90b8a0bdc019c503083600c48928cbd1dd604d41bd403180fe04bc28b842a800700c406080330eaa000c16a854f05ed000e0198003007a055c17b403d8ea600c40198003007a0ad43aa85f30bee17e402d86870cbe21d412f804f0dde212482881b90ede14141bc9149019224e202dc03300061d54018803d056a17dc2fc8971036a1eb483e807e807b055417b40038bee17e44b880310eaa00cc2f980030ea600f40a980c10451000e01880c10eaa1d4c2fb85f912e200b40018228805b0ad47c38f750182159c3c98e4f03f21dc44f58f590772277484e839f08020692001c5c70b9217e42fb85f3006200cc3aa80c10ea6016c08f8971056a3dd4153800300f603240be842b16f208d42cc81bb213a15741448088800700c406085f30eaa1d4c15a8f870bee08847ac80330b8e17242fc805b0282385c05382a700b2047c4b88f750ca6178484e802d141627ac9478002805b047c3298031056a17cc2fc8551010a10641ae80038de60cc401680030efa)) (q (ReplayFast.packedGroup 6 0x336220807e819316cc03f40c78042047203dc3b100f624d2062c3a500f62742061c3ef00f6281205dc8ab06c9026648583f08113291c18e4055810a067a00ac3070895002e001872a800b0014044840e800b0294002807b064d001624a85e70176078c052808900aa0014216823701ee149c84b879718c5001600180bb002a022402a807b114a001444b83df0e2e482419483d9069a002c275400580f60fbc02a80bb035e00541c2800500fe222c04c92ef00a24d32002c08900aa01ec17191190ab20ca40ba8701000a0d343f740bb814a01ec05d832681830e1c0da40bb80f6030405d80c309120ca2061c07b06c90306044807b07b21ecc1b240bb80aa1cbc0528089046a0c2424a800309d21c643a281310a2a1edc05c8351005e095c904872123d21e945f6827112de18c41e682bf2199005600a83c4815f16148f34089814a02ba00ac0bb002a022420740bd80061aca05dc07b014a0c9a05bc07f0a7210b2059c5ef0166353413e8f0c816709dc120407380e609c202ac0a500aa02be03d811480ab103c05780b309360fa40f1807b064e0d6c2f390af23aa1ebc3d986d1085a01fc02a8364816701ec19383ef1586401c18a40af80f60fc2052c75909290286299807e8113143c36a810103fd021e0438d1b02463492043c125024e3662030ce1b1bde04846c1405b8006163a017c9710e2e213c4b880530cd647e4937802f202e090c001834500b61d5c395868d0dfd016e80b802f0cd6090c061402f848619ac4b8805323f2405c2d3802e8097263401ec15d085900be00187170e561cfa015c971202e169c029866b23f2090c00182c50e2e1d6439580c70e7d002e4b8889700a619ac8fc83ca8013011c004800b0cd625c48fc88970795009e1ee8027066a38fa005c04700163f3c33382eb204d009e1ee8e56801700240058897049e009c2e185d50ead009e004800b004e072c1ab40278012011c0058897086611d404883f51e5e12b40da83f50e5e46dc2fe835680170024797800300161adc35e824f0b560072005c009008e000c005809904360264156400b804e002c01080091e5e43642fb856b0b56216430c81cb030e092403381b508f2442a013c04708e219bc21a85f70c563ee4487801b934e0ca2005c0091e5e000c005833901ae026405b80bd05aa43640a886cd07ce044a005c003008e0ab410d40099e5e011c00180090056002c00d9027086619bc31386290c56199c0cb802725d6065c19c8eeb0522137c72a849d134e25544e583eb0792483c28386d51cb5009e017803d1552009a01eca3702a20b52013c1b5242a06d419c813b053e287c7dc85c500b6009a017c42d232e0b4c02581c505f612744d3803d005d012e55286030be61efc7dc84f680370024015804b067217dc00587170eae3ee42e78743053e006c2d989528097002c843899d05d500be55083ea803717dc2a38aa520de220c18c400b805600240238003001610d486c84030e8a011c21a862912a6028414f833880170024023800b204e1c8c9bb400b805642c43a287430bb21c940c482f30a8e119423a847107ea0024797804700160ce41238993045613ec36e885d0d9218fc342400b8e86011c005801b210d00ae9b5824f1e5e169c00186bd0d6e007638b87ce80171b2451840098006002435b901712e2169c3358f2f14521f3a004d017008e19ac8fc89711e5e1c5c2d387570e861f3a001c00b06fe002400182d5033a097c004837f00060b54334800906fe0304001c00b06fe00240ce801d05e21d64001800906fe002c00e8675019a1d5c7dc87410a920a740158825054206ac44d88a3039e0c840bf8351087100ae3ac8003001203343ab8549003a0dfc0e284e48013002c06c837f0a7631f40058041003a0dfc001802b000e132c26884bf0432098c33a800900fe175c2ea8cb71976113c4af400b8eb200bc005801d009615349ac404b80961d14005801d06fe000c4d082cd14fa018435581370bbd0186005837f059a29f44d0804b00061d143f9404b80160dfc167802f001600740cc800726b100be005837f000600bc16a40318e9e2882005c031003a10b41bf80890ace1ea43a780870096002c4c680c904ce02941078513024e0ecc0de8297072a373a005c04b010e00c41bf80890ace1d3c0698c8d003a002c25b84c718b24d6c30b83730416081c29f81bd268a04a419d404b810e00c41bf80890ace1d3c00586b50cca034c00e842d04864df4052852b00961b2403081ab0b6e03ec027816509de05da052c98d04120322043c08906fe00c4005801d015e0294295848f010d029605780b3085a04644c64089801600c400e842d06fe000c05280bb271e03143ab80890452263426d84d925ee1ff494b834710f502ee052801d085a00c41bf80e70c2e02ea073c8871319032669a8e9f024e369a062c00b00620dfc51080c50c2e02dc0ac40a5801600c4121801d06fe000c07980c9014a1d5c28e8743143228843c381ab0b6e19ac4d884610d924e4a052c0c90c0e0074216800b00620dfc001874f110e263412d80a5096e082c2ef8961158a2f82064c03106fe007411b8159110e08a205dc88702b1012e0e2935a8017012c005803106fe3b7c64680d30006199436387690d3e1d3c442801d017607bc064853d25620e8410982028193002c018837f1dbe) (ReplayFast.packedGroup 6 0x1f7c07bc2d91e59039e04385030dca1b9c07b80e681f3154c16340f798fa08a407b82e11e8903de63e87df03c1039e11482530fbe3af2043c0870246039c37286e701ee08a46f240f78452378c5f08be30cb2207c6e440e7824608a46f34087810e08a470c40878dca021c1148e16810f1b9c281852501ce021c28f82291c2a303c6088659103e382c07b81e7053103de0758e1101ee382417682db1c1903de11d8277132d039e2818229062d021e04382290565021e1148d2080c3021c03040cf85d60622024c4c31229002675a80cf036a00240248e691d1a0a1413b8ec91cf62fcc8158ecd05c23812067c1b5009239a469c82831d6901260048e8d013e033c00184b30552235c6d79351009213441b540cf813e00247468c5105860b146d78ecb019e039c764865f259a00ec762817b0e1e19dc33e8ecd05b639ea01dc03b07a1039e04f80cf036a0b147658eb504fe39ec5f99352819f027c1618daf1a7203dc7028eb5019e3b2414481b4819f40ac2858e7a80933b2469c80491d89002606780e70f62002415d809e8013039c73480cf001234e46d780f71c0a06d413c82871cf640ac76440f781e204840ad400981ce033c16a8ecb1b5e39a401b87b1045204ec70280f70f7a1e3495d8009092903de0738e690ca2033c6d780370f62095419a8eb48013126c00489b681cf039c15b809e81cf033c001864118e63b2a067c09f019e0ae490c838b1429033e702809f18fa0ae447a8a151d9a3fec1738e7a813f06d401cc27d013e06bc69a8c4500720b342b3865f019e2364104806518860992067c0e7035e1ce406740e780723a8a067c1af1a6a027c01c82cd0cbe033c33b870f01d6081c3da8323054e39d47418e991d4e3a744ba86970c9a4bfc3598e2910720d143e991ab06563a5a067ce9f129e3a9201cc03917de0aaa01cc1af0cb234d404f82cb259a01141fa8c430072033c040870f013a16dc0329176819f027c74182a71cea310c0d782cb259a0fd41918045077a196407b80f901d6039c74e835300c6026c16d8ea50cee1a6c100811d0d923a9c37885970b5e072c71440399b4e027c16581af0cb234d406780e700723a7a067c09f1d060a9c73a81af0e1e19dc0df4039813e3a0c05481af259a081c0758e9d094600e406787890f0a1ffc80f841d0c3a194c1478ea7068e46aa04fc09f1a6a09f61538e7504fa3a6204fc09f05570aac74c42ad81620932155c2a71cea09dc731409f8412310c04f42098e7a06ba04fc1af259a0fd402282a70556027c1048bb9068a2ada104c1af008a4b3432f83f50556027c0ec86750e1e18cc33c917710ae072c10482be813f06bc04f873710ad0aae0d792cd07ea0eac022865f01ce0d4c4c982ad02d20aaa156c1af259a01141d580e706a6264c156816f057f1ce41a842ad835e4b341fa865f055709940d741d9830a06a40ec42a7835e0a9c6218c4514dd0a9e0d7867d1cc63a641418a1f1a690a867dc8494835f48541538ea11d320a2469a8045035e019c1508bef0cca44746d3887d06460afc3f28e83015201141ac89210c964cdc74b91ab1c520c043c292bc854f3a842178e98835f48540228067013602741fe8c430fca06bc26942a19d423a641448d3504fe39d40338bed21990a7660983ad01110a6e0028410852f12a4093816482ef05dc004807e84d7125c125411f891e047a133c8570b2e027408a42638952049c27f425f8b6e3472116c22d0436327212ec00301c2070212dc1050a1909460828028849f199c0c3424b81a6165a124c21f07fa06ac10681dc848b12a427f424180fe247c0b2411f895213ea04ec11f013908de08f8a2c8323047c0c8409b823e026a119c11f0a79045e08f81168103047c0404231823e08da114c11f0559071608f81c4844f047c118416382c610b20adc15b0859057e0af842c825304a42164127824e10b204ac0950859023e047842c843f0ba421640e181c210b210dc53708590866296842c842714c42164141828210b20a6c14d0859055e0ab842c8297052c2164143828610b20a7c14f085904d609a842c827f04fc216415182a210b20a9c153085905560aa842c829305242164211844e10b2084c1090859042e085842c821b04342164105820a10b206bc0d70859037606e842c828b0514216408d811a10b2106c21f0859024e049842c820f041c2164139827210b209dc13b0859082e1cf826a8413091c1a541eb8b164eba042c085080900762d4801c80bb01dc02e41b783d606da103c2c126b508160cd854a81571bdc0554203848e288a0ffc63d128107e60cd9264834b01340d241e980060d9a0f3c00304a10796001862083c7000c12e41c7800613a20e1c00310ed07060cd8ba2837b000c44e41b98006183a0cfc0030fcd04c60018130833b000c440419b80061b020ccc0030d790276226809c8323113429f4189889a10c20c3c44d086d05fe226843280ff121c03f417788fe01fa0b2c48100fd0576294807e828f11bc03f413788e201fa099c42300fd04ae212807e825314d403f41278a5e01fa04ac09500fd0466234807e822b119403f411388c601fa080c46100fd03ee346807e81f311ac03f40f788fa01fa07ac68f00fd03ce233807e81d711dc03f40e788f601fa06cc46d00fd023e047807e8123024403f4097812e01fa069c44300fd))) (q (q (ReplayFast.packedGroup 6 0x166b282291aca00146bc81571a6d00160028d5d006e0aec6be86e50dd235fc1828d7a806f35940418d19006e00146ae814f11ea35e46bf86e51afa1a840de4083800a357415782b51a8a0bb46be40379af600146ae8d6511ea35fc0a786e71af100161468005135e020c1518d651a8a053c9a881e31af235ec3738d7e800b35940638d7b0e72031c6bd80371afa0344146800505a6052c69b40058cee1a5c9a8865f1a321c3c05481811aee014c0a3800523f21252063c0371afa1ba46bc80d1036a1a2409386dc806f034434d82c7058a34646a280a9006e032c3c49001071a360433087391af6412c92180570d02031a068cd7f025e35e46b286e50dce35f46bd82c501a104be6b2828d0286069a068cd4505460a345d88baf1aca03441698659103e0b6c6a840d1858e0f52063cd4506460d0419680c70df23602002c2291b0235e40028d7d0c9a04bc6a2865f26a2240c68c80831aba129434b870d01a104be6bc8d81000a35f4158812f1a32129401b80d123120e32097c1350d4900165d88baf121206746ae82c7058a34646a280a9006e19541a0838d000a1ef428f878d025d069e6918d5d05c235fa0cac2d11ad500160028c24830300140d3417b800a424a07ec00501f9004e002801282e300144584169800a23f2097c005054904ae002840a8203001440d40cb800a032a068c00501a103fe002886e81e7001449c40ad800a283a055c00506b900fe0028a1280670f6c2d28186804f000c0bd4021800a149c0ca93a906c5001e002849d000e17e40cd8021004e00cc0fc81e5210a39947d3884f00a200a40b6810080670014013849d000e17e40cd8033033e05e4055860a80670014013800301c64b2424e85f90e2e1d348ff8795047e0dbc0804027800a06d424e80070eb217e40cd803f03ca00c4842884f07f61b740138033070610341f1403f800e066c01f91ff109e182c0cf403f800a1274003819b000603fc71e82b90e72094c9528238800f00140cd8003007e001c056849d036a03cc15b933714561ce44a492a51a9d03ce002812f025606d424e80ad000e00fc00187590e7204040ae868901e60ae45e5412f800a127401f8219020104ae01f8005064a1272080c40d0dba2f3a079c5f9033606441df914281ab05a401440cd87fa16ac0c340ad800e02b40dc8a55109e070a056c005007e21fc24e40ab909e21fa038c40d105d019e0e2809e80bf1a247c183311ead001e003803f0bf2066c02f81b921aa176c055405f81120156002849d076e0d7201fc05f019201543a6805f02521d64001803f01fe01c406680ad0572035496a92910956038c37c84df00420c4c3bf80d3073e0dd410580670cb61212066c03f00be04a40cd822905a901c63ac803f01fe01543a6805f02ba000c0958667096a040409b873500e24a4410584aa80e3001400186f901fe137c2fc80210e2201c4066839f245610a42068cee819b00142fc819b093e4b1c12f836d093901c62ef90e503e900fe097803f01e60154334805f02ba04a437c80210b9a12d4248811d019a1cd439c86dd0b2e12140388181008a026a097c0550bf2066c05540f38bf2066c2e9830709b900fe02a874d00be057409487590336000c01f80ad0e72035496a86dd065d03563038231188902b607180db0042175c2e88171241a1dfc397826a80bf01542fc819b00be176c0b8900d075203fc055c0d51e31017e02a805f0e8a1d0c055405f80aa02b438b8005093a01541df84b50cce1d6400181870022014c023900d241a03fc1f2825f06da0e7c62c805f025d02b602a871700aa1d642fc819b015a065c0b691cd0f2a088426e82d5091e06440ab9306815b001424e80550eb217e40cd80030e2a03cc2e992910956137407080e3041602b41188c1b066e311a079c0550e7203cc37c875903364df40c881bf039a1b748668373030225320e6c19102ae1b7420681b50d123b420dfc0050336000c070849d05aa055c64840f38e76015600285f9033600840f481b902f20c7c008849d00aa03240df8261121d015601081e903720c7c0b785f90336067c2e7831b09562a943ac800300aa04a40ae872f0b2e03cc08080cd03d620940e18205038a19b416190cc80ab17e40cd817920de00840f481b9063e05bc008831b09562a943ac8003037e01540c381c3032203820dfc005093a004400f8019037206fc32f82ee837f001424e8003037e19ac0da81c301c2027403e86891b260d0c69641bf833e1d0c0dc829f01fd03e67208e5d067e3c6a04bc09701f106be2c981cd00fd05ee15c82c3000d048e36e82528243084430c85c5021a13ec2c9859a821f08a401c40f9812200a2046c1ad011a077a049d32f0052062c04981d481ef066c38c8aa481cf1c6400181e9033e375c3a1825908ba1f3a058c5c521ed021e0d6824a808334740a98bb8805b08a40438041024a00b46b886e51ade31f41708d5a8083021c0208e191822303c3728e1718fa196470682db103e0cf2020c08700821b943738e1501f2387a020c0871c421ba470c80f91c4500b604385030a4a091428f80e7008208a41298f8118fa00b47bb8bef1df6043c11d8285069d00b6268802c808308a4292851f0242010407b80b1138203ac7bb82bd1df608ec3ef8f2d04ee3d9a07bccc719923d241668a6f01ed048663e80f91e92) (ReplayFast.packedGroup 6 0x38400a802d07ea014c33583070486027c16282b70066008c18580250076018c134834d053900ee1a6872d0d920a7424880e503ea0212012c3f500a619ac183830b007604a40c38fe5068a0a7401283af008500ee24980608047014c1218023092e124c01d80bf0286018612e84948077014c33585dd011e262a011c5950b060224021829d1a120d1c1a2802307a21cfa019c09f056e00ac0708053048600cc32181ed020a4a2a019c09f058a00ac0708053048600d401981550276262c3a440338056027c01680e1058a00ec1218053006a19ac0309337006600a4084874901063f940c3406187ea0184031c053060e0dc2030c0530cd605f201dc5950076050c4c58025042d00ee1218053004a09ea01ac01704b500ce99b8347204100ae114809f002a0712011c0231d7e38bc7448dab1d8600d4015402388020e540d9836480431cfc0898596802b0fd4029866b060e090c0668063002a01ac09b821f012200840e78185039600cc3bf82670926031c26d40218486014c031801500d60244075821f026e008433580cd07ea0c1c01182c905861dfc12981a904ce406403382dc8047090c0298063002a01ac048821f026e19ac06683f5060e008c0d5826720321b2407686b9092228842ef4023802a01ac075821f004208c40118cd90da5008e00a806b043e018c09b8021005a02241a380330926070426d82ed058a00ec011403188b615c422f40218cd6014c034801500c619ac01683f5060e090c09b8275022a03ac11181d3039e1cb401082df0d7e047451086a30586094a010c3f504861cd41a886fb0d7e047424885df09b6036c0fa401580c619ac02980cd005a0054010803100d609d405081af00fe16449a293370da500c6029866b00d219ac02980cd006208b41838243014216c468e83f5268a0a6c021813d035a0eec0308ff1005100c61fa8053060e063c040821c804300540da822d00c619ac02980cd005a0fd4183803105920af416184c5193a088c03a8087004202060e483c70e6e229a010c66b011208b40da808100ea014c0668d1d00423d0c1ca804304e5008611681250041021e2ee807f04a612a40f54021845a144c0da866b0486044c16f843d00424ea407e80c506fa2962040c243073635bc6ad86e90dca0e646b68d711ac61bf421e40758a4a01d2018c0150cd6014c03485d90142070424a4015810201ac3358053019a090c00a93370dee04f40ea81db035a06ac3bf8231025228840d780fb0d7d005604085dd00d600b412180150b2a06b40d4877f01ca00c40a386d2802b04cc072866b00a603341fa8307048607a40ff801501cd02063358053019a090c04380e1098a04f4040877e810f01ac031866b00a603341838087035a076c99b819f01c9021e1fa8243027a00a424985df016a07b4041823103aa056499b82c50eae1252041c129007a0b144c5406b8cd6014c034d371030d019e076823080c717e424a403b8a4e0a2a019c66b00a603340ec8066805b018c016824300a6339c18383f5010602a4014866b019a01a4068803b052600cc03586c9010d00ce1218053005219ac06683f5060e00ca068c1b519ce019c12180530052131404081cf012e0f4406840818cd6014c06683f5060e01ac04380d30e6e01fa01dc1b5005a090c0298ce7060e0fd404180a9005219ac06680690ace1ae4261803b0102012a01dc3f5012e00ec068c52501971a247bc40a983e6036c14884cd0acd019e3358053019a090c01481ad03ba025c855818680671b2442b402d80c600b4034808307ea014c3358307048606d4035806700de17c413a803311ee089c0f7836f0bbe124425e804b022e0206364902880df071401c40678142019a035c1b500a619ac0c3852500fa0e6c261806e80c708a4034402d80d208a40348081026e014c04d8063023e103436e802d1ef901a6035808300a619ac03484c3011f04a40c3806fa1621252034c0e100de01a401e406f81c2020c1fa80530cd6090c16282b700d2262c1da808f02b60c2403785f10bea061c069837300a619ac18380a880df262c1da83090622090c029808f07ea19ac1838499089201bc054c0cd19a901be4c5815b06e608441fb406b80d2038404183f500a619ac183824300de0334054806b05ca262c81480c78d721b22035c08300d202a4063813f19ce014c07083f5060e13342b3806b0c11031e0708163058a0adc4c583b5068a0752054cce70cd6014c0668243025213040a081870e0e063c0eb406f836a01bc0a18141007101be03480e101060fd4029866b060e090c05485c903de07c4172898b0e0e01bc16286b902c608d401980bd8d92165a054c06901060fd402983070486133403580a9076625bc18782510abd02a607082b7052218240b1903f06e6083c27a406b87ea014c335830704860424035810b07ee0adc1498123078e1892047c96f25160cca034c1b500d2054c0aa803880d3023c1fa80530cd6090c05482e500ca01a406340a981c20fd401d8243060e014c041808f0bea02f426680a90245031e070824313161ae449f40bd84320dbc247885b05c9023e070808307ea014c33583070486061c8fe8129011e0b9406f80a902464e3c9be80e481530384121815102760adc1fb928b0325020e3a28494806f0ff41ed82348057193424a86970056126c05e881d02d1)) (q (ReplayFast.packedGroup 6 0x8c430381c50002001c0e7803304523d846578e490006003408c8f5f03a61cd47b4834325fd001e01f852700ca08c40e2800100e6001c001806700c212a40d586070e6e165c1148cae800f08a47b04001836a00043438065038a16dc1c1801b06fa009c39f871901c9000603281c5036a16dc1c1801b06fa08c40d58607007e149c0198007039e004c01384ed0002074c99882291ef1000667e80011975009e3978098802701dc29380610006003408c9397004e20c44158799084e04b43768c9b01e21b3c3578501015e17142ec81d301ca1cd43ab400780ca07140da85b70706006c0dd837d002608c40d58607007e149c0ed813d0316063c013882b084e1bb4367800700c2000c03384a90eea02bc07a92dd0179001e0da8607010a01f402385910b0a08a40034085845235aa039c0650b6e0712037c739016101261c1801a800300040244067800600cc030800d09521592032c10f0369000e001823680c7000c3ec4061800608ca02ec0030185014e0018176808f000c120402f800600ba022c003080d010e001841a8077000c0fb40278006156a00ec901003a085400fc5db003d0076480850c802b087c021401180064e6a003d0c105a1000e24a8011000e17e40cd8003004e00ec26d4003800e1c6400180110336007406d85f9000e1fdc3ab80150c15004624a8053008e00cc0da805d0996059c03784c901b6001c1fa801102ba01f40308719010a16dc39b87f70eae020416b85d508ba01140468d6680c3029400380f7008e00cc0da801102ba1a24029805d00de12e426480e300c632fc4af8061013a01cc3a68111131216dc42e80668023001c0528053008e00cc0da805d0996059c03780e301b60644008806500c500460da80611132024404b801103f606140db406f80a608a402981b5014a01ba044c7b7011102361c8823c810f25bc0444085838e0222041c131011102061c8812a80eb3154044407398b20222038d08d011101ae3a2808880d30c24044406787220892032c0070e3203ec07a820480c7001c0298033014a01bc00680630d120ff424285910e321b4a031c0530066011c052806f0996059c07180db001a3cd41fe848501a604f40144061831a00e202ec22900a5011e0238033001a039402e8006808f014c0da8617021d01160238739035a072c00b80450139016e8bb870e80a7014c02d8003000e0384006805d8e32070a02dc0530436039202bc08d0125014e029819b0929014e24a825d0076001a026ca8b0049012639c8016808f1cf41324043804606d201dc719016100ce0018494805b0ff410f8164803b007426c401f888e042c27d401d804a0b52008c0650356026a006c011001a02dc0a38137004a06d411480e880333614044400d836a00341148025002204dc0a380e8801b00340088137028e006401281b51a760174654400d836a00440a3813701b20094006801d0a8e2e8442e9170803b003400c8011025204dc06c8025002e01448bc89290c4e44a4137400d803200440948137004a199c7e7801d204e0694006800f003e07543a8827104da0b4c318829f1b0a0db438c801a803f09c413686310c6643fc39482d312b20a7a00ec01102523f3c00f4019804a055c0088147026e0bf2008c025002200740a6815705aa010c02883e500310076012801d04520f9200ec0a5046d005e71e83570035004600e80250022005c02182cd05a6053c262824c802f005c0088025001a013402382d30cc6130c0c482eb036a43fc34482710e1e34ea008c017014a0094008804d005a130c1f281b504521a240a18033000e0392019c3570e72381c01d80a71b6100b60088047001a00940da8689005a19cc0c4862704e234ea016c0a5002e007e17580e480330b5433180cf005900460088247003a005c0528025003200a400f8193021204440c8401f804a029400b80110032007c029801a803f0c941b68323200a483417d40198086006400f8033061e05bc00d836d0b6e075c024809d02920b52019d18b003600cc1aa401f84060e7c8104011803a005c00f8011053e18a448a81871fca0bac1b440498022006404e8154803f007c023800d003a00940da829f0c5218c4387827100ad007e0128017003a133c14f86290c6224540c3870f1fca012400d401d802e0094007801f0086007406b82d3052206d434480530036012432e90150e723f140c3405380660d5a024c32301f24034192403b9b6239ac7678e31067e040200ec00f008608a401d4017804a014c1f2822900b6012401280510086014c26282d305220a541f28017043205540da801d0cba1e943878677081a02ca00ec05100861314169801700b601843138187003a151c1f98aab030501860da8fe104e201c2029c05b0092014402180a5004a05fc48a90150a8e158431382370fb2181406b805305a9016e02884c10ac605fa029c155036a1a240398d3a80930efc0288043054200940288043014a012411b84c505a6091c14f86df0c521aa40c3854703220dbc0b592db00521dd4780403b804a0f9401d404980a2010c0128049098a053c48a8c33059901260288043077e00941698247053e18a4318863900b61252021c663009100ee16a82cd009a0ab2019c71f049d00b648a804d09ad00ae11a8008804b213c00a802f0929008e11a8038802b029400a83730056) (q (ReplayFast.packedGroup 5 0x6d401f80030a06018401580ad002a02640128175008100f626a80aa807708bc055403980ba046c055403789c6017201ac17300b900be0558c0500b900b622b805c80574814055402981160172013cd0b0155009688c805c8043129c02e401f8832017200ec5e500b9005e1c480aa802b0df405540138a2e0172005c51b00b9000e1f080aa800302ac000800b002601b40058003002e1252008c495006617dc44b801b24121c5c175802510fe014400881788017002c001c003021a103a009c013021a04fc052800300760022009c00b00ba004c0a58151006606d400184e10a2e1a2400a86a51be6362470e805902e2029c081401580ba00cc0da86890a2e004c0a58151092a181403284ff0afe164c2c890c1002a00747cf401589fa13fc032860500be005432d80b0803b017434485171c3a0bfc16282b7004a0b844a2401380ba029401a805d0026056c0018445082a0074013809480271254001804500261d6422240138066037406b801303621054014801f0e9100562c9857f0cb2016a001c05d03fa06d400a85170d12000c05584950eb200ac1ff8f99069220947c787190091000e00a84950006005e02f86290cb2196c05883968007017400a80610006145c09f8008802b018400184950c0a12a4064805301f6002c09d8107021604d414b802f002a019439c87370172005c010805101a9005624a802f00661c22005c4950952032402986a504c5000e02e80ab036a0184001803301ba035c24a81fd0c0a1d6401185b70016145c0318cbb0e721cdc05c8f61070600e400d8145027a03bc014816105a1002e2db86050952087c0168053008e197407d85470bee1c5c051822b00160eec010400380c207f402580a5007a0b5424a819905961a841de8605036a008c02684a9002a013c01b807f0d92000c18280650b2e072400b404d80ba06d428b80632056470201ec2d502be00f411a81cf0006005a025c04d00ba01840fe804b004e013e24a806702c5012e24a875900c207f411a804b095200b2025c04f009601b60da806380ba145c065404b80c2197c025813900bf01e4387404b80ba145c0fe823500c2012c0da825f00c5013e1de806103fa013c0368073014a08d40e781c903a2012c083810b005205b40c2801b036a4cdc278805e80e701b424a806103fa00dc14b8759002901b602e849500c207f40b180090a2e019e00a83db101501962c2939c80c704fc09c814100da06547b04061800202aa022c05d006b146c00440278a2e0022009c10d0026176c10992630241004e109810d0c460482007c0630011001e00781ab0069000e3a880448003029401f852700ca) (ReplayFast.packedGroup 4 0xa50006000401f802f01310006000803f036a0204002400180020064038803f00160184086813f028210340d14001800200240da80030342001a004c44500060004005803b081d0016001800b002e00f2000c005046a1254019800100120034904800f092a00cc002872f00d61c6403480890172020c1a88257036a47a439080231ff6021a007c0610002002401980050006125400d80c1001a48240cb800f0ea24c02007c033001a3ae474c8eb30042053c6d440018a0600040214007802e009a002c1bb000702ec00180a5000a103c030820d035601d408680150086003a002c005002201841068013082a001c20a8061003d004e019849503560184106801300020074897800d241203fc00fc05700a9004e0098061041a003a008c005002600440078033092a004400284450002003400e92090f75007639888291012004c00f802502ea06d4344803100ee0752008c005088a018400887bb005a0e9c000814102ae06d401984950002003400f87311052202400e868906c231a401b8f730d9e1abc21d806f0a0100560308248800b0184124840e80070054052800301e600e403d4003836a000c0fe800500720f12002c06102f60e3c01a86d5005209fc1408689043e001200ac033092a01840528001024e003405d85b72412)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30899 : (runProg 6 (evenMask 217) (s30899,get4 s30899 0) p30899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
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
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h56 h62 h63 h64 h78 h84 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z747 u16 16),(R Z5167 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1626 30),Z6094,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7056 u16 16) u24 24),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z162,(R Z4246 u62 62),Z162,Z162⟩,⟨Z999,(R (R (R Z5372 u63 63) u84 84) u127 127),Z999,Z999⟩,⟨Z1885,Z6372,Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R Z7317 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4847 u62 62),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1275,(R (R Z5662 u63 63) u127 127),Z1275,Z1275⟩,⟨Z2048,Z6658,Z2048,Z2048⟩,⟨Z2946,Z7441,Z2946,Z2946⟩⟩,⟨⟨Z484,(R (R Z5028 u63 63) u127 127),Z484,Z484⟩,⟨Z1421,Z5838,Z1421,Z1421⟩,⟨(R u107 Z2229 107),(R Z6846 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3357,(R Z7679 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z809,(R Z5203 u84 84),Z809,Z809⟩,⟨Z1756,Z6182,Z1756,Z1756⟩,⟨(R u49 Z2499 49),Z7164,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4467 u63 63) u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1095,Z5431,Z1095,Z1095⟩,⟨Z1955,Z6434,Z1955,Z1955⟩,⟨(R u113 Z2714 113),(R (R Z7338 u16 16) u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z354,(R (R Z4893 u63 63) u127 127),Z354,Z354⟩,⟨Z1306,Z5709,Z1306,Z1306⟩,⟨(R u56 Z2066 56),(R Z6736 u24 24),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2989,(R Z7491 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z5078 u78 78) u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1504,Z5972,Z1504,Z1504⟩,⟨(R u43 Z2249 43),(R Z6917 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5269,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),(R Z6244 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),Z7197,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,(R (R Z4620 u63 63) u127 127),Z247,Z247⟩,⟨Z1131,(R (R Z5493 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1980,(R Z6476 u24 24),Z1980,Z1980⟩,⟨Z2780,(R Z7374 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z388,Z4932,Z388,Z388⟩,⟨(R u30 Z1325 30),(R (R Z5746 u63 63) u127 127),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R Z2101 u120 120),Z6780,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u109 Z3137 109),(R Z7571 u24 24),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z587 u16 16),(R Z5120 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1527 30),Z6012,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2313 109),Z6940,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4048 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z933 u84 84),(R Z5342 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1864,Z6296,Z1864,Z1864⟩,⟨(R u113 Z2553 113),(R Z7294 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z289,(R Z4758 u78 78),Z289,Z289⟩,⟨(R u23 Z1164 23),(R (R Z5616 u63 63) u127 127),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1996,(R Z6556 u92 92),Z1996,Z1996⟩,⟨(R (R Z2839 u87 87) u127 127),Z7407,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z404,Z4993,Z404,Z404⟩,⟨Z1365,(R (R Z5778 u63 63) u127 127),Z1365,Z1365⟩,⟨Z2196,Z6812,Z2196,Z2196⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),(R (R Z7646 u24 24) u92 92),(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩,⟨⟨Z618,(R (R Z5146 u62 62) u78 78),Z618,Z618⟩,⟨(R u23 Z1580 23),(R Z6054 u24 24),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2329,(R Z6976 u24 24),Z2329,Z2329⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3654,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z752,(R (R (R Z5177 u63 63) u78 78) u127 127),Z752,Z752⟩,⟨(R u128 Z1661 128),Z6116,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨Z2435,(R Z7070 u24 24),Z2435,Z2435⟩⟩,⟨⟨Z166,(R Z4270 u84 84),Z166,Z166⟩,⟨Z1009,(R Z5385 u84 84),Z1009,Z1009⟩,⟨Z1889,Z6392,Z1889,Z1889⟩,⟨(R u56 Z2647 56),(R Z7324 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z331,(R (R Z4858 u63 63) u127 127),Z331,Z331⟩,⟨Z1281,Z5667,Z1281,Z1281⟩,⟨Z2053,Z6676,Z2053,Z2053⟩,⟨(R Z2971 u62 62),(R Z7448 u92 92),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z495,(R (R Z5046 u63 63) u127 127),Z495,Z495⟩,⟨Z1430,(R (R (R Z5852 u62 62) u63 63) u127 127),Z1430,Z1430⟩,⟨(R u107 Z2234 107),Z6869,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3375,(R Z7694 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z813,Z5217,Z813,Z813⟩,⟨Z1772,(R Z6194 u92 92),Z1772,Z1772⟩,⟨(R u113 Z2507 113),(R (R Z7176 u16 16) u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4546 u62 62),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1103 30),Z5437,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1963,Z6442,Z1963,Z1963⟩,⟨(R u113 Z2725 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4905 u78 78) u84 84),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1310,(R Z5715 u62 62),Z1310,Z1310⟩,⟨Z2076,(R Z6752 u24 24),Z2076,Z2076⟩,⟨Z2997,(R Z7507 u24 24),Z2997,Z2997⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z5082 u78 78) u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1509,(R Z5984 u24 24),Z1509,Z1509⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6922 u16 16) u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5276 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1830 107),(R (R Z6256 u16 16) u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2525 49),(R (R Z7228 u24 24) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,(R (R Z4672 u63 63) u127 127),Z267,Z267⟩,⟨Z1140,Z5593,Z1140,Z1140⟩,⟨Z1984,(R Z6484 u24 24),Z1984,Z1984⟩,⟨(R Z2784 u120 120),(R Z7383 u16 16),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z392,(R Z4942 u84 84),Z392,Z392⟩,⟨Z1343,Z5755,Z1343,Z1343⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6788,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3151 109),(R Z7575 u24 24),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z592,(R Z5127 u78 78),Z592,Z592⟩,⟨(R u30 Z1536 30),Z6030,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2317 109),(R Z6947 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4143 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,(R Z5352 u84 84),Z960,Z960⟩,⟨Z1870,(R Z6304 u24 24),Z1870,Z1870⟩,⟨(R u113 Z2557 113),(R Z7301 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z296,(R Z4786 u84 84),Z296,Z296⟩,⟨(R u23 Z1168 23),Z5627,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2020,Z6608,Z2020,Z2020⟩,⟨(R u56 Z2852 56),Z7417,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5001 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,Z5789,Z1398,Z1398⟩,⟨Z2203,(R Z6822 u24 24),Z2203,Z2203⟩,⟨Z3320,(R (R Z7650 u24 24) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u45 Z634 45),(R Z5150 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u23 Z1589 23),(R Z6062 u92 92),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2334 45),(R Z6980 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z761,(R (R Z5185 u62 62) u78 78),Z761,Z761⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6124 u24 24),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7111 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z176,(R (R (R Z4312 u63 63) u84 84) u127 127),Z176,Z176⟩,⟨Z1076,(R (R (R Z5396 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨(R u109 Z1924 109),(R Z6410 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7328 u16 16),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z344,(R Z4866 u62 62),Z344,Z344⟩,⟨Z1287,(R (R Z5679 u63 63) u127 127),Z1287,Z1287⟩,⟨Z2058,(R Z6715 u16 16),Z2058,Z2058⟩,⟨Z2978,Z7466,Z2978,Z2978⟩⟩,⟨⟨Z505,(R Z5066 u78 78),Z505,Z505⟩,⟨Z1466,(R Z5907 u24 24),Z1466,Z1466⟩,⟨(R u107 Z2238 107),Z6875,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3382,(R Z7755 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z824 u78 78),(R Z5245 u62 62),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1778,Z6218,Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z7183 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4552 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1113 30),Z5449,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1967,(R (R Z6456 u24 24) u92 92),Z1967,Z1967⟩,⟨(R u56 Z2750 56),(R (R Z7354 u16 16) u92 92),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z380,(R Z4911 u78 78),Z380,Z380⟩,⟨(R u30 Z1314 30),(R (R Z5724 u63 63) u127 127),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2084,(R Z6765 u16 16),Z2084,Z2084⟩,⟨(R u107 Z3041 107),(R Z7527 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z551 107),(R Z5094 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1515 u94 94),(R Z5992 u92 92),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2275 107),(R Z6927 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z906,(R (R Z5302 u63 63) u127 127),Z906,Z906⟩,⟨Z1850,(R Z6272 u16 16),Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z7235 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z271,(R Z4704 u62 62),Z271,Z271⟩,⟨(R Z1145 u94 94),(R Z5606 u62 62),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1988,Z6516,Z1988,Z1988⟩,⟨(R u56 (R u23 Z2791 23) 56),(R Z7389 u16 16),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨Z396,(R (R Z4950 u62 62) u84 84),Z396,Z396⟩,⟨(R (R Z1356 u92 92) u94 94),Z5761,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2169,(R Z6796 u92 92),Z2169,Z2169⟩,⟨(R u128 Z3195 128),Z7619,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z604,(R Z5131 u78 78),Z604,Z604⟩,⟨(R (R u30 Z1544 30) u62 62),(R Z6038 u16 16),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u109 Z2321 109),(R Z6961 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4168 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5361 u62 62) u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1876,Z6332,Z1876,Z1876⟩,⟨(R u49 Z2576 49),(R Z7305 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,(R Z4794 u84 84),Z300,Z300⟩,⟨Z1241,(R (R Z5637 u63 63) u127 127),Z1241,Z1241⟩,⟨Z2029,Z6624,Z2029,Z2029⟩,⟨Z2893,(R Z7426 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z449 65),Z5006,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1409 u92 92),(R Z5809 u62 62),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2212 43),(R Z6826 u24 24),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3326,(R Z7667 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5156 u63 63) u78 78) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1610,Z6074,Z1610,Z1610⟩,⟨(R u109 Z2357 109),Z7016,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,(R Z5197 u84 84),Z774,Z774⟩,⟨Z1742,Z6160,Z1742,Z1742⟩,⟨Z2483,(R Z7115 u24 24),Z2483,Z2483⟩⟩,⟨⟨Z185,(R (R Z4366 u63 63) u127 127),Z185,Z185⟩,⟨(R Z1090 u87 87),(R (R (R Z5407 u63 63) u84 84) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1939,Z6422,Z1939,Z1939⟩,⟨(R u49 Z2694 49),(R (R (R Z7333 u16 16) u24 24) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4874 u62 62),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1301,(R (R Z5697 u63 63) u127 127),Z1301,Z1301⟩,⟨Z2062,(R Z6721 u92 92),Z2062,Z2062⟩,⟨(R u124 Z2985 124),Z7480,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z509,(R (R (R Z5072 u63 63) u78 78) u127 127),Z509,Z509⟩,⟨(R u30 Z1471 30),Z5962,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2243 43),Z6893,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3399,Z7803,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z829 u78 78),Z5258,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1782,(R Z6236 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R Z7190 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4585 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1124,(R Z5471 u62 62),Z1124,Z1124⟩,⟨Z1973,(R Z6468 u24 24),Z1973,Z1973⟩,⟨Z2770,(R (R Z7358 u16 16) u92 92),Z2770,Z2770⟩⟩,⟨⟨Z384,(R Z4916 u78 78),Z384,Z384⟩,⟨(R u30 Z1320 30),(R (R Z5737 u63 63) u127 127),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2093,(R Z6773 u16 16),Z2093,Z2093⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7554,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u107 Z558 107),(R Z5116 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1521 30),Z6006,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2299 45),Z6932,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,(R Z5314 u84 84),Z927,Z927⟩,⟨Z1859,(R Z6280 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R Z7255 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z277,(R (R (R Z4732 u62 62) u63 63) u127 127),Z277,Z277⟩,⟨(R u23 Z1160 23),Z5610,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1992,(R Z6548 u92 92),Z1992,Z1992⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z7399 u24 24),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z400,Z4980,Z400,Z400⟩,⟨Z1360,Z5769,Z1360,Z1360⟩,⟨Z2176,Z6803,Z2176,Z2176⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7639 u24 24),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R Z614 u92 92),(R Z5140 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u23 Z1574 23),Z6046,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2325 109),Z6968,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3560⟩⟩,⟨⟨⟨Z158,(R (R Z4184 u62 62) u78 78),Z158,Z158⟩,⟨Z992,(R Z5366 u84 84),Z992,Z992⟩,⟨Z1880,Z6352,Z1880,Z1880⟩,⟨(R u113 Z2603 113),(R Z7312 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z309,Z4828,Z309,Z309⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (R Z5652 u62 62) u63 63) u127 127),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2043,Z6644,Z2043,Z2043⟩,⟨(R u113 Z2928 113),(R Z7430 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z472,Z5014,Z472,Z472⟩,⟨Z1415,(R (R Z5827 u63 63) u127 127),Z1415,Z1415⟩,⟨(R u43 Z2225 43),(R Z6842 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3341,(R Z7673 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z5163 u62 62) u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6082,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 Z2363 109),Z7025,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z748 u16 16),(R (R Z5170 u62 62) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6096,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7058 u16 16) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z163,(R Z4248 u62 62),Z163,Z163⟩,⟨Z1003,(R Z5374 u84 84),Z1003,Z1003⟩,⟨Z1886,Z6374,Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R (R Z7320 u16 16) u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z322,(R (R Z4848 u63 63) u127 127),Z322,Z322⟩,⟨Z1276,Z5664,Z1276,Z1276⟩,⟨Z2049,Z6662,Z2049,Z2049⟩,⟨Z2956,Z7442,Z2956,Z2956⟩⟩,⟨⟨Z485,(R Z5034 u62 62),Z485,Z485⟩,⟨Z1424,(R (R Z5842 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u107 Z2230 107),Z6857,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3359,(R Z7680 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z810,(R (R Z5206 u62 62) u84 84),Z810,Z810⟩,⟨Z1768,(R Z6186 u24 24),Z1768,Z1768⟩,⟨(R u49 Z2503 49),Z7167,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4476,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u30 Z1100 30),Z5433,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1956,Z6436,Z1956,Z1956⟩,⟨(R u113 Z2718 113),(R (R Z7339 u16 16) u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z357,(R Z4896 u62 62),Z357,Z357⟩,⟨Z1307,Z5710,Z1307,Z1307⟩,⟨Z2067,(R Z6738 u92 92),Z2067,Z2067⟩,⟨Z2990,(R (R Z7502 u24 24) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z5079 u78 78) u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1505,Z5978,Z1505,Z1505⟩,⟨(R u43 Z2251 43),(R Z6918 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5270,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),(R (R Z6246 u16 16) u24 24),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),Z7198,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z261,(R (R Z4648 u63 63) u127 127),Z261,Z261⟩,⟨Z1133,(R (R Z5498 u63 63) u127 127),Z1133,Z1133⟩,⟨Z1981,(R Z6478 u24 24),Z1981,Z1981⟩,⟨(R Z2781 u120 120),(R Z7375 u16 16),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z389,(R (R Z4936 u63 63) u127 127),Z389,Z389⟩,⟨(R u30 Z1326 30),(R (R (R Z5752 u62 62) u63 63) u127 127),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2102,(R Z6781 u24 24),Z2102,Z2102⟩,⟨(R u109 Z3139 109),(R Z7572 u24 24),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z588 u16 16),(R Z5122 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1530 30),Z6014,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2314 109),Z6941,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4050 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,(R Z5347 u84 84),Z934,Z934⟩,⟨Z1866,Z6298,Z1866,Z1866⟩,⟨(R u113 Z2554 113),(R (R Z7295 u16 16) u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z292,(R Z4760 u78 78),Z292,Z292⟩,⟨(R u23 Z1165 23),Z5617,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2006,(R Z6560 u92 92),Z2006,Z2006⟩,⟨(R u56 Z2841 56),Z7408,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z405,Z4994,Z405,Z405⟩,⟨Z1381,(R Z5781 u62 62),Z1381,Z1381⟩,⟨Z2199,(R Z6818 u24 24),Z2199,Z2199⟩,⟨Z3317,(R (R Z7647 u24 24) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5147 u63 63) u78 78) u127 127),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u23 Z1583 23),(R Z6056 u24 24),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2330 45),(R Z6977 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3660,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z753,(R Z5178 u78 78),Z753,Z753⟩,⟨(R u128 Z1671 128),Z6118,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R Z2456 u64 64),(R Z7083 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z167,(R Z4276 u84 84),Z167,Z167⟩,⟨(R Z1011 u24 24),(R (R Z5388 u62 62) u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1890,(R Z6402 u24 24),Z1890,Z1890⟩,⟨(R Z2652 u60 60),(R Z7325 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z333,Z4859,Z333,Z333⟩,⟨Z1283,(R Z5670 u62 62),Z1283,Z1283⟩,⟨(R u56 Z2055 56),Z6680,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7449 u92 92),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z499,(R (R Z5050 u63 63) u127 127),Z499,Z499⟩,⟨Z1434,(R (R Z5856 u63 63) u127 127),Z1434,Z1434⟩,⟨(R u107 Z2235 107),Z6870,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3376,(R Z7695 u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z820,(R (R Z5221 u63 63) u127 127),Z820,Z820⟩,⟨Z1774,Z6204,Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R Z7177 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4549 u63 63) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1104 30),Z5438,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1964,(R Z6450 u24 24),Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R Z7345 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4908 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1311,(R (R Z5716 u63 63) u127 127),Z1311,Z1311⟩,⟨Z2077,Z6758,Z2077,Z2077⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7508 u24 24),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5086 u62 62) u78 78) u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1510,Z5986,Z1510,Z1510⟩,⟨(R u107 Z2272 107),(R Z6924 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3842,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,Z5280,Z883,Z883⟩,⟨Z1833,(R Z6264 u16 16),Z1833,Z1833⟩,⟨(R u49 Z2526 49),(R Z7232 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z268,Z4676,Z268,Z268⟩,⟨(R Z1142 u94 94),(R (R Z5597 u63 63) u127 127),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1985,(R Z6486 u24 24),Z1985,Z1985⟩,⟨Z2785,(R Z7384 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z393,(R Z4943 u84 84),Z393,Z393⟩,⟨Z1353,Z5756,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6789,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3153 u127 127),(R Z7576 u24 24),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z593,(R Z5128 u78 78),Z593,Z593⟩,⟨(R u30 Z1540 30),Z6032,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2318 109),(R Z6949 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4144 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z982,(R Z5353 u84 84),Z982,Z982⟩,⟨Z1873,(R Z6312 u92 92),Z1873,Z1873⟩,⟨(R u113 Z2558 113),(R Z7302 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4788 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R u23 Z1169 23) u24 24),(R Z5630 u62 62),(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨Z2021,Z6612,Z2021,Z2021⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7419,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z5002,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,Z5791,Z1399,Z1399⟩,⟨Z2204,(R Z6823 u24 24),Z2204,Z2204⟩,⟨Z3321,(R Z7661 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u109 Z657 109),(R Z5151 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1599,(R Z6064 u92 92),Z1599,Z1599⟩,⟨(R u45 Z2336 45),(R Z6996 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z764,(R (R (R Z5186 u63 63) u78 78) u127 127),Z764,Z764⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6132 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7112 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z4318,Z178,Z178⟩,⟨Z1077,(R Z5398 u84 84),Z1077,Z1077⟩,⟨(R u109 Z1925 109),(R Z6412 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,(R Z7329 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4867 u63 63) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1292,(R Z5685 u62 62),Z1292,Z1292⟩,⟨(R u56 Z2059 56),Z6716,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2979,Z7474,Z2979,Z2979⟩⟩,⟨⟨(R Z506 u78 78),(R Z5067 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1467 30),Z5954,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2239 107),Z6876,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3392,(R Z7756 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z825 u78 78),(R (R Z5246 u63 63) u127 127),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1779,Z6220,Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z7184 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4570,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,(R (R Z5453 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1969,(R Z6462 u24 24),Z1969,Z1969⟩,⟨(R Z2759 u62 62),(R (R Z7355 u16 16) u92 92),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z381,(R Z4913 u78 78),Z381,Z381⟩,⟨Z1317,Z5725,Z1317,Z1317⟩,⟨Z2086,(R Z6766 u16 16),Z2086,Z2086⟩,⟨(R u107 Z3045 107),(R Z7528 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z5097 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1516 u94 94),Z6000,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6928 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3848,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,(R Z5305 u62 62),Z907,Z907⟩,⟨Z1853,(R Z6274 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2530 49),(R Z7238 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z272,(R (R Z4706 u63 63) u127 127),Z272,Z272⟩,⟨(R Z1146 u94 94),(R (R Z5607 u63 63) u127 127),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1989,Z6518,Z1989,Z1989⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7392 u16 16),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z397,(R (R (R Z4951 u63 63) u84 84) u127 127),Z397,Z397⟩,⟨(R Z1357 u92 92),Z5763,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2170,Z6800,Z2170,Z2170⟩,⟨(R u128 Z3196 128),(R (R Z7633 u24 24) u92 92),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z609,(R Z5132 u78 78),Z609,Z609⟩,⟨(R (R u30 Z1545 30) u62 62),(R Z6040 u16 16),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u109 Z2322 109),Z6965,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4170 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z986 u84 84),(R (R (R Z5362 u63 63) u84 84) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1877,Z6336,Z1877,Z1877⟩,⟨(R u49 Z2579 49),(R Z7307 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u23 Z303 23),(R (R Z4797 u62 62) u84 84),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R Z5642 u63 63) u127 127),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2032,Z6630,Z2032,Z2032⟩,⟨(R u49 Z2902 49),(R Z7427 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z455,(R Z5010 u62 62),Z455,Z455⟩,⟨(R Z1410 u92 92),(R (R Z5810 u63 63) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2213 43),(R Z6829 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3328,(R Z7668 u24 24),Z3328,Z3328⟩⟩,⟨⟨(R u109 Z664 109),(R Z5157 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1619 u87 87),Z6076,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2358 109),Z7022,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z775,(R Z5198 u84 84),Z775,Z775⟩,⟨Z1749,(R Z6170 u16 16),Z1749,Z1749⟩,⟨(R u49 Z2490 49),Z7146,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4430,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1091 u87 87),(R (R Z5410 u62 62) u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1943,Z6426,Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R (R Z7335 u16 16) u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4876,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1302,(R (R Z5701 u63 63) u127 127),Z1302,Z1302⟩,⟨(R u56 Z2063 56),Z6723,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u124 Z2986 124),Z7481,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5075 u78 78) u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1474 30),(R Z5966 u16 16),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u43 Z2244 43),(R Z6901 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3412,Z7819,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5259,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,(R Z6238 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2516 113),Z7191,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4586 u63 63) u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1125,(R (R Z5472 u63 63) u127 127),Z1125,Z1125⟩,⟨Z1975,(R Z6470 u24 24),Z1975,Z1975⟩,⟨Z2777,(R (R Z7360 u16 16) u92 92),Z2777,Z2777⟩⟩,⟨⟨Z385,(R (R Z4919 u62 62) u78 78),Z385,Z385⟩,⟨Z1321,(R Z5741 u62 62),Z1321,Z1321⟩,⟨(R Z2096 u120 120),(R Z6774 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7558,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z565,(R Z5117 u78 78),Z565,Z565⟩,⟨(R u30 Z1522 30),Z6007,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2301 45),Z6933,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z930 u84 84),(R Z5319 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1860,(R Z6282 u16 16),Z1860,Z1860⟩,⟨(R u113 Z2550 113),Z7280,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z283,(R (R Z4750 u63 63) u127 127),Z283,Z283⟩,⟨(R u23 Z1161 23),Z5611,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1993,(R Z6550 u92 92),Z1993,Z1993⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7401 u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z401,Z4981,Z401,Z401⟩,⟨Z1361,(R (R Z5773 u63 63) u127 127),Z1361,Z1361⟩,⟨Z2177,(R Z6806 u24 24),Z2177,Z2177⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7640 u24 24),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R Z615 u92 92),(R Z5141 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1575,Z6048,Z1575,Z1575⟩,⟨(R u109 Z2326 109),(R (R Z6972 u24 24) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3572⟩⟩,⟨⟨⟨Z159,(R (R (R Z4186 u63 63) u78 78) u127 127),Z159,Z159⟩,⟨Z993,(R Z5367 u84 84),Z993,Z993⟩,⟨Z1882,(R Z6354 u24 24),Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R Z7314 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4836 u62 62),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z5653,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2044,Z6646,Z2044,Z2044⟩,⟨(R u113 Z2934 113),(R Z7431 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z475,Z5015,Z475,Z475⟩,⟨Z1416,(R Z5830 u62 62),Z1416,Z1416⟩,⟨(R u107 Z2226 107),(R Z6843 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3351,(R Z7674 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5164 u63 63) u78 78) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6084,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R Z2381 u78 78),Z7027,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z749 u16 16),(R (R (R Z5171 u63 63) u78 78) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1659,(R Z6108 u16 16),Z1659,Z1659⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7062 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z164,(R (R Z4252 u63 63) u127 127),Z164,Z164⟩,⟨Z1004,(R Z5376 u84 84),Z1004,Z1004⟩,⟨Z1887,Z6384,Z1887,Z1887⟩,⟨Z2626,(R Z7321 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z328,Z4849,Z328,Z328⟩,⟨Z1278,Z5665,Z1278,Z1278⟩,⟨Z2051,Z6666,Z2051,Z2051⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7445 u92 92),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z488,(R (R Z5035 u63 63) u127 127),Z488,Z488⟩,⟨Z1425,(R Z5845 u62 62),Z1425,Z1425⟩,⟨(R u107 Z2232 107),Z6863,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3372,(R Z7682 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R (R (R Z5207 u63 63) u84 84) u127 127),Z811,Z811⟩,⟨Z1770,(R Z6188 u24 24),Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R Z7173 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,(R (R Z4510 u63 63) u127 127),Z194,Z194⟩,⟨Z1101,Z5434,Z1101,Z1101⟩,⟨Z1959,Z6438,Z1959,Z1959⟩,⟨(R u113 Z2719 113),(R (R Z7340 u16 16) u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,(R (R Z4897 u63 63) u127 127),Z360,Z360⟩,⟨(R u30 Z1308 30),Z5711,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u56 Z2068 56),Z6740,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2991,(R Z7504 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z5080 u78 78) u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1506,Z5980,Z1506,Z1506⟩,⟨(R u107 Z2269 107),(R Z6919 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5271,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),(R (R Z6248 u16 16) u24 24),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,Z7200,Z2522,Z2522⟩⟩,⟨⟨Z262,(R (R Z4669 u63 63) u127 127),Z262,Z262⟩,⟨Z1134,(R (R Z5502 u63 63) u127 127),Z1134,Z1134⟩,⟨Z1982,(R Z6480 u24 24),Z1982,Z1982⟩,⟨(R Z2782 u120 120),(R Z7377 u16 16),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z390,(R Z4940 u84 84),Z390,Z390⟩,⟨Z1341,Z5753,Z1341,Z1341⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6783 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3141 109),(R Z7573 u24 24),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5125 u62 62) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1531 30),Z6016,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2315 109),Z6942,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4120 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R (R Z5350 u62 62) u84 84),Z936,Z936⟩,⟨Z1867,Z6300,Z1867,Z1867⟩,⟨(R u113 Z2555 113),(R Z7296 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4767 u63 63) u78 78) u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1166 23),(R Z5623 u62 62),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2017,(R Z6562 u92 92),Z2017,Z2017⟩,⟨(R u56 Z2843 56),(R Z7411 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z406,Z4997,Z406,Z406⟩,⟨Z1385,(R (R Z5782 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2201,(R (R Z6819 u24 24) u92 92),Z2201,Z2201⟩,⟨Z3318,(R (R Z7648 u24 24) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u45 Z625 45),(R Z5148 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1584,Z6058,Z1584,Z1584⟩,⟨(R u45 Z2331 45),(R Z6978 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z755,(R (R Z5181 u62 62) u78 78),Z755,Z755⟩,⟨(R (R Z1672 u92 92) u94 94),Z6120,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R Z2457 u16 16),(R Z7095 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z172,(R (R Z4308 u62 62) u84 84),Z172,Z172⟩,⟨Z1042,(R Z5392 u84 84),Z1042,Z1042⟩,⟨(R u45 Z1892 45),(R Z6404 u24 24),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),(R Z7326 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z335,Z4860,Z335,Z335⟩,⟨Z1284,(R (R Z5671 u63 63) u127 127),Z1284,Z1284⟩,⟨Z2056,Z6694,Z2056,Z2056⟩,⟨(R u124 Z2973 124),(R Z7450 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z500,(R (R (R Z5056 u62 62) u63 63) u127 127),Z500,Z500⟩,⟨(R Z1435 u60 60),(R (R (R Z5862 u62 62) u63 63) u127 127),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2236 107),Z6871,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3378,(R Z7746 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z821,Z5236,Z821,Z821⟩,⟨Z1775,Z6206,Z1775,Z1775⟩,⟨(R u113 Z2509 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4550 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1105,(R Z5441 u62 62),Z1105,Z1105⟩,⟨Z1965,(R Z6452 u24 24),Z1965,Z1965⟩,⟨Z2731,(R Z7349 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4909 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u30 Z1312 30),Z5717,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2079,Z6759,Z2079,Z2079⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7509 u24 24),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R (R Z5087 u63 63) u78 78) u84 84) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1513 u94 94),Z5988,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2273 107),(R Z6925 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3843,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z904,(R (R Z5284 u63 63) u127 127),Z904,Z904⟩,⟨Z1837,(R Z6266 u16 16),Z1837,Z1837⟩,⟨(R u49 Z2527 49),(R Z7233 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z269,(R (R Z4690 u63 63) u127 127),Z269,Z269⟩,⟨(R Z1143 u94 94),Z5598,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1986,(R Z6494 u92 92),Z1986,Z1986⟩,⟨(R Z2786 u120 120),(R Z7385 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z394,(R Z4946 u84 84),Z394,Z394⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5759 u62 62),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6790,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z3185 128),(R Z7593 u92 92),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z596,(R Z5129 u78 78),Z596,Z596⟩,⟨(R (R u30 Z1541 30) u62 62),Z6034,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u109 Z2319 109),Z6954,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4146 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5355 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1874,Z6320,Z1874,Z1874⟩,⟨Z2574,(R Z7303 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R Z298 u78 78),(R Z4791 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R Z5631 u63 63) u127 127),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2026,Z6614,Z2026,Z2026⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7420,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z5003,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1407 u92 92),(R (R Z5795 u63 63) u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2205,(R Z6824 u24 24),Z2205,Z2205⟩,⟨Z3322,(R Z7663 u24 24),Z3322,Z3322⟩⟩,⟨⟨(R u109 Z659 109),(R Z5152 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1601,Z6070,Z1601,Z1601⟩,⟨(R u45 Z2338 45),(R Z6997 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z772,(R (R (R (R Z5192 u62 62) u63 63) u78 78) u127 127),Z772,Z772⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6140,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 Z2477 128),(R Z7113 u24 24),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z180,Z4320,Z180,Z180⟩,⟨Z1078,(R (R Z5401 u62 62) u84 84),Z1078,Z1078⟩,⟨(R u109 Z1930 109),Z6418,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R Z7330 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z348,Z4868,Z348,Z348⟩,⟨Z1293,(R (R Z5686 u63 63) u127 127),Z1293,Z1293⟩,⟨Z2060,Z6718,Z2060,Z2060⟩,⟨(R u124 Z2983 124),Z7475,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z507 u78 78),(R Z5068 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1468 30),Z5956,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2240 107),(R Z6885 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3394,(R Z7760 u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z826 u78 78),Z5248,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1780,Z6226,Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z7186 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4582 u62 62),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1115 30),Z5459,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1970,(R Z6464 u24 24),Z1970,Z1970⟩,⟨Z2768,(R (R Z7356 u16 16) u92 92),Z2768,Z2768⟩⟩,⟨⟨Z382,(R Z4914 u78 78),Z382,Z382⟩,⟨(R u30 Z1318 30),(R Z5730 u62 62),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2088,(R (R Z6767 u16 16) u24 24),Z2088,Z2088⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7552,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1517 u94 94),Z6002,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2277 107),(R Z6929 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3488⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,⟨Z908,(R (R Z5306 u63 63) u127 127),Z908,Z908⟩,⟨Z1856,(R Z6276 u16 16),Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z7246,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z273,(R (R Z4708 u63 63) u127 127),Z273,Z273⟩,⟨(R Z1147 u94 94),Z5608,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1990,(R Z6540 u92 92),Z1990,Z1990⟩,⟨(R u56 (R u23 Z2797 23) 56),(R Z7393 u16 16),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z398,Z4953,Z398,Z398⟩,⟨(R Z1358 u94 94),(R Z5766 u62 62),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2173,Z6801,Z2173,Z2173⟩,⟨(R u128 Z3198 128),(R Z7637 u24 24),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z612 u92 92),(R (R (R Z5137 u63 63) u78 78) u127 127),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1572,Z6042,Z1572,Z1572⟩,⟨(R u109 Z2323 109),Z6966,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3557⟩⟩,⟨⟨⟨Z139,(R Z4172 u78 78),Z139,Z139⟩,⟨(R Z988 u87 87),(R Z5363 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1878,Z6340,Z1878,Z1878⟩,⟨(R u49 Z2588 49),(R (R Z7308 u16 16) u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u23 Z306 23),(R (R (R Z4798 u63 63) u84 84) u127 127),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z5645 u62 62),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2035,Z6638,Z2035,Z2035⟩,⟨(R u49 Z2911 49),(R Z7428 u24 24),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z459,(R (R Z5011 u63 63) u127 127),Z459,Z459⟩,⟨(R Z1411 u92 92),(R (R (R Z5816 u62 62) u63 63) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2214 43),Z6833,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3337,(R Z7669 u24 24),Z3337,Z3337⟩⟩,⟨⟨(R Z665 u78 78),(R Z5158 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6078,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2360 109),Z7023,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,(R Z5199 u84 84),Z776,Z776⟩,⟨Z1754,Z6174,Z1754,Z1754⟩,⟨(R u49 Z2491 49),Z7158,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4465 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1093,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1093,Z1093⟩,⟨Z1949,Z6430,Z1949,Z1949⟩,⟨(R u113 Z2712 113),(R (R Z7336 u16 16) u24 24),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4878,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1304,(R (R (R Z5707 u62 62) u63 63) u127 127),Z1304,Z1304⟩,⟨Z2064,Z6725,Z2064,Z2064⟩,⟨(R u124 Z2987 124),Z7483,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z5076 u78 78) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1475 30),(R Z5968 u16 16),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2246 43),(R Z6905 u24 24),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3415,Z7833,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5263,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6240 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z7192 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4587 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,(R (R Z5480 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1976,(R Z6472 u24 24),Z1976,Z1976⟩,⟨Z2778,(R Z7371 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z386,(R (R (R Z4920 u63 63) u78 78) u127 127),Z386,Z386⟩,⟨Z1322,(R (R Z5742 u63 63) u127 127),Z1322,Z1322⟩,⟨(R Z2099 u120 120),(R Z6775 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7568 u24 24) u92 92),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z579,(R Z5118 u78 78),Z579,Z579⟩,⟨(R u30 Z1524 30),Z6008,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2310 45),(R Z6934 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z931 u84 84),(R (R (R Z5326 u63 63) u84 84) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1862,(R Z6284 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z7285,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z285,(R Z4755 u78 78),Z285,Z285⟩,⟨(R u23 Z1162 23),Z5612,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1994,(R Z6552 u92 92),Z1994,Z1994⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z7405,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z402,(R (R Z4990 u63 63) u127 127),Z402,Z402⟩,⟨Z1362,Z5774,Z1362,Z1362⟩,⟨Z2178,(R Z6808 u92 92),Z2178,Z2178⟩,⟨(R u128 Z3306 128),(R (R Z7644 u24 24) u92 92),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z616 u92 92),(R Z5142 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u23 Z1577 23),Z6050,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2327 109),(R Z6974 u24 24),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3575⟩⟩,⟨⟨⟨Z160,(R (R (R Z4188 u63 63) u78 78) u127 127),Z160,Z160⟩,⟨Z997,(R Z5368 u84 84),Z997,Z997⟩,⟨Z1883,(R Z6356 u24 24),Z1883,Z1883⟩,⟨(R u113 Z2605 113),(R Z7315 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z4837 u63 63) u127 127),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5655,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2046,Z6654,Z2046,Z2046⟩,⟨(R u113 Z2937 113),(R Z7432 u24 24),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z478,(R Z5019 u62 62),Z478,Z478⟩,⟨Z1418,(R (R Z5831 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u107 Z2227 107),(R Z6844 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3352,(R Z7675 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z724,(R Z5165 u78 78),Z724,Z724⟩,⟨(R (R Z1624 u87 87) u127 127),Z6086,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7031,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3653,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z751,(R Z5173 u78 78),Z751,Z751⟩,⟨(R u128 Z1660 128),Z6112,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7063 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z165,(R Z4264 u84 84),Z165,Z165⟩,⟨Z1005,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1005,Z1005⟩,⟨Z1888,Z6386,Z1888,Z1888⟩,⟨Z2628,(R (R Z7322 u16 16) u92 92),Z2628,Z2628⟩⟩,⟨⟨Z330,(R Z4857 u62 62),Z330,Z330⟩,⟨Z1279,Z5666,Z1279,Z1279⟩,⟨(R u56 Z2052 56),Z6674,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2970 u60 60),(R Z7447 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z489,(R (R Z5041 u63 63) u127 127),Z489,Z489⟩,⟨Z1427,(R (R Z5846 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u107 Z2233 107),Z6865,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3373,(R Z7683 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z812,Z5209,Z812,Z812⟩,⟨Z1771,Z6190,Z1771,Z1771⟩,⟨(R u113 Z2506 113),(R Z7175 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4512 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1102,Z5435,Z1102,Z1102⟩,⟨Z1962,Z6440,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R (R Z7341 u16 16) u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,(R (R (R Z4903 u62 62) u63 63) u127 127),Z366,Z366⟩,⟨Z1309,Z5712,Z1309,Z1309⟩,⟨(R u56 Z2069 56),Z6742,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2992,(R Z7506 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z5081 u78 78) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1507,(R Z5982 u24 24),Z1507,Z1507⟩,⟨(R u107 Z2270 107),(R (R Z6920 u16 16) u24 24),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5272,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z6254 u16 16) u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2524 49),(R Z7215 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z263,(R (R Z4670 u63 63) u127 127),Z263,Z263⟩,⟨Z1137,(R (R (R Z5508 u62 62) u63 63) u127 127),Z1137,Z1137⟩,⟨Z1983,(R Z6482 u24 24),Z1983,Z1983⟩,⟨(R Z2783 u120 120),(R Z7379 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z391,(R Z4941 u84 84),Z391,Z391⟩,⟨Z1342,Z5754,Z1342,Z1342⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6787,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3150 109),(R Z7574 u24 24),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5126 u63 63) u78 78) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1533 30),Z6020,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u109 Z2316 109),Z6943,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4142 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z941 23),(R (R (R Z5351 u63 63) u84 84) u127 127),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1869,(R Z6302 u24 24),Z1869,Z1869⟩,⟨(R u113 Z2556 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4768 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1167 23),(R (R Z5624 u63 63) u127 127),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2018,(R Z6564 u92 92),Z2018,Z2018⟩,⟨(R u56 Z2846 56),(R Z7413 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5000 u62 62),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R (R (R Z5788 u62 62) u63 63) u127 127),Z1397,Z1397⟩,⟨Z2202,(R Z6821 u24 24),Z2202,Z2202⟩,⟨Z3319,(R (R Z7649 u24 24) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u45 Z628 45),(R Z5149 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u23 Z1586 23),Z6060,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2333 45),(R Z6979 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,(R (R (R Z5182 u63 63) u78 78) u127 127),Z758,Z758⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6122 u24 24),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7108 u24 24) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z174,(R (R (R Z4310 u63 63) u84 84) u127 127),Z174,Z174⟩,⟨Z1067,(R (R Z5395 u62 62) u84 84),Z1067,Z1067⟩,⟨(R u109 Z1918 109),Z6406,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2668 124),(R Z7327 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z341,Z4863,Z341,Z341⟩,⟨Z1286,(R Z5678 u62 62),Z1286,Z1286⟩,⟨(R u56 Z2057 56),Z6696,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u124 Z2976 124),(R Z7451 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z501,(R Z5065 u78 78),Z501,Z501⟩,⟨(R Z1439 u60 60),(R (R (R Z5868 u62 62) u63 63) u127 127),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2237 107),Z6872,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3380,(R Z7754 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z823,Z5242,Z823,Z823⟩,⟨Z1777,Z6210,Z1777,Z1777⟩,⟨(R u113 Z2510 113),(R Z7180 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4551 u63 63) u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1112 30),(R (R Z5442 u63 63) u127 127),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1966,(R (R Z6454 u24 24) u92 92),Z1966,Z1966⟩,⟨Z2734,(R Z7351 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4910 u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u30 Z1313 30),(R Z5723 u62 62),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2082,(R Z6764 u16 16),Z2082,Z2082⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7526 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u107 Z548 107),(R Z5092 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1514 u94 94),(R Z5990 u92 92),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6926 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3845,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z905,(R (R Z5297 u63 63) u127 127),Z905,Z905⟩,⟨Z1849,(R Z6270 u16 16),Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R Z7234 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,(R (R Z4692 u63 63) u127 127),Z270,Z270⟩,⟨Z1144,Z5603,Z1144,Z1144⟩,⟨Z1987,Z6506,Z1987,Z1987⟩,⟨Z2787,(R Z7388 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z395,(R Z4947 u84 84),Z395,Z395⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5760 u63 63) u127 127),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2155,(R Z6794 u24 24),Z2155,Z2155⟩,⟨(R u128 Z3186 128),Z7612,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z602,(R Z5130 u78 78),Z602,Z602⟩,⟨(R (R u30 Z1542 30) u62 62),Z6036,(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u109 Z2320 109),(R Z6959 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4166 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5358 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1875,Z6328,Z1875,Z1875⟩,⟨Z2575,(R Z7304 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R Z299 u78 78),(R Z4792 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u23 Z1173 23) u24 24),Z5632,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2028,Z6620,Z2028,Z2028⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7424 u24 24) u92 92),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z5004,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1408 u92 92),Z5797,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2206,(R Z6825 u24 24),Z2206,Z2206⟩,⟨Z3324,(R Z7664 u24 24),Z3324,Z3324⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z5155 u62 62) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1604,Z6072,Z1604,Z1604⟩,⟨(R u109 Z2356 109),Z7010,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z773,(R Z5195 u84 84),Z773,Z773⟩,⟨Z1731,Z6152,Z1731,Z1731⟩,⟨(R u128 Z2481 128),(R Z7114 u24 24),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z182,Z4350,Z182,Z182⟩,⟨(R Z1089 u87 87),(R (R (R Z5402 u63 63) u84 84) u127 127),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1931 109),Z6420,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),(R (R Z7332 u16 16) u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z349 u87 87),Z4871,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1296,(R (R Z5692 u63 63) u127 127),Z1296,Z1296⟩,⟨(R u56 Z2061 56),(R Z6719 u24 24),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u124 Z2984 124),Z7479,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z5071 u62 62) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1470 30),Z5960,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2241 107),(R Z6889 u24 24),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3395,(R Z7763 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z827 u78 78),(R (R Z5257 u63 63) u127 127),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1781,(R Z6234 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2514 113),Z7189,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4584 u62 62),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1122,(R (R Z5463 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1972,(R Z6466 u24 24),Z1972,Z1972⟩,⟨Z2769,(R (R Z7357 u16 16) u92 92),Z2769,Z2769⟩⟩,⟨⟨Z383,(R Z4915 u78 78),Z383,Z383⟩,⟨(R u30 Z1319 30),(R (R Z5731 u63 63) u127 127),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2090,(R (R Z6769 u16 16) u92 92),Z2090,Z2090⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7553,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u107 Z557 107),(R Z5115 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1520 30),Z6005,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6930 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z926,(R (R (R Z5312 u62 62) u63 63) u127 127),Z926,Z926⟩,⟨Z1858,(R Z6278 u16 16),Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R Z7251 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z276,(R (R (R Z4730 u62 62) u63 63) u127 127),Z276,Z276⟩,⟨(R u23 Z1159 23),Z5609,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1991,(R Z6542 u92 92),Z1991,Z1991⟩,⟨(R (R Z2834 u120 120) u127 127),Z7398,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z399,(R (R Z4965 u63 63) u127 127),Z399,Z399⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5767 u63 63) u127 127),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2175,Z6802,Z2175,Z2175⟩,⟨(R Z3209 u94 94),(R Z7638 u24 24),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z613,(R Z5138 u78 78),Z613,Z613⟩,⟨Z1573,Z6044,Z1573,Z1573⟩,⟨(R u109 Z2324 109),Z6967,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3559⟩⟩,⟨⟨⟨Z141,(R (R Z4182 u62 62) u78 78),Z141,Z141⟩,⟨Z991,(R Z5365 u84 84),Z991,Z991⟩,⟨Z1879,Z6350,Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4812 u63 63) u127 127),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R Z5646 u63 63) u127 127),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2038,Z6640,Z2038,Z2038⟩,⟨(R u113 Z2924 113),(R Z7429 u24 24),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z471,Z5013,Z471,Z471⟩,⟨Z1414,Z5818,Z1414,Z1414⟩,⟨(R u43 Z2223 43),(R Z6841 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3339,(R Z7670 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R u30 Z677 30),(R Z5160 u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R Z1621 u127 127),Z6080,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 Z2361 109),Z7024,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,(R Z5201 u84 84),Z808,Z808⟩,⟨Z1755,Z6178,Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z7163,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4466 u63 63) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1094 u87 87),(R (R (R (R Z5417 u62 62) u63 63) u84 84) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1953,Z6432,Z1953,Z1953⟩,⟨(R u113 Z2713 113),(R (R Z7337 u16 16) u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,Z4884,Z353,Z353⟩,⟨Z1305,Z5708,Z1305,Z1305⟩,⟨(R u56 Z2065 56),Z6727,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u124 Z2988 124),(R Z7489 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z512,(R (R Z5077 u78 78) u84 84),Z512,Z512⟩,⟨Z1503,Z5970,Z1503,Z1503⟩,⟨(R u43 Z2247 43),Z6911,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3417,Z7834,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5267 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6242 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),Z7196,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,(R (R Z4588 u63 63) u127 127),Z244,Z244⟩,⟨Z1128,(R (R Z5487 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1979,(R Z6474 u24 24),Z1979,Z1979⟩,⟨Z2779,(R Z7373 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z387,Z4926,Z387,Z387⟩,⟨(R u30 Z1324 30),(R Z5745 u62 62),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R Z2100 u120 120),Z6779,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7570 u24 24),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z5119 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1525 30),Z6010,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2312 45),(R Z6936 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z932 u84 84),(R Z5341 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1863,(R Z6286 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z7293 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z286,(R Z4757 u78 78),Z286,Z286⟩,⟨(R u23 Z1163 23),(R Z5615 u62 62),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1995,(R Z6554 u92 92),Z1995,Z1995⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z7406,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z403,Z4992,Z403,Z403⟩,⟨Z1364,(R Z5777 u62 62),Z1364,Z1364⟩,⟨Z2195,Z6811,Z2195,Z2195⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7645 u24 24) u92 92),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R Z617 u92 92),(R Z5143 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1578,Z6052,Z1578,Z1578⟩,⟨(R u109 Z2328 109),(R Z6975 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3582⟩⟩,⟨⟨⟨Z161,Z4232,Z161,Z161⟩,⟨Z998,(R (R Z5371 u62 62) u84 84),Z998,Z998⟩,⟨Z1884,(R Z6364 u92 92),Z1884,Z1884⟩,⟨(R u113 Z2613 113),(R Z7316 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u23 Z317 23),Z4839,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1254,(R Z5661 u62 62),Z1254,Z1254⟩,⟨Z2047,Z6656,Z2047,Z2047⟩,⟨Z2942,(R Z7434 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z480,(R (R Z5020 u63 63) u127 127),Z480,Z480⟩,⟨Z1419,(R (R (R Z5837 u62 62) u63 63) u127 127),Z1419,Z1419⟩,⟨(R u107 Z2228 107),(R Z6845 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3353,(R Z7678 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R Z746 u16 16),(R Z5166 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1625,Z6092,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7055 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30899 ok30899)
