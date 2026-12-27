import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s32584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752982736926) (lf 57349) (lf 57349)) (node (lf 3288719401) (lf 864783491727212584) (lf 3288719401) (lf 3288719401)) (node (lf 53331750395977) (lf 9371846814931498893376) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 7674638246268285353998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1417355) (lf 878307492936286266) (lf 1417355) (lf 1417355)) (node (lf 9076653869361651925158) (lf 7822239236948668891180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 954876379022393422) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 8560081973902582349860) (lf 8389615675) (lf 8389615675))) (node (node (lf 12819095695) (lf 116556554731587) (lf 12819095695) (lf 12819095695)) (node (lf 1144019871287656606) (lf 1144016568389681198) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990851) (lf 1004399485335765034) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 8707718980185845383210) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160329) (lf 7527109338470707314718) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 8855355989767643299894) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 6272640657369000624136) (lf 15906726059) (lf 15906726059)) (node (lf 3359063) (lf 1062953972912341052) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 1144021518340046878) (lf 1597587) (lf 1597587)) (node (lf 132504104607913) (lf 8264979106917989695528) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353743) (lf 954868682172563520) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177905) (lf 8707800029585975410702) (lf 16175177905) (lf 16175177905))) (node (node (lf 86871016292486) (lf 1144021520219095098) (lf 86871016292486) (lf 86871016292486)) (node (lf 138001528610995) (lf 7822284272944942678060) (lf 138001528610995) (lf 138001528610995)) (node (lf 761883) (lf 1080980467123880020) (lf 761883) (lf 761883)) (node (lf 14093884496544902398014) (lf 1071946878650122276) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125905692598437) (lf 6346436652957855711262) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 927853678659469358) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1098994319367241776) (lf 15638241445) (lf 15638241445)) (node (lf 3326257) (lf 1071957878195994672) (lf 3326257) (lf 3326257))) (node (node (lf 8633913990596238000266) (lf 9371810767442782191646) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772262603) (lf 9372026953419035902006) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429613) (lf 7010555456314998652936) (lf 68726792429613) (lf 68726792429613)) (node (lf 3309923) (lf 1099008059235991612) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2617319431) (lf 1008913530458210348) (lf 2617319431) (lf 2617319431)) (node (lf 4094058533) (lf 9371846801737359360040) (lf 4094058533) (lf 4094058533)) (node (lf 102762974726248130400632900) (lf 9371864833728054919240) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131109) (lf 97860561813524) (lf 8121131109) (lf 8121131109))) (node (node (lf 115460667523219) (lf 1144019866924638272) (lf 115460667523219) (lf 115460667523219)) (node (lf 8389107757) (lf 927836089292013612) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 1004399483054063624) (lf 6241820749) (lf 6241820749)) (node (lf 17047617728) (lf 792724797909237798) (lf 17047617728) (lf 17047617728))) (node (node (lf 8486322021408760414342) (lf 7527046288075924013086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 1080987063388209198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 130856044576828) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 8781587024572645507120) (lf 3506497) (lf 3506497))) (node (node (lf 130304007577771) (lf 927828392979054622) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906513101) (lf 900822188377571386) (lf 15906513101) (lf 15906513101)) (node (lf 69826572574799) (lf 855758700152324104) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375473) (lf 9003083079038570184784) (lf 3375473) (lf 3375473)))) (node (node (node (lf 598025) (lf 10939760686) (lf 598025) (lf 598025)) (node (lf 105015777091763) (lf 92367299215400) (lf 105015777091763) (lf 105015777091763)) (node (lf 581655) (lf 927853681478058060) (lf 581655) (lf 581655)) (node (lf 8523800631) (lf 6494001601647080685604) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972860937) (lf 112158239719459) (lf 5972860937) (lf 5972860937)) (node (lf 69823216705583) (lf 864791188308672558) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843417) (lf 129756532932628) (lf 1843417) (lf 1843417)) (node (lf 3440913) (lf 7674638261661448142890) (lf 3440913) (lf 3440913))) (node (node (lf 92919941079177) (lf 86869472034846) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 7379562420672666271798) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 828740405888663560) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440973) (lf 130854232637500) (lf 3440973) (lf 3440973))) (node (node (lf 61027123601455) (lf 1144001175227432990) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532684431) (lf 8855446063959214129210) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452495) (lf 8707908112678497615880) (lf 140203773452495) (lf 140203773452495)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 878304192522305566) (lf 1106053) (lf 1106053)) (node (lf 3288703017) (lf 92367030173736) (lf 3288703017) (lf 3288703017)) (node (lf 6510223437) (lf 8855355995265201438784) (lf 6510223437) (lf 6510223437)) (node (lf 13577312604388730732592) (lf 936849887092932622) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1679533) (lf 918841538850160698) (lf 1679533) (lf 1679533)) (node (lf 106115288719529) (lf 9371765739143089799212) (lf 106115288719529) (lf 106115288719529)) (node (lf 729173) (lf 1008919574550937678) (lf 729173) (lf 729173)) (node (lf 17114816699) (lf 801730897652367396) (lf 17114816699) (lf 17114816699))) (node (node (lf 1843393) (lf 1080987068958376032) (lf 1843393) (lf 1843393)) (node (lf 175926223028284) (lf 954868679756480558) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315726437) (lf 122606955495466) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 8560226092389193351210) (lf 3162407) (lf 3162407))) (node (node (lf 8560118005452542083208) (lf 8855274911780210950174) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035209) (lf 927841587118587958) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846250155) (lf 7010510420318724866056) (lf 16846250155) (lf 16846250155)) (node (lf 3539291) (lf 1044942872669356092) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 864783498371137576) (lf 4630585349) (lf 4630585349)) (node (lf 1080969475564863656) (lf 7379562412976084877352) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132506252353737) (lf 1008911877701107776) (lf 132506252353737) (lf 132506252353737)) (node (lf 8892402629997261095088) (lf 101166075904020) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 113260302033030) (lf 927847087293972544) (lf 113260302033030) (lf 113260302033030)) (node (lf 137451705688242) (lf 864785694777147436) (lf 137451705688242) (lf 137451705688242)) (node (lf 614427) (lf 1080987063925211232) (lf 614427) (lf 614427)) (node (lf 17114816759) (lf 7674728330355460833316) (lf 17114816759) (lf 17114816759))) (node (node (lf 1026913085091496068) (lf 7084306415907579953182) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681079912863791333380) (lf 112158508154926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 116012436881488) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 936845484885508144) (lf 3424567) (lf 3424567))) (node (node (lf 33538393350187) (lf 8855337962174994251806) (lf 33538393350187) (lf 33538393350187)) (node (lf 1679437) (lf 7527136375461634375738) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 8707655911099364409352) (lf 132507057873069) (lf 132507057873069)) (node (lf 3228009) (lf 8560226103384309628990) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11208302727) (lf 107214597963822) (lf 11208302727) (lf 11208302727)) (node (lf 7852154917) (lf 918826691282436136) (lf 7852154917) (lf 7852154917)) (node (lf 1098997070630109380) (lf 954873080487510088) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 134706416615636) (lf 114361557975060) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5704425477) (lf 1008916280780783688) (lf 5704425477) (lf 5704425477)) (node (lf 35738356244511) (lf 954857687056285740) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 122604673794056) (lf 778319) (lf 778319)) (node (lf 16107962560) (lf 855775192826740774) (lf 16107962560) (lf 16107962560))) (node (node (lf 22542605918217) (lf 774706005379743774) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 131949449314350) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 1098994320306765886) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 8781713125362212110384) (lf 3195205) (lf 3195205))) (node (node (lf 11879686309) (lf 954849990474891294) (lf 11879686309) (lf 11879686309)) (node (lf 61028331806735) (lf 8855355991966666555450) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438094895) (lf 1062924286098374664) (lf 69826438094895) (lf 69826438094895)) (lf 3482023))) (node (node (node (lf 92368171745412) (lf 900819985864507427) (lf 92368171745412) (lf 92368171745412)) (node (lf 105015777091751) (lf 864785690750468140) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827033) (lf 954875279242330188) (lf 1827033) (lf 1827033)) (node (lf 17114783927) (lf 6494019616045590200356) (lf 17114783927) (lf 17114783927))) (node (node (lf 153937533648904) (lf 1144026466477916236) (lf 153937533648904) (lf 153937533648904)) (node (lf 69823216672799) (lf 1080963973643681838) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892581) (lf 1004399484933111844) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 9002803834970951778346) (lf 3375385) (lf 3375385))) (node (node (lf 128104984289447) (lf 7084369466302363254814) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877828) (lf 8265006136212335362102) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 101164196724744) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408207) (lf 1098982775032021054) (lf 3408207) (lf 3408207))) (node (node (lf 61026049810471) (lf 7084324435803647606824) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125265038) (lf 1080966173204283450) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788374734) (lf 6272631653468280750094) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 927848736225869854) (lf 1597573) (lf 1597573)) (node (lf 4362477609) (lf 7527091329569755938856) (lf 4362477609) (lf 4362477609)) (node (lf 7583965257) (lf 7822347334334842257472) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074449) (lf 936826793187835918) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080497671) (lf 1008913531397734458) (lf 2080497671) (lf 2080497671)) (node (lf 105565532897448) (lf 7822257251347178405932) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901705) (lf 113258020143182) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366077) (lf 1044936279626416164) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 352291) (lf 123158389555296) (lf 352291) (lf 352291)) (node (lf 12953575601) (lf 105561438289966) (lf 12953575601) (lf 12953575601)) (node (lf 7852630117) (lf 122607358148656) (lf 7852630117) (lf 7852630117)) (node (lf 3424553) (lf 9003074050948594499626) (lf 3424553) (lf 3424553))) (node (node (lf 32438747504683) (lf 7379562407478526738462) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560226109437932765320) (lf 954863184882860086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930667) (lf 765686707470549000) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440993) (lf 1044949469739221052) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122437) (lf 94561087356963) (lf 1122437) (lf 1122437)) (node (lf 133603213631667) (lf 8265006128515753967656) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080987069898653896) (lf 1080969472007602240) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16577880243) (lf 1098968476816801812) (lf 16577880243) (lf 16577880243))) (node (node (lf 5436219401) (lf 1008913531800387648) (lf 5436219401) (lf 5436219401)) (node (lf 35738222026797) (lf 900814491527741484) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056415) (lf 1144037459111116896) (lf 2056415) (lf 2056415)) (node (lf 17114783935) (lf 9002947946860493013028) (lf 17114783935) (lf 17114783935))) (node (node (lf 88859811120685952419553314) (lf 756691606870229022) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125907840344261) (lf 113257751363630) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 116011227922492) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 1098975073886765104) (lf 3440955) (lf 3440955))) (node (node (lf 59927477723179) (lf 7600977379558972555294) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249124497688531386436) (lf 8855301948771138011194) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130307497500845) (lf 101164197052424) (lf 130307497500845) (lf 130307497500845)) (node (lf 3195245) (lf 9002947964452679057476) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13355835527) (lf 112163272884270) (lf 13355835527) (lf 13355835527)) (node (lf 7852236821) (lf 8265096200508301541416) (lf 7852236821) (lf 7852236821)) (node (lf 729159) (lf 9371954905720602493000) (lf 729159) (lf 729159)) (node (lf 16443539668) (lf 127550328635412) (lf 16443539668) (lf 16443539668))) (node (node (lf 450583) (lf 109964249989192) (lf 450583) (lf 450583)) (node (lf 69823350956087) (lf 1008900882584829996) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 116008006352910) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 1062940778772791334) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241161) (lf 837756396002197534) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 139646433460270) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 1062977069569114216) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293511) (lf 1062950679075455026) (lf 3293511) (lf 3293511))) (node (node (lf 26941189349415) (lf 1008893186003435550) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 8855364999165921312826) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110621361578709332567638062) (lf 7674701293364533772296) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3375481))) (node (node (node (lf 109962438189188) (lf 954870335600754742) (lf 109962438189188) (lf 109962438189188)) (node (lf 135802102669479) (lf 1008900880973807660) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 1008918474770874444) (lf 1728711) (lf 1728711)) (node (lf 1693419988264583272) (lf 7674611236765148987428) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3959676955) (lf 113262784872526) (lf 3959676955) (lf 3959676955)) (node (lf 140200686117051) (lf 900822184887795758) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876131) (lf 1044951123033391140) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 1098979475557613610) (lf 3490073) (lf 3490073))) (node (node (lf 97318121808009) (lf 7822239229252087496734) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614661) (lf 9371810780636921724982) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110232232) (lf 6272631650169745866760) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3539279) (lf 1071971072872398928) (lf 3539279) (lf 3539279))) (node (node (lf 34637770711055) (lf 7822194198753371848744) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 1144016568390221882) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 8707601871202370748430) (lf 62129856946257) (lf 62129856946257)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 1080971123556745246) (lf 1597575) (lf 1597575)) (node (lf 91882494649641645491191848) (lf 819747499211669544) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 123709085573325) (lf 927847084676726848) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191877809) (lf 1098956382189092878) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 43433863667727) (lf 102262634995770) (lf 43433863667727) (lf 43433863667727)) (node (lf 33539064487979) (lf 837764097012875308) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 1008922872817385556) (lf 14564368585) (lf 14564368585)) (node (lf 14020088513050138345532) (lf 882795691481989156) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400995) (lf 10939760760) (lf 1400995) (lf 1400995)) (node (lf 1581233) (lf 1080973869248479278) (lf 1581233) (lf 1581233)) (node (lf 6778560549) (lf 1044951123838697520) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 855785096081817648) (lf 3309867) (lf 3309867))) (node (node (lf 129205167038635) (lf 8265006123018195828766) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 1008906380411404342) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 8560054936911655288840) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539297) (lf 1062977062656868412) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1613957) (lf 878307491996762156) (lf 1613957) (lf 1613957)) (node (lf 1089973376620322978) (lf 7527172394363048755240) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990867) (lf 1144019866925105216) (lf 1990867) (lf 1990867)) (node (lf 8121131123) (lf 96761050169364) (lf 8121131123) (lf 8121131123))) (node (node (lf 1225023082331226120) (lf 107215269593152) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 68723570860077) (lf 918828890037256236) (lf 68723570860077) (lf 68723570860077)) (node (lf 137453853360330) (lf 139646433460344) (lf 137453853360330) (lf 137453853360330)) (node (lf 17114734785) (lf 6494019617145101828134) (lf 17114734785) (lf 17114734785))) (node (node (lf 127005875314855) (lf 6715389548831227346974) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377247941) (lf 1080980466318344238) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 127557509644348) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 8707746005082144538672) (lf 3375425) (lf 3375425))) (node (node (lf 59927477723173) (lf 918821193455861790) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980293) (lf 7822320309438543102010) (lf 13758980293) (lf 13758980293)) (node (lf 1080994218401956012) (lf 1044936277747367944) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3211631) (lf 8781695128555888640080) (lf 3211631) (lf 3211631)))) (node (node (node (lf 73735) (lf 131954482479150) (lf 73735) (lf 73735)) (node (lf 11437260579116744491030) (lf 8855446054063609479208) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 974931) (lf 1144024264971583560) (lf 974931) (lf 974931)) (node (lf 8121147495) (lf 936853181466918932) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671546503) (lf 1144024264971190339) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148527) (lf 94566322470956) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944728738600517712) (lf 1098994317085540366) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 828759099868315690) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128457) (lf 927828389891784734) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 8855274924974350483510) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 1099008066416705644) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457353) (lf 104465953177660) (lf 3457353) (lf 3457353))) (node (node (lf 34637904994343) (lf 1080950780309930014) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967695) (lf 8265096210403906191418) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735783) (lf 9002893888271801679880) (lf 140203907735783) (lf 140203907735783)) (lf 3473785))) (node (node (node (lf 1663115) (lf 107214598537270) (lf 1663115) (lf 1663115)) (node (lf 100617327796375) (lf 1144008871808188460) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023623) (lf 112158508515404) (lf 2023623) (lf 2023623)) (node (lf 2056315) (lf 828759099465662500) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777399822) (lf 1080980471888609364) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551866527) (lf 1008908577555300398) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892515) (lf 116009617293350) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 1044928579018129450) (lf 3440927) (lf 3440927))) (node (node (lf 128104447385737) (lf 819742001921966110) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 900819989085880374) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 7231862342004387381256) (lf 7449960491) (lf 7449960491)) (node (lf 3424597) (lf 1071986466035187820) (lf 3424597) (lf 3424597))) (node (node (lf 1450033) (lf 774711503206318120) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 8265042170506912530496) (lf 5436465225) (lf 5436465225)) (node (lf 62129856716849) (lf 765690006005432334) (lf 62129856716849) (lf 62129856716849)) (lf 3506559))))) (node (node (node (node (node (lf 90119) (lf 878301993499017246) (lf 90119) (lf 90119)) (node (lf 4362477615) (lf 918826688060964904) (lf 4362477615) (lf 4362477615)) (node (lf 62127843418185) (lf 7600977398250670227520) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 9002803819577788989454) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1679499) (lf 900827140340645946) (lf 1679499) (lf 1679499)) (node (lf 9076653869361651925142) (lf 8264961094718503436332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 9371900865823608832078) (lf 6510288981) (lf 6510288981)) (node (lf 8523833403) (lf 8707655926492527198244) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552427150) (lf 116561319788628) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 900825483422728238) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 950357389318963242) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 7674728333653995716650) (lf 3195173) (lf 3195173))) (node (node (lf 6789194545579406164104) (lf 7600896314765679738910) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502109321) (lf 918834387595395126) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846282987) (lf 6494001586253917896712) (lf 16846282987) (lf 16846282987)) (node (lf 3424599) (lf 1071961172301299772) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7158066364012550996100) (lf 774711505823563816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105564995944616) (lf 8855274917277769089064) (lf 105564995944616) (lf 105564995944616)) (node (lf 123709085556937) (lf 954868682440998976) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175145169) (lf 8781587005880947834894) (lf 16175145169) (lf 16175145169))) (node (node (lf 927828394254614662) (lf 900827140743299136) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 138001528610987) (lf 8265006130714777223212) (lf 138001528610987) (lf 138001528610987)) (node (lf 680011) (lf 116556555026516) (lf 680011) (lf 680011)) (node (lf 14093884496544365527102) (lf 1098968476816998436) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 774711505958748292) (lf 756691601904173086) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663171) (lf 954875276826345518) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1099000916437008432) (lf 16443613413) (lf 16443613413)) (node (lf 3506485) (lf 1098979475960266800) (lf 3506485) (lf 3506485))) (node (node (lf 1053944578863022218) (lf 7600959365160463040542) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772278987) (lf 100063880609846) (lf 15772278987) (lf 15772278987)) (node (lf 68726792233005) (lf 7231916385199915925512) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342691) (lf 1099009158747635772) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2617368583) (lf 94568939749420) (lf 2617368583) (lf 2617368583)) (node (lf 4094058517) (lf 7600977385056530694184) (lf 4094058517) (lf 4094058517)) (node (lf 102762089264516544363790356) (lf 8265069196502723313736) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131093) (lf 1098976173398310932) (lf 8121131093) (lf 8121131093))) (node (node (lf 5704425491) (lf 1144021520621748288) (lf 5704425491) (lf 5704425491)) (node (lf 1564735) (lf 927836089560449068) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 116010825875464) (lf 8389369941) (lf 8389369941)) (node (lf 17047486656) (lf 8560081975002093977638) (lf 17047486656) (lf 17047486656))) (node (node (lf 1035927981061849222) (lf 7822194193255813709854) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 123153356161070) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 134154579509308) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 9002947953457562779696) (lf 3522881) (lf 3522881))) (node (node (lf 11611234469) (lf 9371873817837565493278) (lf 11611234469) (lf 11611234469)) (node (lf 15906480325) (lf 9371846811632964010042) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574767) (lf 882780298319200264) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408241) (lf 8781713156148537688168) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4899282953) (lf 13087244334) (lf 4899282953) (lf 4899282953)) (node (lf 101717107957927) (lf 1144006672785539112) (lf 101717107957927) (lf 101717107957927)) (node (lf 974871) (lf 9371873843126332932172) (lf 974871) (lf 974871)) (node (lf 17114783987) (lf 828753601907441700) (lf 17114783987) (lf 17114783987))) (node (node (lf 153933104447496) (lf 112158239719491) (lf 153933104447496) (lf 153933104447496)) (node (lf 69823216705567) (lf 900819985864507438) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843409) (lf 950352990869733412) (lf 1843409) (lf 1843409)) (node (lf 3457297) (lf 8560081977201117233194) (lf 3457297) (lf 3457297))) (node (node (lf 128104447402149) (lf 86869740470302) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 7527136373262611120182) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 639585917903945736) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457357) (lf 134152767569980) (lf 3457357) (lf 3457357))) (node (node (lf 61026184060943) (lf 774711497971826728) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125297862) (lf 1008908579166224442) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017742) (lf 9003056017858387312648) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 878307491057238046) (lf 1138821) (lf 1138821)) (node (lf 4362477613) (lf 92367298609192) (lf 4362477613) (lf 4362477613)) (node (lf 7583965261) (lf 918839885153534016) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107241) (lf 1098979473678565390) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112161729888388) (lf 927848738104918074) (lf 112161729888388) (lf 112161729888388)) (node (lf 105565532897448) (lf 7084387488397454164012) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288969) (lf 9371954909019137376334) (lf 6510288969) (lf 6510288969)) (node (lf 16846315707) (lf 9002812838871671652388) (lf 16846315707) (lf 16846315707))) (node (node (lf 15033958558) (lf 123156242038880) (lf 15033958558) (lf 15033958558)) (node (lf 1441187619047702576) (lf 1008911876090232878) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 1062965521945559082) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 8707800044979138199594) (lf 3211559) (lf 3211559))) (node (node (lf 8560118009301034123400) (lf 837756400163045406) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906121) (lf 8265096208204882935862) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 8560036922513145774088) (lf 15772246187) (lf 15772246187)) (node (lf 3318163) (lf 1062957271447273532) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 878307491728326696) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 7527136365566029725736) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 1008911877969543232) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577896691) (lf 90163980304404) (lf 16577896691) (lf 16577896691))) (node (node (lf 3288457225) (lf 927848738507571264) (lf 3288457225) (lf 3288457225)) (node (lf 137451705688234) (lf 9371810775139363586092) (lf 137451705688234) (lf 137451705688234)) (node (lf 1007643) (lf 1080987064193646688) (lf 1007643) (lf 1007643)) (node (lf 17114816751) (lf 8560172045895129923620) (lf 17114816751) (lf 17114816751))) (node (node (lf 1026915284114751620) (lf 7379454321087469649950) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 1144026463994478638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 129756533555308) (lf 16443547813) (lf 16443547813)) (node (lf 3506487) (lf 1044931877553012784) (lf 3506487) (lf 3506487))) (node (node (lf 59926672416811) (lf 900806794946347038) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162629) (lf 7600923351756606799930) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 9002803816279254106120) (lf 130307900154029) (lf 130307900154029)) (node (lf 3309929) (lf 9002947961154144174142) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355786375) (lf 107214866432046) (lf 13355786375) (lf 13355786375)) (node (lf 7852154901) (lf 9371864816135868874792) (lf 7852154901) (lf 7852154901)) (node (lf 118761551708356) (lf 9371900862525073948744) (lf 118761551708356) (lf 118761551708356)) (node (lf 16443654372) (lf 129754720993300) (lf 16443654372) (lf 16443654372))) (node (node (lf 696341) (lf 1080973874818842696) (lf 696341) (lf 696341)) (node (lf 69823350956091) (lf 954857687324721196) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 950373879711924232) (lf 1040479) (lf 1040479)) (node (lf 3162371) (lf 882796790993616934) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241189) (lf 774706005648179230) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302181895) (lf 131949717749806) (lf 5302181895) (lf 5302181895)) (node (lf 9076870068535266164902) (lf 1062965524495695952) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 9003074054247129382960) (lf 3227973) (lf 3227973))) (node (node (lf 15906250925) (lf 954849990743326750) (lf 15906250925) (lf 15906250925)) (node (lf 100949364644900102929465414) (lf 918836586618650682) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110621361578709332567834702) (lf 1071931485487333384) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3506545))) (node (node (node (lf 109960357789828) (lf 900819985864613942) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091735) (lf 900814488306303020) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777863) (lf 954875279510765644) (lf 1777863) (lf 1777863)) (node (lf 16577781943) (lf 828755800930730020) (lf 16577781943) (lf 16577781943))) (node (node (lf 153937533632520) (lf 1144026468625399884) (lf 153937533632520) (lf 153937533632520)) (node (lf 69823216607263) (lf 100063611633710) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925349) (lf 116009483075620) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 101166478753834) (lf 3408153) (lf 3408153))) (node (node (lf 101716168335497) (lf 7379517371482252951582) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 8855301946572114755638) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080992019110461640) (lf 74770817384456) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440975) (lf 936856486981271620) (lf 3440975) (lf 3440975))) (node (node (lf 34637770743823) (lf 7379472340983537303592) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092016033906830) (lf 1080966173472718906) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788341966) (lf 6493992582353198022670) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 954870333990141982) (lf 1138823) (lf 1138823)) (node (lf 62126769446953) (lf 7600878305864728363048) (lf 62126769446953) (lf 62126769446953)) (node (lf 7584096337) (lf 8265069192104676802624) (lf 7584096337) (lf 7584096337)) (node (lf 132507192074417) (lf 1044913185855340558) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3154370575) (lf 1080966176089964602) (lf 3154370575) (lf 3154370575)) (node (lf 12886417576) (lf 8264979109117012951084) (lf 12886417576) (lf 12886417576)) (node (lf 729161) (lf 1144027563506466894) (lf 729161) (lf 729161)) (node (lf 14020088513050675347548) (lf 1062950678135930916) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 1144037463741677664) (lf 417827) (lf 417827)) (node (lf 1581247) (lf 1144019866924613678) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 950367285326413872) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 828760199782613040) (lf 3162411) (lf 3162411))) (node (node (lf 90068884532267570048622626) (lf 7527136360068471586846) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8560262138234951729288) (lf 9371900852629469298742) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722712141) (lf 7010528434717234380808) (lf 62129722712141) (lf 62129722712141)) (node (lf 3473761) (lf 1062963868517138492) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074084997) (lf 94562496659500) (lf 11074084997) (lf 11074084997)) (node (lf 133602945163411) (lf 8855301938875533361192) (lf 133602945163411) (lf 133602945163411)) (node (lf 696403) (lf 9372026958916594040896) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 792726996127137812) (lf 16846315699) (lf 16846315699))) (node (node (lf 149536802717704) (lf 1080969471201902627) (lf 149536802717704) (lf 149536802717704)) (node (lf 68723839311931) (lf 900814491796176940) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728715) (lf 1144037459111149664) (lf 1728715) (lf 1728715)) (node (lf 17114718399) (lf 8707908128071660404772) (lf 17114718399) (lf 17114718399))) (node (node (lf 88859811084653856798556166) (lf 756691607138664478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 113258019799086) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 116011630624828) (lf 7449944167) (lf 7449944167)) (node (lf 3506491) (lf 8707718983484380266544) (lf 3506491) (lf 3506491))) (node (node (lf 33538393350181) (lf 7822338308443889827870) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124504285802504266) (lf 864793391090106426) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1080994218402152652) (lf 855785093397463048) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3244397) (lf 8707908145663846449220) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208417415) (lf 113262784528430) (lf 11208417415) (lf 11208417415)) (node (lf 7852040213) (lf 8855392010868080934952) (lf 7852040213) (lf 7852040213)) (node (lf 974937) (lf 1080973869785677896) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 129749620326420) (lf 2023543) (lf 2023543))) (node (node (lf 3691241495) (lf 109964250021960) (lf 3691241495) (lf 3691241495)) (node (lf 35738356146207) (lf 1008900882853265452) (lf 35738356146207) (lf 35738356146207)) (node (lf 2089183) (lf 116010825924622) (lf 2089183) (lf 2089183)) (node (lf 3326211) (lf 1071947978161750054) (lf 3326211) (lf 3326211))) (node (node (lf 26940786647049) (lf 864777994169073694) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 7084387493895012302902) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642281) (lf 1062977070374420584) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 1098979476094484530) (lf 3342663) (lf 3342663))) (node (node (lf 34637904994347) (lf 1008893186271871006) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644899552838074382) (lf 927843785873408058) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110621361578709332299202606) (lf 8560145008904202862600) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3408249))) (node (node (node (lf 2885804043) (lf 1008913531129298998) (lf 2885804043) (lf 2885804043)) (node (lf 105015642841255) (lf 1080958476085477420) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 1008918475039309900) (lf 2023635) (lf 2023635)) (node (lf 1693419988264583256) (lf 8560054952304818077732) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302559) (lf 113262784905294) (lf 1302559) (lf 1302559)) (node (lf 140200686117047) (lf 918836583665713198) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925351) (lf 1044957720103157796) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 855777391849996330) (lf 3522841) (lf 3522841))) (node (node (lf 128104984289445) (lf 8264961087021922041886) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 7527172402059630149686) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992018976014504) (lf 6493992579054663139336) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3293521) (lf 1098992670636671056) (lf 3293521) (lf 3293521))) (node (node (lf 61027123585063) (lf 8264916056523206393896) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843434573) (lf 7527172407557188288576) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 747675607495917582) (lf 62129856946225) (lf 62129856946225)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 107212987891742) (lf 1204363) (lf 1204363)) (node (lf 106114751766697) (lf 819747499480105000) (lf 106114751766697) (lf 106114751766697)) (node (lf 132505178595533) (lf 9371873836529263165504) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177961) (lf 7674701296663068655630) (lf 16175177961) (lf 16175177961))) (node (node (lf 81605370723245044522893318) (lf 107214866939962) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 94905178124558541550665754) (lf 7379562415175108132908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272265) (lf 1008922873085821012) (lf 15101272265) (lf 15101272265)) (node (lf 14020088509751603462204) (lf 936838887815741476) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1466531) (lf 13087244408) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 109959216431150) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1044957720908464176) (lf 15906709733) (lf 15906709733)) (node (lf 3326251) (lf 936849889374634032) (lf 3326251) (lf 3326251))) (node (node (lf 837764100167843978) (lf 8855301933377975222302) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302231115) (lf 9371954895824997842998) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930605) (lf 8707628889501600137224) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162467) (lf 1071984262045827132) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221798021) (lf 954857689941966892) (lf 13221798021) (lf 13221798021)) (node (lf 1089971177395601554) (lf 8265042157312772997160) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 8855355999663247949896) (lf 1728659) (lf 1728659)) (node (lf 8389566579) (lf 936845484885409812) (lf 8389566579) (lf 8389566579))) (node (node (lf 149538950479880) (lf 105564056027200) (lf 149538950479880) (lf 149538950479880)) (node (lf 4362575917) (lf 918828890305691692) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 950349690455752712) (lf 6510321749) (lf 6510321749)) (node (lf 17114603713) (lf 765703200144965670) (lf 17114603713) (lf 17114603713))) (node (node (lf 819747502366670982) (lf 6862963501421172195358) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125908377182341) (lf 116556286296110) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927463) (lf 127558314950716) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 9002893910262034235440) (lf 3408193) (lf 3408193))) (node (node (lf 11068532865974057410602) (lf 918821193724297246) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 15906480331) (lf 8265042167208377647162) (lf 15906480331) (lf 15906480331)) (node (lf 1067481769849749676) (lf 1062950676256882696) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3244399) (lf 9003056057440805912656) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4899020807) (lf 8053440547) (lf 4899020807) (lf 4899020807)) (node (lf 11437512784544503578662) (lf 1008898683561574440) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 679959) (lf 1144024264971616328) (lf 679959) (lf 679959)) (node (lf 8121147447) (lf 1062963868517138452) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282224791) (lf 1144024269602144328) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148511) (lf 1144008871808794668) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 116009885581332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293455) (lf 792726996932493354) (lf 3293455) (lf 3293455))) (node (node (lf 10920688686960707141640) (lf 954849988058660894) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 40136939708425) (lf 837769594302578742) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 6051171642093026263048) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490121) (lf 114361557975100) (lf 3490121) (lf 3490121))) (node (node (lf 26941189316623) (lf 9372026940224896368670) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532717255) (lf 8855392020763685584954) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192058063) (lf 8560226073697495678984) (lf 132507192058063) (lf 132507192058063)) (lf 3506553))) (node (node (node (lf 11476787339) (lf 864793387331960867) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 6863008545114027376684) (lf 135801968418983) (lf 135801968418983)) (node (lf 1630359) (lf 1144026463994839116) (lf 1630359) (lf 1630359)) (node (lf 8523849851) (lf 792723698397610020) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777367054) (lf 116561319755860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551833759) (lf 1080966172666970158) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990891) (lf 122606687060006) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 1062942977796046890) (lf 3473695) (lf 3473695))) (node (node (lf 101716705222793) (lf 9371765731446508404766) (lf 101716705222793) (lf 101716705222793)) (node (lf 119311039013061) (lf 900819989354315830) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 7674584199774221926408) (lf 16040960235) (lf 16040960235)) (node (lf 3473749) (lf 1099008063799459948) (lf 3473749) (lf 3473749))) (node (node (lf 35737416622125) (lf 9371720700947792756776) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192783) (lf 8855337980866691924032) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 8707628892800135020558) (lf 62129722695761) (lf 62129722695761)) (lf 3539327))))) (node (node (node (node (node (lf 548875) (lf 837756396002107422) (lf 548875) (lf 548875)) (node (lf 62126769446959) (lf 927833887449923624) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436448841) (lf 7822338327135587500096) (lf 5436448841) (lf 5436448841)) (node (lf 13577312605488510795824) (lf 101164599705614) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1417349) (lf 918836583665713187) (lf 1417349) (lf 1417349)) (node (lf 9076653869361651826838) (lf 819749698234925100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 8855446074954330406990) (lf 5973385289) (lf 5973385289)) (node (lf 17114816755) (lf 8781442902787499622436) (lf 17114816755) (lf 17114816755))) (node (node (lf 1581215) (lf 1144030864524427348) (lf 1581215) (lf 1581215)) (node (lf 35738356260913) (lf 918839882200645678) (lf 35738356260913) (lf 35738356260913)) (node (lf 8929278100447367282850) (lf 116010826154026) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 8560172049193664806954) (lf 3227941) (lf 3227941))) (node (node (lf 8560118009301034123428) (lf 7822257243650597011486) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595131529) (lf 9371864823832450269238) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 828753600028393480) (lf 16040943819) (lf 16040943819)) (node (lf 3359067) (lf 1098982770468175932) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 92369915854888) (lf 1409359877) (lf 1409359877)) (node (lf 131954281685164) (lf 837761897721184296) (lf 131954281685164) (lf 131954281685164)) (node (lf 132505178579145) (lf 9371900858127027437632) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175145137) (lf 9002947934765865107470) (lf 16175145137) (lf 16175145137))) (node (node (lf 113259295359110) (lf 918839888039215168) (lf 113259295359110) (lf 113259295359110)) (node (lf 138001260109995) (lf 8855301941074556616748) (lf 138001260109995) (lf 138001260109995)) (node (lf 679963) (lf 1144030862041350228) (lf 679963) (lf 679963)) (node (lf 14093884494345342271550) (lf 7674701308757696561188) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1026915284316102818) (lf 6715371534432717832222) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1613893) (lf 1008918473160097838) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 950363986925699122) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 855780690384879664) (lf 3359031) (lf 3359031))) (node (node (lf 1417261) (lf 7822320294045380313118) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 1144014369366933558) (lf 13893197963) (lf 13893197963)) (node (lf 110016824881924623630630956) (lf 7674638242969750470664) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3178857) (lf 7674728344649111994430) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9597689991) (lf 107213927448620) (lf 9597689991) (lf 9597689991)) (node (lf 7852236851) (lf 8265060171711282511912) (lf 7852236851) (lf 7852236851)) (node (lf 102762974726248130400632852) (lf 927851482723237960) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566565) (lf 12348522516) (lf 8389566565) (lf 8389566565))) (node (node (lf 5704425491) (lf 918844288233209928) (lf 5704425491) (lf 5704425491)) (node (lf 35738356244535) (lf 8265096202707324796972) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369933) (lf 122607895642120) (lf 8389369933) (lf 8389369933)) (node (lf 139654084690112) (lf 101166210318374) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 1384489) (lf 8264916051025648255006) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 123153624596526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 134155384815676) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 8707908134668730171440) (lf 3547567) (lf 3547567))) (node (node (lf 130303739125925) (lf 8265096195010743402526) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697860) (lf 7600977394952135344186) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856700463) (lf 936823494652952584) (lf 62129856700463) (lf 62129856700463)) (node (lf 3441009) (lf 9003074085033454960744) (lf 3441009) (lf 3441009)))) (node (node (node (lf 110512261111943) (lf 139651063988270) (lf 110512261111943) (lf 110512261111943)) (node (lf 101717107957911) (lf 819749693805674540) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038938879508502) (lf 8265096220299510841420) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880247) (lf 747687702123823140) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261056275651919880) (lf 112163273244748) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 34638307647519) (lf 954863182198259758) (lf 34638307647519) (lf 34638307647519)) (node (lf 876647) (lf 1004396186398179364) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 8707655929791062081578) (lf 3490065) (lf 3490065))) (node (node (lf 101716705222823) (lf 1144001175226794014) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259970569) (lf 7600923349557583544374) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 7674485120582419595272) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490125) (lf 936853188446388286) (lf 3490125) (lf 3490125))) (node (node (lf 34637770743847) (lf 6715389554328785485864) (lf 34637770743847) (lf 34637770743847)) (node (lf 8191291231262545068174) (lf 1008908579434659898) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788374758) (lf 9003083039456151584776) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 900827138461597726) (lf 1204357) (lf 1204357)) (node (lf 62126769446957) (lf 6863008542915004121128) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 918839885421969472) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194349) (lf 855761998687207438) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 954870335869190202) (lf 1171471) (lf 1171471)) (node (lf 105565532897448) (lf 7379535393577343860780) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120967257) (lf 1080977168320561230) (lf 8120967257) (lf 8120967257)) (node (lf 16846250171) (lf 101166076100644) (lf 16846250171) (lf 16846250171))) (node (node (lf 303139) (lf 123158389522528) (lf 303139) (lf 303139)) (node (lf 175926223028272) (lf 1080969471201902638) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 116010826203184) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 8707908131370195288106) (lf 3227943) (lf 3227943))) (node (node (lf 8560118009301034107016) (lf 837756400431480862) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769540) (lf 8855392018564662329398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023324234301610) (lf 6494019600652427411464) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375457) (lf 1071964470836232252) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 92369916493864) (lf 4630683653) (lf 4630683653)) (node (lf 3959873587) (lf 7600923341861002149928) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069898670284) (lf 9371954901322555981888) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16846332147) (lf 936838887815544852) (lf 16846332147) (lf 16846332147))) (node (node (lf 5435940873) (lf 954870336271843392) (lf 5435940873) (lf 5435940873)) (node (lf 137451504287914) (lf 7822320301741961707564) (lf 137451504287914) (lf 137451504287914)) (node (lf 104576584825608356753915930) (lf 9372026976508780085344) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816703) (lf 8560226089090658467876) (lf 17114816703) (lf 17114816703))) (node (node (lf 1368103) (lf 7600815249972386922526) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 1008919572671741998) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 134154580066420) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 1062946276330930224) (lf 3359035) (lf 3359035))) (node (node (lf 33538124898341) (lf 900806795214782494) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947140) (lf 7822284280641524072506) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823949) (lf 828760197098258440) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342697) (lf 8560226106682844512324) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10134610055) (lf 107215269134382) (lf 10134610055) (lf 10134610055)) (node (lf 4093943829) (lf 8265069178910537269288) (lf 4093943829) (lf 4093943829)) (node (lf 134154915848402) (lf 1008916275747618888) (lf 134154915848402) (lf 134154915848402)) (node (lf 16443654356) (lf 134152767569940) (lf 16443654356) (lf 16443654356))) (node (node (lf 1237015) (lf 109959216431139) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 9371900847131911159852) (lf 35738356211759) (lf 35738356211759)) (node (lf 778271) (lf 1044951121154342920) (lf 778271) (lf 778271)) (node (lf 3227907) (lf 936839987327369254) (lf 3227907) (lf 3227907))) (node (node (lf 26940786663433) (lf 9371720695450234617886) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217785703672605851654) (lf 8322482222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1098994321514725456) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 101167015624754) (lf 3293509) (lf 3293509))) (node (node (lf 15906218149) (lf 9371900839435329765406) (lf 15906218149) (lf 15906218149)) (node (lf 100948774286038799349235726) (lf 918836586887086138) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110621361578709332567834670) (lf 1098953083654209544) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3539313))) (node (node (node (lf 900812293645844612) (lf 900827140072210486) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135802505339063) (lf 918828887084220460) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023641) (lf 9371900864724097204300) (lf 2023641) (lf 2023641)) (node (lf 1144050111280365750) (lf 765702100633337892) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 2080595987) (lf 954876383787122766) (lf 2080595987) (lf 2080595987)) (node (lf 96114251522628260181950494) (lf 100063880069166) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1990885) (lf 122606552842276) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 936849888971980842) (lf 3424537) (lf 3424537))) (node (node (lf 128104447402121) (lf 7527091324072197799966) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 864791192066850870) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992019110461608) (lf 936823494652624904) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457359) (lf 1044949475108126800) (lf 3457359) (lf 3457359))) (node (node (lf 61027123585067) (lf 7527046293573482151976) (lf 61027123585067) (lf 61027123585067)) (node (lf 1712209) (lf 102262903865402) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 828752500919402510) (lf 1974385) (lf 1974385)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 1008913529518686238) (lf 1204359) (lf 1204359)) (node (lf 7583703081) (lf 8264961092519480180776) (lf 7583703081) (lf 7583703081)) (node (lf 101553901350691461298487368) (lf 8855365002464456196160) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175194321) (lf 1062927584633257998) (lf 16175194321) (lf 16175194321))) (node (node (lf 5301854223) (lf 1080971125435793466) (lf 5301854223) (lf 5301854223)) (node (lf 1531963) (lf 8855274919476792344620) (lf 1531963) (lf 1531963)) (node (lf 991321) (lf 1144027563506499662) (lf 991321) (lf 991321)) (node (lf 14020088513050675347516) (lf 1098979475154960420) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 131954482544752) (lf 1351843) (lf 1351843)) (node (lf 12953526449) (lf 927851479636181038) (lf 12953526449) (lf 12953526449)) (node (lf 7315693605) (lf 950373882396278832) (lf 7315693605) (lf 7315693605)) (node (lf 3195179) (lf 801737494722134064) (lf 3195179) (lf 3195179))) (node (node (lf 90068884478223274941366282) (lf 7600923336363444011038) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769480) (lf 8855446061760190873654) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792478797) (lf 7231889363602151653384) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490145) (lf 1071971067906097212) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 107213926809644) (lf 13221568645) (lf 13221568645)) (node (lf 133603213598867) (lf 864783495485456424) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745107) (lf 105561438748736) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 93462515236884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 149538950201352) (lf 1080969471201927232) (lf 149538950201352) (lf 149538950201352)) (node (lf 4094124077) (lf 9371846803936382615596) (lf 4094124077) (lf 4094124077)) (node (lf 2056403) (lf 131949717815408) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 9003056033251550101540) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811120682653817520134) (lf 9371702681051725103134) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 1144027563506122798) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 116012436029500) (lf 7047274535) (lf 7047274535)) (node (lf 3244351) (lf 7674728336952530599984) (lf 3244351) (lf 3244351))) (node (node (lf 59926672416805) (lf 8265060166213724373022) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285802504260) (lf 864793391358541882) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1080994218402152620) (lf 882806691161735176) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3342701) (lf 9003074065242245660740) (lf 3342701) (lf 3342701)))) (node (node (node (lf 7305658333200028598407) (lf 116561319460910) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1387172460931465236) (lf 954855488301465640) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 729111) (lf 1080973870054113352) (lf 729111) (lf 729111)) (node (lf 8121147507) (lf 130849266171924) (lf 8121147507) (lf 8121147507))) (node (node (lf 10671546515) (lf 1144024264971190307) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956079) (lf 9371954890327439704108) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826975) (lf 122607895691278) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 1098969576328626214) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128485) (lf 900806791724908574) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503843527) (lf 7600896327959819272246) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 1099005866588143720) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408201) (lf 1098976173398392882) (lf 3408201) (lf 3408201))) (node (node (lf 26941189349391) (lf 9371954882630858309662) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967755) (lf 927843786141843514) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735787) (lf 7674728314962298044424) (lf 140203907735787) (lf 140203907735787)) (lf 3424633))) (node (node (node (lf 1171595) (lf 107214598504502) (lf 1171595) (lf 1171595)) (node (lf 105015642841239) (lf 94566053429292) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 9371954907919625748556) (lf 1728663) (lf 1728663)) (node (lf 1693419988264484952) (lf 8707628904894762926116) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10551960965571011592206) (lf 1144027568137027662) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911309471) (lf 927843783054671918) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990887) (lf 1062965521542905892) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 882798990016872490) (lf 3359007) (lf 3359007))) (node (node (lf 101716168319113) (lf 8855256897381701435422) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 7600959378354602573878) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 828752500516749320) (lf 7449976939) (lf 7449976939)) (node (lf 3375445) (lf 1062977067757174888) (lf 3375445) (lf 3375445))) (node (node (lf 61026049777679) (lf 8855211866882985787432) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465229) (lf 7600959383852160712768) (lf 5436465229) (lf 5436465229)) (node (lf 62129856913489) (lf 6494019603950962294798) (lf 62129856913489) (lf 62129856913489)) (lf 3441023)))) (node (node (node (node (lf 1335435) (lf 89620801880094) (lf 1335435) (lf 1335435)) (node (lf 132503030833321) (lf 9371765736944066543656) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085573321) (lf 8265096213702441074752) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856721) (lf 9002866869972572291086) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 113810124955787) (lf 102265521143866) (lf 113810124955787) (lf 113810124955787)) (node (lf 94905178124558541550600218) (lf 7527136367765052981292) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761931) (lf 9371954912317672259668) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 1044925280483246116) (lf 2089087) (lf 2089087))) (node (node (lf 88255274378863047984037892) (lf 139651063988344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 109959484866606) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1062965522348212272) (lf 16443580645) (lf 16443580645)) (node (lf 3391789) (lf 1044936280431722544) (lf 3391789) (lf 3391789))) (node (node (lf 1053944578930204834) (lf 864777997927317534) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7181279307) (lf 1080963974181027894) (lf 7181279307) (lf 7181279307)) (node (lf 62129722466349) (lf 828759097586614280) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195235) (lf 1099005860212703292) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1105927) (lf 954870334929666092) (lf 1105927) (lf 1105927)) (node (lf 1089973376418857106) (lf 8855337967672552390696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 918844283200045128) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 1062946276330831892) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 107215269625920) (lf 3422724115) (lf 3422724115)) (node (lf 8389140541) (lf 7822347323339725979692) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 1004392885984198664) (lf 6510321741) (lf 6510321741)) (node (lf 16175079617) (lf 8707628905994274553894) (lf 16175079617) (lf 16175079617))) (node (node (lf 1035927981128999074) (lf 7084324430306089467934) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412670172896167502018) (lf 116556554731566) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 129756532932668) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 8560226095687728234544) (lf 3440961) (lf 3440961))) (node (node (lf 97318390292645) (lf 9371864810638310735902) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 8855337977568157040698) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994217999302828) (lf 1071957875511640072) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3309935) (lf 8781713142954398154832) (lf 3309935) (lf 3309935)))) (node (node (node (lf 73733) (lf 8053612590) (lf 73733) (lf 73733)) (node (lf 11437512784544503578646) (lf 1008898683830009896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778263) (lf 8265069198701746569292) (lf 778263) (lf 778263)) (node (lf 8523800691) (lf 1098992666072973332) (lf 8523800691) (lf 8523800691))) (node (node (lf 12282159239) (lf 1008918479804039244) (lf 12282159239) (lf 12282159239)) (node (lf 69823216705591) (lf 1144008871808827436) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457348696) (lf 116010288283668) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375377) (lf 7010555475006696325162) (lf 3375377) (lf 3375377))) (node (node (lf 97318121824421) (lf 1008893184392413214) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874311) (lf 837769594571014198) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 6272532570977943535624) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375437) (lf 127555697705020) (lf 3375437) (lf 3375437))) (node (node (lf 61026184060967) (lf 86869741076510) (lf 61026184060967) (lf 61026184060967)) (node (lf 113813078204559) (lf 954865383637680186) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735759) (lf 8707800026287440527368) (lf 140203907735759) (lf 140203907735759)) (lf 3539321))) (node (node (node (lf 13624270987) (lf 864793393975787578) (lf 13624270987) (lf 13624270987)) (node (lf 135802505322663) (lf 7084369473998944649260) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 1144026463994871884) (lf 2023575) (lf 2023575)) (node (lf 8389615731) (lf 7231916400593078714404) (lf 8389615731) (lf 8389615731))) (node (node (lf 86441664369572064459407374) (lf 116556554731555) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864796144299327646) (lf 102262634922030) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925315) (lf 1062965521677123622) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 1071950177185005610) (lf 3490079) (lf 3490079))) (node (node (lf 128105521225897) (lf 7084387480700872769566) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035269) (lf 9371846809433940754486) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 8560027915313891016712) (lf 16846266603) (lf 16846266603)) (node (lf 3490133) (lf 936853181466918972) (lf 3490133) (lf 3490133))) (node (node (lf 3288719405) (lf 819747494782418984) (lf 3288719405) (lf 3288719405)) (node (lf 6510223439) (lf 900825486644019264) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695729) (lf 828759097989267470) (lf 62129722695729) (lf 62129722695729)) (lf 878296495940796446))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837759151492251678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7583703087) (lf 1008898681950552104) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192781) (lf 8265060184905422045248) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488242360368) (lf 855785093800116238) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1679493) (lf 918836583665786938) (lf 1679493) (lf 1679493)) (node (lf 9076653868811560468630) (lf 819749698503360556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 1008919574282502222) (lf 8120901717) (lf 8120901717)) (node (lf 17114816747) (lf 828760198977306660) (lf 17114816747) (lf 17114816747))) (node (node (lf 1843359) (lf 1144030866671910996) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702576) (lf 927847081589604398) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876069) (lf 116009885728810) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 8707746001783609655338) (lf 3326245) (lf 3326245))) (node (node (lf 8560081976655523119240) (lf 8264979101420431556638) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119311039013001) (lf 8855364996966898057270) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943787) (lf 747672308961034248) (lf 16040943787) (lf 16040943787)) (node (lf 3391835) (lf 936856480001851452) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 837761900606865448) (lf 2483101701) (lf 2483101701)) (node (lf 131954281685160) (lf 837761897989619752) (lf 131954281685160) (lf 131954281685160)) (node (lf 132506252353741) (lf 8855446067257749012544) (lf 132506252353741) (lf 132506252353741)) (node (lf 16174948529) (lf 801730896981164052) (lf 16174948529) (lf 16174948529))) (node (node (lf 113260302033034) (lf 918841539252813888) (lf 113260302033034) (lf 113260302033034)) (node (lf 104466155454634) (lf 864785694508711980) (lf 104466155454634) (lf 104466155454634)) (node (lf 1007691) (lf 1144030862041382996) (lf 1007691) (lf 1007691)) (node (lf 115457101795695841518534718) (lf 8707718976887310499876) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412490009117514285188) (lf 6862945487022662680606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 112158239719470) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 14161477692) (lf 15906676901) (lf 15906676901)) (node (lf 3408183) (lf 882802288551755824) (lf 3408183) (lf 3408183))) (node (node (lf 26941055131685) (lf 8265042151815214858270) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 7379562422871689527354) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016382146554406048989228) (lf 8560081958509419560968) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3211625) (lf 8560172060188781084734) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10134560903) (lf 1144021519279570988) (lf 10134560903) (lf 10134560903)) (node (lf 3422855189) (lf 8855355982071061905448) (lf 3422855189) (lf 3422855189)) (node (lf 134704738771141) (lf 954873080219074632) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566549) (lf 104465953177620) (lf 8389566549) (lf 8389566549))) (node (node (lf 172037) (lf 954873085252239432) (lf 172037) (lf 172037)) (node (lf 35738356244527) (lf 8855392013067104190508) (lf 35738356244527) (lf 35738356244527)) (node (lf 794719) (lf 116007604027400) (lf 794719) (lf 794719)) (node (lf 139654084690112) (lf 1044936279760633894) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 26940786663461) (lf 8855211861385427648542) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 1144037459110920238) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 950373883335802942) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 8781695110963702595632) (lf 3178821) (lf 3178821))) (node (node (lf 15906218155) (lf 8855392005370522796062) (lf 15906218155) (lf 15906218155)) (node (lf 1695823) (lf 8265060181606887161914) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 1044909887320457224) (lf 69826438324303) (lf 69826438324303)) (lf 3457393))) (node (node (node (lf 110512261111941) (lf 878307492667850806) (lf 110512261111941) (lf 110512261111941)) (node (lf 135802102669491) (lf 837764092583591980) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777875) (lf 8855392030659290234956) (lf 1777875) (lf 1777875)) (node (lf 17114783975) (lf 8560036937906308562980) (lf 17114783975) (lf 17114783975))) (node (node (lf 153937533648916) (lf 112163273277516) (lf 153937533648916) (lf 153937533648916)) (node (lf 69823216672815) (lf 1008906378532012078) (lf 69823216672815) (lf 69823216672815)) (node (lf 106994141370981130044981282) (lf 950356289404665892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 8781442906086034505770) (lf 3522833) (lf 3522833))) (node (node (lf 97318121824393) (lf 6863008537417445982238) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874249) (lf 7822284278442500816950) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 8559928836122088685576) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359055) (lf 1062953978012991550) (lf 3359055) (lf 3359055))) (node (node (lf 25841409253391) (lf 6862963506918730334248) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 9371954898024021098554) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080995317913796814) (lf 101164599377934) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 918841536971112478) (lf 1335429) (lf 1335429)) (node (lf 7583703085) (lf 7084369471799921393704) (lf 7583703085) (lf 7583703085)) (node (lf 6510223433) (lf 9371864829330008408128) (lf 6510223433) (lf 6510223433)) (node (lf 16175194345) (lf 882783596854083598) (lf 16175194345) (lf 16175194345))) (node (node (lf 2080497675) (lf 1008908582051905594) (lf 2080497675) (lf 2080497675)) (node (lf 12886417590) (lf 7527109346167288709164) (lf 12886417590) (lf 12886417590)) (node (lf 794713) (lf 1080977168588996686) (lf 794713) (lf 794713)) (node (lf 1144052310303654074) (lf 936849888569327652) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 319523) (lf 123156242071648) (lf 319523) (lf 319523)) (node (lf 175926223011888) (lf 105561169854510) (lf 175926223011888) (lf 175926223011888)) (node (lf 7047258149) (lf 116010288382000) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 8781713122063677227050) (lf 3326247) (lf 3326247))) (node (node (lf 1400875) (lf 9371783745845017919518) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 954863184614424630) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 828755799051681800) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 1098986069003108412) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 1144006675268616232) (lf 4630814725) (lf 4630814725)) (node (lf 102816619585683) (lf 7822284270745919422504) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080987069898670280) (lf 1080969471739166784) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443662515) (lf 1044925280483049492) (lf 16443662515) (lf 16443662515))) (node (node (lf 5436219407) (lf 1008911880586788928) (lf 5436219407) (lf 5436219407)) (node (lf 4362575931) (lf 8265042159511796252716) (lf 4362575931) (lf 4362575931)) (node (lf 1827019) (lf 123153624793184) (lf 1827019) (lf 1827019)) (node (lf 17114783983) (lf 8707800041680603316260) (lf 17114783983) (lf 17114783983))) (node (node (lf 88858040197222780681601030) (lf 8264898036627138740254) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747322053) (lf 1080977167783411758) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 134155385372788) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391803) (lf 1071953475719888944) (lf 3391803) (lf 3391803))) (node (node (lf 59926403964965) (lf 9371846796239801221150) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249052440094493458500) (lf 8265006138411358617658) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132507057823917) (lf 7674647250169005228040) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178861) (lf 8707800059272789360708) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11208351879) (lf 109964249595950) (lf 11208351879) (lf 11208351879)) (node (lf 7852236837) (lf 8855364989270316662824) (lf 7852236837) (lf 7852236837)) (node (lf 134154714497220) (lf 1008916276016054344) (lf 134154714497220) (lf 134154714497220)) (node (lf 134706416615636) (lf 107756703416340) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 253975) (lf 109959216431171) (lf 253975) (lf 253975)) (node (lf 35738356211743) (lf 8855446056262632734764) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843423) (lf 1044957718224109576) (lf 1843423) (lf 1843423)) (node (lf 3252619) (lf 1044926379994873894) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128487) (lf 819741997224280094) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 139646433427502) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642343) (lf 1098992666073096272) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342661) (lf 936849889508851762) (lf 3342661) (lf 3342661))) (node (node (lf 1062946280693907620) (lf 8855446048566051340318) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465358) (lf 9371864826031473524794) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110620845065368920025317422) (lf 7231979435594699227144) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3252619))) (node (node (node (lf 109962438189190) (lf 918841538581725238) (lf 109962438189190) (lf 109962438189190)) (node (lf 101717107859607) (lf 954857684640055340) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 8855446073854818779212) (lf 1777815) (lf 1777815)) (node (lf 13872496543863466164312) (lf 7010528450110397169700) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2080595979) (lf 1008919579315667022) (lf 2080595979) (lf 2080595979)) (node (lf 106115691405495) (lf 864793387331960878) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876163) (lf 950373881590972452) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 1062950678538584106) (lf 3473689) (lf 3473689))) (node (node (lf 101716705222821) (lf 7600878300367170224158) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527527676485861384) (lf 864791192335286326) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1049465172316979368) (lf 6125057697579801018376) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490127) (lf 1062963873617641552) (lf 3490127) (lf 3490127))) (node (node (lf 61026049810447) (lf 7600833269868454576168) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523156041) (lf 1144016568390189114) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946281) (lf 738668408241160206) (lf 62129856946281) (lf 62129856946281)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 1080953531370700830) (lf 1335431) (lf 1335431)) (node (lf 7583834161) (lf 8855256902879259574312) (lf 7583834161) (lf 7583834161)) (node (lf 114912858317001) (lf 927847084408291392) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194289) (lf 1071934784022216718) (lf 16175194289) (lf 16175194289))) (node (node (lf 5301985295) (lf 102262634922019) (lf 5301985295) (lf 5301985295)) (node (lf 34638710399019) (lf 837764096744439852) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272277) (lf 8855446078252865290324) (lf 15101272277) (lf 15101272277)) (node (lf 14020088513050675216444) (lf 855774093315112996) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368227) (lf 131954482577520) (lf 1368227) (lf 1368227)) (node (lf 1581241) (lf 1008916274136809518) (lf 1581241) (lf 1581241)) (node (lf 7852564549) (lf 1004417077924724784) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 101166881407024) (lf 3244331) (lf 3244331))) (node (node (lf 102815948431499) (lf 7822284265248361283614) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443753096) (lf 1008906380142968886) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930661) (lf 7674611221371986198536) (lf 68727060930661) (lf 68727060930661)) (node (lf 3514795) (lf 1098992666072973372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 864785697394393132) (lf 1351813) (lf 1351813)) (node (lf 837769598262853778) (lf 864783495753891880) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728707) (lf 1144019866925072448) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 1062942977795899412) (lf 2007157) (lf 2007157))) (node (node (lf 149538950479886) (lf 1080971125838446656) (lf 149538950479886) (lf 149538950479886)) (node (lf 8389107771) (lf 8265060173910305767468) (lf 8389107771) (lf 8389107771)) (node (lf 2056395) (lf 1144046255204171888) (lf 2056395) (lf 2056395)) (node (lf 17114734817) (lf 8781713118765142343716) (lf 17114734817) (lf 17114734817))) (node (node (lf 100616656707719) (lf 774706000413687838) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907571875973) (lf 1008922871206674478) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927751) (lf 122609505796156) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 8560172052492199690288) (lf 3350935) (lf 3350935))) (node (node (lf 59927477755949) (lf 8855355976573503766558) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027432139) (lf 9371810782835944980538) (lf 14027432139) (lf 14027432139)) (node (lf 8855504637150434525356) (lf 936849886690279432) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3162479) (lf 8707908152260916215888) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122313) (lf 123158389325870) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 9371900844932887904296) (lf 1499191) (lf 1499191)) (node (lf 680007) (lf 109959485259848) (lf 680007) (lf 680007)) (node (lf 8523817079) (lf 134148203708436) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282159251) (lf 1144024267454660680) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 1080958476891324460) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 116008006680590) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 9002947947960004640806) (lf 3514795) (lf 3514795))) (node (node (lf 57727112224777) (lf 918821190502826014) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 8264979114614571089974) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820872) (lf 1099008065611399276) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424585) (lf 8707800049377184710706) (lf 3424585) (lf 3424585))) (node (node (lf 61026184060971) (lf 1080950780041494558) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858300559) (lf 9371873833230728282170) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090831) (lf 8707745983091911983112) (lf 132507192090831) (lf 132507192090831)) (lf 3449251))) (node (node (node (lf 1400971) (lf 100066497888310) (lf 1400971) (lf 1400971)) (node (lf 135802505322675) (lf 94566321864748) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827015) (lf 1080976069077368908) (lf 1827015) (lf 1827015)) (node (lf 1693419988130267224) (lf 8781415881189735350308) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10551960982613777399830) (lf 1008922877850550356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551866551) (lf 954865381221548078) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892547) (lf 1062972118612672548) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 936842186350624810) (lf 3408159) (lf 3408159))) (node (node (lf 128105521160357) (lf 819742001653530654) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614601) (lf 8265042165009354391606) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 738665109706276872) (lf 7315742763) (lf 7315742763)) (node (lf 3391829) (lf 1099005864776204392) (lf 3391829) (lf 3391829))) (node (node (lf 61027123585039) (lf 774711502937882664) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412361) (lf 7822320312737077985344) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 828755799454334990) (lf 62129856913457) (lf 62129856913457)) (lf 3473791)))) (node (node (node (node (lf 1597579) (lf 107212987924510) (lf 1597579) (lf 1597579)) (node (lf 132504104607917) (lf 7822257249148155150376) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595529) (lf 8855392024062220468288) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177937) (lf 8560226076996030562318) (lf 16175177937) (lf 16175177937))) (node (node (lf 113810124955783) (lf 107214866972730) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015911276715) (lf 7600923344060025405484) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007709) (lf 1080980466855444564) (lf 1007709) (lf 1007709)) (node (lf 14093884496544902529118) (lf 1062939679261163556) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 95119098552453) (lf 139651063988348) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 1144024264971190318) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1062972119417978928) (lf 15638241477) (lf 15638241477)) (node (lf 3178801) (lf 1062950678941237296) (lf 3178801) (lf 3178801))) (node (node (lf 1053936882281627786) (lf 864777998195752990) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893214411) (lf 1080963974449463350) (lf 13893214411) (lf 13893214411)) (node (lf 68726792429645) (lf 792708305234821128) (lf 68726792429645) (lf 68726792429645)) (node (lf 3228003) (lf 1071986461069115452) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1006706695) (lf 1008900885470511148) (lf 1006706695) (lf 1006706695)) (node (lf 8929061901273685835922) (lf 900812292504485928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 918844283468480584) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389599349) (lf 101167015542804) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 1144019866924613667) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311917) (lf 8265069181109560524844) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389402717) (lf 950356287525617672) (lf 8389402717) (lf 8389402717)) (node (lf 17047617760) (lf 828759099599880230) (lf 17047617760) (lf 17047617760))) (node (node (lf 1035920284480454790) (lf 7379472335485979164702) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7822338331541218279556) (lf 1144030862041055278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 129757338239036) (lf 15638257863) (lf 15638257863)) (node (lf 3473729) (lf 8707800048277673082928) (lf 3473729) (lf 3473729))) (node (node (lf 11879686315) (lf 927828392710619166) (lf 11879686315) (lf 11879686315)) (node (lf 14027432133) (lf 900822188109135930) (lf 14027432133) (lf 14027432133)) (node (lf 1957999) (lf 1098979473275912200) (lf 1957999) (lf 1957999)) (node (lf 3342703) (lf 9003074071839315427408) (lf 3342703) (lf 3342703)))) (node (node (node (lf 335881) (lf 13087211566) (lf 335881) (lf 335881)) (node (lf 11437512780695877238806) (lf 1080956277599633448) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 974919) (lf 8855365009061525962828) (lf 974919) (lf 974919)) (node (lf 8523800679) (lf 1099005860212703252) (lf 8523800679) (lf 8523800679))) (node (node (lf 819742003734659206) (lf 1080976073842098252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576082975) (lf 837769590141796398) (lf 34638576082975) (lf 34638576082975)) (node (lf 1585320401457315920) (lf 14160461844) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408145) (lf 7231916403891613597738) (lf 3408145) (lf 3408145))) (node (node (lf 101716168335525) (lf 1080950779504082974) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 9371783759039157452854) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404841) (lf 6493893499862860808200) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391821) (lf 129754720993340) (lf 3391821) (lf 3391821))) (node (node (lf 34637904994319) (lf 1144001175227400222) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532717199) (lf 954865383906115642) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 9002947931467330224136) (lf 140203773485263) (lf 140203773485263)) (lf 3187075))) (node (node (node (lf 13624500363) (lf 864793387533336634) (lf 13624500363) (lf 13624500363)) (node (lf 7010591510958326464662) (lf 7527091331768779194412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002143725928598) (lf 954876378753957966) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615723) (lf 7674638258362913259556) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671546511) (lf 116559172304980) (lf 10671546511) (lf 10671546511)) (node (lf 1144019871287689374) (lf 102262903357486) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1925283) (lf 1098994318696153126) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 1098971775351881770) (lf 3522847) (lf 3522847))) (node (node (lf 128104984289417) (lf 7379535385880762466334) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455598217) (lf 8265060179407863906358) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 8707601867903835865096) (lf 15906726091) (lf 15906726091)) (node (lf 3539285) (lf 1044939574134423612) (lf 3539285) (lf 3539285))) (node (node (lf 35737416622121) (lf 837761893560336424) (lf 35737416622121) (lf 35737416622121)) (node (lf 7583965263) (lf 900825486912454720) (lf 7583965263) (lf 7583965263)) (node (lf 62129722499121) (lf 792711603769704462) (lf 62129722499121) (lf 62129722499121)) (lf 107212987285534))))))
set_option maxRecDepth 524288 in
private def p32584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27944f4867b057a433289fc9e513ee196c4f984c7091a27e425f84dd0f2a1e5c3ed913d8c7e3f6289dc25101cd44e686f830ca26f12ac86b51358c6e19ca865c6f50566432a3a1c7450e8544ce7ea87950f2e1f6c3218672a17b1e5415990bca263080c186512f8fee1db63e4876ca25b0184074512b8c7e19ca894c5dd069e0e7c1f14fdb8cb63f6a893c6a121ba1372814d029055544962a885991f31448e24885510ce943a626582eb21d11366245840d09b1448621c84b8a23f117c1b6511d8cf6435a868d0d1019e1e6407b86ff8e8a1bfa394c7d70e51446e3c891198fae1bb2855d0ab01ed42f685e8308a22f1f9c3f28698a19b0b4486690d8a14f429c3f750efa1de0c2288ac5dd07c5439626380f109b61e343f880cf05be4392873d0e70de9444e34386850a09444621c86850c69443e37e90bd061544360f78f2ea217134c34482f90d69113621a844c88930cbc2245109898e4342883c0d3218544163a090b101f1440e28d85b4a20310d422450ff8f2e1e5287ecfef01cd43ee06790c280e30d4c23f406f80de002403850f9881e3f2a87bc20313c543d604989e2a1e710cc0658444a1e3081418650ef857a27e2876c68105661a5a875c5d50bb21412874c5c30d4542e626590b8a1cf1fc43c650e58dea03da871c2b70d2d42e626e878d0fe21bd43f790b8a177122421990baa1c30c2486fc795217b1e5c3a04777a17a1dda86ec78d21b71fc43f750d98996198416886a0a1af132c33082e90d41435616a89e2a1a7128434b50d1891e1372867c6a1219b1fbc865c7f10e720c22864c0f10d021334069822d05b60a6c39787e70dee03da863c34f072943163f387e4a187133416480f101ed43063be87970fd61a5a3aac7e70ea91de63eb8778a17f132c33d90a50d421f9485ec7e70fe542ee22280e70dd71ddc3f386eaa17303dc23186a0a16f1a5c26e9001a0021f9285ac095017142ce2558696a1631e5c37e50af8ce642b63ca87970fb542ae18490a98dea429e3f88738a14b19ec34b411d805e0472851c49908954286197844aa13f1254074509d874a3fda84dc0770b79151e2a4854708fd426627f84f3009204fa84bc7db212b1e5c37850938a3a15b2848c57d20f1423e27d85b4a11b15e40f78073032905a62a081692089422e03e83dd21130284843c04d08fd421603981e70329420e03d819ea10305f4113507f823618bc11d474d8f161d3283ec7090e0141ee08d84ed047541e61dd84b8a0ef0d441ca50758a46192a839c17d052541c61dc84b8a0df14f4282506b8bde41aa82ec5ef20b941b61a98022a0d715d42d250698bda15b2833c49908fd364e6d78d928f531f3c3d45065875240f2831c7f10fa1418638b86cf1ca11b2e3658006a0bf162425c4345863e0f0c1a245178636145c21f832c8de703a436cc6d90de541762ba853320b904a608a8128a0bb169427387af0fbe1e6a094c5210251416e08a8128a0b3014423f5057863e0d12822c04f027d1ed609d813d002613cc0d14125822a049236ac6d50f691c263ef8708824704540914ddf83864112091c1a5024536be6d790491adb377c6e282511ad9415608a803b0a5a04a2824c1150a5600dc094470d8a7615b2367c6cf0e191e8e27386d50f4536be8248daf1b8a090c6b65049a09235b2829c5b320a315f42bf84b8a09f0864826c7090fbe1c7a825c0dd05094126824812b0a56377c1288dc48257045401b812aa09304846e282511bbe411e317864a8e2b1f8438a5045822a048e01b8122a08716040cf5041822a002c095503f822a04aa81ec31f007614b41a0503b8d661b1a81cc31f007614b41a15037822a148409247138fbe1c4a81ac49908991d2e3e7874aa06718bc11e5031822a048a817c115007614b4093502d8f661c163e78704a057162c03f81a08f3f1b3c3cf84e6a05301ec2dec587033d16e62dc84eb0b793946088804303ce04ca717c6dd0f071fc437a40a988ca1be43eb8782814f029c00980a89b43275c04a8c8c9b2735ec6e2824d1ad936266c48e2f04a23a726c4c24f04a639426c0c0410a6a04ca0e9c1d31b0236340ec8d9283a736846c481d31b0536860f281d11b41409e03f84b8a04b18bc811c51d0c91408603e84b8a03f0c3480ec7d50fae1cf22b9c7c90eb115c62b984e90ae1406e3138226a033081c0fe8aa4a02f133c21a849708fd40560a781471af9404e2678419073e0f927fcc4d11ff140461c0837308fd403e2c4819e9eeb403c30085ff1ee9403e78e85fb1e3d40362c185e2a0170ab41cbc68d0d1614121c8c39708d60e42804c1150a5a04aa2c1c5850b0612e2803c3a30972160c1f550058f1e400e3f38776a0031f9c3c74fff87360eba3b7c115022e062236bc6d70edd1176231845d0d413ff6268834f073e105c1f24ffb899e10747fcc34f07d13fde1a784cf083a0f927fac39f07893fce3448633047917ae2c381a28bd317ac27985e89fe303a47f7c6f50fe21ba27f6c66905fd3fae3508fe98dfa1e5c3fc4fe788fe19ac2824fe5833e16242c584b89fc714cc2bc85ce9fc303540814fdf8a3a15aa7eec2af06113f6e116825c9fb312543394fd78bea17c47cc4fd5898e120c25d84dc9fa7034c07b4fd1897a10241d74fcf898e104c24784de9f9b12f426384091f97123c26c4fc980f212e27e3c10d0239) (ReplayFast.packedGroup 6 0x1c463eb87108ebf1f5c3ea47518fce1d423a9c7e70ebd1c763f3871c8e6f1fc43a9472d8fe21cb2369c7370da51e6e39b87be8f171cdc3d6474f8e6e1d3a1a6c78b06991dce3c587728db71e2c36d44e78fbe139a365c7df0d951e263ef87b689cf1e6c27347878f42139a3c2c79d09cd12b63c484ac8ea71e1425647518f0e12b21a6c75106991b4e3a9834c800f1b4c00346cd8d9a001a8d1c65713e71a0c07889f2826b043c09a44d9898e13628d0c51d0c95467e06980f7899a03da8cec48f09b7131c26d519b803608f2224c49908911a9626586a4a32f196c7ec50a3886a428a28bc02d0a2d4236088908ca10704648415045822e411284dc119213540ce08d9032a01f04648074ff382363fca2f5c1190bd50cf618f833c86870c7c1a14635887218d2060c43b0181049e08a81268283045c0a04143822e050a0cdc119033504fe08b813e827b045c09e413b822e04ea227c435089d112e21a844a874f0c8c1d3433f863e0cfa1a0c31f06810f9626883e4834704640d1419d823206720d0c1190341067e08c819e87cf13441f343e389a20f8a1f4c4d107d10fae26883ea8d6b134c35a4d7b9b5e35ea11ec11b047908fe08d823e8477046c11d4237823608da11cc11b0471444617a9156a057198c8884169822e05a27f0c11920551bc626a8fe089bb13741148aa70de2017c24a8aa90d6e18fc55591970cae454a378caa704522a942a9805f092a46643ed87970de2465e083919701d1466633b863f1551040e26a8102a32f033c49e51958196039a882c4d32209464e1a8847ea3230c9c1b5518f81ea12a41e64fcb891e131c074911b1f951bce3798798a313017c07147958f0219ca376c03100d113765538aa3155212fc31f8229091e131c26e87950f221e5c3eb87db0dda46228c6c51d0c92462e27a856ca2e712fc33d865722e5462633984632229456e065915aa30f13441a7847ea30b094c74651838e5e1bda8c0c325071d45fe3f587658f2e1d928bec77d0fd51d561a48fff06d61d543af47598f92117c3ac836ca2f7131c26e5173891a45ca8bcc2810d2d3fae0678feaa2ef03a484b8674a2eb10641e251738dea1a5a8b8c7d30cdd45be26680cf01ed45b62068606a2d744640745169a14e0c323abc7d70ead459e88d80e2a297132c341914a8fdf1fc426587ef0d4145968568674a2c7446407150b9a172115422989eca2c310ec23f515f8b8a29a28aec65b0ce9110e2198442a2b7190c85d5149899a45228acc4b308fd45561a4836ca28b1d9c36e46d1800e1e2c36850d1899a43422dec1190b7944a606780e6a22b017c0744fd3899a0ba47e9510587da0ff42048a9f22522a7287bc09314d143d626682e51fa543be1a79114a08715cc377477d8f2e1df23a2c0bb0dcf1d1437347678fe21d9a075c1192085038e075845501c5433e3928738a187446439e4449886a1122850c435214142de3cc90ab8e860c3a3e3c7c90f8d27d633489f5221542a639c830ca053107c7fc4feb8d02195c4f947e5899a42aa37ac67305030a043f242298dea042411449fb8592033c18490a9218527e626682030126441418549e99fba4544490d0c50e7508a64f4892113f61bd435b89f9045243dc14989f7857a3c5a4fac68905ee40a48ab49218dea042449049f385c627b62658fea93cf12548a2492193ee27a432b84cb0dea041c49082d7019e45543f8873921dd278e4f786729047132c86746f593e6208c4fb848d098e27e425f84dd0f1a1fc437a89e313ce041449080cf01e242da4f1c9e313f6134c41186890d7227d418c831713e627dc24684c713f212fc26e87950f2e1f6c3c787e70fca1e343f886f50c7e041449080cf21ea03d433b84ab0d2617f44f649e393e627dc24688230cae041449080cf13c61bf626382eb0126455407d87f10dfa1e343cb84dd0ff2127c350515789aa036c081514d873e12e2411c9f713e627a441189e713f2435615989e58d0218fc4f5482393ca435433484d3229a27dc4f989e9091a131c41186890d6a0aac2c389f90d9212fc15e85d909ba278c0cf8795002601ec3cb813f0e820c2418781df03b237ca86ac9fb13e627a486a89f70cae12348ab513ba27619ca899c48d226545364f989e913ca0b0c8ac89fb05f60bdc49089e713c603c4263809301f2453437a515993e627dc24682c30cae455e4fc9127898e12fc33d9126a2ab1bd43f780f709561a824f6c9e31242024c6868dfd0972029c1cf83d713da102478d5153a12e19ca140c7e70fa509fe13f847d05014546340863f21c5447e88f866e9fd73fac07b514f85660c228a6c7f10e723f728a5c6570596433a8a4c0f7228f42a41865143a14e0c2a85bd0f501e927c62f7869293df400c3e949eb898e123425f90b693cb27e44f789f713ca196c8a18921099a034c08489f3091a12fc26e87950f221e5c3eb87db0dda19cc07486370c7a01844f889eb206b10d481a514581ce425c7ec5143820a27ba8a0c25d0e4f0a6c393872f8fce1cba89fc433064e1102883c0310115418e831825c8e4b1fc439250cd8fa619ca831d0630e491e0686d87d088cb1fc43c08464a197198c333850493df27944f4913f099e041c148892113f243344fd90cb13ce1a2427186b713ea08a410b8f1b1a1a0ffc20584b913de0e7c4f650cb859e432c88350cd93f2)) (q (ReplayFast.packedGroup 6 0x13228f0c76d0df501c60268070a033123c0659018a3bf039c8d3c4630ce546662a683928dd71bac0715181894e1a7a8afc4ab0d4144de7e4808aa20b1e0c86d8fd3a26e3f4a87bc6430196279a850c5051eaf0e8c2eb83e29cb715d4284855b14d3169c49ec79d0f4d13768828107127a13745348aa89a9719ec555c6570d3d29a655380cf0d6e2aac33d8657153e29a2552c2a509712a7e04982eb01f620e67f486a0906f435c3c091968f4347cc84b915c89bb2a945549105099e2a7c5508435092e2a9c36084950c7e137454d806108221e848fb8a7d0cd2352a26ed105153e2a8424b8aa521422a742058aa9153e2a84882849721422a742628aa50b3216e4553863f0d82041c49e80cf09ba20dc41c90f7011a457c8cb8a7d1cb6428c0338497086a133c3348d8106660e141ba901701ae008c03e84b922261aac09c854a9cb72a9c554863f0b722a9454e85991f7e125472d91a72331396e5548aa5153a16642dc8333066a396c325903f0c5e3abc1238f56a2bf1f443e98783218a387e07a84ab0d25352e6c091de953f4414083893d154a2aa426e8d4b0822102c1ff8a9b153a2a7c24d834f1ffa2a9c3608e1f00ca408604180a09c3f18f42618489019e46041c78a7d064a47fc2204d4b9552130c2449105020e24f40678aa5099e137441b8839154e18f470f8a9d0b7216648f08d4b09361b0487b915f008a015c03391f714fa19a48ff8441064a029c1a79187071a035c2b385610046444c81050f7a1ee388270fcaa9154e18f421e893d23f62a6c03087a11c3e48160229203806201aa70fcaa5154e2a6c2a890f71c4a387c28e8fdf240313d432451fb95522a9c31e84c30912033c36091fb22be015c8fb8a7d23fe43ca8afc08d093618f455284c30912033c8c08a7d23fe1104192838f234e0d1c1a79199153e1f448af876707a147fe334808d0eea1e0c07d80f5058603c4545868905561ad48fec07b0b7947ee5548aa70c7a10f47fe8a9f012a193471251f98df21dac26451f7a3e6425c8cb5181891210cc06784cd0cb6465c3e887d308ca400c1a39181088147c623080e8a3df00c4045801300d5478e32b86a0a3b30d3c8ec91e2a3d718dc22643df8b060f7c1d351d1869e0f92882c10b1546123c55484bf0d92441454e840909b61e443cc875f22321b9c553906b23a22a6c03091f323e229f28e8caa9154612fc247840909b61e443af8aa720d61e343b384d509ba15a48e88aa1086a126431f919714fa47bc081808d23c611fc33486c2a3a312fc247840909b61e6437387910ebe46948e88a7d064a47bc1c8810323cf015c8f451e3868e0d3c8f151058d922a8c55484bf091e479c20783fd15362a7c882839f069e2aac1f1867b0b7e45ec3c690db0d3e195c55351e78d922a8c55484bf0216123c26d87910f321d7c37391eb15422a9c83591e7011a47d454d8061016947d624c90a0a3cf2a9c5518aa9097e123c26d879122321d7c8f38a9b00c2040c8f78a7d23e70344074506b81b618fc83551e7954e112431b919723ce29f28f5caa3155212fc24784db0f321b9c3c8875f154e469453e80db23d62a6c03091f1a3de47a408151ef85860bec55591ed8cae449a8f5caa3091e2aa455391d1064a12fc26d87910ebe469453e87990dce13742b4839100ae479c8f4c08d0169479e06d810305f61b0a8f2c34907991e163c287a6a3c746ec54f51e1887a2a7454d8061064e1e847d78035067d477e7f2806aa3bb18f488fc551223d1e8653482250f4236928edc5230b69476654f809714d1475e1d084b88fcf03743f351d5a16203ea8e9c7830f1a45ea8e8c4bb0c7a3f54802d0050881473e3c180f4a39b1c947ed5019897640628e5c3d1225e1a8a8e4c44320061e3c26d46d78dae1f2a8e3c0d50045471632b91c38cf61a828e0c5990c0946fe24784dea37b14a41a049ef93de1102328c39f07c5193632884ed0c994336244863d0986111485d900308c643321adc65b091210cc31e84c3232e1f443e9846520060d6c22051bb87360f328dcc4a9079946de2878fc6a033136c3c79003203146d626d9005088946ce06a80c0a36315140a151af8aea46b63688786a357147c1a051a98bde0f2a8d3c54d0aa20e4454d40e58dd60392825c1372095396e5528aa9153a16e42cc8e5aa34b18f48cb518fa31e03a2804c03b2011463e88c90f8a30b154433b50f98f22137a877c0f50f0643963c684dea10b0e6c1e5506ba32e29f280cc6430889405633d90e8a00f147c19e4feb869e0e327f2c0350895360606e87f1809611fa3f3c0d700451326264918e8fc304647f247df81e23faa3ebc48f21c91f5626890068f9f09448c247c9883e43ba3dfc4c721f1047628c811c8f6b04643da47b78a1241aa3d8c10f21091eb60a690148f43080c80c479782a2360207cc4cd01f104be087812e89bf131c26f4133821e04ca098c10f026106560888194832704440c9432986360ca2195c31b06550cb618d832c879b13241e6444588661112220c43308811a8626586a081fb133407e40f5899a03d207dc4cd01f51a8e26586a28d3f132c34f46a789961a9a1e9c4c907a50f4626483d0879713241e543cf89920f3a372c7970dc91d6e3cb875a8d9b1f3c36647858fc21e123a4c7e10e911c0e3f087028f3b1f843d847638f921d8a371c7c90dc5) (ReplayFast.packedGroup 6 0x3dbc78d85fd1ed916de2c08527038a16da730c65725cd360e1ac856a9adf360c0aa814f02b235ba6c1ce6102ae052c6c14e619cc235ca990d3211df23a740d38f2aa6434c840d481b31ce54c8674081ad1dc54c7e0a5814f1cf54c76486855111914c6e1e0842ca633005c00c90caa62f149c09351b5890646d298ac6e70f3139860a88e60a2cb12342a9916522f54c4e0b89030a6231514916530f8a7a19b2986c48d22f54c2e1e79309893a136a983c56925354c1625e84da813b027c04e8022a60718dc2245301891e103c03084df223647ca97fc7911f99001e003832a8f0b1e142ad52fd822e04540c352fb8076112a97cc1430cce151435a52f781a6196c24682e913db27b493ed27d22f547ae3af91eaa5eb043c089825ea087126494d436f892a154403080e920860dba979c49501cd1e8624a87a0a3d747ac8cb41bb841e166c0dd52f18c5e41d2977c64b0a52112a976c65b092a487489ac6f90ebe44d2975c56907294ba633d92e78ce61e0434f52e58a8e050a971c3a500454b8624c8394a5bf030401152dd8072112a957c037255d4b6e3408696a5b301d405252d78ab64b563c58706a5a712dc1e252d188de11ec1c9464f89f6193a967d17b0f221d7c88c913aa24f198489350c9856e4322966d24506511c9e07882b70d021c9a965d0af22f54b261ec842ca54b0fc47edc39b079d1cae7ed872b243942ee06590baa38f034495240d981b2471a393c22d05b61c9c7ed49e38c7a278a963c5990d021a624f1c9e308813f6e0698fdaa51b032c946472ba1621caa941d28301f94b16262929ca58718fc8cfc681056e27aa85dc4c3217543f606990fd233d430686084448e471a1c35a4255888a1c8c12a47798912130c3238a9d0ef21fa487152c18b461a6294ec63f25394afe0d381b503663bea95ec1ad035e3cb295dc52b207d4a4694880e6a573033c87e916ea56f127c8bd52b589821112959c53f0a7a11fa958c48f19314abe29381cd207d4ab606880e6a557190c260921088870c9c22148378cf618fc41b47958c7e19ec3ca86a0a55319cc85684daa54f195c32d8b9aa52f125494b52a5819e25da946c4c325194a8e0e380ea93db128424f89eca5430664282477d8c7a130c90847238efa1c8a94fc06117854a7637a9150a5370d3c20f8394a533104c8ce5297897e18fc928d25122f54a5619a90a295af2b5c1c652938daa169a948d1190f223f52947c63d0ce54a36068864721754a2e86286f68e9f002c03540078e9e001a944c2070b86181a943c06500454a1610380b88f0f13740848786a50747841e852818d060b84350527f80ee067a93ed1050f1949c612e87250dd1495620d83e6a48f01243764ad7806a415a550c32309711e1e923878709ba04145508ad3128a2b5456880cf0cae19ec9384aa189ba041456b89431542252a56bc0cf15ae49545644ad7819e2a8456e8ad90cae1bf453b4787a48e1e1c26e8ad70d722b3a56bd27d15421ae456b527d8d722b1a93dd1a5215a3f5293cc2eb24c149de25d84daa4eb17741f1478789ba04243c352739fd21a92938ca9f14e149be31e91f6a4db081c04980b8a4d74874533526988fa040a933c0611f951e8603085510f4149961178022a4c70b94930c09301f5497e16d80f10f1a1e0c8cf5255959a195c92a525d8b1601fc0cf525b8e561ca485892598fea3f4a85cc0f105c61a0c85c52578cae19ca92ac6fd14dd494e2b085670a091b4e3698006a4a342b48cb478789ba0c5c3c38acb24a20c643268f23040e29ba928c63f15911e1e3c38ad30826406456c4787a48e1e1a871c68121c51e1e550864701962a743bf90030db21f4c8ef8ad08e9b1e1c3a68328a49f1a24154524d80be492c3ed909501d1492e2a98676a433025490c83cea493025405a520f81e2483a848c3a121220f12923c489091e2b1287bc65b01a243da550caa11fa949163a787068bbf17842ef8504a48714941a05241812a479291fc6810e6d487e90f80f4a47b13d4325523ba1fe45ea91cc62d0c9548de34486b4a46b11e41ca5233869e0f8a551c59915460eb2918c039067d48be01c8529068542161a49084a39312ec2418401064e4722916c04f028547ee1a491fa9feb106c7fa522b85ee1ad23d1c0070cb219543d15229a1ce136a913c3d10156181a912c2310c69488e33091c2a3bb1d5c3af91dca44314b482b521f88c20f3290ec2db01e2467a90dc3d1079e118490cc4a901e9485e1a7842c9fb70b6c7ed521580920612909c3250c6e4402908c9e30889483e171916ea41300e41a0517da2fa1a4a8fcd11923f147c603a808aa3a3107c8e851d98692025483591f881cb0394222506b8eae0db2554c0cb01ca2a72553c3b31547129c3494aa18f1e400c54ec4c3241d2a6e192844a9517124c31b844f064a29f68f8836a8a9704e4335854a89bb137427183ed1546123c26f879122321e3c862810b2412185455484bf153a2a6c0308aa70d8647cc53e8669221645445454a9d95524844550843509ba0fb42718aa3091e137c3c8875f0f1a1d9c08584d52412109424c8a9d154e1b0c835863f232e29f433491d908fd484655484dd09c62a8c25d83ed091e137c3c79003241f032c3238444a41b19a417d86b4a41702340815135a26a1132904c4dd09c61b22903c04500d547fe06791fb812a))) (q (q (ReplayFast.packedGroup 6 0x12348bd879122321d7c3c790c50752033c074863f22a2501402b86730ce22d645c686530cae153421a8ba109a61a241788fc9055612e435a8319062e102450b858b074e0f540c68f730a56070c0954a17942e033c9dd54238092050aa0ed0c50ea613142d18aa6996f2764655848d019e3f343c687910f061c9488c8cb7173e50140748ca1283a0bbc0308c5528431264851844d0666507e91c864b04620aa2a0ecbeb19e60b7c5a54cb7819e196c97b921d196e2fac178924f045609741728b4aa83740f4227541988124c12a0bc49501d219d402b854d03150a760c8829ca82b4e343505413895603e2a08c2af22954d7e06789f296bf0b3c1648b5ea5cf4d7c973898ea81f03c415989f8a81b0af418487e50e7612aca05d0c5281127ee15989faa8130af431f8696a80f0b548b491c48daf17149ff86d70c095016955846322b5500e10286570b860b549c75401881617149ff86d723814ffe2e28fdaa7fb248418553fb8012002c05053f98936107486353f789c63df29fac09305a6451c07d53f389c63d929f8c211041608a29f7c39b012a03d48f083cca19f0c34867825ca7db248418753e1855e27ea89dc0cf0cae0b5c89d878321b64f829f5c2bb04160c3a87ec0cf05ae1fbc8e287f50ff24464858909f015603ea86bc0d101ce43f437484ab21b6435a9f4c4e31e854f9e07882c922914f962718f3ea2771ce489d8308a2b713048ad513b892a1f44374913a8fdf195c16b830d22921ce425587eea50f494c24d841d069e0e341ca8035250d4f8e31f85990d294f8616b93dfa3c612ac8b753dd859645a49cf53db89c63ca29ecc4e31f254f5e2718f1a9fdf0b240678cf31fde427a9eac4950ce945de24a9176a7a7138c7ad428185021a4a9e8c55f0aca444a9e7ce83257a3b926fdc63f0c86308a6f8ce151be206b46fd53cd864210dc23f53cb8b3a18129e4c4eb09e615ba9e3cf271e6210fc71c52e785924b9a9e2c395071e4f0e28f905699ab0114018806c99a73354669847ea7833f6c36b86068ce319c42298676a17f195c262863f057a42fa9dfc6a5247f44bc7ed49ef8982121c2a8832713de19da740c0f1247d200e2438e809003200440180228c9f13ac32753bd8cd2198c11d52ab892a032c95544438982110a973c2c5059625ea7bacf7525cd4ba632b92e8a177191c85d52c7898a4b1a554c48915514eee24a9114a3ef12548fb524b892a492a8c2c48b230927e616989f885bb0b4416e536b85d64daa8dac4bb23694cd62c09334a57b069c95e52b1892a4ac2931c0d324c5457624a915ca77312548f9434d863a0d329dbc67b21b14c4e0199312a76b01ec0cd4a9d89122a723e4c4d30f910476086811ca767125c225539f8d060b2c8f1473385361ccc39790b10fe64e7a971d10f01f113661f483e706ae4b8a206c4d9081a1e4c3e38608a0cf10d483353b181b6040c9d7c435275b12e41efc07d07bd1bd632b86f521494a160309284a7430c7c28084ef27414eae1cd932e90930b1c1628848a7533c2c79f81a91f254e9e321863f1205430632390c09f8b0bc49274d6f8ad635bc7e253a5a18a1a4a8bac31f064645d29d1c49722014e863259100a63b1a3c25c4fb9890a124447d4e818c7a1112733cfb71e7a17cc7dc4d8b8bca0faa6b7d31d12111eb66b78e810f5a399c0a98d8aa73f03c417186a1273b118c07b539ba64a073a761c323064249d2740cd6f1b4e3a040a48ec2a73305cc81b539781b60a128bec65722651116261917d0889470620591c09fd7107c7f5469b841e4e5a34ac695093e1a6a9cbc59b0c094e3624f84ab21a133a63fd86a299cb33a49c68d09036633929c6c1a9271933a66888ce9035a34029c5c0090026022a67bd38b19ee06cc0dc8d1e99ef33a40db8cf6868b00e42928344a72b301c2028bf8a6371344267931aa72721844318504a723025c4e052a3823604641564cc180ee4a8a3cbc10f0f2d32f665e8cc0a71f0c3485386a4a71b069c676538b9a7e34440da8ceca62f00dc98b538980ee066a9c3c57903254e1618082a8a70713540855381a0fa04ba679c0f122dd049e29081790066049a667c7890f4932f665e8ccf02a633ca65ec15519794dfe1c4806c998333a466081571a354d669ac89a0a6fb0b8c5a9537b8aee06528bbc0cf22ed32f60ac8cbca6f3170459953778a8a04f29bac04f02754dce1758bb6a6e30254597536f812a2c1a9b6c5750b4d4dae16b82e915c14da61e48fe2a6cf012409f5365809204ea9b1c0490a8204fa9b0c4bf21714d7e16b82d10596259a9aec4d3099e1b1216ec2e905ba25f29adc04126914d6616d8bb6a6af059c02493558a8a04fa09ac04102694d4e380870902614d462bc8194a69f17dc9a6c5330ab54d2e02181f5269314e40995347812a2cd22d5c5ab0a094d1603a80a2a68701ec2f5534187fa104c5275277890649da99fc55b267b1e2c387533b8bda17a212dc5452089096612d846304b14ce60aa81571b394cde0138fc6a66b149c0e285baa05b40b42d3533386fe40f271fd3331c7e093474353338486090471453318b921a8a997c34907ee0f327a7ce491d1e091c7a7532d8af616ca995c5db06aa0f8a994c39f083616b419c83c4a4930fd492453278916137a82ec50920b94be602792f8a64b01dc0d15323806a147c1c28340a5cf) (ReplayFast.packedGroup 6 0x501464e49f3a06a428c199917c92df18fc067849512de2ddc03080e90db21f7433986b9254d25bea028b8b206a428c19992390c9618bc067849513e62d5c35c896e93e71ae41548b9b254e0b0c3ca496f97364a9c4f944c797ce195c33d8a9f15f10d7e54f8ae6869b0d341af84c71f9a1e443af91970c7e467c4d644c7891a4a5ca0a90350c6e25ba1afc34d06be04e2251c65b27610d7e625848d1f9a1e4488c93b90ebe457432d80d30f1a1e3c3a98783097a131c94b925108020d7c1b2846509460eba928d2631639312e7e687910ebe465c31b9035091a12f493e92970d722f5a4b7c4bd24a1235e9dd8a26869b0d3409c896f11ae123425e89ad0802136c3c8875f2232312c339919f891a12f420084db0f2244643ab919e98971234625519fa82a32b60308a8a91af0d3409c896f0d72123425e88d70802136c3c8875f223218fc3398c4b88c644b246bc48d135e3f3431f919e873b0e740c6467585be2d421a6c139195a25bc62588d70d723f343c89119019e123407480611f9a1e443af848d18b6195c33986750c6e50941a64fcb85be33ca46bc48d1f9a1e4488c80cf01d21d7c3c790c5097a18fc87186730cae1ae494f806105de3f343c891190f1e033c46d88d708124eeca0e8a41156a0a249324c4b9f9a1e4488c80cf091a03a4a028c4b00c23122625cfcd0f224464067848d01d250143af863f0ce61ae432b8061189532b64b78fcd0f221d7c067848d097a10247e58cad253701845bd4cad8c7e19cc32b86b900c22df25aad00121c525be5aa896f253640d485183330d7218dc8be8cad091a27847e6919f8cae42ba656c637091a12f435c8cad233e263a94dd29b282b50bc4e5529b8d7218fc24684bd22f650143c889cd0ebe495a4b7c48d097a10247e690190f1e1e444b887530ebe446424c9035214618dc19286730ce2118c2a680e900ae4a6c7ff896e9fa31f9c8c34c838c7e50b48714bd7a80a329a5aacb551906126481a90a3066645f431b848d019e3f343c687910f061d9c3af911917ae03a4339867100ae117c32b854d25361ae464a840923fd2f5e7e6879122321d7c3c790c50f1a1d9c3c180cf0c6e123425e86b91fa2438c07486730ce2015c22f854d081247fc94d8bd69fa33f447e6517d85de507a641cb551906033ca1b8fcd0f1a436c32b941505d645f459e54378d72456c6534c838c7e3f347e886b90c9a3f343c891190ebe1e3c801878d0ece1e0c067848d08124eec54e867314ae117c14491ff1ee6107c6415265810a02043f394370ca6412c9328282a86f3f343c8875f276312343394fd18f221d7c246925696ab4ec424c903521460c9419994370c6e12f4246917b0f1e1d4c3c687831fa22d5467982df15d93f4632592390c5e3f42a1bc637097a12348bd878f218a1d4c3c687830c9648e431790e31fa22d5606784bd091a45ec3c891190ebe1e343b38783081203a4339867100ae117c2a6929b23fe2d527e8c2a9058645bc2548fd0a7634ec45c8942f881240629d8c4bd091a45ec31f87910ebe1e3c801848d24ae2a7435c8b92a42b1a049d847bd8b5214121ced21500d50d3625e917b0f1a436ca0a82eb019e1e3c3a98783098e10247e88fff0952129c251839d01ea1a7c23280910a660d343de85cea7630ae496052cb8b460eca619c0cf24c104e609c8105184e30cc5fd84bd080201849658c1f091a136c3c891190eae1d7c7e58a8b234d4b2e24684bd0802136c3c88757064e0dac2308fca986704e40828c2718662dac32d848d097a4aac60f90350c6e4942619c139020a309c24684bd09aa0ea48bd94050f22307c3af9035214618dc29486730ca6195c61982fb24724ec435a5217891a45ec3c8875f2232477a88ec393242e0e42802d2631619379e1cc83ae827304e43644cb78cb619ca51ec04900d91d163cc84090e89276e2008327200a136a393d26315f504e665b84c50272273c24a872712ea18fc51e89db195b195c9654c978a56192a51ec2f30c7e125426283a922f650143c78791138e43143af911922a219cc4c48463062e28f2393c9cf252e32da09cccb7027212543938cad0cae1e541758b408e4f32dc3938b95019e456c64b911d1bce2f8288ec4c522a250bc3f14de7886a0bcca1586890556134c334923707521f845a093af01260bcc34482ab062e379c0e18e05049a37b2393c63f019e196c393919717c21f4439290db223a32b434482f1055208ac12e82e5168150be3c1942f19e550d635a84b707ce0fac1a78430a867148ca18d32d0e4616caa17c2df1681285e21a84d30fc104e665b8139142d50b63f182e321b64712a15c4d30d12409c155413982721afaa14c63f24ad5096192844e9127168c34a4139898a12348bd878f218a4544a128317086a19a417984d3019e1314246917b0f2244643af878d0ece1e0c3c783a9147a2254449863f08124eec339867101d25074511845f0a9a015c0308a95043647fc0c6818b177a2f44090811f027212648899187284f3f243f34a3d886a19a42698689249e48dc15584b9023608bc2c3807706460e9c1ed819f010a008c3f3904b20ce03a49dd806114795096a1383172849509ea028bdaa84b18fc326866905e60ea491b8b390812024c70592c91ee52ce6a028b38942f32dc262848d22f61e443af8a171743196c8954a17898a)) (q (ReplayFast.packedGroup 6 0x2bba460c5690c5122fe31f84c5019e12546419151253a22fc46092158fd61fa432c8655212a1d7c27380e9277619dc3d280610ab53fde90a84c5019e1254962869308b2195c3f187eb176e1e0c740909501e203d41cc839b01d2023460d80611fee3002860c0cb2181200e0658802a42b19ec3408bb6a04f409c3f04a59898a48520ffc1ff1682084c50341ff83fe081452c51178c7a1a5a87ac73b0956445a859c2cf019e039c87a83089a93352485950f58cb6033c87a8251048a49c497950f58cb6033c8cb945f288542ce85980cf21ea51bc9458b44a1eb0b4c1678ae6a167033c24a827716d230ac32d84c50c7e19cc3e887d30f061c948628b0b05ca09744f390f5048642ca945c20327e9352613b86c91a924a2c89d9405019e4f7ca378c9b196610d426982f70cd21a2491b85830bba51d2a37c4c528194f7e89d940507520b0c1698b47166e134c3348689246e10d425c85d50bba51ca6a4c2770d9235249454e1d8f06436c9ef4d49892a09dc1d48c2b0c7e51bc2638c2d09a60bdc3348689246e17542ee8b0b18260264a3a864d1c3a35249d65475875210d403cc4b900f20e9aa37c27718560b0ca378669246e16fc2ea85dd1616304c1cd809928ea30749558a9d08be1dd4a3bc76707a551d634484d305860ea421a84b928e750ac1d3546f985a0bac58540e78cb6125439c873d0e4a1d7c88c825d232e092c073528b84ee4a2c13b946ea8e313c4281864aa8df51bc16982c915f151bea388baea51751bc262928aa8e30b7c5855033802a04dc06e9033050d4a2e31f9471175e33cc94590e2a47b13a491e5471819e50327e8cfd1074d38fe71f8e8d1e9a091c722546f97ca4f84615546d89de1404325546b82860d542a283ea8283151c0a0546989de13dc2b6531d8a0213f4191931c8ad713bc27b856a9b1713dc19084fd0646362a27cc4f109f215b2908c4872421519e004808aa8cb0fac30a83e4a8c701d4a2d50d7a1ae2e6aa30c1c10b71517e1219062a8bb0724989545b808a0282a2cc28504fe199411e4277821209da910c03b2441457e27584f30ad90cee33987d10f06436c8af916e84ef09dc19d9453a80a326a1dac07501410cee0848277060603cc1a683b5075218dc227903528a60cec9045457889e40d4a1c9208a8ab0e74032818ca8a718dc227903524a20d04627851f0aa236221dac109076951460678a9e827b04ec09e80530a8d3dee24b844d237a4eca7bbcf7b1e4617f47bb4f718be63dc2a23c07f03453a561208e94876b0ed418180f3069a10d413b944705e21a24a1582ab092a033c205924d142e297410d81c3168a024c10380b70dba1b843c1875f2232498c33880e91732153402b82890319511e18180f3121e0d32645c18d24a65142487c5ed0d7d0ed6487830301e60d3413b8be5092a033c395924d17320a2452e43b1876212741da490f991609dc18180f3069a514c488890f17ca1254067872b249a511c5cc8a5d287a0bcc334945515a6515c08f81210c96020431787e70505515e10d939aa8ab167410783191e3d514e2f683a9285a511a645c2771915511e81a9446a8a306340c185411fbd46ae1be91aaa89f1a241554f799e3e3de42fc8f6ea89b024ca25c207016d5126927942b0236008aa23c5ed075210c42058f72a88b0d4c0328392a887033c4f3543d89d613ec325542f812a0f32a16d42f20e9508e02280688b6f1cb414d427782120c5ca1e830301e60d3413b942d07520c4c2db85990c7e3dea2dbc6bf28461a2415585b70c7e3934a20cf63287f093474a54238c7e39347b180cb056e2f620c2c18528460632a1ec2770c9950de0df929ea33f14a401c90569c9750bc8cf42778212392a13ac27704ea11fa7a8c4690971392e18b942d0d7e0c0c079834d06260ea4a1b85991ebe392c31f8243049a3dec7a88e93287718bc64b5437a87216cc3439436a873148c292844ea86f50bc325932d089a11b435a542f89da13ec2d9542d860603cc2f6810906993a062668e80a8370d4c1ca541789324c1aa0ac3f126094ec617484c6a5df149c81f52c5850219ca94fc0770115499688c9128a4b7065c1554c83898a320a8a9c5a305821a5241bc4e920b51e56295905a898f195c3ca434d82720d34263883713a6454c24a865b0f2a0b9c4ae5259892a196c9624837898e0d3441b8138a4a340d4a0d519f8a46192286bc2e5168d20de35c8837092a034c32d8cb305d2435c92d917d04ba1d7c1259196906f1ae441b863f232e1f443c19263168d45f637c925893e70d5c1f546f5825a505a263c34d0272131c4b984950dea261c35c89d50cae4aac4e289f3134e101403089d30cae18fc97486730fb21b8c05d80b503c6257237ac9d3092a131431f82b70dea454e35c89d4898f0d3409c84c717321ae46458cb30cae4aac0678495193627cc627840500c203a437786e3016a024c5a24c8b99662f944b7c65726bd131e263896e8e6f13441a79066898f131c35c87370cf6195c0678495153e2c5c030863f1897454c07447dfa5de113239bc0cf092a3144202806101d21bbc37180b501262d1a263cc4b098e1f7c35c868101e213140678495099a454494e87e308b21e0c39b80f507320e6c04691d11915131e06786b9098d312e35c89f3189627cc31f8657092a19cc3e890db238a0baca028b369897) (q (ReplayFast.packedGroup 6 0x1bfc07a54b398020bac58154b185b64342a57c4f30b6952b63fa875f0cdd52ae25f848d01e60d342cc840709b622ec3c754a989fe16d2a53c2df16493fc60678ff101e952161609484a94b0ae434c50c189864302843c051210d434625f90d0a947189436454a1808a008aa4fc487251d27be31e89ee95471314551549d840629da95bd2b723c5526e50d92f714b9452616780d32291526671780b8a92f025459947598eb203e2a4ac4c3292718f48765491840602e2a47c2d315bd523619c844ea9171d0c185413f8a8e04fa0cbc19705595226105830aa90f430c18754858b361a52a41c04f0141443e88780f6a10b0fbc8425481891a51d2a3fc2af17c951f623884b8a7fb0acc34093fd0d2d4b8e10b809525c5112658e8b2908922cf2a3dc4b724720ce429183c4a8f3129c24e9408a8eb12fc8bd52a9891a4aa29f4d3e90d9151ce39e875f0ce151be16982cf15d9492e9458b288427492c1099461a1561f72a2fc0cb2199510e06790baa81b0af431f83090e7a1d7c8d3940d09421f928d3c455234d502e06780f4a80f131434c84a707592ce622a8b3886d31544248875f06d2117c89151bb87e246eaa02c5dd27c54df6174937ca1670c9c859487d873621f29fac203162d42ce24384c108812d0685984b8965b2d042ee8b2ca32719ac8c95213812a0e6c90953ef83864a7a9f6c1a5226d4fa6361861527c719a417b9236a7bf17ec338433d8a4a0cf29c2c3271f1d4b0626282bf258149c626290eca48318fc3218c9a9a93118c07d427784ee0dbc6a44c11a07a30441a0521381f6478443e501fa03e19ca89ac2031c0142ce344942b05563ffe2c583a69f7f085c187475187ea3ffa22dc3970971115e04a839b098a133407882c90d0203e422b86f708b61d4259cc75f234d2a9e1019406916b025405b487d87ea0f323b4c405073649021b7c76916720dbc8598217019e4a2c89a8aec86df1da459c82170816033c945836f10fa2a9c17b86b70d120ea445a82ab09c63efca028b3c9f7f19341d485990c7e4fa4a308fbe96731da4553836f0d6e21f459c80cf2516484a59cc0cf25161adc1d488b516710dbe5538769019e4a2c1b75213a1662ba21b7c3a92426085c70e927106de425c31f8b3ca4e344d458e52138d6e0ea470e8b38a0db3c5c0df8eea84cb099423f5005892e1132625cd431a4206dc6ab4bd789360d3c20e838e954f1da489d876910fa2f5c62580cf25162a9a7e8c32120d9353610682bb061d320e20280ba97af1da49098c8322762f5a641c0cf251643f45534c118a4a073a59fc0cf24e1224e15f8892954f501459f48bb8ea6431455347698ed221f445d8c110d6e033c24a83a9190619346fd840b249a353414784e31ee5353634492a3099e19a417b86b5249e0aac2c38231045e138c6a684b928564eb419183a7250e38940498a008ed321f445d849b18221adc1d488b51fa20a3c35b849b200a10749c291eb0df2498c2058b110ed22c1a9c2c40b16de1da45b2500588164e148f586f924c60ea48028b10a70b0ea45b790058c7e16647b9942d1edd3f465b591eb0df2401245ac689099e10d425c8323252a4a8c24d866905ee22d435a942b0556161c1d34e238dba02e2612c4e31c451b5e20582070dad1da631f876898233f44a0280cf184a195c6088c229fa322ec43e8c4b81e6312c9d99035066648e4325862f2709312e1d4849b27424a5421a84cf276640d4199943d2472192c9518fc9097218ac7e84c118cf62a7c58448bb982217b406792131bf6501445d4c11a426304435b8c829823033c24a8c4b17fe304461c4c4ba80a033c24a863f24262fdc61280610cae312a909c3a91c3b125c96e8f7a9823018407486e91c3a0bac5884ad7883a0d3c24d8ad727f119de292851b07190dbe205832706dd0da63af87570cee484c1b4487d90fa30449f093a5819e4a2c57f52c5842e3152938d28b16a1473e39e830c8677125432b82d7067545de04087e68ed316643b45135857a45da608c87d18221adc15e91cf22694856a0587d2a39f085c8bbd3ed27c53046608887ca26b27ec740c0cf25162bea608c9fb019e43f49458b00917f102c2ce83b28eb338bc05b46efa2ee1d6437748bb97ee425c60f4457899a0e6c04a83f527de03d422b87510ded22ce16f8b1290fb033c24a887d176a22f445d80f123461caca028c3916de308c21a849711662ffc94a86b71862102c45a8c19012a4fbc07a845f226922d633484cf230e0d3c20e87e7074a12e435583e29167033c20291cf0d6e30c243ec87d1bf613140678495280a2eb48a8929d0fc61fac3f48459212a1d7c74080e90cee0e6c02b80610a9a30449fc8bf690fb22fc26280cf092a1adc43e85990b2a167c4598bb1116a18fc8a892152539473e1b79097064a18dc9d1487d8d6e125c9d084c5019e125431f92711762102c84b8ba70ed22eac43e92c50ce6129c3e993b30ea60c941d6487d883a0d3c94a887d086a133c329865b202e2d4c3f383a524661aac25c4769898a033c24a80950ed2117c96286730956473c3e84769812a0e6c26293ef079a12ac9d28768a12f1254030855101d2425c3385271892e10d42628495099e454494e87e308b23a041cc93b3089a14a491c84b89fef01845814c83a80a307a45fc4950c7e3fdc2cc85950b3e22fc5db84c705d6) (ReplayFast.packedGroup 6 0x52ac8cb8b73093240d431787de8e4f153c21a82f128561a2415584d30972162c1d3848d28ea1e442098317019e44649158319275e21822cbc3332145153e246868905e251d43c8875f062e4464155864d0632477c338854d0b2d0c76246844928ea1e443af878d0ece1e0c02c868909a60c7490b83190dea465c2a78b8d086a12e41cf8b8707fa47fc22f86728a9f033c24694750f221d5c3af878f218a1e343b38783097e1a24269841315ee153c21a84b9073e221404a921923fe03d422f8726910b1d7c8cb91f516e9153e18b864d0ce215342a74727895627c237ac63f08911b4e1fe92188b23025490d444989ae1124a6784131f9e1e443cc875f0dce1b4c2c89197289a2bb22c8c6d3019e135c02c8449299e3f3c3c8911927761d7c3c6872505e2493c115848d2252485c18b83190c6e164452a8b910cb61bd412f46d3819e135c02c8449299e3f3c3c8911927761d5c3af84130d120bc4155924f2546134c246922b04620c5c18c85870da62bdc90b8727086a4ebca1584b9074e21861ea87a395ea3822393ca551206312432691df24a6165a369c6892456033c89480e904a23d6c78b92c901563812224c05908920c745cf930118aa47d46508fd50f1a1e0c9318b4a863b0c7402c444988263f3c3c887990ebe1b9c2249197063a1b4a224c0cf1f9e1e4488c87990dce1e343c184130752123431b831d01d201843699263242e1122369c089150e083c05b80bb011a025494d8ffd17110c7634482f105560c7491545979eee3d8c99a943e8a9f34b425c83bb1eed1296155831d8112426a02cc05901e2288c393848d09ae033c18e84a5243a3f2c67980f505860234a6784131f9e1e443c9875f0eae44643e3854f0c6e2bdc57684d30cd250d44318861163a0d3c32686ab086a419c94a94268a9f2bb406793bb299e023433494350b7e282c59482890a9e29dc10d915b15ea2cf481a84308a9f083c9e544a58f061e347e68fcf18ed0c76961805989ae1c9c2a78413144612347e780590f1a1e3c3c887830ea61d7c3ab831d15ee12948cb80cf09a603d425084a9113e22745e68b5d178222fc334834f1532456c5ef929522ee419a18ec4d70e4e153c02c831d094b024c57f431d8e4e288c26b854f00b218dc5e68fcf0f22446406788d70f1a1e0c1e3848d099a03d425280ef01da0c745ae828922b644a45ef8591a4a21f3a2a7c30301e62a3202cc30309ae0164049863f29562bca02cc413019e1234a3a879122321d7c3c790c50f1a1e0c25f80f5095603bc076863f0d2616642c88597110e22148ef80e92552031c02c87a2863b1e4488c875f0f1a1c9424693010cb645749dc84650a9e4bd402c805d063a1b4a511c7270606123426b80f3144603c4597834d18be0ff404a80cf21dd2cbe246841309be1e343c190211f9603c4067949701e92bd607480ab1e35288e18184d701e6288c546c34d1791288e246841309be1e343c18767019e2cbc25f848d0826137c3c8875f0f1e43143c687670f06033c31f8a23178a2bd42cc80931c3d288e04a80cf01ea12ac31f86930b322f148ff921908be27c2393c7271446123420984df0f1a1e0c7e580f10f2244643c790c5019e03d40468095151a3ff4810912d163940862468413191f137c57dc78f218a2f4257bc061223d2a365e88b329447123420984df0f321b9c5118c8f151a2bfc5ed8bc0951b123420984df0f2244643ab875f151a024c57880610aa20db48ee845f15f62bda546c4bf091a104c26f8791019e1d7c3c790c50f1a1e0c07a84ab0c7e1a4c2cd918501122a32647c48d0826137c3cc86e71ffa2d648fa808d0b7e323ca258afe991f123420984df0f261f1c181869b17d702243c34a23819e123420984df0f1a1d9c3c18a23165d2f6e0499284965f2f5457f85c52431288e246841309be1e6437387910ebe1e3c862878d0ece1e0c25f8a23289a2bd257dca8b0cdd288e067809523fe486407a845f095618fc4f8c9f10cdd1c9e39383fd081e288c5de91f5242e2f6a511c48d1446033c57d87830f1a51d47ea8c5523ea328257dc0f101ea3f2c0469328944703c46478b2f05be4342393c48d01e6137c3c687910f06446457d937117d6033c9dd84bf14461c9c33482f30512412c8109267177940868108ffca6e3123426f878f218a1e343c18fcb16962f4625f915096b30e7c20b923295f7123426f87990dce1e343b3878316b22f440678095243203ec57d81e1016d2d6624684df0f1a1e0c07880cf19e603d416f93708e4f536c3938b58a9b733cc90e82df15d1536603080b8a6533ff458c53098df61e0c3b6878d26120f32890c4d12656448222dd32908b516b620d839f265613441a78f57224216b41988ff4a24314141cb9120a9af47d462d54d58ece1e348ce540b81e2502a985c6fb0f061db43c6930aa9a70e7c20d9274a9a30e7c3e454cf860603cc1a68c76a99b08bc060440d8aa21032875c35508fd40ae81590eaa42f12ec0658643242d532e2929056a45719a491554c9841a0c2aa63c74121fe4c9aa62c79b0e1d45b62a8916ca987112c8de844ca98309dc522523ba4761d023cec79d0f714ade24687390e82436c87f92b6a91f0b3ca474b5f85ae2d7aa5fc637200952f60a6935a854f046c08c82a6a9770b4c87854b986920fbc1b554b78a4a148c88054b58ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x13268fa81bb06723d3c20784c89e9f31649078bbe899306ec26480f309ae042c8c2841b28f60224226808708d6387c7ab868f0c660c5c7a75185886a235a264c1bb067246141fe91bf0f1a1e0c8d18bef09922bf28d1c0952815463e0308bbea30b2f4c6499361192145ce04a809316613bfe3c18eff08b91c7604a83fd0e3a137c250849d08a203e48f0942ea29b01eca414ca388aa328a77fc09328253686250919c99470254a5a83ce991b1acc2524beb8bba2f12560d48b0f312ac6544926314f1227620793268e3b0ff48ce8d2d0f191b4e06591b48993123c06782eb0b92026477f434b8f1a4c243b384c88377123c1a586d303760ce45468ca30f22032c932434b86961a24269843509720e7c1cc86d303760ce48a68c910f1a02543b3932f23ea315a369c34b09ae03cc35c810a837712fc884878f20062a7438e834b0d120ce426b80f302160bc4155818f0d721b4c64f889d011206ec564489d869603cc26b810b0d720bc4369830305822faa369c4bf22121a242698339086a12e41cc839f1562227434484d3086a12e41cf84bf22121e3c862878d0ece1e0c067833901120ee4225844f08da18dc91b94850b7e1b4c560489d8f1e43143c68767097e03cc6d08c8d113a4cbc34b930318a52ac625f91090f22446424780cf067202248fa8ab0a2b71e0c86d86a30d4a12ac9ce445da1b61e0c175845d24f1439e93190e7233945367e78cb49c3f4aeca46903e910b0184520434b86962212633c67b0d312ac616080e900c22ac21a5c3390696123c0678b4d123232e448d927905d61e0c9c6878d1eee3f5426f8c91081e387a1a5c0f309ae042c24794750f1e400c54e8c6705de0a9c24794750f321b9c3c68783019e0ce48a6833907fa0d2a8a6c0f3229a0e7c20d8d2f08b6329493c8b3aa29b2cc493c8c9286971d9c3c18d2d23f60d2c36981e1167647d458d502185d64082633c48f28ea1e3419c8c66a23f32e44f68ba2a1f3018451f50ef857e5322810c67b26623ddc3fc84551fa743fca3a4f77a6621fe404c91d493e70e7c4f94effa61603ea778c4bf0976328a4f6c48f019e0ba433089ec951b51d45464e1f8b5a116c6234d2f8032007c19080a107c934b63b38783012a03ec07c84612371319e3c18c67174a2bac1758c329943033c07d4c67a1b61e0c7e98c49a4c62d3a5efc48f28e92f16268839f083651f43284b93a5162caa57ac56315e92e3601b93ee9713092c12e4b8785be2d4a5c0c68909a60aac813909b08e648da5bac4bd23a63f2a5b9c09326dd2cbe10080b895eb157428246f58c6e1bd2576c2cf061907ee15881fa954310dc5504ae5819e4f9a0fdc1fb06152a8e2ee8a22951b3f5426f84131941295e9458b1e94ab103c2098bfa8c0715443014a179f423bfc0d58f3093e30ad45da49018bba1b2247fc39f07cd23f620984de917f135c08548b58572166c34084bf28ea21de80086988e4f18fc3218b908dfb0b24a474641887610e411f45c78d02166ca52434d856252221a5c3fd11690ce602c84d701e6042a144c20b057e0c3a02cc05905120ce426b830301e617b41a680cf0cae123437e8b290cae123425f863f259e45ca19cc2890cae01642468a1706720d2c52a80cf25ee123426b887710f2116c5c483fd012a137c3c687910f061d9c88c91fb09924eec5bd83472936109419784990a6f15a41c6434b819e195c24686fd25ee0d2c4f88ae48697033c32b848d0e4d0ce61448657091a295402c8289142e0bbc15380cf0cae123437e869d0696171c29b845b23ea221c62283fd09be1e443af83388b8f12349d08499110e234a29bc0cf091a116c44391f5225222fc622434b8512016450b9217019e195c24688ff120223f44818887189216b464083fd012a137c3c687910f061d9c3af91190da603d42648673225214dc2e380ef01da0d2c3208639018e46b250bc657091a285c52ad475148f1e443af912a94470e7c92a4a17819e195c24686fd23462bfa4f8c48d28ea1e443af928e88b710d4268839f08364cac22d48d789a2453244ec3fd012a1d9c3c184ab094e487a144c89d09ae0c0c07980590bda0d3414488d7170a4a5c63e48d7819e12344f894750f224a5c90b863f0ebe446444388d717260cbc5be4289913a033c26b830301e601642f6834d091a0a2463e92170c7e12fca3a888718da1e3c62090c5093240d487187df179e1a2c31782ef05510a26067848d113a27c4a3a879122324eec02c8a17011247d44438a41156a2c7c1108289058207f478b4a1780b222744f880cf091a51d43c8911927760c0c326863f142e0884144808901061e1c6968d2f1ec63c8c3f081a91de1285e90b8a5693e3033c2469217110e535c65348d7891a221c074867116fa015c2a68425072122fe88c83fd21f1227635c8058910f103c030918e80b30164442c4d70d7d0ce68fa8089010e2c7c32b86730c6e094c128844f06720efc81f8e9a90c30c640c64727a5ee1bf457646f5864a2a8a2a7c55b06521d243d34449840e470218ed0a307390166246844928ea1e4488c875f0f1e400c02c868905e20aac927830309ae03cc06793bb063a1bd48cb83170a9e0d3446f8a47170219a4117904b153a319c21a94492856021450b454f8dea0c74246844928ea1e443ab875f00b20bc4927830309ae104c57b854f0e4e) (ReplayFast.packedGroup 6 0x43b463e4b2b85862cac18654af890e18f48a7901d196d2e4e0678b929657080c595429d85620a728adc2c901e225d2874c2d722b52e765ce8fe921d152ae28c832b248b491408e54a5893201baa4dc0d908fd484616b92108763168c1d8548f86920fe41e851cb8b92472a965c39b25954dbe253936ea91b080c185548ba56e0c32a44d4c706194ae602286eca187430c071520b842202e25cfc5bf0d452e7604980f985d603e25cad2f723392dae443921915d30334905497581964ae23f7c585173d1cc606787ee8b0b2e745b58585172a041c4ba80cf25162ba22c2cb9d16d60af45ef87990e861cc418743a78b0a0e9a8e7d119239d51ee3728740a307460c9c64b9d973a04245ca8105067225d213fc11b022e09faa25c68905f20aaa001c5390af207a400147b18e121c4c72884e50f613c0e32b86a49b2f3c0c1b28d96a8930d947545447867209daa20c6570c85484633d82bf2286478a0fdc2c703f5459e8b3917a8c87190c908543f858e20c2a1cc2af057a2632937c535239b15dc7444b39887208f2398c20324dd1156340863f057a08b432d87310942502494e87e308aa4732398c65b0536450459c8730a86b30244cd8277185d28ce9f884dd0412083c519542f8c8e31a2916d22d030d29ce9d38a72a84f504c4ee86471391504e31f864313951bf637e940b12ce0b1c4a7540b858a0b344a853ff89a61aac7e48a6b097137ee27494ae94f337ec61a8647184129ce47d8647123529c631f8643167929b6577895305b62b82535c58307aa0e9a49bc627044920c65388a75020e24dc067827714da20c453c86b714ee29cc85d863f14de425c8fa8a6aa57b0a8c813483194ee041c41889369faf4af47eb8f910bde3e4a95ecf951f3617ec7cf4e299c524afc95e8eda9c5339ec74f81ab1cd91f3e71487cf28813a1e1278e86a7df091474a42499d1a09247a653e7a4b6008a9e5c5d724654a0e1a483f9012a4a0a9cfc3ff0b214e3e08080a6826b009c09a907d1f8d3f4e0ee85ce94b33f4c3f544018916100452c9305a0024c12399c68301e20b8c399538d8d020ae414e51ed891a47b29b8c4bf21c3123c870917aa6df117c1e95335856649a61638308a4770b3ca0651d7a3ae1412830c4bf091e48ec8a74e8ba4d21ad23a6c31b0e993a2683087b09c8750e4227844d078612649044e418d6617a2718c5412089389e1c293348483389c7aa8e41049e09047214e279c4e38c4751824b1d1138c612182511d15389e7138e2b048a38c2720cf551c82092472b4f5584a609341238f54a6db004c0058068a6c317c49b64e4fa6c200ac0178e4ea6c338ac0168e988db71b6c38c470f8e1e1c6c001c1330006065299ac51f0add44b6249912c8dd7011496c44438dd6110a997c0cb0dd62a72854c2d71dfe080c854423784c208da00ec01f0022022a007c01d001e022a994c52924114c561d183eaa617005400d80a4a613271413b8c64a607415482d852107254bde98a80b6a5eb18bc11c52e78a1214d41b385fb0ab54b3e286879706521d2438552a982f601a294dc07b03454a3e022806b250b002c052526f842e2ba2933c2f924cb1a242698b4086db1154230836ca4ab018c2028daea49b1a2488591fd05553d4e2c481a09d2b3d4c74a8f62a45713545505229a44e43749cf5227891a137a1e7c76721b60f3a912c63d0675487e1f183e706ae028290ec0330251486e02181db0265114673c8e91029e398a1e5c7c10f961d9c87f919d09be127422883caa433103ca6c5181859a43c2726c4092452498a1e7c3d1079e117c8c04da18b920b54101938e99470ff42c8878d1b42328a353c0fb01f2118423184a909560f4c89786a6828708dc11c801509ea050a52aca5517f210446134e299c8a39341278e28a29f0b148a751af842e42dc94c4833857a0b5c18448318cf620c4419810909ba0af416b80cf0612208c3f287390e761cf4229865d0cbe128407680ef0f06456c862911901d203ec85286992252009401f8645235d1e063c093b6a41f03c416480f88b231d9c3c185909947467426f849d194534b625f919c8e3b34b43c6871ca3f7005c00e80a08b8f12fc2e351df862e0a3a8eec3f327fd2d7e5af92e6a3ab19949124443890a110a8e9c58b288d463e1ff922698ff1254926435b81a20d6a629c48724dd2a361fc91fa81cb1224072475587de1d52264c48f019e117407984d7021613240788c5318fe47d47fe86b9011a03d43c1878d151931fe19c84c9231e1e0c3c686f72006314c24791d309b60ff464891f5153a31fa8e9d1f51de1463e07880cf231d1efe25f87bea31f45cc07a4c538992033c22e80f309ae042c19c86b918a646fc3c687831f96463a629c413081e314a8c7c48f110e2c6a264c1bb06722fb425f918f08ba03cc26b810b0d7213243c7900317da47d454e8bdca31f06ec19c8bbf231e103c3df87990dce02d40498afca3730e842c64b55897e2d54a3a4eff85d63bfa8dac4bf091e1e4488c878f218a1a4c34c8251225113267e78be888bb0ce42648ef108ba46d2264c339099247d422e878d113a3f3c629445d867206ec3c1845d1f96483c5a744c983760ce42648ef11e9f3d3c8dac78d22113d3e3c1845d1f9642e45a7445d97da2fbc33d845d15f913260dd833923ea13243c1878d113a315c62c9361177d)) (q (ReplayFast.packedGroup 6 0x7ec35b880a88af239448d84571035202e14a92909007041c40689fb11a507ee07e81fb1192234486a88d283f7200c0fd8811091650543c6876727561e3c862834d17a223d21a6c09710bd07ee40181fb113a1e3c86288e7097e202a0fdc80310220fdc24580fd011220ac26f87990e8607ec42f9229069a219416488490ffd20ae40883f7106a0b1c101948890174544472429d858e0a72401c81101fa0fe40308857058e080c04b949128f60c323ebd3a111ed1d6e034838e81fb22e43ad88b1091a20441fe80fd10564a1426d87990dce2cba3adc10701fa20ac45c88111016025424a94e68d2f12649d043d18c7a22b21e5c2fb22ad03f640887d7116e03f426983cb11720c7c19088bd0d0223b445683d10a9a1544451849b071a108c453859910050f4645c88bd11da22b431e84c30d0212541ff88670d2e0f443f587e909361d6c3af8af71145219e15b88bc87a3125434b83d10fc6194c22f865b0f061d9c9e691ff10ce036c40548ed892e4e821e8c697218a45c21e5c7d7116e03f440883cb0b8a21321e5c811117222dc1ff88b1079622b493b87910ebe328c40588bd234a214c43343cb917222c41ff8fcf07961e343c887670eae36049d08499114503f640888b707fe22e446186830b822aac3fc90ff01fa489c45840fd916e204445c88c30b821a0c55587f70eda1fe485883ff07a2118447680f105c6025407e43d187a202544764d8187fe12442a883491b011f5e3eb905ca523133c8aac4372639417645c88c30cae455231cc63920b94556461829509fa1404347935f2456202a29bc31f064214da3ebc7d70d6e22c229bc49b085214da3ebd28510220ff445c831f064246748aa879100ae01843af88a30ad20e4c24c88ad117a46943eb5285897e22f28aac81107fa22e48ce879122324ee43ebc867109a1f5c429880a9d0f46743c89119091e47ca597c05f109a025c59749db8906276a47ac09710c523ce74a8e87049123b6083880a91570b1c42b488b863e0c8c1e248499092214e17d801f0032036c942481190a6222c083881088ab0b1422a488ba2aa22ac47688f510a623cc4fd888b21831a24477c4cf154123b647988ef11da19ec8aa88ab11e3122415e90c091df0c7c429946d2745214e42988f511e6455445588ef091e51d43c790c50cf612fca0488f090a74a448aa88ab11de123c47994750f321d0c95e885311154af6344922a90a74cd4429529191e223bc19c8810875b1a441d65285814a040a8aac10911de4554478521d82f248728e7c0cb01a24a42893c2e7224d463e26a80db2799455602c8105102112c625a84b108fd174e97b84da8ba32d1c1638be689cb174427285d28f7b16bc3de51338f361c6a891c6690d8d421682891029fbb05d43ca4d81a31e45525b5c00925092cae03a946725b12b7634191e321ba4c3256cd47508a6470a569cd77029a3992565d2bd05592b0e3fb876d21092aee0688ab380c2124c8e780e89533135c543c83114ef033c94547db9b023f94034457380c2154420891230fb21f6c2b990951655110e03084429087210ca808ad292970a4c12d828490872b64a838fdd09ba2b6453b848f09ae252c5438ab31532080c55d8add27c6210c3cc86c909be17741fe8ac295770b54a454ab395b229dc7ee84dd058e03cc247894b150e080c18693dd0e7e1d04a7186e321fe2dac7ea8fcd15662b2c8fa8aba9fbb135c082950915b1252e7ee894b2a022b4c19c8ad89fbb3f740838ad29fbb542c7ee8add05a22b64073949d06193f7626a95132a1a2b6489980e715963f7421a8a9928961a2481355138cb62b62a88ce8b020a1854364550f84620a0aa86c2cd14ed542e08284dcaa132b4ca83c3391295541608484dcaa071ba48965501820e252c067810909ba4a2c53b48438e861374101884312960b4c1864843908627d29f2c22527c9452e159914aa9ff080c41854fd8cc21a92a7dd1430d4520e622f8838a9f3352c2e18830a3f302541fc8349019e47e489652fba5f64aeaa7bc075243d53d6919807d28b545060699140a9e736746c281471ae9393625e8e4ca9e30bcc142514580c20d2404b83f9017245141e854ef9d8e055475f54ed9d8237fc0f38eda8eab0c9c3aa44438196110aa75c48f01a244528a0c22d01e20adc8a054e9883e48ca711c4f50add164604a85911c45539e02f80f11fe15396083894ca9c72b7417d894a8c17146c30585b4a9c3487c05351ab877e46aaa6fc51f2411050623f82710281394629a8e50a9bb14cc2ad87a50e1207a43cb4e518ab64cf47285137807241c489b54db822201cc01f86caa9930694a6454d98c4e1b2299fc1510a6a0d940148513259e1e5c2ce933ea9af069481854cf834a4022a64c5210255531e0d2803320614c4e0d29312a96b011c034519386fe01aa876c51f18db00e41a0903520ad318ea1e85ba979f13ec2dd4b9386b201aa5c2c63304791bbe06784950aa2104403086ef22592cae1b6912c81cf0344073449d98fa0c0c5958c75093a5202595c107172626f224ec79122321d5c3af921718da12746208061081e23a68968a8b234d12763c8875f181e135c81a90a30c6e14a48cb8fd9170a194c22f810b093210d43cc87430f1e43143c6876711d623a426a80db1656464c8c3810318c602341fe83cd093a0e6425c8397179e) (q (ReplayFast.packedGroup 6 0x80c0fe84dc90cf124457b485380125152424c09728010fce1f993c0908f121c4f146d7812e1b5a422cd2f00b120d616b937c865b00bc196469f8d3e20ae897948e904303c47e582df2305206634591d4902b1464966811c902700e41a283c325c2490a408c5151f8d20260ea807326f51e063c08d851d7e056476347818f0205340a78db88f0336740a88f1c88a320243c08450901353bc7314781828e052c78e477d8c7e50ba38ec515266d115e1fa92ca826308648268130869b267c4cb863d133907ee276918a81fb0bac7bb409588ae244202cc09501fa07ec1a681090e5e01644888913019e195c33d8a9f10ad025607e81fb01e60d344088501003e13bc00c87810e3a22f445888ef11da1a2432488ad0c7a09dc05188a7012a1b042138e250a6e0fe4451471d8f0203f40fd834d0e3a244439790fd12251c763c081fb069a09dc0fd80fd11de1a241a688ed0e3a07ec079834d1022007c00c80a310121df2406c20b2421202628084ef0c920c7c0088321003202548fc880911d6211c40088db0416382c24d8423071e4aa470148098e624894105883c8efb211448f820b0e611c769d38089067623aa07ec71d0efa03f408486be81fb03f444f871d03f61df440888a10d7a2244810884a8efb1c740fd834d01fa1aec3be471d81fa22040fd80f31022007c00c80a3101222441fe871d05a6212a404c0f323f2220c29b889507fe138c40c880c8f030d3419c81fa8efb016444841fb81fa07ec4098815112107ee4048105102a204c4048911069a125445881fb10e6196c3c088f701961df23c0c911063e113c91586370d1232dc3c0891283f707ec404481f8c7a4ba240ac1071011204e40481051025119632d80d108c9204e404834d01fa20444098815063e428c90b888c902b220c1fb93270f2244643ab875f06921234030888706d6038c8d3843f15162232409c4d7257a1b0a407c5c905aa1a923ebc7d7118d20264078811069a03f44048815103e12fc24683fd09b61e443af848d0e5e50a4410480f903e23b41a680fd10122044409863d090e23bc33c86891042203c7304819863e0c8c27e84ef078a02242da480f8b921ffa406c4ef09fa16cc444889f1012225404a85991c411f06101869b859a0c3234bc7c10d3503e604c80f8869b0d34084834d11da23ec477891b0cf223c445c434d90220d3400f8019014a1a5a405c05f24151a5e34b881b121a20441fe80fd1136246c25f919d0f1a436c40585bf24561a241e7891c9017246c8888875020a22e49db891d10071a2417c8e8a8d2f204407e889b121a328c34b872f89a61a245504697923a172442f41fb803e0064052911081fb07ec07e872f03f61a5c486891b01e2434416f885e8e5f041440d44578c7a23da0fdc0fd0212200c0fd80f11222115c8b786f70e5e09dc46e808910824e3442b4803867207ea400c9070c7a247a3fec8f90c7a245a3ebc63d11a51a5e08480fc88af0b7c42b41fb83f6115c07e881f0d2e1ff415c89e50212205234bc089101e1a5c40a8afb1f991a5e18f80110a0213bc00c853711da203403588130c920c9c030863d1bb1161677e8ee7036639da240cef71dc206cc738445781fa042440881fb102a20641fd848d191e207a0fdc10501fb161422b81fb01fa120434b80f3106a0c7c190849b1fde015c395c4e3071d1a5e0fd86970936200c07e8811063e0c84083881907fe085c271838d071e51a40c0817f27ad1a5e24085851006115c07e8909102a085c9ee885312251206401845701fa204424086970e561fba34bc095241e1e0c39c80f105924b8c10b82b315da21e2240c5850022008400f80190902200408388728903161440184811032041c484448181fa07ec22b8585058a196c3f1873d0ebe446434b81071222202ca4f84810fad1a5e18f8321102a126c8ae869727711616401845701fa204441585848fc7085c186458587fa16143f188788b0b0acc25f9061235e1612415c457091a03f440883fd09be1e343c1922921f620ac401891708ae123407e881107f6137c3cc874310921ffc07e8457091a20441fd84df0f321d0c424885310c9212616390f09057115c07e880303f612fc1598681063e27ac31b863d0eb646bc47c48039056200c26a8853052a4552415c8bf03f614dc07e88ab03f614dc401882b093223dc07e845712220acc26183091242524a41ac1fb1056126447b80fd08ae12548ad8814905703f422b88111056244c334918f021520ae32b8da110ad200e22b81fb01fa200c29b8873092a2444405c65b063e453c39e875f196e527c31b875b11ed200e22b80fd1022200c86a887890070ff43f1c2c50cb6123426f878d0f221c943af9119196e03445c492ac8eb712648804537863e00441908019093614dc214875a8d2f015c8cc445781fa115c486881103f61a5c47d8fd50f1a436c3f1891d0d060b2c998885e8fc703f422b890d03f61a5c47d8fd50f1a1e0c87d881b12364184429887488af03f40fd88110d2e23ec48d84c308ae1f8c3c190fb020e206a22bc91b05661a0418f83230d32163c083845708460f120fdc1fb01fa200c40580fd020e004400c806b0ad6204428084ef11da3ee4324882b1036207c40c881300c2154431e8de2905743ec37d86e3019e03c416483f900c202549418fef23b202e42fb89149017) (ReplayFast.packedGroup 6 0x6c4734518b9c524afc0dc93cea30705dc81b504187c647f492e83e4965f1304597450383b63aea119c5030cca008c1198634a06300cc0b09030833706740cd84eb208145e697d9100a2eb4acc2b7517189d613b48cd81a0a2df14ac095515d89d24802333c2f10ada1c343339236a2b7018449551599fd249e28abc6850c561ad278ec54726cd3a4678e81531d21455604b91caa27f1e347e6512f898619ec32b863d22f2527a56cc30b0e721d0486d90ff15b1433e1018b87859a433a4f2c20305aa1bf68a191c485b31bf44f28b8705b20b944be4b87970e25a287ec19d2856067a87dd3ad020543c6a4380e894fb124c3ab911914f9437617c924e9cb717bc72d50d580f60292868d0d105aa0b5c4aa50d1963e0b4c4d750b38c2e1ad2858c50f02ae3f1a853c4892561422e0fb92189c07380c2b8506f85b22582203c407260a4b1a763cec71b0d417643b84daa09b03c4a585001a0021a4a811c51f0a3a4402810c00d00d9156628485750ab2333e66785cc9d8f3b1c7674f77850e3ddc1414fff892e1f7a7f7c04f25c93fb616982c713193f9e76081f51e5d3f761088a0a9f73084478b4f7782be09027a8c72d0e713d360a88f2a9d8f055c7324b3988762ce2678d39d238533361168f4c847f10e421d829f04c208fa65dccbb02aa054c6664cbb997605646784d558d223552683c14f1d150cf621a847108ce532c19e8035072934160b093669a07138c3614cdb83ae4d4211ec03302ea01a211dc43b087212d411e82ad04760aac1308d04847b10e421d823d1a06341c1218cda9d8705dc0944e958c3e16ca745c5352435398e27192c89cc3143c0a585350ab538861ac806e9c170774a5e4e038a3e0e3a4edc36513b5378e21c84352045179e2bd85e69bbb0be43614d0b82ce4d8a21bc031086e10ec03a94a099c7342c67a81b119c5342e0dc81ad1a152fae2338f5091db14e49a588e9a98a173a428c533004e055c1b392d71f8d11164508c0e862312242224051a71e014442881010622042c135d46327f10146135805090ab189c21848458966422a135d38f062209ac36186c90d5a2faa135d38f073e0c44080841904d61b0430b94f680a30c4408080510602042c135d38f0d5a23b4359810109c60f8c259885480a3014417b83110d82211408093fb04d63dec32642fd91d220c2135c8450c2e1884135805109c2138c428810127f64e3c17e8f7b067d23a653b894885fb20645c484d10a5e53dc25983a507460f740508017009a3f9a135c051108a138c0808311271e09ac30b82fd096e53da17ec845271e0c4402884e104d6185c27188ed07c623a40e4925d055909ae17b86c080fb13a427585e480a30404188810b02020c4417f86ad0d660bf442893fb271e1adc27084e3044a089c03e920700a207240c4405189a209ac03a80a1243e01448ac407da90601f46ecc8ed07c5362e03a94829b0338bc9364d2f881e104c61d4ca3886a12e2647c10102152e2600c801f01412cbe242913e95f701844d54af794ee2d3a555c26b04da12c2554c0cf00c22aa2479cbf917fa0ce44c848ed89a211c41ee84b891d3134413a84b307c5228624e8c7a90cb01ec0504863861a429c351485994ee2c6a428c62510a10a3612087cf04c20a32124c85904923a5242fc0150036028242ac855074a028242cd3ef11e52156026805109c2215242bc4e308612146188938f0202215c23884b30216216442882fe90b3215c25a8311044a06fc156822702fa05cc21a885890af0c44080810b09c2215a42cd0250f9d215e0808075014201340288019002e0c441138173044a4e3c268847f25660bf40df8855060209d4805851d0481215626886b108fd214635984e307c504d629c8134909f146c99641938af207a40c942fd9fda0bf2425c2a326852116080831102150a8e15184b88fff1994837414384e6050a337c093292d0f6602c83d90ffe107c42788630836214442f866f10ae12341f684bf09b61e3c801860510aa1e4488c87570ebe23a41ec80590ffe107c030884e8fff217c27e850109ee13bc9c9866f10ae12341ec887910ca0164190832307c616fca3a90dd1a9519be02c83d90d6e219442f865706420c8c21083e30b7e13bc431867b1a961fcc3fa9003218a1d7c47688550c7a130c349858f10ea121c33788510a9a181456b884e8c0b18f485943d980b20f64302885108321a6608388448c0b0f6442f81071095180e1b28ddc87b31b2408283d9108a10c442b84c90ffd0f6642c805906460c8400f80190c0602841f588a11ffa2144431859907b1180e08286c887b301642df8857082612fc55587930f8e1e3c86285dd0d561814426869910be180c42783d915db041442243d980b2217c17883d9082e2144a88884ba88e1ffa34cc857097e212c34082b70d312aae8ce8856909b2aac45b820710992aae10b820310b129b61b2832a927b142429987b7127a156a4f2c6fd14d9278e17c924c93b700a49674913867220c2443c493110d21261038848908f130c4234815805e205222bc4c508ad23d601794aa91e30b3ca0548ef897a276a196c519065920260d588088c1715ec30548c787464f2a455c62b2341211619188449143362c02c43df89660f7a44fc0331fb922460e493989103073498b407f80fe3ffa43ccec300b121d68ba805890e7)))) (q (q (ReplayFast.packedGroup 6 0x4d260ee9348a8c31e6c39054558a6614e4767542f878e172a841d2d5023940b628a902d0e39417e82f908286830d641a0542b816202ac70848e98a7223a49ad54298aea4f02a0ac5870e91293e5278413149949fe1b3923e8e9306fc93f4329871201ba099c7a50f4e1c243a4813300020ca2305c1a50c15502e0e1909aa80300cc024816100d14fce022806ca52715dc0e892930e1d4fbe0a381b50a2a4d840ee87af0f661c243829349000220429eac04902da4dfa99ec797267a4b1a86ac04f21a94f3e0aa81d11cc3143c29a8e610f4a1e9c3848703026600047e353cd8202518a138c27108fd0dde383878b26990506a5a806d06ee0e1c0a0537f80624dfa697c4091a5d4f2e0e885350ab61e2c38753c19c1653147e9534d8bde4d329dfc07b0fc14eae0a2905aa5df069497753a7834a16e2904c52524112d063448b40a74752cc4c853a18fea1d7c89e539d898a4e6633d8657242a44f29cbc3590855429601290a5124220ca874c30921d21ce2613cb2504ee2d0a0ffc1ff184e08545185393834a022a9c6c5892535456e02f915a96e72dcc4ca809712a54df6a608a5aa6f331d413b8cb0a6df2dfc13b8b96a55303c4954521b9372486c4e4536b8196122495a5369858e257a9b1c9930b32267a847c4ed211d1a3e2c4868ea6bf0694112535180620e725e7c4ed179d488e1739222a4e70bac07c85c924e54d1e9a3859b0b3a30329a3cc310b463022996c31726594cc60f28edaa65b0c4c7ac531d81264d1a183c207060d4c5e030805f1451425e2b98463212d4c360308ddaa03b0e5c80e50a1883e428439b53058b920fd404b93bea5f7025c1f752f78fce1cda87dc4d521f504de09b8186a5e70c247ec873d08c64464979520f8242483a973c56f0c514b969e8856524561ad295ed2bd12f14b8e2bc80410a7207a43cfc133298a173239ac2c5059a2be233ed29715fd0bb633f867d05da196433886950e6a14243cf5023a04615b21b4c41106d10fee2e083faa5c3196c80f52d7a8e60c3a967c20312c54b3632d92cba8c219ca80ed2a105553f66184901d1fb124f62f7893ca2830af442142db85b645027e9c5391fa529ae2598a6a89b339a426c4a6d8a1a29b2964c66929e14afe2fa92bea58f054497350b1804e42c28d5c0392355231e20f88c687bf12bc1ef522b8bb217542ee80590a09322e9158c8a90cf1044433523f82a253728a0c681228125d6244897497b710445ed4465892a11922e8d23f0ba1318e2918c62a57f07bc9b446438196190a72dc5331cb519ae33590a09fa33f441ca50a188f21994850494fa8de253c4f048ed879207d447652bd859a258a958d40315fd4ab63449111275a4f8a8b9d17312c2025c4df480f812e172416a82032286203ca7d873908be129ca3b506b8bae066483550eb89a219ac87543ef87360fba1f5c32106460faa954c2c9221d4a967b08eeb03de38128f2c4e31f211f9606787e487df0fbc8f24fdd84063f723edc4350fb51bc698586f095b30b5456c529984062cf2948c203058e4ff28ebc39723ad0fc61f894d525492b0e2e48ac326614a1621a94b720a54a0e1999100a4db41442da525f85aa0b2c4a8494f85aa253a8a1c2d52919203e8a1880ea47f0b5491f500d85aa1724407936f26612b661018ad8929f0c0c168936b129d150e2a1900ca49b10fc7a152458832194291fc2cb15f148ae08b81150305065e0cb87e6a453172416a88628b63191c65745ab8b6216aa913c59d0b3631e290dc3271355483e2748565030947668ec8b5b059a2bf2905c20304222822900c203041629d28ffc6690d120bdc85951d9858e0b1457551d58cd20bec9cb510d9bfe443476d4fe79fce37fa8e5c3b7097146b609481cea343080c18751658bbe029a873c5472089092e1018495059a034432d830d219e407c39e911904964ab286fc5c907ea436691f8d4aa16f154c9dd846327a941ae1d1858ca0bb117c8354f51a3da07846a54e03896e0aa2415c5c9012e20aa635d3f3015e3c62634cf5f036a3a32632ce0307290c1e1898c64853712fc34082b720b908b616282af045a0a6c1834b23891a2c8a633d25f11f92b0620990e685373d4414d49f395824a62483c04513e52416483890500452b761708adc98cb0c647924c05841e2e524d9c45f03be0f4a460d0ad196d0fae1f580588ff31094460465fa776118c8b243fb87f60f3a322c48f21b2468406887f50ff2446487f80e90162137a31dc63b18ca197c32289b2964723f486f87e28cbf04146358b23180918ee32f863b02123012560c21715812c8e15e8b230c7626cc0838c65040631ac24790b728e9197e08389b28c8b0ce4634463b94ee2c8a012c0cf05ae19ec419863b0c8a1ce439d873d10461f943c190e9218a4464229865f01da03bc6508c6701d244a42ba803f004a46b28d0d16921b145ae108805f0616208c39e846308a645aa8bfc45722fe4b028b3c07f0545325617580992395170e2e18c950b8a2d422e1c5c326f10cb6922832c825300dc0944e83822a046c1204e75891e459a550c05909a22a82240c4811d0606b473a4e839d063a6a8cdc62b0cd9388e2768e22a33306b476f518f9b3e06b46c6518b9dfa078c6fc4e83890206a473f4e759dee069c7944e6986420c8c1f180589c5338a48c58e69035206dc73a4e699d06) (ReplayFast.packedGroup 6 0x101c31d555793a609dc6394bc784ee2f1aa9fc4bf2aae54fa5e4c1391791556e15b932caab310f45f18be9091e104ca3a88870f1e4da45df8753218a2f2c85186f5206954f67e787a10f224d644d6511b881254f232fcfcf2236197aaabd11b28e9493679a924d1c75207e243881eaaab19ec32b9450aaa742ec5c5537d993242ec657492fa6fa24baaa6c05f016942b6a3a90ad2aa1298e06784bf22121e343c1954d0672298c93c8a08a27f3bfc89f55518cae44f2140c6570cf618f4140949eaa9f099c701554d897e017c379554b940e4a5c5055127a24e25825d2cba51dfe2baa63ac08918e9552613b808918e54f9e0f981d9238143665d18b4d1c9a31e2831c65b17420b9483142838b9243620cbc2a70242047ca1d8c972472065c1414a8b854e188c307855f1cd24072333c5710cce13a45455093854e4f9a545c66721262a2a379c48f019e1bcc88453b9a77227f2aa3ccc1078955165608afcaa87023455145e38af6178aaa0cafd179639345ad553f9312262c32f8926a0430054810553d882626daa9dcfcb15d554e690b898aa7371ef4835939a980b104c602553785ea0a9aa9ac20f161954ce1fe8c149e8317bc7a05531a3a612e2331c46d0cc61f7a430c31710c154b6804818ca7370484282518ba316140a9bbc5af2735174e20485d28f6b1ed49bb4877897e21da93fc5f524fd51ce0a694729a0f053c683414182d60502730c14b1cc1464e01a9192a79f069c9e7464585a219122acc5330ab14fc60d293f0a69b14249a6506b8d1a41aa535c4af14d548261e19208804b0af401245598bde1562956c4d525590fc625e83f0a1bf025c86f42338a0208ca09ac14902694d6624c91eaa5b729f43c8528387fa300a171c2cb05c50a76250849f0539296625f8a5925b5174e25e85d2a4bf069490050f3881e10245f9487790ee5202545c4992505219e20880610ebe1d5c88c8a8b10cd319624490f28eab11e42368c64890b12143aa50e985ae43a2641c061190546462498061080a46428d1c4c50e9925d60788974a0bb17145814b5f80c2124c82e42dd96be0b728a2c2070b8a451282ec4111f7e15cc2a8905d0e79012e02590128cff130c33f4e2fa34638bc85a514f892e3f948a7806aa387166c2d189b6a2b30b5c92f514f808e012c80b50b587fe42d2791c63f1e452dc68ac90148c87130c3214893aa5a30da16ec2dd26b22dc241ac99f05d22dba171c2e311250b7641a82dca21f431488b42dd85ba25a287ad1eb0e7a453a877c59b041a43bc87a910e9a9335248e150f5894243d2490c9211f7d521631e863a844b104403082251b49501e3a990c5280d4da65df91f517b9353631f8d4d12425212852d36913d11f9616b87e49567118c55947e5a14a12843f24b3f967e2782a97c7c50c114aa62608750a497033c9255215819e4aa2850c333214144ae2138875219b1834734475589821d52449c2e112a51d3633d8657242a44aa33fc4c50c751106144873d22321d7c39d90c52006125431e84c3219a527c88b91a70d2a224c22080c90cb2195433f912d0b421d329d0c65727424712a96c9a104ee303aa95d451160954a602f90f8aa4f18fc96551178986445a8a1ceff0e72450a878c495019e43c2a92cc5907f2324aa91cbfd080a302aa90c995134217244a943778a1e0ddc85855199b86546296fc08125bd09c6081810a84df09bc138551f8a4e07342dd4a6d805229b2a8ec3f50812304aa8dc1c71ca954667c88dc506ca3e1a0e8c1d103b23bcaa8bc03320b51d3e009874ea20f0f5c03f4e5580ee441a051cb5901452b4e72a8ad31d8154562048a2a992f18ac64b551383864e229bbd37523174ddc886d18b2219544602781010769519ea338e7b1b3e055c795504fa856413c6cf550d82c60e240198a3caa17078c6b154a185c230b20cfc1a5033d07d60fa85750f3d4b1e70a81ab1bf129a628492c70aee29a2827d4a11e5107960f2904eaa131c7496a92c6a9db0d64218504f80a23e023f8c0470fe1341e0ed904f1a0d140e28194eca95700cc3ca4e5595a652ac73d45178e96145a21fc43f1ca93a367758f5f035e3a32a83c35325b14226a4d9088a98b3b146d881491d193d76a628f5caa033a840d78efca9ef018451c54ef809e4b626e1d4f71f120d9c6e141e7a9de079aa7bc36106c6371aa78c405081228eaa6ed4dd1f3153bea778df303ca37e2a77c1f103d63aeaa73cd771b9206bc6c841e79c1a3b240f38ef2a98b531476254b7a96e3e4aa71cef31d2e06bc7c054c582963a32763d4c51d8d52cea598ed0a9bb3a740d78ef8a98b53140a581511aed53563378962a99737bc0d78df880e301c496c54c59d3a371c0a48ecea983335420f86eaa97b34d425c54b79dee06bc74d54b39cca06bc75d54b18b0601e2a55c1491b3d3f7e8518fdf089d52860568dfea7e34fc44398209140152766158b69251a3072a4dc4d52935525e06c81028a07140c6fc81d11be5140e0ea8502a92714ec290856ea91f328c326542ba85637140578d62a6a34d440c65487811240da3cfc5390f3d4166051948720b1522e2ba88eca913053c6c35487809a028aa3dcd431a6610fc66f54778e26000aa39ce0b03ba413a8c5d18b03ae075470b4141809200c40a05467a8ce35dc0ac8e9ca8cf05540a98dc695a72b4c0a981471b0d)) (q (ReplayFast.packedGroup 6 0xb6c10f813b062e0bbc10d84bf22121e3c80181f702720414ab58a9d14c603d459d819784fe021404087e705d2065c92842e9810a1f3ca0f8a8b0a520c7207ac4bf22121e3c8018a9d0f321b9c3a9878d0f06033c0498eff01ea31ec65284a908120ebc05a832500c2428c62c42db83ee1afa10dc45d03ef1ae409c84c9043607dc25f91090f1a1e0c16d8be91f962d2216dc4bf22121e343c1848f08260b6c57e955d164d0b6e0678fcb2ab107de21a813b0d720bcc33484d3062e1a24ab293e31682328c55085e114d607dc06e904b25921cdc9b38d2f2a52364a10dc139099212fc88487930f8e1e3c801848f02761ae410d93e30b7e2a7464f863b08922cea10dca9d193e101c5ee41f7810a07da09cc1050272271419c8139020a485c4e5808913763f343c891190eae1d7c204821b13c2123492b8637195a40d44d6421b827604e404482f3062e041419c86b913b226ec25e865f1266086c24688fd0f221d7c20984d32032272c43389ad09324a1416d863720690b6e24c84350ce215343ef90351eea4ffc8ab41f785e63f14344822f212504e608282db011204e417489b5098a4de433d8495062e18fcaa884c725d21f4c86286930b32273c10f895d03da07840fb81f31db237f48a68ebe85d304149bc86570cf6514461342db82720ce416d82e88623469c9dd42e9891a51d43c8875f0f1e4314082831085b704ec177848d28ea1e443af83390272022408282db08120ba431f848d28ea1e443af9551234e221ca1089ae85d31234a3a87910ebe504caa886d285b755444de4139811204ec18186b905b604e41748105136a166435c82f30cd20c5c18c895d040e3c8ca198f1e85d304ec04482db062e0bcca2382e9020a2f1c15b94a71eb10ba6a2383030d7204e426983170d124f8c18c8b25040e024ca2f8dfd275e18ea16dd2c30606041404486b906721234a3a864305b61e4418b84d313022f24a9f895105d2166410d820709324a1478f42dba5860b6a321c48d28ea1e4488c875f067204ec35c84d30112041418b86892aca4f8c18c864319464ebc535911b0c7e469c3d146438c9a446c80c8f23138e081c4ad445186920fe464a435f856e3d8a188cbd12aa2263a174c97f10ce262216dd539130904e609c8c6e8277042409d425f85ce4c120e0cd8124c5032632380cb0621030e06480c30d9904ee082825f02760b6c09d825f2ae6123ca3a878d0f06070424794750f1a2e9424794750f1a1e0c25f927d13cd0b6e5cb80d1195e32c433d8661158107064f689768277097c09d8b97195e27448648b97062e1ae4178944f011232a45a18c71040e16641728f6703823c6209dc25f0c8604ec16d8ba313ba2fb42478c670d7232d216dc64304be04ec24794750f1a1e0c16d897112ed0b6e12f86430276123ca3a8791223212fc16d9309265a1ae4aa2904d20dd0b6e24791f323ea132457d413b811204ec4ee848f21b104ee35c8089091e471ca3a878d0f221e0c88c813b12ee2bac3f78b830126166407a84ab236904ee21a84d305e21ae47e280891682513c0cc868915420c5c8f980570cc60c640e187cf20fe18bc6458015017e199c09d873708a243e212fc10504be0b6c953835f05b6097c3ec89d513a60ba49d047d981a2097c16d86430fb2555c65991f5220a540c62747d985b6097c13b8495276231d216dc48d04be0b6c19c897b215a25e216dc64306724a5c98089ad093247d48f592ff1375097e321886104be25cc5cc827716fe0b6c35c87ee85b718fc84b91f516ed097e43082db13a6034432d8317227a18fc3e887d90e4a1f1c12f8987056e3d8c97a8ccc84bf3f1435c822b0112273c4ae825d04be4f9c4da42db8d72190c430865b05b6555c65591f50ae6313a16dc64310c2034424a865b171e0b6c5e38be123ea15cc5dd4b8f84ee3f14115808920c62c92430c643171e0ce4246897928ea1e4488c875f0c7e4b0c8d388870ce203a4aaf93bb12d6153402b8fc5124a40d4a1d8860971f190c19c92972a7a1ae44ec4ac193a22a7c5a1435f97322e6c4b9867b019e0d7a4f6c9e713da449a4f3cc4913bd25c6a9d8b5a8c87279c08290a712e22b04853810513ce25c432189c5aa92274a321d2a7171e190c4e24b8fa54e44f4a2f875f2aa645f464e497192e20224778917b0f1e400c4e48b8f223d2726a1389b926d627225c7d17b0f1e400c54e8ca524fa2e3a4b8c339242e272c94b8970a6130adcaa0955e95832e5c64c928d195d279e35c8089020a429c560936f01a24df406892410cb6279c065930895830414ab1917b0f1e1e44801875f2aea2b0454e90d913b92b0664f8b3b13922b045c755758672509c65b8979153a25c2ab9d11f13b955164c5954517d155c692085b1193155be2fd8f2aa8370194a0d556d872e008c1548235203955ae190832300b22e24a324307995227445f18b4305be0c1a864d0c917c5543e1708f5895171594455950f151555a686b91d4aacf01bc94a9422a31308044b0415b80be462478b824d02b5435e9f1825b22210ba686b82e705d2257286bd0d713a95596178868924b552b632b863d295a47129bcd37913a91b4e36989ccaac712f425d863aaac3032c73a536fa6de25caaafc967252e262a9bbc4eb02424dda5e3cbe3178e261aaaec5990535554eaa980cf12e5101e3bc82b71932) (q (ReplayFast.packedGroup 6 0x3f34726878d0f0649aa2cbc21f151e41344214573820a0c0c3c38949043e0ce449c9301127e12648fa91eb25fe2502178c303043e123c17881050f0e24e4421894928ea4c043c89359127d122e94b884285e3122c1788b808917210c10f848f28ea1e343c1830b1561121e01b916f1c3e4942185c843043e0c2c243848f28ea1e443af95511291121e10f833909922ae489f844886170414185445ba8ea210a229c87314cd0c2e42184dd0616087c1b4c48f097e1d32185c4dd043e210c15e8ad914e90bf625d91090f1e400c54e8842843f087ca8282fd06d20b5c42194ff1062024c1854369843e0da4083894886d3114c17eca87043e539424382fd05ee2e0217ec21f08b6137435b810710860bf44a389fb15290bf610f884305fa0da422d84dd020e2a1c49d82b312425252243c21f10860bf41b4845b09ba1adc083848b090e15cc49c94af127515ce4fd923b14f5122e42183690c7a251c3f782cf18a6465c24587d101561e0c6504487843e210c17e836908b61374243863d020e15cc49c865b042e407c1618b808ae7116c54384dc85fb087c22d84dd020e0bf222dc109043f165c2b984dd08b62a4c162821f1505165e2b984dd08b62a4c157821f15060c240738ad0843f087c2b984dd08b62a4c4a282af08b62a4c2b984dd01e227e4418457388b62a4c08289450ae62b544b78ad08ae7210c22d8a93020a251407883030f0e2b4424a82770c7e2adc8fa8aaf23f2018484b8abf1fe2550c567430b857a0c2c39c878321b6352222dc45b09ba2a1c2b98ad088b7116c082894488b72b44421845b28be0fda22dc45b15aa2b4413b8ab70d12461455f91f923ea2aba22dcad108b6137454385738b2e251222dcad10cae20fc4208303020a1e1c4a28277156e47d455791f90ae62afc22d8ace8b2f087c541884321ee0fdc24a8105051e2e8431f84dd0fba47dc15e874300ae017c03092cd1f7e08a455790a303f22b3c2b4952c843f087c1fb8ad128be210a10fc10509ba087c2cb8ad0843f087c5498435255a1a2446b88430b5a2afa10fc10509ba2b4410f85968b5b041426e85ad15260acc549810509ba20c4407821f15a916b608284dd107e20c415e880f13ea2b522cbcad508a720c45538842843f210c56886810566087c1fb911708a61fb210fc84305662b44181863f043e12645578831058e21cc5598fd8843f2b4442182fb043e50fc31f82b30d0227a418492f31d2e128439c82470b6d137e1599214898f1bec37f876d0ff64032256c9010d85122e421849506d218f4970445d9fd21a9a1e7c3fd091e0f3c872445980c2227420792da88a71d0c99a883086d30da41fb433ba97e0cea1b4c10702121374229884309ae0da435b845d29c90da608484dd08a6251c10b8369127e210c22c848b0b72250420593e4891747d449f44598b3247d44a043698212137424b884308b215442088b5f042e425c1b486912a5d116622c8453020e1adc4a3445988a6539422984591086135c08389470d7a137422ecaa710611166229884309ae219c3fa94f929c9114e54c950487ef0fdc562950507ee2b140838943019e4a2c53743f790760fdc4a1845308ba2a0422c89f5159911661fb894308a611745409111011a123c22c84dd107a20ec537887305aa0c3439c873f0e821d9c86d86e321fe403490c917b1f9e2af455695630b5a2b1a22ec45909ba2b241258a6e88b30fdc082894288a72a443c38453058e29ba229c48f08a61ce43a090db21fe3f347e7889d09be45ec31d8ac7155a0ff424f8abd29a22d645cf8acc88a70abca468a6e87ef0ce4564434b86920fdc24580cf06964c9a177c1f905de0bca224c91314e910360db840783563baa1c1c375070611fa1afc3ff07f22fea18ec11925410c1e1838f3d1e8a17c47a34307860e17ec2fa8f48860f3d0479f42f39cce17e42ff8fc285df17dc3008fbc85d306c46f4429b98d23c5a122d3891c51087e804917883ef083c20641f1848a3c4a0cbd1fb171245920adccb904ee31f209dd499194103d608480f4827318fc1af40f581ea041409d813913b904ee09d810501ea04e44e8413b81ea04e409d810502b60b0c177955b1315056e07a81390276041404489b903ee087c2048fcd0f321b9c3c891190e220c5c35c89df12c2056c498819713160adca87419793723f343c790031392206c0cb415b92c2017c8c4815b017207c478c41f78d7e04e409d810501ea275c4e884131f9e1e4c3e381f7131602244dc8599091e0a6a0fbc10527c625842df8207238202244dc40f583ee03d409c8cae85b70214a61427f810a45da10dd29525ed07de06780f5099a04e45a1809303ee2f8c34080f105be3f2c37d86ff0dc61fec10d8cb1153e03f45ce86a308b2321c65485bf011231c426284ad073253a46268061080a02d210dc0f5027207dc5f181050d720adc18341f781ea04e45a180cf03ee32c433d8a9f24f23bfc07e84530dfe1ba43ba8c870ff640546548a9d193203a402b805f00c2296ca0b8c4c83ef03d409c8b43121a242c09d86b91f8a4f8c65482310b7e081c0448c711092470464387c30f96177c80186e5153a2f6c64c8597189903d609c80f503ee086c5f690b9097a022463c421b837631e489f8b4c83ef04e407a8cb90d7232d47e787990dce104ca268b4c81eb07dc25f81391e9e) (ReplayFast.packedGroup 6 0x1986008866a8b5700442d5465f802240aa2efc0110ffd171e00887bc81b3004406c45b980222bd22dbc011224116c600893d08b5b0044943456b80221f9a2a8c01124a514de00885de8a0b004486545018022444a1cbc011072d13f6008900a89ef004428240238022008a277cdc31b89136e32687ce87ef06a477743eb89e252a21ecc3d91d6606b478643d9837206c473943d1835235c2191c6b300f90c860d88ede863f0b8c45989a085e343449d14259a386096212fd2410b6109664ec859d137507de12c81f707ea0ff4637425987fe102c2098c5c83ef32142048c5e839f1fec3a19130832f0af49b840958cd2045c08d82fb01b60a1a045c68925450166a388e828043073c7148112803f0c5c3e7401d8cc2097a00cc2590f310046008831f28da113a008c01100b2006400e84212199007600c801d09de13f404485b28033004402c8021003215ac20e86988033007c18180210d82004443a850109de192402c8ad70032022c46588d111a616643eb90c11f420acc441408b802221d4010801f06061b0400c831f2182022c48d8903122e1544193840309c63eb2045c01f063e022c15980950b3244947c5832711f5025628084ef0c920c7c47c83eb2709022e44a889b13de223200cc4ef0022016456b801f0a021924473801911ca237c46285511f3a0acc8608888803f007c04588bc803b007400884fd09de21d489585b4803f007c045c021002203d427e84ef0b6a21d400e401f803e0f4445c4021802201642108698803f004400f80212256004435e88a68043007c010808b0b5a229a045c01100b213f419084f70bca4912010c021003e004435d88a6804300440838196803f13bc1d484fd003e16cc00885010c92016418f85ad116e00842cc8bd715ae2134a34817f1e95008645c88ad114627bc45b401f8022016435b84211cd216fc00f86bd117222b446188a31a961ddc302401f8a6e004602c8323011602541fb8011117a22e445688a70c7a23bc45181f70f921b0a008c01107b10066a4288e480230164191832103ee519404a801107ee239c20482030b6e02345ca401183ee16e41fb8095002218ec31e848d00b251d4178878d0f1e21bc86d90c50c8652544759405111100460fb80950b7212342db80590646171c73494e907da136c3c690db0c86004453980950b6e123473483ed09b61e443af878f218a49c465b801911de22349f188708033220c9f1886c802302540088021003e0064482880111de236a321c2d52389171e04584ad00b116e604586c9012a23ec24183f711ca246c02c832328ea1e3486d85b929d2234453988ee8b7301642df85dd123a19ec16a86a287ef01641fb81f68b6f12ec25f8902812b022c364809500b20fde18f83f71fe9025604588f7121a0254458850109de192402c831f064623740fb83d904061b0c3e48879119221541938f3a87ef022c361861f10f107de364808b811607dc486809501ea1404277864900b213f427b85ad0b6e16d444584171add07de48880f50226166c2d189090b6e2372045c08b03ee1afa1f5c7fd122907de07a84fd09de022c2da83eb022601642d6888b0e5e0fb420b81f70b36245447c889524ee1a0415c910f0f1d07de25f81f7122a23e444a87fd24ee1a0480041f783ee23ec1fb889a83ef12fc24684db0f1e43142e381f711050fae1f5808b81ea004400f808b0b6f016420d8aec87d70fac48f8903123603d402c84fd09de16d448b841324ee1e4c3e385ad1116105c469855125120f621f5c9030d72245c07a84fd09de16d425d891b02260164107841324ee1e4c3e385ad1116105c469916d0b7e0fac0468c048b5b03d400e44dd863238a20cbc0590a020c842779245032e404a245c3611ba5116e3cc82bd2155112625f82bd235d0fde24188b48617558c8ce42fd85fa254458082d715dd0bf617e82d326e50bf64c782d512f90bb624794750f321d0c18487910ebe1e3c86284bf227a18fca04929705d90bc624688c1290108a616287e2843f1a242698acb249d044e1148449022622fc10f411382260bc4888808d05fa116c1fb830b043e1e64373848b156a018420780b489174a548fa91f088b70c2c10f921715b5112618582fd020a253410f833915b50bf6178811305ee4f8ca27858705fa10d487e42fd843e0bf41fb42f185e213744218105043e116c22492c31291112622d821f091e210ca3a878d0f063f2c224445b85e21374082893b043e0ce454b4453a17a51d2178c2f1043e123c421947505661e643a1830f043e123c42182b314b218fc90042f185e20c0c22942f184521e643a19141061d08a610f848f08b5044e10f84d705e2044c085418b851e062a089c2f1022608a442184dd043e123ca3a90610f32114c53382598e861a6a114c1130916134c10f848f0d12512c92e8ca30b59044e42182f109ba087c24794750f1a1e0c0898939019e299416992608227122c0898a7b05f2437410f848f28ea1e4488c875f0d120bc426e84d7150a1b24147863f227a0af47b186710622194c91e943b0a9a08a4859818482270bc426e821f091e210ca3a82b30f321d0c9348a64821f043c089825889170c2c544830b15b6122c10f45ada39e0fda2cbc791223215ce068919485e30bc410f848f0ae6165c53d84c914fe2dd45324597843e132410f848f0b2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1430d838d08e224061c8838d0dda11e43f848f799fa33fc3488cf891a712d425989011aaa34e23fcc4270232133c420954700ee00e40cf84eb0f860424233843b086a008c1a181c50c4a506c11141c5899e01dc21388412a8e00e40e287c308ce041c053819f09d610d41a1847108e611d408484f30fc2330431487f91c4e521c4848293122e334a464cc0f080a3002446c63b080a2fda429cc0d080a2ffa419c8410b7a487a136cff92042136211ac4c5004906163078b588227138421084cf030a01ec0e28089023208d4259858b07ba041c8e9945b27f6028402683df10663304314888d171a453418192b304da044c464851d10a509b6711826d03052236210849b278a461c2dc862b200920ce0c284cf084201ec0e281be8c6b24cc5a742358842061403d810729c2185c2678421030a01ec0e28089020e518c5c6914d243e16fc04484210d6e183c9fc81870f5a08d42d6c49705b508d626b93f9122248c448e82031b4a24346d383611b45071642087c308e222320c2c421030a21043f083e6804b19ec15e802511a620ca0c2c1bf19820614210808906aa0d3c23c81190b5a183c1f384b70b16474c0e28085119213647bd82350c9a18d20e2c1850b5a0d3c210846b0c1e0d54238847b0606133c47b81c510a70a4c3e745ad88420d5c238847b0c520f6c26784b90b5a01dc2f545ad82320e7604282a50d4d061608384210d6e404c1f283e90b7e176c27086170c1e247c1ce86b7020e0c0c0c2829314ee278410189f6873b1adc083891f05aa24e20c2c42123a60e947ab8303023209b42d6839d171a4d443ef81850c5600421cec085073916b6042864d0842474c1d28f5706060464136839d82322e340c2839d10a609fc40c85ad045e1a9a136c4b3099e0a3c13f847f04da553a49cd0a9126e1ce486d8f030d4619ec4ee493785aa44c248fc4d7123e2484499c96504ee2282490c4952276258c8d18956923f25845a68b4f057a43a248ec91d12c22d34a218b3a923b0c0c48e836f16521114912863a923b25944b1881f12b5244e4898f3e923735840578d9c922f02b405593d6922b36c49e980ad1c09071629381c525cd242648a8917121235ca48bc1b5036e35da48acda91afe06cc6e44913837239fa488d15b29ee09dc87c490d948224ac3988a3e921728a42028a2a921306e46cf490586aa152a464c5c709ee1594314454b8abe152a293c5271191240e03a804f004500a601481a49203354c6a884b891fb346468d84b891f7442c08547ed8fda1a542fd85ff25ad1fb63f487ed0ebe1d0c3388601061d23e6382881091ef14748ba4225841e0d6420c82250097480c022804a91df42d436e87830ece2a32475d45b014e0e94a74874e91cf140435a48e586ca0d846db48df8c1a483436148dd9d2223740ab8e788b2f165c8ce48dd82b23a4246dc8dd11b6295246ec40908160a6a46dc8dd11b62d642098c0891b7236ca9948dd8536301c5ac88db88260ffc60948d38e721cec3c190db218a434c67848d1a0a214942dd4697a73e0ffc34b48cb8182008a3a0c2f90d5a54c20d0c58703410c1e29385b485e70bcc1838f3303523c02183c1b70e810bce7c08ef303563c92177c30705de17f417948c98a4218a22a7d4cf0789069628683610a66153a0cec1a503391b4e0d286d2918b06945e743eb834a0faa243c1a5090d087e0d2821e863b06949df4245834a0912089c31d022509fe13f811285b70b6c08946cd8d9a044a461d3770225230690781128d7f1afc08948bda4b6044a07ac0f5022522e60d291f0916f06946fd4225834a0892353c6a7022522d60d2938a9167069472a48b1834a417a456c1a5211d229e83581128d031a0408945ab8b56044a451c1a524d903ae0d280ea913746b40894895834a460a446c1a52081222e0d29170911306948b7419b834a066a441c1a5206121e60d2910290eb06949c44873834a28ca438c1a510e521be0d290848b8f171c089486d834a2caa433c1a518c521860d29136825706940954855834a24da426c1a513c5210e0d28f529083069492e400f834a003a41fc1a5257520f60d28b80907741b408948319822044a40dc1a5204d203e0d2929e824f06940934801834a40da3ffc1a523f916f60d285bc8ffb06949da47f5834a47ba3f3c1a513e91f860d2909a8fbb069481747d9834a3f823ebc1a5201d07360e68112823f047c08947c9834a40fa0e1c1c3022507260e481128397072c08941c7838e044a044c089022502160428112838b071408941bd837a044a0dfc1bf022506660cc8112810302040894125834a0492111c1a5044516a62d48112843b087408945bb834a16ea0d0c1a50341048609081128b5f16bc08945b5834a16d23e1c1a50fc10a6e6548cab0d9203d408982c10c7e0c6418b8f63287a476c8b7829a8f7b034486747a387ea4c1422f91548f0f08ec3c381a9034e33aa3c3cd0f035a339a16ec10705b91dde1c884250d911d060d88edc8e231d043888f448e8306a40db8f0c8e5f3c7c76c81b11e2d1c460d88ee28dd31c24a3b46d380ee1f8210dcf931d3606d479440118022086a18ec011063909fe008827e8d9b0044ab646bf80224e6a04ec01101391aee00890a08d4f004496f469b8022422234cc01129351a4e00894968d03004480e466b80224b92333c01123ad) (ReplayFast.packedGroup 6 0xf3e2e483ce8d3f15ac8b080228d1f04840c3468b8f0e4abc0c24665803252022dcc8c7086a126439b90eb0cca1aec2dc8fea8d03430c186466f977640d45ec4605820e26aa2d6c1170d1d16a604485ac834b17d40d242db81120b6a12fc43d04bd168610e88c28ae708744604527a64a0082263c4890ae50a06261828088bb02543f34451822e240a213c5a9114d0eb60b592468677046c31784f6860706ac949426b829e4f2a130c2bf21dd08d604286a6845f0a9c34041cf864e1d743ba83ad165d0716302877b0ec60c9c95440fb8bb62412012c0fb0226041c117804b09ae00940e2827721522d320e2c9dd1382195c6d08920804b03ec089826b020e08bc02584cf09ae0af401282d704ee029c8b98cd722ce3832012c22f098a07141ac93990049071611780fb0226012c13581071c3a0af4262807f0d3a133ca13864d1a86459c25c8f850d16243416a8b8d24623a8c7c78f55243651044ad40fb86061a741358107045e03ec15582ad05860c0413081c5039e08d44ee867b004a0af45618405137e10847ad4235a152073e0e2826b020e03ec15582c3045e258442e885b046a2d320e2c26b01f60aac1618107045e135c13b81c5217e258a0e2c3030d3a09ac08380fb05560c0415682310cae135c1178277020e2a9c9558fff139503ee083822f009619e407d833b1242073c8f140fb89c6041c117833b01f619e40e29173084e080c4b08b31019e328441c9212884f029c8b98dff1c020fd415e8c90838b09ac083804b045e0cec07d868b0d1a12dc33c81c5265611441f385bf0c1a1a8c01087f30fee045486286e30b6e109c92f92c11906315a228d32b23f64fec2db88b9084f171c01081210a4e482c2df886281f7041c117833b09c203ea19dc2d705aa258c9ce896081f707e433c80fb22d2478a07dc6270c2e041c11780fb067612dc90f807507cd0cee05391731c360fd421340fb8c4e185c0fc84b7020e08bc02883e701f645cc19d8427966229dc4df433b8c4e08bc1fa8e0881f70c0c34e83010cf22aac18683470e721e0c3b390db0d42118c8b980fb10fa26fa135c107045e4564135833b084e225c44c823517d9109e9f0833b845e4564135869d0606262c4ee80250566101417f93f684d7135c13b826b22964b3c9ee426b89ae09dc85f898c845f012c083822f05aa09ac19d93a113750cee89d826b98f2238c47089b9057a1f92117cb271652255c912833b0c7507161a7842107ca0f8c307826a804b009424d867b020e07144b0820305aa08bc4989307057a53ec2df88eb205108be4b082d50cf60af48b541c58cf6012c4dc89bf22fe0fd421481c5126208449148960838b08744b080a722e644d20d7d40f163500960258c3d098a041c4d582d7119e233401241a7a31e35ca0c2c23b030a06a40d88d1c830b343c0d58d3c8097041c025415d845e0a3a025c15d084e0e7c02583e70c2e18347fa80890fc2533c714404b80ea109c0c2804b073e53849fd91fb10be185c306860f12063fd40e28089299e061a0c2c42709363ff41a7818528c60e520aec1a702ba11440d786bd1621114635b86bd187106be0d3815d02e204244cf8c351832195c17585c908ba1a920d3c6b702ba2cfc0b881a713ba2d3464880cf098e49e20d3c1a7035e44ec4b141af8cae36820d3cb3314ee27020b8c66f29a9057604481af084e071435e80a70d6e1fe40ae81a702e226844e1896500c2082c04b890082e3069c33d865708a2082c15f85a107f23ca43108061296e05c46d745a1954e2562228cb732a421a7c4ca41a786b2069c33d8657101a51443ee41a7a3f2306c53b8b3482bb1fe40d781c5014e1adc16081a704161144908931d1bfe18940ae4451834e082c16087f9038a029c35b8451138626bc4b28569012e0572228c1a704160b040d786bd0d6e114417886fc88a3069c16081af13ca44bc8fa895a834f0b043fc81af038a1af405386b716e616840d3899108a2254a2d0cb13180211460fe856902b9069e3fc8df9038a1af4228856902ba06ac0d38e15255e37ba228c6570cf6514458141af884e071435e80a70d6e45cc22880890ff224ec2b4887102ba0afc61b8c17133a24e4587415d8bda37e47098dff0c2e188470b8e150b4206bc6f7817102ba24fc91f8df290e3082c4388b0e927f358c0d88d5c88a3114415e835922e6029c708952507f22cc48a189be88a330dc60b899d161e19ec228493b97fa2c6c62c89ab057e450a49cc67b01fb033c07e47dd8fba254a480c9011272357c6fe8df502ea06b46f54939927237dc6b081ad02e237b249cc16f02f6356c0d68d5c920337fc6b1817b1c0919be337939080ab015401147dd960e47e458141c589c20712347d30b1205136e1b083671b2a06b46bc41c58112048c0e2808901061adc08484cf09b610d49d9900510c24824347868d0fb91a3e316868f1201244674689111cd606e47774911835a06c4749490d854a1a3a480c2230041136e084829309b51f76111819f0041071604484270212133c8fa890d122224e411184cf084e24043ee81c49273133c21391f5121a02243129487038b07140104933923a339c48fccf5036e33aa48ec91d036606e468e491d9a7a06d468749118112133c21391f5121a12cc1e287dd1222245e671823b1a7a06bc67549118112042411181c4921b)) (q (ReplayFast.packedGroup 6 0x218401186c30a5e4c6485941ed970a09020dcc2810c2e06e4312801b0a66189c35e89170016021c04183a9062a088c0a281f9019217b41e3839f11fe3fd432894e9243e11ac11b88d70cf201443e7844d0d4248140b283430d76141c11f83670d3a156c3d287ab0f121dcc0f685cb082a2ffc5fe8ba70aea0ae443b423f8a661744207855b0f4a1e240f682e117ee3fdc6008ba709762b7211bcddd1185002e140800b286e22e417486270d7a0c5405686bb11c61f3a005c8b5001a0c541408223028a189c312861703f203242f6803900620e4412087cf02ca002c43a81b900361af435d83670a1614cc2ad87a50f1208dc350885d03da02b41e392d905d107b60ad8b1b15e24f74272415b85aa07cc0f685cb0aea3af2005c31505021f3c1208031001622d431380c910ce1b0c26984dd05f2028431a823f02b518d635e86bb015a0ba226ec00d09b90a0618a80c9004233dc49986c302b701dc421881a8193041c18a804b09ae1adc0ad88930192012c18a8c0b181a264c32b867b2a55032618a86b709ae041c025815b11260a041b78c350cf6168c80280c918410a064cf899d0b464014140899682b71adc02588b5020e135c01288a10416056c15f85a312ba3cb41fa84050c2e23dc1da86351ff6385404989ae82b7056c4f0495d857e168c9ec48f793860dbc64944dda77a42ca18ac4dd11ee0c543e7495b804223de03b890c91bb237447b4959a08a0f2a3f2c03100ea1f924a6c1ef211a0f2489984e4929305d4149494782ea545a27fc4f109fe16cc467494588da48d24a1c3bf0072203a4a0c5810b6924fe7ad8f1b03523bb237ed4491af5122e2458dd11f4a0d947d4448b8916373c1b38fa689170d8c24542a385461bf2217c623085d24ee77081b11e5124860db81b11c65247e490891e927306a46cd493180ea4162494ce37035238f22fdc72f0e2206dc0d885fb1dc11cbe39785ff2add1cbe7c885fd1e5110367968f990bee3e7a1fbc72f081a0fdc7af491f942e247c7a54921942e06dc0d48f10923f06c47744865808a2192489d2af003d0a6e527934107fe0a6a00fc01f1982244a421c6891085247612882531d3d244e18c802100ee03d4486c93319ee1f0a391c03325dd17ae0d185eb0e45169628885a4920b15dc1354903aa3a301a1e7c097079d240631d8a9d181919ce246948113d61e343c88799094e1d9c3af87430ce60c3c4d9830891ef36e499c8d7491cb43540c345d18ba22c2ca508bae91c705ec11148e1891a42bc44e48d38a0a1ad22cbc31920e5120e25d84830b2d1f6621a918525590bf60fc82fd004233dc369431f80ee1f6437e42fd923a247a092c26302be0492170cb0f17660b8461b42878ad60a1a171c2fd063e0b1c171863483e307c478b48cf822a046401048cd87824e9a10dc21b122606dc0d98eae86bf0d7c60a841117e9221698b802500be2212462ce150756383a353c037117106e63538871036206e473b48c390ce0aaa460d05120f201e2453ca3b081228e235dd4e70d7606e40d68d9a9133292c2028a40906b20d461c47f785761fda44bc6271d3521c6a8086a690cf1a243614863867224a242fc4bb2ac12176879939490b75454518483986322152285c50d0a1614247da480d9f32276c7c5480989da1f7a3fcc7f9056e2eb485d932f019e01844c847f998462ed44ba899e8fef0b044f8476d8eda2ffc15b8ba68edb0af41578bc08b0f161c29343d38eda0f4a2c3c5870af600823f9d3f929ea3fe23f2c04500451bfe37f85bf19d11b6e18c843503924abc04d903909661f9436d81b104762e3442a83c48db74abc36d8d2a8fcb349c36dc1c902de0c5411146d5863600b453694db0e8d1a2e28485a58a6a0c0a04dc09b299e026c21a80892441163621a834503091546a0d802283ff058c40041d58102008a091c1230422085460f4123945e085c529409b88e2119c04d889103924c4c1c9409b8246026c34580f481374abc01b8123022a12d4259843908e2119c04d8393071e4c0c2b485210aa2058c09581c30b1a398c04080548137048c2388467243a0e343458b8d0476045421b8057255e00dc1ac843b0102008c01e94450092412482d850709c6042c079809b19ba343c1288d208137026c69e8ce104a2355a04dc435013617b40ea8cd119ae094466c41d58aee202438d86d50b4a23dc469814f1ca1026e1f6842d03fe0f1cab1919d0f321b9c05a81d5101201cc36d809a8d172e343454123822a10ec2338089006e048c0958521288a1f921e8cd7d035a36620d3c1a703660f423f3c40914b917d618b85f487a30f446b945f5a55e17d43e74601847606a468a45f590ce03d22a7d2ef0a9d007e18c80f50fce007c3c38ce50a4641d491c90791189161630085f50b0a3cbc0d68e8485430a8483c47e7863200823f2c083004517961f283e706aa185c2f247dd9bc2371c0d88d988ef70d9c4728f6a805317d4014476389d604aa39bc7f100d11bf642184b880ab11d4238843b00a91a8635094e285d337c4a6581b905d11af6a5b86bd036206e473846bd9e1606b475746bb9ae206c46bf42e985d237c2353cf0f1f3e06b475b46a58c9a507c2768ffe87b34c744e1809712c9006e1ec94dc801b006c0069392824b535c092800d20f51a8e9988f248d431a840d881ad1d4d1a8673781b91e01) (ReplayFast.packedGroup 6 0x38540588dc9279a3e0402280311ebe0eb411e920725723b4474f802106b206040ec87ff1cc23e62031c3191ebe00d47cf80630c264202031c0a31b92031474f80351f3e505477d80631da23e6407f935f006a185c7cf40ff82a242c438087090f621e5c0f28e14818b05bc07f40a3806a3e7c30b822702f63d7a031c31900c600d47cf81650265018e01a8f9f26ae37242a28f93015a38540b29044806b043479680c500c63e4c01a85bf015e02c410580371c2a372403a86a7008a049c18e862911b6041c0519206821b031401a8319021a088a062c0631f2600d40e48f2d018a02bc70a40c5806a00dc0628dc9063e508a062c03503923cb40628063806a0d0c0318ed102be3d7a031c11b1b920a9479680ab1c2a00d40ee80630d4e01b41d494c91019018e08d8dc9054a3cb40558e1500c60ca41f693d9191d018e1528f2d02363724705870b0e2a00d40e18efb0326018c7c08389042e0b2c9714389854a3cb408d8dc90b7e00d41a19473081a05dc7af4343854a3cb408d8dc906863b44705870b0e2a07740558e150652018c01a8a0127e2377c10b8efb0af24b8c0c988e905960f1c9c78f80868700d408d8dc9054a3cb401b80ab1c2a20dc822411b82360ca618b8f5e863b03d401981150fca1a9c9038b592615046e01a83430066481c15285bf006a0e240bc840d1f320ca476883431e5a0c7477d81d70af2018c1ac837f02350e261948ed1068601141528f2d063a3bec0eb8579006a00cc03185bf27e64dfc1ac837f1f32103408dcf8b0a1a046c13583a90d4d0d0e152831d1df600d40198f2d00c6385403983431da2058451e950d06b20dfc7cc8f8b0a1a4d3c3d287131106336a1a1ce151e5a3bec2bc8063006a14e4744831f27e10c7601a831d03850ca6a008034863b00d418e831f82ea3d7a18ed4c700690a9601a84dd021b05bc7af4063828a018c0a0803480c7051401a8f2d00c637240ac84731f32070c44d4063806a3cb40318e15028a50040378ed1029e3e641c4810c80c7018c6e48035028a0a940a08f2c854b05140ac81291f31050618c80ff84460722031c145006a00cca1140359d3e018c01a80ff054a372402281451a7a34fc9bf8f9902960502152c15702a6052418e416d89720a9418f40ff873a3b44194802100c634f469f80ff28c63724369816c81ff0e747688063065201d401088cf006a34f469f80ff0f8602240b691071b9201141a1439d80c60ca403a8021119e00d469e8d3f009e362c86a80ff07ae0d0e25c87d7073a4e320b6c3291e5a00d474f8e0b20fa05b2194c035107203d4a6c81ef87da4f62036c3bf007222e201ac0631d3e16fc7c981ef1b9201147af843106860c640bd832911c6394c7cc8fd70056143c29991b70e0e1e2c2ad835906c201b401a8f8a8687018c0f78dc91ebe4ae41a180631f2607bc6e48f5f1e5a17e401084751d3e3e6401880751a7a34fc0ee920706b21f0c730447583024ae2218c14525710ca618c8625044d0c767968f9902d23b420f7ce9f03de0ca418e8f5e86533e4c2df8f991fae143c428431d818a165c79641ef818a3cb40f78f5f05fb05f425d41ef818a3cb474f8f9300c63e642878319044607bc77d927f1da205960b28f5e83df34f469f831c818b02c47c940639c2a018c79680c5015637220b6d0b1023a3e648d58f8a818b018c7968e9f02da031401e80491da2051c9a4870b0e06256c08e8f8b077e0dfc9948fa1123a394a062c16d018a00c403180211e5a3a7c3118f9900d605542878359084a0dfc9a788b321063e2a0b6ce1500c6043479640c580c63cb470a80c5021b02bc7c940c580c63cb474f83ed018a05140f7816d00923e64287895b0112464c7c5811d0e0e1e2c9a78359021907be062814500c6008403b8f2d1c2a3a7c768804326921c2c381890d07da04747c583bf06fe04369ec8430818b018c7968e151d3e03147688043028e4d243858703021a04747c5837f00dd0436031895a818b00c40318f2d1d3e4f5451e8f9906b20dfc2878155269e3e2c3d3802f0e060bf47e340639c2a3a7c69e8d3f00c6372406281bf1df6423438b86cf021a3e4c19481ef02833b440a08f5e865305140b3847483df4d2c0a583291f3104360628e15037e3bec846871b0f3607bc2bc80631b920f2495f8f99021a17b42e78d0b0a723b42086c0631b9203140df8efb1c2a423438d879b257e15447cc40c58632018c6e488e31ebd018e02b8e151d3e3724013803f021a02b47c98e530b0206fc77d8073211a1c5c38c87050e9642c47cc91ab1f160c6c28c811d0da2018c062832a8b03372470a8319015a21547c9455182fe142e18c82268a0f051426ec319203512ee18c822288eb4d2c768447382b2054c7cc88011d3d105681e9221128a419a1a1c16b1da10c5617c847508e6213408142e181a208145c342a3857a191c7cb428188721e1c08c858109ed08fe6ec83e6846f53c4453840f148905760ae87ce83db4b1c6ff41338c32089a08dc5350266156a064c31501920a0411186250c4e002c0418087023604643a4887510821f5c275954717d61b0c269883d0546328c21d85510685046e18a80c903da046c08541ed8502189c35e831500a21f3c17488e3037302b435d411b862a032411b84d50372245c005808701060a0431286170de209040f6811b2372))) (q (q (ReplayFast.packedGroup 6 0xbdc293407f940e282c50480af067234b44918791079644649dc401b8006003435b84d30d3a17b401a807f028e233c0108029006201dc0a581350002006c6a08f2f03b6281c5048339124603643a081028003385c6ff85750a72010c0ee800082971adc014802100ee233c001800d09a617542ee85870d5604cc044892f0296335c03c414ba2e60ce449180971259051e3128003001a1adc34e85ed006a185c35c94d9007a04b429a8135028e385c0df91cd1df9051e00d8e11037e37e40f48a07081e398209acdef00363a8203fc07f0c2e1adc3128003001a1a742f6803d01ea5364096814b025f225c6f78ea1129a068a096ce131f363e444a681bf1df101fe08d860f0236188c014812d00061a742f68035025e39ec7f38f2f1e52145403f83a907564c8c793412f828e37bc0578e9a82374c7c79581471d39000e001800d0236177412d86170dd62b4a08dc003001a04bc010807502362b4c7189466825f000c006803d01ea406c31292b9025e3b1a001c00d006a00ac09a803d01ea000c80d8625257204bc7328ed31d9a3b3c6c3836706ed04be03a9375208a520ca77932b096e483201ec6b90445000e015862702ca04d4015869d0bda00d43128167000615d401e879f03d204bc0d1c1bf1cd904be2ba879f03d204bc0b7c1bf1b2104be2ba879f03e61c7481687010f1204bc1fa80511ef9000e0b2813500561a742f6803525b206fc1e38167025e1eec3dc86cf0e2a000c77b8e6d1df254246c841679d423e547cd95091b9504be2ba812e82cb003495c41358c2e00aa097c5390b95046e46794c10dd6516c66a8629118e158c08d40ff81623b32015c6b7005200840068035257200ac0b3869d01fe4dd48a690d7271a483207fc0f502ca3b4c76081e1191e3b22015c00d25721adc01480f50042063c34e803501fe14540b3802b1e5e367c09a8257052220ea015c5ed025e372c0ee802a825f03d42f680410086323c7c181d9025d059e01480f5001a134c2ee85870d120a4c0448d27296103fe34e85ed1cf635dc02080431d4218540588e9a808715d407f402b9b9635ac2ba85390056010c2e6412f81ea010438e87010e124d6c3cb812f1f36095c058862305223d6a0b2cad30bda3b4c7328d870aea1c7481687010f1213942e6945507ea188c766410d8482098c3e7407f8aea14e42d3879d0b9900062e68001008723e43dd401b808607d2006c6b7001a006c467802100ee00a407a807f0b0e0434042810b02670be4349410d8c1e05ba03fc00d00360084099816f0c52043435b8029028a1a742f68035010a022403f842b06b205940b3837f02da068c0dccdef015635da0d1c1a31c2602ac6e341a38a2a15d4299934d0f4a1e9c3c487030b9a4cdca85416d9cf63cac1bb8d9e82cf0d6446780350a5e1d6c0b38e7b1e4e3cac08e92d52699059e2ba869d02da078c0b38e9d0a66333c9a6416d82da37ba0b7c6eb11c905b67098e0f1c3224f432388f482cf1a740f18167023a3e3c7c48a710ab1059e0f1857509a61a7438087070f121e2c2e6934d0a6234e428084b882cb05147cd8f2f1d420594375837f1c2e3e343e7811d02d61c0476987091d15059679781871b9616b40558e168267043435b801b005200340a280350ad210bc04494df02663e547508fa31f1a0eac21f832c826715a400d80290112537c006802100fe233c2d8814509a617b401a813302ca34cc25c4165875652f2099c57502663a8c74d8e990a224d8471585170f6504ce28a85a70f661c1472788108237068c282910a821b003400d80210052022403f807709a604340d18689291d04362698589021900a6010807709a603244208165033d006e10e80c902da08740648221001a051435b84d30d3a17b401a89170c2e536431288710d7a006c2ba85090a66046c1d481330d760d9c014934d0f4a1e242e685cb07920ba4a7794b324fe07cc77a8ef30d5a2182099c0350aea05140b386eb05d223b4a59411b8a6600d42ba814510da0ba41e488ed0b961eec3d4934d06b20d9c1b093290d76059c765400d8d6e177408d8aa30266088410e80c9001e00340b682e929b2136401881b90d7905b626980770e9221040b2c7d7021904ce35b811b02ca008403b816d0d7204ca0b6c5dd0346474c98a83e708f20d5c2f58623030e0634134946a82cb008403b8aa30bba134c45981650346474c2c4947d2629059607a81338bba200c085411b8bba1adc03a811b01ea0874467802102665014213816528b6442c282828f0ae50596a02816d043a05940c3416d8d124be417c914c82cb109c07a85dd0aca141447d41338236087401080750bba474c09994631b16538431181868267046c10e80212536474c9c685dd241a13ec2698ca30c9e08e4120411b8bba0f1c0a2869d0bda00d408d87fd10e200842ba86270c4a1af400d85330b961eec3d4934d06b20d9c90286ba823701d42ee868902364fec5e293928237134ca2590dd062a21040b6410d9946193a07fc1dd0f3d028e03787f50439018e35981090d8100d607f80631e5a0ca401a8f9f014618540fe820b2a6903fe01a8f9f014603fc30a83291a7a02249ff86c481ff07bc051c0631e5a3e4c05780b11c2a372405180c5820e518a051c0631e5a3e4c19480a3041e085c209840b0112301a051c0351f3e018c7968f93015e) (ReplayFast.packedGroup 6 0x1b22110c20315e1000e15e863f000619e434489eb1775000e00f920d0d92237c30b800284271a745bb886b10d212fc5ef878f0f3243143a18bd1057a18fc870830f05da078433941f5803e095c94b84551776437414782bd0c7e3d8c36492f1287600020f7c1ef03ca125408389a50c7a07d44d7821312d6092c4aa42138986084c4aa929112fd084e26182f7249e0af4065822b04a907d6012881f0b8226a20f8c0250d8107be00f81ef0d82041c01289ae83df07bc34484cf19464ecc1dc8e1c83df041c4bf810703ca401431b82b3092a1adc4d483ff0426085c7df93d327b624ac96587390e7605f422f8767218a4794a3c91a90d2907ae2d1803483cb079462181eb003e2fd453b8b1483d7041c4d141e5803e2fd462282bd17be1e643a1830f04062c520efc4d5241a4ebc1e541db803e0a4cab441d39e52367c1b18f2683a3046c76081551cc906e600f8866834f18cc3168240834b0afc22041a389024c841b381a72a3106760ce80208337007c361416d9f223a6c7308ecc82cb3da41288e4682bf007c48184092505056615e947e82a7007c0854151803e5272061ca1b003e030c50a8291141e05443f7821702b228340a98689044e34349eb840b07fe284446b8a1282a7007c0618a15141e05443f7821714322874398815282b3007c0618a15141e05443f7821715ca054e083892482a3007c0618a15141e009435b8a1c8187007c5078bdf0f321d0c15e830f040627f2039c01f051500fe0108037006a3b6c03981111b3e00fc0468e39278e030c38b8f170f2a057c41f850326f5053e075819f0c9e03220a6cb451696012c594414b819e44b207ac05107c9007e07a801e805f00bc0d2414787161cda086c07b29c1042603b81058ec6067a07ac0f50212043207ac0f5090e22249578037062e0c64082880f07ed0416082810901ea052c48f8c4b028e1b4a0a5d427037655c20a3cd591a4606dc6a2410d803e03d4086814b06324abc0958317006a13ac0ce814682970b0415a8be4821b03d40868319062e007c957812b09d606741608147006904360a6833917da0ce407a82b5021a1ae465a84c90bea489c01a410d86260c5c18c814f01ea0ad401a814b021a066c11582f30e6619d20a7c4c90be90536489814d020a03d44c682b5006a0c6418b8037021a1f244458146829b244c0a5c0f506320912097c12f006a38d40d58e38828f3bac0d58f16826b04d449c8da8826b06c40db8d8c825f2484494412d8e8a3f32086c0370f9213ac41f819d123e101c0f840ff9f223c240d68eac80ff0f04010403d9d1e09347ad40338a021b0a00dcf611e2e3b14a148db080070004a0586b30c2a183c00185dd00021adc2f68035006e006c7958f290a1200cc2d686eb001a3b0499e8d9e80673b6c7928f29028a37fc0f5904f02c23b0472883f9081e2cb200dc615006a006c01e81ab006607b201ec01b0c2a183c00185d9000217b407f8029805237e4019c0af1ded00a601b814500523b3401980ab1be500ce057807e805300a401a85770a1214d413583031d120d641d48e111062231200dc001006e18543078003028a17742f680350b5a1bac00d8d87021a36442848535035615dc135830306b24194277401b8002000c3558615006a006c0d580b11ded006e2ee85d5022a134c090922b0872006a001c6b90bba000c019825b0dd600f40968159291104b6086814d0c1e3b3a086c60f1b8d00f67608d9f0c1e3d32019c0030bb2000435b860f0c2a1acc01e8f2b021a3b040a88d9f006652d4138410d8bb203fe682904e807b00f4014407f9be634146b1403d829e413c01e8d051be500f60a780af209e3d6c1d68ecc8053384c0578f908037022403c40038bba17642df80010d6e17b401a860f0c2a1acc001808d04b6029c3758ddf2896006c5058a09140a281c4ff848d097e0ff45ca83f114b23b347c885a51ded006e0e9800d03a203fa006c6a31d81000e8278ddf1a0a140c5008a05140e0ff47948e111d9a3e4477b820b24dd000635b869d006a0034001801b0d7200f401480010c1e519c042814a80031adc01a869d001a000c00d86b9007a00a42f6810d0a2a01fc70b8dff1ac615d40a98001266e37cc3808789025a173482785330c46384a096c12d040628d44318a30825b200c1e587b480ff1adc006800300361ae401a869d007a01fc6e580ab1e5d01fe01a86b7001a000c00d86b90d3a00f40868515005217b42ba812d0c52519c03f9337205a1c041d48789015605b479583590a6650bc215407f9b3e078c03f412d8d721a7401e8623209d04360dc8e7a807b17b4a51861729b2088c0978223025a00f46e58d631b8a25340b7403d8446055c85887070f1600f470b8e1106ce4d3201ec03d015a3e5201ec22321621c043c485750a66173404b85ca8037003400d8049021a4d540a3401b807a006c001800d0d6e1a747328df30d7204d476081551d9e188c0578ecc826b17b430b94d90446059201ec01b0006003435b869d0bda04d430b86b929b200f40868df302cb3b4c766894d037e3aea086c4d326ca4d9c33484e909ea15240b290b3096a043478e826f04f209243ed8648821b52948ae810c82cb09a41398e3e826b1adc018801b000600340a581471be604d47604147a6ca42649f18526826b015c03f81e303be3b4c7c193652132)) (q (ReplayFast.packedGroup 6 0xe4400141f58ad60c0207ecf6500a2382207cc0fd0956026407e80f924e6129c37d845f07a507c68fa800283d7007c0f841e5873e076e9198002835f0404702410b8c3e5462045d3c91c46150429084f68033007c58740038032022c5e0808b00322bc400f80190006041c0858bdf0f321d0c3b691a103c9022e0f28003020e042c04584bf056606bc16390e0835f022c001810702164b0c58d408b963a079400182af020e042c16390e1061212f439c8c3f0e5a0a740444003835e26b40d781e50116000c35b810b17be1e643a1801912fe4cd44aa4003800607940d789a900322ef4083810b091e076c2298c5483b7000c0f28019177a0b1c58c41af835e000c62a81e5003227ec5de41af83b6042c19c81e503d606bc62b41eb83b6042c00c8339177d076e35b808b83d6076c045810a83d707d410241db83ca07d424780191786316c15994750f321d0c9348b1e83774e9c15f81ea811707d413c401983ca006404581bb047226ac045810b03ca06ec0ed8bdf0f1a1e0c0fa82b5163e022c0f282290375076e0f2823918ad06ee0f2808b0216006400189a903762c6461d82d3097a315415e90e08117006400181e5011626a453b8b188117022c00c804b09ae07d435b89af04ee3102045c1f50d6e316200cc10704d2079408581f50032080c1398c5a80330794083810b04d2000c00c820304e6315200cc1e5020e042c13481db18ae022c1018bdf00322de2134c00303ea079458f8b190453076c58d4003803e17b4364800303ca09a411482a505160b0c17c89551356039c8c0428b84d2000c0f28229054a493c115810712aa26ac32d82e0845308a4152897f051608a40f280031f9e1e643a1918115e108b60468692845308a414581e500060b1411682af13e508b60f285ed05a24b1400184a1093e08b2168c1e500060b1425f82b313e508a60f282a500060b144d580e704510a2e083810a8007000c5bd828b00060a94083896a856b0b4c61942a583ca000c1528a77056a1f8c0738ae2856b079453b8003059e2b8a152c85903c909a60f281f504d229dc58f426983ea09a40858279820e26ba134c1f503ca112462d4003800607d462d828b0006041c0fa89af040b033c52b81e480070794134800313f6079413482bd040a000c13482b5054a09e4a2f8bb884f30814134864d00060ce413b868927c60bdc1558279094a50543be8f30856b079413c830e854b0ce408584970e76431480286370d2a166c16d40038006084e083828e800709a40f2820500060a94109897f05ee0914271863f0fda1a947cb421384d2081410992c30ef2042c2d489a4854b0af40f24205840a1814147420583ca09a41528bbf040a137a152c2a5019e09a434482f7055208c485d8fff188d0a961458268840b081458d4269851e09a40f28a7716390a3e00f85ed0d910a2e085844903c909e610b81e484e7116c5ef427181961a02109c1e51a9a26b20fac21303ca09c40fa802504e644ec4d4427383ca09c432b821304e6125410b89ad057a549a139c1e5042e1cc40f24271842607944d590a91635084e34e81e5020e07d41094269820e26b207ac4710966351c07a8d1483cb007c5ff801f03ca042c1348c01091e51d43c8875f2aa22ff2134c01f04d207943644269803e2ffc00f8bfd04d20794085827101164a5c5b04271803e07940858bfd25862e9a134c01f11e6079600f81e517e6041c4c8836f17f9079600f8b0317fe041c4c881e5174e0956410808883cb09540f2839f0832133c34484b908e232343284255803e2ffc083899100962fec0678c0116e22c0a0f2c01f17fe007c0f2804b17f6041c4c8808920ba1a5a110c2b9006907d60858221067207d40854221a822042c110825528062bc212ac255280644440468fcf0f1a0fec0f2827116390956a018ae305a22c8a110c0f304aa042ca08822105aa2bc2110d2b704420c3212ac10b047226a462a867b000609c432287ee84930b547ea8203227108e60ed82390492042c134800304e252043c690db04e609549db8b1e84e72df43218ae284e352043cc87432a6e036c888809f299a0a240ea426983b6042c62d8b1d045f0b5413441db84e209cc0458b7b04962c72045c2f921ba512c04586890cd20f2c906845d280a47fc11881db0cd643542ec822f251e1a3a139c2710492042c24680030bba442ca408653148d09c6124810b135a000c122929712d509561018664847308e4109810b04aa43444aa8269a56e44c212ac21304930ce40854239842608e408541f583ea26b211cc339135d084e62c810b0426315c56c8b1a84270af462b410b803e042c627801f04722eec10990dd045603cc6268bf900062c5c1228b770cb61ef2122c01f280a1b22109c01f189a2fe46288213189d08e6627801f17f20acc11c89a701e227e458b4239803e2fe4627823916ee11546264239803e2fe41228c51189e0bec62682270c7e08e2122c01f17f231349fa93dc83ab02140ea423d803e4d7a0f7c01f117d000e00f81ef0006042a0fad1ed003e1a74178400383de000c0fa8c510427084c16a8b16842747143fd874327ea0c320fac00306d2235446c8bdf0f321d0c15e92c323420bb2001c1ef03ca07d410982fb0006089c31f92c304732c5c00f82b3266a080c16387391eb24ff4792872d05260a7410e4227803e) (q (ReplayFast.packedGroup 6 0x4f12086c0c50842022c083810d1082474c1d183a50966058c08c801b0d6e133c27081bf0c520bb423d835703aa08d4812815c85db02141f4869b0a7a0bb4276851d0cda090413387ce85db13dc17082ec82c7022c08c86b70842012c2678435092e058c1a78bd7218e4a54199860f0aba40a403a869b11720b84119d19b18d9058e0258e1c8117006c062804b0042022c31293f91c39022e326801b018a0084045821d01470a4c3e7408b80360314064402985d652b200dc115018a1adc210804b099e135c00d80290116072431481070bae0f7c1f083b528c6362c02693f9082a000c11985b702420a4c3c08162811700a402586a68053006c2108115018a012c01480a30c52175c045803728164e4c1d2909d0e9e16dc81e904f0a564ecc48f82bb09f5022e083808a803f007c4a44033803e00ca0aec01f02b9171e00f85d08b83007c41a45b1803e24022d6c01f0fed048e00f812286bf007c1af45a7803e216a2d2c01f2869089600f82248b13007c4294581803e23222bcc01f11bd15ce00f888c8adf007c3bb4565803e21ca256c01f0959157e00f95228ab7007c4494559803e4fc22a8c01f26c5152600f8b728a63007c647434d803e0d32297c01f268d146600f894a8a2f007c81d42d9803e0b62146c01f0519145600f8d02888b007c2224511803e448a286c01f294513ee00f8a7889eb007c9f4436f803e0dba277c01f26b9139600f88a889bf007c51844c9803e22ba261c01f16dd12ae00f8c0e894f007c515449f803e300a246c01f1325122e00f8c0a88eb007c5b14473803e301a22ec01f1149116e00f8c1688ab007c5834453803e28b2224c01f1755110600f8994887f007c5b24431803e304a217c01f1759109e00f8b66881b007c60e4407803e30821fdc01f18310fde00f8c3087e3007c61543e7803e308a1f1c01f18690f7600f8c0c87a7007c51743c9803e28d21dcc01f146d0eae00f8bb2873b007c43f438b803e21ea1c4c01f16a50dde00f8ba886d3007c5d74293803e0a4a1aac01f0d810d0e00f86c685ff007c17f432d803e2c42194c01f15dd0c7e00f8b04863b007c5844319803e2c2a18bc01f16190c5600f8ae08627007c4ce4303803e2662180c01f13350bc600f896885c7007c4cb42dd803e25f216ac01f12a50b4600f899e8523007c4d04285803e0c02134c01f186d07d600f8b6c834f007c61741a3803e30a20c5c01f183d05e600f8c2c82e7007c5db4165803e2ed208fc01f176102be00f8b688117006c0628421014618a42eb8029022a022c09085b7003e00a400d80c50842028c31485db022a022c35f843902420e5c08f85d70d6e133c1d283db015e193440c830105521b34318816509c211fa0b2c01f008e014c0c540af803e04548028c970676405c0fa8e028117006c210808b003e000c051801b08421adc025806f015e058c2aa9255181600942224163803e1adc210804b04d236bc44c8025121502be21086b704d2369c6b380af1bb5028e21086b70052028c36d804b099e00dc9f681c8814712dc34685e48053012c0148129207a006c210812900061adc02584d7020e028c11941298c2e3fea014c0c50d6e012ca898029003e135c08382e305fe0bca014c01b0842012c014808b207a000c35b84210096135c083806f0465022e1a7849b20aa0e32014c01f00361adc02584d70b4200a49fc8947020e0b8c17f8c6b1c0d00a600f804b207a000c00d80c5084218a42d095130bb61adc26b85ed020e0b8c2d4823305fe193468289471e320594014401b8842045435b804b099e1484094808b0036058c25984b70746068c2af84f7006e4fb42d48107171a069c00f810702e61adc17f8178834714842b794930a7e0fa20bcc01f0a42045435b842102ee05e4827864d02ca0b74330827f0509058e210860f07cd006e307801f022a1084094808b0006148406286b7078e012c26785ed171a224403a86a70b52041c47580a129c20d5c02684b3096e138423f82e122ea4c3c0bb81a705ba068c00d8290825315a4094408b82c6022a148c0611b75031630d80c4847f05e40c087cf030205e48128e3e8467007c17f82e30915069e00f82ad055608c4180410d821a0f9a0d1c1a3004a0af41578bf08347007c3fc40c58c1a188406293f90842012c90481a71982068ca8f857f0afa08fa0d3c4e108420314083860d034e0f8c25986b70c42073416882330b5e133c14884f505c20bb423f804d01be02fc16a8e3e85db18c48ef8e3e85c309fc330847e8523007c0e685af0b8e192c3e782e1052209fc87542e19b16061a16ac01f245a0a420d3c6b7018a18840e682d104660d542e383dd08e2133c0d384b885a3007c08b92fd0f5a20a4012882e8467007c0e68421018a4fe400192092a32183431083e907ce0d5c1aa84b7074a08cc08b92a325fa1eb4413882d056620a2119c47b08d607342d785c7010a0b6c11a82a50c9a08cc8ef40c186760302152d0470f9d031621080310c1a0a2c30680c520510a2e035920706ae0fa213cc04b0fe9088ea6783c3019214a413c801f07860ee41df803917d60a2c238843b086a0a744998917023201dc0648223004648bc03292ea853b10d404d903885170ee402584b9003e4e0a13cc1a70c9509a600f888484730afc01a4229a99200820dec01f044606f20d1c1a3040b) (ReplayFast.packedGroup 6 0x281a013c0270392059a013c07102823a740138811037e1c043748ef880e3542403840c1897617b47668f951f2214249a6923f0f4e3bdc38181bd0e3a225a007c00b0976000c06080611b89002e175821d0446002c01c903d248646f4064400b85d60874111800f24420d148cf800a801f12641ca847720ee0bac19a8333086a0874111800f27263f2428088d1006a066c037c61700dd03061ac8089046d01ce6c38dc71b964d343d286e902dd01c628481c9037e059c93f8e6c80df0bac00d804b0bda041c053806f00e638440388e1680e7006c2a4802507b101c60568df31c26142493f8039286e37e2037cd871b963714a458d628093017c1498db0805300a466f84350ae2026c6758253231a350a014c0290102022404284f90ae207ec277915f00e213a428e851f0a4201bc113810709c2138c024875517ae416414989148093138c270873725721bb400a804900e61aa4357826d00f101ce23e866d051a0a4ca2c407189de15c427c8029010202240428017006a15b4386853f0a7a150403880c121da0e0480886370d3209fc11384d700e639147b093d31b6217c405885a50fde108407092cd14bd030629f822709c21caa038c53d028d01be8af85710a3e089c1aa84e109c61a2403c8bd725721bb43f886af04d900a600b84bb0aca200468886d30041005e00b861b0a3613bc01488a30a36186c08940298c36105421a8d0f068a048c8c6947a802f105444080c1002e133c2688ced1a2234ec6848155038e1594105861f09be114c1fe8d36802f00a400b82268053005c20a810709c2138c014810b209e25149fc8117126100a6376806f06a6045c01486770786414a00bc4151102187c30680710062005c02586ed26da01bca8d9393009205b2038c61f082a042c1f0904f128a0f0c409833d08d60d3c038401780b2005c037411788e210d41a2838c802f005c018861f25721bb49b6815306a6011c349838d07860cf409f8382802f00c4306861f08ce4ae4376936d00de054c7fc801702361a4a060c11700620304233846909c24ae4376936d00de054c00b83870d26089c3068ff90237066c35688c08183045c03784ed082a2204060811b075a0a6c0fb834f0cee0e341e1852a83ef105444080c102360eb414d81170062063c0fb83c301120e343c384790e6d07de20a88810182046c1d6829b06b2045c0fb86ed06a600a433b852b867a414a0fbc4151102030408d829b03ee3ca469a8f911d363b3446093cf068617dc3558f948537133c268829b1a6d0eb61ac80c1082a22042f683ad19da344469d93cf19f50eb608b8031075a0e3423c84710e6d0eb630681170062105444080c10236063c1e1833d0a4a414446880810e6e05b40cd85050cd24ae48c5882482db17b41ac811b020e1fcca2d910d140605b41fa8a04827f1ac40cd4117821604fc295811728560e548639506822f187c98d8116827f042c20a8d111a1e04fc0858117209e25148638070822f0f0430f84e3223a4a141a240c1882a03046888d0f20a20eb4085852b022e11ec96883950786149474a452b821604fe2708499068a0bac30f8226822f042c8288117027e0024009801506a63f441c9847f0c3e138c292850506850eb620a83ad1e2d03060c79247022e042c29583ed016250ac1758cc7199201d402783c300720302295c10b082a22042768117285612041758d371a6a01d402780850112030640983450a4a4144011847b06a20304a2b44ed8c3e138c113410b8006482408582eb0782215a248c4910bfe17c4797449189223ca2265c505033512462f98f9488433c5c44894c483a30d94793411b8236074476744158976072a1f0c10b04090d767948f2b06c23c9a085c61b02150c9e6e58f8d06ca3e6a190cd871d960d9476742ed9e4e0c8479c42eb8722546400142e199ee0084499881a85170bec1e5920d013a10ec87d4279a7f2000a032c065000508e621a84d50d12512c651858b039e11b44048504839f1a2426a9237094a12b4a584163a27246fa0aec34f000504a62cd823882270224829410d8936000a062c1170012004c027869280d71dec7b6402989360e3200dc029003603140358003020e04340109463025104360358003020e126c1a7802900361adc210804b099e046443291d11ff6427425991d3108200c42ed860f071a0434023941b0fe2028c8cf85b9233504360ea808b0a520b8414286cc81170574120406b86b2022c089806b00521adc21081070e9e006413483131066033c175808507c649e4145867b0dfd022e014801b018a008413c821d00dd01ae1ac802904f20d6408380290d6e108402584d7010a01ac903828b0b520d5c2df83e50732022c054855b04ee0b44171867f225e352c86d81ce81531114246831f2aaa0f72045c359080a16042c4848d2aaa0c7a014c6b70842012c267808b0226058c08682ed020e00a41938003092201846c98573080a16041ae8433091a0c7c2658657019e02a493c43b5852a149a193c0030abe0064134831300c2024c1758ccb1aca37441ef884a8053022c176800302c6044c210804b0052122c2af840700c20c9c6ed90071ba900a61da82ed0006058c04581130d6e10840258107005216249864029800612440308ddb0ae610142c0848d00520c7a1dac60f02190bb60b1842100960d3c24d8bd70072))))) (q (q (q (ReplayFast.packedGroup 6 0x4f8c34484a50b4909560a684d70b4a0fdc0088255062d053626b81b5196a004413b8a7702990d6626288ba80d701ac102435381d624321a8c4770a850d3e2bc8226801f17f4007406380c6145a1a2c58f0bf50b9e34487d8835b0b9c0d6415582aa34d20ddc3a9037507ae0f5819a85030a044994135826a003219fc6011a69049601c8124867b1274255433b86b20cfa001c39500050cde1c68002866b0e3c0014333866a000a198c41700050cbe20f800286430df4001430186fe000a16dc32f00050b2e1ba800285530dcc00142a786e2000a14dc5690005019e0338002851b1584001426d8aba000a135c3330005099e198800284cb0cdc00142538ac6000a11bc567000507ee1bc800283ef0e1400141ed86f6000a0f4c499000507761a9800283a30d4400141c789a61d020dac355002206d40e38a771692016e06790bb057a1a2417b82a904620dbc31f84e10fbe016c352863b1e62082c04441c780221fbc167940d002229dc5a441b580223a044fd80118602275c00881b50fdd00461aa866913b2205c18081c7000607444e3843523ea26dc0dd81dd13121a2417b88bd002249920eec9d913ae071c00181d1138e47d44db84c5214a0c020e8c9d728be27620e3c3550cd2071c4e381530602276424b8359229e06f416d41c780c24cbc4ec41bd857e00320dac24b12bd035e06b94cc836710a400141ad8b9253f207cc5c901f106ae211800283271cbc01a418f888a263c1b78bee82df17fc2f88f20807b00f4724416d9d5a093c7dd416784ce09920adc711006a3cac0d58ef88137049c238809b047610dc1f2800302b6082c0d4835f1a69056e25a8d131a2a0d8447e41559a2a06cc677414789660a741e240438722000c0a38155008636920aac36106ce368a0a3c39100063cf46d383631e6d0506240932106c20d748cc8e7c825f088c420954681ff003407f83910006365c0d686fc80e301c40064125877e415a091cf091f6e06c47c8406f801a01bc09183631d5606b4782412387a20032037c4db001901b6006806d0fba01bc1b181b11e09046e158800c822f0aec006411392764ea2085c41d0005038654d8a7c8193006c35b8c9281834c2c9de40bd867608d2058c2a70d9902ae010857d0afe13cc275828119ca12e2038cd970362180c7d7406f9bc20d8c7d9406d86ce0d846eb81b11b29010e79a83651e79009e312823c801b010c0068627001a009c31282ea804f003401382230479009ea6780391172203c01386bb05d202b435e88390019016e17b93e3282a513a013c027008708f400640278c4200360068027068a10d41e193a70086016c30d881280b7187c006404388ee234201fc3930005009e01382eb001a146c01f800d00b6010c6888d0f1145016e0068cc71992228a021c0b11a6e34d4451403f8c360032013c00d0c3e2334006c05b12b601bc038800d03fe009c021802b000601b401f8b8d084a108c113406d804e256c0378071001a07fc021802b0006016c35384230add00fe0f6812f004e367c76d80431e4e0c6c4ad806f00e200340ff8f2b007e1b5478b80bd024a3c52021d4cf12b5009e4ad806f00e200340ff805b004e01b41df894303da02ac021407192b6343c14e807080df256c68894c9299e009a006c6d312b6030406494cf1e563b0401a806f12b6016c793802b267e000c281800d0d4e105c9c740c9a992256a060c03500de256c02d80ab03da01b4038d4c9004d016e827807500b624cc67b807080b7532402d4073895e153a038c7c3004101be6cf81ab1b21016ea6782ea804f083c0fe820b004e0c5a021c035121206ac5c68d90804f0bac0138cc71992187c01a81ab0da63642013c20905d602ac000861f006a06d40d5802700861a9c010893319ee441c45840438836109486a80430005009e7078e1303da37bc1b28b8d0017109400140058d560d0a000c00b0c3e00140008514800b002c271800b0c4e00141df84250006009c015cd9f03a23caa013c00b0c2a00141df842500060c9c190861f0bda009c0158cc71992364436981c28057077401a857500b600aa021cef906ca3bd2013c00b077e109400183210c2a0c9c0ee83a90c3e00d431385ed031e01bc01340058016187c01a86150c4e17b45c6807106b201cc0218ec11da63b3c75d857528aa4d3428481110356075c3d2878b0e261e24390937b270e173410c80050d060b2c273865d1045010e0218f2b1db63cbc284923e808702ac06085770085030677e81dd00dd010e02081ab001e3e6c7098e0b008651cc385871503260b2c2988f7e801f06ac00740739b3e361c6e38d910a1206ac4824071800640f42158321064e0f1c2ba945500e2367c6c881dd1fa61e6c0d5870e80e323a49e081e91db501be2ba804100571e7c34e819a801f1424135400b80160bac827803900ea003c08a802b207a4884821849926163f42015c2eb255e00d42f683a90446070c013802b1e563b047948a691db500ae0588ecd1f221a2c77b40279b3e361c6e3868b1b21003e005904f001e061c00b802b0335003e175804b001e3874918400f8016126c1ca8353209e006c08393448017185c310803500161adc037400b801612ec01a800f06b201cc00584bb006a17b406080ad004e3b4c7678df328aa4d3472d8089037e01443d2840907ea169c764878902b6) (ReplayFast.packedGroup 6 0x13ac0958077047a1f5c4208beb0c4e053c09792dd272508be237847b066d08b6202840f08e508ae1618297044b513c0034213878600820dac297000d06b60ee87f10005069e103831e831f0a6c0084173940610245034165855e0adc1dc41638fce2922025c5ff080a103c1fc80110096082c0448a450036290a025c4a70096137a007c577001d047e9f18006821f0bbc3148010817b123c10891bf02c61e443cc82c322321b9c88a8ae9101501a6710815d284601a41f284b30fe100b615e93d2800f059405e802d021e001c008410f82ca043c016c02d017a059453b8ade817b00b408f8b5d02ca02f4083898d023f05940b9811f031e1adc05e418f805a259c0b2802d031e080c56f41a5810a02041168b94823f05940168011023e259c10b818f835a059208fc165023e02f400887a1020e20140c7840b130207c44c281a50111063e08f8165017a085c3d0810d020e063c4c291eb03e2113422587610fd21bd44c0418f892a18f447892e0823f00b40b28b5b017a047c083898a823f08940b2410f836a02f2016c1a715fa069c08f802d036a00440878bec823f047c0d3898b02ca063c5e584bd22121e343c182b4834f047c0d3815283df05741979274834f069c00881b58d6e05ca0d3c165021e12540c7811f179a263413b94190f321d0c0d3410f821e05ca0c7c18f005a012c008811f02ca06d49d2898c834f52ec57f418f83de047e0b281730796041c046802d031e047c0d382230416084c11586e30e7e16b4187422b82ca05cc90c800b04ba2f541fe880b0172289c02b829b0409084e0b281a7020e00b424794750f321d0c14441a78112063e0b2818f020e2f340168af3040609ca0c7c173012a0bec083802d091e0f2c04680db0cd20594269814d042600440c7920d03be0d3c85985d50bba149c326851900f2048459c865e831f05cc04a8107005a059424783cb011a0534a0c8213002210243cc86e710161e443af878f218a1e343b384bd01b619a426984b50d56069c0c791bb07de0d1c22f847f03d208ac2a585a10a0108ae5138a25293e287a0d3c1730d0e1a1425b8679079602340b2880b012a041c01681a709ee168451394091449069e07d932b13fe0cbc1019218831f19e40b28bd528122f4a0b2c16502e6063c11782dd079602341d5810f002208ac01694810f321b9c12a8377075605cc0c7810f002208ac016822f05ba10241e5808d29021e6437387910ebe0e2c1ce81a7016a55342ca859f00c218fc89e86710cb219543c242558112095420783fd089209760ae94d284ab02dc0fe8328845f0eac0b9818f021e004411583390059069e1d58173031e043c008822b005a52043c7863f06b1063e0c7802d07560e2408382dd04ee0ddc2668165045e04340d581a6845f012c3d08010831f05941d583892602063a0d3c15903e210ba0c7c49528ea49ec3c881a7085d05ce0b9816502e6063c016822f004a00449588bec845f05cc5f8418f82e62fb45f8822f15fd05ce0cd817303760044083804b004a063a0b9c1bb00220eac0b9822b89ae041c02582dd04ee0dda0b9c3ab02e61254856802c837717b41aa41ad820e09cc016410f851e043c0da81ad04c2043c26b827704a9043e0d685ed036a084c4c081bb13160974403866902a6102c087892712a221244c1822b021a042c0ae8085010209fc0de901700ca052a115c9ef212e52fc4c241b5835a084c0da898b02a6201404482bf034a2d7c4c2810d045509762cc81ad042609744c0826194ee2bca12ec59b0111043e10b810f0aa654ba12ac1ad044b29dc57e41b58426054c06781ad0bda085c0da80610dde23bc1128bd2836b06b410b81b4837b19a4269869e836b06b404482bf037a015c878932f26d106b610983ab05ba06b4016827706ee06d42f691f9089208961128088836b04340da822b85b6112a0dad443085d06b61d5821306720b720cbc39f01a5056631e84330cb6465c8fb88470fa2015c1ad832508ca0d1c19a410f8ebe446485b40ef80960042076c82b035902f601680bd049619f205ec25717da47640cb404981120d02016cbe306d200b45ab873501ce0564184402d805a2f8c1b48af914ee261c17d80db0406125433480491442223c5f281590c7e517c18792cb17b21cf4231911901d244b402b866f03d206f491e943d2066202405e404997c60da402f8211028a00b45f281530526056431f89f7009247dc7b1850d16ae48f4a5589591eb9024639f86e30175017610e8010805b2f8c5f38be50b8e4e82003c2cf042e0c3439c878319420244392810f0e7a446439d875301a24a2c073914901de03b425484a1157606d401691290d02122402e80ad000e02245e5400787660ebc289831b000d00b60448bcb08160ecc1d78513063600b43658747098e0caa10fc15d07d106d61308afe834f07a48f5418b82ba000a0a6c20b0ba5052e00193c306690046008811f820e089a069c15d07c900460a9801101a605343f782cf036a047c63b80890416451c00880d3056a2d2a08fc0d3036a32d426b82770021034e12a814d0fde0d540d3865b07ee0044069831705ca062c931811f0df21a2488c8729029609740d5822b0112020c10f82ad047a33040a383528317196c67986f90ebe44640a5810d25da527c0c5425589ae16920a6c14d06aa135c12a811f05ee)) (q (ReplayFast.packedGroup 6 0x149428f810e824b253c2e040dd82ce477a06ac4e3009d028e06e847f0cd20d52045c2d5091a2124220404f8116013c051826b00360a4c1528e3e809f028c04582db086a0c84153830103da006c027805923be09fc06a821d030e04dc131823481ab10b4268851108fd013e04580a305b60c0400d8321031a087421684d1031202041998435054e07b409283d7009e114425c80a101aa46cc258827b1fdd049604580a305b60c0400d8321031a087421684d10ede062404081ed054e09ac19984350faa054c06c86930d32151c13e85050465028e0a9801b01160c04190813f044e0494294826502de0cbc04080a5009e04f40c380a2827b006c045813d027e089c092852904ca05bc197808d00160fb419281f9043a02dc36f86e30ea61e4c1858a4d148a4aa4528416f89e213ac04086930482189c0abc021053e149a0a8c15107ce120c261413f811604fc1978226827f0ef430f842c827b022c19083010036051409f85070036022c0f68301054e0c840b7801b01160c041908cbd11ba051415381ed002208540ab813c82df051431388dd197a04f465d81579a32339c0ab8cbe827f13743d6413d84de04f2045c4e3003604fc1df939702de01c40b98039009213c42d7852900421134120808b02a611bc14f809d020505ce0b7813f0036012427585af0a4d05be313813f89c60efca76404980720122038c03901120cea01dc2bd1ec5006e82a852d007602241a0806f053602040e481cd244207a414e81bd003601c4153811502a60364081813f0d3101c614d8081039207340f48115021e054c0b980d902060e9c09f80708037133c0d9801b02de043a0dec06f037a041c00d80a6837b4154296803b01120d040378081244207a414e8115037a0a9c0a98699192e49420dec29b0392073408783df02e70a6c08781d709721aac0cd406f844e01bc00880810392073404492210a5a00ec1a081e920aa04540b9933300ca0b2c18b81bd06a905ce267806f0392073404492210a5a00ec1a081e9053a0454271810f02e6000c0ae94b082df52c491c925080df004404081c903860734296803b01120d049109055053a0454146832105524c8c761822709ae133c1aa81070a02198c928901705120ab40b793ad00de413a0ebc4d5069d06d61978010834f0be4003419fa1ba001a0b9c19f0006043c280815d06a1050e282835481630bdc003400f8162003c0e483628163009c007404b8c4e0042007cd9d001e069c6de804b1b6e02c46dd85f30223188c00840b1809636dc271800f009636dc30e82268097003c0d38dbd1b3a17e4008861b1236003c02580b1028a38c4a7940b1801e069c6de8d9d0bf2004448d807501620444718804f2a220a6c6d980a5081e078400d8318822302c40258d751b3a36c46dd81b7001e069c6de85f90022060c6c293ef01120fd42d3801b08a502c60258d9d1b6236ec0db800f034e36f42fc80111236080c1828db32a2204040c180a70112006c0b9404b801e069c6de8dbb0aea36746d881b70bf2246c01b81c31b1e075c0258d850a7202c4374870f0e3e1e6c0f582188163003c29093aa8097070c6c78521006e01d46d88541009e544405881b51b65003e6ce81111b6e246c0078145041223743c081cd04b6043a007c111048636746db891b1b7233146d88cc3040236ec08781b70096003c010808926860f7c5528e3e801f36c40db803900ea070c2968d8f001e36142a2804f2a2202c40a18006809706dc01c804b031a048402442439b6e36e46da8361040908066d892af052d04466ce83630222187c008820f039904461b18db906be36740a28dbb0bfa00442848db1036e18546de85330402090c3db87b30f52155c82a8db50636070c8248d8f1b7e044431c42439b7636c43488dbf1ad236c4a1d82431b5908066ce82110402155400c435f9b3a36e46dd85fd002236c40db835f04060af430a8dbd0a6615d43db87af0f1207ae2e6869d03d50d7e6dc836309c636746dd85fd002218546de8db1036e3314661835f001624f49a6832f056e1e2c0038721043207840eb8db322ce363a1afcd9d1b7617f400886151b7a36c40db81c30112363c9cb81d7078e0864a308fe2852f0d7c6ba41439b620a5414b82991b66050c6d6436789fa001a0d3c1a706c735d46d8835f849a35a20d3c3630c2200446ce8217040e0d7c6dd8367034e1664196436786c636746d883c11b7606dc04443639b3a36dc30780110bfe36ec305835f1aea0d8c1d483c3042a104440a8db486c736746db860f002217fc4278dba86bf182c0e6435b8c1e00421acc1b300210d3e2678152866316d404485b28657104419a432997260cc218bd1df1ee90bbe044841104350ba634c815282df3de40b78f711e350b7634981528513016405f856b20fd09866c48f9d1cbe093475a425d892200d212ac10d02ba052a11ec01b002107460d98204825717b42854123820e1adc01289c304ee032207fc49f015b2c8453b89b080e3057434c406f800e01b615b82af07c60b4413b83dc804f04ac07f8027047a189c038806f299e01b4102406f80de1aec35e8223007202b49c9807505d101c625d945d02f62442036c06d00e103fe310823c80e301c4091401380622e4c009939280df03fc0378204833f0744001414f8bda08f2097c2c105760fea095c077033e) (q (ReplayFast.packedGroup 6 0x8ea01bc00501de00dc02a820b07e20ff4207807307f5015600282230052002c04380430dd600141118029001600dc0778055010e32241fc822f0086015c07783f103e2054c64d8103058609c2043c00b000a088c0148043042a021c0398b93037a241a039c00b000a088c0394055801600141118037081e0154039c1e5037a085202ac037081e0ff40058005044600a4021805710be07c4640403780aa00dc00584d51a2a020c3e181a1022501560028212806f07f4105832c800b00a4005820f00aa043c00284110fc2044a002c00b0052015408787e1001600a402a810f013600e40c28037119e00840398005267609b412140058072099c005819702ba01d48388583000a050c086869a806f002c107805500520d147728193006e0ac40c8832c8137002c01480550326083c08d811307fe026c0ae812e82370154052c00b00521f8408740559982002c107802907860b6402a814119ca1e1c24093210b0a026c0ae83290d5641e204dc02900160cbc14740558016083c01483c3008600c41dd82f7060201cc04d90908053051c02a808905fa046c052800b112a0bbc499821b07fe049c0fb92d311ae04bc01441278236015404482fd014a002c44a8126828f015404482fd0236029400581770302049e1778021043600341ff81f28237022405280550016088c969889505fa0b82052c1ab037601548ef81ab00aa002c0a380a508f6046c0c0812707860cd20a3c127021a0a3a093c51b064213cc19140a58cd2134c28d805500160294208812708fe046c0be817702aa0222093c53f0641029628d81270a7e07740ae81fb010641a402a817d001602940d9904f023e0c5c04441278cd2134c28d805508fe10e408d817d02ee0a3414080590b55046e28d82f5064502ae02f800e80ab022402a814f028d01560a380ab01120bdc18d819d0106046c3c38087024e07fc02a411b828e08a408d80aa83434abc240419d828e08a4055808906360bdc0d0819c8453133c269890e8343002c23384710b1a0cfc21b832a833b02ac0a3811b84f60222055c089028e02ac00580830236068418b825c823702ac0a38037041e002c01081850226049c1ff841102360fec0dd81e50d56235a0a3c0ab001607340d5808904460f141d094c9033902ae0558147042703bc0a9414780b202240558295052e07340d5895b042606ac26a80ef0016051c8488228842703bc111801b0426066411442978a4214743e7429581560d6a114c19b09960802055c089052a10441ff800b01560c6c0a781f30fc209720f9c00b03e61ffc0cb812e83e7002c0f2812e815702ac01382288157009c28d82f705b207cc14b83bb07861044005808706ce06a40558beb00e60a84093847106690a560058089041e053c68b8d150662120408981150a420ab416c82948637146c18d433180ee0224107800b029e345468b87c2865f043419b400b80160222194c5ed0bc506ce2f681b2800b17b40024007a4ca001a051c5ed014501be2f6806e828717b40a143238bda0cc202dc05b000d048e2f694ec813717b404d4011824600420f7c1ef00210c862f68d82837306e4003425384a600420e8c1d1002100a62f680288193032400842398472001a14ac667000d00060008010839f073c003419d852a0672111c22300210a861508006848b091400341338266001a031c5ed00c50b9e1738006863717b44a04317852a16b2185c5ed09fd0c1e14a8586804b009400843058a96004207dc0fb0021035e06b8006860317b418341a1852a068217fc5ed274d0be62f6832284b317b412c42f78bda0faa17ac5ed22bd0bce00882950b410bb614a864085b722f400342d98bda22da15fc5ed1fbd0ab62f688ac855717b429742a78bda408a152d2ad000d0a7e0089405000d0a762f692848537200c003407d8bda01f214cc29505b10a5e2f6887885130a547f6427d8bda414a13dc5ed10dd09bea25800684db17b47204265a4ce001a12dd2a3000d090e41e80068477288c008423389ea001a118c5ed286108aea0f8006844f0a548e942218bda50b210ec5ed1c9508669278006842b3fd40084209a222001a100d10b000d07ce1cb800683db1a2400341eb8d6e00420e6c6250021070e30a8010837b183400841b78bba00420d8c5af002106ae30d801083530aac003415b855a001a09ac231000d042614a82fe820b0bd4003407f9a6208ec14c8d24806f166c110400b907201fc005803700ff01fc03b81bc801704249778105001a061409a83bf03520bb40ad800b057e046c0088007035606c468091cb0d120d0c20c85e90b863b9a0d5c105026a0efc00681a905da002c00881851a3e472c3448343083217a42e18f4883530efc10781a9036e00440058f0682b70efc082813505da002c0e181ab076e06141a184d30971002e00583650c46056a0e1c105026a00340e181ab80c206aa0e1c0110686001434486ad000e0bcc15c822b065a3b9c77281f30bde3ae40ff815a820b041404386eb008a0ca2082c3c10106138c08283b7010e066c2718185119e134c25c86ad05b904160418105037b0d4c03f41998332001a0d9c53b0bcd063666085bd021d06260868334830f0a54a1c82b705a105ce3f88b9282df147c001416784da0042026c435009a421c95985050bbe466a09fc49702a504f628288e6826f) (ReplayFast.packedGroup 6 0x3ee404884bb1299003e504954b0185000600580330022054c000820b0102016404286932572084400f801102a6016400582930336003c11c8061058a07a404c80c280670a4c7ac4001803e00440a981d700b2002c21a830f0e7e1b8c01984bb010a020434980d9011a4ae4059806100be07a487381cd000100ce1498f168017001401d801102a600cc02e801f001602240d892af25e248e40cd8e3f03be477a044c005003e00cc0eb803b0022054c02c80850102036402e800b010e112c235943d086a0224090943b247246cc03c809d095a0fa2044d43d0022054c02e83b50111002e002801102a6113422792511c8643b400580898112066a043c081010a016421a84470a521f7c82380490c56232c0c781ac807700cc00f80d5007601960f4844a8077001401980d507da00440a9801f092601849cb844b089e18dc91e943d0076080c032889d110e1e6423180d10dce238405a8b4d15d602345aa820880cb0014008815300b200cc5a28b25168613143a691f7168e2b9c04481b705f60bcc09e403b80c2004405d8091061e1b8437182bd0ebe44643c9912d113a469c6574033803e075c10582bb022e4fac02b873d2232038c24380270062004c73d8f1700ca091c78a8435172607a422582cb01b9007e00280330136123cab1917b0f321d0c01d801f194e24dc59e401f8076007c0198cb9013609245a64033803e021c01d8ba3000a026c247956322f61e343b3803b003e00440548c791232102401283cb011a053405680bd192206dc07d8033241902f61e5808d00223f6c43e85bf068e4834182803385e600ca056c00518f219a410082450b7e3f6c64840a9800a026cab1803b003e31e4530840900be02f437989dc813700ec00f8011195d021e002803b003e004465790a72ac645ec3cc87430f822d3201dc03b057a007c008864d1932097c0658e568077007c5ef82730f1e080c8018a9d1675007e00f808701364a5c32691df0e4e00ea04dc0870022026c125945f166d026e043801f0022517c5c540878152001424a956322f61e643a1801f242e2e443e08b3c803f0014012808700b2007c08b80a92ac6485c04d863b020a102459e8203034902a600280110151026e00282af010e558c90b90e1058e2cf2043c025000a026c5ef878f218a485c31d84090c9a0af431f8bd1010e3e5a04dd45f01b6007c00880ad14a2026c64e866905f619349208f77057a3d8c1318dcd000201840c740ad803e051414980aa813700445538b36803f015c04d864d057a18fc8fb8f631cae007c8ef8293018e09047518263028a08fc0bd8ed504c23cc429a850f0416080c9a98fc681370014008809b0153514c63940a5a5720f2a04dc00500ae1254ab18e7522f61e443cc875f22321d0c84f91a7242e094494c830e813300140ef86850fbd02260d3846d08ce00440e74087802208ca039c005097e12f41ee402582a600460088025010e135c039827703d62bda008c4d700e60044043827703d609a407c8018810f00140f58107088a0094054848a80e700140838073091a26e401281eb067901ce083807305a207ac1488073020e0c4c00890df05a901ce0088073020e08f401281eb010e04344f084c50112015c02f8935031e000c0e88347064a1d443ae876707b221f2044c02503d6041c4f089df00220fd431f8073020e00944ef823d014e25941ec8d65040652447048e010dc205ec3af9119062224d2043c107004a07ac4ef801107ea018427089e1038a2734070876b010d00460028107047a135c0448441002226c2044c005047a135c044845b00223182044c005047a135c13b80838112127a039c08300e60094083823d013207ac4e1409980e6009404184d7013209dc0644099800a020c0398107047a02b2044ca771641020e0028073004a041c041808903d626f2044c35900c201cc04183ed0112125c070876b25f6009408381eb12c902260418073004a0d64083844303d62732043d2fb12c9020e8fc835880e700141ac8107047a01cc24691f9093d01ce11e807309ae041c220827708b501ce1ac810700e61da497d82d480e70d643b886e700e6020c08381eb0521020e3b587570ebe0d641a481070106124c030919129720b8c1928497220218dc92b831281071dc4373807380c24922033c00500720cec1a085292009004e00280128057074c088802a80ab09dc168400d8582003200bc017060500de00285b0805f032c8e44029800a123418f849f01320d2a011c1ed0386234a00bc00508e609dc0d1400b860e043a002c089004e00dc00282230052002c011801705820d7200bc083002e03ac05280178016001411180290046010c02c8073010603bc00b810f0062066c35986eb05b9005e00282230052002c01180430e4600140118037044603bc014800b075233943c39321090206f400b82b9037241e200bcf27002e39ec7978145005d008e00280ef0016082c01181150232233c2648481037a103c1fe81e509c9008e01b8005044600a4005802305820baa011c20b000a03bc01181fd0631008e005808700aa082c0fe80830ab21154033806507fa008c21d81d70f86026a043c087081e002c01480831c42063404dc48102ea24fa043c005041607f4077831880ab082c0fe800501de0c64002822300e6085401b840f0f7e1e6437391e7037a)))) (q (q (ReplayFast.packedGroup 6 0x14000800b001a10242458023002208b40f4800f07ba4b0c94b847510120414115400d800a008c005848f001e18dc00091bf0f221d7c006848b24ae469c25184ab110e00bc23a400d801646fc3c8875f0f1e1d4c011843509aa003c31b84bd001a469c44381e91012112c91c83251bce12e2006c005001612f48df878f218a008c21a800f0c6e00041f190e3283a004c132800c8027008c02c80130412027c06b81d48027002c8df8791223200040fa80d129d63a1c44383c900ae063c0f481b50315003600f826880170014005805700020044239800f0c6e003420684c101964dac80187d30346469c072400d800200440d1800b00ae000400884c9001e18dc24a801723ee02bc18c800d02f2195c92b87d121b64a0410480d70fc9003600280130002004400b800f0c6e002c02b84c9001a020404291f7015e0364173828b014a48f4179850080270014012800f0052004c326843503d2026401582648027000400881790002004400e8005002200a40128001086211cc019801306310096006800b010a2e4c0228047004a040c01b8031005500de002800d0002004400580851726011401284730862015c242840d086a082413280af02f203b418c4033806600c40824033801a021400080110992020406c810309aa002c00781e90896559c06a80868063000400882c305f605e43418032803b1034065801c805700140088001015e11cc1f89259034500760028001002211cc260848908620e6c0af800b00ae003c31b92b501ca1dd42308767079a025c18c4013803a02ba006c0050002004423983f10b46002c00786370582454c01a87eb0a4616ec3b2857f0af6115c218801300bd002e0028001002211cc00786370346005c015840d07e2131400580af232e1f4c862800d000a10d48a8826503da069c0db86630d6900360078637002200040d191970fa2436c1f8817924460c62005c00100220fc40068031000200441f880170346002c17d93a102f1002e01b80310002004400b83f100561034005809903d2018415b8dc0806f0014018800100220fc4015840d086a005c2648209054a05e406b80850cf602740194031800a0004008801701b60fc4015840d086a068c26484730586040c042808d00620a9406b8179013a057c2188283063100c600280010022005c23983f1098a068c24a9151253a1fac2318657212a44b40bc802f83d20262015c43d00471934007c0010022003c011840d07e2517c0d140298002004400b4023804601840f4844c804700140008011001e0fc423984c924a20904227844d064a005c0f4822d28ae31b401c84eb14fa1b843b080b501760ec404681f90102055c349400f8046003c0308001091e01cc8bd8791223247cc42f8459284a109a011c01102a600140078011005600bc002800f004600ac7108029006200ec02e806100220004116848f00e645ec3cc86e70f2244643ab8f431dae03a41b68d07016900c6002803b1c4201740a2825700c20044000822d091e01cc8bd879122321d5c074803708c20db41b5854d064a00c41ae8ecd1a0e14d409881d91c2204047be4031800a0044017d39700622e4c04f83cb033500ae0028023001e0004017803b00c20044116848f00e645ec3cc86e71ada012c02781c30222022401b802b00ea0c9a044c005001e01840088001045a123c039917b0f321b9c6d58de500eb02d40f1844f063900ee002806100220004116848f00e645ec3cc86e7025a02d40fe808d065a1004104403784a239d2014c16102d61f3a011c00500020f74007848f00e645ec3cc86e70f1a436c18f80230956122c6a591ed1ea2422a011c0050002003c0308011045a123c039917b0f321b9c3c68783004647a41e54023800a000418f8029091a3f2c14f400f800a123c000807322f61e343c180110016003c0af840903de06dc25b802308ea047c906831f1f961232011c0050002003c204848b252e0f72007c0250016134c00783cb004600dc0db86ab06b600141ef86eb29622fac2388002806f00140058025001e008c1e5808d012a123c000807322f61e64373920d096e1a1434381ef00761bac05b820503f204dc636402385f60f2c04a8669036a070c5b5930b241a01d42288ff3050d003e00280250046002c247800100e645ec3c891190ebe1e3c18a81f5098611d4007808906225074061805d012206d401b81c3033e0a6c0608200812338940808fab1e8607840ec8fc126223b5a044c0010c7e130a007c001011a025c21f81b7001d00de000802309864b0c0fa40238022054c00282570016000402c809b24a2022401b91df012204840d3826f09f606640118f72806f001404d925104ae123c000807322f61e3c86290030022054427d9153006d026e12b91df0f9d02460028257091e0004008925102a213ec5aa4089891e0004039917b0f224464a75875f07720f248d283d280bf06d40ed403b84a6059c27b4033800a0004008831908e605e43d18430803f000400c83cf08b5003e0da821e80030004005c01103350006000800b003e0044007805905260abc15d80ab010a0204ab3813302a5003e00280010016004402c8165057a0aec0b18a5d14923f7425e8153034e0692000c00b003e10d4008815300020b0c08083090526066c0d7869d038e0f2c3598eeb254a3d84007805f0422) (ReplayFast.packedGroup 6 0x2c0188025015a05f401e4025801600c46c9820500d600847d8836500f1006653b800c802f003415e80248027031c112807c80230514056400d801a004c19c80108027002c00682770021003600784e3001600440798031001a09a40178669006e00cc0ae810d00320f8c00980290016024c00e80311f960b7c37d8017027500ce1f18033080e125c033844a80672aa4008402f801607d4008803707c6003c02f802f0062006400e926301821bec00bc0570f8e09e42a68016805f002c00881f50066018406080188023003c00684d70022041c0594011801600dc083803b05a202ac01f810d02160574018801105e219a4014c0b1005e00a2008c00b006e00fc018810b021a041c18982d109a2011c04480a900220d346a78158808f002c0838257006e00fc018810b0156477c7b7403f8016041c01b803b06260b440f684d1006602741718497194602a401f807f05e100fe05582d1006e047c1ea802f1edd00ee08380ab05a20c4c0c3802f0272024401a4037805a00dc045800b006e017c00784d704ee116c04c8018806f002c016800f09ae01541f1402d820e003a014c4d31ede34a404a847f0a4a146c11740038006035401f4013801602ac02f944707c5003634e800c8023002c203836f05c5002e00580290022002e009806f04e6027c00982bd001200ec016800b006e4a347ad8065009d00ee02c809f002600b401d800b01ae07540a98105018a47540cd402d813e002401680128077004c1598025801e002404f93d28027003c03b802500b6033c00992791fd201d2012c009001e011c017810700964f4c15b8013003a4f5c049863f019e01ec029809709c6382407e8051014e0b94012803a813f008404f9005001d027e01782bd0042003c14984e300de002404f8f2902fa05ec175409f8016035419282bd00de002418782a30e76013c02f9406805f00bc007407982da3e4203bc107009500be0178021200900be26b810709f600bc027840704ee0b8a017c0b518ca032c244877f020e1b64a2f91290625008604f851d004205f491e802e8043016404f851d0122193491e88ab287a378c91c802f01b205dc0f4802125ba01dc05184cf23be15ac23f815d00f1028e326809f0a3a48f406c81e9005e05dc96e8091004201dc6f188ab00b202bc15482e8813f027c007406581ba0354032409f899e016432691df1ffe10d424b844b25ba18bc315862d00ce3f2406d80a30ad606b411a40898a46022421a809e8147035401c80da800f042c0664005800a001a000c0a30001022e00080050115037600281230001036e002939281b30c8400040d1800a052a066c00504a9032600282ff0001031e17c80008187001412c80008183070400040bf9c5e000205ed145000102d6002867e816700142ad40af857e0002056c12b000102ae0028551000101e6002807881530004002829c814b170c000407d80fa000204fc001000a09f204ec9ef0001026e00290ec81331b5c0004097a12e000204ac001000a08c2048c001000a0882044c005043a0002043c3f30001020e8ee800080ff1e84000407b98fe000203ad015000101ce99d800080df085c000406d841a0002034c5930001018e2ce800080bf1664000405d800a415a02dc0050955014e00284a6809f001431d404b800a1232023c005091500ee0028474806f00145bf403388060002018c40b000100be8348000805710440004029800a0f72011c5c50001007e3038000803b081c00040178c120002009c005063d00460078005020e005a004c001000a102c00482ff00220aac1ee82c10069004600080050012104c205800b18e6002400581070039002e002800105fe04a2004c001000a104c205800918e2000400280090816041c0114009800200140058413081600242398b7f164a460416680e680130004208800d020e007c0ae83ed021a002435781db043e0e8c1d280a1263201140b7818880130014000800d020e104408683ed003e00a40ae800b09a6004435585e1005e002400980d3096611fc0d687f1019a014c0c4814b00de0a9c01581a923be06fc0c1402b800200142058299005612344dd90f512d9004e0028009210e0114009402f80020fb4208810d001a041c00f802900221aac0ae800b09a600bc06980a100f60b6c25c829905da01fa017c001000a46c4269840b09660f7c23f80cd01be02fc10c8299044e00ac24689bb12ae0acc0f3402b81e203dc37c8001000a133420583ed27c20f7423a91eb02b218ea008c0110d6900a600084d308220fb403186b10055002e000800d09a6104420583ed0cd2003c083810d003e00a400580630057076c422821e80530014011c48b137229dc593400b80020014007810708160074005848d00020af431f87ec80170004002800d001e041c1f68411003a007c005840b00460c7c0128fcb0dee1be4862875f000a0004209806d0c7e4f7c34a4025800a11740ae811f043204d4a2f85370c7608dc135832e8047000410b8ae500b5007e000800507fe102c07f400b80020014007800d020e0ffc205800b1362001400083ff0816020a005c005000219a4095830b00150076000800508160f7400bd24b1375004e21a814a802312dc0ed400f851e0002006c1bb0001002e00080050822057408684cf07da021413f8069202e052a000c01102a6)) (q (ReplayFast.packedGroup 5 0x240038003007601cc01680a7007a3092001c00f020e003c017810d09ae005c003803d002a002c0098023006200cc3b8854d0e86000c00f8471058600e40024015800e0054013803f23c200c2006c0370019005e01480c9004a00d2006c017257a003201fc2b5001900f600b81708077005c0524039801a005c1444037801a005ca37400b84ee002a019c087001500c6041800a805f01bc006402980c6002a013c0171921009615d800c80430b4c006401f861a003200dc0171665006600b8b4c802b005c4ee4013802e2702008c01712c5001e000810b001d000600b800b001a00440378031000205740168153021a004c042881d002a0064003844d0136272c06892b902fe493200cc015005a00040a9946304f10056006800b002e00b4008800102a6004c086815d006201bc10f80d30b7e0e6400a8279065e015c192801b01761b7c3a983af0982272c2268021007900560058017001a0044016815300020574018806f0a9a007c3e587c50dca1d7c05d80570312026c4ee86370ce1001e006800b0a3a0004018802d02a601bc2a6808d016e1b9c3e6801f0b7e076c1d1801100260204042810d09a2518c003804d01410006005800d002e0164018806f0022134401680610886054c6c989cb086a125c7f280e1172605cc39e801506ae011418684d900021abc0924013801600c4013800d019201b40618f3e8023004c0088019004e072200cc00d001600c40378f291e7e38ec031801b010a094478d8f431d86227c0214013a55e00460058031004a009c0088019005e00a400984b7006e014401d40138016003400c802f005200c40128027002201bc0098033011a01443ac80f1035100ce10f803307d1004e005800d00621344017806f003200a407a84b9002203cc1ed803f04b6056c0d48013027e113413a85290c5e14dc14240138072004c02e403f801600c400c802f005203cc01d86b3021100ee7be8ea5049a396201bc0d307ca00ce024807108d614a4226402f804a009c0df402580160034018806f00490046005800d006201bc00880259cfe3ca41268e3a8023009c01281cb002100a6006801705860b5c164822516a100460058031004e00640148f871d36384401a808f00d206fc77b81950e2e1c14008811c8053002c018803d0052093c12680211cb900a60058031007a38b412880211d610096005800d0062014400c80251f0e3a6c7be82cf00520bac6e281691d9a05240209381023900a60058031005200f2012c00b006203cc0128e8f1d5200a46bd81530b2e09e41b28eac805305ec95c4025801a002c018808d00de093c126802500ae02e48b186e0804b) (q (ReplayFast.packedGroup 2 0x2c00c4001805a054c00180bd00c2001c2718000800f0074001802b007a004c010813a8007001c004802f0006015c006802d007a02e436e87830ece00fc0188012801b000c02b800f005e0024003801b020e00f40088591027602fc2df803b023e0032001c00f09ae000c00c800b000b041c0084003801e) (ReplayFast.packedGroup 0 0xf00020014007800109ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32584 : (runProg 6 (evenMask 217) (s32584,get4 s32584 0) p32584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h28 h64 h70 h76 h78 h80 h87 h90 h94 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4206,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u8 Z1207 8),(R Z5330 u87 87),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2060,Z5760,Z2060,Z2060⟩,⟨Z2859,Z7112,Z2859,Z2859⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4516,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1408,Z5448,Z1408,Z1408⟩,⟨Z2242,(R Z5841 u126 126),Z2242,Z2242⟩,⟨(R u45 Z3115 45),Z7429,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4687 u126 126),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1623 u87 87),(R Z5541 u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2518 113),Z6404,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,Z7608,Z3488,Z3488⟩⟩,⟨⟨Z1035,Z5260,Z1035,Z1035⟩,⟨Z1877,Z5683,Z1877,Z1877⟩,⟨(R u113 Z2714 113),Z6793,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3716,(R Z7772 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4252,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1245,Z5368,Z1245,Z1245⟩,⟨Z2083,(R Z5776 u124 124),Z2083,Z2083⟩,⟨(R u128 Z2881 128),Z7159,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4552,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1505,Z5467,Z1505,Z1505⟩,⟨(R u45 Z2301 45),(R Z5858 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3234 u64 64),(R Z7458 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z922,Z5193,Z922,Z922⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5559 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z6486,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3551,(R Z7649 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z1093,Z5276,Z1093,Z1093⟩,⟨(R u109 Z1924 109),Z5704,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2752,Z6821,Z2752,Z2752⟩,⟨Z3773,(R Z7792 u94 94),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4352,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1312 26),Z5389,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2176,Z5795,Z2176,Z2176⟩,⟨(R u26 Z2961 26),(R (R Z7239 u74 74) u94 94),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4587,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u26 Z1537 26),(R Z5491 u124 124),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2334 45),Z5984,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R (R Z3312 u124 124) u126 126) 128),(R Z7503 u94 94),(R u128 (R (R Z3312 u124 124) u126 126) 128),(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩,⟨⟨Z986,Z5214,Z986,Z986⟩,⟨Z1780,(R Z5577 u87 87),Z1780,Z1780⟩,⟨(R u113 Z2605 113),(R Z6590 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3618,Z7675,Z3618,Z3618⟩⟩,⟨⟨Z1125,(R Z5296 u126 126),Z1125,Z1125⟩,⟨(R u70 Z1985 70),(R Z5723 u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2795,(R Z6848 u94 94),Z2795,Z2795⟩,⟨Z3826,Z7840,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z4414 u87 87) u126 126),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1387,(R (R Z5415 u124 124) u126 126),Z1387,Z1387⟩,⟨(R u43 Z2223 43),(R Z5820 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3018 43),Z7399,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4637 u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1587,(R Z5522 u87 87),Z1587,Z1587⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6218 u74 74),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3394,Z7572,Z3394,Z3394⟩⟩,⟨⟨Z1018,(R (R Z5232 u87 87) u124 124),Z1018,Z1018⟩,⟨Z1849,Z5663,Z1849,Z1849⟩,⟨Z2664,(R Z6738 u28 28),Z2664,Z2664⟩,⟨Z3674,(R (R Z7738 u28 28) u94 94),Z3674,Z3674⟩⟩,⟨⟨Z1157,(R Z5312 u126 126),Z1157,Z1157⟩,⟨Z2041,Z5743,Z2041,Z2041⟩,⟨Z2830,Z6874,Z2830,Z2830⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4212,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u8 Z1213 8),(R (R Z5337 u87 87) u124 124),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2064 8),Z5764,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2866 u64 64),(R Z7131 u28 28),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4524,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1444,Z5453,Z1444,Z1444⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z5845 u126 126),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u109 Z3147 109),(R Z7435 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4696,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5545 u87 87),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6416 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,Z7618,Z3498,Z3498⟩⟩,⟨⟨Z1039,Z5264,Z1039,Z1039⟩,⟨Z1882,(R Z5691 u126 126),Z1882,Z1882⟩,⟨(R u113 Z2725 113),Z6798,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3741,(R Z7777 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4274,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1253 u72 72),Z5373,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2092,(R Z5780 u124 124),Z2092,Z2092⟩,⟨Z2889,(R (R Z7192 u28 28) u74 74),Z2889,Z2889⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4562,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z5471 u126 126),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u45 Z2310 45),(R Z5863 u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3238 128),Z7468,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R Z933 u90 90),Z5198,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1754,(R (R Z5564 u87 87) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R Z6546 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3575,(R Z7654 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z1097,Z5281,Z1097,Z1097⟩,⟨Z1943,Z5709,Z1943,Z1943⟩,⟨Z2764,Z6825,Z2764,Z2764⟩,⟨Z3795,Z7803,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4376 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1316 26),(R Z5395 u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2202 u110 110),(R Z5805 u126 126),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7251 u28 28) u74 74),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u12 Z474 12),Z4604,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1575,(R Z5496 u124 124),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5996 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 (R (R Z3316 u124 124) u126 126) 128),(R Z7531 u94 94),(R u128 (R (R Z3316 u124 124) u126 126) 128),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩⟩,⟨⟨Z992,(R Z5219 u124 124),Z992,Z992⟩,⟨(R u43 Z1789 43),(R (R Z5581 u87 87) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),Z6622,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3633,Z7682,Z3633,Z3633⟩⟩,⟨⟨(R u70 Z1133 70),(R Z5300 u124 124),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2006,Z5728,Z2006,Z2006⟩,⟨Z2807,(R Z6852 u94 94),Z2807,Z2807⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4477,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1391,(R Z5421 u87 87),Z1391,Z1391⟩,⟨(R u107 Z2227 107),(R Z5825 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3044 107),Z7411,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4646,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1591,(R Z5528 u87 87),Z1591,Z1591⟩,⟨(R u113 Z2506 113),Z6304,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,Z7576,Z3432,Z3432⟩⟩,⟨⟨Z1022,Z5248,Z1022,Z1022⟩,⟨Z1858,Z5667,Z1858,Z1858⟩,⟨Z2673,(R (R Z6754 u28 28) u74 74),Z2673,Z2673⟩,⟨Z3682,(R Z7746 u28 28),Z3682,Z3682⟩⟩,⟨⟨Z1161,Z5317,Z1161,Z1161⟩,⟨Z2047,(R Z5747 u124 124),Z2047,Z2047⟩,⟨(R Z2837 u87 87),Z7069,(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4228,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u8 Z1218 8),Z5355,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2068 8),Z5768,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2872,(R Z7139 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u8 Z305 8),Z4536,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5458,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u43 Z2250 43),(R (R Z5850 u124 124) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3176,(R Z7448 u28 28),Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4704 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1659 80),(R (R Z5549 u87 87) u126 126),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2527 49),(R Z6460 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3510,Z7628,Z3510,Z3510⟩⟩,⟨⟨Z1044,Z5268,Z1044,Z1044⟩,⟨Z1886,(R Z5696 u126 126),Z1886,Z1886⟩,⟨Z2736,(R Z6809 u94 94),Z2736,Z2736⟩,⟨Z3760,(R Z7782 u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4313 u87 87),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1293,Z5377,Z1293,Z1293⟩,⟨(R Z2101 u72 72),(R Z5784 u126 126),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u113 Z2934 113),(R Z7200 u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4572,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1521,(R Z5478 u124 124),Z1521,Z1521⟩,⟨(R u109 Z2320 109),(R Z5867 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3244 128),Z7477,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z958,(R Z5205 u124 124),Z958,Z958⟩,⟨Z1769,(R (R Z5569 u87 87) u124 124),Z1769,Z1769⟩,⟨Z2575,(R Z6570 u94 94),Z2575,Z2575⟩,⟨Z3593,(R Z7658 u94 94),Z3593,Z3593⟩⟩,⟨⟨Z1104,Z5285,Z1104,Z1104⟩,⟨(R Z1966 u6 6),Z5713,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2779,(R (R Z6839 u28 28) u94 94),Z2779,Z2779⟩,⟨Z3811,Z7821,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4392 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1326 26),Z5403,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2212 43),Z5810,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7260 u74 74) u94 94),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z4612 u124 124),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1579,(R Z5500 u124 124),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6102 u74 74),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3325,(R Z7535 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z999,(R Z5224 u87 87),Z999,Z999⟩,⟨(R u107 Z1818 107),(R (R Z5586 u87 87) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2645,Z6674,Z2645,Z2645⟩,⟨Z3649,(R Z7693 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z1149,(R Z5304 u124 124),Z1149,Z1149⟩,⟨Z2021,Z5734,Z2021,Z2021⟩,⟨Z2811,Z6857,Z2811,Z2811⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4492,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1395,(R Z5426 u87 87),Z1395,Z1395⟩,⟨(R u107 Z2232 107),(R Z5829 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7417,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4664 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1602,(R Z5533 u87 87),Z1602,Z1602⟩,⟨(R u113 Z2510 113),Z6330,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3437,(R Z7595 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z1027,Z5252,Z1027,Z1027⟩,⟨Z1864,Z5671,Z1864,Z1864⟩,⟨(R Z2679 u124 124),Z6780,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3688,(R Z7756 u28 28),Z3688,Z3688⟩⟩,⟨⟨Z1165,Z5321,Z1165,Z1165⟩,⟨Z2051,(R Z5752 u126 126),Z2051,Z2051⟩,⟨Z2843,Z7078,Z2843,Z2843⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4240,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1223,(R Z5360 u124 124),Z1223,Z1223⟩,⟨Z2077,(R Z5772 u126 126),Z2077,Z2077⟩,⟨Z2876,(R Z7143 u94 94),Z2876,Z2876⟩⟩,⟨⟨Z320,(R Z4543 u124 124),Z320,Z320⟩,⟨Z1471,(R Z5462 u126 126),Z1471,Z1471⟩,⟨(R u107 Z2270 107),(R Z5854 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3182 u64 64),(R Z7454 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4722 u124 124) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5555 u87 87),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u49 Z2532 49),Z6474,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3524,(R Z7644 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z1077,Z5272,Z1077,Z1077⟩,⟨Z1890,(R Z5700 u126 126),Z1890,Z1890⟩,⟨Z2748,Z6813,Z2748,Z2748⟩,⟨Z3764,(R Z7787 u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4332,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1302 u90 90),Z5382,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5788 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u26 Z2950 26),(R (R Z7229 u74 74) u94 94),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4580 u124 124),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1528,(R Z5485 u124 124),Z1528,Z1528⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z5872 u124 124) u126 126),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u128 Z3299 128),Z7489,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z971,Z5210,Z971,Z971⟩,⟨Z1774,(R Z5573 u87 87),Z1774,Z1774⟩,⟨(R u49 Z2588 49),(R Z6582 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3614,Z7669,Z3614,Z3614⟩⟩,⟨⟨Z1113,(R Z5289 u124 124),Z1113,Z1113⟩,⟨(R u70 Z1976 70),Z5719,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2784 u126 126),(R Z6843 u28 28),(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3820,Z7834,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4408 u87 87),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R Z1381 u28 28),Z5408,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2217 43),(R Z5815 u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3007 43),(R Z7266 u74 74),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u107 Z556 107),Z4619,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1583,(R (R Z5506 u124 124) u126 126),Z1583,Z1583⟩,⟨(R Z2456 u64 64),Z6162,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3339,(R Z7568 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z1008,(R Z5228 u87 87),Z1008,Z1008⟩,⟨Z1837,Z5659,Z1837,Z1837⟩,⟨Z2650,Z6696,Z2650,Z2650⟩,⟨Z3656,(R (R Z7733 u28 28) u94 94),Z3656,Z3656⟩⟩,⟨⟨Z1153,(R Z5308 u126 126),Z1153,Z1153⟩,⟨Z2032,Z5738,Z2032,Z2032⟩,⟨Z2818,Z6867,Z2818,Z2818⟩,Z3862⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4508 u126 126),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1400,(R Z5430 u87 87),Z1400,Z1400⟩,⟨(R u107 Z2238 107),(R (R Z5835 u124 124) u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3105,(R Z7424 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R Z748 u16 16),Z4680,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1614,(R Z5537 u87 87),Z1614,Z1614⟩,⟨(R u113 Z2514 113),(R Z6366 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,(R Z7600 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z1031,(R Z5256 u126 126),Z1031,Z1031⟩,⟨Z1873,(R Z5677 u124 124),Z1873,Z1873⟩,⟨(R u49 Z2694 49),Z6786,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3710,(R Z7763 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z1201,(R Z5325 u126 126),Z1201,Z1201⟩,⟨(R u8 Z2056 8),Z5756,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2850,(R Z7098 u94 94),Z2850,Z2850⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4208,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u8 Z1209 8),(R Z5332 u87 87),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2061,Z5761,Z2061,Z2061⟩,⟨(R Z2861 u64 64),Z7116,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4520,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1409,Z5449,Z1409,Z1409⟩,⟨(R u43 Z2243 43),Z5842,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3121 45),Z7430,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4688 u126 126),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1625,(R Z5542 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2519 113),Z6406,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,Z7612,Z3489,Z3489⟩⟩,⟨⟨Z1036,Z5261,Z1036,Z1036⟩,⟨Z1878,(R Z5684 u124 124),Z1878,Z1878⟩,⟨(R u113 Z2718 113),Z6794,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3719,(R Z7773 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4254,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5369,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2086,(R Z5777 u126 126),Z2086,Z2086⟩,⟨(R u128 Z2883 128),Z7160,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z348 u72 72),Z4556,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1507,Z5468,Z1507,Z1507⟩,⟨(R u45 Z2306 45),(R (R Z5860 u124 124) u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3235 u64 64),(R Z7459 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z930 u90 90),(R Z5194 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5560 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),Z6488,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3569,(R Z7650 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R Z1094 u87 87),Z5278,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z5705 u124 124) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2754,Z6822,Z2754,Z2754⟩,⟨Z3774,(R Z7794 u94 94),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4362 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1313 26),Z5390,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2177,Z5797,Z2177,Z2177⟩,⟨(R u26 Z2962 26),(R Z7246 u74 74),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u12 Z463 12),Z4588,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1572,(R Z5492 u126 126),Z1572,Z1572⟩,⟨(R u45 Z2335 45),(R Z5990 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),Z7507,(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩,⟨⟨(R Z988 u87 87),Z5216,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1781,(R (R Z5578 u87 87) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2613 113),(R Z6594 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3619,Z7676,Z3619,Z3619⟩⟩,⟨⟨(R u70 Z1127 70),Z5297,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1988 70),Z5724,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2796,(R Z6849 u94 94),Z2796,Z2796⟩,⟨Z3827,Z7843,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4416 u87 87) u126 126),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1388,(R Z5416 u124 124),Z1388,Z1388⟩,⟨(R u43 Z2224 43),Z5822,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3037 107),(R Z7401 u28 28),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4639 u124 124),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1588,(R Z5523 u87 87),Z1588,Z1588⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6298,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3395,Z7573,Z3395,Z3395⟩⟩,⟨⟨Z1019,(R (R Z5233 u87 87) u126 126),Z1019,Z1019⟩,⟨Z1850,Z5664,Z1850,Z1850⟩,⟨Z2666,(R Z6739 u94 94),Z2666,Z2666⟩,⟨Z3675,(R (R Z7739 u28 28) u94 94),Z3675,Z3675⟩⟩,⟨⟨Z1158,(R Z5313 u87 87),Z1158,Z1158⟩,⟨Z2043,(R Z5744 u124 124),Z2043,Z2043⟩,⟨Z2834,Z6876,Z2834,Z2834⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4216,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1215 8),(R (R Z5338 u87 87) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2065 8),(R Z5765 u124 124),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2867,(R Z7135 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4528,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5454,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2247 43),Z5846,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3150 109),Z7442,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4698 u124 124),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5546 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6434,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,Z7619,Z3500,Z3500⟩⟩,⟨⟨Z1040,(R Z5265 u124 124),Z1040,Z1040⟩,⟨Z1883,Z5693,Z1883,Z1883⟩,⟨(R u113 Z2726 113),Z6801,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3756,(R Z7778 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4276,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1254,Z5374,Z1254,Z1254⟩,⟨(R Z2097 u72 72),(R Z5781 u126 126),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u113 Z2921 113),(R (R Z7193 u74 74) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4564,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1516 u77 77) u94 94),Z5472,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2311 45),(R Z5864 u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3239 128),Z7469,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R Z934 u90 90),Z5199,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1755,(R Z5565 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z6554 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3578,(R Z7655 u94 94),Z3578,Z3578⟩⟩,⟨⟨Z1099,(R Z5282 u124 124),Z1099,Z1099⟩,⟨Z1955,Z5710,Z1955,Z1955⟩,⟨Z2770,Z6827,Z2770,Z2770⟩,⟨Z3799,Z7806,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4380 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1317 26),Z5396,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R (R Z2203 u74 74) u110 110),Z5806,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7253 u28 28) u74 74),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4608,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1576,(R Z5497 u126 126),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6006,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3317,(R Z7532 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z993,(R Z5220 u126 126),Z993,Z993⟩,⟨(R u43 Z1802 43),(R (R Z5582 u87 87) u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2626,Z6658,Z2626,Z2626⟩,⟨Z3635,Z7683,Z3635,Z3635⟩⟩,⟨⟨(R u70 Z1137 70),(R Z5301 u126 126),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2017,(R Z5729 u124 124),Z2017,Z2017⟩,⟨Z2808,(R Z6853 u94 94),Z2808,Z2808⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4479,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1392,(R Z5422 u87 87),Z1392,Z1392⟩,⟨(R u107 Z2228 107),(R Z5826 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3045 107),(R Z7413 u28 28),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4648,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1592,(R (R Z5529 u87 87) u124 124),Z1592,Z1592⟩,⟨(R u113 Z2507 113),(R Z6314 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3433,(R (R Z7588 u28 28) u94 94),Z3433,Z3433⟩⟩,⟨⟨Z1023,Z5249,Z1023,Z1023⟩,⟨Z1859,Z5668,Z1859,Z1859⟩,⟨(R Z2675 u124 124),(R (R Z6755 u74 74) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3683,(R Z7748 u28 28),Z3683,Z3683⟩⟩,⟨⟨Z1162,Z5318,Z1162,Z1162⟩,⟨Z2048,(R Z5748 u126 126),Z2048,Z2048⟩,⟨(R Z2838 u87 87),Z7070,(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4232,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1219,Z5356,Z1219,Z1219⟩,⟨(R u8 Z2069 8),Z5769,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2873,(R Z7140 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z308 8),Z4538,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5459,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z5851 u124 124),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z3179 u64 64),(R Z7449 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4708,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5550 u87 87),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u49 Z2528 49),Z6466,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3517,(R Z7633 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z1064,Z5269,Z1064,Z1064⟩,⟨Z1887,Z5697,Z1887,Z1887⟩,⟨Z2737,Z6810,Z2737,Z2737⟩,⟨Z3761,(R Z7783 u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4315 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1296,Z5378,Z1296,Z1296⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5785,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R Z7215 u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z4573,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1523,(R Z5479 u126 126),Z1523,Z1523⟩,⟨(R u109 Z2322 109),(R Z5868 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3246 128),Z7479,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z959,(R Z5206 u126 126),Z959,Z959⟩,⟨Z1771,(R (R Z5570 u87 87) u126 126),Z1771,Z1771⟩,⟨(R u49 Z2576 49),(R Z6574 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3595,Z7663,Z3595,Z3595⟩⟩,⟨⟨Z1106,Z5286,Z1106,Z1106⟩,⟨(R Z1967 u6 6),(R Z5714 u124 124),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2781 u126 126),(R Z6840 u28 28),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3813,Z7823,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4396 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1327 26),Z5404,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2213 43),(R Z5811 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,(R (R Z7261 u74 74) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z531 43),(R Z4616 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1580,(R Z5501 u126 126),Z1580,Z1580⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6130 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3327,(R Z7536 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z1001,(R Z5225 u87 87),Z1001,Z1001⟩,⟨(R u107 Z1819 107),Z5653,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2646,Z6676,Z2646,Z2646⟩,⟨Z3651,(R Z7695 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z1150,(R Z5305 u126 126),Z1150,Z1150⟩,⟨Z2022,(R Z5735 u124 124),Z2022,Z2022⟩,⟨Z2812,Z6858,Z2812,Z2812⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4496,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1397,(R Z5427 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2233 107),(R Z5830 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7418,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z724,(R Z4668 u126 126),Z724,Z724⟩,⟨Z1605,(R Z5534 u87 87),Z1605,Z1605⟩,⟨(R u113 Z2511 113),Z6332,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3439,(R Z7597 u94 94),Z3439,Z3439⟩⟩,⟨⟨Z1028,Z5253,Z1028,Z1028⟩,⟨Z1866,Z5672,Z1866,Z1866⟩,⟨(R Z2680 u124 124),Z6781,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3694,(R Z7757 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z1166,Z5322,Z1166,Z1166⟩,⟨Z2052,Z5753,Z2052,Z2052⟩,⟨Z2844,(R Z7086 u94 94),Z2844,Z2844⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4244 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1238,(R Z5361 u126 126),Z1238,Z1238⟩,⟨Z2078,Z5773,Z2078,Z2078⟩,⟨(R u128 Z2877 128),Z7146,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z326,(R Z4544 u124 124),Z326,Z326⟩,⟨Z1489,Z5464,Z1489,Z1489⟩,⟨(R u107 Z2273 107),(R Z5855 u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3184 u64 64),(R Z7455 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4724 u124 124) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5556 u87 87) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),Z6476,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3525,(R Z7646 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z1089 u87 87),Z5273,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 Z1892 45),Z5701,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2749,Z6814,Z2749,Z2749⟩,⟨Z3765,(R Z7788 u94 94),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4346,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1304 u90 90),Z5385,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5792,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u26 Z2953 26),(R Z7232 u74 74),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R Z4582 u126 126),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u26 Z1530 26),(R Z5486 u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2330 45),Z5970,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3300 128),(R Z7492 u94 94),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R Z983 u87 87),Z5211,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1777,(R (R Z5574 u87 87) u124 124),Z1777,Z1777⟩,⟨(R u113 Z2602 113),(R Z6584 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3615,Z7671,Z3615,Z3615⟩⟩,⟨⟨(R Z1119 u6 6),(R Z5290 u126 126),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u70 Z1979 70),Z5720,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2785 u126 126),(R Z6844 u28 28),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3821,Z7835,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z4409 u87 87) u124 124),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R Z1382 u28 28),(R Z5409 u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2218 43),(R Z5816 u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3009 43),(R Z7279 u74 74),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z557 107),Z4620,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1584,(R Z5507 u124 124),Z1584,Z1584⟩,⟨(R Z2457 u16 16),(R Z6182 u74 74),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3388,(R Z7569 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R Z1010 u28 28),(R Z5229 u87 87),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1841,(R Z5660 u124 124),Z1841,Z1841⟩,⟨Z2651,Z6733,Z2651,Z2651⟩,⟨Z3658,(R (R Z7735 u28 28) u94 94),Z3658,Z3658⟩⟩,⟨⟨Z1154,Z5309,Z1154,Z1154⟩,⟨Z2034,Z5739,Z2034,Z2034⟩,⟨Z2819,Z6869,Z2819,Z2819⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4513,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,Z5443,Z1401,Z1401⟩,⟨(R u107 Z2239 107),(R Z5836 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3108 45),(R Z7425 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4684 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1617,(R Z5538 u87 87),Z1617,Z1617⟩,⟨(R u113 Z2515 113),(R Z6368 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,(R Z7601 u94 94),Z3464,Z3464⟩⟩,⟨⟨Z1032,Z5257,Z1032,Z1032⟩,⟨Z1874,(R Z5678 u126 126),Z1874,Z1874⟩,⟨(R u113 Z2708 113),Z6787,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3712,(R Z7764 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z1203,Z5326,Z1203,Z1203⟩,⟨Z2057,Z5757,Z2057,Z2057⟩,⟨Z2852,Z7103,Z2852,Z2852⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4209,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1210,(R Z5333 u87 87),Z1210,Z1210⟩,⟨(R u8 Z2062 8),Z5762,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2864 u64 64),(R (R Z7128 u28 28) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4521,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1411,(R Z5451 u124 124),Z1411,Z1411⟩,⟨(R u43 Z2244 43),Z5843,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3143 109),Z7431,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4690,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1627,(R Z5543 u87 87),Z1627,Z1627⟩,⟨(R u113 Z2521 113),(R Z6410 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3491,Z7613,Z3491,Z3491⟩⟩,⟨⟨Z1037,Z5262,Z1037,Z1037⟩,⟨Z1879,Z5686,Z1879,Z1879⟩,⟨(R u113 Z2719 113),(R Z6796 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3733,(R Z7774 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4258 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5370 u124 124),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2087,Z5778,Z2087,Z2087⟩,⟨(R u128 Z2884 128),Z7161,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4558,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1510,Z5469,Z1510,Z1510⟩,⟨(R u45 Z2308 45),(R Z5861 u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3236 u64 64),Z7462,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),Z5196,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1731,(R Z5561 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2554 113),Z6502,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3572,(R Z7652 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z1095,Z5279,Z1095,Z1095⟩,⟨(R u109 Z1931 109),(R Z5706 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2756,Z6823,Z2756,Z2756⟩,⟨Z3793,Z7797,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4364 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1314 26),Z5392,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2178,(R Z5800 u126 126),Z2178,Z2178⟩,⟨(R u26 Z2964 26),(R (R (R Z7248 u28 28) u74 74) u94 94),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u26 Z469 26),Z4592,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1573,Z5494,Z1573,Z1573⟩,⟨(R u45 Z2337 45),(R Z5992 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R Z3314 u126 126) 128),(R (R Z7522 u28 28) u94 94),(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩,⟨⟨Z989,Z5217,Z989,Z989⟩,⟨Z1782,(R (R Z5579 u87 87) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2614 113),(R Z6596 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3620,Z7678,Z3620,Z3620⟩⟩,⟨⟨Z1128,Z5298,Z1128,Z1128⟩,⟨(R Z1990 u110 110),Z5725,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2797,(R Z6850 u94 94),Z2797,Z2797⟩,⟨Z3828,Z7844,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z177,(R Z4420 u87 87),Z177,Z177⟩,⟨Z1389,(R Z5419 u87 87),Z1389,Z1389⟩,⟨(R u43 Z2225 43),Z5823,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3041 107),(R Z7402 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4640 u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1589,(R Z5526 u87 87),Z1589,Z1589⟩,⟨(R u49 Z2495 49),Z6300,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3397,Z7574,Z3397,Z3397⟩⟩,⟨⟨Z1020,(R Z5234 u87 87),Z1020,Z1020⟩,⟨Z1853,Z5665,Z1853,Z1853⟩,⟨Z2667,Z6742,Z2667,Z2667⟩,⟨Z3677,(R Z7742 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z1159,Z5315,Z1159,Z1159⟩,⟨Z2044,(R Z5745 u126 126),Z2044,Z2044⟩,⟨(R Z2835 u87 87),Z6881,(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1216,Z5352,Z1216,Z1216⟩,⟨Z2066,(R Z5766 u126 126),Z2066,Z2066⟩,⟨(R u128 Z2868 128),(R Z7137 u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z300,Z4532,Z300,Z300⟩,⟨(R (R Z1461 u90 90) u124 124),Z5455,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2248 43),(R Z5847 u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3151 109),(R (R Z7444 u28 28) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4700 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5547 u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6454 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3501,Z7623,Z3501,Z3501⟩⟩,⟨⟨Z1041,(R Z5266 u126 126),Z1041,Z1041⟩,⟨Z1884,Z5694,Z1884,Z1884⟩,⟨Z2731,Z6806,Z2731,Z2731⟩,⟨Z3758,(R Z7779 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4306 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1255 26),Z5375,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2099 u72 72),Z5782,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u113 Z2924 113),(R Z7196 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4568,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1517 u77 77) u94 94),Z5475,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 Z2312 45),Z5865,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3241 128),Z7474,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z936,Z5201,Z936,Z936⟩,⟨Z1756,(R Z5567 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R Z6562 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3589,(R Z7656 u94 94),Z3589,Z3589⟩⟩,⟨⟨Z1100,(R Z5283 u126 126),Z1100,Z1100⟩,⟨Z1964,Z5711,Z1964,Z1964⟩,⟨Z2772,(R Z6829 u28 28),Z2772,Z2772⟩,⟨Z3800,Z7818,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4384 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1324 26),Z5398,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z5808 u124 124),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7255 u28 28) u74 74),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z512,(R Z4609 u124 124),Z512,Z512⟩,⟨Z1577,Z5498,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6010,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3321,(R Z7533 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z995,Z5221,Z995,Z995⟩,⟨Z1807,(R (R (R Z5584 u87 87) u124 124) u126 126),Z1807,Z1807⟩,⟨Z2628,Z6666,Z2628,Z2628⟩,⟨Z3639,(R (R Z7688 u28 28) u94 94),Z3639,Z3639⟩⟩,⟨⟨(R u70 Z1140 70),Z5302,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2018,(R Z5730 u126 126),Z2018,Z2018⟩,⟨Z2809,(R Z6854 u94 94),Z2809,Z2809⟩,Z3832⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4480,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1393,(R Z5423 u87 87),Z1393,Z1393⟩,⟨(R u107 Z2229 107),Z5827,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3047 u124 124),(R Z7414 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 Z631 45),Z4652,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1598,(R (R Z5530 u87 87) u126 126),Z1598,Z1598⟩,⟨(R u113 Z2508 113),(R Z6316 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,(R Z7591 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z1025,Z5250,Z1025,Z1025⟩,⟨Z1862,(R Z5669 u124 124),Z1862,Z1862⟩,⟨(R Z2676 u124 124),(R Z6758 u74 74),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3684,(R Z7754 u28 28),Z3684,Z3684⟩⟩,⟨⟨Z1163,Z5319,Z1163,Z1163⟩,⟨Z2049,(R (R Z5750 u124 124) u126 126),Z2049,Z2049⟩,⟨Z2840,(R Z7072 u28 28),Z2840,Z2840⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4236,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1220 8),Z5358,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2070,Z5770,Z2070,Z2070⟩,⟨(R u128 Z2874 128),(R Z7141 u94 94),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u8 Z309 8),Z4540,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1466,Z5460,Z1466,Z1466⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z5852 u126 126),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R Z3180 u64 64),(R Z7451 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4712 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1668 80),(R Z5552 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2529 49),Z6470,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3519,(R Z7634 u94 94),Z3519,Z3519⟩⟩,⟨⟨Z1065,Z5270,Z1065,Z1065⟩,⟨Z1888,Z5698,Z1888,Z1888⟩,⟨Z2742,Z6811,Z2742,Z2742⟩,⟨Z3762,(R Z7784 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4316 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1299,(R Z5379 u124 124),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5786 u124 124) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,(R (R Z7218 u74 74) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4575,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u26 Z1524 26),Z5480,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2323 109),(R (R Z5869 u124 124) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,Z7481,Z3263,Z3263⟩⟩,⟨⟨Z960,Z5207,Z960,Z960⟩,⟨Z1772,(R Z5571 u87 87),Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R Z6578 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3609,Z7667,Z3609,Z3609⟩⟩,⟨⟨Z1108,Z5287,Z1108,Z1108⟩,⟨(R Z1969 u6 6),(R Z5715 u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2782 u126 126),(R Z6841 u28 28),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3817,Z7828,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z139,(R Z4400 u87 87),Z139,Z139⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z5406 u126 126),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u43 Z2214 43),(R Z5812 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3002 43),(R (R Z7262 u74 74) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4617,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1581,Z5502,Z1581,Z1581⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6132 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3328,(R Z7537 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1002,(R Z5226 u87 87),Z1002,Z1002⟩,⟨(R u107 Z1827 107),Z5656,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,Z6682,Z2648,Z2648⟩,⟨Z3653,(R Z7703 u94 94),Z3653,Z3653⟩⟩,⟨⟨Z1151,Z5306,Z1151,Z1151⟩,⟨Z2025,(R Z5736 u126 126),Z2025,Z2025⟩,⟨Z2815,Z6863,Z2815,Z2815⟩,Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4504 u124 124),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1398,(R (R Z5428 u87 87) u124 124),Z1398,Z1398⟩,⟨(R u107 Z2234 107),Z5831,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7419,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4672,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1610,(R Z5535 u87 87),Z1610,Z1610⟩,⟨(R u113 Z2512 113),Z6334,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,(R Z7598 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z1029,Z5254,Z1029,Z1029⟩,⟨Z1867,Z5673,Z1867,Z1867⟩,⟨(R u49 Z2682 49),(R Z6783 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3707,(R Z7759 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z1167,Z5323,Z1167,Z1167⟩,⟨(R u8 Z2053 8),Z5754,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2846,Z7095,Z2846,Z2846⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4246 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1240,Z5362,Z1240,Z1240⟩,⟨Z2080,Z5774,Z2080,Z2080⟩,⟨Z2878,Z7150,Z2878,Z2878⟩⟩,⟨⟨Z341,(R Z4546 u126 126),Z341,Z341⟩,⟨Z1490,Z5465,Z1490,Z1490⟩,⟨(R u45 Z2299 45),Z5856,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,(R Z7456 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z906,(R Z4728 u124 124),Z906,Z906⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5557 u87 87) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),Z6478,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3528,(R Z7647 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z1090 u87 87),(R Z5274 u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u45 Z1898 45),(R Z5702 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2750,(R Z6819 u28 28),Z2750,Z2750⟩,⟨Z3767,(R Z7789 u94 94),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z88,Z4348,Z88,Z88⟩,⟨(R Z1305 u90 90),Z5386,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2155,(R Z5793 u124 124),Z2155,Z2155⟩,⟨Z2958,(R Z7234 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z414 1),(R Z4584 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1532 26),Z5488,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2331 45),Z5972,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3310 128),Z7497,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R Z984 u87 87),Z5212,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1778,(R (R Z5575 u87 87) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2603 113),(R Z6586 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3616,Z7673,Z3616,Z3616⟩⟩,⟨⟨Z1122,Z5291,Z1122,Z1122⟩,⟨Z1981,Z5721,Z1981,Z1981⟩,⟨(R Z2786 u126 126),(R Z6845 u28 28),(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3824,Z7837,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z4411 u87 87) u124 124),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R Z1383 u28 28),(R Z5410 u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2221 43),Z5818,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3011 43),(R Z7281 u74 74),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z558 107),Z4632,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1585,(R Z5508 u126 126),Z1585,Z1585⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6186 u74 74),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3392,Z7570,Z3392,Z3392⟩⟩,⟨⟨Z1016,(R Z5230 u87 87),Z1016,Z1016⟩,⟨Z1843,(R Z5661 u126 126),Z1843,Z1843⟩,⟨Z2660,Z6735,Z2660,Z2660⟩,⟨Z3671,(R (R Z7736 u28 28) u94 94),Z3671,Z3671⟩⟩,⟨⟨Z1155,(R (R Z5310 u124 124) u126 126),Z1155,Z1155⟩,⟨Z2035,(R Z5740 u124 124),Z2035,Z2035⟩,⟨Z2821,Z6870,Z2821,Z2821⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4514,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1404,Z5444,Z1404,Z1404⟩,⟨(R u107 Z2240 107),(R Z5837 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3111 45),Z7427,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z750,(R Z4685 u126 126),Z750,Z750⟩,⟨(R Z1619 u87 87),(R (R Z5539 u87 87) u124 124),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2516 113),Z6386,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R Z7602 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1033,Z5258,Z1033,Z1033⟩,⟨Z1875,Z5679,Z1875,Z1875⟩,⟨(R u113 Z2712 113),Z6788,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3713,(R Z7770 u94 94),Z3713,Z3713⟩⟩,⟨⟨(R u8 Z1204 8),(R Z5328 u87 87),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2058 8),(R Z5758 u124 124),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2853,(R Z7108 u28 28),Z2853,Z2853⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4210,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u8 Z1211 8),(R Z5335 u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2063,Z5763,Z2063,Z2063⟩,⟨(R Z2865 u64 64),(R Z7129 u28 28),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4523,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1412,(R Z5452 u126 126),Z1412,Z1412⟩,⟨(R u43 Z2245 43),(R Z5844 u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3145 109),(R Z7434 u28 28),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4692,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5544 u87 87),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨Z2522,(R Z6414 u94 94),Z2522,Z2522⟩,⟨Z3496,Z7614,Z3496,Z3496⟩⟩,⟨⟨Z1038,Z5263,Z1038,Z1038⟩,⟨Z1881,Z5689,Z1881,Z1881⟩,⟨(R u113 Z2720 113),(R Z6797 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3735,(R Z7776 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4270,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5371 u126 126),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2089,Z5779,Z2089,Z2089⟩,⟨(R u128 Z2886 128),(R Z7191 u74 74),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4560,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z5470 u124 124),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u45 Z2309 45),(R Z5862 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3237,Z7464,Z3237,Z3237⟩⟩,⟨⟨Z932,Z5197,Z932,Z932⟩,⟨Z1742,(R (R Z5563 u87 87) u124 124),Z1742,Z1742⟩,⟨(R u113 Z2555 113),(R (R Z6534 u28 28) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3574,(R Z7653 u94 94),Z3574,Z3574⟩⟩,⟨⟨Z1096,Z5280,Z1096,Z1096⟩,⟨Z1939,Z5708,Z1939,Z1939⟩,⟨Z2757,Z6824,Z2757,Z2757⟩,⟨Z3794,Z7798,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4368,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1315 26),Z5393,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2195,(R Z5804 u124 124),Z2195,Z2195⟩,⟨(R u26 Z2965 26),(R (R Z7249 u28 28) u74 74),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z4600,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1574,Z5495,Z1574,Z1574⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5994 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 (R Z3315 u124 124) 128),(R Z7526 u28 28),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨Z990,Z5218,Z990,Z990⟩,⟨Z1784,(R Z5580 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2616 113),Z6606,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3632,Z7679,Z3632,Z3632⟩⟩,⟨⟨(R u70 Z1131 70),Z5299,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1996,Z5727,Z1996,Z1996⟩,⟨Z2801,(R Z6851 u94 94),Z2801,Z2801⟩,Z3829⟩⟩,⟨⟨⟨Z183,Z4476,Z183,Z183⟩,⟨Z1390,(R Z5420 u87 87),Z1390,Z1390⟩,⟨(R u107 Z2226 107),Z5824,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3042 107),Z7406,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4644 u126 126),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1590,(R Z5527 u87 87),Z1590,Z1590⟩,⟨(R u49 Z2505 49),Z6302,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,Z7575,Z3399,Z3399⟩⟩,⟨⟨Z1021,Z5247,Z1021,Z1021⟩,⟨Z1856,Z5666,Z1856,Z1856⟩,⟨Z2670,Z6743,Z2670,Z2670⟩,⟨Z3680,(R Z7744 u28 28),Z3680,Z3680⟩⟩,⟨⟨Z1160,Z5316,Z1160,Z1160⟩,⟨Z2046,Z5746,Z2046,Z2046⟩,⟨(R Z2836 u87 87),(R (R Z7043 u28 28) u74 74),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4224,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u8 Z1217 8),Z5353,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2067 8),Z5767,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u128 Z2871 128),(R Z7138 u94 94),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u8 Z302 8),Z4534,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),Z5456,(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z5848 u126 126),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R Z3153 u126 126),(R Z7447 u28 28),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4702 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z5548 u87 87) u124 124),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6458 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,Z7627,Z3506,Z3506⟩⟩,⟨⟨Z1042,Z5267,Z1042,Z1042⟩,⟨Z1885,(R Z5695 u124 124),Z1885,Z1885⟩,⟨Z2734,(R Z6808 u28 28),Z2734,Z2734⟩,⟨Z3759,(R Z7780 u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4310,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1292,Z5376,Z1292,Z1292⟩,⟨(R Z2100 u72 72),(R Z5783 u124 124),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u113 Z2928 113),(R Z7197 u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4570,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1520 26),Z5476,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2319 109),(R (R Z5866 u124 124) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3242 128),Z7475,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z957,Z5203,Z957,Z957⟩,⟨Z1768,(R Z5568 u87 87),Z1768,Z1768⟩,⟨Z2574,(R Z6564 u28 28),Z2574,Z2574⟩,⟨Z3591,(R Z7657 u94 94),Z3591,Z3591⟩⟩,⟨⟨Z1102,Z5284,Z1102,Z1102⟩,⟨(R Z1965 u6 6),Z5712,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2773,Z6833,Z2773,Z2773⟩,⟨Z3810,Z7819,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4388 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1325 26),Z5399,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z5809 u126 126),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7258 u74 74) u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4611 u124 124),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1578,Z5499,Z1578,Z1578⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6012,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3322,(R Z7534 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z996,(R Z5223 u87 87),Z996,Z996⟩,⟨(R u107 Z1815 107),(R (R Z5585 u87 87) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2633,Z6667,Z2633,Z2633⟩,⟨Z3641,(R Z7691 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R Z1143 u94 94),Z5303,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2020,Z5731,Z2020,Z2020⟩,⟨Z2810,Z6856,Z2810,Z2810⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4484,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1394,(R Z5425 u87 87),Z1394,Z1394⟩,⟨(R u107 Z2230 107),Z5828,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3073 u64 64),Z7415,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4656,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1599,(R Z5532 u87 87),Z1599,Z1599⟩,⟨(R u113 Z2509 113),Z6326,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3436,(R Z7593 u28 28),Z3436,Z3436⟩⟩,⟨⟨Z1026,Z5251,Z1026,Z1026⟩,⟨Z1863,(R Z5670 u126 126),Z1863,Z1863⟩,⟨(R Z2678 u124 124),Z6779,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3686,(R Z7755 u28 28),Z3686,Z3686⟩⟩,⟨⟨Z1164,Z5320,Z1164,Z1164⟩,⟨Z2050,(R Z5751 u124 124),Z2050,Z2050⟩,⟨Z2841,(R Z7073 u94 94),Z2841,Z2841⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4238,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1221 8),Z5359,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2076,(R Z5771 u124 124),Z2076,Z2076⟩,⟨(R u128 Z2875 128),(R Z7142 u94 94),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4541 u124 124),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1468,(R Z5461 u124 124),Z1468,Z1468⟩,⟨(R u107 Z2269 107),Z5853,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3181 u64 64),(R Z7453 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4716 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z5554 u87 87),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u49 Z2530 49),Z6472,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3521,(R (R Z7643 u28 28) u94 94),Z3521,Z3521⟩⟩,⟨⟨Z1076,Z5271,Z1076,Z1076⟩,⟨Z1889,(R Z5699 u124 124),Z1889,Z1889⟩,⟨Z2745,Z6812,Z2745,Z2745⟩,⟨Z3763,(R Z7785 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4330,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1301 u90 90),(R Z5380 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5787 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,(R Z7223 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4576,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u26 Z1526 26),Z5483,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2325 109),(R Z5871 u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3298 128),Z7483,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z970,(R Z5208 u87 87),Z970,Z970⟩,⟨Z1773,(R Z5572 u87 87),Z1773,Z1773⟩,⟨(R u49 Z2587 49),(R Z6580 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3613,Z7668,Z3613,Z3613⟩⟩,⟨⟨Z1110,Z5288,Z1110,Z1110⟩,⟨(R u70 Z1973 70),Z5716,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2783,(R Z6842 u28 28),Z2783,Z2783⟩,⟨Z3818,Z7833,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z141,(R Z4404 u87 87),Z141,Z141⟩,⟨Z1360,Z5407,Z1360,Z1360⟩,⟨(R u43 Z2216 43),(R (R Z5814 u124 124) u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3005 43),(R (R Z7263 u74 74) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z554 107),Z4618,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1582,(R Z5504 u126 126),Z1582,Z1582⟩,⟨Z2435,(R Z6134 u94 94),Z2435,Z2435⟩,⟨Z3337,Z7555,Z3337,Z3337⟩⟩,⟨⟨Z1005,(R Z5227 u87 87),Z1005,Z1005⟩,⟨(R u107 Z1828 107),Z5658,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2649,Z6694,Z2649,Z2649⟩,⟨Z3654,Z7719,Z3654,Z3654⟩⟩,⟨⟨Z1152,(R Z5307 u124 124),Z1152,Z1152⟩,⟨Z2026,Z5737,Z2026,Z2026⟩,⟨Z2816,Z6865,Z2816,Z2816⟩,Z3861⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4506 u126 126),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1399,(R (R Z5429 u87 87) u126 126),Z1399,Z1399⟩,⟨(R u107 Z2235 107),(R Z5833 u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7420,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4676,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1611,(R Z5536 u87 87),Z1611,Z1611⟩,⟨(R u113 Z2513 113),Z6336,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,(R Z7599 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z1030,(R Z5255 u124 124),Z1030,Z1030⟩,⟨Z1870,Z5675,Z1870,Z1870⟩,⟨(R u49 Z2688 49),(R Z6784 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3708,(R Z7761 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z1168,(R Z5324 u124 124),Z1168,Z1168⟩,⟨Z2054,Z5755,Z2054,Z2054⟩,⟨Z2847,(R Z7097 u28 28),Z2847,Z2847⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4248 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1242,Z5367,Z1242,Z1242⟩,⟨Z2081,Z5775,Z2081,Z2081⟩,⟨(R u128 Z2880 128),Z7158,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z344,(R Z4548 u126 126),Z344,Z344⟩,⟨Z1503,Z5466,Z1503,Z1503⟩,⟨(R u45 Z2300 45),(R Z5857 u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3232 u64 64),(R Z7457 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z921,(R Z4732 u126 126),Z921,Z921⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5558 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),Z6480,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3545,(R Z7648 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z1091 u87 87),(R Z5275 u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1918 109),(R Z5703 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2751,(R Z6820 u94 94),Z2751,Z2751⟩,⟨Z3769,(R Z7791 u94 94),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4350,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1306,(R Z5387 u124 124),Z1306,Z1306⟩,⟨Z2175,(R Z5794 u126 126),Z2175,Z2175⟩,⟨(R u26 Z2959 26),(R (R Z7238 u28 28) u74 74),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4585,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1534,Z5489,Z1534,Z1534⟩,⟨(R u45 Z2332 45),Z5982,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z7502 u28 28),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩,⟨⟨(R Z985 u87 87),Z5213,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1779,(R Z5576 u87 87),Z1779,Z1779⟩,⟨(R u113 Z2604 113),(R Z6588 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3617,Z7674,Z3617,Z3617⟩⟩,⟨⟨(R u70 Z1124 70),(R Z5295 u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1982 70),(R Z5722 u124 124),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2787,(R Z6846 u28 28),Z2787,Z2787⟩,⟨Z3825,Z7838,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z4412 u87 87) u124 124),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R Z1384 u28 28),(R Z5412 u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2222 43),Z5819,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3016 43),(R Z7285 u74 74),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z559 u76 76),Z4636,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1586,(R Z5521 u87 87),Z1586,Z1586⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6198 u74 74) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3393,Z7571,Z3393,Z3393⟩⟩,⟨⟨Z1017,(R Z5231 u87 87),Z1017,Z1017⟩,⟨Z1847,Z5662,Z1847,Z1847⟩,⟨Z2661,Z6736,Z2661,Z2661⟩,⟨Z3672,(R (R Z7737 u28 28) u94 94),Z3672,Z3672⟩⟩,⟨⟨Z1156,(R Z5311 u124 124),Z1156,Z1156⟩,⟨Z2038,(R Z5741 u126 126),Z2038,Z2038⟩,⟨Z2827,Z6872,Z2827,Z2827⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4515,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1407,Z5446,Z1407,Z1407⟩,⟨(R u107 Z2241 107),(R Z5840 u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3113 45),Z7428,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4686 u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1622 u87 87),(R (R Z5540 u87 87) u126 126),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2517 113),Z6394,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R Z7603 u94 94),Z3467,Z3467⟩⟩,⟨⟨Z1034,Z5259,Z1034,Z1034⟩,⟨Z1876,Z5682,Z1876,Z1876⟩,⟨(R u113 Z2713 113),Z6789,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3715,(R Z7771 u94 94),Z3715,Z3715⟩⟩,⟨⟨Z1206,(R Z5329 u87 87),Z1206,Z1206⟩,⟨(R u8 Z2059 8),(R Z5759 u126 126),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2856,(R Z7109 u94 94),Z2856,Z2856⟩,(R Z4200 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32584 ok32584)
