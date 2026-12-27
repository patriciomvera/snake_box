import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s29767 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144021517400522768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 900806791724777500) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 1099008065611399276) (lf 1712209) (lf 1712209)) (node (lf 7449747505) (lf 8781695110963702595632) (lf 7449747505) (lf 7449747505))) (node (node (lf 9597722763) (lf 927840484519862324) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 9371756724247253647390) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038938879508502) (lf 1153014972490792972) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816699) (lf 1153055660595642472) (lf 17114816699) (lf 17114816699))) (node (node (lf 3422724115) (lf 918813493921284112) (lf 3422724115) (lf 3422724115)) (node (lf 12685107381) (lf 8265042163909842763828) (lf 12685107381) (lf 12685107381)) (node (lf 8389369933) (lf 9002812830075578630164) (lf 8389369933) (lf 8389369933)) (lf 3408159)) (node (node (lf 12550660251) (lf 900803493189877784) (lf 12550660251) (lf 12550660251)) (node (lf 128107668971721) (lf 116011094310920) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 1153051257985663012) (lf 7449927719) (lf 7449927719)) (lf 3408225))) (node (node (node (lf 1089541) (lf 83571205496856) (lf 1089541) (lf 1089541)) (node (lf 7315267627) (lf 837768490630152220) (lf 7315267627) (lf 7315267627)) (node (lf 5436448785) (lf 6789149491433807593480) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 1153051258925187122) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112709673787531) (lf 954865381221621818) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916265447573) (lf 9371873817837565493278) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288981) (lf 936852085981970444) (lf 6510288981) (lf 6510288981)) (lf 141304358985967)) (node (node (lf 46730922074117) (lf 810727101253877776) (lf 46730922074117) (lf 46730922074117)) (node (lf 1597507) (lf 1144013269855338548) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 9003056024455457079316) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195187)) (node (node (lf 10671579279) (lf 9371657641756916432920) (lf 10671579279) (lf 10671579279)) (node (lf 13893197963) (lf 1062965520469164052) (lf 13893197963) (lf 13893197963)) (node (lf 128108541542600) (lf 1153018273038991402) (lf 128108541542600) (lf 128108541542600)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 116559171977244) (lf 11074183301) (lf 11074183301)) (node (lf 16040419471) (lf 954873077803057180) (lf 16040419471) (lf 16040419471)) (node (lf 8265082710607389065360) (lf 1062952875280138248) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 134706416615604) (lf 1153051259327840312) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 113810124972175) (lf 1008918479804039244) (lf 113810124972175) (lf 113810124972175)) (node (lf 101167016493206) (lf 918836583665713192) (lf 101167016493206) (lf 101167016493206)) (node (lf 761939) (lf 8707655914397899292686) (lf 761939) (lf 761939)) (lf 3350935)) (node (node (lf 7822230218758660702340) (lf 7379535378184181071888) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 125908377247941) (lf 9371954898024021098554) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 9002776810074652622884) (lf 1925351) (lf 1925351)) (lf 3227973)) (node (node (lf 1400995) (lf 810731504132325400) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 140751649718314) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 1153049059365027882) (lf 15772246187) (lf 15772246187)) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 1008913529518686238) (lf 40134926016521) (lf 40134926016521)) (node (lf 11289920812058490978322) (lf 1144037459110920220) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 119311307415701) (lf 8707529812508821061644) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852597305) (lf 140753461805166) (lf 7852597305) (lf 7852597305))) (node (node (lf 10035389090457605750796) (lf 684626310076760080) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1531963) (lf 1008922871206674472) (lf 1531963) (lf 1531963)) (node (lf 1826971) (lf 9002749779680795328532) (lf 1826971) (lf 1826971)) (lf 3391763)) (node (node (lf 31337759285257) (lf 918813497142902800) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729796874309) (lf 927853681746493516) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 8560118002699601379364) (lf 7315693605) (lf 7315693605)) (lf 3539279)) (node (node (lf 1324114368157466630) (lf 8265060162915189489688) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707854109071898083468) (lf 140752455139384) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 882808892869345328) (lf 8523735143) (lf 8523735143)) (lf 107212047613968)))) (node (node (node (node (lf 1335429) (lf 810731499300347928) (lf 1335429) (lf 1335429)) (node (lf 57728186064937) (lf 1008893184392282140) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535523155985) (lf 7674476113383164837896) (lf 44535523155985) (lf 44535523155985)) (node (lf 7047094321) (lf 9003074054247129382960) (lf 7047094321) (lf 7047094321))) (node (node (lf 10403045515) (lf 954862082686738484) (lf 10403045515) (lf 10403045515)) (node (lf 11363716797751741530132) (lf 8264979101420431556638) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023641) (lf 792710504392294412) (lf 2023641) (lf 2023641)) (lf 14020088513050675347548)) (node (node (lf 12013707411) (lf 79173158928400) (lf 12013707411) (lf 12013707411)) (node (lf 174830805049402) (lf 8265060178308352278580) (lf 174830805049402) (lf 174830805049402)) (node (lf 15101305037) (lf 8707691946493453205524) (lf 15101305037) (lf 15101305037)) (lf 3522847)) (node (node (lf 1279038238836817932) (lf 1008889885857382424) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8560226109437932765320) (lf 116011094343692) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 8707655927592038826022) (lf 15638257831) (lf 15638257831)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 1144021517937393688) (lf 2483134469) (lf 2483134469)) (node (lf 3288637453) (lf 954862082686615580) (lf 3288637453) (lf 3288637453)) (node (lf 6510223377) (lf 7674611221371986198536) (lf 6510223377) (lf 6510223377)) (node (lf 64329148440629) (lf 936852088934760504) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 918813498284261508) (lf 107214866972730) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025301) (lf 1008893186271871006) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288969) (lf 140750105968652) (lf 6510288969) (lf 6510288969)) (lf 1153061708850118878)) (node (node (lf 46732801187861) (lf 954842291477217296) (lf 46732801187861) (lf 46732801187861)) (node (lf 1663171) (lf 9371846811632964010042) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 1153052356423565332) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506485)) (node (node (lf 1302673) (lf 918817891967893528) (lf 1302673) (lf 1302673)) (node (lf 42336231399437) (lf 116011094540324) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638233288) (lf 8707691958588081111082) (lf 15638233288) (lf 15638233288)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 123151745310748) (lf 1006706695) (lf 1006706695)) (node (lf 130853696258190) (lf 954875276826345500) (lf 130853696258190) (lf 130853696258190)) (node (lf 1008921229187940496) (lf 1153029265873731592) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 134705476960436) (lf 17181409342) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 13892706439) (lf 1008919579315667022) (lf 13892706439) (lf 13892706439)) (node (lf 135252279607446) (lf 1144016568389681192) (lf 135252279607446) (lf 135252279607446)) (node (lf 680011) (lf 1098981672701820942) (lf 680011) (lf 680011)) (lf 3211529)) (node (node (lf 2080579607) (lf 8264979093723850162192) (lf 2080579607) (lf 2080579607)) (node (lf 8412670172895966150788) (lf 918844283468480584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 846773497975144484) (lf 1990891) (lf 1990891)) (lf 3408201)) (node (node (lf 88255274414891845003001860) (lf 7600896311467144855576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960662733) (lf 122608164405296) (lf 130306960662733) (lf 130306960662733)) (node (lf 1024109) (lf 1153055656434892842) (lf 1024109) (lf 1024109)) (lf 3539325))) (node (node (node (lf 110511187370119) (lf 102265520603176) (lf 110511187370119) (lf 110511187370119)) (node (lf 102816485367955) (lf 900806791724859422) (lf 102816485367955) (lf 102816485367955)) (node (lf 8117540287063797563540) (lf 6567779557548658819084) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872483031964266987576) (lf 1153052359644790852) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 9731956877) (lf 7379382255796850196496) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648939) (lf 1144037459110920232) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056395) (lf 8707628896098669903892) (lf 2056395) (lf 2056395)) (lf 3408153)) (node (node (lf 10330573028832560988168) (lf 927820696397660176) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 99135754527527676485877828) (lf 1008918475039309900) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 103365099372580) (lf 16443580645) (lf 16443580645)) (lf 3473749)) (node (node (lf 31338833174565) (lf 8265069170114444247064) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465414) (lf 129756533588076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 1071960077219250224) (lf 69826438291535) (lf 69826438291535)) (lf 878300893047848976)))) (node (node (node (node (lf 1335431) (lf 837759151089598488) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 102258474024988) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 7674512142180183867400) (lf 6510223439) (lf 6510223439)) (node (lf 1657385142991847472) (lf 8707691962986127622194) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7453250302387237781643) (lf 107214464319540) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025331) (lf 900806795214782494) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728663) (lf 846774595876175884) (lf 1728663) (lf 1728663)) (lf 14020088513050675347548)) (node (node (lf 15944596496403) (lf 6862900443329807499280) (lf 15944596496403) (lf 15944596496403)) (node (lf 1548465) (lf 8265069185507607035956) (lf 1548465) (lf 1548465)) (node (lf 778319) (lf 936852086518841364) (lf 778319) (lf 778319)) (lf 3211559)) (node (node (lf 10478164980977407000588) (lf 6641539518842936737816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663051) (lf 140751649472524) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 140750106181670) (lf 15503777959) (lf 15503777959)) (lf 3228003))) (node (node (node (lf 4630814725) (lf 98966985670684) (lf 4630814725) (lf 4630814725)) (node (lf 11879669927) (lf 900822184887795740) (lf 11879669927) (lf 11879669927)) (node (lf 123709085573321) (lf 8560081958509419560968) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852564565) (lf 1098981675520393272) (lf 7852564565) (lf 7852564565))) (node (node (lf 1171471) (lf 918844288233209928) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 900818886352863272) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973286937) (lf 8707800028486463782924) (lf 5973286937) (lf 5973286937)) (lf 3162371)) (node (node (lf 117110136283283) (lf 6862999522521609830416) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926681079912863791333380) (lf 9371864826031473524794) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821457) (lf 8560036937906308562980) (lf 17248821457) (lf 17248821457)) (lf 3211583)) (node (node (lf 1843345) (lf 83571205537816) (lf 1843345) (lf 1843345)) (node (lf 100344827939109294114947140) (lf 1071972720797663268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 1044938479052324906) (lf 16040960235) (lf 16040960235)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 139651063988252) (lf 13355786375) (lf 13355786375)) (node (lf 3288670225) (lf 954876376337989660) (lf 3288670225) (lf 3288670225)) (node (lf 1728707) (lf 9002947931467330224136) (lf 1728707) (lf 1728707)) (node (lf 974951) (lf 1062963873886077008) (lf 974951) (lf 974951))) (node (node (lf 9346855575561) (lf 1008922875703066708) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639465) (lf 109959484866600) (lf 3825639465) (lf 3825639465)) (node (lf 1007643) (lf 1153051256509267982) (lf 1007643) (lf 1007643)) (lf 3195149)) (node (node (lf 1253527) (lf 7600959357463881646096) (lf 1253527) (lf 1253527)) (node (lf 6912860231) (lf 9371873840927309676616) (lf 6912860231) (lf 6912860231)) (node (lf 1990819) (lf 9002803831672416895012) (lf 1990819) (lf 1990819)) (lf 3244363)) (node (node (lf 125355399856260) (lf 9371783742546483036184) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793800333) (lf 116011094655026) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906717924) (lf 1153019372953288752) (lf 15906717924) (lf 15906717924)) (lf 3441023))) (node (node (node (lf 7379382255801213173892) (lf 123156241842216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8929061900174174208146) (lf 1144001175226744862) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729171) (lf 8707601870102859120652) (lf 729171) (lf 729171)) (node (lf 8523849851) (lf 1153049061915164752) (lf 8523849851) (lf 8523849851))) (node (node (lf 97316510998665) (lf 8264825971336519286800) (lf 97316510998665) (lf 97316510998665)) (node (lf 138001394393259) (lf 7600896326860307644468) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 846773496901402644) (lf 1810525) (lf 1810525)) (lf 3522841)) (node (node (lf 14563877013) (lf 9371900831738748370960) (lf 14563877013) (lf 14563877013)) (node (lf 99135754527527676485861384) (lf 954876379022393422) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 1062952877159186468) (lf 15906676933) (lf 15906676933)) (lf 3424599)) (node (node (lf 26940786663433) (lf 954846692208443416) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405666967751) (lf 17181409363) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 8560172052492199690288) (lf 17114718439) (lf 17114718439)) (lf 878304191582781456)))) (node (node (node (node (lf 1597579) (lf 927848735823216664) (lf 1597579) (lf 1597579)) (node (lf 15772115115) (lf 116553870016540) (lf 15772115115) (lf 15772115115)) (node (lf 5436448841) (lf 846766899026231304) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 1062952878098710578) (lf 16577896691) (lf 16577896691))) (node (node (lf 42333143965709) (lf 900827140340645946) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517816152213) (lf 918821193724297246) (lf 99517816152213) (lf 99517816152213)) (node (lf 1630359) (lf 8560117989505461846028) (lf 1630359) (lf 1630359)) (lf 14093884496544902398014)) (node (node (lf 46732801122323) (lf 7822131135164449013776) (lf 46732801122323) (lf 46732801122323)) (node (lf 17248493745) (lf 954862085371232308) (lf 17248493745) (lf 17248493745)) (node (lf 1827023) (lf 9002893894868871446548) (lf 1827023) (lf 1827023)) (lf 3424553)) (node (node (lf 10551960965571011592206) (lf 7600770210677578252312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99740291179273090748661770) (lf 116011094360078) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 860233) (lf 792726997066711082) (lf 860233) (lf 860233)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 109964249595932) (lf 13221568645) (lf 13221568645)) (node (lf 16040468647) (lf 1008908577555300380) (lf 16040468647) (lf 16040468647)) (node (lf 114912724066449) (lf 7674674271766769500168) (lf 114912724066449) (lf 114912724066449)) (node (lf 112434676543674628493180980) (lf 8707800052675719594040) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9961593089371192508422) (lf 109964250021960) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002839869819446395028) (lf 1008905279020367912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368537) (lf 1153051256375050252) (lf 14564368537) (lf 14564368537)) (lf 3252619)) (node (node (lf 117110136283269) (lf 7822230214356251344912) (lf 117110136283269) (lf 117110136283269)) (node (lf 125907840344261) (lf 8265096210403906191418) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 6789167521225479897124) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 352291) (lf 7527082313574408159256) (lf 352291) (lf 352291)) (node (lf 100344827939109294114897932) (lf 950360687585460262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 140748897370154) (lf 16846282987) (lf 16846282987)) (lf 3187075))) (node (node (node (lf 1122313) (lf 878304192522305566) (lf 1122313) (lf 1122313)) (node (lf 1450129) (lf 1008922871206674460) (lf 1450129) (lf 1450129)) (node (lf 64327135043605) (lf 1153055654153191432) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089207) (lf 140753059151976) (lf 2089207) (lf 2089207))) (node (node (lf 26939175837705) (lf 123156242071648) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515701) (lf 112158508154920) (lf 1515701) (lf 1515701)) (node (lf 1810635) (lf 6493992585651732906004) (lf 1810635) (lf 1810635)) (lf 3375377)) (node (node (lf 1237127) (lf 9371846788543219826704) (lf 1237127) (lf 1237127)) (node (lf 13893165191) (lf 9371954905720602493000) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 8707664933691781955620) (lf 7315726437) (lf 7315726437)) (lf 3359055)) (node (node (lf 1324080283297005574) (lf 900803496679899160) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8117504253868195217548) (lf 1044951124375568440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906668748) (lf 8560118009296671146032) (lf 15906668748) (lf 15906668748)) (lf 123158389325859))) (node (node (node (lf 1006739467) (lf 837768490630152227) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 7600869293167915466782) (lf 64325255864371) (lf 64325255864371)) (node (lf 680007) (lf 6789167508031340363788) (lf 680007) (lf 680007)) (node (lf 8255332411) (lf 1153052360450097232) (lf 8255332411) (lf 8255332411))) (node (node (lf 14026940553) (lf 79167521783824) (lf 14026940553) (lf 14026940553)) (node (lf 1126003273486450858) (lf 9371783757939645825076) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6510321693) (lf 1153018271562596372) (lf 6510321693) (lf 6510321693)) (lf 3473693)) (node (node (lf 3959660571) (lf 711652306021744664) (lf 3959660571) (lf 3959660571)) (node (lf 114912455614601) (lf 9371954912317672259668) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 1153029267752779812) (lf 15369543845) (lf 15369543845)) (lf 3391835)) (node (node (lf 57727112241161) (lf 1143997876692549656) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 140751649931332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449976913) (lf 8707800048277673082928) (lf 7449976913) (lf 7449976913)) (lf 927831143100301328))))) (node (node (node (node (node (lf 1106053) (lf 89620398440472) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 918821190502694940) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523156041) (lf 140753326932051) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315726417) (lf 9003056039848619868208) (lf 7315726417) (lf 7315726417))) (node (node (lf 10403029131) (lf 927848737702264884) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864357) (lf 7379535385880762466334) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777875) (lf 6567833600744187363340) (lf 1777875) (lf 1777875)) (node (lf 16846315707) (lf 1153052362329145452) (lf 16846315707) (lf 16846315707))) (node (node (lf 82814444134824463330082835) (lf 927820693310242832) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685099188) (lf 900818889842688052) (lf 12685099188) (lf 12685099188)) (node (lf 6241755165) (lf 1153019371074240532) (lf 6241755165) (lf 6241755165)) (lf 3440927)) (node (node (lf 12550627475) (lf 918817891967795224) (lf 12550627475) (lf 12550627475)) (node (lf 128107132035209) (lf 1062965519663857672) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 1153055656032239652) (lf 16040927463) (lf 16040927463)) (lf 3440993))) (node (node (node (lf 872488965) (lf 89620399226904) (lf 872488965) (lf 872488965)) (node (lf 2885984269) (lf 900818886352863260) (lf 2885984269) (lf 2885984269)) (node (lf 6510223433) (lf 7674593206973476683784) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 1153055656971763762) (lf 2007157) (lf 2007157))) (node (node (lf 112709673787525) (lf 954870335869190202) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702859493557) (lf 8265096195010743402526) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973385289) (lf 1044938477039058956) (lf 5973385289) (lf 5973385289)) (lf 140204578889967)) (node (node (lf 46732801155093) (lf 837748699420753936) (lf 46732801155093) (lf 46732801155093)) (node (lf 565315) (lf 7600959380553625829434) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1153049057888632852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309875)) (node (node (lf 10671546511) (lf 810731499300388888) (lf 10671546511) (lf 10671546511)) (node (lf 8634004080183119200394) (lf 140751649538068) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638249700) (lf 846774597889441834) (lf 15638249700) (lf 15638249700)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 116561319460892) (lf 13221666949) (lf 13221666949)) (node (lf 16040386703) (lf 1008916274136809500) (lf 16040386703) (lf 16040386703)) (node (lf 941365585509941392) (lf 1098981672299167752) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 134706416484532) (lf 1153055657374416952) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 13892722831) (lf 112163273277516) (lf 13892722831) (lf 13892722831)) (node (lf 135252279705766) (lf 954865381221548072) (lf 135252279705766) (lf 135252279705766)) (node (lf 761931) (lf 7674674275065304383502) (lf 761931) (lf 761931)) (lf 3514795)) (node (node (lf 954862087049461892) (lf 7527109330774125920272) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111747289221) (lf 1144016568390221882) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 1153014974101405732) (lf 1990887) (lf 1990887)) (lf 3260741)) (node (node (lf 1466531) (lf 9371756720948718764056) (lf 1466531) (lf 1466531)) (node (lf 130305886871693) (lf 140752455024682) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 9003074050948594499626) (lf 1941613) (lf 1941613)) (lf 3441021))) (node (node (node (lf 40134926082057) (lf 89620801880094) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550840499) (lf 139646433460252) (lf 12550840499) (lf 12550840499)) (node (lf 134704738771093) (lf 1153002877862707212) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693418338862825560) (lf 140753864458356) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10035389090457605750792) (lf 5829855753602429288464) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638576115755) (lf 116556554731560) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 1153011674492731412) (lf 1728715) (lf 1728715)) (lf 3277077)) (node (node (lf 10330428896601853558792) (lf 9371864802941729341456) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 44535120437257) (lf 8265096220299510841420) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 8707691955289546227748) (lf 7852564549) (lf 7852564549)) (lf 3375445)) (node (node (lf 1368199) (lf 918817895189413912) (lf 1368199) (lf 1368199)) (node (lf 1695823) (lf 116011631607876) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 936852088397889584) (lf 7449927759) (lf 7449927759)) (lf 734173610343907344)))) (node (node (node (node (lf 1597573) (lf 810737553325326360) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 86869740339228) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412361) (lf 1152998479547695112) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657385143260479568) (lf 1153051258790969392) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11476787339) (lf 954870335466537012) (lf 11476787339) (lf 11476787339)) (node (lf 11363716797751741415444) (lf 837756400431480862) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777815) (lf 7674638245168773726220) (lf 1777815) (lf 1777815)) (lf 1711436586065756268)) (node (node (lf 12013756563) (lf 1143993478645252112) (lf 12013756563) (lf 12013756563)) (node (lf 12685090993) (lf 918833288352202804) (lf 12685090993) (lf 12685090993)) (node (lf 14832804045) (lf 9002839851673342902292) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 10478164980977407000588) (lf 83571205439512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8560262138234951729288) (lf 122608164110348) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 8560118003799113007142) (lf 16040911047) (lf 16040911047)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 107212987154460) (lf 4630618117) (lf 4630618117)) (node (lf 7315267621) (lf 1008905279020367900) (lf 7315267621) (lf 7315267621)) (node (lf 114912858317001) (lf 6789194527430081380360) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389566565) (lf 1044938479991849016) (lf 8389566565) (lf 8389566565))) (node (node (lf 112159850864778) (lf 1144016568389681187) (lf 112159850864778) (lf 112159850864778)) (node (lf 103915996881045) (lf 9371954882630858309662) (lf 103915996881045) (lf 103915996881045)) (node (lf 794713) (lf 1062926485121646604) (lf 794713) (lf 794713)) (lf 1148555360443678942)) (node (node (lf 83418980840614172431630340) (lf 1008885487810969616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1613893) (lf 7822338323837052616762) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 1153055654958497812) (lf 15101305041) (lf 15101305041)) (lf 3522869)) (node (node (lf 1843359) (lf 927825091356852248) (lf 1843359) (lf 1843359)) (node (lf 59928820162629) (lf 122608164306980) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1153022671085568042) (lf 7449976939) (lf 7449976939)) (lf 3375481))) (node (node (node (lf 2617319431) (lf 123158389325852) (lf 2617319431) (lf 2617319431)) (node (lf 130853696225422) (lf 1008918473160097820) (lf 130853696225422) (lf 130853696225422)) (node (lf 696403) (lf 8560226073697495678984) (lf 696403) (lf 696403)) (node (lf 2023543) (lf 1062957276816310340) (lf 2023543) (lf 2023543))) (node (node (lf 13892837519) (lf 113260637421646) (lf 13892837519) (lf 13892837519)) (node (lf 135251876954262) (lf 927851479636181032) (lf 135251876954262) (lf 135251876954262)) (node (lf 679963) (lf 140750105985038) (lf 679963) (lf 679963)) (lf 3293449)) (node (node (lf 1677910023) (lf 837748703850086416) (lf 1677910023) (lf 1677910023)) (node (lf 1630279) (lf 7822347338732888768584) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 792723698531827748) (lf 1925315) (lf 1925315)) (lf 3424585)) (node (node (lf 125906229436549) (lf 7822257240352062128152) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510062301325) (lf 140751649767472) (lf 121510062301325) (lf 121510062301325)) (node (lf 893005) (lf 6789203556619568693296) (lf 893005) (lf 893005)) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 107214866432040) (lf 110511187370117) (lf 110511187370117)) (node (lf 133603213615283) (lf 954849988058611742) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002018649834406036) (lf 846766899294666764) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338057388088) (lf 8707908152260916215888) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 97316511015053) (lf 7526956208386795044880) (lf 97316511015053) (lf 97316511015053)) (node (lf 103916399648923) (lf 139646433460264) (lf 103916399648923) (lf 103916399648923)) (node (lf 1663131) (lf 1153014973027663892) (lf 1663131) (lf 1663131)) (lf 3424537)) (node (node (lf 10330573028832560971784) (lf 9371873810140984098832) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 99135164195684672269221896) (lf 9371954907919625748556) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 882808892064038948) (lf 15638241477) (lf 15638241477)) (lf 3490133)) (node (node (lf 22542605918217) (lf 927825094444171288) (lf 22542605918217) (lf 22542605918217)) (node (lf 100948774286038799349235726) (lf 129757338894444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718443) (lf 1098981674983522352) (lf 17114718443) (lf 17114718443)) (lf 837748699420712976)))) (node (node (node (node (lf 1597575) (lf 878304192119652376) (lf 1597575) (lf 1597575)) (node (lf 3959775243) (lf 109955994943516) (lf 3959775243) (lf 3959775243)) (node (lf 53331750412305) (lf 9002677715489687502856) (lf 53331750412305) (lf 53331750412305)) (node (lf 1657384043480219696) (lf 9002839868166017318962) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1155085) (lf 1144021519816441908) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 9371846796239801221150) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023647) (lf 8707664920497642422284) (lf 2023647) (lf 2023647)) (lf 1711436585663037532)) (node (node (lf 46730922074131) (lf 7379409277394614468624) (lf 46730922074131) (lf 46730922074131)) (node (lf 17248526513) (lf 927840487606960180) (lf 17248526513) (lf 17248526513)) (node (lf 1040479) (lf 1062952876085444628) (lf 1040479) (lf 1040479)) (lf 3227943)) (node (node (lf 1279072873654419468) (lf 6862900447727854010392) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 5302231115) (lf 140752454778892) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 6567833617236861780010) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260771))) (node (node (node (lf 9463472261) (lf 107214463729692) (lf 9463472261) (lf 9463472261)) (node (lf 11879669903) (lf 918836583665713180) (lf 11879669903) (lf 11879669903)) (node (lf 114912858284177) (lf 1153018270757289992) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852564533) (lf 140750106329144) (lf 7852564533) (lf 7852564533))) (node (node (lf 43432789811215) (lf 927851487487967304) (lf 43432789811215) (lf 43432789811215)) (node (lf 6936804533563976614036) (lf 918833285130780712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 729113) (lf 8781587004781436207116) (lf 729113) (lf 729113)) (lf 3187075)) (node (node (lf 99516071190661) (lf 7379508356586416799760) (lf 99516071190661) (lf 99516071190661)) (node (lf 97926681115941660810297348) (lf 7822347331036307374138) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191888) (lf 1153012775078117412) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244351)) (node (node (lf 123155906756752) (lf 1143997876691861528) (lf 123155906756752) (lf 123155906756752)) (node (lf 100344237589254090412032012) (lf 1098994318561935396) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 1062952877561839658) (lf 16846266603) (lf 16846266603)) (lf 3473785))) (node (node (node (lf 10134610055) (lf 107212987236382) (lf 10134610055) (lf 10134610055)) (node (lf 401449) (lf 1008919572671741980) (lf 401449) (lf 401449)) (node (lf 1990867) (lf 1153035862943596552) (lf 1990867) (lf 1990867)) (node (lf 17114783987) (lf 140751448539216) (lf 17114783987) (lf 17114783987))) (node (node (lf 44531361898509) (lf 1008922877850550356) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825639449) (lf 1144024264971190312) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608356753915930) (lf 9003083042754686468110) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244301)) (node (node (lf 10671546515) (lf 7822320286348798918672) (lf 10671546515) (lf 10671546515)) (node (lf 13893181639) (lf 8265096218100487585864) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 1153018272636338212) (lf 1597603) (lf 1597603)) (lf 3391821)) (node (node (lf 1026919682161262724) (lf 7600959361861928157208) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 1062965522482430002) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833233612) (lf 846777896827027504) (lf 130307833233612) (lf 130307833233612)) (lf 3473791))) (node (node (node (lf 900799099506311300) (lf 123158389325864) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482805) (lf 6862999530218191224862) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 9002749775282748817420) (lf 729159) (lf 729159)) (node (lf 8389615675) (lf 8781713142954398154832) (lf 8389615675) (lf 8389615675))) (node (node (lf 14026940557) (lf 684626316519211024) (lf 14026940557) (lf 14026940557)) (node (lf 102816351084699) (lf 7822257255745224917044) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 8560081965106489327636) (lf 6510321749) (lf 6510321749)) (lf 3375389)) (node (node (lf 7969822186296669536392) (lf 1008885489690476560) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 128106595147973) (lf 1008919574550937678) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 1098981674178215972) (lf 15906676901) (lf 15906676901)) (lf 3490135)) (node (node (lf 57727649128487) (lf 9371900836136794882072) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405666967695) (lf 17181597884) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718415) (lf 8707746005082144538672) (lf 17114718415) (lf 17114718415)) (lf 900809545336029200)))) (node (node (node (node (lf 1335443) (lf 954870333587488792) (lf 1335443) (lf 1335443)) (node (lf 1053944578863022218) (lf 123151745089564) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388905489) (lf 7674584199774221926408) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846332147) (lf 1098981675117740082) (lf 16846332147) (lf 16846332147))) (node (node (lf 5167521805) (lf 918841538850160698) (lf 5167521805) (lf 5167521805)) (node (lf 134702322573477) (lf 7822347315643144585246) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023575) (lf 8707691942095406694412) (lf 2023575) (lf 2023575)) (lf 14093884496544365527102)) (node (node (lf 15944596496389) (lf 8264852992934283558928) (lf 15944596496389) (lf 15944596496389)) (node (lf 2105529) (lf 9371900851529957670964) (lf 2105529) (lf 2105529)) (node (lf 2089183) (lf 8560226080294565445652) (lf 2089183) (lf 2089183)) (lf 3195179)) (node (node (lf 10551960982613777399830) (lf 7822131139562495524888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893214411) (lf 950349691261059092) (lf 13893214411) (lf 13893214411)) (node (lf 860201) (lf 7231916403891613597738) (lf 860201) (lf 860201)) (lf 3375473))) (node (node (node (lf 10000375941) (lf 112163272884252) (lf 10000375941) (lf 10000375941)) (node (lf 16040468623) (lf 102262903357468) (lf 16040468623) (lf 16040468623)) (node (lf 123709085556881) (lf 8560117987306438590472) (lf 123709085556881) (lf 123709085556881)) (node (lf 134706483601589) (lf 9002947957855609290808) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9731956875) (lf 1144024269602144328) (lf 9731956875) (lf 9731956875)) (node (lf 9002857884217955877012) (lf 98964368425000) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 1153052355886694412) (lf 15101272265) (lf 15101272265)) (lf 3293443)) (node (node (lf 810731505810817156) (lf 8264952072126085890064) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 112713432342661) (lf 954865383906115642) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 846770199440212004) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 417827) (lf 7600869289869380583448) (lf 417827) (lf 417827)) (node (lf 130306155323595) (lf 116011094556710) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 8707746001783609655338) (lf 16040943819) (lf 16040943819)) (lf 3219847))) (node (node (node (lf 40134925950983) (lf 900827138461597726) (lf 40134925950983) (lf 40134925950983)) (node (lf 1466419) (lf 116556554731548) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 6272559594774731063308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023655) (lf 1071986466303623276) (lf 2023655) (lf 2023655))) (node (node (lf 44531361882121) (lf 123158389555296) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622745) (lf 954876376337989672) (lf 12416622745) (lf 12416622745)) (node (lf 2056413) (lf 6567779561946705330196) (lf 2056413) (lf 2056413)) (lf 3408145)) (node (node (lf 1253401) (lf 7600977371862391160848) (lf 1253401) (lf 1253401)) (node (lf 8486430125394151096454) (lf 1144024264971616328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 9002812838871671652388) (lf 7047258181) (lf 7047258181)) (lf 3440975)) (node (node (lf 1324114368224616482) (lf 9371846792941266337816) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8707800064226900869260) (lf 1062965522885083192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 8707691961886615994416) (lf 1957999) (lf 1957999)) (lf 734170311808974864))) (node (node (node (lf 2885787659) (lf 837768497676632116) (lf 2885787659) (lf 2885787659)) (node (lf 29140480991253) (lf 7822230222052832739358) (lf 29140480991253) (lf 29140480991253)) (node (lf 974919) (lf 846770197829599244) (lf 974919) (lf 974919)) (node (lf 8255266875) (lf 1153055658985029712) (lf 8255266875) (lf 8255266875))) (node (node (lf 14027202705) (lf 810727101253779472) (lf 14027202705) (lf 14027202705)) (node (lf 1126003273486450842) (lf 7527172400960118521908) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6241820749) (lf 6789203541226405904404) (lf 6241820749) (lf 6241820749)) (lf 3490077)) (node (node (lf 3959676955) (lf 83565568294936) (lf 3959676955) (lf 3959676955)) (node (lf 128107132035269) (lf 1144030862041382996) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041038983332) (lf 1153035864822644772) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490139)) (node (node (lf 31339370061861) (lf 86864103194652) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125297806) (lf 1062977069569114216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449976881) (lf 8781587024572645507120) (lf 7449976881) (lf 7449976881)) (lf 1008913528579162128))))) (node (node (node (node (node (lf 1138821) (lf 107212584484888) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 927828389891653660) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412365) (lf 140753864646772) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315726385) (lf 1153049059767681072) (lf 7315726385) (lf 7315726385))) (node (node (lf 11476770955) (lf 954862082686615587) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 7527109338470707314718) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827033) (lf 6789194529629104635916) (lf 1827033) (lf 1827033)) (node (lf 16846250171) (lf 1153055660864077932) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 954842291477118992) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705567) (lf 9371846808334429126708) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369885) (lf 846777894947979284) (lf 8389369885) (lf 8389369885)) (lf 3473695)) (node (node (lf 12550627467) (lf 927825091356753944) (lf 12550627467) (lf 12550627467)) (node (lf 8560262142083443769540) (lf 950340894631034892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 6789194543922755797030) (lf 16577798375) (lf 16577798375)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 83571205759000) (lf 2483101701) (lf 2483101701)) (node (lf 7315218469) (lf 918833285130780700) (lf 7315218469) (lf 7315218469)) (node (lf 53331750363153) (lf 8560036922513145774088) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566579) (lf 103366441549880) (lf 8389566579) (lf 8389566579))) (node (node (lf 79174300680324) (lf 1008908582051905594) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973625493) (lf 954849990743326750) (lf 101716973625493) (lf 101716973625493)) (node (lf 729173) (lf 1062952875548573708) (lf 729173) (lf 729173)) (lf 1153061709118619870)) (node (node (lf 29139004465157) (lf 900799095143464976) (lf 29139004465157) (lf 29139004465157)) (node (lf 1614019) (lf 8265042167208377647162) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 9003074038853966594068) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391797)) (node (node (lf 999886538786652302) (lf 837753097467265048) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1679437) (lf 950350791846445092) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 8707664936990316838954) (lf 128108541542600) (lf 128108541542600)) (lf 3506545))) (node (node (node (lf 13221798021) (lf 123151745048604) (lf 13221798021) (lf 13221798021)) (node (lf 96768433111182) (lf 109959484866588) (lf 96768433111182) (lf 96768433111182)) (node (lf 1008921229322190992) (lf 140750105935880) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1103514964915290292) (lf 129754989428798) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671480971) (lf 1144026468625399884) (lf 10671480971) (lf 10671480971)) (node (lf 135252279705750) (lf 1008908577555300392) (lf 135252279705750) (lf 135252279705750)) (node (lf 1007709) (lf 9002839848374808018958) (lf 1007709) (lf 1007709)) (lf 3547567)) (node (node (lf 954862087250813060) (lf 7600896307069098344464) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8412634141899923931268) (lf 7600977402648716738632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 6567833613938326896676) (lf 1892547) (lf 1892547)) (lf 3293509)) (node (node (lf 1351717) (lf 7379535382582227583000) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 950360688256548912) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501035) (lf 1153051258388316202) (lf 8389501035) (lf 8389501035)) (lf 3473789))) (node (node (node (lf 79791760605864921497911300) (lf 107212987924510) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12148170899) (lf 810734797835272222) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 6272631652368769122316) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693418338862825528) (lf 140753326932030) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10035389090457605734408) (lf 6641512492847125954576) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11585104751532957909018) (lf 1144030862041055272) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056403) (lf 6494019607249497178132) (lf 2056403) (lf 2056403)) (lf 3293461)) (node (node (lf 10330573011789929414664) (lf 7822347307946563190800) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729259970569) (lf 954875279510765644) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 9002839860469435924516) (lf 6778560549) (lf 6778560549)) (lf 3391829)) (node (node (lf 1892519) (lf 9371864807339775852568) (lf 1892519) (lf 1892519)) (node (lf 61028331806795) (lf 127557510332520) (lf 61028331806795) (lf 61028331806795)) (node (lf 8523735119) (lf 1044938479454978096) (lf 8523735119) (lf 8523735119)) (lf 878288798419763216)))) (node (node (node (node (lf 1138823) (lf 810731500307120152) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 1144001175226662940) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465225) (lf 7674485120582419595272) (lf 5436465225) (lf 5436465225)) (node (lf 1657385143260479536) (lf 1153055656837546032) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 11476885643) (lf 1008913530995081268) (lf 11476885643) (lf 11476885643)) (node (lf 103916265447603) (lf 9371783745845017919518) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728711) (lf 8707655913298387664908) (lf 1728711) (lf 1728711)) (lf 1711436586065756252)) (node (node (lf 7748434236364146507923) (lf 711647908646338576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548473) (lf 9371864822732938641460) (lf 1548473) (lf 1548473)) (node (lf 123160135106764) (lf 1153022669609173012) (lf 123160135106764) (lf 123160135106764)) (lf 3326245)) (node (node (lf 1279072873654468628) (lf 1143997876691763224) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8560262142083443769480) (lf 950367282910494732) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 1153022670817132582) (lf 16040911015) (lf 16040911015)) (lf 3162467))) (node (node (node (lf 2483200005) (lf 13086556188) (lf 2483200005) (lf 2483200005)) (node (lf 7315267597) (lf 98964368424988) (lf 7315267597) (lf 7315267597)) (node (lf 123709085573325) (lf 846773496096096264) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389566549) (lf 1062952878501363768) (lf 8389566549) (lf 8389566549))) (node (node (lf 112159649513604) (lf 1144016568389754938) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702859460773) (lf 1144001175227432990) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288921) (lf 140746884104204) (lf 6510288921) (lf 6510288921)) (lf 17249067233)) (node (node (lf 99516071190675) (lf 79173159026704) (lf 99516071190675) (lf 99516071190675)) (node (lf 46734412161093) (lf 8265060181606887161914) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821469) (lf 6494001601647080685604) (lf 17248821469) (lf 17248821469)) (lf 3277113)) (node (node (lf 1253521) (lf 954846689523728408) (lf 1253521) (lf 1253521)) (node (lf 44535388872717) (lf 1044951123033391140) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 882808892466692138) (lf 7315742763) (lf 7315742763)) (lf 3408249))) (node (node (node (lf 2617368583) (lf 10939760668) (lf 2617368583) (lf 2617368583)) (node (lf 130853293572238) (lf 112158508154908) (lf 130853293572238) (lf 130853293572238)) (node (lf 679955) (lf 8707800026287440527368) (lf 679955) (lf 679955)) (node (lf 974963) (lf 140750643232836) (lf 974963) (lf 974963))) (node (node (lf 7600770206283894702214) (lf 113262784905294) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1515577) (lf 954873077803057192) (lf 1515577) (lf 1515577)) (node (lf 1007691) (lf 8707800029585975410702) (lf 1007691) (lf 1007691)) (lf 3326217)) (node (node (lf 10268893331) (lf 9371783738148436525072) (lf 10268893331) (lf 10268893331)) (node (lf 5302198343) (lf 8265069196502723313736) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 8560081973902582349860) (lf 1925283) (lf 1925283)) (lf 3457353)) (node (node (lf 98967120789636) (lf 8264979098121896673304) (lf 98967120789636) (lf 98967120789636)) (node (lf 130306155323533) (lf 140752455073840) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 846774598292095024) (lf 8389501005) (lf 8389501005)) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 112163272884264) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550824083) (lf 1008893184392364062) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 738667308863750156) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693417238545760312) (lf 8781695128555888640080) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 114908697059469) (lf 7600743184681767469072) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001394393267) (lf 7379535397975390371892) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056347) (lf 6567833605142233874452) (lf 2056347) (lf 2056347)) (lf 3473689)) (node (node (lf 10268876937) (lf 8265096187314162008080) (lf 10268876937) (lf 10268876937)) (node (lf 99135754527523827993837576) (lf 1144026463994871884) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241445) (lf 936852087592583204) (lf 15638241445) (lf 15638241445)) (lf 3539285)) (node (node (lf 57727112241189) (lf 9371873814539030609944) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 130856045215854) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 140750106263600) (lf 16040943823) (lf 16040943823)) (lf 837759150552727568)))) (node (node (node (node (lf 1204363) (lf 900827138058944536) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 112155286634524) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465169) (lf 1153002877594271752) (lf 5436465169) (lf 5436465169)) (node (lf 1990771) (lf 1153022671622438962) (lf 1990771) (lf 1990771))) (node (node (lf 42333143932939) (lf 900822184887795747) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915996995733) (lf 7822338308443889827870) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826967) (lf 1153019370537369612) (lf 1826967) (lf 1826967)) (lf 2089087)) (node (node (lf 29139004465171) (lf 7526983229984559317008) (lf 29139004465171) (lf 29139004465171)) (node (lf 2105533) (lf 9371873829932193398836) (lf 2105533) (lf 2105533)) (node (lf 778271) (lf 1098981673104474132) (lf 778271) (lf 778271)) (lf 3260711)) (node (node (lf 1302559) (lf 7379409281792660979736) (lf 1302559) (lf 1302559)) (node (lf 7181295691) (lf 950349690858405902) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 6789194546121779052586) (lf 1908841) (lf 1908841)) (lf 3309923))) (node (node (node (lf 10000343173) (lf 107214866432028) (lf 10000343173) (lf 10000343173)) (node (lf 16040468651) (lf 927843783054671900) (lf 16040468651) (lf 16040468651)) (node (lf 123709085573265) (lf 7674647250169005228040) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852433461) (lf 8560172056890246201400) (lf 7852433461) (lf 7852433461))) (node (node (lf 43432789794827) (lf 954873085252239432) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857885867424759972) (lf 927840484519739432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272277) (lf 1153035863212032012) (lf 15101272277) (lf 15101272277)) (lf 3195139)) (node (node (lf 117108257235077) (lf 7527082309176361648144) (lf 117108257235077) (lf 117108257235077)) (node (lf 97926681115943859833552900) (lf 8265069188806141919290) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 6494019616045590200356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277119)) (node (node (lf 303139) (lf 6862999526919656341528) (lf 303139) (lf 303139)) (node (lf 100344827939109294114947084) (lf 140751649669156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1098981674580869162) (lf 15906726091) (lf 15906726091)) (lf 3506553))) (node (node (node (lf 13355835527) (lf 878300893987373086) (lf 13355835527) (lf 13355835527)) (node (lf 401425) (lf 113258019799068) (lf 401425) (lf 401425)) (node (lf 1728659) (lf 1153049057083326472) (lf 1728659) (lf 1728659)) (node (lf 2023667) (lf 1062977068025610344) (lf 2023667) (lf 2023667))) (node (node (lf 26939175854089) (lf 116561319788628) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825541145) (lf 954875276826345512) (lf 3825541145) (lf 3825541145)) (node (lf 1827037) (lf 1153055654555844622) (lf 1827037) (lf 1827037)) (lf 3162383)) (node (node (lf 1237139) (lf 8265042144118633463824) (lf 1237139) (lf 1237139)) (node (lf 15503794375) (lf 954873080487510088) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 6789203550022498926628) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457357)) (node (node (lf 1026919682161262724) (lf 7822320290746845429784) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960629901) (lf 140752455090226) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906717900) (lf 7231952435987167510576) (lf 15906717900) (lf 15906717900)) (lf 3506559))) (node (node (node (lf 900803498022609030) (lf 13087244328) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 31339638579237) (lf 7379508364282998194206) (lf 31339638579237) (lf 31339638579237)) (node (lf 974937) (lf 1153011673955860492) (lf 974937) (lf 974937)) (node (lf 8523833451) (lf 9003074071839315427408) (lf 8523833451) (lf 8523833451))) (node (node (lf 114910844559501) (lf 9371630615761105649680) (lf 114910844559501) (lf 114910844559501)) (node (lf 138001260109995) (lf 8264979113515059462196) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321741) (lf 8707655917696434176020) (lf 6510321741) (lf 6510321741)) (lf 3391773)) (node (node (lf 1269787) (lf 9371954874934276915216) (lf 1269787) (lf 1269787)) (node (lf 110514274869385) (lf 1144027563506499662) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 140750106165284) (lf 16443547845) (lf 16443547845)) (lf 3539287)) (node (node (lf 31338833174537) (lf 1008889887736987672) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 17181696188) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696983758) (lf 1153029268558086192) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 900827137522073616)))) (node (node (node (node (lf 1597587) (lf 1008895936929988632) (lf 1597587) (lf 1597587)) (node (lf 3288686629) (lf 8321826844) (lf 3288686629) (lf 3288686629)) (node (lf 6510223437) (lf 1153011673687425032) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 140750106279986) (lf 16443662515) (lf 16443662515))) (node (node (lf 5167620109) (lf 927848738104918074) (lf 5167620109) (lf 5167620109)) (node (lf 134702322573461) (lf 8265069173412979130398) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002143725928598) (lf 1153022669072302092) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14093884494345342271550)) (node (node (lf 29139004497941) (lf 711647914283483152) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105521) (lf 1008905280899776564) (lf 2105521) (lf 2105521)) (node (lf 1826975) (lf 8781587009179482718228) (lf 1826975) (lf 1826975)) (lf 3309867)) (node (node (lf 10551960982613777399822) (lf 8264852997332330070040) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15772262603) (lf 950360686377500692) (lf 15772262603) (lf 15772262603)) (node (lf 7047028777) (lf 8707655929791062081578) (lf 7047028777) (lf 7047028777)) (lf 3408241))) (node (node (node (lf 11074117765) (lf 113260637044764) (lf 11074117765) (lf 11074117765)) (node (lf 11476983951) (lf 1144016568389681180) (lf 11476983951) (lf 11476983951)) (node (lf 123709085524113) (lf 1153022668803866632) (lf 123709085524113) (lf 123709085524113)) (node (lf 134705544077493) (lf 8707908139066776682552) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731956871) (lf 927853686511222860) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424645268) (lf 1144013269854748712) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564270233) (lf 1153055654421626892) (lf 14564270233) (lf 14564270233)) (lf 3318163)) (node (node (lf 954846693886673028) (lf 810727106085814288) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377215173) (lf 9371900854828492554298) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 765702100767555620) (lf 1876163) (lf 1876163)) (lf 3178821)) (node (node (lf 1351843) (lf 7822230218754297856024) (lf 1351843) (lf 1351843)) (node (lf 114912724082829) (lf 116011094589482) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 1153029268155433002) (lf 16040943787) (lf 16040943787)) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 918841536971112478) (lf 22541666230281) (lf 22541666230281)) (node (lf 11289668610479358230546) (lf 1144030862041055260) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 102762089264516544363790356) (lf 6493920523659648335884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913337) (lf 1099008064067895404) (lf 7986913337) (lf 7986913337))) (node (node (lf 44533509398537) (lf 1144037463741677664) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515673) (lf 1008919572671741992) (lf 1515673) (lf 1515673)) (node (lf 1810587) (lf 846766899831537684) (lf 1810587) (lf 1810587)) (lf 3457297)) (node (node (lf 31337759301653) (lf 7822338300747308433424) (lf 31337759301653) (lf 31337759301653)) (node (lf 1646665) (lf 7822347340931912024140) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1153019372147982372) (lf 7047258149) (lf 7047258149)) (lf 3457359)) (node (node (lf 10847144904496058220550) (lf 7600977376260437671960) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898132620) (lf 1098994319904112696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735147) (lf 1153022671488221232) (lf 8523735147) (lf 8523735147)) (lf 878285499884830736))) (node (node (node (lf 2885804043) (lf 837768491234181172) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 8264952079822667284510) (lf 64324987412517) (lf 64324987412517)) (node (lf 581655) (lf 765688906628022284) (lf 581655) (lf 581655)) (node (lf 17114816755) (lf 8781713156148537688168) (lf 17114816755) (lf 17114816755))) (node (node (lf 7674638247921714299016) (lf 837748699420655632) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1126003273486385306) (lf 7600959377255090946100) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8389369941) (lf 846774596413046804) (lf 8389369941) (lf 8389369941)) (lf 3522845)) (node (node (lf 10671579283) (lf 810731499300290584) (lf 10671579283) (lf 10671579283)) (node (lf 114912455598217) (lf 1144037459111149664) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 1153049058962374692) (lf 7449944167) (lf 7449944167)) (lf 3318163)) (node (node (lf 26940786647049) (lf 810734797835190300) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125265038) (lf 1071984262045827155) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449944145) (lf 1153035865627951152) (lf 7449944145) (lf 7449944145)) (lf 89619862355984))))) (node (node (node (node (node (lf 1204357) (lf 878288798956634136) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 954849988058529820) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465229) (lf 6493884492663606050824) (lf 5436465229) (lf 5436465229)) (node (lf 7315529777) (lf 8781713125362212110384) (lf 7315529777) (lf 7315529777))) (node (node (lf 13624254603) (lf 954862087988478004) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 7822257243650597011486) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 846773496364531724) (lf 1777863) (lf 1777863)) (node (lf 1144052310303654074) (lf 1153055660998295662) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10403094675) (lf 1008885487810871312) (lf 10403094675) (lf 10403094675)) (node (lf 174826577149982) (lf 7822338320538517733428) (lf 174826577149982) (lf 174826577149982)) (node (lf 15101305045) (lf 7674674278363839266836) (lf 15101305045) (lf 15101305045)) (lf 3490079)) (node (node (lf 837756402512576650) (lf 954846689523630104) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7969930299079227113608) (lf 950357387305697292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 8560081975002093977638) (lf 15638257863) (lf 15638257863)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 107212585271320) (lf 4630585349) (lf 4630585349)) (node (lf 7315218445) (lf 927840484519739420) (lf 7315218445) (lf 7315218445)) (node (lf 5436416017) (lf 1153012773199069192) (lf 5436416017) (lf 5436416017)) (node (lf 7852679253) (lf 882808893406216248) (lf 7852679253) (lf 7852679253))) (node (node (lf 918813498284261508) (lf 1008913531397734458) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025317) (lf 9371900839435329765406) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385241) (lf 1098981672567603212) (lf 5973385241) (lf 5973385241)) (lf 1153061709118554334)) (node (node (lf 46731190509573) (lf 927820693310341136) (lf 46731190509573) (lf 46731190509573)) (node (lf 1630403) (lf 900822188377571386) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 1153051256911921172) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424565)) (node (node (lf 1302681) (lf 900803493189976088) (lf 1302681) (lf 1302681)) (node (lf 59928551710789) (lf 950357388916310052) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638249672) (lf 846777896424374314) (lf 15638249672) (lf 15638249672)) (lf 3309941))) (node (node (node (lf 7231862348606289805445) (lf 123156241842204) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130853696258214) (lf 1144024264971190300) (lf 130853696258214) (lf 130853696258214)) (node (lf 1008921229322158224) (lf 7674728314962298044424) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1103514964915290292) (lf 134153036005438) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 13892706443) (lf 954876383787122766) (lf 13892706443) (lf 13892706443)) (node (lf 1107986675349635222) (lf 102262903357480) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 761883) (lf 1062952875682791438) (lf 761883) (lf 761883)) (lf 3178761)) (node (node (lf 1237015) (lf 7822257235954015617040) (lf 1237015) (lf 1237015)) (node (lf 8412670170696942895236) (lf 8265060189303468556360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 6789194542823244169252) (lf 1892515) (lf 1892515)) (lf 3342661)) (node (node (lf 3557105701) (lf 7527109335172172431384) (lf 3557105701) (lf 3557105701)) (node (lf 114912724033677) (lf 116011094638640) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 1153052357899960362) (lf 8389501005) (lf 8389501005)) (lf 3506557))) (node (node (node (lf 110510650499207) (lf 1144021518340046878) (lf 110510650499207) (lf 110510650499207)) (node (lf 16308936883) (lf 837756396002148382) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406084) (lf 6493992581253686394892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693418338862694456) (lf 1153049061109858372) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 79724190736521) (lf 6862873421732043227152) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104749883086422042) (lf 123153624596520) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728667) (lf 846770198366470164) (lf 1728667) (lf 1728667)) (lf 3375385)) (node (node (lf 10330573028832560988180) (lf 8265069165716397735952) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 57729796874249) (lf 9371900864724097204300) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 1153022670682914852) (lf 15906709733) (lf 15906709733)) (lf 3424597)) (node (node (lf 26940786663461) (lf 7822347312344609701912) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028331806735) (lf 129754989428819) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324303) (lf 1062952877964492848) (lf 69826438324303) (lf 69826438324303)) (lf 107212047712272)))) (node (node (node (node (lf 1204359) (lf 878300893584719896) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582308) (lf 98959536488476) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 44535523123217) (lf 8781289765007005958152) (lf 44535523123217) (lf 44535523123217)) (node (lf 1657385143260282928) (lf 846777896961245234) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 13624500363) (lf 98966986260532) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740197) (lf 7600959365160463040542) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023635) (lf 1153018271025725452) (lf 2023635) (lf 2023635)) (lf 1711436586065690716)) (node (node (lf 1220629) (lf 6641539514444890226704) (lf 1220629) (lf 1220629)) (node (lf 17248526521) (lf 7822347327737772490804) (lf 17248526521) (lf 17248526521)) (node (lf 794719) (lf 103364025630740) (lf 794719) (lf 794719)) (lf 3162407)) (node (node (lf 1279072873654468620) (lf 711652306692849688) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8560262142083443753096) (lf 1098994316951322636) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 1062952877293404198) (lf 16577781927) (lf 16577781927)) (lf 3195235))) (node (node (node (lf 4630683653) (lf 98959536447516) (lf 4630683653) (lf 4630683653)) (node (lf 7315169293) (lf 1144013269854748700) (lf 7315169293) (lf 7315169293)) (node (lf 114912858316945) (lf 7674638242969750470664) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566517) (lf 1071960077756121144) (lf 8389566517) (lf 8389566517))) (node (node (lf 112159850864772) (lf 1144021520219095098) (lf 112159850864772) (lf 112159850864772)) (node (lf 134702859460757) (lf 837768490630152232) (lf 134702859460757) (lf 134702859460757)) (node (lf 729161) (lf 1153029266142167052) (lf 729161) (lf 729161)) (lf 17249059040)) (node (node (lf 117108257235091) (lf 1143993478645350416) (lf 117108257235091) (lf 117108257235091)) (node (lf 55531042054213) (lf 918836586887086138) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821465) (lf 6789149506826970382372) (lf 17248821465) (lf 17248821465)) (lf 3359035)) (node (node (lf 1843353) (lf 1008889885857480728) (lf 1843353) (lf 1843353)) (node (lf 59928551661581) (lf 1062965521542905892) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 936852087995236394) (lf 7449960491) (lf 7449960491)) (lf 3424633))) (node (node (node (lf 9597689991) (lf 13087244316) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 1144026463994478620) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 8781587002582412951560) (lf 1745107) (lf 1745107)) (node (lf 1040503) (lf 1044949475376562256) (lf 1040503) (lf 1040503))) (node (node (lf 1187857) (lf 1144027568137027662) (lf 1187857) (lf 1187857)) (node (lf 31339638497305) (lf 1008916274136809512) (lf 31339638497305) (lf 31339638497305)) (node (lf 614427) (lf 8781587005880947834894) (lf 614427) (lf 614427)) (lf 3178765)) (node (node (lf 10268893319) (lf 7527172381168909221904) (lf 10268893319) (lf 10268893319)) (node (lf 6912811079) (lf 927851482723237960) (lf 6912811079) (lf 6912811079)) (node (lf 1990851) (lf 8707655926492527198244) (lf 1990851) (lf 1990851)) (lf 3490121)) (node (node (lf 125356406513826) (lf 837753101896597528) (lf 125356406513826) (lf 125356406513826)) (node (lf 130306960629957) (lf 950360688390766642) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307833233612) (lf 8707664940288851722288) (lf 130307833233612) (lf 130307833233612)) (lf 3408255))) (node (node (node (lf 684626317392527492) (lf 113262784528424) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16308986035) (lf 86869740421150) (lf 16308986035) (lf 16308986035)) (node (lf 9003002017000365523092) (lf 7674584201973245181964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 9003056057440805912656) (lf 2056315) (lf 2056315))) (node (node (lf 9731940489) (lf 7822104113566684741648) (lf 9731940489) (lf 9731940489)) (node (lf 103916399583387) (lf 7527109350565335220276) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956932425629850) (lf 6789194534027151147028) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490073)) (node (node (lf 12416393365) (lf 954842294161932304) (lf 12416393365) (lf 12416393365)) (node (lf 99135754527527676485877768) (lf 8265096221399022469198) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 1044938478649671716) (lf 16443613413) (lf 16443613413)) (lf 3359063)) (node (node (lf 31339370061863) (lf 8265096191712208519192) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644900102929432590) (lf 134154580099188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452495) (lf 140749300023344) (lf 140203773452495) (lf 140203773452495)) (lf 837748700024881168)))) (node (node (node (node (lf 1335435) (lf 918841536568459288) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 113254932480028) (lf 12550758539) (lf 12550758539)) (node (lf 53331750395977) (lf 6493992579054663139336) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679219) (lf 103366038896690) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946296333) (lf 900822184887869498) (lf 1946296333) (lf 1946296333)) (node (lf 134702859460787) (lf 8265060166213724373022) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023623) (lf 846777894411108364) (lf 2023623) (lf 2023623)) (lf 14093884496544902529118)) (node (node (lf 46731190509587) (lf 7600770206279531741200) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515697) (lf 8265096207105371308084) (lf 1515697) (lf 1515697)) (node (lf 1843423) (lf 140750106034196) (lf 1843423) (lf 1843423)) (lf 3309863)) (node (node (lf 34636696838159) (lf 7526983234382605828120) (lf 34636696838159) (lf 34636696838159)) (node (lf 5302214667) (lf 950360685974847502) (lf 5302214667) (lf 5302214667)) (node (lf 860261) (lf 846773498377797674) (lf 860261) (lf 860261)) (lf 3342691))) (node (node (node (lf 11074084997) (lf 109962102112284) (lf 11074084997) (lf 11074084997)) (node (lf 11879637135) (lf 954865381221548060) (lf 11879637135) (lf 11879637135)) (node (lf 123709085556937) (lf 846777894142672904) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 8560226100085774745656) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43432789794823) (lf 1008916280780783688) (lf 43432789794823) (lf 43432789794823)) (node (lf 9002857885867424759956) (lf 954862082686615592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368585) (lf 1153049057351761932) (lf 14564368585) (lf 14564368585)) (lf 3227907)) (node (node (lf 117110136316053) (lf 7600869285471334072336) (lf 117110136316053) (lf 117110136316053)) (node (lf 117111747322053) (lf 927843786141843514) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 6567806592340562624548) (lf 1892581) (lf 1892581)) (lf 3326271)) (node (node (lf 319523) (lf 7379508360984463310872) (lf 319523) (lf 319523)) (node (lf 100344827939107644646129676) (lf 140752454975524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 140750106214442) (lf 15906726059) (lf 15906726059)) (lf 3539321))) (node (node (node (lf 7305658333200028598407) (lf 837759151492251678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288670225) (lf 1144027563506122780) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 1153051256106614792) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 1099005865044639848) (lf 17114783975) (lf 17114783975))) (node (node (lf 44531361898505) (lf 1144030866671910996) (lf 44531361898505) (lf 44531361898505)) (node (lf 1405154423310975000) (lf 1008918473160097832) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1810643) (lf 6272631656766815633428) (lf 1810643) (lf 1810643)) (lf 3293455)) (node (node (lf 1302679) (lf 900799098633388048) (lf 1302679) (lf 1302679)) (node (lf 13490512007) (lf 1008916276016054344) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 846774597486788644) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 1368103) (lf 8265042148516679974936) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 116011094704184) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307833233612) (lf 7674674293757002055728) (lf 130307833233612) (lf 130307833233612)) (lf 3539327))) (node (node (node (lf 900803498022609028) (lf 139651063988264) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 31339638579221) (lf 7527082316872943042590) (lf 31339638579221) (lf 31339638579221)) (node (lf 729111) (lf 6494019602851450667020) (lf 729111) (lf 729111)) (node (lf 8523833403) (lf 1153051260938453072) (lf 8523833403) (lf 8523833403))) (node (node (lf 11879456905) (lf 711647907975233552) (lf 11879456905) (lf 11879456905)) (node (lf 846779546229620890) (lf 837768495059386420) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8389402717) (lf 9002803822876323872788) (lf 8389402717) (lf 8389402717)) (lf 3440925)) (node (node (lf 2080612379) (lf 1143993478646038544) (lf 2080612379) (lf 2080612379)) (node (lf 128107132035271) (lf 1008922873085821012) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 140748494716964) (lf 16443547813) (lf 16443547813)) (lf 3359067)) (node (node (lf 57728185999399) (lf 9371954879332323426328) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297862) (lf 1062965523690389572) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976937) (lf 8560226095687728234544) (lf 7449976937) (lf 7449976937)) (lf 918841536031588368)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008913529116033048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288686605) (lf 139646432772124) (lf 3288686605) (lf 3288686605)) (node (lf 53331750395921) (lf 6494001586253917896712) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315699) (lf 9003074055346641010738) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000833945388945089052676) (lf 954865381221548067) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916265447589) (lf 927828392979054622) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 882808890453426188) (lf 1777753) (lf 1777753)) (lf 141304358985975)) (node (node (lf 46731190542357) (lf 9371657637358869921808) (lf 46731190542357) (lf 46731190542357)) (node (lf 140750106329264) (lf 9371954894725486215220) (lf 140750106329264) (lf 140750106329264)) (node (lf 1843297) (lf 1153035863748902932) (lf 1843297) (lf 1843297)) (lf 3162419)) (node (node (lf 10551960982613777367054) (lf 711652312329994264) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13758980235) (lf 116011094409236) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 9002803834970951778346) (lf 7047028777) (lf 7047028777)) (lf 3441009))) (node (node (node (lf 13221601413) (lf 113262784528412) (lf 13221601413) (lf 13221601413)) (node (lf 16040419495) (lf 927851479636181020) (lf 16040419495) (lf 16040419495)) (node (lf 1008921229322191048) (lf 936852085713534984) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 134706416615636) (lf 1153049060304551992) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671497359) (lf 954875284275494988) (lf 10671497359) (lf 10671497359)) (node (lf 12416606375) (lf 900822184887795752) (lf 12416606375) (lf 12416606375)) (node (lf 1008925627771322520) (lf 1153002877996924942) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3326211)) (node (node (lf 954862087250813074) (lf 9371756716550672252944) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 117111478853765) (lf 1008908579434659898) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 8707628904894762926116) (lf 1876131) (lf 1876131)) (lf 3195205)) (node (node (lf 1368227) (lf 8264952076524132401176) (lf 1368227) (lf 1368227)) (node (lf 130305886871749) (lf 122608164356138) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 1153035865225297962) (lf 16846250155) (lf 16846250155)) (lf 3391869))) (node (node (node (lf 40133852274697) (lf 954870333990141982) (lf 40133852274697) (lf 40133852274697)) (node (lf 11289920815357093109794) (lf 123153624596508) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 102762974726248130400632852) (lf 846758103201513484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986815033) (lf 140753327587436) (lf 7986815033) (lf 7986815033))) (node (node (lf 10035389073414974177288) (lf 139651063988348) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12416622745) (lf 113258019799080) (lf 12416622745) (lf 12416622745)) (node (lf 2056415) (lf 8707601874500905631764) (lf 2056415) (lf 2056415)) (lf 3522833)) (node (node (lf 31337759301641) (lf 8265060158517142978576) (lf 31337759301641) (lf 31337759301641)) (node (lf 40136939708425) (lf 8265069198701746569292) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 846777896021721124) (lf 7315693637) (lf 7315693637)) (lf 3490127)) (node (node (lf 10847144904496058220550) (lf 7822338305145354944536) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854107422429315212) (lf 140749837066296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960527) (lf 103365904678960) (lf 7449960527) (lf 7449960527)) (lf 89619861569552))) (node (node (node (lf 5033287691) (lf 927840484519739427) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412501) (lf 810734802667208734) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 8707628891700623392780) (lf 974871) (lf 974871)) (node (lf 17114816747) (lf 1153051262549065832) (lf 17114816747) (lf 17114816747))) (node (node (lf 1204243) (lf 900799095143366672) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 7822320306140008218676) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820701) (lf 8707664924895688933396) (lf 6241820701) (lf 6241820701)) (lf 3359007)) (node (node (lf 10671579275) (lf 837753097467166744) (lf 10671579275) (lf 10671579275)) (node (lf 128107668906181) (lf 639585919447449608) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 9003074047650059616292) (lf 7047274535) (lf 7047274535)) (lf 3375457)) (node (node (lf 57727649128485) (lf 837756396002066460) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092016033906830) (lf 1071984268823871592) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449944113) (lf 8707908134668730171440) (lf 7449944113) (lf 7449944113)) (lf 107212048400400))))))
set_option maxRecDepth 524288 in
private def p29767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d72746ce8d099e063a7c6c05f02d13e2e0878623056d3e2608f81669f0f12ac27c85249f0b1a6479a852488d704dc2354f83895e3e062cc866a9e5b3acc7964f7f84c60ada290c4a9084614827bec0c11d493cb617d82fd04de3cb27bdc5890b493de623d836e8f2704740c6472d8e5a14d43cc87929eef096418f4f7580be05927b9c56d039d3dc625484250a453dbe27c8f28989b113c6264f6d9e5205243c5819b0e131cec3844f6b89f212b479481671ed31e0c7b3c7b10dd53d962e38e849e1f1f043df868e8dff3c3c37f4f638cfe19f42aa4f61807604ec00a80ac9ebf113c285846a9ebb113c2354f5b866e119a7acc5670ba13d5e22784669eab1e243c34f5382f206327a8c1671e9f06347a6cf050dd101de0bb81491dee066a03ac075000601da7a5c5831e93159c2d24f478bd617c42aa4f45847e05f27a1c11f1e1b112c7864f418ad2191a79fc26302f93cf6339868c9e77098c17d47cb8a261f2a787c7cd0efd1f2e292877f0f9a1bfc3e58f0e9e731f1c79bc7890df60632789c4a708963c4a79ac77f1e671f343e54f3184c60b12797c0d103153c660948f189e5b08642aa4f2b83ca0b2a794c4ad0a493c9e753868c9e4b1f043df4f238f861d9c22f4f218f023a3a78fc76b0f121f1c3464f1d8eca1f043a44f1b9d4e3a3a3b3c7b10ecd3c6627f8f178896128422f8eaf1d1d3c563df87c10f9d3c4e22f81671e231d943e086e89e1f066c23f86989e1b117c3b387b10dee0632785c68d0a4a3a9e75387be9e13188c34647078f121c1a783cea903193c163e086f49e0701640714f018cce3bfe3c387890f693bf60a88efb8cb20b1277cc6710d193bde0c686ff0f9a1bca77ac50b066e11a2387c0650b231c3c3dc86c68b1f16442c7849c9de71a04778c6590d493bbe2a4854d021609c2776c03b01593bae3da8ee98f121bba629c57518a53b9e2b785d09dcb03ac0524c5388ca192238dcc530e353b8e2db808504353b862b785d6815f023427740ab815600140574c53863a314a76fc5671dbb16242d14edb8a7215042d14ed783863b5a76cc5750c813b5e084829d18193136283846a985f15a432043c189de3a241e080ac8e8b1df43a2470b98961c2a614c3c307aa13ba60dc109181300ec09d435786ae007a38dcc2f187e070c0f08c1b045208741158c0918523134042871a9da712dc24e4c518ace168a623c04308ca050a61cc5690b4530462d885d08f4f06140c1801e8da31eec36846b18d6200020edc1b70b02076a3cbc18305f51ad635a80008e2715cc2e84349864a0f4c1a446b38646158c22c833483ab06f402082ab03a907863cb81e1185e06f42e08c4706461c4c0e881cf004200f40208c091822087c1168c29189a30fc61c85b7055a30d462885d70ac611641d286b306691c7e3dc871e8de305a4362c6c50de11af635e87a69d9b0c941a446b38202185c0dd873d0d661c7c1304ecb837a00f40e647138ae61c4a3cbc273037a073c2b987968f2306f43c84c4b8f721c3a389cc4d03c21c4c6174797989a09cc0f08c2f037a073c389c56d18951b062c185a28d731ae438943f58a6a1b043cb4055864e01541fa858b06b516d62d985b509dd312e3028c4a987300f4604800503c230bc0de822d187e313438dc2e91d9915f63dd871a83c315f42e08c47037a073c0f081cc8afb30e4769857d1d960c4415b425d8202097276ac5b70ba13b4e2bb81bd187e0ab40e74ed1864a01142bc83449d9f0c940228579068d3b362db821a8dcb04ac35ec6bd0dc93b2e1498c3e9d9316dc2e947218e221eec3904c4f8a160f5a61ccc39055630fa61cc0410afa30e40de81d50ada15dc625866118a10f8624582c887b70f8426c83da871b12f41c64c238da61d063d48740981b1874138457d837a17046238ecb03c23b240e741e18082304401e8c0900420c8c2ab856d0ae615dc6258c4d18a20ebc22c83350e7a1acc38781e1044e30a20f0c235046608c46278c0d184615f402681b703c13b2e0de81cd1d930a7c61f45c1837a01142bc81d0811f1704047821a8f2315dc30e8271000e07522ecc6b90f2214d22eac5d50a7217620eec1b9009a0772763c7cd0dfd3b162b585a09d87187414d864496932d2421384191d852d265a48ec3080e25425a4c421082a2d1257dcb490c5e2bea760cec11d013b0e4ad840d129d0e3e025838e9d833a142fb8e869d7f15b42d04ebd811e13ba75dc5990b3629a275cc7a30e9916a62cc8a748b4f16a429b85a69d6f145c216839b07f13a8e28c8ea286ff0214052437386fe0dcc24e4eb59d6a18243038e3c9d6b37643018dda8b7316e42fa4eb38d0a1a0c2aa417f82a606940bf801e871f15fc0ef4389871e121c1c445b98b7616e42774eb1897a05ca757c7811d5b1f043b24eab83161d9c3d886f69d531bd4753c7c10f010ece1c983b28ebf0e841ff46c38d861d7a752c51906a60e6c21583f89d470d4c1fe4ea186a6145c21883f89d3f1a043534e9d8a2e10dc28485329d37146c32c86810d56090417e4e998d02187c1384c1f983e30ac0fb8c309d2f05a437f87cd0dcd3a5634c87070f121f52749c17905c90be62e084ee85ef0bbc046821a82fb0be427682f682a7054c0be81a49d2315a42d04e8f8a1e128427985249d1b13d420f83b29d17143c21484ad0a513a26041808709dd) (ReplayFast.packedGroup 6 0x14a27c3c47b06d13dc62cc866c9ed71d2c3b8859906d211ec3354f4387260fa278bcf050eed3c3627c903e8f9b098c16047c18762133434740bf817e3f0a3ddc3bb09dd1ee61a983848f63043c7af47af806a00e423447a982b2014424e47a38a0e14ca3ccc04108d91e560aa801e8f27144481c478f89fe3c323c6c50f1ed501de28a80768f1313fc7a1417f8a3a05fa3bec17b1fa51dee0bd90008ef313cc78b47778a0a1e4a39dc50f1ee109762878f86837706ec12e438f83f20e3a0cec515033907660db81d88a53143c29442618376098212fc1bb04bd08560dc821486630c8c198433386460cca19ac32306690fae28883ea88bf112c22f445b8896116a293c50f0a4d1a662898698833314540cc419f8a2a067a34dc5130d351a5e289869687df14441f743e98a220fa21f6c51107d907260da81c88e571cec39544d38f12134a35fc7890d7d1bee3c486fa8e9f1e243a746b78f521ada3b9c7bb0ee51ad63dd86b48e7f1eec39f47558f461d5236ec7a30db91b863d886e08e331ec438c47718f621eba393c7b10e4d1d463e0875082071f0408147538f821d4a392c7c10e491d1e3e687708e5f1f3439747398e721d1a36bc77d0dad1b2e3be86ca8e6b1e6439a46e38f321b8a29ac7b90a691ac63dc86b08dab1ee436a45358f1a14d23bac7950a691dce3c7853489a71dec26947718eee134a3a8c77909a512063ba84808dc31dc424046bf8ee612021ccc7510731040e370810280031afc00046b78d6e0002821c64f1f8f19dc0bd8fc6a08315fc0efc1b703bd14862878520833714540cd503f895a148e2878522a07b00541384f5b896e142c7ad469d8a261a72359c02f0d653b0e2bb8ec2981b070c606479185361e4274fc51b1d3d1d7e28c875e9d33070c74c41d3837a074a1a3c325068d1886229862085ef070417b410d88aa04320e7c1bd039d07460de81d0839b06f40e645338a2e14ca237c44f08dd11a6227846888db113c23643a386520e8a1a2c32506890fe628c83f886b70c9c1ad421b8382086a1fdc51907f50fde28c83f687fb14641fe43ff8a320ffa355c51b0d551a9e28d86a6986b1c6c61a4271838609c2352c51b0d491aa628d86a89dc70704771408f8382023a74ec4bb1d39054e28e8152834b14740d2503b883a171c73b50398332133c1f5503787360f72378c6f10f1540d6019806ea06715a431f85430b451efe27b86710c9e1efa1b6c59f06d940c628c8353093940be14282871abd40b60ab82c48e9b18dc3a6502b84ae1842813c5051ea53e5e31b902a9edf1f1c3abc7890ead1d3622585050e993ca63b587c69e4705dc0c647878ce21414346474d8d1a04a479146ef9e3a0da2375c50f1e521e1c3c187890f621ed4375900888cf143c7b7436d889e018c25982d5204e11fc23d81690dda1bbc3d187890e9a1ed41b6866d0656188c23346699f2e19a27cfc4b30a0a3e7a804c4b305aa018c2cf9008a057141478645258a1e14923dfc4ab0f7d40a63398f0a9fa705247e95027889e12cc16a859f204a19ac23e87b30f6a1e8c3c4874d0dde0db40b1832b021e11a2812c4b305aa018c2cf8eeb82d23bac335502387364086284842d07ad407e32786710a0a18bc3dfc6670f5a1f043df868ca03b1eb4331501b8a2a05240cd501989fe047c7a9501788163fd280ac4230c213dce0de8f72a027043c7ae5011885e0f5a3a5c7b10e95403e7b48162a01b1e2c7a986fd8e761bf2805c7890dde058a804cff902d1401e77f866a9d2b13e433b87cb82f20c143e5847708ea3a52802c0f307ad400e32c851b0bb61aaa778c51b1de140062558677060a1f2a7ffc51d1de13ff6051801e88bb112c22e4ffb823a13fc31a8f129ff311fc3354ff789fe3f427fac34d06dd3ee62818fb89fe704a40c64f0d82523c3235dc0010efa1aea7b6c4f902ee14547b64ff18292059a7f7c59b0cd93fb602e81689de7146c7794feb8f021bd63e086f5031d3fa60a8849c9fcf3c1436d4fe59d721bb23b5c7890ed51b7e39d86de9fc71b9c3acc7cd0eb105ae01980a482c705ac23b81629fab193c7ea4fe189a213140c64fdf88961294094863509fe117a7adc44f1eb53f7604c840901c13bd62278ef49fb700fc0524fd986720f6a3d0c7a30f413f3e1318fce9f13129c7c44fd7847a0b2260fcd87041a307a7eac59b0cd53f4e339864f1f8d3f4608f818c9f9f0b6c77e446b889e11aa7d6cfad0f7d3f36282811d0f263f2e7a681669f93060474d8fc29f8f0c1474ac5131d293ed62598fb49f8b19c47e04f9f8896047c7cf4131827204c400f4fc38a3a055c0c081a49f8318bc7854fbf8b320dba7dec1790f253eee24c849705893ee604c818a9f6f0e6c2774f858a1e13dc3388f848ecb13f43b24fb582ce3bac3334fb38de6063a7d8c12909fe18d47864faf8a2e1ab47794fad8f821eb27d5c17d058708c4160c2c109360b0a7d4c6fb0f121f1a3b2c6710c9e112c252862d0ec93e9e339862f0d193e967bc86629d2b3a540cd4fa389b6137417d4fa188963e7e316845e9f3b1414259862d1e853d4625984ff023e3d427cdc10f03191d9622f87650ed61f043c487ad0f9e1f1c33186971f3317dc3444f979d5a1eb2785c50f095613dc7854f958bd63e427c9cf330f551dbe3e6876f09013e4632986570aa93e3e3e9875d8f46)) (q (ReplayFast.packedGroup 6 0x13e474651a9815632a28d3c04108dd4696020804508d13f4e29f80090aa204ec3208f5c9f032bb425584231fa63e028d1c5c90b962c2a8a2d1450f0121ee0e181c102fa21ea8d0c7050eba1c0c28a80b3069a1b8426483eaa33f12cc0b3519d899a0fa28cdc61d233315bc3205197896a141c8c8cf5723223d728cac6410aea11a28c9cf5d1eae04248c8c0430275463e26d84dd05f93e4e3338f930d2d46362238ef50889462e27581a49deb12dc77a51898a8216828c3c03b007e11a205ecf910d5102ee05d80bd003d461601e9140a3073d8c7cac6a51f2a1a9a8c0c4ad0a4945fe27483d6a2fb18dc3bc505589e64152386c70d066145ee1868d14a2f31e042334fcb823a13e47e58fbca2ef17cc5b851758c463ed28b9c4a51f61411627486a6876310641c99045076145c625284af13a94386870866aa2df144c288896a8cd31294334845ea2db171c8b4516b8132140c0c751698ce61a3a1dcc4fb065a0ee28b3c62f2051134e26987c6a13f0d3484f516589fa18b478fcf1f08bd458e33f86aaa2c332f470682291b05457e2e6868e8f7f18bc3df515d8c5e18b458b5157a2ae457c8ae8d96a2bf08741148c7aa2bb088c64351579a92455c69d515b843a08ac6d95159844a379a8abc21f18d5455602091538aee074a8a8c4ab22a1427e02f909e9e6b3cd42915151894a12cc4f7437787020ddc24e514f8b0e161424e514d89e6117a8a5c4ab096612bc4eb51498942129c25189d6a28f15dc32251458ea60ed28a1ce631c3a09f46ba51418ae6074a89fcf291df144f631a893ca2773d54291513989661dc47b3866b08fe059a89bc32d076544d60598ccaa2673d9c0b351318c6a18bc4f8512f82f214140c7512d8852149a895c4ab21b53c8e27c8f22a21713e4885825ca25319c4182903f1e2a1a62893c30104c63e8a892c1791f613abe7578fde9e4301740b141459e0a3c8209fc145000e04fa891c11f0f19448627f910b1d1d447e316868c9f573c943804f2f85b23eaa788c14902ee129c08f84ff1e22117c3b1876d1d8e1bf479781989f57098c1808faaa23b05e47ce511b823a0b4c3c6511986621ce400045d9807a02921ccc5d90731445e1cd80cb07fd445618082d91f86098c160823d02f914d629a873ca22716dc3894f07823e13fc7835111a04e443e7548466a21b047c27f846722171e047828f229e0f3c1c2334fed85aa3fb2884c32909dd42ae31790aaa20f15dc31f510588b60cac1ec51038f161b7c071510189e6148a87fc5f30d5143f624d81a49e63122c2448f30a1f700f40e950f98b621552876c2631f573eac18f47458eea1d1419845ef8cb217bc87650f784c643d634082fa82d301747f782d50f6a3ba40b450f38ce2193c34486630bee1a5a7f7c2d51fdd42ce05990b307d943c605980dea1df02cc0cc50ed9ec61a92853c17b214d43ae0fe8ddc8e1b1ce438650e99bea116467c50e786b612723b4c7bd0d110ee622d876907710ece27d83b30ed2116a872c6730e8d438e31b81291a29438635f87b4a1bf1bcc763875921bb42e40cc435986b2032475b4fdd9fba17ec1da45438a86190286dcea90a49436630d8640a1af020405250d58d021aaa869c35307ed43462cd82d10cd9433e3c090519e0a3c948284f878a163d7c234862306563e1a866c4cd0769432e3b8874b1f0d43263e38f550a4d431e1c98746a18b13ac1ee50c3869a3d0a860c39107d5415682a845e868f0d1c2b883dc9f4b01842cf8fa48dff1bfc291462184de188285fc487093205ca830c74b0ee24182766c5791d9942f62ed86a8a1771d743c250b988fa0faa85bc4051e8542d62f283ef07da11f4859c4cf033142c62d885d2a15f0cac3118f56a15b125c1ff50ab85a6199a854c5db0d2d429e182901aa14b00fc1a250a39e521a22850c3e91f1e1a5a84fc149016605947b38792a0db0d34059906d0f253c46788845ea0db1d2c1b74efb82ae3bea1b5c4b10c4611bc195837120da0daa84ec4e907bd00e601c8070a137024c1ef50998cb21aaa84bc3b5212b1d5437c50938ce242163279084a12301c4007813aa11f1a04352508d8eba1c12845c1231e2542263388696a10f0b4c0b3847f0ccd42162f28696a1070f5c01f83469fb70f5c0408fdaa10300ec052507f8caa099c310507d899a1a5a83dc21705f91e8e25a87a2a0ef12cc83b50798ce214143168f1f1f3d41de169901ea0eb19c4839c64f0d2d41c600a813aa0df00cc1ec47938e061d6c3c9506d88fa19840b4506b801a01c2834c6770c9e1a62809c6232025419e1a983f8a0cb0d2c1f7439f873e0f627c2c64f1f09418e1a683eaa0c318b482fc5991f49417624581a48f2b05643ca4eab8a0a047c7558f9ea0b705240bb8198a0b313cc3168e8f1d5e116a82bc4f90a4a05dc3bf8ec70331415675687810a490ec6196845d07621da63aa87688f4b1e0429146ef89f60cb4377845c8d870fa430586c30f493efe1a68fbea0a719c434c50519fc21a32827c7c30d1919261cd83f68c87192429d8642a09b133c1f5504b8a463abc22f4f1d9e3a0daa824c6bb0ee9078638d81e10569411e2b58344a08b17dc1f44ff99ece1dc42598ff91f1140fe2828f3c9e233c440b250399f760e1a7c3cf870cc53dc62e3860a9ed71dc47b58f710656188c2375001808a15e40e94fd39dfe) (ReplayFast.packedGroup 6 0x7a943c417083e23a2780c62f1e014a165ad90a7164d4a0e7538f3c9e03193c78043e189120f82834c30520d14a062e6809b076949fe25585250f061dc47b39086a4f7066405883fea4b33c947568501094a18b422d927b24b10afe2bb8640848f05f415f8246a4fb17cc35584e922c70fec1ff8353089142c685891630b9d3af628d86811d7a0bf2876c2d921d949ee1d38688a4f306f4159527789ea460293acff11ed24602939cfad0cc949c60a48fc6a11b16642cd892487d70e4c0598199211a0faa866c68f098b1314866526f8c5e171c345526d9cbe14c4728526b9bae14c46ee4eeb89663baa934ce290a6238ca933cfad0d1138667228db305c63862932c21b24c714e40e95261864e114424e45d398a2159c2e9525f84721aaa6e1c231059136ee134814c9a8335046cfcd9f045608746e14d9f9c1208946cf4d9b9b3608b410f8dba9b3737cc1138d9aa31314e48c4414d829a043292ecde11bd61164678525b884210742038966a4b3112c27d875090832104421801ea3c316648f046658cca11d433650e582f64392851c4a521451d7e063875ea0cf030c2199066a403171c2cc841907260d343614eb58b3616644d34e379d6a38da8b6c50122d93fb62598fec9fdf12cc7f751f7882247da8e8c03523a1412e279904aa2b30a149005059843a4562226c4a120b1040e2268102a4af160c62851c18a1247028f6c08523d900de01b81cca2e312cc8b84f3185b23cc23b2c5130ec91e2625a8788a2ab0ac48aa5255894a4932890c1292241494e29084230f0a1e843094ed3889e3b4a928c40b069a0fa21bac05106ea0d6a927c2bd0566187431f524d9f2e13443a6524b9c5a325c1d78e26a4830c9419385450a7a12dc92052498b92172c4614f1f9e3e222c31688909e3f18d431788d48c6f18dc78f513ba2761f1a8b2c4a122c9408619283292041491e25a85071ead10d61948327086a030c1fc5245864a0ca4284843b07ad490e19283270a8a14f425d843d2483168c1c2522d887248b291fc3250a9e14f425c84691eae04dc320523d9e521a2a91dc68709dd428e31690a29cdb39ac6fb85fb1cd948e666d8d0b04ea338291bc599102948d61828699033711fc0cd5233a46236a41158d94a46308741128ddaa45f146c22883271fd319647f448bd917a101420b88b2917b22f420588b0a45b0c94193806d097a0e1a63ccc851936088463c521b9e1a3aa47de47638246047442146ef82ae0b221d8c34d0a0612c4196811f08ba1bbc3b187590761428e27e90a308bd1e2628384688d27129c3c4460f84aa183a345c68b098a1a4a307c5c90c1d3cee90d9221244e2eac79d8ee297572f245d58bbe869300fc2b88348a4570a6417d438f836e0e3a914c1c10436152c00f4bab843a2eaa913cbeb179208ac5d551cb807a472a912c56d244700f40e8522197162eac1148bc8a03705ec80d521f8ada487601b81d08ba715042e95211a42209128f8c3930ce247c2775c1491dd5486e18e8bf49e77138426f8f3aa4330b6490bc6af063d1c2e385920ea42b13dc3bd47cb8a0a19cc3e552138096482a908c58d0be9483e026920aa41b01340ec520b8b02077a904c081019941060269040a40f05dc27c818aa40b12ac294510189424402901cfeb0a4d48061408d72a3ff0ad423282b2984700ac1988c23013d47f603287390d9947ee0658fc2a3f30a0413b8d449c23384414082771ab138466b1827b1c212d1620e8b44a3ef101c2068b46968b10442118b44a3eb0d041eb50f1881243c21dcc4a3077147ce2578599219547c620885e523e21a5c23a847b0a4642ec1f451f18fa61f543ae8f5507d211cc2914e39990e35241178de69c6f38e46eb86051c6d47be2cd8599159d47b601e80aca3d7166441c51e981de03e41ec4f938c9e3e4a8f3c7a10f0947960748244802f002400b80a4a3c7125c244838b070a03e422251e18b36284a558c5991561477e6f68d75045232a28eecdb11ade08746f251db9ade328c1148de4a37f46fc6ba4dd1a3b6374463d822518d537461138dd0a3b732946b882231b65476600280150279475e001800f0279475600c800b0159474e2cc88b6a3a305b403751cf9bbe35a41158e44a39b00dc8e5c57303a147268e48423083a22c28e4c8b7081a2322825c4a12095471e1718db6a38b1b7c3c551c3813203928e0c42d0a6546fe65482231b6d46f62cc8e58a37715dc0e74fcb9f96027404b89428e5718d43954fcb91fa026c5194e659ada32841148de29ba308bc69d46ff8dfe06626bfce89210135466e88ddd04f209dc13a8e0d19f245546a9478f82f21e3a3d2cf050f491cae7ef81290eda1cac1454d419a8235fc1108d5098e731cc6bf822d1aa1384e6a98c75045a36026dcc08f0b7a0bdc2774d779b7237bc10e8221043e35dc732918519593696255859b200e14926c9d10f1f79356e6e88d5d045638826aac4ad1f951ca679b87289a0334046aa8dcf043a35626aac221044a351269bc015028534066d28d93045634da67dce89230e029266dccfb1a02356c1428cda9a030a0c1408d0099f7384c67d82871aa946e641980970fd146de2b981ce832700ec0a141898312131c0c951b58c5e273a8d9c4ab0a4946c61f684c30a4546be35386a90cae3d8a8d6c4f50a4546ae27a841d0a453a363c087531e0a))) (q (q (ReplayFast.packedGroup 6 0x4ce699c83d8a15b42b4354528389ee4a0c98140e384ae1674071836f016242a255fc05d157d42a61a5847b21520ffa91ac4f70e8542ce0bd8f331d8e19dc91a476188ee1a72263c4c70a4d1a76059876107d91a6e05984130a4e1dfc3558ec70eb2176c859419b9d8e3ccc34d869d09a2066a635c22d18d52b36494805f15994e9e02081d2a09b119482653a5a74a0c5c18d8d52a74b359c18e8d46a63b454c98e81d2a7470ca419283dea74319c4347539f845635d29cec5f307f53f6621c8fd8a73712b493a504d9dce0f7a0cfc5db26e906763ac8ec70166067c0ce847d20994e660a4819ea6e712ac9b95397859a0b12884c45122114e5632c8f5f0682122c9a88f62a20f441c1595393885214a29c8c5990c154e3e1ef83db0736111a9c6ce5d1b6a08846f546458a7a153c322538b89ee3be20a6c26d02994e260f187cca4f3070c93c442f80d23ac21fdc0c3085e0e6c1fd47439d4e1a3a371c6e30e854e1e3398fb78b921a3a3dfc2d30f7d146628c8fb6a70b104c05990dd8eb23b1c26884cd21b90d0e1a18468a16b02cc85a537d9dea3b5c7ad51759dea3d6c0879174a5cb12ac2cc935708461e0c9728f6a8193031c06450b3a6fa104c859538381664dfa9c0c2d51b49417e02f905ea6ff42cc9bec47d07dd4dee2e482550c253e667cc8662a6f318b433153778be64dd61cd842b21a54dce1698ff0a6e3104c27a85230efe3b1c3ac936f87264db605990dca3631c14763875d0efe46c29b5c4f9268e148a92fd25f0591494e2cc9252a40f13e486d92069d5f3abc747514fa29e168a9b4ceff25e141ee3d3907b003d4d9e3358663050a06329b2c11f08bd3fee0a482d31ff54d8e004801b02754d867ae846f096e3b429afd1390f054d7627981230c6a49fa964c25325914d6e08493598082050a9abc4230a5140562cc901489f7043c7a94417882e13ea6ddc041039904b60968dbaa6ab12f409a8046a6a705dc0c75351838606fc165534fa3ce18429a6c62318994d2e0f89212a693070c0e0817ca68f1e049a2cf051e4549be978926f0f59407e168901ea68715c42b78f56a683043c791533f807604f23b0c7610e12066299ec5670a814cee8138f4d1fe14ce62b885d0a12b0e443a344c5a66e1b9484a84c4a66f14142e686e5266b3ea434753338c4611b2998d10f225d15062a085d0a65f108c2088b229697108c2088b4aa64f4c9c3da532d8ee2198a985c2d126150bde2db82f6a657172472e53298f8e4c9e7aa930ca613172498453258a9a1742991c5c318f2089c1168d949d2f052474b8198a64318b481452db89fa4b6a83fc439066e0f6231dc63b20fd49d627b92749b77060c6dd4347868e0f62372c503013a063a0ddc1bb02021b9298fc63d263b0d04237531b873610bc1ee52e5821e44e2391c4ab2606172431692e50f011b963728722a63318b44e5531781261f1c37d912ea62b025c0c753138b921a2a023c33f0f5e461c8d28046a623171c28280990842063c866c6f90dfa1d543e490cca187100c861530f9e8e4262986c4ab26053e8627e8fa0a617167c33251058ed60e448824067866e12dc1ab8067070d4c267d6868aa217043c8854fd380363f4a983c341248d436632184e909b643641a0856f07ad4c163378f0aa60713dc2925301a602105421389d2a60323a420688eca5ff17cc84c4ed988d23b647ae47c18a021f0297ecfa9031d4bee3d087c4a5f349bc3c050df81660e4c86f818ea4df3c94937466d8b3212bc3b8866d08f63e0a97bc7a10df14bd62cd8ab6a5e7026484b916aa5e30b4497352eba5d6457458e52ef8cb24352976c50122bd4bae139915d0c6a2dda27dc4af09f60cb422d866106d14ba625d84310a654b9e2cd8664876f3dbc1db52dda5ba0eda626c4b518990d5e1938356a5cb3c943454e358c5e38d2971c6d901c14b8604d8cb8a15f1b44364466d8ee21d2c33690af06d14b7e210809b0b960ed21f5c51507d51d4623c875087d70e4c059840907d6066423c87510e013f967f28164a5bb0cac3119246a5b7048c31b52d9843a35d2387c38f00961c3a96bc6231fdd4b5615e856f249d41263269048886710cc75152d387261d643a384791e85150e29b8542a5a3357c707827b1a0948ee29e854f0c8116862a7854b065248ea2a3c53f0a8e168271ec53d0a8a168271ac62d1635326671e8c99075e38d292cc51502f619cc92c52cf85920b0432a8270a59b26b403088ee9d9b011476652cb8ade3b22964c5cb0c254b1e2cd8eeb80ba3baa962c3830b4d4b0e0209140a583095c6ec52bf8a7214ec34352bd821209c21a2c37d0f5e0d1295dc5cb04aa026c64652b98b6e086a558c59b1561411e1bd9046a56f042417d4fa1894a3e8295ac48909160b12959c61b0d0d4ac629c85490c814abe027806ea55b1ab477852ab8a72152431f52a98aee488a953d29712754a3e94789bf05a226ba952c2c10592055413852a383c60b22950c14921dd33fe13a8cfea3df47bc2d38e7ea1cb196435447698ce643943b4529f890a13ba94ec51b011e0214277867f04354a6e30e82bea53315bc2b8846ea52f095c55c50e58a2a439294ac62f24fd402e80587b4a52710148d65291859a0c7a947c2d305aa2ae2812cab9204a2c02946c64f24e13b4e28c83531da54a2e1868e42a513022c12540c98192) (ReplayFast.packedGroup 6 0x17c20780dea8530b74a13c6590591500e1a6840f07dd4a061c99280a203500c8804bff8bf618145ff542581d209228afc50522bd117608f845ca8470524370414b8092052c0b254218c5a41527b7cf6f0d1d4b7637c86fd0eaa1f24347868b099a4b72976c6e509a24bb294ac505023a4a529b2c4ff26c9413e3b384d1209d42b62f99045a08a42b2878c09906ae1b64878541f8a0e12d4218831b0a65011e09c8046a83b043c0c4418b89fe047c0c5541b896e11b2831c40f20c50dae1b5810f02c60594330815ea8330dec23654179f521e1a89bcfa90321437e257862d226d16ee0bb80990812437a1d1c3570de50cee2f986a6826316ec1d14067867613ac26e84391dea41fc036810720fa02840338130867713ac26e84390676028c1ec5291a5223fc28a7c56d229d50560e181bf05814ed62ad93b4a827060434082fca823142c19b83d6a81f032c35584e909da0ffc24c81a4a8130b546e95407863e08e4872500fa01e1492057c08f0b6e02bc10d502b8b3640aa9ecc4451eb6111a70fc2751c3d456e9a3915aa79b114c1384637821e18da8add15b14fd4d1e31786351549456e3168a7a9fd3146c7f4513d83da072269ac2271a69150629b8540a0b34aac7734379a0b223ba1adc37900a20d6a868c3cd0ba94166316913c9dd7166c16a8eea89031bf424043738b0a0dcc2d34d719ae2456c82c8d969ae335246b882211a753ca6316903f1e523e82817ce331aea07a46c84ff39cc6198472c4fd5879a02aa7dbcfb71a09383e70782790506355a707cd5f04fa383a7dbd02f1c6125c632c8efd1d321a924b7c51b0cb2127427286a492db13fc7f9495d882a46c249cc2e904e1197e257840f0e963d9c7fa865f0d7924a62f293d9212524163278efe85870c6416148ef928e23bc4b8895d1de523be48c893912ba25bc32189050c5e41dc47782dd1c860b4449449658a0a3eda4aec31b12ba23bc48c8939120a047409f82d3062a34124aec905123224e44b794090a0a18bc25585250f061dc48688928923325744a3830105b2098c0a882c50caa25bc8838905021e069c48c81af280e4d1c4b6495d928e0c04131817d05b21f34477895d056e25bc087892912ca246411e8fc292cb0b54259894724ea3fc44b686c51f5e1edc7ea897092bb23bc4a382d90f9a0c04131817d046224a4819825305aa166c6ec495385b20c7a4a3d40f12da06ac0d78905123223bc4b7940f12da05244a3904312e21ab40bc86730a0a4cdc4ae8e9d12a6196487290ff0bb625942e49387081a4f343e2540f928e25bca06c4f726534ca49c351ad9d4e46b2a05c11d222150260d7896ca80f06bc986896c9f0b12ac7c2540584863f0aa01d3c30efd500672f8d7527ff08946db50fda1fa1aaa966cf050dc91d161918744a14b4a642378f5d07a612dc8524acda59a2b34031805d12a54b3696689d48e1715b476e41c98e1607229fec00d000a01ca70dce1b19ba35cc13f8d569c37386c67e827d1a29386e143827b1c354fee006800500dd4fe6078803306fd0e061c085a684c3185c130471d81721b5c38e536f800a07429aac55d03914b8e0ab90991f1b13b40d2443d887a12ec29946bd89623e3231cc0b323624b8a1abc7591d8e05dc9b7406d80da12f428583371dea10e49aa8387025e0d5c050839e8257040422c861702561af431c46e382561b8c19a4d039a060a0413d8e149a07343413a8d02a7ef35d468b827b1c394fd662283651c994fce00c800b01514fc62ff86051d054fbe0838186a7db17949e153eb89e613d427c8a48a7d3140c2828b68a7cf3c143c08526a7cb14048a2526f8c5e49ba37fc177095613e437f536b89564daa9f1c4ab20ad45161c984050b8e451429351c5a77647140704f099e1231329f0cea9204d3bfe25585990a423bfc33153df88aa113c0a153dd9c0a198470653dba7b638142fe8dfca7b718042ff8e70a7b33e3c1f747a58a0202643d2912ea7af012401180d100c94f562ad838f27a70cc49e8c73f0e2138e67ef81290eda1bf40c44c6b9c7231aa9e7c47708fa0dba944d289043548ae155922a82bf12c423e815f06dd11ae25c846a808f12dc02353cd8f424e429e5c6fd0f923be29e4c7c90d194f1e2df821aa78b386c6b982751c614f0e3ac8f330ec14f0637987bd204e40fc9a6c10f2699465625c850b232a3d7a9dbc5b70b660bf2932c29305d24edc138801524c94efe6a38d6103e634ba71cd3bf1c7208a465253bf845e08ac6434c6b9ae231ac71c53bd8b1e439a9b6c7591d8e4db23dcc42b0f714eee27a841f0a4d431e28884f5218d4ee66958e430502360a83ec10702751d861f783ed08f641f2263c41323621dfc26387609fbb0e4c20480b30a0602640bb81990d3a1c0438287530dba3f729dbc007000a0ba410d854904e14ed61b28330a767052488d5107a20e0ada9d8c4f90a494ebe087938382c20daa03bc11f00ed49ee0a3849924f54c3e7b1930ea3631d64763938288e71c148d8875d08e60fba3b0c5270a52130c3b053ad89ee149a9bfc0b31d8e1d6435485db26fd4eae3c08f25275313dc9c3514d894245320a6c1830299188632a86209f0f12bc7c34f6b895e3daa67dc44f19f505a625981689f4b12bc7d2506189464182843c4b3210d35461398d50a343103c8d050cb895e432a1d8c4070761)) (q (ReplayFast.packedGroup 6 0x1ffc20a83e503561ab443280cd016632fa1f2c6370a9615142fa88df0bca34a42988d1c865f201400580131d3a38f441c91eb081a39c421d91650fc10c8627f84fd109d016e31b8511109605e45f388db0ce614149ec88dd189e178c2ef904711a6112c252862d1e5240fc08b81270f7a1f1c3e187470e9e1dac3b8839707ca116c25287d9064211441938fe9097a21cc8e988b71fea198c197805b2091313e42588db0a0a19cc5f381790c6e144462788d3218e230420392d32895313e42588db0a0a2f9c0bc86370a9e14f422584570c5a134c31f903f11821f143d08c4f1c7a474c74083151cad4f6646d851121261d443e788c11e4a431c34693c58c5a234a627d22d0ff61054815887297cf18dc5f3881f10960c9419488db0ce64474469850b278a313c3e386fb225e409c049810f231a0f62627c84b0a0a19cc3468c4f0c464f629e2c8db064a0ca42a5853d278a17441eb53c58a0a100421c91d3116e03cc259832506520f7c2e1868f0f8e1d3c7fa806310e52f9e42581790a9614f4460850311b6173c2e384d318060c545f35169821e047c77a88d491633c947828179031a047c8b488d490db13e43c08f05064a230c8149321204e188c45f810f08da12dc45886eb10d94b6e32c937ea1e3210c47788b500be43c274bc0b31d2d48e646b862d11bd443e31688b8a033443c80c52378a0a45ee81386fd0f923cf2861d1ab2176430a733ce810a6239ba691c325246e206c7408d2308b2399a269c6730a220e4c269516580e2017c62a50ed9b6e37b41108e5e989f14143398325065240fc347862d0b86313c46950c78a1648fa823c451064e12e47f4501d897a3fa274bc4b305aa3a5a80bc093225d3fae15792469f1b1e248aa92469eff1a34792901c9e9f3ffc798c1571f19383e12181a49a9705e427c8f0d1a7b025c7f54c3580ba30d263ec82700be22e2467c17b2541233663e8d4b1a7a087c63648c99c1e4f12459c17b02f220aa238c411118a237c459885102f2431c8b684712359231e3118f3c87d705241f548b38cee19cc46f48838a120f7a437c1771e9e3fc241fc4a725b520660918d048c6f233431b854f0a7a20fc8b287811d5a3cc41668819118e18fc8238fdf11060c047bf4819a2ca1e04792883f1166232427b8451064e21bc441862f252a206477c84b91fd2233a437d01710de206280bc637224e48fa437cf3105aa21ba798d1650f061dc431b9017118e43b4311862f11063cc41928637224e3d5a8b2c83f1166097446450ed8cca166c4375017907e18dc2a78457208e405c094811f1106206418082df04c6441a823c8b3119212ac0879420a02f22cc4648d6589565082459c83f001600740d78819202e22cc441923b027618bc66dc2d322f6342a459c1af103218dc180826305b205f487682c310de227616a82531ba51916283923e8c6f233432288c90c6e206441f84f9113a0c94986902926421e0431188c71e0a409c087846d096e22cc375886e8c6f233432288c90c6e220c44e8325264240a446386230e5712e48234645835e206444e883f0c8a231c46690171e51191641f889d064a491c31188cd207e1f0c3b88fef10dd18de44e854f0a7a09cc31b88c70c820c9492388c922ce233231bc4a5003a153c1398271113a233427e867328c618dc13984570c8a18d466d81c5107e04a4395916505a623240d7881899b7336c91c827704f63592a31c89d119a19cc25282dd25b62062930c51d02ae498280bc325021e047c3c488c689bf139426f849c9b3312a480b487790ee0b544144c7d98fa08a41118d9898fb322410e8c7ca8c318b4a22521b89f2486a845c2d32115517e25982d31f9951762848532a88f0524a23545b81e602aa966d2cd0f0151662da8f58a6f313e46d2847f0f19433e233811d219d0e662148760869f0d341a78398a33b1bcc8b544a3894616649bc4d099c223422880c4110bca4402860c34d081a17948ce90728f671d6486046bd80be16642138f830f661ed475c8ee90d79515e0f48dd8a8ab0b5461e54538d5a4392a28c4eb07ad513e08e8f22a89b195413782c4a887510c9dd4ea981324eec7548188a08f04dc23640438086411a92fc65924bd3d1618092ef04c60b647a287cca1e3102487847518ce2193c2038393212617943a890a089a7134c8b6544b8f7a45b23a8c7510f9d3c7627f84b11e3a1172265d1a10dc2132c877544982ee0e8e1d18fb89eeb12c47ba51a5a34a454aa23c4b120db017c836544582ee1a4aa21cea922d50be617c82fea8830ab48dd4f4d9e9a0592848c03521213e267a68f88a76b009c9da41ff9b1607fc6c2543f83321dfc23b8522a213006400e8187221150f605890ac9d2f01740bd8e96a87746ec8d381cc80ef13fc03b45bb8a0616ea7e6c17702923f321e0c03f07811c7603e83e70e3a0852371c35d0b4d157e0dc807d00921ac2095c4590abe040409585cd0dc550e625c8f56a7fb00cc9fe5437806603c486b543586ca009c2e593d4a867142c8d353fda7fa0292772c0811dc9191e2a48646a8630a9c8db4c4b8d8e312c1c7542fa85e026c04e88e0a85f23ac04b8982a85b010415581cca85723ec3178908a79f4ac42eb53bd83c64ef235ed3cf0d79480e2e0846c8ec313e40bc809724051c1638487d70e0a1d7405985e50ec1469e02291a681bf) (ReplayFast.packedGroup 6 0x32623e8c411095622a427b85230f0220d4220cf2512c902fe053805b0c6e1f4408787e5113212bc206844103621fc484f80be8883016c22087e580b620d43e8810f014e016c31b81770fca3a74921889b0fe210241d147e5814e1f44087805b0c6e229c208936a8fa3016c05381950c6e1f4445384ab082220d49d8877f1d8e1d643f2885910c248b43f88321216a176c87288ae90c33bd44518835102606cc08f84391a3d216602d87d10883229c41a84f90c6e104444c8e3d0b3239c422381ad0882204a3f2c4ab106a4ec43c08f0502ee1b9444d47d180b620d402d83250f12228c2a7853d115218fc3168d2b023e02fe0d78812814f016c05f87e5014e06ac45340bf90b2029c42587d1103e1f94005854f003a14f446d80bf11a618fc09e862d023e445466d888c817f1f9405f87e510b2029c46d884b0fa2207c005801d00261fec88a888d247604ec433811d0c5e22dc038805f182521660d587e490a7209c3ff884f11aa230c45c8c7d08120d341968f1c87cb002c00e813d0c6e209c3ff884f11aa105408f83e48fb33a1c4298e688fa3069c3f2475b8eb61f4486040a78fca069c3ec805b014e2264409883509f21106375886a814f44540538f1f10b221844458843252a2352053c1a90fb2147c192800b003a00640ab8fc3222a48ec432813b091211bc28588bd0882029c4a3831506363f5c8c749478a7a002c0e98cb51cf6347c6bd828723710ac67ab82b108d1237614c829b08dd22ce91d885b827611ba3ecc85b0fb23c7c433c4b710c91f6688a87d890b71f6442d84b7222a2196192800b003a04ec91d846c90b71f6442d8861108613e488a888b023a49fa430c4ab10ba4d7488a883290b71f6442cc827100a206c255924d222a203a3ecc4ab00b6204c42c885b0fb2228a42ec11f20a9216e45484b7106a119c3c08f2524c219649c588ae8fb31f6482a485980b6216c02d885890b7188c19284b71eb611b441a889b021e06a475487f090b3228c31688a890ab18b43c3485388b234a2415d10f1169201e13182d9220d1f963f2863710b6218420884ab00b62164779886710ca13dc79a90928fcb20ac42d886100b6216443286af0fca201c94a8f4510a91f9642d805b10b21abc977885b0c6e218420884ab09f2148c3c287a10bb606b43f2902b10a5216e432832511ba217c92387890a9e14f4320829d0552016c42c83011056141431b854b0a8a22c443385f50bca251c459885d2402216a458c6ad116205f411a831e928f191440384b3064a491c31185070652193c33890930f9e1f4479287710d12198c2e1859907ae10dc42d48dd9056219402d88591f5e219c83c81af100d22ce42e882b0016006492184070fca029c04c8cbb0a6232ca458c6ad1d3d13d62e8924488f733342988cd0880b101427a847508f6148c85d8f42910708241018c1690eb05dc3bb48738952430a436c4f523e11f6608f88348e9f3c5c3c0447388b2344a190c4f902ee104c0598473236250fa02dc6370016153c00e80190a7a004c02d851f09560c84208884f09ee148c3bf8f3302ba21443a79047245e210431f84bd0c5a38f48f58e6f035a111a3a7c84f095613dc29187830ee2002c00e8019002620143a788410c5a3fbc416474f900a213c25584f70a461e0c3b8874f105a0c947f786eb0c46506c41c474f900a12ac42784f70a461e0c087882d0b360b5489c45a189f23f42190c32100b613e431b84ab0822148c3c08f251e0a16849c384f902f2209c7e888d48b4318dc02d832109f212ac20885230f023c942d0874f22da21b440b474f89f212ac20885230f061dc43c08f0502f20c94413818d021e1d3c25b887525ae11b22f1c2d526f1168627c84ab0822148c3c08f0502f2168441385e303191d3e45c86eb10e9178e28584f90956104429187830e9645a445c85991b32058497245a189f21436255852308e31e047929386864318dc02d84f909561044291877f1e6605743c08f250642237c238903f218e48e2190c1ad00b618dc208851f08a20c9c190901d088d0c8627c84ab0a461e047928f0502f20c8429e83250a96063c04985d107b50c860bc8321247e14348b588c3264222fa286c7ff22da1fda190c51f208e14320aec6772109016e02d82e10c6e002c00e8019002605740d783210bc6210442786730b4206ac35688b310560cbc0d8883b0fc214041f545a18a0e145c228801d003216822f1c15d0bc623543a7851705c2114400e80190a0e16862d081ab030d1d3e2f1863702ba06bc192800b003a006400981ab0d5a219446a8789248e04ec15781b10ffe033489a45e382ba06bc1908325065214142ef85e30e023c1479288b1225e45b42e18093110622fa2f1c1ab10be0b8431b88cf0362251a2efc789248e0ec60878623246d0c86192881b100a1e249238179021e188c413903f0a0a3ce20aec6370016153c00e853d0896115c0d7813d06420ec4339862d0c7e05744028179207e134c3de88171e66421441486ad1d3a38f4691415d88ae153c29e83b10c7e18b4339800b003a06bc09e84a50c6e44742ef85e30d5a21442f28f9302ba410c0d5882a8bc7152c29e832f1076173c7b245df8c5a1d9469586ad10a10ec60058457003a06bc09e8637109e209c08f85df248638f445c8599081a0ec468d843b1185177e31b80190026)))) (q (q (q (ReplayFast.packedGroup 6 0x4e52400c4af20bd1ffe2118f6a8ff7144496945ef8bde43923fbc50b26391fd625990aa8fd3061475e44a989524d5a3f3c65b1e551f96285907e8fbb00c419a47d78d2e3e3ca0147d1883e47123aac5030eaa133c266933522d51d562818099076a4bcc3aa84d10f8a1a3a3b1c14920d91d760bb93148ea3079416447098066435a310c6830c411c1ea2092028c8f010415281cc8687142c1a14209a1d238320ffc1ff0c8e307c10482071849191e0ff8c211b0a082c6c541ff83fe191c0f881f31875191e0ff8c2b03f237620ffc1ef03ee07d461841e783fe079c9df81ef03ee35320ffc64703fe07ec1018d868c8f34bc69682091a61079e0f381ed28ad191661e81eb1acd18de29c86468a8b073c0e68539000a086a1add42f06b50df694388f10836275a1bbc40925010d6e6458c6f045632c2196ccb51cee08bc6bd41d98d720762154c5f3281d02fe2f980cb208a503c34f90fc814f0f7c1ee844706fa3ac202dc15105ba196402d8b57097a029c18e80bf06a6137c97f40bf8cb205444b9851b16e6105457382d104ae166c6ec8dd7178a0dda053c4bd05ba19640a882c5285225cc139819521ca25c44b7858d001e00540848353217e2dcc066835b15ce02cc20a82d11985016e32c81512852297c0bb89730a360d74257805b0d4a13947d88b7721fe12e49de405b85ba16641ae831d15ce169c16892c080270cb40d6805b2476191415480bf014e065431b80190026033438388db0ff62234059862f0a8a3352383c25d0efe1c1c38487ff1f8a1fa2384c5e506411c1e46f889310024e147e0405b80b60cb4382c2df0602002c2a7853d224e098c91f863f03a20ad2322c32d035a02fc32284f900b61a0419680a70c6e3f3c3828eaf0e0e411c477470789f21f92382c7e50fd1191602d8ef30552236c19680a700b6065431b8019002606b406687fb016615147e7888c8a8b09cc317923b062a3322197c671266d0cb615480a7017e016c005854f003a0cb409e847b065d13d69e288da88f70c04403432fa2a23c7c197847b11a6235444584f9219d11ee42e8ffb11190cbe40f881b1d5e203a196c2a9065a0cba1f2c50b20990cbe05381950365044608886b6865b0cb41978f4500b50cbe02d832d05520c94005801d0a7a48ec09d886508de122425b850b211e42c471e843f239209649248e751cd60c6c3308e36865b0aa42a58325001600742a2853d0d5e17d4196923b0276219423784b70a1638f421f91c90b9e39c473b85f71cf10cb615486af00b609641808952855306c42a7853d065a1904192863f0f120a7408782a900b60c043228623014e065431b854b0032151400980cd116217d419783e5016610546678cc30bca21da1f2c7ff0fba200433884b30bca3e4c16a87e6865f152c2a285f5017e029c0098195003203340bb863700161004197843700e20f943fa8801095e16643ad864f26590f9605983e50746179463e8c0e87cb22ec41483b3895e21821d1c0b312521c1423e90ee865f100405f80a702ee18dc1978149074643bca2487091186219c46287d720e90e8e28887ff0fee20042828750865f05dc3ee83a3102d0cb6192924700b60cb4921832f1f5e06bc1f2432f8c6e029c02d80bf065a0cbc3168013032a006492180cd0a9615147d781af0bea0ecc4008f1110510ece31683b320f21f721d9c0b30bca334a197d243064a491c0bb88ef082a3ebc0d788d710361c14950432d814e02fc31b81af064a491c1968815105622d478881b10fe90cb61929247065a0cbc78f91710b3210341d988bf1036052423d906d123111ee2a5853d09e90ece3168827023e21840d887fe865f38f42cc8858865b0c94923917108f60cbc201800b064a491c00e813d065a0ecc68c80990362047c3ee447b874a0cbc31681b110a50cbe40d81b121e102fe197884b036202fc41d863708f620e4201834d014e0cbc42581af100a052425981950a22002c00c8013019a1f8403880b300be1e4c32f8b7f0dc111ee197884b017e20ec42780a7032a18dc2a580190a7a004c2e79243080e171c06687e1016611ea197c637017e016c41d84ab109e4a4c3c08f250b8e21b4428868b0c5e3d1441940bf814e065405f832f036602fc42586370822213c05f884b065e1d74311862d10863d6c38388388ebb02fc42580a7065e2014255870710721d7442782cd05b249d491d88331eb61d8a3aec4392482153c29e863f1c760b544164707909e201427b86eb10590cbe05f90c7035a213c0098019003a002c420862d1096029c31b87e1261a02cc209877f21ba3c2a05fc1af109e029c31b854b0a8a201419784b302921ab442885f50ce2421405f87d30faa490c3ae87070fc210543e848678bca2312430c40f213d21662068e668dff42e437f4835a59a4a4a3f2c6590d35038604b80e08fa342d43f043578b36094c30840bf9c7a14448f5885110721794327834d0eb62ff4370405b814e02fc02d81950a96153c34386af0a2e14b4884405b80b618dc05380bf0d5a229c20884ab115213dc29187830ee21e04792877f1d8e20d40bb87d1035a1fc42638357270a43bc44d847f218e3e6431688a28fa31ab445388350636104425588a909ee148c3c08ead0a360654192854b0a8a14f44098f9f11461f4433791090a16226c2e79145012621ac2d182d50b36) (ReplayFast.packedGroup 6 0x2da45548431091612dc0d28b570162017ca018fe302c510c635185db0cfa13a427284db0a363b642c5934306820f7c0499187031204ec379810502a61d6424e80b120c90fc60ad86a30d420fac33e84db0a3610c425a87a311a6162c29b9343172a0fc48e08341172d0fc608e86a31736140c7de86f71ece0fc425982d31fe206ac54f43f187e2137c0a3896e973717cc5b04b9589b610c425a815b0cfa234c2c593430a6e1a8438086a30bb60fac337851b07c62d1c6298b7f172e06ac0d88b94972f12d427484e509b63a741ef91870276003c08290e6972b2a6434e896096ff05e428187fb0de63ef234ec14902f246c434e86f309863ef25a3c53709ca136c8c88f57001e041419e90e68b17136c7e988650d4619f43208f632322162c08284de886306c41f58701168e06ac2188167094e23ba218c179023a1a845bf8b971d3a10c45ca8b71154a51245b24b9782f22d545cac4a71f612dfe0bc84b116fe2e0e7d88aa496ff05e408e814907663dd43748f0512da45da5a3c15b027e0474688830d05a6341a380c3eb01821a8426d84010e022d1c3d18533093e06c420a8166968f100433f84e9081a101c5ab8b69168e1c0c5bb4b47a8223b9c7ad470181821a8438089718be62dca4b7c2d3233d1c0e25391248e0310041f584db0f4614cc243849f097610040bc811d09d206ac0d8816712de0fe40588701084e2a42380c14903321c043818f051ece062406d816492df109c5a7416782f23ec447740c187d603040b3494789f2364a0b3c5f3095a0474340894712de2cdc2088f0d0f063d9c0b382cf158d25be1698d54928f1a04276814702920694545896f24350fb6214894a818302c42ed8681128e03044b78f0d24361dfc59b894b1d8e1d641f783ed08fa133c0cc81a9151525be25684f90d0210444b78b368183251c25684f90d0203044b7d0db1f79030605884ad12960304545814920ad251e05885f30bb610a4256811d0d023c3490d877f0f062cdc3ac8f6707de11f4169816687d728b41f58a7f128e24f40d389c103562c743408af70852352a4a3c3eb035229fa1f5ca2d07d62c0c4a38971138225bc0d88b1c92e306b44a3c3eb160628b449e894712e206bc58e88df084a1dfc32c90ff26fe2c4a4b8c93d16061a0457b86ad163a108c3b04947945a0fac58189c1128e1ab458e896f89f21bac55d494787d62c0c4e084b1127a017c0a4868115ee2244589840f069a02cc46787930cbe4682448c65921fd0fae3408af7145a05e433784db11221ab474e84bb087a06bc5858533127a270428183eb08622c4a448ca2d0d0219f427284db163a224434f825d0f161b7c4b7893d0852251c4e084bd02a20b74162903115764af458982571d6202cc781496f8cfa136c0d689c1128f052455d82d526f2448c0878b19125312dc76c4891945a2c7427c868115ee05e444788910cfa13a433784db0cb2439487f85db1e8e2c4c25583210822149449e877f0ff62c2c21c833907ae47a492b838892334ddc58948df89f21cea46bc2771a2d23568b38a0891a712d476c416f82a24af40b782c4918b4af477e48c389723b6245fc50502f244dc81f48bd8a0a19bc26d8f051e4a0634809868c91774af416548b7a57a05bc77e48b1a6721752451c45527992166216839b210640da40fc2db02e50ebe229844f0c7d0a7e1d78be284c30a7c10f889310b222d4114829f04c2207a14fc29f116d11465f28bd70cc22fba14fc451043e224c156829f1146444c4588bfa91732e84600845917ed22c6600866117b5228e228826117fd114612988b1116e0ab414f921f045a120c2488173012611442278ba117062fdc60088a317b522de458826117d217ec5f648b58ace3b52458c21f115f444c449481f976217fc5d64721845a2fa2228c4e3089e135c7668ecf06f60f72130c45104c208a45cd4261843e224c120826083e707cc820426188a2087c4498261047e08a45d2426188a2087c44988af038209841148bad103e2162130c2730e420a34151826104522e52130c229174e09845d9472184522ea2228c721053e0a9c147821f112607042de845104e6090411f8bd117de2e7c5f28b9904c22eea390c21f112607042de8451116209cc2298b9d17b22f5c93282ad048208fc5e78bdd172e2ee4130c10103e64104390826088a3114c22885830ada1552458c2cd043e224c457c48f092222a611f82c8914f16c4773409184860242163c48f09220b1a451c45902c226b244dc48f09220b1240fc58311350d961b2881e9127224c5de489b88a611442b390f89133012406a806491270c545e0488b80764f7a0a0c16d028121de5cf8161170121b6241929e90d7379c64382271b2d219e9918c79043e36a2430d3231bb5217642e8229045a087c69f485d90ba31c410e8c7e90bb08841158c6490b308a41168bae90a70a0c70f43ad875a108420e8954875b253c2148b4687570eac73b83ad19710eae1d583af196921463b88f672011210e7db915919ba0a0c68a48418046036c032413d821204f2416d2350a5120ae0c090f4905313dc2558f3520e9038612a80e086670d94199481f804e4f523d2c41f0f49206e250885c86ef14041bb481782a250a222ec4a708b91f762b287dc902b129c9b246198c3230ba407c4f927d110d621a8012900f40840094805864a)) (q (ReplayFast.packedGroup 6 0x19f4469810f03621a042748ff10dce1bb43628ec71d721edc0a39399203602c447e80b3100228d47508a30828f136c33e88d3021e0b4c2598ff10dce052402d862f0d5a1e8c20081b10d023ed432586a9028e23f49bf85f31469051e26d867d11a6043c02d862f05a612cc7f886e90e4a0a2417184db0cfa234c08784b31fe21ba4792805b0d161ab40a48fb50c961aa436287b70cca1a040a392a5047e36aa0a3c6ad062e0c343028dec8247016c33e84db0246075c1f589fd028e4b949cd8a23021e24a21f5c05b03ae048c27b867d0d0213b426d8167257a3b6425b8a230dd6283a0b3c1570cb2059c162831b21c9075e02d81638c5e4c12091c05b024628a4316930d0f061dc47f78a0e828f0b54507412380b61a048b3935d146d016e1f5805b03ae262c169814707de29141f88a5f07e604fc3218a5b024618d40b143f389b64b921f8c05b143a0fbc522859f03ae262c1f584b30d5a06ac8728a0b07e206c43d1890908021d8c2f98a5487e32874522859f131604fc3218a5b024618d42d38d2087df016c0a38a1d07d6075c4c582d309b60fbc09f864314b6048c31a816314be1ab421e8909062e095c67b4163943a45342798f130eda11fc18b86c50cd233dc105816287df016c0a38a1d07d6075c4c582d30d0228ec33e84db096e3b6408783f114be0fbc5268f5b0c46436421c890900ba402c7f743f1835606c4a0f8a0b12123a5c52a43ef8966166c9af91aa828f0fac02d81d713160b4c25986590cfa1a0427484db07de1ab452f935d14b64b9452284b707e23b64526810f257a46ac1628783028e44ca1f8cef5066e3d6c95e86410ad215bc1f843ef8cb219f434092a507d6016c0eb898b05a6213442784e909b643942c6918307de190c2ba85690ade0fc495e8ed911a612dc52f92e514890fc61628fbb0916055476c813b230e1ebc1ef838b149a29142cc8c9887df016c32c81d713160fac26d83ef058a122c0aa9191027e0c8452d43ef80b6213442786590cfa1a0495290e50b1a460c1f581d713160b4c26d92bd0642296c23785791ace4ee41438d0c86430b4c09186351a15075e02d81ad1212075c0d78a5f034e282c87285db041f17cc2638a5483af016c34083eb0cfa136c16e8efd257a230c3218a5b0c6a06b418e8315121237ac12b8a1c80b70c840d3832103ae0fac02d820f02ee19f434084db21ca1a7c356815105ba0b1495e88c322e62dda107c1af1551075e1f581d7041e0c821f4c56b0ad23d5a107c4ab0d022a2c0bc867d09b619640a882dd058a4af44618b8283af0c8402d83eb0cfa1a0426d865902a20b7440b82c503ae096c95e88c309564ec43c08ead041e3f7c59d420f89564ec43c187190ee21e04782877f0e5e3b1c0bb84f90cde0b9c791896d04222b8c1688da50b364bc423f82870332083c058824f04910c861f783e906420fac169868109f20474233878d0f0205247828fbd15150fbe1f483eb0642047402d868109d20fbc59f8aa902f2052487282d30e0625bc5bb86e91e0a06340c4880f012606cc18a831b063a1f947178dd30bfe169c71543ef80b6514a1f4c32107d6016c34082d3023a19f4872869f02ae0c5418d82c5257a3412190c3eb00b60c844cf81ab13ea1a044e781a9072b0e6447943218d02273c0bc867d09d2136ca2989f509f20c844f586591d5e12ac12e89f10efe1e043c18ec71e0a1dc493d8f231da6043c4ec8ed90b32121c9b383ff08fe02c49f1432189f21a044e781790cfa136c2558fb113e21494208878326d6043c76c84b7018327643ff82d11361016e1f5867d0d02136c35180c107d2016c4e789f502f213e42558321133e3ec44f883950be627ac208936b0a46043c3c18ed9091612dc16289d9059a1ffa1cac681139e05e4255899f1f6227c433e84db04b63a6495e80ff1db212dc4ec83ed095613e42878681139e05e44118827104a20842ed867d0cde102c1a6936b0a4604943bf87810f061cbc3ac8f051d260b9c1f79251031e01ec0cb80b709920e5435d86e11e8e194432685570ee90fb62f989ea864303041f4805b13ea12ac27c8681139e05e41f58823104e1a842ed867d09d2136c1908e99257a06a40a988f301623ec44f88ed9096e276446f877f0f021d647829403031e45ac4f5809313c617bc1f9834107b10c8635184ed02cf055c70782ca80b70fa41f581a7035a059c02d8aa882cf06b40d385db0d020fc40b383ed02522a94190917687db1a040b384f908620fb47918aa487db13e43408167086212ac24e878f07da412a24ecf23268d10c62558f050f0210a42914167929623bc250816687e31a8c33e868109b605bc46143e989b619f41f580c1035e0fc40d883e911e50fc6087812911a627c21f4c6a1035e030435190ff13d61a044e7817907d606ac4cf85db12ba1054379944912da06244f189f1012612d434e40c18d461a842ed83eb0d02047406083e9167e06ac545814921fe2cdc4b786e7036225744a543e981820fc4380817907d6047435186a10bb613a425982d31f622ddc2188973093a2aa47f886e70dd243fc3ac8f0516e63ef40c484c3101e024c1f487e5069a2d5a34ec6a30cfa13a426d851b1db2162c9a18b4718a60f7a24ec1a912e510c61f880c112e20fc4060817909660fac7d88b7705a61c0408e815b0bb613b43378b7f0d3a) (ReplayFast.packedGroup 6 0x48c33e84e909b60d3c77a8f5b066e043c31186410ade0e021a7c05b02e201fc26d80a70bde1c0c091800f0cfa19fc272851b069e121c244848b096a2c042cc83f1081611bc1a085551e8e07941b985928817016c2598123001e19f434084ed021e4af49cb933b02ce29f21f8c623251e11321a7c05b001e048c33e84e909b63b64087834f0c4619042b784650703426c45f434f8d0219f426d8ed9257a029c2f787030cfe139428d91911eae04141a08f9107e105c603f80a7001e016c09181790cfa1a0427284db0a3626fc35688d3036212d43d188e50802177c0a38465137219947ad91c1020a1964263407f814e003c02d812302f20e04255816f137201fc4db8f5b096e43640b8843911c901fe053805b0246003c255816f13722034404850f02f2141427684e90cde136c290859908461dfc3c087831e0a3c943a58f3d0d1e18ac31285c30b8a405c1ef832b06d211f423c834d0e8e26ec1a780bf00fe4f8c4c84381801e016c09184ad02f2141433784db0816119c0b784b70f021e0c7828f250e963d9c813818f1e7a1a3c08780930c46170c1c086e115f50e0626d846f0912121c274880507ba07942f883810b251c0e0538123001e016c33e84db26c61c0c405911d110e3b64244848b26a11c0e0539363037a070c33e84db0cb24d44a0a848b1db2190c1868e1a851318bc16982888e0326fc88e8b168ddb043c499842327064b92370c423275e4b92362c1790a0a4bf481f469f90864af4464469d960e3e744dc4669a81629b431782d10b361132332c4b52321194672491c71c3919368a48f968bdf007400583251165167e55b8a6528c2268a2c5d16713dd15ae8a88fcc8a4f26fc99089bc898f12d446993bd117512760bc9172889b49cc81f4171885205c2220cd6704ee35720b7c41d235a45b2053c05b001e048c337816f1f8205bc05381ad09b606bc33e8441089a230c32190e311de18bc2108427082a398c5b18b5316de1a849ba416f814e10040d681af02de24ec2268421084e10545848b01162243649ba8f5b0d424574731416f89ca108c2148411126624dc25e83531fd1029e0b780a7089b0c4418a830d035a06bc282867d09b611347d3862f088249543e188c30ee24bc4570444d8cfa1a0426d844d118a230a226c64322ba4a9c70640a782de0c5418681ad09b606bc0bc85050cfa13a433785270f023c14792818d031e3cf4347916d021e024c2e188c30c5e4c84583815121ca17cc05344418cfa1a0445b41718a0a149c45e878082df05bc32c815105ba501c164416f89b606bc0d6869f063619f40d3817108820c74337816f1e164c349b58781021e3c14461912f012e0de20b7c4db035e06b449d867d0d0205bc94b88c30c8645746f544418cfa1a0426d816f1186190c871862f22ce10c671882d115c105c60bc850509b611040878171204e0ecc21844419186190c2208a7d22b640a2220d3471a2a04a48b38aa2886319bc53e92051e161e0445e915a881722f48bc43f3800a41c21f8c55507d7163c16543b38dfa1f247d341478a0a45ac2e380992199048e02d800f0d0219bc091814715ea058e25593b108821e020a3c681001e016c33e84db0d5a06ac0d78a73136a05240b181b1028e24c437b8f671fda2aba0b1c9b5027e190c579862d023e34aa0a3c177096a234c0d887a3021e24c47dc8aef086e470457683b315e1048e02d800f0a0a19f4340866f09b6058c09181a7035e2a2431781770d1a1f1c37d876b1fbe2ce47cd88c28247058c28286810cde18bc34687c70f861bec774876b0ee23f7c0918147023a421a0a3c9cd0356264a091c5050cfa1a0426d945f02ee27344e58f9b11a5003e34083eb1442016c091897f028e28e431781a713fe19f433784e509b619640a882dd1dfa3a6495e800f002a230c32183f1146212f40d6903111fa28d40668a1101660b4466243f18c5e13dc793852087d70fac0d683f311f6051c5158833106220bc1f8805b0cfa19fc34084db09564c343c087830f0a1dc43a587a10cb2205c0b781e51186283c2aa8a290b36095c21485570c5a11343bc92590cc6184c3088fa5005e194432685ab0e890fce1f5805b028e19f434084db0cb20b740b788c30c86102c18a91670c5e0fcc718440b87d60b7434088170606501a1f9c2d114350fc61f581a7028e016c46a89fc87d7048c02d897d028e05a68b38988828f1ab426d81af024625f402d868112fe06ac4bc90e50cb218bc33e851b036223840a386430a8619042ba856f096a234c3d1840102d21ef47d38501130647045cb4169a6fe17cc4c2414792fa0fac168897a8247051c0918a2b0d5a439432c81ab13fa052441988310d0228840ad805b0cfa136c28d90ff1e8e0fc425a88d303622d1c47d862302d2283a1f8c643145218b4507859b1fde3a043d685a724b23a74512414780b618bc169814707d60c6c18a8e30828f190c0918147035613b405f8a530352241c0ad867d0d02059c0ab825b1d324af40d28a1b000e463495784151869051e091805b028e286c2cd82d30c5e4c2433243ef9e4a4c4a0a3c1470c86016c169862f0d5a0fae9458e62828f056c16981470d5a1e8c200867d09b6234c25a90e50b160fa49a183eb1c6638fc72083110c0a49aa1f5c30d13f6075e2cd8e58828f0b4c259805b0c5e1ab43d1840109b6))) (q (q (ReplayFast.packedGroup 6 0x2176042885c91bf021410d471d8b5e1c7246ac6b90e65231e0bb81491f12062a462cdeb194e087c6da48bb9176374a45fc589049522ee67882771b9922de10f8ca890d72f245df821f171520ce4358833116e087c65248b79b6620ce116822118f520164028cd89017350c4198d528037002400d81428d47202c35148b3810a48a2351c6a31a8d221e0e382531a8d217601980ac81db03b47ea433990ba0ce23ebc5e50fad219e433821f044e33d2433cc5d04423182430c86710c121368d28f5680ef0c1403b4833843a08846c04831843a08a464047af8f5e354a19cc339106208bc69a483198ce089463b482f9aa6368411285de901748cc69c82211ac5201634e822119bd1ffe1158e1119fe3422220cd030882338a3f2c22b192609d464d4763812e1d8a13dc7e50ffe33bc13d8dca8fff0a0413a8cec8fcb351c8fc8cd88f6f005400380a48f5f36841118c8e8f1f382c3c6c22f191d195e32b8c888ec744ac0c7474d800a34da3a2c0851dd91ca663a8d53043e350a393c16d006a04ea143d3b9050e0a0c1428ce2850f34341438d668e4b14e429d903d043507562b681d48e3315dc87d470f941e094447d4703a85a359a380c22519e91a8e9188d948d3b33a4672822b19ad19a61698d0c8caf32ac1158c6c8c9b093c709822b045232e22f7c2551279177e18a83111c15171615391ba8b27168c36085928b3f0bbc61445938cae43522c5c05f14d115ae21491031d15137e2148612898f166456844bf8f8e1bec0c4449d8ad20e2a23ec041257a14ec0e94479885244ea231ce251ad2118c14182811c8e3b5c68744639c4a35a413a8e16885f2af453889b328be2baa0a7c14f085d11862308201040e3532230cdd903fa3582226c12908bd10f627b916d083a4322205c4210b8e01fa1dac39b20210ece20e8f7087031b84482433990ba353c6ce822319190afe28284210132171c03f916a851713e48068e8e851309d413c8d82827b04fc09e82b4838b141482841a386361e8a0b3c0230e1d048e2858518820b15b42d140c58026460c2fa40bf8ae60752053c4f927ce062203fc4cf09a23dbc1da405b82f24c4202ac63d1eb9003e276805b001e048c03f817100aa02fc145866f00b6003c09180a700fe015427680bf1f8217cc0b8928f03464dd4144405580aa05c403f80a70246003c02d867d0cde136c0828167018a0b3415f862f038a15ac33442bf818a0b3426d867d014e05c4082805500fe048c007805b0cde3b6425b82898c5e3c2c31782890517517c334428993ae166422640c58cfa041426d80c51252136c33e80a702e2059c03f8123001e016c33786430c5e0a249478d0b023a04a41c042898c5e4a540e2c74d0701059e24f8ed922a1031638180130cb219f434092a503ca3d8c08280c500aa05c403f80a70246003c02d84e90cde136c0b38ed909160b1412d81c5068211e41ef80f3088d071628281c5023a3ef437b8727051107167e081a393c249bc4d7416782f219348a5840b0b150416053813f0d0219f495e810f0cb2003c02d81230a0a136c08282c5091605548c8862322f50416053813f0d0219f495e810f018a1964009807f0e06016c1668105091612dc23084630596169c0f28f630af60714317807f001e016c09181790a0a1ca41454105814e04fc340867d257a196400987030cfe136c28d8105168e0afc340805b0246003c053867d257a136c09f867f0e06004c32c81050a362d1c311810f02ce024c45f4167818a19fc053868107e6086c34083031ba1041609f85550c8207948c881050595031633f85d10b86003c02d812302f21414062810f031a003c02d85050cde4cd2062c5c3001e016c282866f09b64a6499a817100fe029c091800f00b605e44b687770b15015603f867d0d0213b402a80c52332059c8728e99257a0c5418d80072282210a062c055034613b40d4816721ca4b8c74c8315018a001c05281cd18d5068e18e90e480ab004c03f8703024619f434086a11e8e3cc4120843d00aa46642b986511cc635d495e82871a2d0156798823b0d4210f402a8ded0c0e397a02ac05b001e048c0538171035219f438180131e8e3cc421e86a10346015403f850509d2136c729844506720f7c04983b3225d015635186a1088e015426f84bf08f22d24729447989d2136c8fa443d9e62090c35186810cfa0c34952440b88162a8c57082cf1f99102e5a5921a82e31ab444886ad0e06029c007805b024605e42828013017a05c4087813f03621e8c0c686fd0f92231c9239307067a110a0b8c1710d5a01fc053800f00b6048c33e862f09b6234c321838107e3047469543818a0a3e9c3e1877106e74bc44d6417180fe003c24e812280ff029c091805b00fe05c4293805b00fe029c0b889bd0c5a190c34086ad0606398a0b8c05b001e048c053807f02e205e426d811f06e61ab40d583f115fe16641c043f19d3a12ec21e869d0a6623bc20081468703167c2d382d51cb20c3471f40bd8cfa19fc7a380bc86e71c041a7d3ab08cd05c61a7817122221c021a7cf29137905c60d584b3223a29ec99d82d5156d01fe0b8807f001e016c091867d09b60d3c1b9916d0f8e1f0c37d8ee90ee2409c0878ed911a612dc580900915710dce0b884b300fe048c007805b0cfa136c58481ab11a629dc087933b05aa2aca1a7c05b001e) (ReplayFast.packedGroup 6 0x3f9c072424795b62d940d888ef04aa05e41238b8b1bda0c5c57292ad0cde2d9c4f88b0f15c52b964f98b0f15c92e2e0bc86ad0dea2d9c5bd4247836223bc12a824702f219dc1828b6703562a92535cb0f14d52b6e5b281b1035623bc56d8a5d0d5a3a745208599084e22445284b65874a046c52c8b6502f206b45c588ee848f091c7244b8b96ee2e0e3398b678a0a25947d4931496cb27bc52c8b77166619cc282896505b21f1c37d889f11de096444e8ae0961f0b54587831d1c652cce52c89ef027e190c9758b17023a345256dcadb130d2c3e12b940895b74a345034acd954a2d54a238b7094a3261c5038a41288e2942286ca0713362a9c83b8aa488ef27bc0d5899a88e329640d58a06851338cc68b8289050a3034731411b823622a423b88ef035a296c27b898708e2460223bca5b09ee10a42864475a1661dfc9c9847708ea3f1a4f3c4f92259058e339816293ab0b6c2e082bd0aea493a454c11b115206b44f348a9823613e432f88a913aa119c3c08f0515b62b3416c84670f063d9c3b887811e4a13e432f8259273a4e1c5b8841115c60b54804825316aa10e46eb4adb8cbe13e408d89d508ce1e047928947270e2c624eac8a90a3e45444ea89e7873223ba4eac9f10ce64e744f384110b9220b2454c4f91152119c3c08f0513aa2b3644f88ee9537193c9c049d588ce1e04792877f1e6613e40d489d5270e2dea514c89d15c9275633b8e9520e642142ed83fb153522a628f89f30cee3a544cd9151035223bc214825d0efe1e0c799874b20e642142ed89e707364dd406589d521521664566836e913f05e498a46f58cee19cc5bd4247863a377a08dc11b0dea28dc28f81a7140e06b447784ab27261e0c3c287710f42091c52e88a909ee296a123c6950c9e091c3318a5b0d5e18bc7978a288deb046c37a8ac31676166c0d688ef10bf10a498687850fcf1e849bd46f58236069c0a882dd282a227c42f86f504c60c040968f3f27120b143f38217043219542aa801f0266072c15946f5834e13e453d8aa5035a23bc98680971f821e0426886f488f7007c099847a913f06b444f88ee91531a0432c92ef0d36176c2f98adb085240aa1ffc3ff0025227e12e87811e0a13e43ae411b823628dc52d8987095a4c0c3c18771113e2974450cf4514b628a43178fef1431227e4c38a5b0a3e1a541b9c7bf110a28a2123c59b1431046e1b984f9048e046c23387831ece06a44778ac308ff3fb423f938090eb10449e1411b848e2cec1b984ad0a3e197c543814908ce3db482b87811e0a21d459e83090e6606cc450889f0cbe4e7408d8b3290eb119c3bf851f03663ccc83a85db07f6424c599424786e621d488a8157027e091c587865925de3bcc18a831b1152504a587cb1b252a2dea123c1a911de3f0c0ca869523f6119c3bf8f33048e2d9483b9093161d2d9628f86af16c9091e233877f1e660b3418d8317061a193c5b3867120a61a5c18385db0e66091c35c823d1bda364412881da96cf12b427c8b1917162b8a5b2cb19023a19a243ac51f10ea3cbc444cf450d5d22163578f2e90eb0dcc23387811e0a1dfc7638b471112221453d8f6d20b62d9443a830925de1ccc2f98b0f023702dc05a8f230223046c0884b6588ce2d1c58c8b638f023c945aec67112c92d1e23384f9168e04743c18f6726e52d1e5529347219d21d65bd8aa710ea2c6a583c31d19e10dce4e589f106e606047e18b0713e63bcc595c3151d352c1e1b991150ce23f044de437393360dcc4de82631e8a0b6418089f30ce2147c8a893b11e161e043118f0526820ada1b9c51f22a24ec43c187710c5e0dca56ac0a11ff92a5698a8a4989a225924efc31b1bd9197e5838a95034e277c5248b4716c6119c3bf8f3315aa2cac0ab81a90cbe2d9c33b864f0d2e176c0ae8b5d0196462c8b14b07968e2d8c32f8b6715aa2cac74a8a4895ab292432f8b67168e2d945ca8b8305ba0b6456a9151203e2c1a5cac65f16ce2d943388b4716c60c045ca4b838cbe2d9c5b28671168e2d8c5c18b959f822c1a5c1cb951e7e1f344778a4904622b54055809717052e565b28b4716c64fac524865f16ce06a40d68a9513be05dc8c087811e0a3c943bb8b0706020b64131938b1f163c8a5c5c11d00ba403a5c1c251190d197e5c18a95172a277c5b2865f17163d145954b9597162cac5ca8fcf160d2e565b28b4716c64c343c187710c5e4bc456a4b8397062cac5c5cb65168e50345b14b839706069c4ef4b83949206045a38b6316ca4a54583830121ed2d1e5a38a4915aa033c5b282570baa02ac2e48097191a1e4e1888ca48cbf2924a2f8b06899702cc0a485150962017c207834d0f26197c2654b7f82f219cc99b4b4b82ee1f1c37d916b168f06c44774aff9da20ac257dc5090a312bd63c483c70f452bce0e181bd1c352ae66228d75040a396255bcca91cbe29b61138db692db35cc6f58229194d235e4b68d6c90a729b446b822b10a529b613a827918e509f613e8e151aba0a0c71148d798d235141168d588513235c70e427d8512359c13e8e42935f31746038161190926b610f8db0935337b445bc8b71b6d07ee0fd8d671aa6081c60e41fb935230f40fd8c3293530804875496d9b5e08746f149339b6e4b646f643f7864e0ca41fb80129253374c64b822d1c5909a6134879690e7269c4d588731351)) (q (ReplayFast.packedGroup 6 0x4c05d48a185d20b122f4c09d12bd179e2f385e907e90396072889e90b3142442c4815885a1922349c4ff0d2512fe04b84bf12c91a4e349904f10291f461198db688bf44fc22f42cb8a1210b481b428d851a0b2a377c6590ddd0ef61de83cb09dd1eae2f980131e8d1bd61008d488a1b3ea43454477825245f221dd32f164a4cbc2068b348863089c173442188765172197c95d0f550afe213875b0e96046e259805f1f7d016e286805b14b60afc477811b0cbe171c2ea80ab0136329215fc8ef00b6296c08d865f0b8e175423b80ab013609541898c8c828f1954162405b80b60cbc0d3811b0cbe140c28688ef01324eec3c08f0526a60afc552405b80b60cbc08d865f035e06b45bb86af11de0264450405b80b60cbc08d865f1f5e3f3c5bb8b1724de2b8202dc05b034e0cba02dc11b0cbe143447786f500b610840a38b3a80b7046c32f850d11de10c402d8aa4886314343e886f50236197c21888ee930f3c5483447d1865e06bc37a811b0cbe14344778099130e2ddc5528b7b095619649b88ae316e2095c93e80b10fa1261e477865f0dea016c59c841d028d14360d6832e86e70b7477e432f865e06ac1b98a0713e623bc4c3832f13361ab4286499b86e6046c23b450d8a1a297223bc8ef14b6197c04d88a086e70dcc0d5832e86e70cbc1b9899b036227c4477811b0cbe10840bb814686e727cc477811b0cbe0dcc1978a19154a05247ee8b71139611dc5bd49cb8d5a272a50cc9f311de046c1d9865e939717cc74f4431a16646721b9c32f035610c44cd89cb13e2046c32f916d0f7a3ccc83483728deb05dc0bc8a868863046c32f8373086227cc477805b0dea2a1a4f9c1b1065d10c659d928d15490dce197811b0cbe0dcc35681b111de026421891a89143197c2ea80ab0dcb171c65c443191de046c32f83110dc90dce59e8b7b154e2d2c8b6432f865e261c52c811b0cbe12b48d58a5b086222841b98a5c91431e0c3b888a093df0b3c79049bda2c61112372c5d50156172c12a8c8c8767171c2108754865f0cbc218811b0cbe06a44779115076626f44f789f127761e04782916b09a23f021d9c11b08620cbc88a865f035223bc1d986e51632047475446e5835223bc41693ba876710c419791fb023606a4477865f16ee2dbc20485cd0ea90cbe1d9899b02ee27c4372811b0cbe10c419789bd0236197c8a892f927610cbe7a2832f13e5221627484eb05f50ece21883b30dca2864552888527662c6250cc11b0cbe1b94233882d8f021ed67928f0525d90ece3728431168e119c3c287a10236197c97785db1e8a2c6497a83b28dcb27bc551811b086205dc5bb865f28be2c5c7a2832f16f111c60078ef0886310c459d843114b610c44f884710236197c23387811e0a17c60bc86e488e32ddc218c43122a211c451b811b02de197a238c43122a2046c32f847109a210742e3882c88e305bc4e592cd08cd10c659c8a5902362dfc32f43f18a0a18bc7bf42478a0a1d7431793ca82370fc40d888ef035e091c1d2811b1f5e10c44c38a5d08e214363278eeb143110c61f882471f5e06c447781ab035e0e9408d84310a1a17c45bd89f11632193c16992c715c517c60d78faf0be219c40bb81b116ce23ba2f8c5f113e510c67d781b111de06ac0d7843116f627c455284778c9e3bac571443186023cfc16c87cd1f5e06c447781ab035e10c43388476874710541d1447785b20c043da8a6b08ed1ed60bb8b66886327cc1188a28848f0fc40d7824707e22cec51b81ab150e06c447789cb08622cf437ac64f1dd62b0a218c1ab150e05dc0d888ef255a19bc5b343f1874a046c1238b3914b20fc437a81a7154605dc0d688ef162e2ddc3da8b1725d6190c731831b08611ed618a8311061a17245b3809704aa382c3378c8f1aa22f2c5e682eb18511bd61f881ad11de0e9408d8a59034e2a8c0bb8b770dea2de43bbc67116cd1bd61d2811b048e2ce47e783f08cd738b41158d5e8c1b17f46f243f1848e0e9408d8b390cd60fc45bc860d222a2cca335c3a50236091c59c83f116f218340d983a502362de435783a502362a8c52c89ef22a2193c12c831f059a2b842cd866b0f6a3ba4948811d05b22c5a306c9ef14b20c0418a831116ee04fc58b8671023a259467c87c704aa1bec4778777035205dc55143f1874a046c1238b390c1a3f244f78a5906020c5409f8b170c864bac1f8460d874a046c1238b3913de29645518b7728be3d1458b450d8a1a29ea2f8d45f163505c60b892ac848f17c40d783a502361834123898714ba193c9388470848f17c4123860d02f20c4418a81b103561bd4477825516ce37bc552830516f518362f8824703561ab474e860d1482166474e8a41062206c44778255084e37f42168a50959b259497d860e8c1b17c43568e9d255a19bc32c81790d5a06ac0d888ef16ce27c45aa8599084e43fc56645f18be20e9408d8a590c1a2de433b8b0f0f9e3c944b28b76961f41a40d38aa28c1b0e9408d8a59048e2ddc33985c912ca1f143d08ae104a6166c30688d18bb60c5487245f1874a046c12389ef14b205e4468831516ee19cc2e4896516ce1ef43e387c511de3b1c37d87a1035244bc5518093214e2de432c90e5273a17ac2f886a50bb62dbc06284db09d22b945a9843911623f62572c40d2721091e5b281af048d2b6e3f387c481cb) (ReplayFast.packedGroup 6 0x516c2f78c8e855312d44328303061a50541888a510362141c1f582a925623b9c3268c8e8db705dc3bb468382ee12d4590893f012e1d743798aa31d8e2c3487791c1162919a628591868b2b29fc2ca8a808ccb2c7453e867102ee4cdc584814902ee2c74282815b0966193c332810f031a1bdc7b3928f1fe1199677a90248b3f0c3403f859f062a04740ad813f0cd1167e03f815b023a0c0c22783150cca0c442cf466585a601fa2cfcd0d1bba167c381465b85d23542308d3431335167e5f0822b045208747208c9d1b563d84178859e8bd3343464e835987e64202123d07712e501fe1ac807f048e06b44df43b7a3760dde3cc81cc848f01fc0d683590db627d403f81a9133a05dc3388247266e2782123c62f0f0e1ef479990750bb60fec84989e880ff0d641db880f0db601fc1bb81770bd2063c37e87c90156091c49d89730c5e1e1a123c3590db6091c5b486af07e317545b8424782ee19c499b824716110ede36d835900fe0ddc0bb83b7127625cc8b982dd00b6142c53c43b78db60d6403f837702ee025c1db805b09fe063c37e87c910aa38e458e43b78db60d6403f83770a160edc58e83f115ce071c168825127490fc625c9001234a50e21dbc1770eee1b6a1bec65b0ea10dde0d3891b155214141bb840b152d0dde0d3891b012e069c554850514fa18bc71c87870d8a016c3e38a89026a142c37d818f031205d4087866511861fdc34182fb062a0c34220407f86b20fc44f089bf0db627d4478867122be1f1c3ab837713d21dac3de8f33012e41d47ef85db00b6457c3e386fb0b9a140c1db933703120cac03f810f08020df486984b709b211a21f8c35911e227d436d809706b226fc31787870f8e1dac7ef805b0c5e1e1c3e386fb0ce2193c0c4810f1dea0fc44eb435986b21b6a154c4b505510d661ac81af0c212dc62e58cb896ab19c44b287bd0f8e3ccc37d875d210a24da308c611138219c40bb81b116ce2392308c61116e2016c09f864316a92dc630881b1015650bc5b885d516a60c546524b7194a232a463a830d0622327464782830c9a29ec65e461182ee184425a81b116de3a743d191c108022dc4261824713d52dc647988e90c9e19c41f84b6f896a29440d885090a2e0c5418d831d0a622d948c988c896cb4ac486c8ee7162e31aa1acc1af06b11e760d680aa86b30d643ce4b558baa04a48988d2516a717242e589e28f3b1e7402d44a58ce2193c31684a50b323dfa3cec1ab132249544cf435983620d643ce4a0784ea320a3cec1ab133e1e74471435986b206ac4c8435983620d640d588e286b306ac04b84b510ca141c7e9844f133e19c450384bf0c5e1f3c08786c5210a234c1a1899313321a0c1ac4b47a82e1d72555cc6b22ae29c69a18ec88db729c436d8b1f16fa18bc98987c30ee24bc457446db835e2aaa1dcc5cd0771130e0bb80b301c21b6436d936d1e0a130c98a4aab938627e431781b10a1a23d2551c5cd154529c65388b47163d29c65388aab034e27da538cb5316aa069c31793130f861dc49788a7096ab06ac4d04b53955a069c4fc4b4b9dee416a332c4b90cca3d725a3c1af138529e6282862f0f0e2cf43e3810f1e6d1f5e85993c08b53056c2d44655a3f62c422d4c05b027e047c68b45958c9e19c428284b3096a06c448785a9081629dc7ad83371dea188c08781c51efe1f3c2ca90930f7229e22d4c1b1121e12d432786710a0a12cc0ad8a7500be16a47bf840b057e109c3118a7714f2313421691c1021e0c546889091187d09be32a826f20591ba6317811d038a1eb437490868c2345cc02d436f8b3212bc213864f0fae1d6c1a686110e9603541b74b3d897205444618f5d0caa187416243f1895e16641f84b3b992e374c1148d5e967300fc1eb428d82ae19641464b338c4618b4235805a8827104c9f64b1b8c5a1b12095c02f02552c663308de48bd3025c2f44b178156142c67d49f387d2168a33fc67f09b6411c25c813713e52c3e7af8ed090eb179443a4ae389fe140c32f4ae1881a18462cc86108f371294316845e8a1b1724286875c851b0a3437746118bca18443cd87591e664302561c599152526ce02f806113652a9e02f806113491c2607490d68667156c1994707a85a1c1a23ec29908f9039e0738708954b0a6c94d445d89fe117209ac4b902690dae257836a9547140496e4a87a69241ea400c427100129ee2b793ce8807100c86f4a6b881e511a3aec5050eb9131e2cd84c68f3b141420589968ccb187446146219dea0abc7ad43eb8a0e12d428b844f232619943109307030605543ce865b07d5207e0a8881e94bb18bc0e24a5b8c0a3962528d0011f19290614a8297189928de31e930694533ccc9e042a385420a8a09cc13906850aa68c38af50f6e04ea151c2a31899053632c82a8825f04bc0a64a199e0a3c940c6934d0d15281e2828f051e4a507478449f380aa15524f8c32706520ffa3d8c3c51cbd02f605e8f948f3b3acc17c855486b30d643d38afa899f133c47746c38c461ec2267d44311510ede2e6809d266e457c26783b6826b04d41a1460b8c161b0c3ce84cd1e1d272e84c94150f551a369dd8ea92886272c3c0810f09a20cac79293330d19272e04c8e8d27750cfe19f846c8817026420593108f3340043cc433d867a11b21d8cef507623d6a4cdc5b50ba120fe338883e8177))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4135809f0392034c1398e53078a393419187dd0d6a115c07f81191a2e00d40a046b98aba0e941e683d31ca6393401887b083b339841268e591aea06dc30d81d90d6f36dc1118ca906c70f34584426b9cb2186c1d28c4515720344135836727ea0f14729424d9aea06dc73080c50c360e9476f8d910d6e36dc1118ca9079a0f4c7298e4d06c6093462243638aca00c40f5804b06c64f4c90546b7916a06da30ac04901ae02e2126d437049906de73080c51cbe06dc30a8db7044e08946548d75244a185a314cff31c65185e4028e5e8c2b397c2b085aba43e1b3229ac1f71c66191c14785351a2d158672f8d75045e4fe46544383809a15842d583a524161c441c1873f0b0206d419180310fba1dcc0e484570c52185413986ce836f398472f8617036e36dc148c2271952489436641b7988a397c36680c50462364402581b70c360e94912856d1ee632a40e885c1004601047268d17064608cc66580d100f2027c36986b90e821adc90786b3020207d47318e1d052238ca30bcc451cc2397c6ba86171b221b34730858103d6397c1128db7045e32a401285610c361b0466581c9241e1c4437183839c9a0f1c1c146e38e7e09cc72f8561036a16ac1d283230fba1dcc22b86290c2a1b3e7a08e628d8308cc06246179cbe35d411281d91b6d14d670e83f78d66185c29a43838bf2394a0ecc231018b03147298ded129e076492b80c51ca629f46f640c583b203148e681d90c3607f61e691de83b337b472f8a5b018a2a5c72f8ded03b229e41c1879883b337b472f80dd8bf63982062cded0c360e9462281fd0d82031472980dd239632a445b81d91cb2082c1b3826b199608f40b38d9084d7008c03c93d7215e027a0eccc450c3637b40fe86c1018a394c8e58ca9004622dc06e83a504d6364402581f10c0239841208ccb00f2027c0ec86d284d716dc2b981bd0b121ce47b9936f0b820fdc95c855504d622147d183d8818b15cc0de861b074a0f141e68e4d195222dc01380d90b6e1b8c73082411996012403c809f0da61b3c3a086d5276a39642c180b907c60312371c61b079a32a406c83c51c9a009c2ff8e591dbe364402581f126961c5c36586e300c91ce62c185b10ae606f41218f4b1d4a0312366c5f71cb11b0672f8ded14b607f46f685fb1cc20cc62b686c083fb311430d8a9723be37b46ba81fd004a0e941e683d31ca6393406e856506c60cc449987390d9a22640328ccb0096261a584c5fd1ca52c1e07a80aa8fa332a43e88e5e955732a472f822d1bd924ee912893a954717e47304a979bda4e7c72f4a7d8c02398253cc6071ca51dde2148776931f180c7294987847a36424a7c6091cb124ee3018e58918708e473048558bfe3982402ce590bee39823e8c22f1ae91ece11b8cca8f630d8419847998b063afa3bbc41d0f3101ee03d80790eed1e66211894e8eef1f44665476d81de477a20cd1f7169a10645af47578832257a3aac94100c6248a2c5c58b132a01844c7458b80ba162a3a8c59914011c0e2cc89128e03088c65446e98472364236dceef09dd1b660bd84d28d3b18b402d46838892394a332d2ad05b2003a32ac501274116562ca8b6c8c3717a42ea8e5e84df240447b88fd04de242a2f7c9fb216628422f4c5c90b9629322d4c5c90b962da22cfc99720d2271a2cacb2f060a2a6222fcb2f13c64a3454c4421812e02744b04409855a0aac9b043eb8a7615242e843e5900a1a7410e870086b345fc1ed83d709c635fa0c8c4ff1f421db43b386fd0f860644268911e84df261c8b64247827641f495b40df992e357c1178e2c80ff091c03f80df01aa16a413781b1163e06a4332426f82b609bc49d8097195202ac1f283591de90f9649d815b1602017c62282a9806641ac052426f8f4629446ba82a907e64204654822f044609bc72f8db7248e0b0e2db8ee6855329446ba87a30f1209bc6548af5015509be04b809d045e1ec449a424780fe056c06a80df023a345c13782471bda1ba41298ae6848f096403f815b01aa037c08e8d1704de0fcc8408ca9012e091c4ba426f87e604fc3d18a51080235d4137908123be32a418b822f044649a472f8db7050617541dd85b707ca398a137c4b50a0e1e8c21080f301f62aaa06fc07f01aa1abc0d880df02b60b0c09f805b094e13fc08f82a904dd0b0e0ad8507096a294416183f321020fac18e8aaa87d7056c16183f32102294425a8517063a14c45b28c6b22ae4c1c76a42c394a212d42838517189a3b64958861b0c3a3b9c67d8c6b0586374206fc15b023a037c09f86431a2a0aa40d883788553095458340df94a206c406f85d501560c7463540df82b62dba06ac59f00fe037c02d84ff023e0c5415481ab00b6047c27f84a702b604fc3218d2b22b605dc0a4818d0de61bdc0d883111d8e3d9c1bc8cf920b603540b242a9963e1e6c58e426f86f224fc22f893c81bf0c542cf807f05522c7c58e86710cca2c7418181a901be24ec58485cd0eaa102432a40df86060c3413781a91276060458e844f0a16037c28c82ed097e4ad40878ed881bf0c0c0d4893b012e3f0c058830d03021474227815b16220fac25b92b516020bb41a6840f01be13bc3d986d887d709bc76c810f251e17a2154c1b1096a06ac0ad859502ee052434182a9127a19c499b893523822d52154c31103621e8c04b86db0552) (ReplayFast.packedGroup 6 0x288c18083631461037684987d30f420372146c31521ca3d3c121828c8c3728a40ae461794c629144c58909057e295201cc03920dd01460288eb68c2b484412444a7894e047c7a6818882cf18b40b346118b92141450c45af894e3fdc08f8f4c81cb025c07245ad95224a3459345a58eba2b0c9bd458192964a3448e457d8ce6112c27e862d00ca1da488287c6847708ec4f54447936e270c47289bb06df19c41b743ff8de61bf486e93c887cf1d7497b937a87c70b5450e438f84aa177a1c1c08504910d961698a2686c7233c7d59386847719dc1b74223889e18420fcc9cf060a267a0f9cf2500c9072651683211315059e91e8f9e828305dc33887d716ce239a076c14902ee3d42075c32b0ea63c943e040dd8bca105430740d18b8e195205cc41527d9027e08f819080fb0b5404b88c680f73c54032c4fd223d012e3168692809326cc569402780921c72012ce53129e37b2011c07b004e08dc03d8c4501ba332c068802300f6311402583651cb1008e622802700f6332c0758e61004a3964584807b188a009c66580eb1cc2009472c80dd00ca32a401180b8804b012406e85671ef60d741188db700fa027c72983e7004a0e0c30a409f80fa0d7406e8567009201941bd8ca91c9a0ffc9eb86c9013e16bc111809d1aea05040e880411a2d03ae03d8239004d034606b80d11ca6019465440b9988a332c02480dd0baa0e941e28e4d27ea15f203dcded009639640138855047e24cc06e91cb03e5012e0138edf01b9009e6c88c4501ba009c2238e5900f639840258ccb046636dc05c8ca901d60d8c05540b9813e088c6ba809d0b820722025c1f90096483c07687171ca61b2c06b8367004901ee11d8c4503f2012c665807b1ca6035c1b38c4b004901ee06e8065195201ec62280d103f2012c06e838f02ce1c5c1ae93f50dae0f1405c83e3087d111e06e933d18a103b606e80651952034403d804b24261c5c36586d727ae02e41ae83e301f6111a032c3cd160d009e6c88ded004e019473086011ca6037407681f381ba26a40f8d11323bd01966c880271bda160406e402581ba21040328ca9004a472c6ba4027988a37b40f880dd199607cc72c85670b5a39849a586010e2e394c36580270a8216920f9cded188a07c406e81f30c121c5c72986cb21a2311465491df27ae17049fa45ada4ae03722c0c2411266472c45b402786ba0dec44c80271c990cce01383328afb47f49da45638f6e061a2accdad19ce11646da4419968a106229ac21f194111f65d48bc704522e22148cc5f193e116465340f598be09dc64840dd9cbe11f46f6829101ea08fc06e447d852208c407a4291a1da50046db8e5f01ea0a444614365841a0d921ffc0270046327a1fbc003001a02921e3c3371d890eb604285d887071b5436340f581ea397c6f68a5b01ea397c6f6822d045632a49128d7486532c2c08e89e283ef1374a2840f583ee03d412c8ca91cbe027c04b85c9125906d602581b483ef364472f8383188a0ca41d68e5903ee0d921d6d2c506622a8c729438383ea0d9618b8e3283d7136c84e40ff89ba431207ac0f504b2397c11a8e611b2202141bf80ab0bb200fc0198233074a35d47268c4519960d940f583831cb103d607f80f51cbe36dc7298225127635d207fc0ab2802397c9128e5901fe185a194c317205d076611a81d8864f21dc5eb41d99d3e0762062c54f06521eac062426b82c238a2126c42707590856078807483bb07746ab827719b9077613a828119f907669e386a68373205424391c0836f00f402283de836b008c0324119924e23b4031895080a7014c06640db97de2f8c22c8b9e81a708ac72a40c5864e0ffa04fc0c501a604640da91cd188a0cc472c809f03f21ba204fc0c501a604640da83311cb24734622861b074a472c654807b004608e46c8804b036e0f1472980db06ce027c8578064836f186c1d280c501a604640da91cd188a0cc472c8239039236420dac0d3018a04646ba81b5047236440f692571cb106d66ba811901a6031430d81b51b6e1c0411c8d911aea08ec66592571cb215fc35c93d103b9046630d80c501a6397c08c8e5901fe06dc65440ff8ab20e9411a8db7037216b407f8d75007a076495481cd0b82398c7268323047236442bf853483b303fc6ba82351b6e16b41d281d9188a08e46c8857f0b8239349548e630472364411a8db7286e332c03e81dd0e2215f439f82150d660b84328847d1a2d076611c8d91131e0e941e381c986ca393208cce5f01a6031408c8ca9018a034c0dbc23514d906d6062823501a5046672f92251aea03fe11a93fe81a7031430d83a51cc206dc06991cd188a03fc72c81191b2207e41b18ca900f6008c1b292131c9a1c441e286d11ca6036c04f411981fe396406281b701a64734622861b074a472c2e08ca91c9a4fd403d855b184603443d940ff818a06dc06991cd188a15cc730861b074a48947b98ca903a2170403d80230082393468b832301fe36dc0dc85af023236442c0804b02821c4490981f51c6650c41478e631c3a158c1fb414183720c8c2be873f0d6a0854359810105c2398c3c88e1c82333b7c0db40ff81a6444c0db40d3836e3984062861b1aea093472c80d3199608cc35b40d39aea093472c81d91b2207b42ae81b5036e3984062861b074a013490787110da21cfc35c8ca900f6)) (q (ReplayFast.packedGroup 6 0x394150831506220c340d780cf00ee260c51282d31bba18bc72180ab14a229ec32642a1835e262c51682d300ee2934188830d019e02ac04d82551909039618a81ab035e033c03b83010156039415040438f46188c3309247189a010c65b42a19306293c5268a030efa28ca0cec1af033907e606780ab013632f20cec2bf065e026402d80cf00ee02ac0fc819d0a3e01fc15089f883f301dc067832f01560afc04c805b033a01dc067851f00fe02ac18082a1062a06ac0fc8cac854301dc06780ab062a047c63182af05560a841888cbd18ea32746478661043a193465b8c810ace3b22197c2bf00ee0c54190419d8c5a01dc18a809b03390c860678140857f0afc03b865f06422db402589e486430afc03b865f0642065432780770a3e01fc180845f0c5a012c89489c6864301dc15f865f00ee147c03f83010356265c542911d15310afe03b8a4f057e01dc32f8983149a20fc9468a25060228ca15fc0770356280a0cec5cd197a32e49558ee081cb17a407241418bd202ac072c5d525c101de0d781b100ed038658184cb1625037684a83dc80f712c47f28ff480ef0c5406e91c1091243fc06e8315085a1e8c02d81b90bb63a7428f80e100ee03544c5807b131901de321813f00b60c340d5832101ca13fc08f814100ee0cbc02f8364828329fc3cd8a8081cb28b4517807b8ce201ec83a40e1862a47042438eb70a1210b40d584830f460e6c0dc8e9d060203840028007030e17b457d8687257e0fac42c40e18e120d1a06ec0dd01ca03840a0817101ca038406e81410fb6004c18a865501ca0384479830111ce19cc06e8505028223b418a8e9d11d20d34257805b0c5a4c042cc85c91efe182c32590bc8283147c47a88f3033a01fc02d830103560504471419d89fe23d418a8e9d094a23a2072c0e101ba0c5474e819d01ca05c418a83110f4628dc15f831502350afe00988230179039628f80d506020dbc072419d833a05c40ce81ab01ba016c27f80e1062a3a74180823b0c5a025c362850d132508ee4ec89eb133e273c207889f25b61bca0cec0dd0a3e035406e805b09fe038418a8e9d060206ac0ce862d047626645a389ec84770c5474e84ff033a18b49808097047602cc1ff875c84771b144c9419d93f2273c4ec89eb133e07e40bc840f012e06747d940e593f2273c11d89d881c30afc06e80e501c20fa40b88315002628dc1b487f901790da618a81ab0f4628dc28284011d3a12040bb8611146e0c543d18401096a12cc74e87ad0e92129c1a6859906d23e1c1958fea894f1fcc05e448192261c0c3f1834d099246ba1f4c315096606ac0098e9d12d2255c48e8511069a05241f4800f127a1a9408e82d312de192c43786e709821dba1f4c3150ffa1952070c0e101ca03741b7c31506221e8c08dc09704aa172464790d10bbd038618a80e5061a12d415f80130a123a740708b4f1196017c2cc80bd0a7628dc1f488d3162642441698c3a81c303940d580dd062a0c441868e9d00ea0384087809715ea09544d740e581ba0afc072805b03560c5474e804b089612cc4b48957123a14441a68177288a03b40a48ff70cba1202072c11b00b60c5474e817109fe0c040258b4f084e039208dc05b023e06ac18a8e9d0096038604b81890dee1be43a586dd082a046c07080b315210d960bb81490b5d0afe06e82bf06ca25ac4b49077126e0c044a2928d0356245a1b2c0dd057e147c1b280d5062a0c440d587a308023a74180807506da0dbc5a884a715410dbe1b7805f04aa30ca253c59907cd0dbe591877d151d0db65ba8b37251a2a7a1b2c3151d3a0d92072cb4f166e095402f80e486cb016c0d5832f00be025c08f8189094e1bdc0a487671f3e2a7a15fc509062a3a7428f82bf06ca0dbc25a81ab00fe0db4180892f0b0216943eb89228b4b186c488436f857e01de02d851f035616941b780768b4b25dca30891e80ef047c27f879b123a01dc4a543658a3e256403f830112824a340d58912857f0c5474e83650996103c0d582bf02362ab43a4874b1e0a1e7c2d24365862a3a7428f836501aa0c540d587a308020c042d6861715262ca40bb8b828c2f17943388acc8b5b16b45ad4365862a3a7428f805b06ca0dbe18080d486cb0d947fb8179165241e459343658de61bdc79987671f3e2d6c0ae8b26865f147c0d5805b01aa047c180809703121bcc37b8ec70ece3e7c9428a9081bb0c5474e80dd130223844c2832f131a166420788030026262c05e836500b628dc0b843658c5a13f40b8830112fe2b6c79e432f862a3a744c0836f131503762598013062a037419781ab06ca242448188f70b3214441a6840d0292185c02d830d0cce003c47d86a505a6192c5ef90e08ccf0c543ef86548c2f0c5427e90e50993176c2e4860a86cb0c5474e805f06ca295441e84270b324394956867d001e4dec3cf87ab20c228dc02d43658356103c2658a0b0ea2046c3a583638f3e4dea197c0dd09660c5474e8617065e240c8b7890b0b320d34206864f0bca1d6c338909321421dc43a587d509923e0c0af86be865f06ac1978a0514ae1df43278a350d7a0c041b2432f8b320afc5358a0c81bb12cc00983151d3a291447f8a3f01ba291c0d58a0106c6016c349800f14461a9435382d30c5e192c2ed832f0ccd1a4e18a8e9d106e195651b80bc86c7052427e862d2116) (ReplayFast.packedGroup 6 0x43942ed802d13ea08ec4f5841106ae26c20dfd32100b503b618a850500f6010c180802d035203b44ce9329132506ee2e4817081db05dc03d8043060208ec00980ed037620444e485c909564c3405e883508221e044e3936b1e4a043c34581410d3906ee021807b01da08ec009867303760c34990805b282a076405e41bb8a0a2d4c0b8c743261903b611d801302ee0c34180802d139a20744f486730b9202f44b293370f8e1f144f086fb0f4244bc049865921ca076435285db00b6454426d8ae50afa10e44eb407b808606ec18a823b002601ec25684f9060206a40768a8b10c62a7c0bc80bd106a119c0b88a9881db05dc11d825900f6443402d830d00261964a0a80bd21ca076435285d509b61024076823f284e0b04245829500a903b625686a305aa2b6441a8ade80f70c54016823b16e60c0459f81bf005a06a4554814901da01ec02d41bf901e16a45b4809d0be2101c1c9909680f700b446c88db017a08ec5b9862102822d5c0878599081a01ec0318ae681db00b404b80ec8377010c0df81ba8477030c85641d98c7a142c0a08341052a4ad47ab41bf862a09640ec804b00b60c040df81a9261a1e0c7b3874b0f021ed47928f05150a17244b286210a161a2c7f086e1150506fe98687811e4a3c1428281771e46063c0df868f0cde3bc20dfc0930b8608b41178e13055a06fa0ecd30d0f023c94782877f0e5e14140bc90290ce644bc81386230d1e089c087822d05ce0c3412d82b904b206fe18683151bba4f740b0921f186506ee0dd83a50b9a17540df8301005a07642ef41bf96fe06ee2828043060200b40dd8b2d0b92059c02d8315037d07661298ac4837f00b41808621164a16642e48301005a1884592850b114a4e740ec843b166a0d0431e834d1eae182c24490bc8377010c0dd831502f23e7402d86210ce600b4186831112ca1f1c37d9027021e05040df81d883f3087c6e241d9a73a004c05e41bf837e06f42a381e710e106ee01685d50b52177c1298ad6833b12dc19e41718f023c140c685a1021e016c0a0c50b263d011e213805f0ee21d2c7b380468263279c3c08f051e4a2a52072c301005a25cc4a584f9095a119c0bc87810f063c143a58f670b42063402d86210a16255c211859925ca027e37081611ef23bfa04bc2d515cd024604281d880ef4c34814842500be1e0c3a58f6706d5011e1b58800808700b414681b2805b06c40d7802d00ee0c5428b80430f4612d42838047001e1a9435384970ca6234c19d83f3089e110c09884ef020e46443938c47093a1902023c315005a22440218315005a0c3452080770156141c3d18443008e004c87292ad0cb2505416282c109d213b43ca823f0121010e01681710282016c0168077062a025c02180e5033a027a072c31500ee050405580e4833b2b8c08f943d0339010e04b8077015617540d583150086027c4cf809b11c5027e0a081ab00b6025c03b80ab0baa0c4495d809d013e2472021c09700ee1754180814100b600b40d583150376010c03b8443028205dc055805b062a3fdc37b8767075611720ddc141012e01dc05585d5062a06ec072c5d5013a03920ddc4bb028205dc03b80ab00b600b418a811f06ca3fdc02c86f30dee1d9c22e832b03f21a94353848f092e0e1c29583010282145c6dc83110672027415581ba83f305040bb851500b6112c03b8ae3062a19bc3a383a7075232e204bc3010282016c03b8ae3005a06ac18a81f90476047c0ce80b1215a025a11dc9e3138e50bc58d4097805a4ab426d82d900ee05040d5805b03f202ac2ea83150476110c5a4853306224ad404b829306b508ee25d85330802025c47584c313b9025e0bb8ff70dee1d9c04b8f9f12c1025e0bb84c3012e3aac5b041f9932e012c54c41bb90ce316a021c09d0a0606ec31681f911da274c20d804283f3100c2dd88e8837708ec4794141828205c40164141836205040168315112105060fc8077062206ec2f485d501560c040a083150546141c204864d0bbd0a8e280805b08964aec48186d911f906ee0dd890884df18b48b0413385b60544099806b02e505060d881f900ee0c54137814111ed0a8687282431e9d09be146802c83f306c403b89010baa17a41c741bb8156175495d419d82ee2d2a072cb531971026e04d86e4813319c433b8a3a808702741dc402d8362147c04c807f008601dc180802d12ee25345bf8962805b01dc04c851f00fe02ac180804301ca067447782a3035e06ac0dd809d005906ee2c088f2833b026403b80430a3e01fc18080e50a0606743388765223e047c3e386fb035e17c4473419d862a01dc02180990a3e01fc18080e5015610841f840e592c2250c07288ef03561f5c48a40e5928606bc88e88ea813302640218077036206bc480890b11f650ac48488e10a02193c77c8fad0fe90266021807703560c0404c81b104dd02660d889088087039428f80d501ca0c540ce830d0356033c03b8301015607e41508099005b29042838077081209cc18a84b50f46115c64a8c9d18ea010c3628cbd055e18f43c48c63068a00b40dd816118150a8606780ab012e327402186c516622d1c54241f980ee033c0ce80ab0a0e102418080e506220c340d584b5012e0a842ca8077019e02ac18a8c9d18ea323c021821d0c9a07e49658c8085432334538865681cb01dc18a8321033a))) (q (q (ReplayFast.packedGroup 6 0x44c4e7433d8852108c4a0433b8086254a197c4670f023c941a7811316ba2532180c39b08563a947ed9036826712f409942e588463d9c3a586e123e50b16225811f08ba1dbc1af8164857307944a1428d87a20f020f9c92f03ca287a0bdce130c9a1e342ef412183e61e02068c64d0f1e384a04bc7af10621ca2025c4a10571010e016804b01a2010c1808b3e808700b402580d1012e27d40218b7d0d5e069c554830515ce094c1888dee812f00b402580d100862df4357928d155206a44b982d904aa0c4404b8ddc81a3012c021802d01a204841808b40824304843398043005a012c0688a6112ca1f1c37d817b0eba06b44ba412181a200b4021804b13ee19cc53085c902f2259499b81670f862dac02d862116b2214457440d186020484025802d051a034451c8a8916ba1f1c37d875d035a2522068c02d058a28242e490690f9e3c94068868b02de292a162c17905be19c45ae87bd0e5e3ccc19783050d320b94325825b02a20b12197c02d02f706b40bd428d86020484338804b005a0a3451c8a8916ba05dc99b8b670f7a2cb44a48f3320ea424c2ed83fb16690a3601680430d5e0484025828d13121df4504428d96ba1ef48598b5d0f8e1bec3de8f330b92141483a9093113e176c54e891b01860fec21985d523dd04860d383010a3a19c4025802d0242273451c85050b9206a44a48255097e102c5b385df021e047c596817500b6142c227929913350486016804b03520a344c48121120d0a36338802d16ba05e43de87c70f862d9c99b8f331dd21dc4478895f212641d44b385db26ea24ac804895481cb1074964404b8096010c18080e5051a298c190cb43073206b44bb428d864203940258301051a28ec545823b835a08ea146c32f141611d4146432f9d2a0e640d6891c8643069c07242db819625a2072c04b0602010c07282db14c627e45a18aad09f20974886877f0f02016c7638f050be22db4310832125090b6e025830105b6012c072804306020cbc4c5928d14150cbe33b8e95073224744cf84670efe1e047998f0502ba41cc2f8836d0bb60fec54c40e5808600b4357804b0602039453189f9168613e412e87811e0a17c45b682970c422d6c190c6eb15d5039618080e505b728ec4e784f9057f193c9c08ac681cb03944c582d90352242412a831107c63772072c399057e119c3c08f050be206a40728960857f06a41ca898a8573047c156404b809601ee338807a8097010ca06804b060228f408981ad12990abe0bb82a2809713dc1808a3d13a2119c2e487810f06012c0b88f051e4a1ed43a58f6700b63f843458b310c42142c3708b28855b4f8498142ab99ea37cc22c8e0885471724151868b1e3622a2151c5c9013a10742624297852a22a205ec0bd1122004a14ac1790b410a4e02f836a8377113c25c813703b24ef20ccc4f72752104489d40ed826e0502021c19901da010c0dd828d835a24220ddc02d14be10a425593930f0a1e8450e88d106ad066602181ad033203b402183010376069c48e8399151506ee18080ed033206ec11dc17709f21d8c4a541bb862a439444885db04ba0e643c2892d12d21e842088356833303b40218199035a010a0ccc02d0332069c5544199805a25cc1808b3f06e60a5c18a8ef121ca136c2ed846b00b613fc44f86f312ba25c2098c10f026e3c8c0a2805a8227141409840ed81da010c1808113033206b447e41998b920c040168a39095613dc21485230f021d4c792868f0d161334316819900b5044e02181ad0ce601ec089416389ee11e49d4411381da00b448380ed005a09542e4884b108e010c18a83110bbe17540898137028202f2076c043035a03b208dc5c904a6494a076c16300860c04076811b037507962828d3d2619046e18a8311034e244412a8429023637f20ddc301005a069c544417b8ce605e40d38b671235058e02181ad02ee1414021830102f609743c08f051e4a1ed498a8163128617240b7868a82f7010c180802d01da25241d9850d165a05be599862d0a16016a076c04306220c54339850505be0dcc40b941521ca3bc414b829304ce079411f84db0cfe2ccc02d8d410b861a4498b826e8087010c076816f051a282a0b7c0ed008605ec016898912f20c044bf84ab09ee4ea40b787c713063d542918521085210444c088e11efa26120bdc0ed00860c040bd81bb13fd076625b833e83770c042e4802d147213dc98681710f0213343a98f250d1618b402d8199035223f20ccc301005a28e412a92df24a628cc3108a3082f719cc076804300f600b4504802d024206a448341218b9209542ef85d502420c440894121805a18842858a430b32109c02383628227016c82c862d062a3832076c043060200b40768989131650344bf40ed808603b40898121005a297c93b84a91d1e2934522862100b504860168a5f0f0a1e8418a823b21ca29542ed841106ae2872089c04302260c040168a3909ee17240b8866f0cb20c54352411381da010c339807b0b920c3418a802d1096211c0bd823b017a294c2ab811314b2076401685d51496300c28084d2822700b44248845096619cc0bd8149089618b427e911f2146134c3b487bd0f8e1f140908113072e3b1c3b587a121ca066422d85db016e2b9488c40ed832a00b40d9407b89ee06ea021c0ed00f600b44fa84ab27621e143d08043062a) (ReplayFast.packedGroup 6 0x26d2015ceaf02be00aa000c2db02ba016c1398001115622b44a680c706ba040c015ce8f0f063d9c3c08ead1e0a1dfc76381770942047c40d814920b6062c22e85e30055031e02d8e8f0f062ca40638103835a2742063c5991036057c32e8ff88003016c0ae82db0c9e128474787830ee2040c0a581ad0002198c2cd89228003016c0bb82df035a051431181331d1e1dfc3f587ef0fda1fc43c287a1021e049c08b814f056e00044918265128a007c1a983a10ebe031c1fc85db08020d5a0a5c05b1d1e193c3c18771035a2504251894a8207057427c8307016b095c473402b8c4e05940a5807900564f5a000c6310c4e193c79984a10896143c2f29101210a02d40cd8197016e19d4000876f06a20fd2015c02b0d8e1c7c358825f02050c1e12c80430a3e486216dc15d00962a3448881ad0c9e012c27c89932702299a0aec05b02ba0b6c74a81ad264225da16dc15d052b06b4025805b264224720aec15d00b63a5480c932113f105760bc805b0096057478389a082bb05e402d804b02ba3c1c471415d82f213e433b850f00b6112c747877f0e8e0e443c1874b0ee21e047568f051e66012c14a86770c9e057483989990bb6419c1fd80c3132a167c85484171f0504863388120858b13e4346414589f206340a284ce85271484211859d269d053618681988247093c1858198823b169c25e914e822717dc6fd40b1981632741068cb680f724c4990893c8097069c025818106de02c2025c14d00f606a423387831ece012c08e8947022627bc94a8ac682274a54091404b829a01ec0d4804b08ce1e0478284f90226227c57b404b809624f212bc64f2702248a05ccb430852486a058c07b08ce1e0c7b380b9023a095c149877f03520b144f78fc323f602c4575887515bd0b164bb82db1f8502e612b829300f606a40a6893d1642119c3bf8fc323f602c405c8b1284af01ec94a8293058a0b8403d814d032a3f0c8fd80b1060e095c55e430788ce1e0c3b887811e4a1dfc25684f91f0a0c1c3988f3320ea21d487985dd0bc221fc44086250c561dca162c07b252a01ec233877f0352053449f8fc323f602c443a8936852701ec0d4814d0526048c23387831ece0b1408e894713de2b1a162c4670f063d9c27c847f15750a4e03d9295072e01ec23387811e4a1e0c256814d058a2be43d2903f08522c341498e34858b0e5c0ab814d00f6119c3c08f050efe0e9c1d481a502ea0b121d4cf3301962abc0ae8ab4874f01ec23387831ece13e423f425780ba095c2b5439780f606a40a692950097119c3c18f670e961e0479284ad12620ab481f916d009624d402d83b10a161bb2149c50b1ece1d2c3118f5b05262c12091c94b128e24f206cc44f024501ee03d818101b20dbe7798b2b1f85036606c807b030206a47e180b106de23d44fc847704ba3f04317805b0efe1e0426884cd0cde071422787592886043c4f2850b1dea14644ed906313d90dbe03d8fc3016206a41b788f304ba1dfc8fd841313d50dbe7e280d88243048412e40d9829a27044e1825d0efe3ccc83a87811e4a3e14406880900f60b840ca830723f61cdc4dd83970f0d01ee0d480d906de13e428f807b11ce273c8da8fc10766097421484d1138e1e043c1850b1e0a3c940e2818f0d16043c04985c31dea4e3c4e28371865647ca03dc14d00f6003c84c85db035203641b883a704ba10a43c287a1205626c21d3d16701b10dbe02d812906de1de21b8d16711e50a2e094828a81b306a40a689b511ca0e9c02d83a9001e2704814930d0956188c3c087830f0a0ab43d28f050e961e8408789b9225e3d7c28583b1091211bc4db86ab065610942ed90150b3203641b843a9874e016c0a689c30c9e26d433b81a909f246cc3bf8f330d2e176c47284ab138240a415687a50c46043c4dc8f5f0762121c88b8446874f05344da932113810e6607c838484cf13e428f805b22a20dbc226414784ce051a1cbc62b0c4a179a1cac5c111b90e3e20f91c2867f0b6415b42a1847e08f497142978dde0c741504199862e277a0a6c14d13ce1e0c7b38199052e044c27c847f222a2b1a14bd115067d06661cc814d829a0a5c23387811e4a06a40218f4505b21bbca03831d033222744914199a7522274496414d852e3d140d4814d11ce23cc47684ab03310a5e28f829682e313dc0b843818106158a1b7c457226104ae13f812a83c300b493640d780860782013c0d7004d0936067824c81ab010c06a436d808647fa1b5c0431e7d0da602189388577010c15d42b780860ada15ec04305790ad602182b48567010c159430380860c0a1b2c04311150d8e021927886bf010c765435b80863cea144c27305110d161278852865f010c4ea42f98d0a0be2172c04325a90b16282931482bf119c3c18f670e961dc43c08ead0efe12b428784230b323e0c0af82c4852f445414b82e502260e645a142e5852e0d1417284670f063d9c27c839908fe2b1a172cb6308cd0a5e0d48345052e25dc172911512990b9623387811e4a3c143c184f9009645b48138f3d00b6258c08786230a160ec4237895906560b9214bc1a9068a445414b42db816221d416d429788ce1e0c7b3874b0f023c1427c832f129605e42f88297031a2584285810f1dea0e044ab4347a2ae4ae463543458d5e3cbc03dc1a900f610a43b0833e80f723cc03d88f4867f)) (q (ReplayFast.packedGroup 6 0x428581ad024205967918141821e0b7459e41218972142c0b781371dea11a44a0833d06e101b6088807900962444545804b0002215c0368a83097213e4290859908461e043c187710e963e1c087813714ba29ca088c00100f212e425584f902223a549d8819b0f023c140d6850b12ee1ff416e80ed09f62cf2076c15105ba431c07681be8223000403c804b09f2044448e886300da2a4425c850b028a166421187830cda1dc43a58f87026e29fc1688a6e8223000403c80dd89720306255819a816b09740a492950f06193c55782d510a245d457640798182037403c894b139e052488d8af704ba1e0c7b384ab000213e416c8165013f2c9c3758ac680f303740608001028201e40bb825d0f063d9c3a587811e0a142c27c809f04ce048204fd2951dea043c2f18aae80f303740a080c104ba1e0c7b3874b0f023c1405a80010a1613e403c809f04ce250204fc0011dea043c2f1892280f30b640a4825d0f063d9c2558001013e059403c409f84ba1e0c7b3874b0f023c1479180010a1613e404f407984ba1dfc7638f6d0f023c1427c8f2302ee063c44b889520b61a5403c8309273a1ccc59180b70221050606e8177018209743c08f251e0a1dfc3ac80b50002142c27c88e70282003c4da91b51f8206340c7868b099a043c04985c321323bd498d85db024249444e4414180020b640a0825f1389050616c825d0f061d2c3b887811e0a000421193410b322044409814081bb012c06089930096000406e8ef5021e178c53340dd809613e454186eb14cd0306255800101ba4ec43c087831e0a1d2c7b380f90182251c12b826916064d0477a42698a1613e4133425781ba030407c804b0a3e06cc16c814909564ec43c18f670002095c0b2c4b71dea0cdc7ad8439021e059212bc4ab27621e0c7b3874b0f023c14000850b09f2095c133c09f1e45095e16c82590086227456840c181f2037425593b10f061e0478280b50002142c27c88f304ae27047a9810f1dea030212bc00105b2095c12fc4b71dea0cdc7ad84390c7a0a747dd82c11dba0e1212bc9d90b32108c25593b105b2208c41387830e961dc4000936b021e05067c38141091606fe0a3810386fa4c3a07cc4ab27621dfc3c08f050e5e05e40008673225e066c0b8822705ce096c181822d03324ad206ec04b01ba267c02580010a1603e477a810f0bc629ba07cc25d0f063d9c3a587811e0a012c0bc800109f22a440c6809f8846166497284ab013d037625580010a16012c06e825d22ce0ec407c902881bb010c255800100960ec481482ad0c46043c06e825b056e169c75d831b1cb103760bc84f904ba1e04782818f0efe1cbc339843102e102d627c80dd016a273c15f8b42816b13e406e8103016a2532081c51f0d5e06fc12e877f1e66040c94a8af90c9e19c434b90850bb60fec578410393a23f144da40dd8a3e1abc25581031d2a4ec43c180dd12ee27e44a38b21037f010c16c8f7681bb3d9c3a5851f09560004285804b0ce6459c78583b1055a06fc06e81b2837f270c3708b048207012c27c8103037e267c5568a9b14dd06fe33984ab0002142c02580dd04ba459c78583b101f30ab43c1899114ea1d2c7b386e081bb19cc0bc851f0d5e000428584f90a1e010c0118bf104ba05c43bf85c301f203bc06e416582ca0a7402c903883374a0c36182ac832f08b46f1412195da271459381178e9e119a032c72d05ad000602d804b000209cc094912122b61de2000c11700ca0004025812114fd019602d84a109f2000429287811e0a1d74032805b094213e400081170a4a1e143d0804b0852065c540865921aa176c8158a64832f016c25084f90a4a1e0c3b887811e4a1dfc79981170096456c879418b80d62a1a08bc11700ca04b60219349025a0b7c0a8870527120dac0a3821708f5038e03080e282bf3a545ad415d8cb2426434d85f315e101960328001024305dc02d84a109f234f4292406580ca012c000805b094213e429287811e0a227c545406580b606fc090815d000210a402d84a109f214943c287a10f023c94025806514ce19bc801902a82bb012c9908a8c822f0004067c51f0096033c0d94001822e000402d83791e32016c000811706f20574157893c82bb012c48784771239053e186814e822f06b402d81172242016c08b8e8f0f024d14000805b022e047c4e0862d055d045e0d68116828b148454841178002016c025915b103626444cf82670ece1f0c98940c58a7a0312000c001028a040c28f8fcf05be010c08b4145828a00020a7c2530331052e02182d90f9a0dac118831f0a3e22220a2c51f05b204ce0218f4502631abc7bb4127808609a208bc7cd06d608c490b41038096031e28f81b280f7094c92e400180b6000403d80c702ee06b44a5862d0545031e02581ad122101ee03d800102ee016c78389cf26320a8a03dc05b0002012c4c9811f1aca2a2a000c05b0002031c14581ad00f5031e000805b0516147c80c8527138100ae025899f128e29fa000c0010056031c0d6805b0262205c16f8043065e4c84496859b04a6501c18e925d20663792063c2950057016c0159019264223ca015c05b2032000402d8e8f0f023c1499080430be2278c9ce825913d610444d8859b04a637946f184390b4d000602d815d05b600040158eaf15f100ae757864f10f221f4498802b035a) (ReplayFast.packedGroup 6 0x18ea12bc10f00f1083e11f820e8223459c317897f14220b4c088424d849a1ddc3ab895484770174a2a40eb8c9e03aa0a3c64f09564e4c3bf8f330bde051c075c2d101d5083e3ca94268403363461382011a6507a601589090bb6083c50541c594c6242423a8a0a837f01fc52f41bb945a000458e419b99ba35ac22c8d7282f330145fc8459174505de51e9167145d0576484815d121505be09281a711c105a60b781a712fa25fc0b4898a82df282450589fd22ce27fa0b2c26306d61f347dd823d047e0ff20a0c1410ddd057e0f48c1c82bb241c47087bf11f5051e510906913f9051621493ac828350149774137a3c235f471f820118a9048648384ab0241049647e88f71212241c90a890a816f25f416880b68243242448388fb260650ac9b44117943628745088a1f242a27ea08ac4ad00ba1bc47454111a64e4b9a07cc00100fd03b632780eb8956166c803939281c72a6c51740dd92fe28f43df8a20819f0c6c23840c59d163da423f40c198b2312422c8c148173193c3fa40b789ee25f42558f01236502d650787bf12f500d601a8246816710442148902813f1a0418d8ffe812b464c3cb919080ab0b7c09b84b904c6449c40f82b300aa487203cc5a70b2614dc2c98c39033901de02193490d0201940938a8680db0a64587846c80cb004c06180c480b30a64901404785a238fa015c04b008e0164255802b153201dc8d540598002113c023805909f21dec03684b900f206b40bc802b04ba1dfc3c287590f4201940078fe921320d2c2ed8095216e510c2f98968812b2584214902b15b101960bc806516d901e6036805909f21dec023800100e60c82036c06d00b213e43bd8047005601e404f89f913822094410800f2132176c1f684f904ba1e047828179031e02547a98115024a10743c187710efe1d6425583930dfe02dc3fd90b7080a1aec33c867b06a21dd431985970cc5027e27c877b0292446c590800f2132176c2f98b13080a4e0455d40799616251c4f1406d8096147c0d9806d04ba01de3c08f050be20162036c2d9008e00ac4f1825915b2010c44e4059808e012c545805915ee4ecc11d89ce80b3011c12e878b0dbe01b40008137097200ac597881f035a01644a58255071d01b602389cf008e13e404f82d9008e09743c1877100562cbc20e8043000212dc56382d51fde178c2cd8e290c46043ca0c8e2a808f01dc0368673008e00ac025916702e2171c53b407780da19cc0b8930d0f023c1489781790efe1cbc814862309560ab408780b9067d01b6023804b005602d4542404780ee01b4023802b000212e43e58177089e0b740a884ab261a40a48b382ad0f02188c08788bd08da3d740b984d5035a01e45869443127d01e60a888171fd242642c785f306e901de03680470056459c03b843d00d901de1a789b880db000403684b9008e00ac227930d0efe1d640598079001e3fa484c834b0bb642dc0d685f300ed01e6015804700da02cc98687830ee21e047928f050efe3ccc2558001097205dc27c81ad018219c47e2864f20ea24c47cc841d0b8e01e47dc40c1858a2532059d30d0f061dc4577862f25e22b02036c02b008e05dc05a806c808f02cc16f802b000206b403980c10086147c3e586af008e40a421486231ca61cac314837b089101ce0d682df102e05440a3813706c612e428d844f0b1e19fc84c881f0cb21ea482381030be618f40ce81bb00e5030605a80b3035a05dc01582b8816700ac05980c10ce62d4c0b840c18ce605dc27c84ad2662119c15692830efe1e0408786230e5e3c9419f868f0173096c21840b3816602d6416825c816700ac4e3804b0a3e06cc16c804304b2227456040798c46043c075846c80ef0b144a2406d95de045c4e34065a88625da023c43d12c500ae023807700ca011c015817700f201b4059811700f201940078047005601b4000850b09f2196434d86ab016a0b748858b3c816b17cc4e440b3801e13e40ae406580ca011c03bc02b04ba01e457b87811e0a0004285944f02ca273a032c04700ca3f1412e862f0f061dc49788ac880cb011c015817700f201b400084f915f221e443e864f0ce210a41d189e7095620a4578877f0f021e0c3c585db0bc217741cd8f331e4a1dc43a586df26ea02d47cc8aed1f0218ac31280e300c9011e03c8077008e000425c800f0a36142c22782dd02a219641b9881721322cf476b8f5b0be64ef2023c07900ee03e4015806d001e000427c8047128e196484c869b07d9011e28589c10292011c9f18b030166246203bc0f9005601e403680010a163a5459080b9085227e40a0936a805701e4000850b009600ac5458a7304ba4a543178781132605040e2402b80f2012c03b8a7f000213e401584b904ba1e043c18f050ee23d4c0878ef51ebe2a44311930b14dd01de03b80dd000101de03c806d0002142c02583b122ce29d403b8990808f279c023878280f3030403680010a1601e425c846b026e11a43118ef50656033c0888b26819f01b4060800100f2142c2358623026e3bd425c846906560b7c1b180ed09f2012c090815f019e1cea090ca91019e0512060c06d0002142c03c84b908d604dc23486231dea0cac060812102ee0792090c04b1506044612e80cf88521664865878280f3033c036c079022201b40d6894a80db12ac03693b10f061e04782811100f2)))) (q (q (q (ReplayFast.packedGroup 6 0x35c48ab8c51032605ac8ee88431d622ac205ac23d07c1027e0be918f04da0442036c66b1ba50166635837f1ae100860108059222a0b640218157009601b4a1382971df606a404f85d501560a84419409f8086142c9be83950b4e04848f091db1dc64772036c02100b2445416c80430096147c357833b0352069c04f85d5016a01b425b87770d0501b62e081570a3a113c067914f09ba0694065823705920b048f1806c816b02ac28f8dd1011e08cc11a9163137a02cc196409f8a1602d425b92b50b4e0e5404f40b58a16055c1be9415019e04e44f9809f26fa0cdc3dc82c1002608dc0f1817e813f088c03a813680b3008402c8303013e003c23890990636055ca1382971df6090c0a982710a760fac0e78120813f147c02581950352069c0b4815d01ba12b40b140598042016403cc09f028101660108fc3034e06a402584f70a3e1abc02c830d062e01e425b8223033a02dc31780e280f30edc49991df011602ac86b908106850166010804b0a3e06a40d3815d0d5e016425b822300ea08ec05b4059a82a3f0c0d383b7023601641888233231e37448c38ee480b33f0c0d48171015619a43844021818e00840a5802b05b2010c28f807900b212dc95a85a723c2096405a85d5024204bc1ca40b5818e008402c84b704b20b640218079256a142c1ca80b480b3031c010804305b201e407282590baa031c010814b00560b6402181210b8204c406784db020a05147dd829b00b105161cc838a8263147c2d391e115fe04be26d812f213101b614d806c825f010c2f98419087e393a090cd7118d6021410d93c70bd64262072c0c70042010c16c80790a16097c0678259016b008412d80c7029600ac16c80430169033e2e082b0816b142c2d391e123b647740798ee30142023c1eb93c70682272a03cc51f02610086072802100f2033c0a780b482232a9409040798042039403c8111281a288203cc02101ca13dc03c849f096e0f8498187811e4a04bc23892ef0bb608fc145831d028a0c544198ecb1ae105162e1862f0d1504be2d3851f0d5e02d405b82d523c238fa05bc0b7131901e6a0a8021018e03941db811b028a04bc238831d25de11c4a0a811b076e0c546358d7101263d8411f80790be6079c50b93e514290516072941502360edc43280c7028a11c412c92ef0a165054227831518d61fa46b880a3041d0516072941502360edc01080c7025f147c35780b504b204960b880ef03f502d605a8a1e8243469c42d40a7a0022132010c0c70a3e008418683170636008c01b876c8043039401580c709ee0084007847125de0c5418e80a7093e0f84981823f0f02463c17e8f0502ea063c0c68093021e455c4199299039d029e01592ef0bb611c418e8315282a147c43283b7023635c46358085047e024c07780f30be6509c160849902b205543ca8ad5007600fc03c838703ce106443980a704d61c6a08dc5d50a16046a010c02b05c2031c22b84f70a3e1abc07b831f02421224245849f11424c0c6bb87811e0a3c943da8125200207340e791b706be00842ab812f0e661d0419a8d9b195d04be5ae8308824b025c0498a49031d03de07b8311004504861db851f0d5e039406381210baa05c407780f303f610bc7e2903b156504861db80e510ca147c357802b282a031c285811b02e2024c07780a3014207ec3ca842f289a3b6408781890dfa1f245ae411b90ca0fac2a091992686464c8c885551d66060c2db82fe818f0394063406b892e0b22034c12f00d201ac0b68b3d09b6463c5438117846a08cc4f840e5835a046c25c8151089e13dc072811700e6196400790312132176c05984ab0a461e043c28f250f42183ca159312822f046c0ad851f0242015408b816f261a10a43c2859b0fcd048608d80e50a3e1abc092826909720b741db81210606045c1688e32824b188ca158f5b0baa02ac04d862f1449048616e811b01ca147c35782690242398c7ad8d8304fa0c442ea82e91b3d048609782dd02a2513425c85432476466461c86410aea04841888d751cbe4ffc0a882311b860b0424b82f5071601a40c5412185ba0544a2686410aea150c61c92b12476505409784b903ca02ac1fb81350f72007c38485f50705039625c8151089e039428d80730cb2205c00792ff2779039608d851f01ca015409291e110bd039608d82230a3e1abc0ce81210c4603940a3817681cb088c28f8121028a1e143d084b906ee054416e944d025e0a4c18880e50e4e008a072c4b906ee46544218ab101c90a4e16e81e527fa07ea111c4f711f2284c0f9c5c904aa494a0f2c2dd063e12e40a88171012e175445082ef0a16124c111419d89ee147c0ce812103ca05120ceca1f120a284a08dc1ad0056040c16e805503e6147c35784b906ee046c7ad85d5015605c418887d082e305ec18f411b8a3e1abc08d819d0b4e18bc5588d7d1cb20c44702822b02e107ce311930d03cb0fbc3c0419d9e16046e27b84d10ce207cc0f2811b12b1040e16e941502a2513402a84b9089e146c0078659035a411c1b9881702064bbc92f8b170be608fc9de82931eb606742ea8dbb06710a4e552919906710126024892e84d313dc1348ea7028a23ea145ca0f1446094c14942699df228ba133c2cf110d039651280e5141d097603f8a2a820b0cc408285850d55030e28594388177030c05d425b8cfa) (ReplayFast.packedGroup 6 0x41f409d8485090e122408482f9211e1c241fc861481bb010c0c9813f035a1eda068c211012e429402d8209043a360c6bc845919c502fe18883eb0032010c8009113230a02fc065805b0412033c10f8cbd195e116463140cf9b9233ac22c8dbc80631594018820306c21c349aa40cb8a164664237406f91461b6a00ec2010c8a07d40af401b8e0235d200cc01d0032175418683150036177c72083030196349c8aa81d500dd032e021828504ee3a14710871905d207e465c401b805a006a04ec227045a196c6d0401d803251042ea8019062a010c8d18e85061a390400e80431ee501be742801d8cc239fa00cc5d500ca175400c806f003a010c8d18315008600b46c08e0b043a37143a28d27015621740d68c5702c200844df406f80321754186804323460c54720401b804216a200cc0190f3a006a00cc01d060617541868019062a010c0688f6108820ba402ac80b05020f9200cc01d060617543518019062a359a00cc2e90031007612c85d50156019200dc5d500c9006600c8745003600741178a07190900766e782751bb5006e11487e480331ffc13d4011a4b60044208841512bd004692d895b08522d7a004c009061a5052004c0190382070c2a681bd0a7e0044004801d00aa355c11285d11c3100460e081bd22ae35c429f854d0bae0f4c00c85512332006a004c1c1038605f40de8009002209643f68869038e505416e881100de017460c4055803a00640e081c302fa06f417184630632392200ec019038206f40e18da31a7609d46d383190ca1006e57993630186006a00cc87b0a9a070429f81c3111e17442e48e188027169c02a400b80260084005854b0a7a175c8ea801911b6212c46085cd013a32e46528313061e010c18180e3191a326c91d888d03a60ba41a24019803a0c940168f8d0195004e00e8013064a002c2a580190a7a142c06780a50ba20ed2067c01d0a9614f428580ce80cb0c4406e401d803a00b429e800b0a9610d403285cf27e603aa032c01d0a9614f42e88806803b007442580ed0b9203942a5853d0ba2154c08180650d5d03962a5853d0ba203b400e800b0032039405284f700260c941ed842b0fc207cc41c40e58032002c054854b0a7a174400e80e50a9614f42e88019001602a407685c902060c4c07541038a9e14f431f8e851e3e010c72f40ed909e007600088db09ea016c2a7853d0c7e002c00e80ed0086050c44681d31fbe04a43b38ce103221f0c117868a81db000446d84f50a9e14f431f854b0ba24caa075c1d10195038e2a5853d23aa175c07140e58fc24aec41d40e3801614f441983390086074a06ec31502f5033e2e893a28197374408b8c6a818f03a404090810bb20aea062c3cd28b902de0f1824a81630df4796409f902e1aba039c36b047e1f32034c2211b6236d43308da680ab2ac472c4047808e01546fb8dff0bf2380202ac0550c0617f47034055822637e2023c0471cda18043038e7c808f18142ff86091ce50086010804705b20b740a780b6808f011c0158021143a015402d84f300d2262c03981a9018a2422039c021008e00ac1818a1d00aa016c0348073131613cc505814923021e0c3b88f6704a60b547f68fef233e2424311810f08b2096415e85c11ba901ce4c58a2d027e0b3c40c4069835a011c015802100d2069c039881706e6015402d8a1d060624241288e8f0f0a1e84a0381e90b36137c84c85c309ca0c7428d815102421704552811d053201e66f88cf308b2380a039c021008e00ac51d81ad038901a602a805b008e00ac0108a1d060628b432182d10c6a38c202ac0470056008451d805500d201cc4c58259143a0c0c44e4073808e00ac0108a1d14760154034898b05aa0c0c484825100e6374c14b8a0b02920452039c0470056008451d805500d2262c50e890905aa03b45314069804206b403981a70389015650e8a3b060628b40e3805513160b3c6af85c10a8a00dc0e681cf236e389c6d38c37007a155c109805d00c6325c9258c2280ab28b450e81c7060612e41db82d11abd011e0238659211e0c6c0238f4500aa008403c81ad00d101e602a82590042011c7a28103016e01e49778055035202c42e080371ee6027c11f81fe816302dc06580c713820b5412985e30b36095c6ec4079808e196418a908e808f015412c851f008e0b643578079006e0c3401140798a3e1abc02a830d23be03bc0114047804201540d480790a3e1abc18f8043016e01a406791bb006e07348db8f731b760d7c1db943b01620764244848b093e13c428580471142149443087811e0a037416a898a81bb02741948f22819f0c7c0219415024a07ec08d80ef0912122c4508096819728b44c582671439031e06381c704a63522023c5a714fe29bc75d804680f306b402a40698002016c09f86430391015602a80790a3e01a40d940b781962872034c055102e0b749778f45020608e405b405580d2445428f81b300d20154096406980d2008450e8909145a03ac53140cb80962aec063ca6f276626c2034c04b0a3e06cc28f86af018e000428f82dd063e0544a26802302da01a48ca824d0d05031e188802105ba0544a26800109721c1c0f2809301564654087816d031207ec782892d0f02279a010c0210e46016a05bc64325de11c400781511dfa205c136823f0b1a0c5417e8185016e46dc2ec8832816f)) (q (ReplayFast.packedGroup 6 0x50b4a208227037d056e08082c682574894080812b06ca4554228412b86be113c07d8ecf2552036a080c19d06be00f48e58ee517d2067401e81d10a720d7c765828f038e237c44986472552489422780fb1d9e036c5f78bd1173e2f945cc810117c604ac0e4815b042a2e020e4c323005e0ccc2af873c838f139c27282fa833b0c2c0e3844f08aa07249ac819c8393114c2279146833b071c8db819c838f113c07d8ecf00860a9415380db00b5067626b844f01f63b3c27183df039103ee2e080fa82eb2fa41138b8881f7067407d8299054a226a08fcb890e422f1a07dc19d038e0a9c24881d91d62120c2468387039a010c08f8bc701f605d20ecc1c70aee48720e6c19d038e09842bb804324462e220e3c1c7089e016a0e4cbe9089e072406d865e83930a7c5c441c7833a010c06d41bf970a2e3c13f8b86833b123424180371ee60e2a08fc11f1d96047c27184d7236e0f7a08fc19d086e138c26b811f07be010c0df9113032506fe0df88ae823f06741e680430872071c1d6811e838f010c18e8bf2838b224c0dfcb89043e2f1a0cec48d09060e1c90f838483370c445f94195850a317a0c9c31d004647348df418b863a0c540bd4183862e18a20bdc96d23b619848ef831b167505b6174827c826336bc29a8de2808b455c8d380450082043e08d805a817f450409840a1841a220a033c183014215bc18e818b025e455c5d580e30baa15040ca810f017e3a440339058817f0c740c59157030602842ea83cd11ae229c05f410f863a062c8ab8183014217541e688d71dce16cc2a08193114e04bc5d58d7f20b23bd474880bf83364772050c31d031604bc8ab8bab0306170c05081930636063c0ce80ab079a0f4c061805b037e05ec05285671d12477433780bf057a043c0b683892146131a0dfc31d22ae064c01d8190833b02840c781b2832b064c4cd418f8306062c050831d22ae064c2ea81af07a6491c3db933f032106360c6933f206a0af41c48ab0820f4cfc0c740a1820e028416c82bc814306b40c5831d22ae00ec18d813d01e6235c0d88183032a17540979157175602847ad93ef02de1abc61491dd0d42066e2fe86091bd106561b58107836206b418e818b0306041c0c1831d0316455c0c8819387aa1752083c12f22ae2eac7b08c09020e02fc6144191a2ae42940c7d15700b60d2492e8559043a066a0c6c2731192306c421418b83060c3c04b4183863a0c546b840b3830602cc20a8a52831310040088ea3049906160c2840d08462c420c2cb0108222bf20c1c0b3120d05fe9e384ee80af121c245805682f702ac05283d50106266a0bcc573008207420abc9ab15c2269a06fc17b02f2055c01685d5062e037a0bcc02d02f605e20abc15702f706c4055415782ae00b40bcc5d518d5055e18e825902ae174c0ab80ab005a46fc96582cd02ef00b43144157805a055a0bac0ab17120c9ca1741718baa02aca178b53194905be2a08f4882d324cc87691851351058e010825c81c3270449e80e114fd057e139869e809f070402740ed83861874076411f91262f1c1108be880730e6c284803880fb3a242ec406180ea01f40af811f11ca268c4db862d00c2310a0afc62d1a2901f653f8abb138201f449e415d805a210c464813f0212465a0accba917d208ac5e3415781561f420aacc41185a08ac60c40b980fe283a038cbd304ee2e82028cc81044232e2027c583017100e6027803900e1013e027805082a7054c30086071d05054e73b85fb1cf1054630f8686829f11040a3414988c205241028d4682970f243dd41498416118207bc0f721a9051e18a8021008600b4515847100fd05162de821a828315cc608413987b60f642b9839d0ba104de30991e70a5104c680083d682234a8c088412f91262f1c10e8ba8825b03c40b54129a4ba156411084731c95049615880a6822f239c4d28061138901a608b938d00d2047671686611ca9046e462925d0522087c67384591b59045e9c68b191ba5012e495804b11f1045692e8291045a344c72584591cb9044e7288d6d0456378a05cc5bd01d902c601082590172010c0d892188017002c05840c980160322033c00b00cd04460058a86820b002c3ca410380161e9a07bc00b1f2103b60058554803f002c00f40b9836206b403f8989145603b407b862f261202e207bc1b1037d03b607681b100422df2076c1b10042298406a86af01ee008c6f685c901de22dc0f88e5e81d7508c3ad40e58ce2193c31692670945038e29f932481a735bc0698de481bb2f845db827517a9034624784931851025e18a8096817f003c357409787d6010c8cc8311003202fc0688303012e0f3407180dd24ae3d642db8da11b7e18046e340e384fa0a1c17582ed05d20d945e18c2881bb006404b83d3079a0c0c06880bf06220e942a093db01c616dc06e85d081c736ac6a18dbd1b7e00c46e040dd80320f4c1e183d505ee0bc4436934300b603740bc87d909de146428d85f4812f0c0c05f83110032010c01680970b6e0bdc17882e91eb2174413e857101c6142c02d826f0375038e07183a501ca03ac6ee8bcb1bea38142778031077637f2075c229172232dc2778609077632d2072cbb51aa635f42778609077635ea071cbb7172608a45e640d1803202fc1888211012e0f4c1e183cd07aa010c18180d100760d9406e80c31eae) (ReplayFast.packedGroup 6 0x429401d8d7f1eae435c276905c80f700d418d80570baa025c285809900f63d5c24580b5034900d604b805700ce00d403dc5b70baa142c1e983bf078a22c201ac05700ce16dc18e8315006a0bd47718f5902f500d604b80570baa142c7ab848508de019c04c809d00f606cc18d844f063a0c540a58c29015e02d407e82630069025e04e807b00ae0c5418d80a1014602c404b82bc81630c7418a896d00424baa051c0990baa3b8c04282f501a202c40d980a3038609b408281108163175404c8ee305ea03441e183d50a3a13bc2488fd70349028604e8057063a0c54033915703521edc083409d80ae175418e8315013a0f548ab85b7013f3d640c5409d80ae027c18e8315013a11f4910945902f5027602b809f0baa0f0c04e8ee3010a0bd443680b11852125405040b1892202860d6816b21020c6c0b9409f813202760d38066813313b427084e709ba026203dc1af00f5026617980ae80f70c6c04c815d00ae175428481ab0a5e063c8c9805b027e01ea04dc085073d01ee2db85d10ae2005c28f831d062a01ec05c409980ae175428482d9057a06ac297818f0b6e17449a18097a3b2098c95c406f80de397202bc31b00ad01c634093c680df35cc1158dea80af0c5418e8d7100de0bcc17a8c6b010a056491381c300e2042401d90811dda007c0d680ef01d20a3409e850b1eae122402b823f21aa02c2036c06d040e1bd2038c315063a05649138c6b10860af404b84d9078211bc02d8071036214c40558113204602642e4862d1cb9026649e8415162501c618a8843057a01c204bc2bd062a210c18e8159244e13bc2968071862a0c746b8802104ba4bbc11f806d013e4a3a037c31d062a35c46358085244e023c46f93c70a92057c090802100e20af4037852d04b901c604281450386042401d9081116602ec05b406588020f6c0c440398072019400bc6ad002d00e603280990a1206c428b8a3d012e28ec038844f007228c477a8f5b066e10dc8aa83590356019c1f58175015d00e632788fd04aa12bc5708599084e28d49bd8039265a1e7a04bc099036223f412a8a3d1d3a28c45708a35085a1e8c04b4099836217545198fcb0156026c2e58792807306bc31188fd12fe28ec3178a2101320c7404d842d1eb628c401c842700be068c06b409b91fa175451980ab2575026628384b523824ba457f80de812f06c447e8a3b00e2175451980ab01360c7495d407180b628f43278a3b013213f431685c901ca1a2451887bd1e664214844819f146901960108a38809b06b409f402f86c2011c3018241047e33d46608d4f1b1200bc0f6804d0afe4f4c0ef405595961054492405181420522021c13f010a3bb4285803b20fa4f7c00782472539006602a8051012e0c440a3830d062a053c00c86a31a0209d440540198622025c028809d03820154186831500ca021418182f105de00640a3804306ca42040d680f301de04fc06e8d5b08ca142c06c8071211e3a7c30c823f022e08ac13a8e4080e3054c2a185b880ab0704028809706220c3418a816d00861a8c02a81ad08e2008412a807080ab0ce40a38043183601520e0c1c100a2025c188831506060ba441741c18622051c18683151aa105b61748302813b01440a38303061a0c540b68315061a014404b8311028e3504351828310150146188809706be01440e08315061a51041818147038e027474241c186be01440219001012e00640f58315061a0c44a2081470a1607041ef846f09120e6c1ce93a703aa1a9429b83030bea02742ef93f11cfd071e0a3863500b5070628580a6837f122409240518622025c0df831500a2323a0dfc315061a51040a3830305d232f464e82791929025e1868096833b179431c41758b661a1a0b8cc0915e905966e982791b99056e0de81c11ae104ae24d848902d642040b9406398d6016459c80aa80bb182492e40498092018c4ac805d13b5018e02489b300c601fa07bc1c1043203da08bcd7d1af234cc60e94351b0100a665491bf1aea08cc11880290aba332c89e8d90820316dc8df4071805a01c2071c0931d3a06bc166802d00762bd402d85a701a6478475d88c71d69005e3328016817b07f42ea40178cb200b400b80e3017a04042bb856d0c510406016940081c7040418f40bd802e159c2b78176802f02f40d880e3005a06f40e080171ba102a62ea80a91ba1040611a86a881f7077496840d581aa045a06dc5bd0b6235c206ac755154e2afa03fc07f11ea008447886ad005a23cc0b885c91d3a397c474816f237901fe47985c901f61ef403f88e72166238c0d580da80ff03ec08088ed0f7a3ccc06a869511e641d42ed812b11e223840b8842d03720c6c0b2807e82571f1c7aa930d11e5040607d87bd1e66424c47940fb91e64e8428288e081b7008447840d5804200b434a807181aa241a005c44f00b601c40058043236d01c6038800b089e03ec76780db0ae60eba038c1790017113c22a8071025601c422780fb1d9e056c005829b01b5002e03888a302b6040422780fb1d9e06f4273849101b615dc005415b82b601c422780fb1d9e114c22a804306be0da44498227171a2e148dd8459171d056e038844f01f63b3c0ad88b928822fa20adc44f08aa04ae0208299028501c6080812b17b62f4c0ad814700e209e48aa8c0082b72fa4095c12b02b608c44498175028e))) (q (q (ReplayFast.packedGroup 6 0x1c404d831d00725092038c039013a021403890988073006404e86950136391418d8e2d063a379c01c8d8f03de01f404080850482051466382e1241a23541844081803201f404d8039063a35c404091e50bb10206040824480fb006404d831b00720c7463582c1154a3974198811c8073006404d831d0142006401c809d01361a8418e8de717d22fac11f8d710e1639543048e51079603cc03e40398032026c18e8039014308fc41940398032026c18e945b047e39446b880390e16395202cc0191ae20164124409d813a1abc04d409d8032026c18e8de717d22fac29681b1035614c40f086010072396c72a85830142028c04e902306023b1204ec01907ee056c2dc85f50702040c04e80da81470b2c07f85b88143006404d831d03c200e472a8de70c02396c12a81b104a602ac652883318d6090411f8799243e331c6c7835d188248342c881b48137006472f407b803201ec72e40938032399203fc01912a601bc18d8179056901be00c915500de0b0c8ab40798032477a039c019126501be00c9155058617547738bab025e0f542d98d7f126601860d4806680bf00645f940558032394a024c0ab0032012474e85a703ad01260d780930156006400b8e9d0092000c2d38e5917e23ad484684b304aa05340d58ebb00aa4a340dc807301a9015602f8061084e015202fc06104aa162c0ab805f033a2b2a030c64f0a2601fc4928119121a0d340754059807a435a026c0190fa1012e00c9400808b0064011402d80322aaa013d3fb02d5007e09d80c30285007602690808027378c3068de88013093c12a837900dd000e0098a510a0e000c016801b003a012c00980030a0e294400d8009003b004c0d781b10f6e05c4055401b835606c4016831d0a62007a009c003039e005c0d881af005a000c00d8045062e190c0ae851f00b202ac74e82a9002608c400e80b8802706c40d7802d000606ac02d813f0036011418b864302ba01640558e9d055214241fb85172802066c60885d121a20d242da81b90fb2030406783812412004c1708cd5004e39ea02cc7d1009704042e84045803601140d8802d18d602ac02c81ab01c60c7a022c01b000600b476a8932803706bc09f805b0356000c0d8802d063a14c429686430036007e033800100da3b54031401b83a643ec02591130089000e0d8802d000629442b9857700360c74298852d035e016c09f804a8037000c6dd8017000615dc2b9856d2002294429c8537036206ac0d7805b003e006c055401f8006294402d802d0aee15cc2b690010306045200dd0231d3a17d47608635002718b407040038006004a004c02d0fa1000e004856f0baa159c2b8930700060c5c2ea81af036200b474e85090a2e06ac05e85331266026c09f805b09064ae400d8e1b05e6015c8ef401b956201843878078802706ac00481b1005a004c18b805918d6038c05540138012000c0d7853b036200b428384b51db20fcc84087d0801306c4016831d0a5e14c4000852d063606ac001806700da4d0c03140038c8600b40d7815d0006007c25d80128007006c00480070006005c28f802d0c8606bc09f815d0a72016c0d581b100ce0c7429880010a5a01b405c806304a63d642b888b1031a01e200fc01b001200b43218539014206c401f80ab1d3a03142d3857a803700b4321853b0a7206c400280a3063e006c24d80a9003e02ac74e85a702ed02a611882172549028e00a800d035606c40168067063a14c429682171166023c4588062803700b432181af02ba14e40d8831f0036007c0558e9d0025007e016801f1ba1006e00a8231042e4b3a004c539001204140d8802d014a016c0d7813f0012190c00d800101431f4400fc643005a3d64314401b836200b405292b50582078c00f810d09ba040c1a3821b063a02a46e88533078a006c067409d873a06da044c08f02fd01ee6f5822d194d01b6442808e80d335c44199223244a15dc03440519bce39542ff8e5a809f328c4d68de48097400408a803d0bb202ac04380be806b00d48e58000806b175401a83cf063a0c54000911310d61c4c0e285b500a20504027826504c61abc0d5804b030d014638981410b664262025c089049100d600085d5009e014414c80350095014628588dc809f17540008035228250cc961900100970c7418a9113021d00d68aa861d0536451c80080ca80030c7418a80350002455c1618c6a8073180c3048de6805f282401c830514c10006000831d062a17546b88085015a00fc05580e928b600d430e80510ad2013c45f85a280030c6c01a861d063a0c541d2807b1ae2489c0ac8085013a0bd4179828d077a044c04b802f0ad2013c07685870b12192412580e901ce0fdc8408155019a169c0d58ef501660004036804b082a2b72017c315063a044c6b8808501a6014484086091bc2156c0174051862a0c7406981130636024c0d881ad035203bc0aa838906ce01445098acf134e29a471b84ad02c2481a04bc39d012d027618e831500f635c40428159244e00d430e808f11be4f1c04b810b030e06ac09086ae812f14e4277850b0c7d01ee01a831d062a15bc1ea807b1dc62eac097899b1dc6019c18e88a70342092203dc07b01320604033407b806a15bc18a93b701da098c2a140579dc60bd4614403580ae175418e8315012e113c28580350a3a06a403d915707a6) (ReplayFast.packedGroup 6 0x5c0348023003a001400b919b007a004c0418041050600c2011c01d001a005c1b5401d8baa00141e68003035e1e8c17287b7267d005e2ea8005010a420400b851700060314159848300ad005e0429081007a024412785b70baa0f4c1ea85c3000a3b9c04c846f057a03e40404015800a01c2008c16b0089002e002804c800f02ac02640058b8200440d78005239617640558027010e14241eb85310092013a002c0110b823e3402d8015000e0c7400240078b8202740bc90590159001600a80110356145c02e800b005217542b987130a1207442da8005000e3cbc0c3401580ba005400b856d1db607440028f2f0435005e2e080111f1a444c00a8017046a00ac01c401780b600f42e086470b8a02a200ac011222617047c6805d063a005427484eb011e00649158034802b17040088517002e06ac889831d0a6214bc00a801d0a5a04e4011831b005a08fc12083f9093201aa016c04721a6169a011cb49005a011c011914f0116014a016c3310b7a0e141aa85f4802301742e0800d00da009403a9113005a0c74357808901461a041ef8127002206f42f980f722c6072c064402d80da009403a9113004a00342e0802d046608d404480a300ca0f7c4de805480eb01a4006406d875a00341b5805d80063b2c00f40598b82191c04480a908de016a01bc075009d00ae02e85f700b1009600f8263001900462228010803f007c18e80370089007e00f802b0049006600c806c8013006400440438032010a031c01900c502c600c817a815f006406d40ad8032046a054c0190229025600c8094814f006431440a380322212050c0191191027600c88328137006441540998032210a04bc01918d5024e00c80fa811300647d14083803235d203dc0191ae101be00c82fa80d300640be405d80323962027c0191889010600c8e62807b006418f402b8032016c8008ec326b6046c8898114804b00f400f805b0056006455580390636190c012403d803e016c0dd85c9007200ae00c90012586444c38986370235007e00c803d1556006401e9001001a0c6c494804100720084136802f154a16a40159433003d00ae00c807b050a00ac1168cf08083006418d800d1f464ad4053403da002175496183eb019500d600c805b1d860452015c019032a01ea008c011003b00e400c81971941005600c811e80270064719400d801a00ac0028145002a4f1c84c86ae801b006400a831b001a0c74009802b003a24a401c81d10ada15dc03d86610032328c1168de48057003400a831d06360064034402384961c2c0234013801a005401e803900020c6c0098023005600d201ec019063a35c463588df0b7e1524042922702b20c6c01d90811dda06b40d493ef0112025c285813c806b0acc017c5c91639008e00c800d0072005418e8d7118d60214000831b0026008c84082b30b9228b2011c019002a0c7400691cf03520484010802e802b005400680230067006454b40238032003400a90ed1556007646f85392445005600c8015001a0074014922504b23b2c9548023004e0b7c314402980322ada00ec019002a003411a8039004616ac730401580320034a0087d1010a04b401140138032003413980390026008c00a80370ac2500200ac01902d237b4555822b11be00cc9318d7480270064139831d0636004c6b88c6b02b2489c00080fb1192021446f8eed210200749e38549012e03cc23281f68027006418d831d007209cc800801303a6454c29d8029257a09c4392801510664e3405681290fee016a014c01904e6004c0e9853922a6009446f938d02ca08846d382791b45009600c892900f6059413c822d1921004e00c8273000a001c01e8041106624a410d854904e222ec11680f4801b0094006831d063600d4009800f803203ec03788c8801b006401282730046003c77192b9001a001400a914123be093c12c819923a20a22007c019004a2fcc5fa802304e617540b4819301e205ac8e683d501063a242da800f256605448a14025809e00940148031803217541d2802317ea2fcc0c980f102d647341e983cd07aa020c6ba8e4d00aa16d40918e3300623d6472c40298032009402785b71dc608d43898f591cb200a473040258032013c0128ee303e1009600c805d009e17544d483cd0049017600c804f00ba26a48e5893280bb00640278ee323be487c011404f80ba004e04985d500260f4c1ea86af0e2616cc0a086ab037e4162009c01901261c4c2d985731daa15040a0831d0baa1abc35590590912142c09283c5078e04c40098609009d024e01a831b063a024c0bc80190ae63b541f585d5056e4004065810e812715cc76a8141006a43ec063831d0491017600c803506360c742ea805d22ae018403383d50f6e069c1f58093056a30240c840938ade01bc159864080bb006401a831b063a17542db8ee32572026428583c9079e024c7ac91db1dce006402d82b50e9a017204cc0192572023418e8ee3244211f40478035063613bc16183eb056a003c0ba408191f628ac50784290956166c09b407d80322fd2038c019237d016600c8e6080a3006402840578132015a028d14300de4fda01cc01901360c7404e869500720164652883318d600647228de71cb6095412980510e16487c6c78c4103b61c5438b87350d960c240da82e106ba4624944405981360c7401c807100b2)) (q (ReplayFast.packedGroup 4 0xa000c003000a025c079807b000e00cc042800d000606b418d80010112028c159803b1dda0f5c1b691d700ee1aba002c005000e0b0c004831b00020ad2004c00505861754003835b00be01e402b807f057500160028002800f003400181ad00121a040038021145626fc58e802f0072059c2ea83eb00b6142c8cc80951eb612240b786a50162018402190a4800f001c0064009801a058c003c007000606b418d80010112028c00780a10126025c09f8465200a3d82003c0730066017c03e807900a2015c2ea400580c201ca001c005000e0c6c000831d0012000c2968531003606ac15a856f00ce00640314009800a001c18d8001063a003435780690d02026c03781b3011a002c0559081014a05ac09590bf0566024c01f81350d5606ec02d8643015e08fc2f985c900220024155401181560f347ac838d03ce2ac40c2892114ca0f9c507400b800e0014000800d063a01a404b85b70586027a003c007062e001403c800b010a004400383170016001428b80030356004c04280ab2102029407180c50906015c16182ba8027001c18b801480170014003831700e5001e00280130096001c0098005009a021400840078026002c0028006801706bc74e800b009200da005c00b0027004c2db82c31eb2029a00ac00500f1004e00a801d001a) (ReplayFast.packedGroup 2 0xc002800d0002001c01280a300d2022488985c107bd000e004800304b217540028001000e0094006803d0b8a0162004c001000a00340038889003d001e00091cb0006001400680f3000e0024911828f0af2022403480a307ae47b2004c00700060014099800c800f3b2c000c0050006096400040058362))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29767 : (runProg 6 (evenMask 217) (s29767,get4 s29767 0) p29767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h56 h60 h64 h78 h80 h84 h87 h91 h96 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u95 := (R u96 (R u91 (R u87 Z1603 87) 91) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29767 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4048,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R Z5064 u78 78),Z1003,Z1003⟩,⟨Z2049,Z6694,Z2049,Z2049⟩,⟨(R u56 Z2850 56),Z7679,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4443,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z5246,Z1321,Z1321⟩,⟨(R u43 Z2225 43),(R Z6970 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3147 109),(R Z7848 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4760 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1546 96),Z5620,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u45 Z2337 45),Z7246,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3462⟩,⟨⟨(R u109 Z660 109),(R Z4912 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1880,(R Z5994 u30 30),Z1880,Z1880⟩,⟨(R u49 Z2588 49),(R Z7485 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3759⟩⟩,⟨⟨⟨Z35,(R Z4113 u126 126),Z35,Z35⟩,⟨(R u22 Z1099 22),(R Z5116 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u56 Z2065 56),Z6796,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2942,(R Z7729 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z277,Z4531,Z277,Z277⟩,⟨Z1345,Z5297,Z1345,Z1345⟩,⟨(R u43 Z2243 43),(R Z7003 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3239⟩,⟨⟨Z474,(R Z4786 u84 84),Z474,Z474⟩,⟨Z1678,(R Z5652 u126 126),Z1678,Z1678⟩,⟨(R Z2456 u64 64),Z7285,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3555⟩,⟨⟨(R u80 Z752 80),Z4936,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u109 Z1931 109),Z6218,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7577 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4166 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1190 87),(R Z5159 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2097,(R Z6852 u30 30),Z2097,Z2097⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7765 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z335,Z4632,Z335,Z335⟩,⟨(R (R u91 Z1407 91) u95 95),(R Z5365 u84 84),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u45 Z2298 45),Z7114,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3328⟩,⟨⟨Z509,Z4850,Z509,Z509⟩,⟨Z1774,Z5746,Z1774,Z1774⟩,⟨(R u113 Z2511 113),Z7421,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4989 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1976,(R Z6446 u64 64),Z1976,Z1976⟩,⟨(R u113 Z2726 113),(R Z7626 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3875⟩⟩,⟨⟨⟨Z160,Z4236,Z160,Z160⟩,⟨(R Z1278 u27 27),(R Z5186 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2196,Z6913,Z2196,Z2196⟩,⟨(R u60 Z3067 60),(R (R Z7795 u30 30) u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4733 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1466,(R Z5403 u84 84),Z1466,Z1466⟩,⟨(R u109 Z2321 109),Z7200,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3403⟩,⟨⟨Z579,(R Z4881 u126 126),Z579,Z579⟩,⟨Z1849,(R Z5821 u126 126),Z1849,Z1849⟩,⟨(R u49 Z2529 49),Z7448,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3688⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z5031,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1995,(R Z6568 u64 64),Z1995,Z1995⟩,⟨(R u56 Z2792 56),(R Z7653 u30 30),(R u56 Z2792 56),(R u56 Z2792 56)⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4069,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1007,(R Z5068 u78 78),Z1007,Z1007⟩,⟨Z2053,Z6725,Z2053,Z2053⟩,⟨(R u56 Z2859 56),Z7683,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u65 Z231 65),Z4447,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1330 u30 30),Z5263,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2229 107),(R Z6974 u95 95),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z4766 u78 78) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u32 32),Z5627,(R (R (R Z1594 u23 23) u27 27) u32 32),(R (R (R Z1594 u23 23) u27 27) u32 32)⟩,⟨(R u109 Z2357 109),Z7253,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3467⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4916 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1886,(R Z6066 u30 30),Z1886,Z1886⟩,⟨(R u113 Z2605 113),Z7508,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4120,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1107 22),(R Z5121 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u56 Z2069 56),Z6812,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2956,(R Z7735 u30 30),Z2956,Z2956⟩⟩,⟨⟨(R Z296 u86 86),(R Z4548 u126 126),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1349,(R Z5305 u126 126),Z1349,Z1349⟩,⟨(R u43 Z2247 43),(R (R Z7008 u30 30) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3262 u95 95)⟩,⟨⟨Z478,(R Z4793 u84 84),Z478,Z478⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5724,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7291 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3569⟩,⟨⟨(R u96 (R u80 Z811 80) 96),(R Z4944 u84 84),(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨Z1950,(R Z6314 u30 30),Z1950,Z1950⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7593,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4171 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u87 Z1198 87) u95 95),(R Z5166 u78 78),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R Z2101 u120 120),(R Z6868 u64 64),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R (R Z7775 u30 30) u64 64) u95 95),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z345 87),Z4656,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u91 Z1411 91) u95 95),(R Z5372 u84 84),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u45 Z2306 45),(R Z7143 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3352⟩,⟨⟨(R u43 Z519 43),Z4854,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1782,(R Z5794 u126 126),Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R Z7425 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3653⟩,⟨⟨Z907,Z5005,Z907,Z907⟩,⟨Z1983,(R Z6460 u30 30),Z1983,Z1983⟩,⟨(R u56 (R u22 Z2749 22) 56),(R Z7632 u64 64),(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩,Z3879⟩⟩,⟨⟨⟨Z176,(R Z4270 u84 84),Z176,Z176⟩,⟨Z1286,(R Z5199 u84 84),Z1286,Z1286⟩,⟨Z2203,Z6935,Z2203,Z2203⟩,⟨(R u60 Z3076 60),(R Z7831 u64 64),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u80 Z381 80),Z4742,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1497,(R Z5411 u84 84),Z1497,Z1497⟩,⟨(R u109 Z2325 109),Z7223,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3433⟩,⟨⟨(R Z590 u16 16),(R Z4887 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1858,(R Z5830 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R (R Z7453 u30 30) u95 95),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3712⟩,⟨⟨Z991,Z5037,Z991,Z991⟩,⟨Z2017,(R Z6586 u30 30),Z2017,Z2017⟩,⟨Z2804,(R Z7657 u30 30),Z2804,Z2804⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4078,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R Z5077 u78 78) u84 84),Z1042,Z1042⟩,⟨(R u56 Z2057 56),Z6758,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7693,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z244,(R Z4464 u126 126),Z244,Z244⟩,⟨Z1337,(R Z5283 u126 126),Z1337,Z1337⟩,⟨(R u107 Z2234 107),(R Z6983 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3183 u30 30)⟩,⟨⟨Z460,Z4773,Z460,Z460⟩,⟨(R u96 (R u80 Z1665 80) 96),Z5633,(R u96 (R u80 Z1665 80) 96),(R u96 (R u80 Z1665 80) 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7259 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3500⟩,⟨⟨(R Z696 u30 30),Z4924,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1890,(R Z6098 u64 64),Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R (R Z7538 u30 30) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4138 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1175 87),(R Z5139 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2080,Z6824,Z2080,Z2080⟩,⟨(R u60 Z2960 60),(R Z7739 u30 30),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z300,Z4592,Z300,Z300⟩,⟨Z1353,(R Z5343 u84 84),Z1353,Z1353⟩,⟨(R u43 Z2251 43),Z7023,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3317⟩,⟨⟨Z495,Z4827,Z495,Z495⟩,⟨Z1754,Z5731,Z1754,Z1754⟩,⟨(R u80 Z2481 80),Z7406,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3608⟩,⟨⟨(R u96 (R u80 Z823 80) 96),(R (R Z4950 u84 84) u126 126),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨Z1964,Z6338,Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R Z7600 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4188 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1213 22),(R Z5172 u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6872,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7783 u30 30),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z354,Z4674,Z354,Z354⟩,⟨(R u60 Z1428 60),(R (R Z5388 u84 84) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2311 45),(R Z7169 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3373⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4869,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u43 Z1801 43),Z5801,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2519 113),Z7432,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3665⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z5011,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1987,(R Z6498 u30 30),Z1987,Z1987⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z7642 u64 64),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩,Z3883⟩⟩,⟨⟨⟨Z189,(R Z4294 u84 84),Z189,Z189⟩,⟨Z1305,(R Z5207 u84 84),Z1305,Z1305⟩,⟨(R u43 Z2210 43),Z6942,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3108 45),(R Z7836 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z391,Z4746,Z391,Z391⟩,⟨Z1501,Z5601,Z1501,Z1501⟩,⟨Z2329,(R Z7229 u30 30),Z2329,Z2329⟩,Z3439⟩,⟨⟨(R u80 Z604 80),Z4893,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1863,(R Z5841 u126 126),Z1863,Z1863⟩,⟨(R u113 Z2554 113),(R Z7457 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3719⟩,⟨⟨Z995,(R Z5045 u126 126),Z995,Z995⟩,⟨Z2028,(R (R Z6597 u30 30) u64 64),Z2028,Z2028⟩,⟨(R u87 Z2831 87),Z7668,(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4096,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1083 87),(R (R Z5082 u78 78) u84 84),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u56 Z2061 56),(R Z6784 u30 30),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2921 113),(R Z7701 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z262,Z4520,Z262,Z262⟩,⟨Z1341,(R Z5290 u126 126),Z1341,Z1341⟩,⟨(R u107 Z2239 107),Z6996,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z469,Z4778,Z469,Z469⟩,⟨(R u96 Z1669 96),(R Z5641 u126 126),(R u96 Z1669 96),(R u96 Z1669 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7276,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3510⟩,⟨⟨(R Z746 u16 16),Z4930,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1913,(R Z6134 u30 30),Z1913,Z1913⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7570 u95 95),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4156 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1181 87),(R Z5143 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2088,Z6842,Z2088,Z2088⟩,⟨Z2971,Z7755,Z2971,Z2971⟩⟩,⟨⟨(R Z323 u23 23),(R Z4616 u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1357,(R Z5347 u84 84),Z1357,Z1357⟩,⟨(R u107 Z2272 107),(R Z7033 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3322⟩,⟨⟨Z505,Z4832,Z505,Z505⟩,⟨Z1769,Z5738,Z1769,Z1769⟩,⟨(R u113 Z2507 113),Z7413,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4983,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1969,Z6362,Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R (R Z7611 u64 64) u95 95),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3866⟩⟩,⟨⟨⟨Z141,Z4212,Z141,Z141⟩,⟨(R u96 (R u87 Z1235 87) 96),(R Z5178 u78 78),(R u96 (R u87 Z1235 87) 96),(R u96 (R u87 Z1235 87) 96)⟩,⟨Z2175,(R Z6883 u64 64),Z2175,Z2175⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7790 u30 30) u64 64),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z365,(R Z4702 u126 126),Z365,Z365⟩,⟨(R u96 (R u91 Z1440 91) 96),(R (R Z5395 u84 84) u126 126),(R u96 (R u91 Z1440 91) 96),(R u96 (R u91 Z1440 91) 96)⟩,⟨(R u109 Z2315 109),Z7190,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3392⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4875,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u107 Z1828 107),Z5810,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),Z7440,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3680⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5027 u126 126),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1991,Z6550,Z1991,Z1991⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),Z7647,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩,Z3954⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4425,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,Z5240,Z1311,Z1311⟩,⟨(R u43 Z2216 43),Z6961,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3124 45),(R Z7841 u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4752 u78 78) u84 84),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1514 u95 95),Z5607,(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u45 Z2333 45),(R Z7237 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3455⟩,⟨⟨(R u45 Z628 45),(R Z4904 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1870,Z5856,Z1870,Z1870⟩,⟨(R u113 Z2558 113),(R Z7473 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3735⟩,⟨⟨Z999,(R Z5056 u126 126),Z999,Z999⟩,⟨Z2044,(R Z6650 u64 64),Z2044,Z2044⟩,⟨(R u56 Z2843 56),Z7674,(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4050 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,(R Z5065 u78 78),Z1004,Z1004⟩,⟨Z2050,(R Z6697 u64 64),Z2050,Z2050⟩,⟨(R u56 Z2852 56),Z7680,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z225 65),Z4444,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1322,Z5259,Z1322,Z1322⟩,⟨(R u107 Z2226 107),Z6971,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3150 109),(R Z7850 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z429,(R Z4761 u78 78),Z429,Z429⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R Z5623 u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u45 Z2338 45),(R Z7247 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3463⟩,⟨⟨(R u109 Z663 109),(R Z4913 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1882,Z6014,Z1882,Z1882⟩,⟨(R u113 Z2602 113),(R Z7488 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4114 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1101 22),(R Z5118 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u56 Z2066 56),Z6800,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2946,(R Z7732 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z286,Z4532,Z286,Z286⟩,⟨Z1346,Z5298,Z1346,Z1346⟩,⟨(R u43 Z2244 43),(R Z7004 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3248⟩,⟨⟨Z475,(R Z4788 u84 84),Z475,Z475⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5718,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),(R Z7286 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3560⟩,⟨⟨(R u80 Z755 80),(R Z4939 u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1939,(R Z6230 u64 64),Z1939,Z1939⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7579 u30 30),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4168 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1193 87),(R Z5160 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2098 u120 120),(R Z6854 u30 30),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7768 u64 64),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4644 u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u91 Z1408 91) u95 95),(R Z5367 u84 84),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u45 Z2299 45),Z7131,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3337⟩,⟨⟨(R Z510 u78 78),Z4851,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1775,(R Z5752 u126 126),Z1775,Z1775⟩,⟨(R u113 Z2512 113),(R Z7422 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4990,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1979,(R Z6448 u64 64),Z1979,Z1979⟩,⟨Z2734,Z7628,Z2734,Z2734⟩,Z3876⟩⟩,⟨⟨⟨Z161,(R Z4246 u126 126),Z161,Z161⟩,⟨(R u91 Z1281 91),(R (R Z5192 u78 78) u126 126),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2197,(R Z6916 u64 64),Z2197,Z2197⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7796 u30 30) u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4734,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1477,(R (R Z5406 u84 84) u126 126),Z1477,Z1477⟩,⟨(R u109 Z2322 109),(R Z7201 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3417⟩,⟨⟨(R Z586 u16 16),Z4882,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1850,Z5823,Z1850,Z1850⟩,⟨(R u49 Z2530 49),Z7449,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3707⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R Z5034 u126 126),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1996,(R Z6574 u30 30),Z1996,Z1996⟩,⟨(R u56 Z2793 56),(R Z7654 u30 30),(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,(R (R Z5071 u78 78) u126 126),Z1008,Z1008⟩,⟨Z2054,(R Z6730 u64 64),Z2054,Z2054⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7684 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4448,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1333 u30 30),(R Z5266 u126 126),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2230 107),Z6976,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4767 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1662 96),(R Z5630 u126 126),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u109 Z2360 109),Z7255,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩,⟨⟨(R Z693 u16 16),(R (R Z4919 u78 78) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1887,(R Z6068 u30 30),Z1887,Z1887⟩,⟨(R u113 Z2613 113),Z7526,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4124 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1108 22),(R Z5122 u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2076,Z6819,Z2076,Z2076⟩,⟨(R u60 Z2957 60),(R Z7736 u30 30),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4549,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1350,Z5306,Z1350,Z1350⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7012 u95 95),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R Z3263 u95 95)⟩,⟨⟨Z483,(R Z4794 u84 84),Z483,Z483⟩,⟨Z1731,Z5726,Z1731,Z1731⟩,⟨(R u80 Z2476 80),(R Z7292 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3570⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R Z4945 u84 84),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1955,(R Z6316 u30 30),Z1955,Z1955⟩,⟨(R u49 Z2682 49),(R Z7596 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4172 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u87 Z1199 87) u95 95),(R Z5167 u78 78),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6869,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2999,(R Z7778 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u87 Z346 87),(R Z4666 u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u91 Z1412 91) u95 95),(R Z5383 u84 84),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u45 Z2308 45),(R (R Z7144 u30 30) u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3357⟩,⟨⟨(R u43 Z521 43),(R Z4857 u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1784,Z5796,Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R Z7426 u95 95),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3654⟩,⟨⟨Z929,Z5006,Z929,Z929⟩,⟨Z1984,(R Z6490 u64 64),Z1984,Z1984⟩,⟨(R u56 (R u22 Z2750 22) 56),Z7633,(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩,Z3880⟩⟩,⟨⟨⟨Z182,(R Z4272 u84 84),Z182,Z182⟩,⟨Z1287,(R Z5202 u84 84),Z1287,Z1287⟩,⟨Z2204,(R Z6937 u30 30),Z2204,Z2204⟩,⟨(R (R u60 Z3077 60) u64 64),Z7833,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z382,Z4743,Z382,Z382⟩,⟨Z1498,(R (R Z5417 u84 84) u126 126),Z1498,Z1498⟩,⟨(R u109 Z2326 109),(R Z7226 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3434⟩,⟨⟨(R Z591 u16 16),Z4888,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1859,Z5831,Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R Z7454 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3713⟩,⟨⟨Z992,(R Z5040 u126 126),Z992,Z992⟩,⟨Z2018,(R Z6588 u30 30),Z2018,Z2018⟩,⟨(R u87 Z2828 87),(R Z7658 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1050 22),(R (R Z5079 u78 78) u84 84),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z2058,Z6762,Z2058,Z2058⟩,⟨(R (R u56 Z2866 56) u64 64),Z7695,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z247,Z4468,Z247,Z247⟩,⟨Z1338,Z5284,Z1338,Z1338⟩,⟨(R u107 Z2236 107),Z6988,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z463,Z4775,Z463,Z463⟩,⟨(R u96 Z1666 96),(R Z5636 u126 126),(R u96 Z1666 96),(R u96 Z1666 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7261 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3501⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4926,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u45 Z1892 45),(R Z6100 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,Z7567,Z2626,Z2626⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4140 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1177 87),(R Z5140 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2082,(R Z6828 u64 64),Z2082,Z2082⟩,⟨(R u60 Z2961 60),(R (R Z7740 u30 30) u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z309,Z4596,Z309,Z309⟩,⟨Z1354,(R Z5344 u84 84),Z1354,Z1354⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7024,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3318⟩,⟨⟨Z499,Z4829,Z499,Z499⟩,⟨Z1755,Z5732,Z1755,Z1755⟩,⟨Z2482,(R Z7410 u64 64),Z2482,Z2482⟩,Z3609⟩,⟨⟨(R u80 (R Z825 u78 78) 80),(R Z4951 u84 84),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1965,Z6342,Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R Z7601 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4192 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 (R u22 Z1214 22) 56),(R Z5173 u78 78),(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6873 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3037 107),(R (R Z7786 u30 30) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z357,Z4676,Z357,Z357⟩,⟨(R u60 Z1429 60),(R Z5389 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2312 45),Z7170,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3375⟩,⟨⟨(R u107 Z551 107),Z4870,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1815 107),Z5802,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),(R Z7433 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3672⟩,⟨⟨(R Z933 u84 84),Z5022,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1988,Z6518,Z1988,Z1988⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7643 u30 30),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,Z3884⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4296 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1307,Z5236,Z1307,Z1307⟩,⟨(R u43 Z2212 43),Z6944,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3115 45),Z7837,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u80 Z394 80),(R Z4749 u126 126),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1509,Z5602,Z1509,Z1509⟩,⟨(R u45 Z2330 45),Z7233,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3451⟩,⟨⟨Z615,(R Z4896 u126 126),Z615,Z615⟩,⟨Z1866,(R Z5845 u126 126),Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R Z7459 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3722⟩,⟨⟨Z996,Z5046,Z996,Z996⟩,⟨Z2032,(R (R Z6598 u30 30) u64 64),Z2032,Z2032⟩,⟨(R u87 Z2833 87),Z7669,(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1093 u86 86),(R (R Z5083 u78 78) u84 84),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2062,Z6787,Z2062,Z2062⟩,⟨(R u113 Z2924 113),(R Z7703 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u22 Z263 22),Z4524,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1342,Z5292,Z1342,Z1342⟩,⟨(R u107 Z2240 107),Z6997,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3235 u64 64)⟩,⟨⟨Z470,Z4779,Z470,Z470⟩,⟨(R u96 (R u80 Z1670 80) 96),Z5642,(R u96 (R u80 Z1670 80) 96),(R u96 (R u80 Z1670 80) 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7278,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3519⟩,⟨⟨(R Z747 u16 16),Z4931,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1918 109),Z6174,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7571,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4160 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1184 87),(R (R Z5146 u78 78) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2090,Z6843,Z2090,Z2090⟩,⟨Z2982,Z7757,Z2982,Z2982⟩⟩,⟨⟨(R u87 Z329 87),Z4620,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1358,(R (R Z5350 u84 84) u126 126),Z1358,Z1358⟩,⟨(R u107 Z2273 107),(R Z7035 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3325⟩,⟨⟨(R Z506 u78 78),Z4833,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1770,(R Z5741 u126 126),Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R Z7414 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4984,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1972,(R Z6366 u30 30),Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z7614,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3868⟩⟩,⟨⟨⟨Z151,Z4220,Z151,Z151⟩,⟨Z1254,(R (R Z5181 u78 78) u126 126),Z1254,Z1254⟩,⟨Z2176,Z6904,Z2176,Z2176⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7791 u30 30),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z366,(R Z4704 u126 126),Z366,Z366⟩,⟨(R u91 Z1442 91),(R Z5397 u84 84),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2316 109),Z7191,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3393⟩,⟨⟨Z565,Z4876,Z565,Z565⟩,⟨Z1833,(R Z5816 u126 126),Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z7442,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3683⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z5028,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1992,Z6554,Z1992,Z1992⟩,⟨Z2787,Z7648,Z2787,Z2787⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4426,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1315,Z5241,Z1315,Z1315⟩,⟨(R u43 Z2222 43),(R Z6962 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3125 45),(R Z7842 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u80 Z399 80),(R Z4755 u78 78),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R Z1515 u95 95),Z5617,(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u45 Z2334 45),Z7238,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3456⟩,⟨⟨(R u45 Z634 45),(R (R Z4905 u78 78) u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1875,(R Z5862 u126 126),Z1875,Z1875⟩,⟨Z2574,(R Z7478 u64 64),Z2574,Z2574⟩,Z3739⟩,⟨⟨Z1000,(R (R Z5057 u78 78) u84 84),Z1000,Z1000⟩,⟨Z2046,Z6674,Z2046,Z2046⟩,⟨(R u56 Z2844 56),Z7675,(R u56 Z2844 56),(R u56 Z2844 56)⟩,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4052 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R Z5066 u78 78),Z1005,Z1005⟩,⟨Z2051,(R Z6710 u64 64),Z2051,Z2051⟩,⟨(R u56 Z2853 56),(R Z7681 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4445,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1323,Z5260,Z1323,Z1323⟩,⟨(R u107 Z2227 107),Z6972,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3151 109),(R Z7851 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4762 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1588,Z5624,Z1588,Z1588⟩,⟨(R u45 Z2339 45),(R Z7248 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3464⟩,⟨⟨(R u109 Z664 109),(R Z4914 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1884,Z6034,Z1884,Z1884⟩,⟨(R u113 Z2603 113),Z7502,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4115 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1102 22),(R Z5119 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2067,Z6801,Z2067,Z2067⟩,⟨(R u60 Z2947 60),(R (R Z7733 u30 30) u95 95),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4534,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1347,(R Z5301 u126 126),Z1347,Z1347⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7005 u30 30),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3260 u95 95)⟩,⟨⟨Z476,(R Z4790 u84 84),Z476,Z476⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5720,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7288,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3564⟩,⟨⟨(R Z776 u95 95),(R Z4941 u84 84),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1943,Z6294,Z1943,Z1943⟩,⟨(R (R Z2677 u84 84) u120 120),Z7584,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4169 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R Z5163 u78 78) u126 126),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R Z2099 u120 120),(R (R Z6855 u30 30) u64 64),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2996 u124 124),(R (R Z7772 u30 30) u95 95),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u87 Z340 87),Z4648,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u91 Z1409 91) u95 95),(R Z5368 u84 84),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u45 Z2300 45),Z7135,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3339⟩,⟨⟨(R Z511 u78 78),Z4852,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1780,Z5789,Z1780,Z1780⟩,⟨(R u113 Z2513 113),Z7423,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3639⟩,⟨⟨Z883,Z5003,Z883,Z883⟩,⟨Z1981,Z6454,Z1981,Z1981⟩,⟨(R u56 Z2736 56),(R Z7629 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3877⟩⟩,⟨⟨⟨Z164,(R Z4248 u126 126),Z164,Z164⟩,⟨(R u91 Z1283 91),(R Z5195 u84 84),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2201,Z6933,Z2201,Z2201⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7814 u64 64) u95 95),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4738,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1489 u30 30),(R Z5407 u84 84),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2323 109),Z7215,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3418⟩,⟨⟨(R Z587 u16 16),Z4883,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1853,(R Z5826 u126 126),Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z7451,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3708⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z5035,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1999,(R Z6582 u30 30),Z1999,Z1999⟩,⟨(R u56 Z2795 56),(R Z7655 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4071,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,(R Z5072 u78 78),Z1009,Z1009⟩,⟨(R u56 Z2055 56),Z6742,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7687 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z4452,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1334,Z5267,Z1334,Z1334⟩,⟨(R u107 Z2232 107),Z6978,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z455,(R Z4768 u84 84),Z455,Z455⟩,⟨(R u96 (R u80 Z1663 80) 96),Z5631,(R u96 (R u80 Z1663 80) 96),(R u96 (R u80 Z1663 80) 96)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7256 u64 64),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3496⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4920 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1888,Z6074,Z1888,Z1888⟩,⟨(R u113 Z2614 113),(R Z7530 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4128 u78 78) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1111 22),(R (R Z5125 u78 78) u126 126),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2077,(R Z6820 u30 30),Z2077,Z2077⟩,⟨(R u60 Z2958 60),(R Z7737 u30 30),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4551,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1351,(R Z5312 u126 126),Z1351,Z1351⟩,⟨(R u43 Z2249 43),(R (R Z7015 u64 64) u95 95),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u96 Z3300 96)⟩,⟨⟨Z488,(R (R Z4797 u84 84) u126 126),Z488,Z488⟩,⟨Z1742,Z5727,Z1742,Z1742⟩,⟨(R u80 Z2477 80),Z7399,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3585⟩,⟨⟨(R u96 (R u80 Z820 80) 96),(R Z4946 u84 84),(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨Z1956,Z6330,Z1956,Z1956⟩,⟨(R u49 Z2688 49),(R Z7598 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4182 u78 78) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R Z5170 u78 78) u126 126),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6870,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7781 u30 30) u64 64),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z348,(R Z4668 u126 126),Z348,Z348⟩,⟨Z1413,(R Z5384 u84 84),Z1413,Z1413⟩,⟨(R u45 Z2309 45),Z7159,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3359⟩,⟨⟨(R u107 Z542 107),Z4858,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u43 Z1789 43),Z5797,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),Z7429,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3656⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z5007,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1985,(R Z6492 u64 64),Z1985,Z1985⟩,⟨(R u22 Z2754 22),(R Z7634 u30 30),(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3881⟩⟩,⟨⟨⟨Z185,(R Z4284 u84 84),Z185,Z185⟩,⟨(R u91 Z1292 91),(R Z5203 u84 84),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2205,(R Z6938 u95 95),Z2205,Z2205⟩,⟨(R (R u60 Z3078 60) u64 64),Z7834,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z383,Z4744,Z383,Z383⟩,⟨Z1499,Z5599,Z1499,Z1499⟩,⟨(R u109 Z2327 109),Z7227,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3436⟩,⟨⟨(R u80 Z602 80),Z4889,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1861,(R Z5837 u126 126),Z1861,Z1861⟩,⟨(R u113 Z2552 113),(R Z7455 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3715⟩,⟨⟨Z993,Z5041,Z993,Z993⟩,⟨Z2020,(R Z6590 u30 30),Z2020,Z2020⟩,⟨(R u87 Z2829 87),(R (R Z7659 u30 30) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4088,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1068 u23 23),(R (R Z5080 u78 78) u84 84),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u56 Z2059 56),(R Z6763 u64 64),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2893,(R Z7696 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z256,Z4517,Z256,Z256⟩,⟨Z1339,Z5286,Z1339,Z1339⟩,⟨(R u107 Z2237 107),(R Z6991 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3211⟩,⟨⟨Z465,Z4776,Z465,Z465⟩,⟨(R u96 (R u80 Z1667 80) 96),Z5637,(R u96 (R u80 Z1667 80) 96),(R u96 (R u80 Z1667 80) 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7263 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3503⟩,⟨⟨Z724,Z4928,Z724,Z724⟩,⟨(R u45 Z1904 45),Z6110,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2628,Z7568,Z2628,Z2628⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4148 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1178 87),(R Z5141 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2084,Z6833,Z2084,Z2084⟩,⟨(R u60 Z2962 60),Z7749,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z315,Z4600,Z315,Z315⟩,⟨Z1355,(R Z5345 u84 84),Z1355,Z1355⟩,⟨(R u107 Z2269 107),(R Z7026 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3319⟩,⟨⟨Z500,Z4830,Z500,Z500⟩,⟨Z1756,Z5733,Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z7411,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3610⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4980,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1967,(R Z6346 u64 64),Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R Z7603 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4204,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 (R u22 Z1217 22) 56),(R (R Z5176 u78 78) u126 126),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6877 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7787 u30 30),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z359,(R Z4688 u126 126),Z359,Z359⟩,⟨(R u60 Z1433 60),(R Z5391 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2313 109),(R Z7172 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3382⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4871,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u107 Z1818 107),(R Z5805 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),Z7434,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3675⟩,⟨⟨(R Z934 u86 86),Z5023,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1989,(R Z6532 u64 64),Z1989,Z1989⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),Z7645,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩,Z3885⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4308 u84 84) u126 126),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1309,Z5238,Z1309,Z1309⟩,⟨(R u43 Z2213 43),(R Z6945 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3119 45),Z7838,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z395,Z4750,Z395,Z395⟩,⟨Z1510,Z5603,Z1510,Z1510⟩,⟨(R u45 Z2331 45),Z7234,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3452⟩,⟨⟨Z618,Z4897,Z618,Z618⟩,⟨Z1867,(R Z5852 u126 126),Z1867,Z1867⟩,⟨(R u113 Z2556 113),(R (R Z7460 u30 30) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3724⟩,⟨⟨Z997,(R Z5049 u126 126),Z997,Z997⟩,⟨Z2041,(R (R Z6600 u30 30) u64 64),Z2041,Z2041⟩,⟨(R Z2834 u120 120),(R Z7672 u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1096 22),(R (R (R Z5086 u78 78) u84 84) u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u56 Z2063 56),(R Z6792 u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2928 113),(R (R Z7704 u30 30) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u22 Z267 22),Z4528,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1343,Z5293,Z1343,Z1343⟩,⟨(R u107 Z2241 107),(R Z7000 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3236 u64 64)⟩,⟨⟨Z471,(R Z4782 u126 126),Z471,Z471⟩,⟨(R u96 (R u80 Z1671 80) 96),(R Z5645 u126 126),(R u96 (R u80 Z1671 80) 96),(R u96 (R u80 Z1671 80) 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7280,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3524⟩,⟨⟨(R Z748 u16 16),Z4932,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1924 109),Z6194,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2647 56),Z7574,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4162 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1186 87),(R Z5147 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2093,(R Z6847 u64 64),Z2093,Z2093⟩,⟨Z2992,Z7759,Z2992,Z2992⟩⟩,⟨⟨(R u87 Z332 87),Z4624,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1359,(R Z5351 u84 84),Z1359,Z1359⟩,⟨(R u107 Z2277 107),(R Z7036 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3326⟩,⟨⟨(R Z507 u78 78),(R Z4836 u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1771,Z5742,Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R Z7415 u95 95),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4985,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1973,(R Z6414 u30 30),Z1973,Z1973⟩,⟨(R u113 Z2720 113),(R Z7617 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3873⟩⟩,⟨⟨⟨Z158,Z4224,Z158,Z158⟩,⟨(R Z1275 u27 27),(R Z5182 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2177,Z6905,Z2177,Z2177⟩,⟨(R u60 Z3056 60),(R Z7792 u30 30),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z372,Z4708,Z372,Z372⟩,⟨(R u96 (R u91 Z1445 91) 96),(R Z5398 u84 84),(R u96 (R u91 Z1445 91) 96),(R u96 (R u91 Z1445 91) 96)⟩,⟨(R u109 Z2317 109),(R Z7193 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3395⟩,⟨⟨Z568,Z4877,Z568,Z568⟩,⟨Z1837,Z5817,Z1837,Z1837⟩,⟨(R u49 Z2526 49),(R Z7443 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3684⟩,⟨⟨(R Z959 u23 23),Z5029,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1993,Z6562,Z1993,Z1993⟩,⟨(R u56 Z2789 56),(R Z7651 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4427,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1316,Z5242,Z1316,Z1316⟩,⟨(R u43 Z2223 43),(R Z6963 u95 95),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3143 109),Z7843,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z402,(R Z4757 u78 78),Z402,Z402⟩,⟨(R Z1516 u95 95),Z5618,(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u45 Z2335 45),(R Z7239 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3458⟩,⟨⟨(R u109 Z657 109),(R Z4908 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1876,(R Z5868 u126 126),Z1876,Z1876⟩,⟨(R u49 Z2576 49),(R Z7482 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3756⟩,⟨⟨Z1001,(R Z5060 u78 78),Z1001,Z1001⟩,⟨Z2047,Z6677,Z2047,Z2047⟩,⟨(R u56 Z2846 56),(R Z7677 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R Z4042 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,(R Z5067 u78 78),Z1006,Z1006⟩,⟨(R u56 Z2052 56),Z6719,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2856 56),Z7682,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4446,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,Z5262,Z1327,Z1327⟩,⟨(R u107 Z2228 107),(R Z6973 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3153 u126 126),(R Z7852 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4763 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1593 u23 23) u27 27) u32 32),Z5626,(R (R (R Z1593 u23 23) u27 27) u32 32),(R (R (R Z1593 u23 23) u27 27) u32 32)⟩,⟨(R u109 Z2356 109),Z7251,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3465⟩,⟨⟨(R Z665 u78 78),(R Z4915 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1885,Z6058,Z1885,Z1885⟩,⟨(R u113 Z2604 113),Z7507,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4116 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1105 22),(R Z5120 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u56 Z2068 56),(R Z6805 u64 64),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u60 Z2949 60),(R Z7734 u30 30),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z295 u78 78),Z4536,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1348,Z5302,Z1348,Z1348⟩,⟨(R u43 Z2246 43),(R Z7007 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3261 u95 95)⟩,⟨⟨Z477,(R Z4792 u84 84),Z477,Z477⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5723 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7289 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3566⟩,⟨⟨(R u96 (R u80 Z809 80) 96),(R Z4943 u84 84),(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,⟨Z1949,Z6306,Z1949,Z1949⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7588 u30 30),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,Z3848⟩⟩,⟨⟨⟨Z87,(R Z4170 u78 78),Z87,Z87⟩,⟨(R (R u87 Z1196 87) u95 95),(R Z5164 u78 78),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R Z2100 u120 120),Z6863,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2997 u126 126),(R (R Z7774 u30 30) u95 95),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u87 Z342 87),Z4652,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u91 Z1410 91),(R (R Z5371 u84 84) u126 126),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2301 45),(R Z7141 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3351⟩,⟨⟨Z512,Z4853,Z512,Z512⟩,⟨Z1781,Z5791,Z1781,Z1781⟩,⟨(R u113 Z2514 113),Z7424,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3641⟩,⟨⟨(R u22 Z894 22),Z5004,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1982,(R Z6458 u30 30),Z1982,Z1982⟩,⟨(R u56 Z2748 56),(R Z7631 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3878⟩⟩,⟨⟨⟨Z174,Z4252,Z174,Z174⟩,⟨(R u91 Z1284 91),(R Z5197 u84 84),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2202,Z6934,Z2202,Z2202⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7826 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z380,Z4740,Z380,Z380⟩,⟨(R Z1491 u30 30),(R (R Z5410 u84 84) u126 126),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2324 109),(R Z7218 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3432⟩,⟨⟨(R Z588 u16 16),Z4884,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1856,Z5827,Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z7452 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3710⟩,⟨⟨Z990,Z5036,Z990,Z990⟩,⟨Z2006,(R Z6585 u30 30),Z2006,Z2006⟩,⟨Z2801,(R Z7656 u30 30),Z2801,Z2801⟩,(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1011,(R (R Z5075 u78 78) u84 84),Z1011,Z1011⟩,⟨Z2056,Z6745,Z2056,Z2056⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7688 u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4462 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1335,Z5278,Z1335,Z1335⟩,⟨(R u107 Z2233 107),(R Z6981 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z459,Z4771,Z459,Z459⟩,⟨(R u96 Z1664 96),Z5632,(R u96 Z1664 96),(R u96 Z1664 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7257 u30 30) u95 95),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3498⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4921 u84 84),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1889,Z6094,Z1889,Z1889⟩,⟨(R u113 Z2616 113),(R Z7535 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4137 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1114 22),(R Z5126 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2079,Z6823,Z2079,Z2079⟩,⟨(R u60 Z2959 60),(R Z7738 u30 30),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4552,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1352,(R Z5341 u84 84),Z1352,Z1352⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7021 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z489,(R Z4798 u84 84),Z489,Z489⟩,⟨Z1745,(R Z5730 u126 126),Z1745,Z1745⟩,⟨(R u80 Z2480 80),Z7401,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3589⟩,⟨⟨(R u96 (R u80 Z822 80) 96),(R Z4947 u84 84),(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨Z1962,Z6334,Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R Z7599 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4184 u78 78) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,(R Z5171 u78 78),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6871,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7782 u30 30),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z353,Z4672,Z353,Z353⟩,⟨Z1427,(R Z5385 u84 84),Z1427,Z1427⟩,⟨(R u45 Z2310 45),Z7160,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3372⟩,⟨⟨(R u107 Z547 107),Z4868,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u43 Z1792 43),(R Z5800 u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2518 113),Z7430,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3658⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z5010 u126 126),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1986,Z6494,Z1986,Z1986⟩,⟨(R (R Z2781 u120 120) u126 126),Z7639,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z3882⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4288 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u91 Z1293 91),(R (R Z5206 u84 84) u126 126),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2206,Z6940,Z2206,Z2206⟩,⟨Z3105,Z7835,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z390 80),Z4745,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1500,Z5600,Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z7228,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3437⟩,⟨⟨(R u80 Z603 80),(R Z4892 u126 126),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1862,Z5838,Z1862,Z1862⟩,⟨(R u113 Z2553 113),(R Z7456 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3716⟩,⟨⟨Z994,Z5042,Z994,Z994⟩,⟨Z2021,(R Z6594 u30 30),Z2021,Z2021⟩,⟨Z2830,(R (R Z7666 u64 64) u95 95),Z2830,Z2830⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4092,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1082 87),(R (R Z5081 u78 78) u84 84),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2060,Z6781,Z2060,Z2060⟩,⟨(R u49 Z2902 49),(R (R Z7697 u30 30) u95 95),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u22 Z261 22),Z4519,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1340,Z5287,Z1340,Z1340⟩,⟨(R u107 Z2238 107),(R Z6992 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z466,Z4777,Z466,Z466⟩,⟨(R u96 (R u80 Z1668 80) 96),Z5638,(R u96 (R u80 Z1668 80) 96),(R u96 (R u80 Z1668 80) 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7264 u30 30) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3505⟩,⟨⟨Z741,Z4929,Z741,Z741⟩,⟨(R u45 Z1905 45),Z6130,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7569 u30 30),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4154 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1180 87),(R Z5142 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2086,(R Z6839 u30 30),Z2086,Z2086⟩,⟨Z2965,Z7754,Z2965,Z2965⟩⟩,⟨⟨Z318,Z4604,Z318,Z318⟩,⟨Z1356,(R Z5346 u84 84),Z1356,Z1356⟩,⟨(R u107 Z2270 107),(R Z7030 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3321⟩,⟨⟨Z501,Z4831,Z501,Z501⟩,⟨Z1768,(R Z5736 u126 126),Z1768,Z1768⟩,⟨(R u113 Z2506 113),Z7412,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3612⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4982,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1968,(R Z6348 u64 64),Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R (R Z7604 u30 30) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3864⟩⟩,⟨⟨⟨Z139,Z4210,Z139,Z139⟩,⟨(R u56 Z1220 56),(R Z5177 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2155,(R Z6880 u64 64),Z2155,Z2155⟩,⟨(R u107 Z3042 107),(R Z7789 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z360,Z4692,Z360,Z360⟩,⟨(R (R Z1434 u27 27) u32 32),(R Z5392 u84 84),(R (R Z1434 u27 27) u32 32),(R (R Z1434 u27 27) u32 32)⟩,⟨(R u109 Z2314 109),Z7189,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3388⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4874 u126 126),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u107 Z1819 107),(R Z5809 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,(R Z7435 u30 30),Z2522,Z2522⟩,Z3677⟩,⟨⟨Z936,Z5024,Z936,Z936⟩,⟨Z1990,(R Z6534 u30 30),Z1990,Z1990⟩,⟨(R (R Z2785 u86 86) u126 126),Z7646,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z3886⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z4312 u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1310,Z5239,Z1310,Z1310⟩,⟨(R u43 Z2214 43),Z6959,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3121 45),(R Z7839 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u80 Z396 80),(R Z4751 u78 78),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1513 u95 95),(R Z5606 u126 126),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u45 Z2332 45),Z7236,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3454⟩,⟨⟨(R u45 Z622 45),(R Z4903 u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1869,(R Z5855 u126 126),Z1869,Z1869⟩,⟨(R u113 Z2557 113),(R (R Z7467 u64 64) u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3733⟩,⟨⟨Z998,Z5050,Z998,Z998⟩,⟨Z2043,Z6638,Z2043,Z2043⟩,⟨(R u56 Z2841 56),Z7673,(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4104,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1098 22),(R (R Z5087 u78 78) u84 84),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2064,Z6794,Z2064,Z2064⟩,⟨(R u113 Z2937 113),Z7728,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z269,Z4529,Z269,Z269⟩,⟨Z1344,(R Z5296 u126 126),Z1344,Z1344⟩,⟨Z2242,(R Z7002 u30 30),Z2242,Z2242⟩,Z3238⟩,⟨⟨Z472,Z4783,Z472,Z472⟩,⟨(R u96 (R Z1673 u95 95) 96),Z5646,(R u96 (R Z1673 u95 95) 96),(R u96 (R Z1673 u95 95) 96)⟩,⟨Z2435,(R Z7282 u64 64),Z2435,Z2435⟩,Z3553⟩,⟨⟨(R Z749 u16 16),(R Z4935 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1925 109),(R Z6198 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2648 60),Z7576,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4164 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1187 87),(R Z5158 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2096 u120 120),(R Z6850 u30 30),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7762 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z334 87),Z4628,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 Z1388 91),(R Z5364 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2294 u124 124),(R Z7052 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3327⟩,⟨⟨(R Z508 u78 78),Z4837,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1772,(R Z5745 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2510 113),Z7419,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4986,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1975,(R Z6416 u30 30),Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R Z7622 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3874⟩⟩,⟨⟨⟨Z159,Z4232,Z159,Z159⟩,⟨(R Z1276 u27 27),(R (R Z5185 u78 78) u126 126),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2178,(R Z6908 u30 30),Z2178,Z2178⟩,⟨(R u60 Z3061 60),(R (R Z7793 u30 30) u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4732 u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u96 Z1451 96),(R (R Z5401 u84 84) u126 126),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2320 109),Z7198,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3399⟩,⟨⟨Z573,Z4878,Z573,Z573⟩,⟨Z1841,Z5818,Z1841,Z1841⟩,⟨(R u49 Z2528 49),(R Z7444 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3686⟩,⟨⟨(R Z960 u27 27),Z5030,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1994,(R Z6565 u64 64),Z1994,Z1994⟩,⟨(R u56 Z2790 56),(R (R Z7652 u30 30) u95 95),(R u56 Z2790 56),(R u56 Z2790 56)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4441,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1317,(R Z5245 u126 126),Z1317,Z1317⟩,⟨(R u43 Z2224 43),Z6967,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3145 109),(R Z7845 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z406,(R Z4759 u78 78),Z406,Z406⟩,⟨(R Z1518 u95 95),Z5619,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2336 45),Z7244,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3460⟩,⟨⟨(R u109 Z659 109),(R Z4910 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1877,Z5957,Z1877,Z1877⟩,⟨(R u49 Z2579 49),Z7484,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3758⟩,⟨⟨Z1002,(R Z5062 u78 78),Z1002,Z1002⟩,⟨Z2048,Z6678,Z2048,Z2048⟩,⟨(R u56 Z2847 56),Z7678,(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R Z4044 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29767 ok29767)
