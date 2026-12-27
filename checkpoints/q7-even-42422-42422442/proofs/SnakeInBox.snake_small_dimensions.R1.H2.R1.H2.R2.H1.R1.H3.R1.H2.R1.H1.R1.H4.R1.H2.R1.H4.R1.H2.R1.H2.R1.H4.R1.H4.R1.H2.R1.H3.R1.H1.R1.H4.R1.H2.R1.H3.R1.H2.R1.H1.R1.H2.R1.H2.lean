import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s23142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379409277394614468624) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 102262635069498) (lf 57727112241161) (lf 57727112241161)) (node (lf 130855776895118) (lf 1153049058962374692) (lf 130855776895118) (lf 130855776895118)) (lf 3211529)) (node (node (lf 92918464454789) (lf 6862900447727854010392) (lf 92918464454789) (lf 92918464454789)) (node (lf 11476983951) (lf 116010289201200) (lf 11476983951) (lf 11476983951)) (node (lf 5973286937) (lf 9002866889763781591090) (lf 5973286937) (lf 5973286937)) (lf 3424599)) (node (node (lf 12013723795) (lf 8264979101420431556638) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 1153049057083326472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15369543845) (lf 89620399194136)) (node (node (lf 12550627467) (lf 7822284272944942678060) (lf 12550627467) (lf 12550627467)) (node (lf 1564831) (lf 1062946279820984368) (lf 1564831) (lf 1564831)) (lf 7584211049) (lf 1008913531397734458))) (node (node (node (lf 1597587) (lf 7084324422609508073488) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 954868679756578880) (lf 128104984289445) (lf 128104984289445)) (node (lf 7584096333) (lf 6567833617236861780010) (lf 7584096333) (lf 7584096333)) (lf 3195173)) (node (node (lf 1400971) (lf 819738700165857304) (lf 1400971) (lf 1400971)) (node (lf 35737416605737) (lf 1062965521945559082) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820749) (lf 1062957271447273532) (lf 6241820749) (lf 6241820749)) (lf 3252619)) (node (node (lf 3691192343) (lf 8855392005370522796062) (lf 3691192343) (lf 3691192343)) (node (lf 101717107875993) (lf 738678309751390228) (lf 101717107875993) (lf 101717107875993)) (lf 66527500509225) (lf 954852741804097566)) (node (node (lf 855771350710796430) (lf 8855392013067104190508) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231053472) (lf 127554087092284) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 141303419314353) (lf 1080971125838446656))) (node (node (node (lf 11074183301) (lf 837748700628860944) (lf 11074183301) (lf 11074183301)) (node (lf 12550758539) (lf 8265069196502723313736) (lf 12550758539) (lf 12550758539)) (node (lf 1744981) (lf 8560172049193664806954) (lf 1744981) (lf 1744981)) (lf 3244337)) (node (node (lf 87420906365067) (lf 900803493458673688) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879653521) (lf 87970057519112) (lf 11879653521) (lf 11879653521)) (lf 1990885) (lf 819744752043212816)) (node (node (lf 10330573011789929414664) (lf 864783492532666408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 104466155389082) (lf 828760197903564820) (lf 104466155389082) (lf 104466155389082)) (lf 16040960235) (lf 819749701120606252)) (node (node (lf 123705863905425) (lf 8265006136212335362102) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026937276495052932) (lf 6494019616045590200356) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023607) (lf 13087211596))) (node (node (node (lf 1122313) (lf 900799098364952592) (lf 1122313) (lf 1122313)) (node (lf 15906218155) (lf 131949449314380) (lf 15906218155) (lf 15906218155)) (node (lf 1777863) (lf 1098975073886765104) (lf 1777863) (lf 1777863)) (lf 3440961)) (node (node (lf 1187857) (lf 7600815249972386922526) (lf 1187857) (lf 1187857)) (node (lf 1089971177395601554) (lf 8707628889501600137224) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 7047258181) (lf 107212048367632)) (node (node (lf 6789122479188201341064) (lf 8855446054063609479208) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575611) (lf 1062939682751217700) (lf 12953575611) (lf 12953575611)) (lf 13503521126143666995278) (lf 107214598144054)) (node (node (lf 1026915284114751620) (lf 7379562422871689527354) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874296258756) (lf 9002812838871671652388) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 17181884654) (lf 6346364587667236257808)))) (node (node (node (node (lf 1138821) (lf 8264852992934283558928) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 8265096210403906191418) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510207053) (lf 6494019617145101828134) (lf 6510207053) (lf 6510207053)) (lf 3211535)) (node (node (lf 110511187435657) (lf 7600815246673852039192) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040419471) (lf 950356289404665892) (lf 16040419471) (lf 16040419471)) (node (lf 14564368537) (lf 1153055656971763762) (lf 14564368537) (lf 14564368537)) (lf 3440993)) (node (node (lf 5704458261) (lf 8855301933377975222302) (lf 5704458261) (lf 5704458261)) (node (lf 101717107957927) (lf 140748226936846) (lf 101717107957927) (lf 101717107957927)) (lf 7047274535) (lf 878296495940796446)) (node (node (lf 1319061) (lf 900814488574951468) (lf 1319061) (lf 1319061)) (node (lf 175926223028284) (lf 97867272781874) (lf 175926223028284) (lf 175926223028284)) (lf 7584194609) (lf 107214866939962))) (node (node (node (lf 2483101701) (lf 8264916043329066860560) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222793) (lf 8855365002464456196160) (lf 101716705222793) (lf 101716705222793)) (node (lf 6510157841) (lf 8707655929791062081578) (lf 6510157841) (lf 6510157841)) (lf 3162407)) (node (node (lf 11476885643) (lf 7084387477402337886232) (lf 11476885643) (lf 11476885643)) (node (lf 35737416572945) (lf 116010288382000) (lf 35737416572945) (lf 35737416572945)) (node (lf 1843297) (lf 140753058463804) (lf 1843297) (lf 1843297)) (lf 3449251)) (node (node (lf 10268893319) (lf 6862963506918730334248) (lf 10268893319) (lf 10268893319)) (node (lf 101717040758936) (lf 87970862825492) (lf 101717040758936) (lf 101717040758936)) (lf 132506789404873) (lf 1080971123556745246)) (node (node (lf 15100813471) (lf 1080958476622889004) (lf 15100813471) (lf 15100813471)) (node (lf 1630403) (lf 17181179964) (lf 1630403) (lf 1630403)) (lf 1153054011731804336) (lf 927851485340483656))) (node (node (node (lf 1006706695) (lf 837748703581650960) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 8855392028460266979400) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632852) (lf 801737494722134064) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3506485)) (node (node (lf 113809185431687) (lf 8855337958876459368472) (lf 113809185431687) (lf 113809185431687)) (node (lf 106114751766673) (lf 738665109706276872) (lf 106114751766673) (lf 106114751766673)) (lf 1990887) (lf 878307490117713936)) (node (node (lf 84122774184073) (lf 900812289551695912) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026797) (lf 101165002358804) (lf 35738222026797) (lf 35738222026797)) (lf 16040943787) (lf 864785697394393132)) (node (node (lf 319523) (lf 7822320307239519846454) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 8560054952304818077732) (lf 15503843527) (lf 15503843527)) (lf 1693419988264484952) (lf 1008922875703066708))) (node (node (node (lf 40134926082057) (lf 1080943082922934288) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062946280693907620) (lf 1080980466855444564) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 2023635) (lf 1153049059767681072) (lf 2023635) (lf 2023635)) (lf 3547567)) (node (node (lf 3288473609) (lf 7084324430306089467934) (lf 3288473609) (lf 3288473609)) (node (lf 7852236851) (lf 8707655911099364409352) (lf 7852236851) (lf 7852236851)) (lf 7852564549) (lf 819744752580083736)) (node (node (lf 7969822190145161576584) (lf 7822239236948668891180) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953575583) (lf 1071947981517602854) (lf 12953575583) (lf 12953575583)) (lf 132507192058063) (lf 1008913531129298998)) (node (node (lf 12282306727) (lf 8855301948771138011194) (lf 12282306727) (lf 12282306727)) (node (lf 1044953874296258696) (lf 1098979475154960420) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16510730430) (lf 7379382255796850196496)))) (node (node (node (node (lf 1138823) (lf 7379454313390888255504) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 1080966173204283450) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583948873) (lf 828760199111524390) (lf 7583948873) (lf 7583948873)) (lf 3408153)) (node (node (lf 7379382255801213173892) (lf 7379472332187444281368) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583311) (lf 950352991003951142) (lf 16040583311) (lf 16040583311)) (node (lf 1007709) (lf 17181376572) (lf 1007709) (lf 1007709)) (lf 3178857)) (node (node (lf 10268876933) (lf 8265042151815214858270) (lf 10268876933) (lf 10268876933)) (node (lf 101717107859607) (lf 8707601871202370748430) (lf 101717107859607) (lf 101717107859607)) (lf 15638257863) (lf 878304192522305566)) (node (node (lf 10551960982613777399830) (lf 954857684640301100) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691389105) (lf 12349341756) (lf 106115691389105) (lf 106115691389105)) (lf 141303419363565) (lf 107215269232704))) (node (node (node (lf 4630814725) (lf 7084369458605781860368) (lf 4630814725) (lf 4630814725)) (node (lf 8560118009301034123428) (lf 1008911877701107776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12396716473472877395984) (lf 8560090984400371990570) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 3326247)) (node (node (lf 1187973) (lf 8264979098121896673304) (lf 1187973) (lf 1187973)) (node (lf 11216124826914660876304) (lf 116011227922492) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101264032) (lf 140753461166140) (lf 15101264032) (lf 15101264032)) (lf 3187075)) (node (node (lf 10671546503) (lf 7600833269868454576168) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399019) (lf 828752501322055700) (lf 34638710399019) (lf 34638710399019)) (lf 132506789159081) (lf 878296496611885096)) (node (node (lf 123705863954577) (lf 7822257256844736544822) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681079912863791333380) (lf 140753058922600) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8121131093) (lf 1080973874818842696))) (node (node (node (lf 10134560903) (lf 8265006115321614434320) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 1080973869785677896) (lf 59926403964965) (lf 59926403964965)) (node (lf 972894631594852500) (lf 855785096081817648) (lf 972894631594852500) (lf 972894631594852500)) (lf 3424567)) (node (node (lf 10671480971) (lf 1008889885857775640) (lf 10671480971) (lf 10671480971)) (node (lf 132504104607889) (lf 1153011673687425032) (lf 132504104607889) (lf 132504104607889)) (lf 1925315) (lf 927848735286345744)) (node (node (lf 101715094462601) (lf 954855485617045544) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 140747420958740) (lf 1564735) (lf 1564735)) (lf 62129722466349) (lf 1008900885470511148)) (node (node (lf 1400995) (lf 954863182198439990) (lf 1400995) (lf 1400995)) (node (lf 7047028805) (lf 792723698397610020) (lf 7047028805) (lf 7047028805)) (lf 2097396) (lf 116561319755860))) (node (node (node (lf 79791760605869320014209030) (lf 8855364976076177129488) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040468651) (lf 116007604027400) (lf 16040468651) (lf 16040468651)) (node (lf 2023575) (lf 140749837844530) (lf 2023575) (lf 2023575)) (lf 3293509)) (node (node (lf 97316511015049) (lf 8264916051025648255006) (lf 97316511015049) (lf 97316511015049)) (node (lf 4093943829) (lf 855758700152324104) (lf 4093943829) (lf 4093943829)) (lf 16443580645) (lf 900809545872900120)) (node (node (lf 1302683) (lf 7600896322462261133356) (lf 1302683) (lf 1302683)) (node (lf 105015911309471) (lf 93469226270762) (lf 105015911309471) (lf 105015911309471)) (lf 16175194319) (lf 864793393975787578)) (node (node (lf 15503646887) (lf 7822320309438543102010) (lf 15503646887) (lf 15503646887)) (node (lf 1053955576127045770) (lf 1062939679261163556) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 17248952545) (lf 8264825971336519286800)))) (node (node (node (node (lf 1204363) (lf 8855193839290336739344) (lf 1204363) (lf 1204363)) (node (lf 128105521160359) (lf 8265042170506912530496) (lf 128105521160359) (lf 128105521160359)) (node (lf 7583948817) (lf 1044926379994873894) (lf 7583948817) (lf 7583948817)) (lf 3359007)) (node (node (lf 7379454317793767399556) (lf 774702706844860440) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1071961176731369614) (lf 116009885728810) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1663131) (lf 1099008063799459948) (lf 1663131) (lf 1663131)) (lf 3162479)) (node (node (lf 954846693886673028) (lf 954849988058906654) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 101164599705614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15503777959) (lf 900827138461597726)) (node (node (lf 720663361889681550) (lf 7822347323339725979692) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 141300197695665) (lf 134152767930484) (lf 141300197695665) (lf 141300197695665)) (lf 141303419363505) (lf 954870336271843392))) (node (node (node (lf 13221568645) (lf 8264961079325340647440) (lf 13221568645) (lf 13221568645)) (node (lf 10994520700901422022666) (lf 1008916274136842312) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1745107) (lf 1044928579018129450) (lf 1745107) (lf 1745107)) (lf 3309867)) (node (node (lf 1171471) (lf 864774696439644184) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 17181597756) (lf 12953460909) (lf 12953460909)) (lf 876645) (lf 734170311808974864)) (node (node (lf 1253401) (lf 774711502937882664) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 6567788569145960087572) (lf 105015911276715) (lf 105015911276715)) (lf 1080992019110232232) (lf 927848736896958504)) (node (node (lf 12953329809) (lf 7379562420672666271798) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276696404162) (lf 6494001601647080685604) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 2023543) (lf 116561319460940))) (node (node (node (lf 11208351879) (lf 7600959357463881646096) (lf 11208351879) (lf 11208351879)) (node (lf 59927477755949) (lf 1008922871206674508) (lf 59927477755949) (lf 59927477755949)) (node (lf 729111) (lf 882802288551755824) (lf 729111) (lf 729111)) (lf 3195197)) (node (node (lf 113810124955783) (lf 8855446045267516456984) (lf 113810124955783) (lf 113810124955783)) (node (lf 102816619585683) (lf 6494019600652427411464) (lf 102816619585683) (lf 102816619585683)) (lf 8929278100447367282850) (lf 1008913528579162128)) (node (node (lf 101715631349897) (lf 8265069178910537269288) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576148511) (lf 101166076919844) (lf 34638576148511) (lf 34638576148511)) (lf 16175177901) (lf 864791194952532022)) (node (node (lf 774711505958748292) (lf 8855392018564662329398) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 110514274869385) (lf 828760198977306660) (lf 110514274869385) (lf 110514274869385)) (lf 17249001711) (lf 123158389522528))) (node (node (node (lf 110510650499207) (lf 8855446040869469945872) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819243151) (lf 950357387842568212) (lf 12819243151) (lf 12819243151)) (node (lf 5973385241) (lf 1071954575231516722) (lf 5973385241) (lf 5973385241)) (lf 3293521)) (node (node (lf 97317584773257) (lf 8264961087021922041886) (lf 97317584773257) (lf 97317584773257)) (node (lf 1387141673934684180) (lf 140746615652360) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 15906676933) (lf 1008895936929988632)) (node (node (lf 10671579283) (lf 837764096744439852) (lf 10671579283) (lf 10671579283)) (node (lf 12819325087) (lf 101166882226224) (lf 12819325087) (lf 12819325087)) (lf 1974385) (lf 927843788759089210)) (node (node (lf 22542605918217) (lf 927843783054819386) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 8560172045895129923620) (lf 113813078204559) (lf 113813078204559)) (lf 3219847) (lf 6346391609265000529936))))) (node (node (node (node (node (lf 90117) (lf 711647911062257680) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 7822347331036307374138) (lf 26940786647049) (lf 26940786647049)) (node (lf 130855776862350) (lf 8781713118765142343716) (lf 130855776862350) (lf 130855776862350)) (lf 3227913)) (node (node (lf 110511187370117) (lf 7379409281792660979736) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040419495) (lf 14161281084) (lf 16040419495) (lf 16040419495)) (node (lf 8120901657) (lf 1153025970157371442) (lf 8120901657) (lf 8120901657)) (lf 3318163)) (node (node (lf 12013756563) (lf 8855274911780210950174) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 101165808336910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7449944167) (lf 107212585238552)) (node (node (lf 10805797013) (lf 8265006130714777223212) (lf 10805797013) (lf 10805797013)) (node (lf 1581121) (lf 1098975076840013872) (lf 1581121) (lf 1581121)) (lf 62129856913457) (lf 1080966176089964602))) (node (node (node (lf 7158066364012550996100) (lf 7379472327789397770256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 1008911876090331200) (lf 101716168319113) (lf 101716168319113)) (node (lf 6510190609) (lf 828759099868315690) (lf 6510190609) (lf 6510190609)) (lf 3227941)) (node (node (lf 1663115) (lf 7822239225953552613400) (lf 1663115) (lf 1663115)) (node (lf 26941055115281) (lf 1071972721200316458) (lf 26941055115281) (lf 26941055115281)) (node (lf 794719) (lf 140750642249788) (lf 794719) (lf 794719)) (lf 3375481)) (node (node (lf 3691241495) (lf 8855446048566051340318) (lf 3691241495) (lf 3691241495)) (node (lf 106115288604825) (lf 792721505279934484) (lf 106115288604825) (lf 106115288604825)) (lf 108807456308923179341512744) (lf 1008895937332641822)) (node (node (lf 10805829785) (lf 954857687056285740) (lf 10805829785) (lf 10805829785)) (node (lf 1153027619828400288) (lf 129753110380604) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 9445818464107210014896) (lf 105564055994432))) (node (node (node (lf 13221666949) (lf 7822257235954015617040) (lf 13221666949) (lf 13221666949)) (node (lf 15772115115) (lf 8855365006862502707272) (lf 15772115115) (lf 15772115115)) (node (lf 64327135043605) (lf 8707746001783609655338) (lf 64327135043605) (lf 64327135043605)) (lf 3309873)) (node (node (lf 113809185431691) (lf 7600959361861928157208) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686377) (lf 140748226887688) (lf 16174686377) (lf 16174686377)) (lf 1876163) (lf 837759150552727568)) (node (node (lf 1261056275853262856) (lf 7822284270745919422504) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 102816283967642) (lf 801722101559345172) (lf 102816283967642) (lf 102816283967642)) (lf 15906726091) (lf 878301994438541356)) (node (node (lf 123708011454609) (lf 8855301946572114755638) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893181639) (lf 6567806592340562624548) (lf 13893181639) (lf 13893181639)) (lf 16577781943) (lf 954876383787122766))) (node (node (node (lf 22541666230281) (lf 927820693310636048) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686309) (lf 8265096221399022469198) (lf 11879686309) (lf 11879686309)) (node (lf 2023641) (lf 140749300006960) (lf 2023641) (lf 2023641)) (lf 3473729)) (node (node (lf 26939175854089) (lf 8855193846986918133790) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376418857106) (lf 792708305234821128) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7047258149) (lf 878288798956634136)) (node (node (lf 7969714099905612644488) (lf 6863008545114027376684) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953575607) (lf 1098968479770247204) (lf 12953575607) (lf 12953575607)) (lf 13503521126143666995278) (lf 927848737836482614)) (node (node (lf 1368103) (lf 864793388137316410) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 1153019372147982372) (lf 972888033719779464) (lf 972888033719779464)) (lf 17181884606) (lf 6715299469142098378768)))) (node (node (node (node (lf 1204357) (lf 8855148803294062952464) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 8855392020763685584954) (lf 97318121824421) (lf 97318121824421)) (node (lf 7583948877) (lf 765703200144965670) (lf 7583948877) (lf 7583948877)) (lf 3244303)) (node (node (lf 110512261177481) (lf 6715389545532692463640) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819161231) (lf 950357388916310052) (lf 12819161231) (lf 12819161231)) (node (lf 15101272265) (lf 104465953177660) (lf 15101272265) (lf 15101272265)) (lf 3490145)) (node (node (lf 10268876947) (lf 900806791993557022) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091751) (lf 6272631653468280750094) (lf 105015777091751) (lf 105015777091751)) (lf 7449927719) (lf 819744752982736926)) (node (node (lf 10738679956) (lf 8265042159511796252716) (lf 10738679956) (lf 10738679956)) (node (lf 1441187619047702576) (lf 1062947379332612146) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7584161841) (lf 900825489529700416))) (node (node (node (lf 4630585349) (lf 8855211853688846254096) (lf 4630585349) (lf 4630585349)) (node (lf 128105521225897) (lf 8265096213702441074752) (lf 128105521225897) (lf 128105521225897)) (node (lf 7583899665) (lf 1153018273038991402) (lf 7583899665) (lf 7583899665)) (lf 3211559)) (node (node (lf 13624500363) (lf 7379535382582227583000) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446953) (lf 1062965522348212272) (lf 62126769446953) (lf 62126769446953)) (node (lf 1585320401457348696) (lf 1071986461069115452) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473785)) (node (node (lf 12282175639) (lf 7084324435803647606824) (lf 12282175639) (lf 12282175639)) (node (lf 864792845495894168) (lf 1062937482922655764) (lf 864792845495894168) (lf 864792845495894168)) (lf 132506789404841) (lf 89620801847326)) (node (node (lf 88521357598865) (lf 7084387493895012302902) (lf 88521357598865) (lf 88521357598865)) (node (lf 1663171) (lf 1044939577892864062) (lf 1663171) (lf 1663171)) (lf 16577896691) (lf 1008916278633300040))) (node (node (node (lf 2617319431) (lf 7379562399781945344016) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350187) (lf 954873080219074632) (lf 33538393350187) (lf 33538393350187)) (node (lf 134704738771093) (lf 8560090987698906873904) (lf 134704738771093) (lf 134704738771093)) (lf 3522869)) (node (node (lf 10671497359) (lf 900803496411463704) (lf 10671497359) (lf 10671497359)) (node (lf 132504104607917) (lf 7231862342004387381256) (lf 132504104607917) (lf 132504104607917)) (lf 1892547) (lf 900827137522073616)) (node (node (lf 101715094462613) (lf 7822320299542938452008) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094124077) (lf 1098979474081218580) (lf 4094124077) (lf 4094124077)) (lf 15772246187) (lf 878307491996762156)) (node (node (lf 352291) (lf 8265042165009354391606) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 8707628904894762926116) (lf 13893165191) (lf 13893165191)) (lf 1693419988130267224) (lf 1008922877850550356))) (node (node (node (lf 79790579942186610048679940) (lf 79172890886160) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879669927) (lf 1080987063925211232) (lf 11879669927) (lf 11879669927)) (node (lf 1728663) (lf 1153051258790969392) (lf 1728663) (lf 1728663)) (lf 3178821)) (node (node (lf 9731956873) (lf 7379472335485979164702) (lf 9731956873) (lf 9731956873)) (node (lf 3422855189) (lf 1153018270757289992) (lf 3422855189) (lf 3422855189)) (lf 7852564517) (lf 837759151089598488)) (node (node (lf 7969822190145161560200) (lf 8264961094718503436332) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1581247) (lf 140748629737510) (lf 1581247) (lf 1581247)) (lf 16175194343) (lf 1080963977066709046)) (node (node (lf 11342766215) (lf 864793391090106426) (lf 11342766215) (lf 11342766215)) (node (lf 1044953874296242312) (lf 855774093315112996) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2105585) (lf 684626313297985552)))) (node (node (node (node (lf 1204359) (lf 756683907336044560) (lf 1204359) (lf 1204359)) (node (lf 101716705222823) (lf 900825483691229248) (lf 101716705222823) (lf 101716705222823)) (node (lf 5302198289) (lf 801731997163995174) (lf 5302198289) (lf 5302198289)) (lf 3424537)) (node (node (lf 7379454313395251101828) (lf 774702703892070424) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 855780697633505422) (lf 950356289807319082) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 761883) (lf 140750240546878) (lf 761883) (lf 761883)) (lf 3211625)) (node (node (lf 14295441557) (lf 8855337962174994251806) (lf 14295441557) (lf 14295441557)) (node (lf 135802102669479) (lf 765690006005432334) (lf 135802102669479) (lf 135802102669479)) (lf 15638257831) (lf 864780749256523806)) (node (node (lf 10551960982613777399822) (lf 1008900880974053420) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691389089) (lf 104465953980478) (lf 106115691389089) (lf 106115691389089)) (lf 132507192107185) (lf 927847087293972544))) (node (node (node (lf 1122437) (lf 7379517363785671557136) (lf 1122437) (lf 1122437)) (node (lf 8560081976655523119240) (lf 1080969471739166784) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12396716473472743178256) (lf 101166478753834) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 3162411)) (node (node (lf 1417361) (lf 8855274908481676066840) (lf 1417361) (lf 1417361)) (node (lf 11216124835161333628944) (lf 116011630624828) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 140752589619360) (lf 140753863868476) (lf 140752589619360) (lf 140752589619360)) (lf 3219847)) (node (node (lf 12282224791) (lf 7822194198753371848744) (lf 12282224791) (lf 12282224791)) (node (lf 33539064487979) (lf 738671706776043540) (lf 33539064487979) (lf 33539064487979)) (lf 1080992019110461640) (lf 819747502097350696)) (node (node (lf 10805780625) (lf 8264979114614571089974) (lf 10805780625) (lf 10805780625)) (node (lf 97926681115941660810297348) (lf 1099008062188847212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443662549) (lf 109962102505544))) (node (node (node (lf 11208302727) (lf 8855301925681393827856) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723179) (lf 954876376337989708) (lf 59927477723179) (lf 59927477723179)) (node (lf 1098997070630109332) (lf 1062950678941237296) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3506487)) (node (node (lf 113810124955787) (lf 1080947480969445400) (lf 113810124955787) (lf 113810124955787)) (node (lf 8855301943827363070096) (lf 6567788562548890320904) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1925283) (lf 954852740864573456)) (node (node (lf 101715631349909) (lf 1008898681950797864) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356244535) (lf 765702107344224292) (lf 35738356244535) (lf 35738356244535)) (lf 16175177963) (lf 94568939716652)) (node (node (lf 1466531) (lf 1008906378532192310) (lf 1466531) (lf 1466531)) (node (lf 4899512329) (lf 8560081973902582349860) (lf 4899512329) (lf 4899512329)) (lf 2097388) (lf 1080987066810892384))) (node (node (node (lf 79791760605869320014209028) (lf 8265096187314162008080) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12819243175) (lf 950352989393338382) (lf 12819243175) (lf 12819243175)) (node (lf 1108004269683425430) (lf 855781789896507442) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3342661)) (node (node (lf 10805715081) (lf 8855211861385427648542) (lf 10805715081) (lf 10805715081)) (node (lf 7852236837) (lf 882780298319200264) (lf 7852236837) (lf 7852236837)) (lf 15638241477) (lf 900827138058944536)) (node (node (lf 1269907) (lf 7822257251347178405932) (lf 1269907) (lf 1269907)) (node (lf 12819325111) (lf 1062942981286101034) (lf 12819325111) (lf 12819325111)) (lf 1958123) (lf 900822190994817082)) (node (node (lf 8486322021408760414342) (lf 8265042167208377647162) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315497029) (lf 1071946878650122276) (lf 7315497029) (lf 7315497029)) (lf 17248952545) (lf 8855121781696298680336)))) (node (node (node (node (lf 1335435) (lf 756683910288834576) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 8855337980866691924032) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510190665) (lf 1062940778772791334) (lf 6510190665) (lf 6510190665)) (lf 3440927)) (node (node (lf 2885804043) (lf 6863008534118911098904) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176731336846) (lf 950363986388828202) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14094516378) (lf 1044939574134423612) (lf 14094516378) (lf 14094516378)) (lf 3342703)) (node (node (lf 1237015) (lf 1008893184392658974) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1062927584633257998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1908841) (lf 89620801486878)) (node (node (lf 855771900802187414) (lf 8265069181109560524844) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197695649) (lf 17181376672) (lf 141300197695649) (lf 141300197695649)) (lf 141303419347177) (lf 1008911880586788928))) (node (node (node (lf 1220741) (lf 8855256889685120040976) (lf 1220741) (lf 1220741)) (node (lf 10994736873683535806474) (lf 1080973869248512072) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1728707) (lf 1062942977796046890) (lf 1728707) (lf 1728707)) (lf 3326251)) (node (node (lf 43432789811215) (lf 7822284261949826400280) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686289) (lf 639585917903945736) (lf 11879686289) (lf 11879686289)) (lf 876647) (lf 878285499884830736)) (node (node (lf 1261021641035644936) (lf 8264961092519480180776) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 102816351084699) (lf 6494019607249497178132) (lf 102816351084699) (lf 102816351084699)) (lf 1080992018976014504) (lf 1008913530189774888)) (node (node (lf 15100813457) (lf 864791189114060854) (lf 15100813457) (lf 15100813457)) (node (lf 954873085387358340) (lf 6567788577942053109796) (lf 954873085387358340) (lf 954873085387358340)) (lf 8121147447) (lf 123156241842252))) (node (node (node (lf 13355835527) (lf 7822320286348798918672) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723173) (lf 1080980466318344268) (lf 59927477723173) (lf 59927477723173)) (node (lf 974871) (lf 1044931877553012784) (lf 974871) (lf 974871)) (lf 3350935)) (node (node (lf 13892706439) (lf 1080947481506611224) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 765686707470549000) (lf 133603213631667) (lf 133603213631667)) (lf 1876069) (lf 1080953530431176720)) (node (node (lf 119307817394313) (lf 8855364989270316662824) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115691405495) (lf 90170691387428) (lf 106115691405495) (lf 106115691405495)) (lf 15906676909) (lf 878307492667850806)) (node (node (lf 1026915284316102818) (lf 8855446061760190873654) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128106595147913) (lf 801730897652367396) (lf 128106595147913) (lf 128106595147913)) (lf 17249001663) (lf 131952335061104))) (node (node (node (lf 110511187370119) (lf 1008885489422041104) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583345) (lf 116008409333780) (lf 16040583345) (lf 16040583345)) (node (lf 8120967257) (lf 1098976173398392882) (lf 8120967257) (lf 8120967257)) (lf 3391829)) (node (node (lf 792721505079378056) (lf 8855256897381701435422) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1387172460931465236) (lf 8560172030501967134728) (lf 1387172460931465236) (lf 1387172460931465236)) (lf 15906676901) (lf 1008913529116033048)) (node (node (lf 10671579275) (lf 7379562415175108132908) (lf 10671579275) (lf 10671579275)) (node (lf 12819292319) (lf 96767761154096) (lf 12819292319) (lf 12819292319)) (lf 62129856946281) (lf 927848738104918074)) (node (node (lf 57727112241189) (lf 954865381221695546) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717199) (lf 8707745998485074772004) (lf 131405532717199) (lf 131405532717199)) (lf 3252619) (lf 6715326490739862650896))))) (node (node (node (node (node (lf 90119) (lf 7600770206279531741200) (lf 90119) (lf 90119)) (node (lf 57727649128485) (lf 8265069188806141919290) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071970524325265550) (lf 1153051257985663012) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3293449)) (node (node (lf 110512261111941) (lf 8855148807692109463576) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819193999) (lf 17181597856) (lf 12819193999) (lf 12819193999)) (node (lf 15101272277) (lf 1153029268692303922) (lf 15101272277) (lf 15101272277)) (lf 3375457)) (node (node (lf 7748434236364146507923) (lf 837756400163045406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 87970460172302) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7986815079) (lf 756694358199435294)) (node (node (lf 1319067) (lf 8855301941074556616748) (lf 1319067) (lf 1319067)) (node (lf 35738356260913) (lf 140749300826160) (lf 35738356260913) (lf 35738356260913)) (lf 7584210993) (lf 1080971125435793466))) (node (node (node (lf 1089541) (lf 774698305845559312) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 1080969471202000960) (lf 128105521160357) (lf 128105521160357)) (node (lf 7583932433) (lf 792726996932493354) (lf 7583932433) (lf 7583932433)) (lf 3309861)) (node (node (lf 11476787339) (lf 8264961083723387158552) (lf 11476787339) (lf 11476787339)) (node (lf 35737416605713) (lf 1098994318964588586) (lf 35737416605713) (lf 35737416605713)) (node (lf 778319) (lf 1062977062656868412) (lf 778319) (lf 778319)) (lf 3408249)) (node (node (lf 10268893331) (lf 1080950780041494558) (lf 10268893331) (lf 10268893331)) (node (lf 105565532897448) (lf 801728704534691860) (lf 105565532897448) (lf 105565532897448)) (lf 108807751488355205487591464) (lf 1008913529518686238)) (node (node (lf 10805829777) (lf 8855446056262632734764) (lf 10805829777) (lf 10805829777)) (node (lf 565315) (lf 130852622024764) (lf 565315) (lf 565315)) (lf 1085498367919587504) (lf 107215269593152))) (node (node (node (lf 13221798021) (lf 8264979093723850162192) (lf 13221798021) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 927851482454802504) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102762974726248130400632900) (lf 8707908131370195288106) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3375413)) (node (node (lf 87420906365063) (lf 7822320290746845429784) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174686353) (lf 6272631650169745866760) (lf 16174686353) (lf 16174686353)) (lf 1876131) (lf 878304191582781456)) (node (node (lf 1261056275853246472) (lf 8265006128515753967656) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 855786745484361882) (lf 9002812830075578630164) (lf 855786745484361882) (lf 855786745484361882)) (lf 15906726059) (lf 837764099630121004)) (node (node (lf 8265006124671624741008) (lf 900819986133090358) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503794375) (lf 765702100633337892) (lf 15503794375) (lf 15503794375)) (lf 1693419988264583272) (lf 1008919579315667022))) (node (node (node (lf 40133852274697) (lf 954842291477512208) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906250925) (lf 8855446074954330406990) (lf 15906250925) (lf 15906250925)) (node (lf 1777815) (lf 8560172052492199690288) (lf 1777815) (lf 1777815)) (lf 3506497)) (node (node (lf 1140973577) (lf 6715389548831227346974) (lf 1140973577) (lf 1140973577)) (node (lf 4094058533) (lf 7231916385199915925512) (lf 4094058533) (lf 4094058533)) (lf 7315693637) (lf 774708756306296856)) (node (node (lf 7969822190145161576596) (lf 7084369473998944649260) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691372703) (lf 140748495519780) (lf 106115691372703) (lf 106115691372703)) (lf 16175194347) (lf 954863187500105782)) (node (node (lf 10847144904496058220550) (lf 7822284280641524072506) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1044945627757707400) (lf 101166076100644) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17181819070) (lf 6862873421732043227152)))) (node (node (node (node (lf 1335429) (lf 711647914015047696) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 8855446063959214129210) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302231057) (lf 792724797909237798) (lf 5302231057) (lf 5302231057)) (lf 3293455)) (node (node (lf 110512261243017) (lf 6862963498122637312024) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583335) (lf 116009483075620) (lf 16040583335) (lf 16040583335)) (node (lf 15101272217) (lf 129754720993340) (lf 15101272217) (lf 15101272217)) (lf 3514795)) (node (node (lf 117108257235091) (lf 7600959365160463040542) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091735) (lf 738668408241160206) (lf 105015777091735) (lf 105015777091735)) (lf 16040927463) (lf 878301993499017246)) (node (node (lf 1302559) (lf 900814491527741484) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 1098976176351641650) (lf 175926223028272) (lf 175926223028272)) (lf 13577312605488510992432) (lf 900827140743299136))) (node (node (node (lf 2483200005) (lf 774698308798349328) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289417) (lf 8855392024062220468288) (lf 128104984289417) (lf 128104984289417)) (node (lf 7584096273) (lf 828760199379959850) (lf 7584096273) (lf 7584096273)) (lf 3227943)) (node (node (lf 1187979) (lf 837753098675372056) (lf 1187979) (lf 1187979)) (node (lf 62125695639569) (lf 116010422599730) (lf 62125695639569) (lf 62125695639569)) (node (lf 141302345441441) (lf 1099008059235991612) (lf 141302345441441) (lf 141302345441441)) (lf 3506553)) (node (node (lf 10671546515) (lf 7379472340983537303592) (lf 10671546515) (lf 10671546515)) (node (lf 105565532782744) (lf 1098966279941685268) (lf 105565532782744) (lf 105565532782744)) (lf 128108608430249) (lf 107212987891742)) (node (node (lf 106113677910169) (lf 7379535399074901999670) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 140750240350270) (lf 1613893) (lf 1613893)) (lf 16443662515) (lf 1008916280780783688))) (node (node (node (lf 2617368583) (lf 864770298393133072) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416811) (lf 8855446071655795523656) (lf 59926672416811) (lf 59926672416811)) (node (lf 134704470204565) (lf 1153019372953288752) (lf 134704470204565) (lf 134704470204565)) (lf 3359031)) (node (node (lf 113810124972175) (lf 927825091357147160) (lf 113810124972175) (lf 113810124972175)) (node (lf 132504104607913) (lf 8560027915313891016712) (lf 132504104607913) (lf 132504104607913)) (lf 1892515) (lf 89619861962768)) (node (node (lf 88520954929289) (lf 8265042157312772997160) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362575917) (lf 1062930883168141332) (lf 4362575917) (lf 4362575917)) (lf 1071986469458493610) (lf 900814494413422636)) (node (node (lf 1351843) (lf 8855337975369133785142) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 1153014974101405732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17248985325) (lf 1080980469741125716))) (node (node (node (lf 79791760605864921497911300) (lf 7822347307946563190800) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243179) (lf 116009886015530) (lf 12819243179) (lf 12819243179)) (node (lf 2023623) (lf 101167015624754) (lf 2023623) (lf 2023623)) (lf 3195205)) (node (node (lf 10805715087) (lf 774706002426953758) (lf 10805715087) (lf 10805715087)) (node (lf 7852154917) (lf 8560090965708674318344) (lf 7852154917) (lf 7852154917)) (lf 6778560549) (lf 864780748853870616)) (node (node (lf 1269787) (lf 819749698234925100) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 792727003643379754) (lf 12953575583) (lf 12953575583)) (lf 16175194319) (lf 1080971125167358006)) (node (node (lf 127004935774343) (lf 900822185156345914) (lf 127004935774343) (lf 127004935774343)) (node (lf 5302231115) (lf 882795691481989156) (lf 5302231115) (lf 5302231115)) (lf 2105569) (lf 7600743184681767469072)))) (node (node (node (node (lf 1335431) (lf 7600815242275805528080) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 7600959383852160712768) (lf 97318121824393) (lf 97318121824393)) (node (lf 7584096335) (lf 8560090982201348735014) (lf 7584096335) (lf 7584096335)) (lf 3490073)) (node (node (lf 7379454317793297612932) (lf 8264916047727113371672) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731369638) (lf 950357389318963242) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728715) (lf 140750643200068) (lf 1728715) (lf 1728715)) (lf 3309929)) (node (node (lf 117108257235077) (lf 900806794946347038) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841255) (lf 8707628892800135020558) (lf 105015642841255) (lf 105015642841255)) (lf 16040911015) (lf 878307491057238046)) (node (node (lf 10551960982613777367054) (lf 1080958476085723180) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197744825) (lf 127555698163816) (lf 141300197744825) (lf 141300197744825)) (lf 141303419363561) (lf 927848738507571264))) (node (node (node (lf 10000343173) (lf 819734302119346192) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034107016) (lf 927851479636213832) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1728595) (lf 1062950678538584106) (lf 1728595) (lf 1728595)) (lf 3195179)) (node (node (lf 1417349) (lf 837753101628162072) (lf 1417349) (lf 1417349)) (node (lf 91882494649641645356941328) (lf 129756532932668) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 17181712544) (lf 8707908145663846449220) (lf 17181712544) (lf 17181712544)) (lf 3416479)) (node (node (lf 12282159239) (lf 8264916056523206393896) (lf 12282159239) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 9002749779680795328532) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1080992019110461608) (lf 837761900606865448)) (node (node (lf 12953329817) (lf 8855274924974350483510) (lf 12953329817) (lf 12953329817)) (node (lf 125908377215173) (lf 140753461575790) (lf 125908377215173) (lf 125908377215173)) (lf 16443547861) (lf 109964249989192))) (node (node (node (lf 13355786375) (lf 864770301345923088) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350181) (lf 1008919572671742028) (lf 33538393350181) (lf 33538393350181)) (node (lf 1098995421161226388) (lf 140749837828144) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3359035)) (node (node (lf 13892706443) (lf 8265069170114444247064) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 747672308961034248) (lf 1466419) (lf 1466419)) (lf 1990851) (lf 954870333050617872)) (node (node (lf 101715094446217) (lf 1080956277062467624) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244511) (lf 792723705108496420) (lf 35738356244511) (lf 35738356244511)) (lf 15906726061) (lf 107213927415852)) (node (node (lf 3020234789) (lf 1080963973643862070) (lf 3020234789) (lf 3020234789)) (node (lf 57729259970569) (lf 8707655926492527198244) (lf 57729259970569) (lf 57729259970569)) (lf 1999084) (lf 1080987068958376032))) (node (node (node (lf 84122371432583) (lf 8855391997673941401616) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879637135) (lf 950349691261059092) (lf 11879637135) (lf 11879637135)) (node (lf 6510288981) (lf 1044932977064640562) (lf 6510288981) (lf 6510288981)) (lf 3440975)) (node (node (lf 11879456905) (lf 774706005379743774) (lf 11879456905) (lf 11879456905)) (node (lf 7852236821) (lf 1044909887320457224) (lf 7852236821) (lf 7852236821)) (lf 15638241445) (lf 107212584878104)) (node (node (lf 1269899) (lf 8264979109117012951084) (lf 1269899) (lf 1269899)) (node (lf 12819325087) (lf 140748898172970) (lf 12819325087) (lf 12819325087)) (lf 1958119) (lf 102265520750650)) (node (node (lf 1384489) (lf 8855337977568157040698) (lf 1384489) (lf 1384489)) (node (lf 7449731087) (lf 1098968476816998436) (lf 7449731087) (lf 7449731087)) (lf 17248952513) (lf 684626316250775568)))) (node (node (node (node (lf 1597579) (lf 6715389541134645952528) (lf 1597579) (lf 1597579)) (node (lf 101716705222821) (lf 900825486644019264) (lf 101716705222821) (lf 101716705222821)) (node (lf 7583932489) (lf 140748628918310) (lf 7583932489) (lf 7583932489)) (lf 3490079)) (node (node (lf 1171595) (lf 7084369463003828371480) (lf 1171595) (lf 1171595)) (node (lf 1071961176328683662) (lf 950367284923760682) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 6510321749) (lf 1062953972912341052) (lf 6510321749) (lf 6510321749)) (lf 3457393)) (node (node (lf 2080579607) (lf 1080950779504328734) (lf 2080579607) (lf 2080579607)) (node (lf 106115288719529) (lf 140747018305550) (lf 106115288719529) (lf 106115288719529)) (lf 66528037642313) (lf 927831144039825438)) (node (node (lf 855771900802187406) (lf 8855364991469339918380) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1153027620231119024) (lf 104464342564924) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 132507057856689) (lf 1008913531800387648))) (node (node (node (lf 1351813) (lf 819734305072136208) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 109959216463944) (lf 12550774955) (lf 12550774955)) (node (lf 1990867) (lf 1071950177185005610) (lf 1990867) (lf 1990867)) (lf 3178801)) (node (node (lf 9961376916589078724614) (lf 8265006119719660945432) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16174686381) (lf 1152999579059339272) (lf 16174686381) (lf 16174686381)) (lf 1892581) (lf 734173610343907344)) (node (node (lf 10330573011789929414664) (lf 8264979106917989695528) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 104466155454634) (lf 765693304540315668) (lf 104466155454634) (lf 104466155454634)) (lf 7449976939) (lf 1080956280485314600)) (node (node (lf 15101075617) (lf 7600923349557583544374) (lf 15101075617) (lf 15101075617)) (node (lf 1026930679425286276) (lf 747687702123823140) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2023667) (lf 123158389325900))) (node (node (node (lf 13356032135) (lf 8265042144118633463824) (lf 13356032135) (lf 13356032135)) (node (lf 11879686315) (lf 116556286296140) (lf 11879686315) (lf 11879686315)) (node (lf 103367511432038938879508502) (lf 1062946276330930224) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3375425)) (node (node (lf 13892837519) (lf 6346436652957855711262) (lf 13892837519) (lf 13892837519)) (node (lf 837769598262853778) (lf 7231889363602151653384) (lf 837769598262853778) (lf 837769598262853778)) (lf 7315726437) (lf 1080971122617221136)) (node (node (lf 119309428072601) (lf 8265096200508301541416) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953575611) (lf 882795697656070180) (lf 12953575611) (lf 12953575611)) (lf 1080994218402152620) (lf 900819991971561526)) (node (node (lf 8412490009117514285188) (lf 1008906380142968886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595131529) (lf 7010564478907416199204) (lf 128106595131529) (lf 128106595131529)) (lf 17248936127) (lf 131954482544752))) (node (node (node (lf 110512261111943) (lf 1080943083460100112) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040468623) (lf 116009483894820) (lf 16040468623) (lf 16040468623)) (node (lf 6510288921) (lf 140749434224690) (lf 6510288921) (lf 6510288921)) (lf 3490133)) (node (node (lf 10134659219) (lf 7084387480700872769566) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460931350548) (lf 8707745983091911983112) (lf 1387172460931350548) (lf 1387172460931350548)) (lf 16443547845) (lf 1080953530968047640)) (node (node (lf 12550660251) (lf 864785691555921964) (lf 12550660251) (lf 12550660251)) (node (lf 1564855) (lf 882802294725836848) (lf 1564855) (lf 1564855)) (lf 7584211053) (lf 954865386523361338)) (node (node (lf 26940786663433) (lf 1008908577555447866) (lf 26940786663433) (lf 26940786663433)) (node (lf 130855776895174) (lf 8707908128071660404772) (lf 130855776895174) (lf 130855776895174)) (lf 3547567) (lf 6862900443329807499280))))) (node (node (node (node (node (lf 1106053) (lf 7822131135164449013776) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 8855364999165921312826) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231113) (lf 1153055656032239652) (lf 5302231113) (lf 5302231113)) (lf 3326217)) (node (node (lf 92919001391241) (lf 6346436649659320827928) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040583339) (lf 950352990869733412) (lf 16040583339) (lf 16040583339)) (node (lf 14564368585) (lf 1153049059901898802) (lf 14564368585) (lf 14564368585)) (lf 3408225)) (node (node (lf 1220629) (lf 7379562407478526738462) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 855771899660582926) (lf 105015777091763) (lf 105015777091763)) (lf 7047274567) (lf 774708756708950046)) (node (node (lf 1269909) (lf 864785694508711980) (lf 1269909) (lf 1269909)) (node (lf 1441187619047702576) (lf 101167016443954) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7584194665) (lf 102265521111098))) (node (node (node (lf 1409359877) (lf 7600833256674315042832) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 8265069192104676802624) (lf 128104447385737) (lf 128104447385737)) (node (lf 7584096329) (lf 8560081977201117233194) (lf 7584096329) (lf 7584096329)) (lf 3326245)) (node (node (lf 13624270987) (lf 8855256894083166552088) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446957) (lf 140751649718314) (lf 62126769446957) (lf 62126769446957)) (node (lf 778271) (lf 1071984262045827132) (lf 778271) (lf 778271)) (lf 3424633)) (node (node (lf 10671562903) (lf 6715389554328785485864) (lf 10671562903) (lf 10671562903)) (node (lf 105565532897432) (lf 101165808386068) (lf 105565532897432) (lf 105565532897432)) (lf 108807751488355205353373736) (lf 1080953531370700830)) (node (node (lf 12953329823) (lf 1008900882584829996) (lf 12953329823) (lf 12953329823)) (node (lf 1614019) (lf 134151156957244) (lf 1614019) (lf 1614019)) (lf 1153054011731837104) (lf 109964249628744))) (node (node (node (lf 1105927) (lf 8855274904083629555728) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8265096218100487585864) (lf 1417261) (lf 1417261)) (node (lf 102762089264516544363790356) (lf 8781713122063677227050) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3391797)) (node (node (lf 9731956871) (lf 8265042148516679974936) (lf 9731956871) (lf 9731956871)) (node (lf 106114751766697) (lf 6493992579054663139336) (lf 106114751766697) (lf 106114751766697)) (lf 1925351) (lf 864780748316999696)) (node (node (lf 88520954929301) (lf 8855301938875533361192) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362575931) (lf 1153019371074240532) (lf 4362575931) (lf 4362575931)) (lf 16040943819) (lf 878304193461829676)) (node (node (lf 303139) (lf 7600959378354602573878) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 7231889378995314442276) (lf 13490512007) (lf 13490512007)) (lf 1693419988264583256) (lf 113262784872526))) (node (node (node (lf 40134926016521) (lf 1008885487811264528) (lf 40134926016521) (lf 40134926016521)) (node (lf 15906218149) (lf 8855446078252865290324) (lf 15906218149) (lf 15906218149)) (node (lf 1728711) (lf 8707908134668730171440) (lf 1728711) (lf 1728711)) (lf 3522881)) (node (node (lf 3288473615) (lf 6862963501421172195358) (lf 3288473615) (lf 3288473615)) (node (lf 4094058517) (lf 8560081958509419560968) (lf 4094058517) (lf 4094058517)) (lf 7315693605) (lf 878296495538143256)) (node (node (lf 7969822186296669536392) (lf 819749695282135084) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575607) (lf 91270203015206) (lf 12953575607) (lf 12953575607)) (lf 16175194343) (lf 1008906383028650038)) (node (node (lf 10847144912192639614982) (lf 8265006138411358617658) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560262138234951729288) (lf 1062950678135930916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140753999085758) (lf 7084234350616960499728)))) (node (node (node (node (lf 1597573) (lf 6346436645261274316816) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 1008908579166224442) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510207049) (lf 1153018272770555942) (lf 6510207049) (lf 6510207049)) (lf 3375385)) (node (node (lf 6198790635083801870468) (lf 7084324427007554584600) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040386703) (lf 1062965521542905892) (lf 16040386703) (lf 16040386703)) (node (lf 14564270233) (lf 134152767569980) (lf 14564270233) (lf 14564270233)) (lf 3539297)) (node (node (lf 14295408787) (lf 7822320294045380313118) (lf 14295408787) (lf 14295408787)) (node (lf 135802505339063) (lf 8560027918612425900046) (lf 135802505339063) (lf 135802505339063)) (lf 16577798375) (lf 837759151492251678)) (node (node (lf 10551960965571011592206) (lf 927836086473424940) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223011888) (lf 140749435043890) (lf 175926223011888) (lf 175926223011888)) (lf 132507192107241) (lf 105564055633984))) (node (node (node (lf 4630683653) (lf 6863008529720864587792) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160329) (lf 8855446067257749012544) (lf 128105521160329) (lf 128105521160329)) (node (lf 12396716463577138528272) (lf 801734196187250730) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 3309863)) (node (node (lf 1417355) (lf 7600896311467144855576) (lf 1417355) (lf 1417355)) (node (lf 62126769446929) (lf 17181597880) (lf 62126769446929) (lf 62126769446929)) (node (lf 17181712600) (lf 140753326932028) (lf 17181712600) (lf 17181712600)) (lf 3539321)) (node (node (lf 12282159251) (lf 774711499985092648) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 6567779561946705330196) (lf 1531963) (lf 1531963)) (lf 128108474212521) (lf 774711505823563816)) (node (node (lf 106113677910161) (lf 837769591349788726) (lf 106113677910161) (lf 106113677910161)) (node (lf 46734412161093) (lf 140750643003460) (lf 46734412161093) (lf 46734412161093)) (lf 2007157) (lf 1080973872671359048))) (node (node (node (lf 9597689991) (lf 7822284257551779889168) (lf 9597689991) (lf 9597689991)) (node (lf 33538124898341) (lf 1008916275747618888) (lf 33538124898341) (lf 33538124898341)) (node (lf 1098997070630109380) (lf 101166881407024) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3408183)) (node (node (lf 13892722831) (lf 954846689524023320) (lf 13892722831) (lf 13892722831)) (node (lf 132503030800529) (lf 8707601867903835865096) (lf 132503030800529) (lf 132503030800529)) (lf 1990891) (lf 107212048007184)) (node (node (lf 101715631349911) (lf 8855337967672552390696) (lf 101715631349911) (lf 101715631349911)) (node (lf 1423172670715281452) (lf 1098959680723976212) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 1941613) (lf 94568939356204)) (node (node (lf 1368227) (lf 900819989085880374) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 6567833613938326896676) (lf 1646665) (lf 1646665)) (lf 17181868268) (lf 116559172272212))) (node (node (node (lf 79791760605869319544422404) (lf 8265069165716397735952) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879669903) (lf 950352988990685192) (lf 11879669903) (lf 11879669903)) (node (lf 1630359) (lf 1098979476094484530) (lf 1630359) (lf 1630359)) (lf 3227973)) (node (node (lf 11879456911) (lf 7822194193255813709854) (lf 11879456911) (lf 11879456911)) (node (lf 7852154901) (lf 101164197052424) (lf 7852154901) (lf 7852154901)) (lf 15906709733) (lf 878307490654584856)) (node (node (lf 3959676955) (lf 7379535393577343860780) (lf 3959676955) (lf 3959676955)) (node (lf 12819325111) (lf 101166479573034) (lf 12819325111) (lf 12819325111)) (lf 1974511) (lf 107214598504502)) (node (node (lf 12282290311) (lf 7600959380553625829434) (lf 12282290311) (lf 12282290311)) (node (lf 13893197963) (lf 1044925280483246116) (lf 13893197963) (lf 13893197963)) (lf 2105537) (lf 7822104113566684741648)))) (node (node (node (node (lf 1597575) (lf 8264898028930557345808) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 7822320312737077985344) (lf 101716168335497) (lf 101716168335497)) (node (lf 6510206993) (lf 855775192826740774) (lf 6510206993) (lf 6510206993)) (lf 3522841)) (node (node (lf 7379454317793767399558) (lf 8855211858086892765208) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1071953479747289230) (lf 116010826154026) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728667) (lf 140753059119208) (lf 1728667) (lf 1728667)) (lf 3342697)) (node (node (lf 14295408773) (lf 927828389892030494) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 792711603769704462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16577781927) (lf 900809546275553310)) (node (node (lf 105014166282383) (lf 94566053675052) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115288670369) (lf 130854233047150) (lf 106115288670369) (lf 106115288670369)) (lf 132507192074417) (lf 954868685058244672))) (node (node (node (lf 11074084997) (lf 7822239221555506102288) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 954873077803089992) (lf 1400875) (lf 1400875)) (node (lf 696403) (lf 882798990016872490) (lf 696403) (lf 696403)) (lf 3244331)) (node (node (lf 94567664795780) (lf 7379562404179991855128) (lf 94567664795780) (lf 94567664795780)) (node (lf 11879686313) (lf 134154579509308) (lf 11879686313) (lf 11879686313)) (node (lf 843877) (lf 1153049061109858372) (lf 843877) (lf 843877)) (lf 3383707)) (node (node (lf 6715326495144419672198) (lf 8855211866882985787432) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558541550665754) (lf 1153011674492731412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1049465172316979368) (lf 878307491728326696)) (node (node (lf 15100813465) (lf 837769594302578742) (lf 15100813465) (lf 15100813465)) (node (lf 117111478853765) (lf 6272640672762163413028) (lf 117111478853765) (lf 117111478853765)) (lf 134706416615636) (lf 116559171977292))) (node (node (node (lf 10134610055) (lf 900799095412162576) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 1080977167783411788) (lf 59926672416805) (lf 59926672416805)) (node (lf 974937) (lf 855780690384879664) (lf 974937) (lf 974937)) (lf 3391803)) (node (node (lf 10671480967) (lf 8855364980474223640600) (lf 10671480967) (lf 10671480967)) (node (lf 3959873587) (lf 1153012773199069192) (lf 3959873587) (lf 3959873587)) (lf 1990819) (lf 1008895936393117712)) (node (node (lf 119309428007061) (lf 7822347321140702724136) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356211743) (lf 801730904363253796) (lf 35738356211743) (lf 35738356211743)) (lf 16175177957) (lf 837769597188259894)) (node (node (lf 88255274378863047984037892) (lf 8265096208204882935862) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028745) (lf 1153018272636338212) (lf 7047028745) (lf 7047028745)) (lf 17181868268) (lf 123156242038880))) (node (node (node (lf 92918464454791) (lf 954842293893496848) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040468647) (lf 950352989795991572) (lf 16040468647) (lf 16040468647)) (node (lf 8120901717) (lf 1062947375842558002) (lf 8120901717) (lf 8120901717)) (lf 3244369)) (node (node (lf 11879587985) (lf 7379517371482252951582) (lf 11879587985) (lf 11879587985)) (node (lf 7852040213) (lf 1062924286098374664) (lf 7852040213) (lf 7852040213)) (lf 16443613413) (lf 927848735823216664)) (node (node (lf 1532059) (lf 8855274919476792344620) (lf 1532059) (lf 1532059)) (node (lf 1564859) (lf 801737501433020464) (lf 1564859) (lf 1564859)) (lf 1958095) (lf 107214866579514)) (node (node (lf 26940786663461) (lf 900822188109135930) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644899552838074382) (lf 140748494700580) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17248821441) (lf 6198817656675055681552)))) (node (node (node (node (lf 1335443) (lf 6862963493724590800912) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 927847081589702720) (lf 97318121808009) (lf 97318121808009)) (node (lf 5167980561) (lf 1153049059096592422) (lf 5167980561) (lf 5167980561)) (lf 3178789)) (node (node (lf 1269899) (lf 7379517368183718068248) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1044951123436044330) (lf 1450033) (lf 1450033)) (node (lf 6510321741) (lf 1044942872669356092) (lf 6510321741) (lf 6510321741)) (lf 3482023)) (node (node (lf 1677910023) (lf 8855364983772758523934) (lf 1677910023) (lf 1677910023)) (node (lf 106115288719513) (lf 1153049057485979662) (lf 106115288719513) (lf 106115288719513)) (lf 66528037642281) (lf 927848736225869854)) (node (node (lf 855771900802154638) (lf 8265096202707324796972) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1153027620231119008) (lf 107762877497404) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 141303419347121) (lf 1080969474624847936))) (node (node (node (lf 1613957) (lf 7084387473004291375120) (lf 1613957) (lf 1613957)) (node (lf 102815948431499) (lf 7822347338732888768584) (lf 102815948431499) (lf 102815948431499)) (node (lf 1728659) (lf 140748897353770) (lf 1728659) (lf 1728659)) (lf 3211569)) (node (node (lf 9961593089371192508422) (lf 8855301930079440338968) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12953460905) (lf 101165808287752) (lf 12953460905) (lf 12953460905)) (lf 1925349) (lf 878288798419763216)) (node (node (lf 1261056275853262868) (lf 8855274917277769089064) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 104466155454618) (lf 792714902304587796) (lf 104466155454618) (lf 104466155454618)) (lf 7449960491) (lf 1080971124227833896)) (node (node (lf 106113677861009) (lf 7822284278442500816950) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670170696942895236) (lf 1153012775078117412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023655) (lf 131954482479180))) (node (node (node (lf 7305658333200028598407) (lf 8855337954478412857360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234469) (lf 1080987063388209228) (lf 11611234469) (lf 11611234469)) (node (lf 1777875) (lf 1071953475719888944) (lf 1777875) (lf 1777875)) (lf 3408193)) (node (node (lf 7600770206283894702214) (lf 7379454321087469649950) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089973376620322978) (lf 8560054936911655288840) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 7852597349) (lf 89619862323216)) (node (node (lf 119309428007049) (lf 8855392010868080934952) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691405471) (lf 1044925284241702948) (lf 106115691405471) (lf 106115691405471)) (lf 1957999) (lf 100066497495094)) (node (node (lf 1026913085091496068) (lf 1080963974181027894) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107668906121) (lf 8560090981101837107236) (lf 128107668906121) (lf 128107668906121)) (lf 16577847487) (lf 5829855753602429288464))) (node (node (node (lf 84122371432581) (lf 6346391613663047041048) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819194023) (lf 116009886548010) (lf 12819194023) (lf 12819194023)) (node (lf 8120901705) (lf 8560145031993947045938) (lf 8120901705) (lf 8120901705)) (lf 3539285)) (node (node (lf 12013707411) (lf 7379535385880762466334) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8707908112678497615880) (lf 1499191) (lf 1499191)) (lf 16443547813) (lf 1080971123154092056)) (node (node (lf 12550627475) (lf 7600923344060025405484) (lf 12550627475) (lf 12550627475)) (node (lf 12819292319) (lf 1044931881311469616) (lf 12819292319) (lf 12819292319)) (lf 62129856946225) (lf 1008908582051905594)) (node (node (lf 57727649128487) (lf 1080966172667117626) (lf 57727649128487) (lf 57727649128487)) (node (lf 113813011087502) (lf 8781695104366632828964) (lf 113813011087502) (lf 113813011087502)) (lf 3178761) (lf 7084261372214724771856))))))
set_option maxRecDepth 524288 in
private def p23142 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x203c2f5842d126d31564938d65110e24e423d84a3125616ec62a88dd06ae17442d78ccb0d461a9c35b86a90c321a246dd8cbc98ab249c6b2832b03b224ac0d28c5512520d4c1c08c929acb07640d9880f1256249c0d188dd06ae24e4251847b024636f41c682af126e17ac6b24df18872044c24484529bdf16bc2e34d65924e24e4251847b0b7617442d785c7125e1a9c24f86a91bdd358e24584ae83b307641958b9b1ac617cc49c893719f224b429c851d1729358e49a89271256358c46e83571272129c0ec88870906048c6de838d06562e6c6b285bb1be205b466486190bd6177435b8937172e1a8c2c185c89be30d5c25381230316361408386b7027e18643098cbd0d52124c6f7c689095537b61bb833e83b3076449a8deb891a37520ecc9271256358c46e83571272129c091847b1b7a0e342dd8de30bd624dc0ec816d1992186435b8de18d46162c2e441d99256249c49c8d6311ba0d5c253812308f636f41c485bb0e5e37840c586b7007619340ec8325060237a61728b589bcf041c6f2c49d0b6235e26b1c927125637941958d6312520d4c1c08b928ccf19a43334de5824e0e0465f4de18d0a33046f04de3864a2e6a6f0cd831265377e04e80b69bbb01940a14c559256203c1ba85e51b3a15bc1698c549bb716ec6694dd986c20e826b1c92b06f205f466b8d63033a11c41958db9019609f44078d9d16f1375e2fb84b299af0de466b4dd58bda12ca6e9c47f0a3a17226e8c1a91b8d0d960b883649b9f10f424d4d8186de0cfc1a082db1b0136ae21c8daa9b9b027c0114dcb80ea37260568d7e9b8f04cc1bd8cbe9b8b0d7c66b4d9b8cba199435b868d0c321a2c6cd81909b870bcc5f146518d5219426e0c6891b7f1aa43094d699ad206426dec65d0cca1adc34686190d1606446ddc493095536163078d85027d187609083590c3936261b68cbe8a7714ec30c461d88fa128c0b78da503210e2e30e8d89071536e61bc85e89b6f10e42294db5824635ea6d9c1331b4136c62298107027d36be21c844e9b5b1a343454dab8226114a6d4c1bb0965369e07f82dc9b4b05ac09f4da3823a35ea6d0c1a5197d179e1c080998ade179a04bc097000e02626cfc3810bc53676157856f126d366e22c84aa9b330ddc6cbc5770bd1365616b8c7c9b2715cc2ba84d89b230df42f14d8f8ade1782639c2d718e515962b2856709b114ee35b868486cb0d94099819a833304c429d417b82f603040cc4d7788f210dc6bb4d8d99820e246c5c68b1b131a343324d87886e11e408e8109027e183c30886b70d6a186433d8191092611226c2c1070315360e089818a9b03090c26c4d7f8222042c0114d7d87860fa2676cced089135ee253835502de06426bcc43708ea11246768cc09aef112409f8d758cf61ad43084d7386ee178a6b8c50d0bc135be346861c9adb0b5c5c34d6b8b8e1a2c34686ac9ad30e246b3c6190d6e19726b2c3571725358e0938cd683af00c40eb4d61890e1142314c4830285146603686290d6217fa28bc5190a2e11ca6afc5c10bc501760e7851900b935762f585e68207133c269810305c5356e3568d598d1a18526abc4f10a693556277855c9aa715140508261048934e669c8620815302a424d4d3583a634d26a8c53f1a99353e2318cfa9a9b026c11d4d4b83a616b417046718d0619c26a4cd330c3d351e12e82449a8b0f1c0114d43874a110c1d94d41890e11ca69fc4ef0a69017602e81f299eb010c67a4181830205fc01146178d6e1a8a159c5f9056517f60a185fd0c2d077e0e684f503bd34f60e681de9a77016c23943c1874e0f0269cc6b30c7d34de27f81db839a076a69ac0ff1a3934ce35886289a5f07341238d2e9a630734022850103bd34be01e81d89a5b073427f803d03bd18b628685348bf717ec31646598a86126a2fcc6290d6218f21a7c63f0bf219641a746358d6618d2695c177067d34a627f8d27839a349a0f0c1cd03c1349e01e81e09a4b0e9c02285010779348e0e684f503b518ce35886329a43004c1e38119091e0fa268fc48708a519be350866e9a3b16b41714d1b843a34660e681d89a2f0734022850103b9188e35086229a2b152c05582449a2712142584d11839601340f24d0f8d6e1862686c4f90b9d34262d685b69a0f34346848d07083a101c4384d0d9a1a341c42f840b10b134366868a3b081a290a686c425083228d2685c1d302e605dc1714d098856107c2098a569a0f218c434841110ad3416025850903c9340e055849a9a03029c24d4cff871a33f635386a90cc133ee25685e099f3122c258453b818a33da29cc53b097a14e267bc17103310fae0bd802287cb0fac23083e499eb0e9c22684fd078133ce0e6850103c1151e2a3849a99e3123c0b3417582e605d40114cef891e05a2676c6870a4f1ad433d45258a4e12dc2924ceb87de1012674c23d0681339e1e1840299cb17042f48ce385120d02670c14302d7186435b860e82c305ac232816099bf140c29f856299bb0d1c1c44cdb8166157266cc5550ab6136266bc17d033533561a98cd385ae0c02668c08d07cd333e16b834705f533361d2842708420ec2665c4830b8d33261ab8cbc998f16042be8ca4998b044c0d98cc382c6059404383249983128c23a849d095532fe0b8819a997b048c0c8409f813e028c24d4cbb81fe0b8265cc1c703ad) (q (ReplayFast.packedGroup 6 0x332e2dd8cca9993129c6644e0f891e383a6c4c1a71b11369e0e98da69ac310e46b04d518396354268ec4ff1a1132ee0e98d1c87730e9c1dc43bf874e0efa082c43f020907760e681dc83e7073c0f9445588721152228c43908a10fc61d583f087770e9c1dd43bd874e0ef21e6c3a9079909160e8824485c7074c17142e183a60b8216ec1d305b90b7e0e982de926b074c65d437186e224d21b2c1a706c9354e0e88d529a2b074468a4e1b836602c40568cfb804635fc062c12502c5019e062888f03b2261c0338e311042018c6ae80970be62b0c2f98e31104235744bd81a911d2047470d84af0b72104c67d897e9c6306ec65bc5f30969019e44781d9130a17b465b882105a60ab46b18066996f261c0ec89850a3e1d2c0dd8da919f212144bd8539130201a4580897d075e32dc01c83ba9c5f04cc1bd81a09c0704746d8c109027d325e1e2847292cb066405680eb00461a360968cf68bfb11f466085fd0d1d1a2e065817d06ea06940ce40c5865a0312309c37f1b6512ae019808e818b260c2558463018a25ec3098c970bc215b4207897e8c2725ec2f58427130903164c389830c26121c4c0849d018a223a309c4871302260c0ec888f130e11f4660868b0d1a1ab42f589850a3e380a255c88f130625940ec89871c5e26042f589850a3e10e423e84ab0d161a2434686a90d5a184c6d844ab88fa128c255849f12f938be447898312ca17ac4c381d9130a147c24e847d094638bc2554965930e25946ffcdff1309203e21c85b5101d35c62df8d7092cb25944c087490e9638c42f085d10ba616d47154e318e921d2c2e885658b6a16cc2b24e2f8d161a343568e038b62172a6bbc1091c05259624e80c5821216c46bb80c5023a25946af88e89c5b062c08b810f1c5138ae2a98db4992f261c0ec897b0a4214e464b4e29815a008a713c3c308e5389617b8be49c470f6c23940c5824235da060c0c1018a008a710c12719ad387e25184aa9c3b02240b1846f07d1386e24180690a42050c6ad85c89b6317242e5845b0b5e36c270cc4a7023a064270bccfd070d38560838db68c33116430c4e118aae3842709c6130d5219841c44e118aa61362707c127035602240b14e0d8bd6363a705c381110d113e2b7844e99f715b467d4e0986fa17a26c8c5c11b21381e2b685e108da033c2014e058b7617226afc37f1abd113e1c085e4888f10dc22343b5889e0ed42ae493192620e3a701c5b11aed375e2538dd68c33129c1c6865d0cc21adc35486190d4e064422d85c89c0315046da4dff884225f26fec11d027d37ee1bb88869bef018c0a14d9d886e041c2244d6982c222460b1812b064919f62378162828b1a3433e406783b2025c575806300ce224209dc14508b204ea6aec5f31ac524de30a865c926304fc495cdbf0cc124a634788dd8cce0e3a443c5eb0d3f15bc2f2469d8d3e1a72407c3b5089d114e2538d6883b324c422981bd03b217044988453125637dc49481a9037606dc46e880f110e0d5408e8d7b0c321adc32e838d1b3a0abc49b837d1ab937e61aa811d1acf0e246b38d7a9bef07644988df386e617b46af493986e605f467289349267120c499492f9a3e171a1b3c367125d24d6099817d034124c649a893903b217042f485e30bd624dc2bb8415126137862d984d89bb311ec66085b11ad524e61be81d8926704fc6ad85c6925b04746bb445388a60764496892f8b821842496c45306c60762308c5ef0bc5114e6f988871272120c6f088dd023a24ac30889291af6186435b860f027e114c6ec8485021224ca33dc0c701f518462298dd9090a24cc245892d02ee378446e8df3110e04740c581070c22128449746119272120c09f86110d6a19ec21b8447075e24ba6fac3731abd37ce229848d1bb33754229c935127224ac23d84a31bc223742298887023a37644948d7b0c321adc6fa4dd99bc223742298887023a24e423d84a302ee062c083813f0c261aa43448df288a7378446e892b09463764494835502de114c2448933093a366c66e445382de24ac1aa893908f6128c66e86611b7a366c354845b093a1a9c49985c70872044c2d784529bb305dc6ec4de19b8e07626ebc1911ace0e326b2c08919dd347e29386a4924f17d416883a28e6316c42e3472f8872347a32bc6b50cad193601980b68c3b185c18046158d6e19320ecc1d91272249c2dd872f0e6218740de81a7037206d449a88dd101e221c23d81230bde17442e985af09ee332c30a8351175b178c2f285731b69185625186a30d5a1adc34686190c2a065407281428c3b076430e89351bae17dc2468329173518760ec89270bde2a142e885d318aa13dc46e8bad0316376424d8107110e150c30e855d1aca24a25d6c1d9124e05dc494835906d62eb26ecc18b020e24e423d8d83126633b621b849d198216c46764dbb8b8e185e30b864c9b6b16f42df84d89acb0d846ec85930bc931560d38d8906da11c42f141d983b231540dd880f1aca17cc49b8425125d3596493892b03b231540d488dd06ae06dc1958887127216ec6498377125236d430c86b70d46332c65ec5af0ba1315649389351aca221c090893908f6128c49585bb18aa36ec46e83571b7a0e342f589371bc21adc30c864d197a36d4180816d125237b616a8dec9bc311ec6f04df58d0a37ce255849f125d36ee62a81d9034a) (ReplayFast.packedGroup 6 0x35240f24395899e16da18ec08b1d910afe15f831d072a3aa2592cb251d960bac1738b5a964b2c945c482f116ad0e561ca83931dc2062c0b98e2905ba2e3a754c5ef1bfd38a601e8ea89af302c471446738ce60e920bcc1791af13ba66178249189104b60968dc49dcf069c7664ee5825a32fa771c1b907413b866cd8393073605dc7394d6b9ad6387a76fc5231dbb01b434ac6050d293b6e2ac85d29da3396c7688e5c9c6f04c471b4ed981960672497c92f0889396e0918e5a9daf133c2ae4ed582e63b4e1f8849a9da335bc3294ecf82e6062a766c17103153b2e59482e516410bee14485e8828b10dc0a282fa9d9314c41f24ec78166078215fc2bf07260e6c6ff4ec58492095c12a8c3a9d87093c1288c5c826f03f409b4ec1899216da75fc0411b8713fc0f042bf857e370a75ec009003204626ffce750c22174c2d58dfe9b87370c2f783a0925b12744964ebb8b62275a75cc55904d1369608e8da51c313ade02183c09d6b128421b4eb38a22143c2394e819d020ffa758c49d086d3a0614883fc9b870e547408dc31d533abc2e94ea589fe16da68fcd1f086d370e18e8dc29d1b13c47464e81863a01046e1ce811b4e2e3e1ca8b8f072a0d447548ea48397072c12481d69913093c12a8c2a980f301c6448dc318f9322617482ed17ed301e6038c8919653a7674c8e9c9d37156405b4e999d320ba474d4eaf89f6099c0f04ead893a395a755c1211bb53aa61728b649d4f048409f4e9d974e3a745c64e81864605dc7404ea5973a0e545d44ea388ee3a862d884a11cad3a7e2d689348473026c11c4e9d85ca2d8a74dc2f316ad3a665c482ed16b532261728c889d0300ec08c80ff1d013a5e01d81188c9304844994145828a192274ac48b09653a4e31a863e9d230d5c09184a3071133be0468321025633ba1dbc3b7022e3582747c40308c212ba746c4ef0bad3a2e2b885a89cf339e40334e739ce61742744c11d1b6336c46604e87860218543074e8580a612aa741c42308522622740c35d067d39fe1708019001602da73cce750bde174c27b85b709ae135473c43619cea17bc2e984f702ee0d842f283410c2215040e884691b6a0eac24d4e7d8a76330273dc4710341391e032851d1c8d36c63448dbf1b6114be296852f09b139e61b58e019cea17bc2e984f70c2238042f24e778b5e39d62f785d09ce70cfc2e985ad1bff13dc2db49878a8213624bec243068119ce3398626822b36dc6d785cf022a1d2627c83bc80cf25f43a48deb00cd260e34b85c892fb1d240db806692f7044c2448e248e97155c1de474992f6019c089898312f6261c23d8067091236dc2d78dff0e921d2c4be849f0bd6159470f85e10d1216e434b85c69ce311b41f44e6f87860ff2736c51f0b9505860d9808902c138ae2ab8e2a9cd7118c23881629cd300fc1dd4e6789fa0efa064c0c9004539960d0897f81a2035c011497b92fe25ec4c1841b12f9398e1b985e89cc315c42014e5f83d6017a720c08702c105ee093817b033235fa690c501078126062dd8dd892ff37fc4c1806712fe0224720497f80ce2604298897f12f9260672f81071302127423a89870b6210dc29386a51a4225f4033897f891e0fa41e1840912fd397e72f8067091e35a272fc0670366390272ec35902de38d267dc12919f5396e1ac8dda9c8715042ae49858bd63642033c067130a32dc7214e59807e393272bc92f086d395601f83bc9ca715c41fe40d981b233da0cdc13306f6066a728c5c106fe17a2727c17711d13396027809091d3174c2e8849b09ee150c2ae488f827e208622d85c6888f146c1f340679c8626142f98e49130225f42508d5d12f60ebc033888f104201944c38483035223a408e8ce5088d26164c28067104210944be4e4d813e02da725c5ed1b21392624284ae9c8f38ec6ad8e049c8b38ec6ad8cca9c87019c4c18e419042108c4be4e158b5e38521fdc54707f60fc271fc5af0b9d38f61e183fe9c7704840a1406780ce25f471d8cf9096a25ec2f9841d130904be09a812e9c7706ec0334cf3819e03ea033c98312fa106c4bd8067011637fc298840912fe223c23e83e5075a35f4243898112fa127c70f86870a4e33ca71cc5af0ba937fe6ff89829c6f04b40114e2588a236dc27e83bc9c3b347c2224d39997234e415a4dbd89c632e26cdc1770315361e16080fa9af304b40824d7583d20c626a6c5650bc1351e2d8843699cb33944c04d218a36172a1b8c0cb06e1111e09e8d75088d341627983b899e704242234ce58212223a662c3c307c1259601a803908a11ade02a8472825f04bc01143b588720ed235ac48919891ace0d289648947128c6de46b18946366a354c0071a411a9e2478e1c8d4312746bc44a7894e361a34dc03d19e51a661b78ce48cd30bd471241d789da075a252c1d11a8d11260e48d4c876308046824193894e064a0f2c1c903c9079e0e481e68477072c11d4239839608e21d2c3a507610ece1d283b2886f10dc2244445886e11120c7c4a7031d0656253819487ef12941fb464b8cd2192a301c6a10c0519b6359866c8c431acc310445d8d52117234bc6a90d4d191e35a86468cab1adc32a465b8cb61a6a341c65b0d2d19ce32d86728cf31a0c33c460d8d061832302c6830c091a06358869888bb1a0422e4e358246064625381909c6705c40d181270335))) (q (ReplayFast.packedGroup 6 0x58c0b2808d0649172e23b873080e71094210840b10dd01c6038800100e517162e284570b953dae25084770a3a0ebc70ece1d0b9536ee2dd8dbb1cb53da62dd892e82d304ac043832102d135d61be85c102560c846ba4ceb81aa33aa386c70b0e1a008a7b3c35506ae20ba7b2c12900f6058a7b1c2931b5616d472a492f88fe12841d785b1125d367e25984631b3d0e5625f83949ec315c46734f5f86923d7615383869eb7366c01d8f569df7366c1bb8d2b01fe05dc21c849b1df615dc2f485c10b7a0b8277dc177068202b477d4f59890604247504f5799d20d0412080b69d8f033c2bb84028a030d241c34131826203f401140818a62022c18e82330102140476342c983660b2219ac2d7066937de2418df69c8b120c722417b834a05ea228c4d108a115a620a85688c5b13c43164ec384923b0a794c4831c0938ee2418e3a889b13f42264743842a3ca20ebc50d0e85071e0e381d6835b049c0d647b7836e1eda407c487101d06660d281989eab0e2c0c94ef9880610041e58ef89b8b05c40d1818a835b06b46e24d41887235027a7c13302e2068421c83fb8936029c1fd43cd837633e202ac05507b20f3276cc1a502e23b620d7c171035d0dae1b5818299330e9c1d484cb0986121c7a74be7993232341798be69ea7132c2618f3d0a6d3d461d383a90996130c2458f4f87c20f8c04585349e9b1c0c28e86f29e970eac21d849a9e930e9c1d4848f07cd0d8e1b183a09e8f3cbc1d04cd1891e0e9c1d4853119a13d1621d83a91e6f170479b4f43875610ec7a0c17709350a4e24482929e7f0eac21d817109353cf61d383a90112123c1f14f3b8442348a79cceaf16493cde09584728f331e441d78798894b02842524f3581863cce1f783fe9e6306ec25a444d889a0efa797c35d1aa53cb601f8f2b89f20f022fcc1d303a20d0a1d8c04d0bf107260e483b09e5303d47424f2780a6023a792c4a307193c8e07682969e4308642d249299252330278fc28506853c760b78e189e3713d4113803703b93a4e10d8e929e2f18143124f118a2634fe2cd8d3e9e1f144c0f94ee380a6013c14b4e938a26014c0f94cdf87ea337a700c04b184d37fe31f82b099070f5c2914c7f8a7e08ea63ac58318ab140c2914c4b809a309a618c04d03c9309e28581e49843026c3994c15813a037a609c04d0a120792608c06d0c0619025efc1e5179f148c5e1c6830c612d0602780de8f73205420488128f6f12342594741805232e2399c53f05623a4c11d45f9856217e40f246118c222d041788bd88c230b9c1728b30835f0da40d745e58f721edc01141af835e3b62228c4511476103c52b44d1884213422b4c40b082228e2268c415084e28d2228c4090836290a0a4c05102922f721e4c56907920ff2165c1b719f10b26089848908a236dc27e80b1015a0ef40448cfb02c50b1e01c84f307ba0ef215cc51f0a3a25320c1c5ef0306174a149c11308a1060e1498e0107561844234849b074e134426184630bde17946ff84510306164c15c855c85270a4c3a08ad28527074400d81cf0c2211a42f785e51e1e0a4c12386110b7e17bc16382cb1e2e1cca149c1d1039e17bc16483a101da0a4a3a0c741177717bc576c2d11dc52b4e006801b016d1d0626984c50bde15742e94735848e02da399c74117be07440e9833d0bde0d9c5698aed0e661cd462a8f110e092bb60e681cf03a608140ff8bba95a71d040e881d3067a07345768ad3179e2f6c5e182b90e892bb60e881d3067a1d0439a81d918222bb415c8c489823074c3a085ef19052bb60e881d306620ae46104ad397be00340e781d3002a07ec5698c13011e30440aa8aec97bf07440e9833d039a073c5ef8c1518ea31fc618824f06621d1439a81f70572312a59ccb3918722fbc1248c5a96732ce4125825517912ce65e9824f184d2bb61788b3895a72bb410381fb15a52bb660a81f915d92f7601a809497872f741988bc29e3307ec0ff8bd08e87163c69f47418c2211a423185ef0bca37fc3a081d11c020eac1d3849b08a209c40c1c5ef03060e823a0c5ef06ce3c6416a833d0c22118c2348dff0e8638043a0801b039e179415c8f0f87420614787474387560e9c24d84510306044c1cf83a106520b1c3a382d70e851d063a082d70e893c3e78782929e3317bc2f286110ba6118c6ff8d0d0a82091c2b7855c9e2f3a3429a4f15857e0ca2789c2d718e134362da8d0d1b5d192e33f864b05f93c461ac8c82866b05bc72d835906693c3e1fd849a8caf13ec0ed43358c9e195c19a4f0d890a12ca785cf0b084610b44694f0b8fe610843f54f0987c208bc1f145e788c6179a783c5311af93c1614082329e07010402284508103020401e82328acb15946a685a69e03174c6a685d09c2b1a5c6df8e149dff14ac2b585a89dfb120c09f4e478906391a70ac4831c2a332a77dc24307e1385670a813e8c9316ec3244ef987de008a77bc403080211bc24c81a09c5b06647164ef58a860fc2779c48707d13bc608280229ddf00ec01f845081833b940604d4d9c563532776c1751c59030606083eb9dca067c0ce813107d53bae65f8ee502e21194098819d08a2027401f80229dc3020403b80229d5f00f475746b388fa387a066c0cd01f602c43594ecb8a461a0c3134ec98a6216a2754c17d033939f6232846f07cd2e3e73e8e3496af) (q (ReplayFast.packedGroup 6 0x3a1c77e461d8b760474665861d12653c062f58f009ef317ac2e84df5916205dc1b58df5117a0dcc2e085e911aa0d042a488d91ef215dc1388241112a0fc4153834d1552126a6fac8b102ee3eac7c78df506e617042f483410a923de42bb827104820fc424d843914ce267c153834d15513eae1b588b102ee0dbc1a08ffb0872090412185c10bd23eac24d4df5916223562f58df491630dac46a8fd113ce22c43c0877f136604741ab81af141a3ffc1c682af054e3fcc4224fff8b76120c32e86610c2a1a5c6df830119960bbc09f41af8bd606bc7064fd191aa3ffc7e850019c1a17ac2de82df18e13ffe46a836b1bf23ff676889c09feb38342f58e2b0b9d235646a85c106fa26142f48a0d0aee3fd27f8c5eb1db523567f88df9130a23642e0837d0bd215dc20588d49fe30dac2e0837d1c1a17a40a085771fe13fee7c78a2a9ff3174c2e885b319b13fde04583e89feb102c5024ff3816625d27f8c40b144d3fbe2d98d929fdb0d5c4d94feb9d6a14841aa8a189fd304bc7ec4be9991e0bc45f446118c222f9463682eb169107ce28b81f28a67130c26585329fcf3acc2994fe5898a133429a4e7384be3afa690c4771cad1876173861c808b0114690439b89420ebc29085b119f50e4e0bb8fe507360e4c7394fe59b363f3478a4fe3897e131c29a4fcd82ee0d6c7e68e969fc301047db4fdf81fe0b8a7dfc4550e5e3efc72a4fdd898a134c2ae4fdb830e126a7ecc3c71a813b5e2608ed6980b09546024fd78a8a09127eac2e517d13f4e2f785d29f8f3f1c2e84fd191623b444524fcf830a126a4a5c51f12953f3607f833e9f9705dc1a04933823a24ca7e4c04f011d3f1e65d8b249f8b345424d4fbf89ee13e422a4fbd88ee11fc5234fbb878e0fa27dcc1231f36370477e4fb789f60782576c5f515d9032605080b68187030c064423f847e0d027a7c4ff1a792bb61ae8aec985730fc615825517993ad64f98521127939de29084a1075e33ea06dc0db004528a62dd8a289ccb26b4032882e86c70b440dc85f506c538b60978e269c1f09245b24d898986031c0114d598372249a65fc5b11d6928a623d85c6939b09c41a047b18ada17840d7ce2b0ba505067dc8141035e1e7c51787a10f6205ec7df47b18836108c50d8e0f10a506be0938d8882833ee40a08a2f1f7a3ee40a08a2f117e1e843cf81af138616ec2118853034a06647ac8a2d076e3bb20d7cfb9028228bc45f81af1f1e28b41db810f1f7205c409987a10f3e0dfc73247af881228a20d7c47b093e387c7c78689145a1a5c39785af0b8e16e41bf8f4f0bd105061b28141035e23644ed85bb1dce3d645338117197d06be0d381af02e2273420d84230f5e1ec4716885e939b106c52441af86ca1104773810708363edc4e64141828223640d78a67076e3b9c65fce7706ca276c09087d30faa069c66586a30c2a04c41a8835f1bb628320d7c36513b616ec7ac41419cee0502098c171026232fa0a0c47b093e3eec77381071f8a16ec2e386ad1ab2108c20481af020e11ec43a8f0b10e2121c0908141078601841f18cf51ce904c60ce809d02613f161b288a71f8311ec70f86890d2e36fc4474fbb834e05c42208e9706da3b927dcc36b145e3ef47dc836b145e3eec7e081131f863efa7e0c36b145a16c47dc836b145e3eec23d849f1c3e1a1c2938eb5020e3f047e1c1b319de05827e0ca2f1f7f108c4294fbb93863ef42478fbb0b5e36ac2d88a2c9f7716ec23d8d6b893e35aa7dcc36b145e11ec48488bf023a3e6c34286891a1e1a5c6df8fb913863e3c6fe8143145a041c0308fbb1f7b106c50d4fbb887228bc48488bf08f61e843cf880f090e36dc2d785b30b8e17142dc851b1f7627a478e83511f113eee0bb83730682126c68185e90a9235f41f84fb986d622fc4848a2f1f361a246df8697023a38ec6658f2900c216bc28d85d50836286c1f28f2d090e38527dbc5bb08f63a845244fb587863d8a7d9c5bb0b8d085610a8fb180a6024a7d7c3c31c4e3cd40974fad8936151c7d54d039a060d027d5c57707e13ea67c78a0a9f4f3d9470d4fa58836217a7d1c5af1be13e8630b8dda9f3f0f1c7b14f9d82ee3b4e1a0824304823b4a1dac5d5090e0ed27cdc49f0d653e664598ed1114d3e5e49a8d4b1f2b1304267855d0ba93e4e23e849f1bfa3e466e086b29c73153c71c4965822625ec4b281629ed716c47b54f8f9eb2116c6bb4f8d891635f27c5cb151ef918660b783550c323dfa7bec5ed1ef93e266c985e89f0f0aac15381d89f0b0e3449b83009bf30d1c6fc4f83869a0a941c74f8186ae04747228ccb0d461abc6878667032a038c1c64f7f82de0d546eb4f7d86ee393c23485e29aef12846bb4f7b821e045c0114f7982ee0dbc674416b86aa047478e816b0c513dde2f685e29eeb15bc1be829a9d2f3a5c0c54c2997aa3b0c6144b1586ee05dc6744b1196362c441278b149ee7091425f81e09ee30ea421d84729dab006421f8ed49c3b10e404f40c5891204340624cfb88ee3872139c27704e617a20f7c46519f5031e06381ef1ea5330e23184710b82330a325c64b1d693dbe09281049cbf04a402f4891818e0f1c72f4161891e022444881609edb195c0ed84ff0b9d19f6230867c9ea70f1c02f4f4981123d4c7a44f6387d20f8c27983c090df12247b14731809e00cc0494165891e) (ReplayFast.packedGroup 6 0x214414981130736205c698843710720c942dd835702463c04308887905aa0aac7c24501865e0d1c16b82df18d910de2478dab0b6616bc40783b708721b6436b812b0b8235047ec83c502ea405c26c849b108a152c1b983408737046c12182fd076e044c21c8cf110723b447d4884485fb046c121885d05fa205c437839b10e50ee627c83b885fb046c42e824310de21cc6ba8f6910710be6095832102cd07be0d9811302c1046e12182f90112123c0d9836b02360584089811103de0c946b2846f1ec507be121836b05f206cc08d81610226041c7a48c950112123c09581ef08ee12842d884370a4e1a942e2851b1d6e0bf428081770bf2031c70d42fd81660bf2280c93d1cda283217ec4a1086e19fc3338355068e192c1c382051f0e25820f7c5c104860be4044836b0366046c0b08113091e04447da8107192a257453180b31a32267c0f7834d05420754504817706e62f444e685e883df0d1c4ae899f05420754280865f0c8e0bf42d78f6d0816299a08dcc9504860be4044848f03660dac677864f0236041c08881ef08ee12842d88ea1086e16ec29387670ed21a942e2851b0d52386a0f7c089091e06cc3e487cb015a386c0f7889082370dac1218c9505f206cc677864f0112123c0598d9b02c639ac3538e41117a046c35a85bb0b963a8c35186af0c2a199c6ed830112ea28341738f5c8d6b123c0d9808919de3d943b387691c35193e0d981130d6a02cc6cd86a7023622f419a877f0ece1d443e98ddb126e3d7a19ac293074e0b2217cc2431146044c7de8107192a0cd432782f90b623a842dd89cb1cee24ea327c335192a090c45181131f7a041c1b5864f094216c421b867f0a4e199c35285c5057224bc46a8ff1116124be4b08e77149922c62d88f6b1d6a39dc7f5834713160a841c3464f866a325412188a3022604440598a4712ba14842e0899f1f4234641a681d511aa14e45f74335992a090c451811302220eec7de8107036624bc17c8ea10b763fcc2f588b1175d0be67de8a4713ae0be4059899e85f3048c1ab85bb05f228240bb83350b8e374c2d78f7914cd0cd635186151bda0c0217cc34d02460d5c6ed82d7066a193c30a86470cba0be41248386925f35d412148a3848606cc6cd80b3192a0dac661886f1f7a24bc4518fa10b623dac73b898b13e60a8428086610d2e39b44c28a4c9ed725347b5898512c13e86523899f141225740ea85210542140433086970b8a16bc7b6841d14cd3db62f585e11eda2f5c2c985ce925f22f47208e0d1fe616ec091892f0b963e844f94ff393963dac4ed4e41917a267c50489d70246376c30a865d1ebe38345334c95848606cc1b58c951c82044c51584a108ee041c2d884370a4e1a940448ea30b8a16ec28d89c119de251428f8a2f1d6f17ac1f28eb719ea155c2e74e418112123c3ce879b03663e9a64ac36b0486286472081070226044451583bb1d4612842d883af1ed616ec67d8a2f138214842f5894506423252720c1b3143221bc51584a10b620ebc4978cfb0b7614844e088a3128914061aa850099e304ac046832119e11a9e0d981610a621a9a451c3211c811f962448dab0b5e405a121c36b04861f947f990131a9a228c2f6841f202a357480588aaa02b358c80a48a39da2405c2d88e4b1145405e0b78355068e208422c8452a02b3e2c455482186aa05bc1a38cdd08a6208433050139a9a107c45b8d5d1f16392c807c8a91da222723f2c36b048635348078f310fda404c7c587e4a027357420387e88fcb1f947688e4b0fc512d62f684b49efb38c40598f7ca02307a4119500f9a9a3cc42b687f30bda39243f78f6b1ac61fa2806c66719b9353e2e0837d1a9d37ce28f85c499ff33fc2e34d039a060d046b9c54b07e1208634b88209a9b35342f685d10ba613dc0bb85f91e8637cc1938aaf1ae5402e2f8869f86ee1a7a804c48b07860f8a6a2c3a91a89401e6df8661200b0a9c1a6838e9ff70d345c84fa9962a39326b9c49b0a8636d46b94f81813e0fc26a6cffb200a35347acc48b1ab717b42574d4d9a9a17b42e885d30b5e13dc7d48d5b0bda39247ac4d5b823a356c7c08e4b13593ea62bc8da908c6178466dc54119b539965cd8e4b064d35366a68d5d0c3a401a6a6cfa90bda17442e98d4d0c3a39947f890079c9626d26a6cf590d861b146a688469ccb047430e90071f0619846df86291c963992803ce4b12c53ea60dd8e311a263ea2802cdf91ff5400e27c84ef07c13fee7fd85ed1f1e39244f24ffb9fe63e3c7688e4b137d3fce2f68e489e6317b47984fed84560cb27e8c661071938262e08e08813317041be80989f5702bc0974abd81762af27accf8f1085353e2f880988adb17c42b684b51a9e12ba77ec12f0b823f626adc48300ca14740a18d5b0b893b5e1248bf69d0f0aac28f86189beb048c2294db78b220a5a499c60500d922f61aa8fec91630eb41d7831d1395229605680b1025d090e1b588b11bea0c9c12188bd114a0d5c58a8377112a0d3464542439bea0dac19388b102ee090c7c7861d0ece1da44eb84391e022c541bb88e913b625ac19f834d0aa232342e68ed7126a3efa30ec357023a3ffc30e8388848722c46fa836b02ee1e6c3ce89c10b763d64515843906ee126c681833f0682090c1f885770bd2118c2de8db5126a16d46db461d8b76047430e82f505d2)))) (q (q (ReplayFast.packedGroup 6 0x16bc2d88df11491190e4f98301135a38242bb8982858b04e40708579058a261444385eb0ade38345cd8b85176a330c192815503ea2b0c03885ff0c0a34cc3218e0105622dac13f820d1c1e2dd23bcc11b1181020604085ed1cc902060c980808de307f4700461d9f0e0a844b040818102046c30e88d08d5b0aac28f88388c3b046c30ccdf913f90206040819386ee366c0bb877881733dec39740818de218743568081032602e430c832d0116361a30cc35517362e4c1be85dd1f322e5c2c285810c31064e1aa816f0326343c32e865e8d5b1bc430e83011136020445588b2860311ec1ab8e910d5a0ba418048ab9c1215dc20a88ae8f0b0f0c763413580f2031e09a80c68c3b1bc423d87850c390cf60e981d106791e166cd8177020e37f46df86890d66124c6d283510ef30cfc07f8efb1d2d18766fc861c8ca701047a7461d810211ec3c28cc11f3627fc20a861d118a326445581071bfa36fc3309005135e170470485770ef225c40578652918b26c43538a029157203c3978c990b6626bc3ba88bc8f4f16cc45e478588f61a246df8dfd0d1e199c3c2861d020e02cc3d39005021225ca3d3c80f0e5e35842d983a7200a258c3a288bc8f0b041c3c287830c3a04244da8a0b1c12203c7f7872e810317ac5cd8327065a170416780810616178a378c89f0de21e9c464842111811e9e3788a2b0f4e366c0838dfd1b7e1a247cd8cc11df628da3d3c7a71a1e1a147cd8df913d91e9e08e8d7b13ea1e9c7cd89ec8f4f1a3c33380b3200a25ba378ca2b0de21e9c44fc11b14711e9e24e8cc10d0a1a1c3448d0f0a4e36fc70187a70b6236746cd47a7915639744c2889e8de328ac37888c71bf218744f988d513951bc637888c51bf218744f888d513911bc63d386f30de23c023d3cdf9148e366c0bb81070bf237f46df86891f361e9c7804a4793da17ac703840913dd28ae23d8483118d28160678e6093cf13cc29a49cd8952046a4e0c11b144926ce23684630a623fda4c1c9831317109c2078a06930727bc20a89f4831f0474670818e929726e472e89e09277013c011493783d23dd2497c92b071d23761c58190917b364c70448b183d217041be831891470dbc19348399c2e17123e4c3771a551ad615780bb1ea9194e1db8fe91ef50c062dd81230602194c6d68d6f0d691b5e1ab8fb319fa0e22356cfb30d461ab46878dad0d6b33242498e1e8d5f08ac29c46ab9be60aac354c8dd0d5d1a9e2bb8e088d4b116c4c1465f86aa3372325c2a9071910de1928d64860b11ec74842438a3a252a0f1c1771eb5046e08d824303ab17b43db411b8236090c0ea85af1be2078c182841f148d0c162d881d583c6046c0ea82430c9616ec1ab84370cbe21bc182465f962a197c23f8cff054a21bc4cf443786ae10da325c64b03c6272c20f811a8c971aa412181d50c9635d480b893c8c97078c08d81d50552192c20f89f283c71aac08d81d504861a9c0f186d7024616bc6f885b114121f2c3e48f7f055e3fd453341e383c6046c0ea86a7054a0abc0ea901712ea3fc45064305a02e28220f1c2430236075435586a7117a1a9441c8437024616ec1c68dd70c9619740b6877f0f0224f4504840d1a1e185404683b7022628140ca830506020f0c2bb8ceb0172078c16a86b4886f048c2dd84770942395c21b85c69073405c4d946a784861a9c2d78df1023616c445146d78b5e37c475d46b59cbe3dbc01146a78d4e1aac08d81d5162a1b5c35a812306ae16ec1bb838d0cba185418082d51a551b5e07088388d4f075408d8b150d4e1ad615282af1bf62692353c4770d56046c35381d48d4b1aac08d81d504860aa435a88bd071a197468786a50b5e37c436b8a091cba275a36bc5af117a0e3433086970cba343c23b86d71cba38143bf87810a3e3fd450646d78ed21d9c4d986191fea147c4ed46a5855222f41c6865d1a1e192c35289b30246065405c80bb19ce281235ac11b04861ad42d78df10dae228e2128dfb14cd1b5e2d886b58d561ad40fa836b0d560c9408d81d501c20ddc58a86d706ae20e64eb8439076e393236bc2a903ea03846498c510bd60b4a35ac4770236075415486a786ee2c5435385e90b7233fc2e383570d5e25ac3338f828c97192c22c8f7e8d571aac08d464b86aa192a355c6a71c111a96154838d0cc21a5c20685c50a3e1a92354c3730b8217a408d86a7881a1094352c56f0aee299233fc5b1202d197e4378a468c9f0234783464b9efe116c67f45c38b86325a323c2a912c10e6e12f80c883ab046c0ea8dfb0c9d0a8e1238e4c83ab0dac4f381d514563ff41218647091e0dac08d812b0b820e6a0eac36b0486191c247864b13ce11dc0ea8dbb138107561b5824313ce35d42e0824306d6191c247864b023625140ea865f01c2019c1a582a31b2217342f5814105a6154462e41d583aa197e7f8864f884a05020eac0e100ce0d2c0ea82a31eda0b4c630464b8b5e16c46d58a2a8c8f046c1b5841f14310e6e21c8e27081a289a17ec5c11cc5046e08d839b1072048c1b5885106ae16ec17e88730b963a8c21bc6a30d5e1854333830105ce0e221cdc5c10486046c17e8873094211dc1b588510b6235d440b839b108a23541b988790bd20aac28f8e6d0abe33ec355869d07e616321cdc11b05fa21cc2d8836b202e214217ec24305fa046c36c86d706d6) (q (ReplayFast.packedGroup 6 0x14ec51049ed86d6063425481c502ee17e47a18f0102d210844f649f182ee10e424d837305fa15dc68149ed884e284c20a8785143d279607983e483e30dbc0f88d8093af017c6bc49c988da100a4e2c48f1e8927064f28e5d137d26f61bb8f56937700f41cd49b388f637f24c5c3570719260e3c190050e89258608e8f7e92bb16bc758493d927a212c49fc42d1435135626184d50b6d24f6214842710a524b621e85b691930b647b748c7918a22ea454c9e50a7622a2462c5b11f65230624e8d46915f229c6fc89b4915711ec67689d8888b127422248398bf23e223f2c2a5055207623d7c48707c11eae29883e08e973edc2ea40db9d5e175206ac0d501b507c60f8829a8e7f148c1d2866d0d250bee17d82948e7b0ddc5d642cd859a3b221e4c3c90daf373c26c46a593763b444f1467b8ba617442ab85b68b970424496444d87862812167c52907c9090e45b8a17023a35da062c2c10cf5021e0408043010e03146f58a22822b11ac0948dcc818b046c043c4a9010e010c0628427081e28943528a1e818b12a420d8087808611340408043018a021c0448115064a2e6c2f582ce822b010c04080c50112261416740c58102010c08a8a1304861b5c39e89bb0b7603146ec8a20818b1e3c3c885cb01891b5e0218243144a0204247878f128235a408386d7066a288236bc47b093a16c468f8df28487020436b8cef04851cf667782ce822b04540218565884205a2167c2b914350b1621087ae822b11ec04080430dae0b3c4c282430f1a1e2c4dc85bb022a285c75082c5020e366c4f041158bd612242b281148daf17ac4c28de28327147c70241918b72116c2dd819113760d442f48577081226f2040c1930101159e72d86171e5114ee24e81090b623f020c9c043032612a42f68f7d02363c3451089e3058a392c4dd4193808611342b38043089a1b5c0c9847b008614ec08484211441064e0c980430e7a10843c7473d8af232641db84870872010c210841513c6287c76883c313763cd42e08e2c8daf010c22682b9884e108450940818102010c15c81688d4b17ac703461982ee17e22b3c421117114ee6fe8dbf0d12159c6608a2088ff09445b844539da227a2226c11b144505a60a08a248103010c2548cb7138101565b281f716d5010e2268043010211fc6f58055023605a428e84530fca366c0598113132629644e9834d0b621b5a229c11b0a7627f20b4c11b14bd01560408427089a015402180810c3205a43f2830113a905a6043847f060205a4352816f06aa405c2d889d906422afc1a383d708a51a961808d75136905a624481690ed60cd233fc9ff202e16bc2d88df114b5186620d80808acf3e6c08d444d8086064c226456181fe3e5a226c0550582113408d8567064e15845cd4567889a159a2b0c5ed0ac1159e08d8e4b0ac11136040844d0ace109c7cc45679c1215dc213840f11ad1136040847f023a11341938b790c32159c25181070712062c0b982dd05ce2e1a30cc3851721113670485771bf2262a021c2b900aa021c04083cf0bd62b0c7068cc307a62ebc021844d0e96173a2b3cda51bfa124c7c845618c322342164c5610cb618c215cc5eb1736261419340558102015446282b90fca0c9445542b980aa1eac462808108fe0f3c1648deb12c224f415c853b82de0d5435242c9884e1cf439f893f059219fc4af40558f560154192853a80ab231404085eb0b82381c2f0856710722ec40958b9b150a0f5c1e88ac3175e057c02a847290730f3c41c445388a60e22352c34719ba114e22986a50cc122460208d18907317ac46347ab918a020429083cf0f56224429c8b95064a1f9641c87e48f57020429083cf119214e45ca83251182020429083cf119214e45ca832506fa020429083cf119214e446288af05562dfc5ca83250b8204ac6f58821084e1e043d585b105922822457c0810a420f3c29c8b95064a17044628deb12ba22bc1a88d9692bb262c50648c98bd62ec4463cd710a6e155c27885ce918b0cb40408b9b0bd622aa460c355115f0df45d548ab879e14e45ca85210a7702cc7fd81d882c33e6c1aa853b1e3902060b08deb0101224646a85eb1bc5031604480c51122387401145cb8112172a0cac12306ae065244dd0051b163302448c48f1ddd20860e981cf063505860b0808110722084448889e904302040b08839104222466cd81130222123c0bb85f9015a042c6a28f62907305dc2fc8d9b1e86372a410c08102c205dc2fc8d9b0226041c7a18dcb0fca208418089c4904311ec24f8e1f0d0e149c1808cbf13911f960bb83730b820d042f4828904e203ea2e5c129112110de22d85ca858b11dc2d88dba8487383423889b3086d05863f281610102090c16288211da2405c3b387690b620b244eb48219f8633bc08990170b62299c743895c8fcb058408d89fc8f57283449e86ab069a0aec4ba416182c2090a0f7c5b71d39058604081610fca0d540b781ef0602405c32f85b10d62127c4e841ef86aa0df41a38b9c82c302040f782c50602058467789b1136a330434786670c874014059896282c311ec0b0810719da231420a8a0a83df07bc19a8cef06021d5a121c081058a190c41087ad0f560b247688fbd0486272a410c47b04863b4441085af0b6237c44e4424390720d541be8d750a7220845d585af0b6237c412148399042) (ReplayFast.packedGroup 6 0xe0442d85d902e2175424d8b2f014e150c06e83f090b72d1441b8877168e21d44e68873168611ec70f86890d2e3ecc2d7842710b611b423186d50da60e045d690030bad2cde0be8b36968f2d1441b8b43139a21cc36a86d30bd63834715887708f6387c34486971c7e3eca5a2cb45130a21d25a2c9cd10e61084432486d8aee10544364b43939a21cc24f8864939b21dc432880f139a201a59bc37519d12cd60d484b296670d1c6b34b31870238ca50bc37b142d203e0d4880e965f39ec2f4438b871638d2561cb91164e0bd45cc4abf89e60efa1d2c3f307a60e92523c2470ab910be2be83f5085d0bbe17582ef16c50f761ee8a468723142c0fb83b080232afc008839105e60b945a24abf957e2b0c5fa82ef17b52b0e17382f517c12afe5978b3305d22cd21c8c01116860bb45a7401185ee0bc41758c7a80130044004808e861f0c3c117839106492a161898e9294c7057c1ef8096938300ac4e0806c8c73026c6a880bf0c1a18e211dc1e5000a08ea524c1b11d29291e2798536945712046ee436d86da060a50dc1a519ed285e09980dd141305c40d04a0586f638ca501c1f90406303a4fcc9f914062cdc1738be294070bc41728b4693f32fdc5a882eb18f927c657c83d5194527b600e800f016d279627e8e5493af0b746d3810102c5270678b81c6937f34c469e84f507cd26ce00e801b002206e43a349b18b5a0b7a4d5c1bb1e1926462f58d5e93070624098495d89ba14241eb85870a45252e27081c912830e94336862a91a708a4464c159011d2276276866d1139231e5ad824916e123061bc817d1da522ee0be8ce31b7122e66378fd5191d22c601b81de833b05c40ce48a386ba228a457c5ed0ba122a61c18086825b05c41af812d1b363a5c08b813091430c7c6b2489d82120eca44dc3d50749223e02b805b08e6055c193488796922d2c1798b30907305ac0748960826f015c09b48359e2a0c9a407c5ed1b3d1e4e23a8eb082ff05fc464473181d61cc23afc48f1ec918b62ca862c8e97120c447474781623bb2352c4771d591a6678f833e8cff0ddc2f4413d9b8204f2333cebf1fc21752321c43f087a0b822fcc60f1b7e343c34486b3092638622b2c47512b905a623d8169018e06cc2fc89850aca190c24f8e1f0d1e199c32f84210846211a321c67f1c1215dc216841510c517e6180847b0bf20eb4321849f1c3e1a3c333865f084620ba321c301106a10b433f45f9860211ec1d68e0d0b7237643218e1f093e17e2321c6890d1e1a5c33385c70cbe16bc6f889b08bf326bc3af8761202e16bc7fa4565818e06cc1d682fd02ee0dcc1a0854911aa04ac2e081b30aee0a0c120831907e205740ac849b08ce26f401f83e308a1031e0b482b9032238244c2847b0aca127c70f868f0cce197c06384211165031e0b4818d09520dac0e282b9032238244c2847b0aca127c70f868f0cce197c3448dbf0aee15cc76a811d0c5201842fc8427200a02cc4c1896f0e8e031a2fcc409140d031e0638d788acb15dc2b288d3082a23322b2c5771bf227fc20a89f8888b11ec46042b983220bf40bb83730682152469582d913e223542fc8f43031a12a41b581c502d211ec58a86990aee0a0c12083f1093611ac2338445093e387c3448dbf0572108420488d6888b11142b288cf1136224a2b2c53b0572401c4c8444594b614ec46942b9823a18a4121c06113ad06460b4818d09520dac0e2819108f60c04121849f1c3e1a3c333865f0572190c45742b9864e11ec7069001110e16e41a88243093e387c344868f0d2e199c2e382e90711090e4d78df9114106460b483010322090c6fd8421114e14ec4ec4243914214ec4e84191831a12a41b581c502ee10e424d83771a0615dc2f4846d1d8d05a61b58243032205a470489850aee0b120b4c2b90952288466085b10d121a5c6ba8985128237cc0b442b9825637c424485b50b663d142e0837d104222f20c8c36b048606cc15c847b0d4a127c70f86850d12343c34b8445138223144d5816f03223762222c36b048606cc15c847b0d4a127c70f86851a1e1a2434b8df10b5e3ecc4d5816f0322171a15cc4a905720eb446a8169084212a446a8169025611ec5108cc10b621a2434b8e6d12820c8445843ad962a0ddc6fd8d2b1cfe16b47ca42b982ee21bc1db89bc84870dac23d8243057222a45018ed1093e387c3428d0f075a12a44c28564875b270429d889c8573090c0c684a906d6071415c83ad088a22e44c28785058911161b5824305720eb42e08487101e11ec08e84451f361a143448d0f0d2e36fc4d98143020e01843978d610b5e16cc1d385c50a3635f43a58f1d06a217a420487931b251d2e3b888bc888b0dac12182b9075a170424383b70872063425481c50f221e3c4c28169082a3ebc50f43ada01e11ec352849f1c3e1a246df86970d0a343c243811d1c2a26cc4d5810702de1cbc0c88dee85730dac2548243075a261415c8168875b11ec352849f1c3e1a14687841b1295090e0c684a906d6071423d89ed0486280c24f8e1f0d0e1a2429386971b7e1d2c41c88bb0b621714222851b075a279241cc3731a560b6c16c81770b8217e47a1847b023a050c03080ad016222946c488388e9711ec193874b118e22723a5c47b0a7626cc4df8fb3016616bc33480b10e95090e4f6836b1406106c1214a039172))) (q (q (ReplayFast.packedGroup 6 0x5b60b686f7108637e43ca464b9e861dea0b6c16d03aa1f120b6c8430f2a0e9c14987c3093a1f1c79f8f430e3e3d2c3bd85cb02da0d543688b8f0d62192c3b18d750e71210e1b0877b10860d9c3b148438f8e3b441b6871e8d4b089c458460f9156231a2b6c1331ee1159608385648a032b240fe8bbc8903041c35241bd824212020cac80f096a06f428084b51c9612a40dd8b4b036e06ec421889309522d1c03384a9032a046c3078d5d0ada263c20989888c1f12a45b54195832a26a46ae898c832b048c1ab84811456183c68780e70329224e2548b6e9087019c25488430236259c254811b00ce2d2c1ab82af1316216c4494843905a15e4157896d02463dfc7c589788903019424088430285140625a8e4b11ca3cc43fc8501036e21fc50d88f31c8e23d250dc1b710fe01942f988f5197a3912280c8f5096a14040db887e8a0312d472581bd11ca04e450d857900ce17b44768327155e3e3c72788ef11ce17442d9850096df25b408d896696d726a408d899496a706ec0434b5187023b625a7c12119a51a962d885bb0d492d2e412811b10591b4e09386d2969335240e44b479126046c44c4b459e06370a5a1c8f311ea14744754a1b91e6357447549e99d06209420d88228cf70d0c2d6867a93bf185466a49db970e37a45c84927837e249a3f7c02b0fdd276621f8439092e3a5a01ac0350231063e6cd818b02e63f1a031c06302de063a4eac35318e5183623c88368aa3013468880bd0c1a18ba2a7c5410b26157223fc47f0aa2153c46349b589e639522a8c551136a094c123869b173d252e284894a939b140c29188870d21252e2918bc31a2124de12389368aa326d4126825308fe153c4638b7b139a07d410f822104162b045d08b670a120f5401584e5129607242a88bce939b153c23f8d2f118d270e1238d18936b11fc1238b5316de2dc401e82591a362db2017c02f1a85260e123869a926f13d4693492b848e00dc68c415180a2054404748fb83f614240268bde91d3091c69448c796a62d841298b5a8e5f09ec2f043bd807e0ef439783c0915722ac23fc25b08fd22ae5b9824f174516762ce8d54914f00e43a4489b8bfe221e69981c890ef21dc334c8870cd2092c463488790ee2db45a9825516e121de757887590ea21dc5b9824b174521de12c824d16e121d65b68b8104a62dea439c1211b6121964c5885b82423ffa427c1991af120ee0908e14906f0d540b78864877725ec1dd476b9c6e11ca2e5c1b3008511060d181711b050eb61ab835913d104ee03c8d78826324ac09d40c193be03040ea89db026223ec2e5844113b104c659880c18182118c09888fb075a06a46ea43ad93b61dac42741318262270c453876b1076277c41c83ad13691dae06084630ed623ec41b819113b520de4ef81310edb05a4043476b8262030423881a51b420c9c2ed8b9a86d3032c50d40cd834a0332060c0c106d220ea060c85b11f61dac3b681a501620e04060436986d220dc4ed45cb8226277c2e5886d82d2366a432c1091b49216e1b489db0262277c0b48087109f20ec41bc42313a911060b48131010e20ec2208d9b106d1106220810711550da61b488a7101e23ec7bb85ed06a2213c4ec8cbd094d213e2f685e10ed61db424285d11a1a3fba1b4c76b0eda06dc1b488fb02e2049c36980d701a235fc0c5436993be12a41b448439b7e3f42098c131108623ea1b4c11b13a904c61b481a70ed61db4773803b0261210e4ea884309520e0c0a089de9087046c4ef45cb936a05bc4ef816908f620dc41d80871086172c45348438ed60cd44ef8169010e39d42f78fd309ee16dc21e85ad108602cc0c388e8908738a45924837936a210c41b89c3202e16bc2d88df113b1210e0b7816908f6229c41c89c30b9739d40c18fd30b5e0d442e58da513b2041c2d9818b1a163ce241bc383095205044ea480788da0f8a3f7c4e111351b560be8379068108ee285853f04751b4e0d18cf68cd32db45bd824f16a915be0b4811a82530e042f440d98252036217dc1e9126e15bc17d45f78b623482054cd150a8a02a412245d982463dfa2c3c43d05c50e7e0b887150e2605d21c9cf8109350d960e781d1052d0456092811486bf331c653858719550d761ae8ec51d8630921aecbd117e209345e2435b910e19a45f442b985e62f6211fc2e9117106b65f282ed18d901ee03d80830046060411f41ab835638820aec2191e1d053e0ae814f08e503c60aa8035045203c47e44191837612c2096c03b1305029e43b812d0bb2029c42789cd10e617442e984f70b6e16b40c887ef07260ae4638835f1922219441b82e71f72201a0c8c0a70322213a096c0a7109e04b40c8c1b5014e213c2ec835d06b504b60c88877035a20dc3f785d9014e213c36a86d30bee21cc4328fb9100e069c0964191820e029c42781911dce201a0c8c107035a17646cd8877014e213c0c88842835b06b415cc8770bb2029c4278365100e0e7c15c8842873f029c42785d91f9a366a1adc1e30bb106b6053884f0bee21cc053884f0bb206b4403835b10ee17640b481e286bf0d7c0d3839e908706f443945d9968a210c2ec8807106e3b4443b45d9814e0db442740a790ee029c5a38875168a20dc4e688730602201c1c0886d0bd1029e5a2883716862734439846910ee11ec70f86890d2e3ecc2d78301100e) (ReplayFast.packedGroup 6 0x2a5c22383e303ea08ac1098411153e2a44313868312ba139e1328aa0888f00a42bc84471542139c2758a9f040e10443138683154e16645518503190513ae22f85a1095d0f8e27e83e288230e1412384ea87c729bc0148385048e0f8c20884eb997213ac2718aa507322a7a208c49508ce187c3128d330c0a15b453983ff0092039440a8819082201b22b6c27d04ea2a8c7008a908acf143421d44fd85760e121f1ca6f08ce117c10381f9153e2a4429c851313ce0f8a1c2c38505e62a62274c4390acd136e21f803582aa00d207cc0f914fd0e1655283850b9a2a9a223c45f0b3e12ba1c2c38509d22a621ccc43d0872111a1c2caa5070a2a5c55383991542139c21e84390b6e13c427e8a9f09b62a740188a9f070a2a5c0ec8cb90452084c30f8a6f110e2a4226dca9703ea081c1968a6f02b229fa1c2ca93152e10e454c825509b62a7c10281d9057e019c1c28a9b152e10fc17282f3152a2a941838d4a89b72a6412a8aa7152e10f421c856d152207dc0ec822f057e29bc0338029070a2a6c2ee8aa30de218ac3108cb905e6136c2db8aa48adb2a6412a8a97043207641018a6f1d260c241728a94887710f421d84ef130d0256019846708be0f8404a4567879e0f547348a9c8a670124071806c8a430a3c551451d806610ec21f809d1275146e2748a8f04a62a1a274c25b049e2a82272c45f093510be07283f3085d135628582c91895132e2818029040e0f5c7658cb8896705a44854477885210b451d43f9943228740b4890685730ae4212842110b90ae642b842d147108fe23383f9093506b611f81ad117108fe11f82b8888f13c42db442f861a0f4c3378677085d05f60be833e87670f541d943a586f222ea1cfc02d113904a6018812886cb120c753430d89ca0e9207cc0f911a503660d180d8859708bc531402f89d200ba148c2631e75099e1338656815702ac6b941f186ca07c20e1c5eb0f6106c6244896482db402c7c5416388ee2312062c47d1bf901de03b80c4825313b433981c6817700fc7968ef30e91020e20488708103123c041816280d3335c2388db8803b15dc0944017870215dc06e8b2e801f3d0c00785ef002d003e0408069001e007404381bb010e05a43c0401d801e0204034816d0d8a007420b8780803b12a400e4017801e005c0408069003b046c3bb401786d60204034876d00d202040b48081031a003c0b6801d002e037c36280bb1611020679f800f1e861c42034c00f1e861e22031c1c31e19010e14880fa801f0dac1658069073e010c031800f061a0384040818d088e27140d8444782361efc15781d512c21bd2040c0811c96003a040c2cb01010c3600782cb00d20e7c0218447061a1c9430986d8861b3d446e886be801f0b2c034839f008605b4007830d088f046c3de8f510d9d0c3620c8ed10181003e00782cb00d20e7c03185bb06a60c3439487d502e206a459886ff090604846c28615169d0c360318043073e01a4165830d06a6008433086971b7e3cfc1d383a90e4a122c0ea86e31e52111c71d430d9e7e1c947a886be80430abc1c6400f801e008400e801709a90b2e034816d081210543df4069930a01a20d8c0430362121c3e580630df60e7c24188370e4906c603186d902da007400b85c10ada3dc439281c501be0d5405d8b03061a2c1a034c39f0086018c25980690596334479e87690e761b641548b310bb21c92034c1b1079a01a2259c39f0086018c0b684b30995135679f870c899710243b044c3890e36ba259c5bb08f60e9c00780210752007400b848d0cc2199434b8dad0b923304204851b0f5e1792246c35319b901a61d3800f0752005c245876300d1111e0308446873f018c26187d900860e7c38184b30fa21234660439f89661f4424787d91e8a1dbc1cf83530da1130e0218d5d1ea21b843ee84250f8112ce1d382930e0637e41cf448d8d0a343c6d1839f9e7e1cb20d8cf3f0e4a046c3de40438086018c0ea81b10de63cfc6fc8718836306c41cf81bb098617b425989ab08c6178466d84d50b9d0e7e79f81d5002e05b400e80df001e005c04885330bda0e7c35d86e30dfe02ec7a68b1e873f0e7c24684110db912360328abc873f1cb435f872900ca147458041b1801e00740218e311fe202da021c06302da06c43da87ad00863cfc38c404382d2105c02186ca85f704cc50441b182da103c0d841c186fa170416182fa83631ef43ec811b01033cfc3924069811e0f8a031cf3f00d21b2404087370f4a05b438a80bb00c61bbc20b81d50f39018e241806280d302041cf879d00d21c545a987a480d317b40d887370f4a0e9c00784cb0986005c0e08a491e1a1bbc3c68537012a1e64290806915f50e7e79f87a50eda1c52040c39f0d92020437787a51e7e1c540d98086838312340e084b281030e7c364816d074e02043d0831d0f1a101c3c840818f4a1ce4040875b1e7e159c38a4081873e1b243d286130e2a04e404087150272031c0dd879c8e7315e41cf86c90f4a05b428e878d1ea210543ce439f8e720eac21d849b09521e943c8800f002e046c1cf47398e721e84216879c8ec70e9c1d4877a8e731ce43b1879c8ef7122c3d5476382da17c46b184130f19179e2f38b348e73105c0b642b991720ae40d6471f882e105442f46f785560e1a368c16f171d192e0d2818a82db192c0b68f3f0e3d)) (q (ReplayFast.packedGroup 6 0x22c12a824904620f3c72a83d1186d08c62fa83630086018c0c7808b04920954168851d16720d742bc82310b520afc279805d051a0e8407980bb07c90afe10284e301c20e5c3488d3318262c4c0758adb00520ad2118c04305a214742fa8063031e2ce4045820504920954271835d0aae15e40708e55186e00c42d4818309e60ad41cb8adb0d2203ac6998c131625060e146818281170b4428e85f50086018c0c7823103da00a459c808b09c615e407085a907ae0ad4279828d17750ad602585091dbd08c62fa851d05a22ce4045835d0aae15e407980eb074216a414684f316da138c1278b1712960f3c1e88e5518b1022e16881fb040e13cc04581ed95c6093c56c418f85a207640c781ed18d207ec1038c0f01162baa0f6c2d1040a080c0fb8b010116307a0c7c2d118022f5c10481ff15a22efc045c0f307fe0e82031c2d10bea010c28e8363070615e407081f504620afc2838aed05be063c0878063180e33d40458bcd17ee2f5c5f182b506660d3a045c1ed05ca318c654808b194507b66268c87190a022e27183be80c70d8c2fa8231057e141c57682df03722eec4d9806305a214742bc835d1672155c0f682330b56022c0758e5506523b841a584e3097213f41d1824918b22c5c1e888fa874730bc61b82d707a21d720f6c1cf074638440f687468b570b4459c81f5070615e407082330a0a022c07583291dc20d2c5e88b0d0ac70acc609434b869612e63bf877308361dd20c7c5f50372063a25bc4b705d63ba225bcb3f04922cf21cec24f04aa0bc459d423185a20e7411883ff851a16a21d1c3a907563a04007432987560ffa021c5f505a2010c0dc85870745010e0218d58859b12dc25c856280870b4428e85f50086015661580551dae318a02acc8904962f5a021c5f50706010c2838e78808717d416880430aa6163c166832903b2167c746851d09b2144c7918054865307640e781b900a90b360ca859f0bea3a3415f82cd0a56141c19484d88b3f0ea41d583fd001d0ca63a6875108361d3a021c36305a217d42d38329045e2eec0dc804286bb0d742cf85ab049609645e545ab97aa094c5e0459f86ba3b1412d8c288b0f0894691456d87520eac729800e8a6b15ac29485a88a3b17d40dc851d0ba5148605082448a3b17d41688f468a0f16cc2e84505976e2ee41258bbc89e713cc27ecc0b04923032279c255049e30221ffc3a907fe003a02ac05517090fae4bf83ea89d7122434d8b451b5d13a6759853689cf13d429a44db8aea16fc33f445d8b5617a208ccf0d0f6e0462218c447086210d469a843a886310c4223cb91170e276c17382e9164e194c5cc443b97222d641788b26886b2e445cc82f316b110ce21988190842204a219c42d08462552218c431158632ec0058f4e886301047ef84c11a7910461fd81a0881f05bc1aa86b1071105f61bc817c87ef138c1038cb8875f29341d78a66804f012c0e483d7004e14621dfc0311a710ee60df812b11410e1609980cb03410d0e21f858686830b5c63642e383fe304a08fc43908ce117c79583b900720fa207cc0370446232204ac497087a10fc04a834106860b841838a96812b2a6421e843f05c62a5404a8a8708720ba47528aa4812b10e421f8a97023e025401a8a76812b29fc04a8a73005a0e1454f80f9077e2a440fd8509009a2d5c20843bf823e2a5c0ac874281f32a5c08f8159012a29cc0168385153e2a4c102803301e6104430f8d3318262a4410b8f26812b0e1408f8a9708ce117c02780eb01f229fc0ac8033012a3c2467240f9952e047c17b8aa5009e00b421c80391cce0f3c07c8385153e138c54982050822189c1df8683152231d429043e380723caa1dfc385153e14240fd811f0072189c341861f1a6610e45498c3114e60f8c1df83cf0b160e5a1f1c4c50a390e5e27181fb0a12148a1c2c38514ee0e6417b8aa4870b047c21c84db152d047e1fb838514de10c453980e50092119c24a83ff07c62a4c54b83970456047c0148411102a205c312840f12650e161c283e305762a4a218ca6f07c62a4c13a8a9103f200a421843f794de07e454883e3152611a4139439794de2a7c2748a9f14de00a410384110c4e1a0c27183e315260e141cb8aa30a06148c2bd84e6872f2a7c1fb80e114de00a410384110c4a18141f18a93023e2a5c24b846b086629cc024806f14fe04e41cb81c504f60682219c3e315262a7c5378029040e10c6208861f1a6615b21fbca6f0052081c20886250c0a0f8c54983f709d229ba1fbc06d0092012c539827515210fb62c0852287c729bc0148385048e080c20886210c7e03a41f18aa30b0a0ac21f1ca6f0052080c20886270d06189430283e3153e138c2c583d70a4614cc2848a73051e2a421f1ca6f01d200a410184110c4a181421c850d07c610ec0e7800d1522012c03683cf07a62afc54e43e394de00a410184110c4a19c421c846708be2a841868a9d09e600fc7b183be823f0f8c5378a930052080c20886270d06189433c8605095229b421a843908be12bc08f8a9f07da0f3c1e98d0515390fb654b80e90052080c20886210c7e18943028385048e14cc0368a7300962a4410c8513051e34fc5518aa10afa0ac208fc0e9040600a4271858b07ae14cc2918525086201b403884330a06141c282848307da047c22e867507ed0f8e5378029070a) (ReplayFast.packedGroup 6 0x318c1018029194627c429989c10bfe181c02a8d330d060b8c63a8c1d050632c2023caf918c62fdc1018029157203a40238ca90b160f5c27182b5183a073c1e083e5074e00fc79684f901760f141e381750cb2141c26c43c19952318c57c80e907ae18fc42b85a9031f10242b88858808f318c5fb84ef031e011c123805515a603244f68545007615742e885291c2216b44fc4047879e13bc074820303b210cc29686451c8602d40238ca3074e0f042838cd90d9a108436d4047957204a44e08421008e012436d86dd02ea0fec58e464581d207642778cb10b3e161436d83a3105507661e78203005215e42c78531196207641308c3f0e660ac40028c10831f318c0748bf70c7e26d4312858f1946215c658840910c22164322824700aa03240508fd70076063c43688008c8b13b410187411382208c30f800504c218cc3224313862611ca31fc63f08ef108c23b464f932a10244ce4083810621a2323c0e3056115ee2bd8c548c8b31fc61f463f8c7e10847d242c38586204231fc869084e215a315c4f91ca918961eb83d3195226d465145f7963a03b45d445f581e62ea22e4c5c9110517c61c1838a87d70a0402a409981321a7c04c8b150be10d3e1a783eb145e0ab44a2434f90f20d3c42845f19572393a0d3c0331f91026604c8e0b034d16fe12382d2834f02640d381a9175115a62b48a41083a29520d3c1a70b7e17c404c41a7834e02622f8c1a51751179620e8866834f069c06e86d3142e0e2a2f1c171002d16fe2df8a5f10f2103453245bf80e616fa0d3c1a7175106d60a08a6a813306d41b580988b931de446540998b92353c04c45c98b9202622ebc8b5023622b22e4c7b7071502662eb85c902de02642f183551bea274c08d89dc8bc7288c08d8a308baf1c8c39281ae8b9f046c43343ff82de0ffa0dac1b506d6171a2e5c7f502361faa2e4c9fd0236283a2e3cd9107170c9c64841038206126a0dac7b7036a2ae42e985d109ee0e2c2ae856f8cb206145d4438b8ba6174427b85c7175206cc1c5856f0f761ef452f85bf0aee0e8a1c5c5d30ba213dc5188a6b0fae1f6443d83a3175a0abc1c545c78ba615542e884f70e4a1c8c1d18db50bc60df448087230ba6174427b88f906c616b46ca45bf90ce106452a45ab86fa03022d1c11b14d515fe07b8ba888ff11fc5d1456383fa2efa2a8c5b50f4d14de2e68c790afe31da0c9c19319fa1bda28ec5bb0d52171a282ce4b018113f62cf8ef8897b12f4760418f81ba063a217c02b085d0ece27083b289e7160466f43f780520fda1c2c37b07090c36015830c80f70cf403d44d584022732264c1391a9912e604d855088b3138c47d4457821217da202c383064e2e421f4cd4507d10eae1fa84d487533eb417e42d187520eac16843ff86aa23721f5c2af0c8d0efe247864e80e3149434a8070877324bc753419f89f20f9200ec381003a3b9400783ea803b0e0400e80dd08e2067a1d1c5e10aaa36d21d0c1df04d10e2e13d8c6286c715dc0078d92869f0abc1558816828b0b5c66781450c8a116422b89de86970d5c1c543339c263a9a194c499067d0b46202800e857f0b4448c82bf06d628820dac1b517510b46168836d14410b4615f891905a20c7e5a880a685a30afc48c8171002e294c168841714b10b4615f880f12310afe18f8a5905a2233c15f8a5c85a30c7c52c82d102d22972168c34b014e0b444e88a5d065227ec1b981e286530b444e8832914b63a1c199434b8706172c52e432994ba0ca44c289d0863f297418f8a5b065217c404c89d0863f29740ea831f119d0cce6ba8950863f0e0c5a9831e86530b44053830114b20c8e1c18b5285a3038419188cf14ba0b4418f8a5a8647075452c830114b90b4615f8a5920160b4218fc0a7057e2964157896102da27ea15fc1390706031c15f808713f60b7e1bb81e285a304744fd8da30c3636fc2f582bf14b2357451b8d8f1456118c6d480a6857f04e41c180c71072021c05342b38392142426f8bce851b02ac36b41df807a077a0dccaf917ee081c654418f86ea15c477b4043857e17d402182b3031e249c19181b90aae14dc2ac8657051a301a15fc0430566063c49383230372155c29b84c9063e2bb416f428d8aae0a320dfc9e50525063e159804305a217d40df83a11e5e17d41688043124e0acc2ac83230cae01540c742b3808617d449385d7064634b416885f50566168c02181bf0742249c143832306ba3ae40c742b38bea175c0218927064606e47468537051b21bc76041b9808606fc044848f07723cf42fa80b315da02c44eb80630116131426b81b90cfa044c118c5b7180d06e602185f5037e0ee40598aed0162018c247808913ae3d8c0c1c11313f1022e0588089091e386c19a8f9e808702cc2fa8043007a018e7db8dc30bad010e021808b03720b445aa40438116010c168851d0bea018c0c78b39070615e40708231030603cc07583a10b522c2c146850503fe158a0c1c23105a214742fa804300c6063c59c808b070615e40708ac50566010c168851d0bea018c0c7808b03061412118c2d10a3a17d40218063031e2ce404583830af20384125823115920acc28282d10bea060e0c185a88567082415981c884630b4459c83830af2038407980eb074216a4586828d0a0a3c642b1408b8a3a0b442fa804300c6063c1ae85571672))))) (q (q (q (ReplayFast.packedGroup 6 0x19fe21188ec89d713ac592467d834a05c4220818b0dce1b94087884e8cf311d47444565980e15944fc4195832a19e41b580670cfe25d41a9867d12d519e61b580670cfe25d41a38679112a19f44b5838910b6269a33ccb310cf223c2342cdf1063d19fe33c88f10cfa190e0bb8375067e190c00b88c08cfb19e447889910cf223c40b889a50c2620a400b8419133519e64d3811b1325124e2498491066d185e1db8d451a8106660cc8746863f0c7c0ca899e80d306a41bc8068816f027c01d80b6863f185c477831f08460afa30bc9a30cf2185c033876d06ae0d54053896912e60bf42bb8417133119e633c861786c2185a33cc0670eda029c33c897302de337430e86b08cf337ec21689a08c2f25cc1b38e7512d216bc72d86171451093612c824d186519de1a38c908b8719d409584890872170c4bd467589123bba339c253161518fe31f825504b62e0231fcb5504b22d822f2c2b90c7e21742f2887888ef26c42e842b988ee0ae4526841f14bd19c605a8faa8bef17dc6c1466f835a369c1ad407d80fa3eea319c7310535187624f849d057d181e08d88408b9f173c40445f782260edc3af817485bb369c76782dc8ad3108c2b4457b8b162e822b1c5f70af6280c2b145f78af62b440fb8ad68af72bac5018bd6827b11f408e813d0d6515a6216891c802316dc00844dd8bd62ea2268c42d0c0d01a603486330da9028e2c080a2800307ec00041e58492079225bc2470c39101e26884068573038415c443f81e617da1e0c43f0ad1033610480cc873b13742bd42d1841e0f020d3c0eb034d06e611481b8828b0d1c0a241f185a207c215ac39d096d080610082b481173cf404540278402009a336c34713a9193e06e800f12fd145628a85a88c9b0d4c1c442fb86fe0bea228c4510181175e2eb8880872f2f0c1cb46459aea20c2319c2891d5118961ab8df48c43045c00e434586ee0d120b1c163014d187e084874a87ff04741ff4369832211941b445cb8b961f7a303c421109918062118810862702bc0ba81891de10c4618883128bff020c43c445384c21352228ca3308a62422203c451149a297c2038a648ad305cc24d410182020b72268c4d10ad11356050864c858713541618c0c8747156c1d145f782b23a12164c2c917a22b8c1038c5a889b0fac2268ae28be303dc5d1405180a21ada2c9c2cb02a23aca2bfc0f31745135616184d517a10ae621582b88adf0624307456d97e6094461e455d8aba327c1eb8af28abb0f441e98af48a9f107c211894c8a5b14b4652454795922bdc1288ada8a67118c40345078a0e306a296cbef04a230e2292cb0d04a22c4a1d5c1f90755141e5de8251181514060c2854707d913560fc8ae2889b039458b43fb82b6053423943f99c6e33da0d0ce3703410fb67c08fce805f19bc01743eb81d2039c55d43c1806e3c9a06fc0df1a76015c06f43b38fee205c0b4881a874f2adc559844314f508ee319823a8737095c65242c985922b241048bee859308141018af48587140410181f715a90a360ac8ba2819b0f54066421b879e0f4c4da8ca083b302ac7e741cb8a160b2470041b9806603d40a8412989da00c40fc804b07a6250461340bf8092039405f40a387ae135204cc21103bd010e04c85d31572028c1328043006603d472640a39d5e010c2fa804318c600cc09480c9016e015404e80a313d22c740738825081238f4413412980862fdc631824704c202bc61f81291952162c10281b90a8207641e781cb19460e9c79684f903ca30740e780530a2a378405c41e5840a00062718509072e1a443498d330c4207940008cb88397072c63141d9840a162c4538ca307a2072a0dccca909c6318c1028cb10b5218fc1e78c750d221a4c319862118fe000c65c412984c230fc12382c7194606e4658858f025207d40eb41298c7e0f3c1638ca3025210840e541b980662ae42c281b9079e0f6c1ef81cb03ea07dc6488c1d150a054423941cb839604a431084231bfd06e601981b903ea07dc0498053183906e60e5861f1a6618cc11d8d51183a2c7410d87308087010c13281b904ce0a4427d81f5041632a42a78cb10b0215fc6588c1d007a0e6c05b8c3f013a14fc1d58b1c8373010c1328af917ee00a40ec8ca903720f5c271828d01c203bc58e804900da1804303866d0d060b0c65184f90a9e32c428183ec85870f5c1d98ccd0a46149428185b1196232cc27b854e851b2fdc0ec8ca909c606e457c804304ca2ae41468e5907c90a361eb84a90c7e18ac15c8593194632c428185230d2619b43f78423058507660218265157215bc2ce40439d5e010a066c02b09c2011e299869518e9010e6318af915722fdc0148203008e038405880ad008632a42c583d709c60ad460e81cf019a0f941d38f2d09f202ec23783c5078e35140ba8f7b0172196408285ad09b103360218ca9008e038457c8bf700520f5c631820309c6162c15a8c1d0c56328c1e083fb07d62c72021c047016602b40708bf718c62be42778043019a01540e885451fae15740bb85290ada113414640cd89de07642ae8e430a8632c473785850c9d010e2778047016602b45fb8af909522ae44da862519460fec02a81d10a8a3f5c2ae81770b1e15b4021849b015603340678cf303e206cc2f883f887f718940708c630406270402485f687832fdc2718af90092) (q (ReplayFast.packedGroup 6 0x16c41b6870d05ae31ea1b6c347081e38242bb84150e390d8608c87db0c321e1c1a383610f9e12741b6840f0e550d861b0872b06db10b45a886de86c318643c381cd03a637e421687010dbe06cc0898b24868b0d3476d806285770d743ab4119868a046430c877f05761d9c1be835d0e4617040e781d3063604ac6fc86f886bb17040e781d306fe04cc18d42bb868a1f5c1b586190efe046415d81d305fe0b5c63687bb064e046c5988722868b22bc2f684d7098a39242db431f839a074c308411986d61e6c1b587a3023218643b88ed11c961d6208cc36b003e00343898241035217b408c4319964a044c2db42b7856e018a15dc3470c321dfa134c4e50961090e134835d00c502be0578062803b06a400e824183523b320f1c0b300c5003e00785770b3d070615d80628357096c5eb4195962a018a0bdcb87026b2e441748b98823b11ec033c3530c9a0b5c32e86650caa36b42498e1e80c7065408e81c100c6019c3f083610d16078c43f40678382018c03381771b060c7c0ca8d9b020e33043438527088a0704031806706c218646cd810b1e8605dc6c1831f032a041c35085af02f635e4333832f1bf6265c74e841b0ac204d40d5417b8b6220b2033c195034606cc0bd87f880c7070408e819500c61f841b687f900ce05ee0b4882c80cf0704031881f023a1f841b687f902de0654033881d06b22e3c12140678382018c08e87e106da1fe440f819506ce20b4033847b06aa05ec2518cdc82f7070408e80630fc2116c120810b02f5090622d818b02e605ee0e08063023a1f844168195068a32ec6ec868480c706541208319063e3304343852702f606cc0ca83670bde02c416e80630ac905ee0bd8241032a1db44bc819500ce0c6418f849d076b0d1c20743198366044c6f88d830b66342c18c424182f604740ca888d11321db41b38ed11115078e3b6889882f7047412081e302f60db438341e39e7e1c220bdc1e302f6192a0f1c195023a0ed418f8cc10d0e149c0f18107088a23d20f1c19503c623b420d88ea876b19f4383833484832d4443f41e38366123c0448fa6835706544b7898d03561db447541c183c60db4120811d0382123444b41c180ce37ec4c885eb064e0704648436d832a068c2208dc51b8e388418f81070cce0b7474c86a084830db40f1c24103c623542e08195082e3664246899c8483078c0ca82411bf610b44d442418482078c0ca816901c20b7a120c24111c90dc61a9802083c706540f1867e8483065447a87090e0e16ec6ec831f1e0211520f1c1e3048206541b88423132d0dc60ca816905ba0d160ca8319020e044c6f2831e86332c947578d290ba9090e18f82dd022613aa120c1e3048212344c2897684830654216836700ce26144d490170b5e16c434241e3823a065443f8899111a05a4768888b06ce019c0e0842d175217ac44b41c1868e22320a1c3b71bbd04760a183670482050c09c811d01c2078a08ec1c1105a050c1208371038223d4056824102ee3d2c0ca811d02860bf41b98fcb051234ac16c832f068a3eb4141846b08ce10e418f82430bf907061208143027206542fc868f0eda0dc438387090b820dcc17e8fcb03820cb414188a5063107060ca85f90d1e1db4120814306e60bf47e586130a9214ec18f81c107691a3e2fc8241028604e40f1c195095224e41b981c503c517e61b381428483050c120836700cd090634882410bf237e40a186950d52403434746a982860654660842d08460c7c4ca89910e0e3c0234ac00f142e1c22348c2410bf20e941a383890cca36b40ca847d1c3e127c0a186910c2623b2348c19508fa387c24f8824874b047459942418706065412083a50d22207a1d2c241023a17e40ca847d0946050c07083a5071917e60a1819506a217e41aa85c10d2a207c2f48577082e25c234ac5f906aa0e0c0ca86918eda25e22fcc351028617e46d98143130a050c2e0819511ea17a42b98691076b23cc3848707028606542138551076a23aa2fcc1950bf21fe422a8985028517e60a189910bf2050c0ca8a17104e105441545f9828626440a18195091a285c20b899c891b10b40ca42418482239a1d2c81f0fca0abc0e089768483050c309881f032a2644358414386d6019c3548241074a050c1ab835311cd050e1b586950d5209041d28067032a050c38387090ff206bc22ac42d11e5050e090819508fa17e42518143071a03a4599881e874b1a540ca84a906d604e412081c505bd09060b8838108aa1b54120848d074a36e4504846b1f5912360b8801708d2230222ac45506d6019c35486951c1612340ca881f0d6310b44bb445586d61aa434a819508fa04e433086651b7e36b47538cc1020e0c7c21c8e5908aa34a419389b10c211aa635489630c861a540ca86a912c60dac0bb8139095207146cd803b13791aa61b580670d5237e447246a99c161a5440e8195085a030234dc18b003b00ec00e469586d61a5434d89630d522d4447246a99bf2019a34dc69506d6065434588e50eda25b234ac19508fa21cc34a434583a607441a287448c9705c432546958242065423e831f0d2a05c40d2818b020e04fc6df86891c3e127c79f874f03311a5634a831f032a11f4383870911da127c70f86890d2e3c0447a8f291076121c5a14695863e06541b5876d0ea61d544cb8f01084226a2348c53b063d) (ReplayFast.packedGroup 6 0x91c7eb4483848e224221dc2470b3910de1238e42875f091c72c43979fe2018a1c4c2471e750e161238d3686ff091c693407b80f6018a1bac2471fb9032612380c88667091c7e24303848e3dca16ac2471e350b4e1238d228567091c32b4265848e3afa131c2471cfd09861238d1684bf091c68a425d8aaa018a0f0c24703c1091612f806283d3098c03141dd84ca018a0edc26100c502d605a80628393097403141bd848e076a0dac24703b905f612382448243156c03140c3818613f2059ca5f01660e0c0da40d1888e093464640b3816628bc0688347141903460688194816712440688063145e248c05983f911b204841a8817d0182170472881331abe06f45048a67056616bc2e681c90cc20e3c14f834f051207a41218d1d06350ace3e9892302420d440be80c1026606f472881710baa297c2088567023e117c2338ab307c20eba0e4cdbf0d2e187c5354121924605c409080c11ca20dfc0998ab108210486491812114ce28bc1fc88d908f20424199412181a2018c0598879145e110446c8a6b071219846df81bd0182048441d8a2b090e29320dec171087239441bf8133082105f60688063145e0d4c58a8a0c8287193c1c540d7966e018a068c0d10922248a068c17d145e1f4c0b88133140a0e141bd8a0911b221e406880d7054a06f450683491f06198434b8143020e0bbc5338479126210dc535414382fa28140b88385142e29941bd8133141221e451782a511b2091c0de8a0d0692104c526814314ce042459f85c104fa17a20dec93902fb28bc1a68a2f0922248c0de8a0d06ea38cc46c8ed910f20a94060817d05aa29ac090838f0cc236fc51586970cba18542dd84830a3a3ca46fb862905660c0a0dec49112461f4c0de80cb034a1a3421d41bd818228bc1a4849311b20d4c2488923048e21e415281bd0702322c62b82d3045608a4109821d19362bc460b8beb072e0722249c3f90923168c52f448d893619641f843f996620754393892307f2202c48e841b0116244a1fcc1d50ad2248a125cdf105260fe44f24249812a1234125824915191236554824f1511115628984e6888f314c6118253189d08ee699823a888b18fc5d18b5b04ae2dea007c00f1df910ee007884e8333003c0cc43f9801e17da1e4c00f0ce10e8e0078ff881ab003c06a4313801e0c4a1cdc00f0ed50e2e00783f88343003c0d0436d801e15421b0c00f07450d760078bac868b003c78040c3801e030a09dc00f027502e600780b880f7003c03d4115801e045219bc00f0e790cc600788bc863f003c6bc4319801e0f220d7c00f035d0c5e00788a48387003c0e1412d801e04b2177c00f1ef504be007812e85db003c77542bd801e1d1a15dc00f0a5d08f60078d7e8463003c6da4175801e05d20f7c00f09b1008e00780228363003c6e44183888e10d474f843a8303092c61a416582ca2ff41278c4482cb096c1298bc8823b04745f7839b18b5047608e825504b6319a08ecbfd04b22f4a08cc24b1589040e11e806280af003c23580570302340401140738686040a00fc073003e0464206841714bd04662ff807380e6046420a841910cd04660398863010710b452a401f94ca020c2118a568037006c1b587a300360dac00f8119039a186408e81650e260d74193866e82cb07340e980c71d39047600d836b0c321dc408c811d06ba1c4c3b686c708461e3a08ec5af06d6006c00f86ed023211ec0e881d30eb20c9c7d982d7185a1a8c30a8eab066231b200fcb3106d6006c389811902d2047400f8df10b621e5a08ec4d7039a13140e98318803f07340e981691be21e5c0c186a08037059408c801b023a018c1a6801f0c321e1c387816909b9007e08e8063069a007c09c801b06d617ac4c8838a82cb007c1a3813900360dac2f589850715047600d81d1039a156408e401f82ca135c0e684c503a6007c3958701034611040f7401f8c32059400d801f1c161c3a00fc01b0bd60dac0e981b11322007c37483271e25007e00d81b10bd6007a0d8c11908f6059400d85eb068a046403389850e15059608c8165036207340e986190dd61e1c0898169164906c60b2811909ae073426281d30b6e18643be87870b6237940b4818385de2e320b2c16506aa0d1c380801b039a074c2f58183023236343e741658232405c0b78347081e12441aa865f0cba195419b82ed003607340b485eb16c9047615e8242803f135c0e684c503a61104118401b82320d8415d836d00360d1c00f872706ba0474060401f9bf2405c7d186fc80370db415d836102320dac0b2801b003e1db46fc842d0d71007e210871a80370d8415d836d02ca0d1c0e781d31be216bc80b801b0b8204ac18b882106420d443568704803704641b0836d0b5e405c1a3847b003e003400d801500ce1c320b2c34706d60d740d881a302c906c61b58327063e06245c84165824e044c0b281b086db04641b0836b088a18641b6870f085a2d44361436d8eda10b436142bb86c20db426b84c50b6e046430c877d08aa1c3c4c082ba88ab07340e981691d39111630c878286db135c26285b702320d840e9836d0f9a0d1c24e85b1081e1c9c1ae80c106a60b5c1c08c8086db046430e834709ae13142db811908f610b41b6835d08aa1114033876488ab0d441a98ed90d8111166c6811886db0d1c207801f001a006c0e980150e42))) (q (ReplayFast.packedGroup 6 0xcee01e81e110ee02841818eaf11d20ccc26089c3039a096403b802305d20bd45c58b2b05b30b6449a4333974e2ecc12c8b82866309841f2432989e2074c19f432180761cd212fc25f08890bbe212842301650bb6019809d0ae10a5e07a84d0850b118c73841c1815e0bbc0e042739fb629f454082551505098e2d985b503dd037e04e80de849b3174652858319550606223824d0302323211ac4f11a1102a624b833b015108ce17a82f717e107ae310801b07020bb208bc1b3022d06de23e806682f308a4268415780960f54015889b00d9054e21c892c82970adc1738d568283168411585be825f084422a40638b421aba02dc1790342016c1cd4041853e018c12180a104be061402083a906ee3b4c6cc846d0b7a3b1c131410d86d60502085c185067e097a031c32909c901063e48332806b00d4020821d056e018c1938d911c121734138856e80c700d4020821d0036054c19081131d3e0e5403181b704da34ac252406389ee17341ae82310e5d010601a832d064a052c2e08e0906fa09cc138838301fe0c1a01ac0350ca60cb4192814b02a63644704837d0b9a090c14183831a6a11140ca403580360d9c2e68035048613fc2b3820d0082061c086809f00c6126c1ca88351f5a0fc408580d4806b07ac01a82850512382422e8327022616dc75284f1091900d600d836703d617ac01a84f1073208bc01d80a100c60c9c0a58157047a3d4c7f3406386fa0cc409785ad070500d600d81eb046a0c9c1b6837d1d7a018c119803b006a04bc07f838280c70df400d82651a3a018c1c1423583d60554739823283d7006c10c82170b0207ac11a80a10479043600d836d064e04342da85b306c610e47398e1d052a0a5c01185db111d0d9e00d8d91064e174c08981af09ee16dc21e844f015e061c1b3444f89ee113a2c3c5b50b66170c0f74581841a194a268c2e70b7d113e1ca8a470ba50de60e681d1048506de30782b6833b2154418819d01fa37ec2f5883f1da2113c3ff419d906207540db8396822f067442a4007800e045c0e041b78bda22bc2a785af09ee06dc08382410ffe0de43518cca86f31b1c6878e5d066e20fa0dbc8af0b5e19220cec1a3036e1ffc0b4885081fb214c268885080af015c07e8cd680af0de466b8057033907060c58eef02e905f60be81c08a9f17b42e944fd8a9e156420d8816811f3b8c04740d581aa13f22b9c3771f9515b601e84d4860f32ec1838fca87db19641f64559929a18044a445478a8e156412d824f15c105962b6816485cf006c0d742e58ae60b9453c82f115150b9617382e514e915262a48541048515ce5568a8d05d629ea1cbc36b0fce0e5c2f580870fea17b43f885810fbe0c043f186a70ae516061cb85eb010e17b43f881710b010e5e1b587e7072e0d342e34581802e15ce20a87ec872f0e5c2b98f0b0fe115ce254880f0b9515c602780228ad337940534567887210f475242bb857610e4022454d84220b4a24ac49505520ab4516449592860abc4af42bb9d5e00f40e68495087a119c22f856707ce26fc27a82bb06fe09142b9854c8acf119c22f86a507c106b61ad80ff035915961f28f2d01760f1c15e41ed959a093c56f411983da095408c8ac68ac31964523455b95fe2bd41298ade89bb160426e452d886602cc4a98425102d120e402841510110146028808e870b120c1c28ac280bf1184232805e8a4b2c44292825b0a5915665628253159d14b63398b1082cb311c655824f180504b6096824080330594296400b8032002c39a45558506090a2a8c0ab1dea090a065c01b015a02c4065838a887f062c01d80c886df1514523413182620e32100c5810401031e01580c6833306940cc433d842e10fa03fc36f067a0cfc4be82db03dd01d60d9807f00ea05d40d8818a83a7074c2d681ee862702d4189452f845e164a257c4af08be39247a080ab02ee19ec2e845218be6179a28ec01b025907b60f68ac68a370b6419344e189c22b9228ac5130a2914661e883d715ba093c56544eb86522a24272ca8f04b22a32194c32904aa096c5554329956a095c55440958a36025455a82511519097e12f8fce814b15c405285f31d1d08d6808832704690c660728b188207040c18c8329158d0c6612b82591591040e5748acf04aa2bda052c26f09d6040c14280a503a20c64272432984b62b8a18cc5450922166c27781771c920c641948d090ba113ae2f98e8a89cf09545fc44e184aa2b2a081c10304de15c46a984e089cb15c413784e18be6169a182c4fb06091376015820089b3012c28c86f089af088c4954067868e019a246c325064e0554119414997ba052435b434186820a621c1c5c106350d9e1b085770919053e0a781c4858b02cc1628a2486830c2c14b430589ea1692100c4e107a2140c39f40c789c20f541004087810e221440780b3010e22140b88b51002e1fcc20b88d6810f021c1b588be810f021c06086fd0706031c05985ed115e174c27b8327066e22cc23b8247868e0d02063c0870182236c768830511660d340ca408786ce031c46d8e091c9615dc05988d7082e021c3f940c791b6031c72580b280b7016c0114141944a050451940b7848e02da1e4c2470a41018e1e4806287470e8c03144d5848e377a189c31300c5131612384d486c30d8403143a18742018a249c2470b0d02a612380a88923) (q (ReplayFast.packedGroup 6 0x32841e7802e806f000401b8af703ea011c01c8c5d00c702dc0f4403983ea08240ef8ca4806f00040fa803918ba02740e682ed006e012c6524037808e07d401b8fc9024a013c049848f156a07fc6468c1b051605640f98ee506220f0c5a0404b83be000201cc36b052e07a2016c1591919009e01f84d48003009c5f8855f008e012c57b804f191a018c000836b01e208a40358179169a32941af802d09c6140c6de86270d06148c1e783d1012600e46504001804e012c57b8c8d00de0524013804b15ee323462e858501162fc46528033013a011c1468ce5079e1cd4000408b845e01be14681a680c72fc40318c5d048607dc045406383ea2fc40358ca503f6018a035c0f1169a011c55a80330a5e32bc2d08d57046632b2031c2751835012e5f8806b00c6012c64640638abe32941af84e30995012e0318c5d004e2fc413a8c1b009609bc61d404b83f20dac014804b02723fb2035c06318ba02440238c8d045602da025ce010c5e181429f804b00de01ac209842b039502460318c5d17e2011c65284e306d6134405180fa80c701840138bf10abe011c14f80e90b0a080c12180630b4a3c1440c4063804e0a7c121808b17e2080c07480290419009e5f88b1b004e3174121806315ee00a410183f50b0a024432386410c7a188c34082cd0e81024662e8b1b01c632340488c1b09b20f5c10d8ca4812331742c28b1b07ea038c2af8047156a024420184010796126421f827f02160ebc1848ca102ba0334652409190e23c8440a406380c6009c1218c5d06f22c6c5f8855f0b4a039c2bc80a1008e1314163809100a60e4460d4091994200cc023802302ea0244149823d014e2d347b78443046a32b2048c033012214c425540638066009c62e8b1b0abe011c07383f50b0a21c467384030bca0f2c0ea8090804f0b9c0138af7037e072461d8b1b1aa218ec32d84f3194a08b40198047156a32bc03185131d2608541ed83df0622355c5f340638abe011c55a829d191a06e41658063061e388a0dfc02715ee0dac09dc04702f23232013c061004d02fe1fa80be804f2c6c1b58af701ca009c58d40fb9836084c64640278092011c01384d1039230ec1fa8638804f2e8c0c48b4d191a08ac1098ca5004e306a05bc36b09a1011e2f880fb195631742c2813b008e02dc0df813b008e2fc42bf8af7005207d407d8cab18ba038460d820d8436136205bc2191919011e0df8bf1027615fc57b802903ea03ec6558c5d016e2c6c65284e307ae011a09dc1bf17e203ec6558c5d016e2c6c173813b194a08141fa895b19ce100c4a7846112aa0f5c20d8af7016603cc258413b81f604ec2bf8af7195602dc58d82e707ea256c673821b129d04ee0df8bf118ba080c09d41bf98ba06fc60d820d03fa07fc57b86a51949083662e80fb19561614106420f85a60912106c0b7163603ec6558c4b0a16317407083b11a6618f42bf820d09263232106caf701c2085a0dfcc5d037e329410682090275083607d81bf049a329405b8b1b18ba32ac1068211041e2bdc0668ca1026e0982107c2e7041e253c13083d11941084607d81bf049a32ac05b8b1b05ce339c09b83f512b5083607d8cab18ba02dc58d80e1048a308461d41bf84220b4c0f140fb81f6306c0df8099194a317407d8c1b037e2e8c0798af704120b9c2c583d7191a08344a7833103c506fe07d8555183503ee5d181e301f614340df82430a920f24143826504d305dc1944265995a08cc12ec189169908fe27881d2837f24dc07dc0b7163631740708ca505c614240ff86311a661a0c31e81bf04862e8c0798af7004e0f5c2c58b4d0a460ac413280fa842f317465281ff018e0ac20dfcba3194a06fc0798af6837f317405b8b1b05c618c434181ff0a120384013858b07ae2d3422c852317e2137c7398cac830f08241018ca505a62fc2022cd25008a0a146a04149842e306a09dc57f15ed04de1068c8c818f32940638983194103ee26f8cac816f03b45d1408b8502306a03fc5ed0ba2153c27b833680e713dc03980758022291a039c07304ca17340e8805480e701cc13285cd00a901ce03985cd0076099427b8545079202840e98e9b06d6061c0c4807f0d3203ec03a832716f22ea412a8b5880e713dc0a984cd0b9a15ac2d485290a1e144429584bd089602dc0df8473031206640a48317026e03ea008c543011601cc757801080e7061c0c48268802301cc04584cf097e04ec0dd8d13002104ee039808b0a82150c11f85531a0e33e40c282e507d901ce2a183c1099e131c25f8d0b00e601fc170405f81de03d402f408b8a8615042a983031cde007c2a9825d0a8615041818e6f097e0dfc19985450cd20b042a9825d0a8615041818e6f097e0dfc19984d3011605cc09d82e88117154c12e85430a820c0c73784bf06fe0ccc269808b13b21962199c545030a007c07b82490cb10c0e26985530a82150c1e080c3818602c42f2423f88020ff411f8461030a12c2061c40701861792174cfe30ac90b662ab85d283c313f42ac88130852254a0abc51b035904d647485d480ef00f44e181f5130624dc4748eaf039a21dc05081e117422e7c5d1807707e6008c0ab84d7158604d407f8b8882af038407d8ac105120a040ab84dd16d1078601e81e110ee02841818eaf11d20ccc26089c3039a0cec03b802305d20bd45bb82d91645) (ReplayFast.packedGroup 6 0x1cc0ea818d0b92033402b836b00e6031c5a9811b10ad03360b68072818f0634063842d00e607542e440c7814600ec15780bd02da031c4fb85d9139d031e01d82af017a25844d6835710c902f672580730d4e02a620a8020814b200438b8335121d028e216807280af00ec6fc89f680770dac01d80570f1602660b8869a80770dac04c8057034a00ec49e80728133382c02bc36b00ae212c01d80730f1606bc49f405786d6241c01d80730eda287201dc36b142600ec48381d5116e132450e403b86d60754120803b03521e2c6e3805713720c9c4f082dd05ae17b463840938902029a048c6d301b23714069823c80e7024c03989f31bf61a2c0bb80908127024c4884073949e0dac04c8911143201cc1b58a1910ba0d1c1b58099122228640b783550c4a272c4c286a701661ad4010409996a205c404c85eb0123005c048802081330dac50c8347065e357c23b8d951395024e44f8a4e80e70dac0c6876d023601cc45440918e3e02cc20c885c804329140488021121a046c51a402186d6024452081d51186285404988590f521484120812d1486041c1a880210cc236fc1b28dd1138d024e0488a41146a291408d8369121902463d48091121a291404988c30132066429d8a3e81331ea442c8099147e0d142168a428133024c461853b1489024e5228091121a11046e28de7147d02461b58a15012227bc1a38a450eda05a442c8ba9085a17ac521409186d637ec5218a450eda10b442c408f824611f4792406b8b3601aa046cae307a63162045c003181a08145de4073837628f42598a3880e32ce41eb81190ab901be0cb829480d7328c1e98af880c70dac0e2843080ab02bc0d480dd016a0e2a025cedd0739010601280550082012c5fb40418082301202acc63008231aa027c26710e9013647480da8097095c0004047848613ac12f404184b206aa01cc3f9075a030201bc0371886093c5fd403784b6094c5e3402f974e2ca417b8b5a805b0c2c18a8610804b015434f8d52800b00e401b80551aa615141b5858f09de00142e880731b3600bc2298563005a14a411f8024805f05dc07681b303e20caa016c1e1014a12ba002c0551aa615142c78039006e00140548339005e0a6c1ad823f097a14d401684391c920e4c2b180cf03c100e601b80551aa615140e8836b007213bc28981ef004a0b6c2d68325005e0d6a01cc055050616a201bceff000a01542a282d903a61742017c0730ba100b62b585350a2a18ca012c2b3000b301c03989f880073c6462d81f717dd00062a7836b1746000462e80050baa23a40204001800a32bc00180011956011c268827b193a09c4012818d038a00b43228d751f963d9a016c35906ae15cc41f4025800232ac023827d163609c461d8277183613440fa80030972142465281411919001600180011956011c016818d000a317413d827d04ee09c464e8b1b183630ec026809b017a182c30485fb0c6a112411c84bb03ce0bfc1a9819c800b00b40d1802503ea32bc0028001195600bc652862d006e2bdc0fe8203183604bc5f84037995a000c0238097058e328426180a708860972017c047040a08240ff802e800b000465580470b32165462e8ca5041207fc1028005005f2bdc60d82d117e100b60128caf000232ac02381c5005a16642ca8c5d000a3292016c0011956011c0164025808e00046558025005b15dc00f4025808e00940e28caf000600046558595194a00b405a83bb19420f4442b818f10b900b60008cab195e16546528579008e071409c8003079e00b401788170b9e02340388af6805f0f3c09c8003008e1ee40468af700e205a44028409100500b60e283bf076500960578171000232ac55a8fac800b08240168af680070004655800318ba039c58d80e915ee2e8c0278047191a03e4144824280070dac6468ba3000232ac02380250006143411584d102960992001c00515ee011c0128bf11746000465582710006306c652802f001606245a682f7195a0bac63b83071a9500be5a483f6804b087401b4005974604ec15b8c8d02b20cb2001c00104ee32aa000c0470002000c002802f00720092017c00500060004023802f0073082c05b402f807200bc62e4039800a000c000855f0a9a1692017c585000a00bc0008047026e2062002c0030002306c01c8c5d0b0a0014012804b15ee323411280c68097306c00280630001009662e80030002011c0124005807231740018001008e0014012c0e70ada2c6a002c00100060984650803918ba1614017855f008e20642d2830505aa06d457b802507a61362001c02f000207a41228c5d187616140018b1b01ce3082001c00103d200f4017855f008e000c57b80050b4a018c7e481d50a59001600082270095000e00081e918ba091461d8585005e03a439982b100060014320863d0c0608ec0368c1b07ae026465240638446323201cc00100720874646403986d60004023803789a207a2017c001005e07d40238062805f07d40008c5d005e2bdc1048187194a09141d0402f800200f462e81f50abe011c01782d1183607fc652820f011d00be00081f5005e34bc122402f991a057c0fa8047000200f40a88c5d006e157c55a8c3b005e32940ff8c1b00a60d040f9402f991a05545a6815f03ea011c000803d02a23d3c656803716362ad427a82d30a5e35441ee84e90c6e)))) (q (q (ReplayFast.packedGroup 6 0x3dc07a8ac101de2c1402480e100762e84130809307ae183c5ad800104e2081c014804b174902a612b83d317d9022e008843a8007000c0458c18814f1cc424780331a7e3f9408a8eb2814302dc0ee409389f2020603a81e280d3018c034407f96b608145d0407b811201e413385f501ea03ac079806103c6032c1e682a705422d6c33481d1057a3cb45cf803111c612dc043867912bd00c601884ed160a0f3c2c8859b1ec22e945d08c7507ea0804349888911c225644ab84a1073e04f203bcb9f07a22e82035cc5b07a23162033c62b07c601e415e406380d6157201ec07303c500ee1f2855d002d00be2a8849a8043008416f807f00421864031802f0076190c010403b92720082017c5cf01f6045c010861902d200f4247802f00ce16e42dd87fb02560dcc17e817f11aa33c47e5855f10161fdc050851f0556185c01d834d02aa02d403d8fb480cf11ec6ec80a71be216bc6b58802807b005c0b4841b100500be08381130ad1008601e8093072e02a400d80770042036408b80d30102106c00b402181260e5c03b8dc5003602a403f802f068e173c23d80dd014e10e40108293049637c424481690b5e019c40587fb0d5619d479b80db1c4a0f6417c40dd80fe02a4049839700ee371401783470b9e11ec00d803d093a103c401841b002e020403387fb19e20b9c0ab408183161d7c040817480ef006c06e80a900ed0376049839700362cc406e40fd872a0e4a06ec0a9005e0d1c03f8093072e044c05385cf093a103c40184210812202c0e1880481b7024c1cb81a301520eca01ec093072e006c08a80db022204ac080803d1649036e01e8093072e049c095847108de11ac0548147026e0404308403d81260e5c0e6803d0229024e05480930bd6036c2f1801e81b701fc05480930bd603f401785cf01b6202c0b0886881b700bc05480930bd603f406d8df91005036e054807f0842173a054c07f0952203c03186bd02361b32049c139012600bc1a38c910132357c07d8ba88127041403bc1af01f900be03f86c300c6211401783970a76029c01088470d86018c42284211081003e1db8487015e003c0e0406381ba015a017c1d5108a01fc031882f140a1ff40b48d75005d018e06d81d5108a01fc18087fd1b8a110404940358786005a017c4a9003600d405385b10952006c01a80a700c602a4598802e80c7018c5cc403583d600d2031c063198100be01a80a719821a1c03185270baa1e4c0838267005d018e34385270f26041c6968076806b018c00d803480c70574054843508620e140ca403580c600d4329836d0305018e0ae80a902ba062c0bb806282bb006c125415782d224a43fb82ab1015055624183f88283122c00b40dd81ba0df40a040dd86ee075440785ed01ba1ff41be80990ced037603f815506a203720aac4a90c0d03760ea83a5072d01fe03f837d02aa1b7c02b407f80fe0654424883d02aa075406e88af013226c4123407f82aa07541cb80dd05ce21f436f82a700fe21241a483ff003a203203fc1550dbe01fa0aac6df02aa06bc43e415590f61084435415189160f820a7c0f5048500e61b5803882970dac0ab411786d6045a0a4c36b092900d61b5803481fb0dac07e414186d6067209dc36b058904de1b5814e825f0dac228412586d60d3a08cc36b0991042e1b5879e820b0dac36340fb86d6071207cc36b143d03c61b58a2481c70dac51140dd86d6215206dc36b107d03661b5885081a70dac42640cf86d6289a066c36b128d031e1b589ea817b0dac4f140a986d60cb2052c36b1211028e1b588fc81330dac193408f83a60412002c59b000901de0c58b2502e605dc65d402f805e01dc5b182f5164101de17982f1165901ce43b844500ee26ea038c07100d30f9400b4057915e153c2f684f706b900ee1c786610cc61a5c34e85c51c721632010c01b0689005e173808f00ae244c00b8b31010d005e02b808f1226203c01d8057002e030403489f5036e01ca00bc057011e244c0b8819b035201cc00b8021081228ea047c05700d20b9c4fa803b011e075452880871b46186c32880991cb6030204cce4b011f015c1738a51007601cc02b806905ce27d41aa8169068e3b442d58b9c80d337ec02b8a51011e01a4203408f80ae05dc047849b07de026400b891281330dac0348073032a1db40b483211b3501a61b5805720160754034808714a2244c2648a3a811f11a46cc405780ae023c30c877280af023c02b809911fe01fc03980570842242a04cc171013206a403980170151023e051808f101e01ca047c0a3014a00ec04780bd055e2cc40db87e8817b00ec05180a5011e0d4c1a38387085a198443081b7072e1a5c22081628147029402b8801014600ec05280571002023c1a981d51106245442d8370814b0dac197808f017a00ec052807303aa06ec19382dd048d02965a8803b011e015c05281b71105029601d834700ae2d4407080a5036602f4197891508f600ec04783530086064c46f82c105ba0b5c2d8866d18f631242ee8536811f02f402b88f716a2023c03980bd085a20ca047c0bd00ae23dc3ae801c80af02f401d80c700ae20cc04780730646273a047c36b017a031c02b88330eda273a02bc0c70076048c1ab80cd0602015c46588610f660cd45258475094640140f14057807603341ab808f054e0c040ca8056819b) (q (ReplayFast.packedGroup 6 0x339a018c29113060f92013ca470876067a00fc01f069a04ec20a840b01c5007e1a6813b01f21084067400b81c20b9c0058f59003d002e070800b00760384018803d09aa009c13e8279006614cc2f4400b85ce02dc1ba83c3001601d427784f907ca02141768f330e6900f604a80e10a4a039415180330a8d00ee137827119cd00c61e180b70062087c110804508ca35f2018c0b7043e08841f2402f891e005a014c02907ae0f44565825b15f900a6012825b17f22ffc566842f161d009657f83d31969008e1eb83d115fa094c56e400384e2183a000c0030002008c148803a802b13ec00a400180060004138802f0b2e009423f80f7000600041388597004a151c010827d0051009627784368003008c01d8003004a02dc1158aef0006009400080b7045609bc18c8020805713bc03a40018002008c01d84ef0029000601581650002094400180230a8e30dc1f9809304ea04a4283402b97e6008c5f6802b00062b24000830d085e19ac5868d3301de09d405b850703ea3802017c023007500ae0118bed1592000c01d802b178a0f4c0178b0d01de02dc1158be4805f012404d80e5017e008430580f70c0601b40fa804b17ed00b616085388047260c01f802509aa032401080230a8e00a60728524804b000c1608028804713e400ac2e700e9000e00a802309f201d43158f2d090e10e400d8eaf004a166c00185cd00fa027c05c4023802a00b4011808109de00ea011c02d002a018c00b82cf00460c7401d8d3f008100b601d801509de00840168015006203a4554802f16f500c600a8a71158200be0c28560805b008400a859b18c603a457c4015802a00842268001005a13ac081824301d20a245e880b518be0a0429e82c3181a072c2068129075e3162016c983005d005601680151a4a00be49b803a805b1e1402180ad006200b415d803d005e0764068402f9306089401d402d89d615447e78444804700ec18e82d2802b005c081801507ae26d408e401582060004054808c8013075404340038062013c0c281890006166c2778009002a1584277859b0142099c05785cd005e0ef40eb85392012019c67340158b3600c4050802108722aa479681490b9a0e9a004c04f0006166c0c28031014200840048aa90a5a0ae404583df07b60142004c0030b3600c4092843300420ab4154810c8007000c0188009002a00b4050826708a6309461c8bc5040a14b200ac04f031200c40508021048212b40118079089a0a147c6801501bd008e0ea84ab012e0f1c0a8900300b5002600485910006013c01880a104ce008403c8069089a00fc05d84d5023e118423783c3078e076c60a8bc500a601ba004c04f00620624133800902b217341ad401588ce10e479683e0801300cc0048e9a8007013c0c280310142099c01680330006117c256815b034e12ac004809701f600540d085dd19ce00ba001c02d00620284011823700b21cc46db802d0062016404b81d50c56005c05082670046000c035843302490146019865900a2006c15181210461016e2e683bc80b3013c0c2805907c2331423383ec80b300b4027818900f60f8a028c3fb00a100b6027818500620284133802100f200b402d83eb007635f404e811f005d00b6018804f00f202841338aa900b2061403c8021089a35f404e802e804708dc027818900620284133802315522f44016807900b6014c03f8e7c80b701e402cc4871e5a00ea029c04f00f2061432c81cf00a60f1c1f3847309f208c2029c5170062013c03c80a1030a19640e7818903e6014c02c8e2f06f6027401d8285007e3cb427c805b03a63efa02cc02101f63e3460a844c80a7073c0c4816706120ad4189402d80620284027833d189d008e0278237004600c402984ab029a068c0ad8189030a014c25581d500663ec4050826700b20f841e1805d003e30542c8802d0531016602981cf023e0f8c0f986590b0e3efa011c1cf009e06240c28031004201e407483eb007629c404e8059007e02ec79684f90cb2008c23783c5011e3efa03fcf2d00f717347df40798c5600ea027c031014200845bd804f01d22b02027c03101422dec5418021009e019c0738b0480cf166c01980a71f91013e027803100ce01dc00b404f8062019c5cf826716b62e8427180a116f601fc1e7804f038e189c3418c75174a16440188cf90a59013e0508453009d019e5d0803304ce2d6c0508b7b004218ac1f18453079e2dc42bd81e501ce2d9c58281cf04963f22018c02903c60364079804f03a2037422280670052078c06c80f3009e034c0e880dd088a2d6c5bd807f0af6032c0758061173e01dc00b83cd011201e403d82bd0062033206ec1e30162270a027c04f0cd1036601480d303c603640808669048609240c2865900360372080c2610075036601480d303c602c408089c301b104060e8854501ba00ec2b2862a81bb062401d80bb0c563cb41e282631f7d03660f180ad008e111427580dc81a7078c16980d301b2011c22281e305a6036427580ad01bb061407680db86ee3e746cc8fad139103662cd84ef06dd034e3348243049206142cd84ef0ac102d62c4857d18bd024e61b842f1625022e13382c31e220b22025c26716b6081c0fc8ba11e222d9a014c0f701de2c1407a8ac103c60b9c014829116b6022c000847f04e209ac5d28b670a7a15f41d5402983c6) (ReplayFast.packedGroup 5 0x2cc0058903014a009c06081b707f2021a013c91d004602cc70485770812247a011c91d004e24842508022804f1c9c2f68025802a000c2ba83a280470754043800b1206029428288af0b5e04240a2401f8006004200ac00306c2174a008c1e30041003e05983f900360054001810d076a078c0108195001e0044508400f800602cc0ca800f0d4e006620b8a06802b127c30e8a61002305a4125400f87f2030401c8123166628444c08a0a800b0014005c003032900162f580b308fa000c08681e3000a002c594834713fe3e4c481400b8272006c01085e5001e03046d380991ada108c4ff40058bd602cc30e8e1f0d1236fc09f80c508b6249422b89208007000c00580050989000e00880030486002c26b801100060602008c00b000a114c002800b00661cd400180150021002e02682e70006002c03a84ef09f2007a005c00b009a000c27582430032152c7a04019809a000c275800b0baa001400c83af003d006626d837704d1002e02682e70006011c015804d000a000c6a98249054600fc038400580323abc0058019000613bc00280808017006400580f3004618ac796803f0176047c1e1801b090e027c1f48ef50781008e00580f30032000c757801f87ca005c000801f00460f4c57382551599008e2738c64803f0f9400b83d107ae138400040198032007c00580f30006005c09a810307ae047200fc01f0033002c0018937015a03b40c28018803f002c00180f3030a03b405683e51306006627580db008d002e001800b00e50046124809e801702b400c84911b3600440058a4709f213bc757800304e602ac3c2801700ee007c1e88b7d04aa2d7200fcb5f04aa2dfa00cceaf000619a2005ceaf000619a47578003008216442e680b1015a07442488d9b0016004c06a80ab04e5002e6cd831f036206b40a588a31a55000e001800b00320b9c2f24019896a06a417381d50006005c0058021083e10ac0788a61010e2474032816b02da27fa005c00305ce002c1ba80190a8a007c056827102fa09ac1368d9b1a5603fc18f80c300be064200fc0f500020b9c00180170376007c059841b069a03c200fc41d084e0d3407140198032002c0018017003e13bc27c80f50002008c01283d317f2093c620402583da0002011c5190001007e00582e70101006616082b30017000c00b800b003234941c480f5003d006600b814f0002151c1e983d7003226d401b401f8002008c2ad802507a6094c620400b8016175427f82c10379002e001801701ea03bc13880010baa279401482e70059000e005802105ce03d40018011004d000e005802101ea00c400080ef01ee0f34173801f0006))) (q (q (ReplayFast.packedGroup 4 0x6672580048023000c1738001003210b40084019800a031c40780a3023602f200bc01703aa001200bc0050952203c2eb40158bbe176c00a400585ce0012006c2e70001001600289fd0002109400f400986ae0abc1c6885b084a2802002c01f085a00060028381002e001400082fb1ca217040998171051e0c6c1a184108003002400080b3001a001400b85e30031002601180051c66021c0608001036e02ca000c0090002001412081a902e2009409c8e9701fe05ec0028dd1013100060028241020e06a40b880250046003409c801b13b214741a8800100aa03f2012c01b000a06a42428241001a008c0968351020e0004057810f000e050a000c2a5069a0004030813080470434085801d000900360068004802f005c002402181c203ea006cb510041001e0068006802f000c06b400f80060482005c487002d0016002800b0bda000c0ca8d91025d002e0868005803e008c2f6800f010e002c07080fb004e00946cd81070009009e41c82ef14c1009617789fe804717442d7800b00460094013847b0c3a387c34486971f6636440604027803602cc02b83510166075408d8087094e0afa012c023003616bc00580250166015c5348351094e0022012c023000616bc53484bd072a1a842e981070242074c75789f88047006c012400b8046) (ReplayFast.packedGroup 3 0x2407182af0036001c15f800500022a0c00588d108f21834084891b0772371c4e9400b801a109421680e3055e10ac00780350122246c0b7834b1e6e274a003c00d0856344c005800f0022001c0e080130aee0352000c579000100462bc8010801f15e4007400180020bbc216834701c5004600082ef085a1eea007c00105de10640414005832a0012004c1410961001600b8011001e001417380010012007a002c019001e005c00e8005023226ba007c005101e001400b801902721c3c2f68057115e153c00a85e1001e02642bb81530a022e6a00ec787000a008c00e89048047004400c89b705ce000400f8009002d)) (q (ReplayFast.packedGroup 2 0x1c00481a303aa246c07189d302460abc7bf8004801300340008009001e178c0104009801a10ac0a08d5a800f000400381a903aa1a9c0068419084a03e448b88cd055e25840024007801a1a9c0074001801a10b421584250012038c1578007005e234400289610002246c6e38404800f0034212842d0856) (ReplayFast.packedGroup 0 0x1f00060034000842d084a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23142 : (runProg 6 (evenMask 217) (s23142,get4 s23142 0) p23142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h40 h63 h64 h70 h78 h87 h90 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s23142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4775,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z999,(R (R Z5729 u102 102) u124 124),Z999,Z999⟩,⟨(R (R Z2046 u104 104) u111 111),(R Z7482 u64 64),(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,Z3352⟩,⟨⟨Z179,Z4926,Z179,Z179⟩,⟨(R u87 Z1186 87),(R Z6246 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2251 43),Z7710,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3719⟩,⟨⟨(R u65 Z446 65),Z5263,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1383 u28 28),(R Z6877 u64 64),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2558 113),(R Z4110 u124 124)⟩,⟨⟨(R u109 Z664 109),Z5467,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u127 (R u87 Z1618 87) 127),(R Z7339 u16 16),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,(R u40 Z2846 40),Z4536⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1028,(R Z5762 u102 102),Z1028,Z1028⟩,⟨(R u40 Z2063 40),Z7567,(R u40 Z2063 40),(R u40 Z2063 40)⟩,Z3489⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4994 u102 102),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1212,Z6434,Z1212,Z1212⟩,⟨(R u45 Z2334 45),(R Z7778 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3854⟩,⟨⟨(R u43 Z522 43),Z5299,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1447,(R Z7173 u16 16),Z1447,Z1447⟩,Z2648,Z4230⟩,⟨⟨(R Z776 u111 111),Z5495,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1675 u94 94),(R (R Z7365 u16 16) u94 94),(R Z1675 u94 94),(R Z1675 u94 94)⟩,Z2884,Z4576⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4851 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1082 87),Z5797,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2155,Z7613,Z2155,Z2155⟩,Z3547⟩,⟨⟨Z328,(R Z5021 u102 102),Z328,Z328⟩,⟨(R u87 Z1233 87),(R (R Z6770 u16 16) u94 94),(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u113 Z2508 113),Z4002⟩,⟨⟨(R Z589 u28 28),(R Z5374 u102 102),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z1516 u94 94) u125 125),(R Z7238 u28 28),(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,(R u113 Z2708 113),Z4322⟩,⟨⟨Z821,Z5667,Z821,Z821⟩,⟨(R Z1782 u102 102),Z7411,(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u127 (R u107 Z3044 107) 127),(R (R Z4640 u102 102) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4873 u124 124),Z141,Z141⟩,⟨(R u70 Z1131 70),(R (R Z5832 u102 102) u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u107 Z2228 107),(R Z7658 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3616⟩,⟨⟨Z353,Z5201,Z353,Z353⟩,⟨(R Z1304 u90 90),Z6814,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u49 Z2525 49),(R Z4040 u124 124)⟩,⟨⟨Z612,Z5408,Z612,Z612⟩,⟨(R u127 Z1602 127),(R Z7303 u16 16),(R u127 Z1602 127),(R u127 Z1602 127)⟩,(R Z2808 u63 63),(R Z4484 u102 102)⟩,⟨⟨(R Z934 u90 90),Z5708,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1884 u104 104),Z7442,(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127),Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4779,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1008,Z5738,Z1008,Z1008⟩,⟨(R u40 Z2051 40),Z7489,(R u40 Z2051 40),(R u40 Z2051 40)⟩,Z3384⟩,⟨⟨Z185,Z4945,Z185,Z185⟩,⟨(R u87 Z1190 87),Z6302,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2272 107),(R Z7732 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3760⟩,⟨⟨(R u26 Z475 26),Z5273,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1388,(R (R Z7067 u16 16) u64 64),Z1388,Z1388⟩,(R u49 Z2579 49),Z4196⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z5473 u102 102),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z7344 u16 16) u94 94),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R u40 Z2856 40),(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4808,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z5770,Z1032,Z1032⟩,⟨(R u40 Z2067 40),Z7574,(R u40 Z2067 40),(R u40 Z2067 40)⟩,Z3498⟩,⟨⟨(R u65 Z237 65),Z5002,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1218,(R Z6458 u94 94),Z1218,Z1218⟩,⟨Z2435,(R (R Z7790 u64 64) u94 94),Z2435,Z2435⟩,Z3861⟩,⟨⟨(R u107 Z547 107),Z5316,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z7179 u16 16) u94 94),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,Z2660,Z4240⟩,⟨⟨(R u78 Z807 78),(R Z5503 u124 124),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2891 u104 104),Z4594⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4856 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z5803,Z1096,Z1096⟩,⟨Z2178,(R Z7634 u94 94),Z2178,Z2178⟩,Z3569⟩,⟨⟨Z333,Z5025,Z333,Z333⟩,⟨Z1241,(R Z6784 u94 94),Z1241,Z1241⟩,(R u113 Z2512 113),Z4012⟩,⟨⟨Z593,(R Z5382 u102 102),Z593,Z593⟩,⟨Z1521,(R (R Z7248 u28 28) u94 94),Z1521,Z1521⟩,(R u113 Z2720 113),Z4330⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5674,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1827 107),Z7418,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R Z3077 u28 28) u64 64),Z4674⟩⟩,⟨⟨⟨Z161,(R Z4879 u102 102),Z161,Z161⟩,⟨(R Z1143 u94 94),(R Z5857 u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z2233 107),(R Z7681 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3620⟩,⟨⟨(R u40 Z372 40),Z5212,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u26 Z1314 26),Z6825,(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u49 Z2530 49),Z4074⟩,⟨⟨Z616,Z5448,Z616,Z616⟩,⟨(R u87 Z1606 87),(R Z7317 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2819,Z4496⟩,⟨⟨(R u87 Z967 87),Z5713,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1888 u104 104),(R Z7451 u28 28),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z4742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4790,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,(R Z5747 u124 124),Z1019,Z1019⟩,⟨(R u40 Z2055 40),(R Z7512 u28 28),(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z3433⟩,⟨⟨Z189,Z4957,Z189,Z189⟩,⟨(R u87 Z1194 87),Z6350,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 Z2300 45),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3793⟩,⟨⟨(R u78 Z496 78),Z5280,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1394,Z7078,Z1394,Z1394⟩,(R u113 Z2604 113),Z4212⟩,⟨⟨(R Z747 u16 16),(R Z5482 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1656,(R (R (R Z7353 u16 16) u28 28) u94 94),Z1656,Z1656⟩,Z2868,(R Z4560 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4839,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1037,(R Z5780 u124 124),Z1037,Z1037⟩,⟨(R u40 Z2074 40),Z7583,(R u40 Z2074 40),(R u40 Z2074 40)⟩,Z3506⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z5007,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R Z1224 u23 23),(R Z6570 u94 94),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R (R (R Z2483 u104 104) u110 110) u111 111),(R (R Z7795 u64 64) u94 94),(R (R (R Z2483 u104 104) u110 110) u111 111),(R (R (R Z2483 u104 104) u110 110) u111 111)⟩,Z3866⟩,⟨⟨(R u107 Z556 107),Z5320,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1468,(R Z7192 u28 28),Z1468,Z1468⟩,Z2673,Z4256⟩,⟨⟨Z812,Z5657,Z812,Z812⟩,⟨Z1754,(R (R Z7391 u16 16) u64 64),Z1754,Z1754⟩,(R u26 Z2962 26),Z4608⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4863,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,(R Z5811 u124 124),Z1102,Z1102⟩,⟨(R Z2203 u110 110),(R Z7644 u28 28),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3575⟩,⟨⟨(R u87 Z340 87),(R Z5031 u102 102),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1247,(R Z6792 u64 64),Z1247,Z1247⟩,(R u113 Z2516 113),Z4024⟩,⟨⟨Z599,(R Z5391 u102 102),Z599,Z599⟩,⟨Z1572,(R (R Z7264 u64 64) u94 94),Z1572,Z1572⟩,Z2750,Z4350⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5681 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u40 Z1849 40),(R Z7425 u94 94),(R u40 Z1849 40),(R u40 Z1849 40)⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R Z4684 u124 124)⟩⟩,⟨⟨⟨Z166,Z4885,Z166,Z166⟩,⟨(R u87 Z1178 87),(R Z5994 u94 94),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2240 107),(R (R Z7696 u28 28) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3639⟩,⟨⟨Z385,Z5217,Z385,Z385⟩,⟨(R u26 Z1324 26),(R Z6848 u94 94),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u113 Z2550 113),Z4086⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5457,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1610,(R (R Z7323 u16 16) u94 94),Z1610,Z1610⟩,(R u87 Z2823 87),Z4514⟩,⟨⟨(R u87 Z980 87),Z5719,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1939 u102 102),(R Z7457 u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u127 Z3298 127),Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1024,Z5756,Z1024,Z1024⟩,⟨(R u40 Z2059 40),(R Z7534 u94 94),(R u40 Z2059 40),(R u40 Z2059 40)⟩,Z3460⟩,⟨⟨Z193,(R Z4963 u124 124),Z193,Z193⟩,⟨(R u87 Z1198 87),(R Z6414 u94 94),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 Z2326 109),(R Z7764 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3818⟩,⟨⟨(R Z509 u90 90),(R Z5286 u102 102),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1411,(R (R Z7128 u28 28) u94 94),Z1411,Z1411⟩,(R u113 Z2617 113),Z4220⟩,⟨⟨(R Z772 u111 111),Z5488,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1669,(R (R Z7360 u16 16) u28 28),Z1669,Z1669⟩,Z2875,Z4568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4844,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1063 u23 23),(R Z5791 u102 102),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7600 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3524⟩,⟨⟨Z300,(R Z5013 u102 102),Z300,Z300⟩,⟨(R u87 Z1229 87),(R (R Z6598 u64 64) u94 94),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u49 Z2491 49),Z3974⟩,⟨⟨Z565,(R Z5324 u124 124),Z565,Z565⟩,⟨Z1503,Z7204,Z1503,Z1503⟩,(R Z2679 u124 124),Z4288⟩,⟨⟨(R u78 Z817 78),Z5663,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R Z1778 u102 102),Z7399,(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2999,(R Z4628 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4869,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1110,(R Z5823 u102 102),Z1110,Z1110⟩,⟨(R u43 Z2214 43),(R Z7653 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3599⟩,⟨⟨Z344,Z5047,Z344,Z344⟩,⟨Z1292,Z6806,Z1292,Z1292⟩,(R u113 Z2521 113),Z4032⟩,⟨⟨Z608,Z5398,Z608,Z608⟩,⟨Z1584,(R (R Z7297 u16 16) u28 28),Z1584,Z1584⟩,(R u126 Z2775 126),Z4474⟩,⟨⟨(R Z930 u90 90),Z5694,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1867,(R Z7434 u28 28),Z1867,Z1867⟩,(R u127 Z3242 127),(R Z4700 u124 124)⟩⟩,⟨⟨⟨Z174,Z4894,Z174,Z174⟩,⟨(R u87 Z1182 87),Z6190,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2246 43),(R Z7702 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3694⟩,⟨⟨Z396,Z5253,Z396,Z396⟩,⟨(R (R u26 Z1328 26) u28 28),(R (R Z6855 u64 64) u94 94),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,(R u113 Z2554 113),Z4102⟩,⟨⟨(R u109 Z657 109),(R Z5461 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u127 Z1614 127),(R (R Z7333 u16 16) u28 28),(R u127 Z1614 127),(R u127 Z1614 127)⟩,Z2840,Z4526⟩,⟨⟨Z992,(R Z5725 u102 102),Z992,Z992⟩,⟨Z2035,Z7469,Z2035,Z2035⟩,Z3320,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4776 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1001,Z5732,Z1001,Z1001⟩,⟨(R (R Z2047 u104 104) u111 111),Z7483,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,Z3353⟩,⟨⟨Z182,Z4928,Z182,Z182⟩,⟨(R u87 Z1187 87),(R (R Z6258 u16 16) u94 94),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2252 43),(R Z7711 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3756⟩,⟨⟨(R u65 Z449 65),Z5264,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1384 u28 28),(R (R Z7058 u16 16) u28 28),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u49 Z2576 49),(R Z4112 u124 124)⟩,⟨⟨(R u78 Z698 78),Z5468,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1625,(R Z7341 u16 16),Z1625,Z1625⟩,Z2847,Z4538⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4804,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1029,(R Z5763 u102 102),Z1029,Z1029⟩,⟨(R u40 Z2064 40),(R Z7568 u28 28),(R u40 Z2064 40),(R u40 Z2064 40)⟩,Z3491⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4996,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1213,Z6438,Z1213,Z1213⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7781 u64 64) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3858⟩,⟨⟨(R u43 Z531 43),Z5303,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1456,(R Z7176 u16 16),Z1456,Z1456⟩,Z2651,Z4234⟩,⟨⟨(R u78 Z804 78),(R Z5496 u124 124),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1677 u94 94),(R (R Z7366 u16 16) u94 94),(R Z1677 u94 94),(R Z1677 u94 94)⟩,Z2888,(R Z4578 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4853,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1083 87),Z5798,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2175,Z7614,Z2175,Z2175⟩,Z3550⟩,⟨⟨Z330,Z5022,Z330,Z330⟩,⟨(R u87 Z1234 87),(R (R Z6778 u16 16) u64 64),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u113 Z2509 113),Z4006⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5376,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1517 u94 94) u125 125),(R Z7239 u94 94),(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,(R u113 Z2713 113),Z4324⟩,⟨⟨Z823,Z5668,Z823,Z823⟩,⟨(R u107 Z1815 107),Z7412,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u107 Z3045 107),Z4652⟩⟩,⟨⟨⟨Z158,(R Z4876 u102 102),Z158,Z158⟩,⟨(R u70 Z1133 70),Z5838,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u107 Z2229 107),(R (R Z7659 u64 64) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3617⟩,⟨⟨Z359,Z5204,Z359,Z359⟩,⟨(R Z1305 u90 90),(R Z6820 u94 94),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u49 Z2526 49),Z4056⟩,⟨⟨Z613,Z5443,Z613,Z613⟩,⟨(R u87 Z1603 87),(R Z7305 u16 16),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R Z2810 u23 23),Z4488⟩,⟨⟨Z936,(R Z5709 u102 102),Z936,Z936⟩,⟨(R Z1885 u104 104),(R Z7443 u64 64),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127),Z4739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,Z5739,Z1016,Z1016⟩,⟨(R u40 Z2052 40),(R Z7492 u94 94),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3385⟩,⟨⟨Z186,Z4954,Z186,Z186⟩,⟨(R u87 Z1191 87),Z6306,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2273 107),(R (R Z7733 u28 28) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3762⟩,⟨⟨(R u78 Z486 78),(R Z5277 u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1391,Z7069,Z1391,Z1391⟩,(R u49 Z2588 49),Z4206⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z5476,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7349 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u40 Z2859 40),Z4554⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4809,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1033,Z5774,Z1033,Z1033⟩,⟨(R u40 Z2068 40),(R Z7577 u64 64),(R u40 Z2068 40),(R u40 Z2068 40)⟩,Z3500⟩,⟨⟨(R u65 Z239 65),Z5003,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1219,Z6478,Z1219,Z1219⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7791 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3862⟩,⟨⟨(R u107 Z548 107),Z5317,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1464 u124 124),(R Z7184 u16 16),(R Z1464 u124 124),(R Z1464 u124 124)⟩,Z2661,(R Z4242 u124 124)⟩,⟨⟨Z808,Z5653,Z808,Z808⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7372 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2921 113),Z4602⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1097,(R Z5804 u124 124),Z1097,Z1097⟩,⟨Z2197,Z7638,Z2197,Z2197⟩,Z3570⟩,⟨⟨(R u87 Z334 87),(R Z5026 u124 124),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1242,Z6786,Z1242,Z1242⟩,(R u113 Z2513 113),Z4016⟩,⟨⟨Z594,Z5384,Z594,Z594⟩,⟨(R u26 Z1524 26),(R Z7255 u28 28),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u113 Z2726 113),Z4332⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5675,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1828 107),Z7419,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z3078 u28 28) u64 64),Z4676⟩⟩,⟨⟨⟨Z162,(R (R Z4880 u102 102) u124 124),Z162,Z162⟩,⟨(R u87 Z1175 87),(R Z5863 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u107 Z2234 107),(R Z7684 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3632⟩,⟨⟨(R u70 Z380 70),Z5213,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u26 Z1315 26),(R Z6828 u64 64),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u49 Z2531 49),Z4078⟩,⟨⟨Z617,Z5449,Z617,Z617⟩,⟨(R u127 (R u87 Z1607 87) 127),(R (R Z7319 u16 16) u64 64),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,(R u87 Z2820 87),Z4498⟩,⟨⟨(R u87 Z968 87),(R Z5714 u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1889 u104 104),(R Z7453 u94 94),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u127 (R u126 Z3292 126) 127),(R Z4743 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4791 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1020,(R Z5753 u102 102),Z1020,Z1020⟩,⟨(R u40 Z2056 40),(R Z7513 u94 94),(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z3434⟩,⟨⟨Z190,(R Z4958 u102 102),Z190,Z190⟩,⟨(R u87 Z1195 87),Z6402,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u45 Z2301 45),(R (R Z7747 u28 28) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3794⟩,⟨⟨(R u78 Z498 78),Z5281,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1395,(R Z7098 u94 94),Z1395,Z1395⟩,(R u113 Z2605 113),Z4214⟩,⟨⟨(R Z748 u16 16),(R Z5483 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1657,(R (R Z7354 u16 16) u28 28),Z1657,Z1657⟩,Z2870,Z4562⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4840,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1038,(R Z5783 u124 124),Z1038,Z1038⟩,⟨(R u40 Z2075 40),(R (R Z7588 u28 28) u94 94),(R u40 Z2075 40),(R u40 Z2075 40)⟩,Z3517⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z5008,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R Z1226 u23 23),(R Z6574 u94 94),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R (R Z2484 u110 110) u111 111),(R (R Z7796 u64 64) u94 94),(R (R Z2484 u110 110) u111 111),(R (R Z2484 u110 110) u111 111)⟩,Z3868⟩,⟨⟨(R u107 Z557 107),Z5321,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1471,(R Z7193 u94 94),Z1471,Z1471⟩,(R Z2675 u124 124),Z4266⟩,⟨⟨(R u78 Z814 78),Z5658,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1755,(R Z7393 u16 16),Z1755,Z1755⟩,(R u126 Z2978 126),(R Z4610 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1104,(R Z5817 u102 102),Z1104,Z1104⟩,⟨(R Z2204 u110 110),(R Z7648 u28 28),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3578⟩,⟨⟨Z341,(R Z5032 u102 102),Z341,Z341⟩,⟨Z1253,Z6795,Z1253,Z1253⟩,(R u113 Z2517 113),Z4026⟩,⟨⟨Z603,(R Z5392 u102 102),Z603,Z603⟩,⟨Z1573,(R Z7294 u16 16),Z1573,Z1573⟩,(R u126 Z2762 126),(R Z4358 u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5682 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1850 40),Z7429,(R u40 Z1850 40),(R u40 Z1850 40)⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z4694⟩⟩,⟨⟨⟨Z167,Z4889,Z167,Z167⟩,⟨(R u87 Z1179 87),Z6118,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7697 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3641⟩,⟨⟨(R u70 Z390 70),Z5218,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u26 Z1325 26),(R Z6849 u94 94),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u113 Z2551 113),Z4088⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5458,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u127 Z1611 127),(R Z7328 u16 16),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u127 (R u87 Z2828 87) 127),Z4518⟩,⟨⟨Z986,Z5720,Z986,Z986⟩,⟨(R u40 Z1955 40),(R Z7458 u94 94),(R u40 Z1955 40),(R u40 Z1955 40)⟩,(R u126 Z3304 126),Z4747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4796 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z5757,Z1025,Z1025⟩,⟨(R u40 Z2060 40),(R Z7535 u94 94),(R u40 Z2060 40),(R u40 Z2060 40)⟩,Z3463⟩,⟨⟨(R u1 Z206 1),Z4991,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1199 87),Z6418,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R Z7771 u94 94),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩,Z3825⟩,⟨⟨Z512,(R Z5287 u102 102),Z512,Z512⟩,⟨Z1412,(R Z7141 u94 94),Z1412,Z1412⟩,Z2628,(R Z4222 u102 102)⟩,⟨⟨(R Z773 u111 111),Z5489,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1670,(R (R (R Z7361 u16 16) u28 28) u64 64),Z1670,Z1670⟩,Z2877,Z4570⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4845,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1065 u23 23),(R Z5792 u102 102),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7601 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3525⟩,⟨⟨Z309,Z5015,Z309,Z309⟩,⟨(R u87 Z1230 87),(R Z6739 u94 94),(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u49 Z2495 49),Z3976⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5358,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1509,Z7215,Z1509,Z1509⟩,(R Z2680 u124 124),Z4296⟩,⟨⟨(R u78 Z818 78),(R Z5664 u102 102),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z1779 u102 102),Z7400,(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u43 Z3009 43),(R Z4630 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4870,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1113,(R Z5824 u102 102),Z1113,Z1113⟩,⟨(R u43 Z2224 43),(R Z7655 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3613⟩,⟨⟨(R u87 Z345 87),(R Z5051 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1293,(R Z6809 u94 94),Z1293,Z1293⟩,Z2522,Z4034⟩,⟨⟨Z609,Z5399,Z609,Z609⟩,⟨Z1599,(R (R Z7298 u16 16) u94 94),Z1599,Z1599⟩,(R u126 Z2778 126),Z4476⟩,⟨⟨(R Z931 u90 90),Z5698,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1873,(R Z7435 u94 94),Z1873,Z1873⟩,(R u127 Z3244 127),(R Z4710 u124 124)⟩⟩,⟨⟨⟨Z176,(R Z4895 u124 124),Z176,Z176⟩,⟨(R u87 Z1183 87),(R Z6198 u94 94),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2248 43),(R Z7703 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3708⟩,⟨⟨(R Z404 u104 104),Z5254,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R u26 Z1330 26) u28 28),Z6864,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,(R u113 Z2555 113),Z4104⟩,⟨⟨(R u109 Z659 109),Z5464,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1615 87),(R (R Z7334 u16 16) u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,Z2841,Z4528⟩,⟨⟨Z993,(R Z5726 u102 102),Z993,Z993⟩,⟨Z2038,Z7470,Z2038,Z2038⟩,Z3322,Z4772⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4777,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1002,Z5733,Z1002,Z1002⟩,⟨(R Z2048 u111 111),(R Z7485 u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3357⟩,⟨⟨Z183,Z4933,Z183,Z183⟩,⟨(R u87 Z1188 87),(R (R Z6290 u16 16) u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2269 107),(R Z7717 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3758⟩,⟨⟨Z455,(R Z5265 u124 124),Z455,Z455⟩,⟨(R Z1385 u28 28),(R (R Z7059 u16 16) u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u49 Z2577 49),Z4190⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5469,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1627,(R (R Z7342 u16 16) u64 64),Z1627,Z1627⟩,(R u40 Z2850 40),Z4540⟩⟩,⟨⟨⟨Z35,(R Z4805 u102 102),Z35,Z35⟩,⟨Z1030,(R Z5764 u102 102),Z1030,Z1030⟩,⟨(R u40 Z2065 40),(R Z7569 u94 94),(R u40 Z2065 40),(R u40 Z2065 40)⟩,Z3495⟩,⟨⟨(R u65 Z232 65),Z4997,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1215,Z6442,Z1215,Z1215⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7787 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3859⟩,⟨⟨(R u107 Z542 107),(R Z5307 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z7177 u16 16),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,Z2653,Z4236⟩,⟨⟨(R u78 Z805 78),Z5499,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7367 u16 16) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2889 u104 104),(R Z4580 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1093,(R Z5799 u124 124),Z1093,Z1093⟩,⟨Z2176,Z7623,Z2176,Z2176⟩,Z3563⟩,⟨⟨Z331,Z5023,Z331,Z331⟩,⟨(R u87 Z1237 87),Z6780,(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R u113 Z2510 113),Z4008⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5377,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1518 u125 125),Z7246,(R Z1518 u125 125),(R Z1518 u125 125)⟩,(R u113 Z2714 113),Z4326⟩,⟨⟨Z828,(R Z5672 u102 102),Z828,Z828⟩,⟨(R u107 Z1818 107),(R Z7414 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z3074 u28 28) u64 64),Z4656⟩⟩,⟨⟨⟨Z159,(R Z4877 u102 102),Z159,Z159⟩,⟨(R u70 Z1137 70),Z5843,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u107 Z2230 107),Z7668,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3618⟩,⟨⟨(R u40 Z360 40),Z5210,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u26 Z1312 26),Z6822,(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u49 Z2528 49),Z4062⟩,⟨⟨Z614,Z5444,Z614,Z614⟩,⟨Z1604,(R (R Z7306 u16 16) u64 64),Z1604,Z1604⟩,(R u127 Z2815 127),Z4490⟩,⟨⟨(R Z959 u23 23),Z5711,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1886 u104 104),(R (R Z7444 u28 28) u94 94),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127),Z4740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4781 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1017,Z5743,Z1017,Z1017⟩,⟨(R u40 Z2053 40),(R Z7503 u94 94),(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3388⟩,⟨⟨Z187,Z4955,Z187,Z187⟩,⟨(R u87 Z1192 87),(R Z6314 u94 94),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2275 107),(R (R Z7737 u28 28) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3763⟩,⟨⟨Z489,Z5278,Z489,Z489⟩,⟨Z1392,(R Z7073 u94 94),Z1392,Z1392⟩,(R u113 Z2602 113),Z4208⟩,⟨⟨Z724,(R Z5478 u124 124),Z724,Z724⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7351 u16 16),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R Z2862 u64 64),Z4556⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4810 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1034,Z5775,Z1034,Z1034⟩,⟨(R u40 Z2069 40),(R Z7578 u28 28),(R u40 Z2069 40),(R u40 Z2069 40)⟩,Z3501⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z5004 u102 102),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1220,(R Z6498 u94 94),Z1220,Z1220⟩,⟨Z2480,(R Z7792 u94 94),Z2480,Z2480⟩,Z3863⟩,⟨⟨(R u107 Z551 107),Z5318,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z7186 u16 16),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,Z2664,(R Z4244 u124 124)⟩,⟨⟨Z809,Z5654,Z809,Z809⟩,⟨Z1731,(R (R Z7376 u16 16) u64 64),Z1731,Z1731⟩,(R u113 Z2928 113),Z4604⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4860 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1099,Z5807,Z1099,Z1099⟩,⟨Z2201,(R Z7642 u64 64),Z2201,Z2201⟩,Z3572⟩,⟨⟨Z335,(R Z5029 u102 102),Z335,Z335⟩,⟨Z1245,Z6788,Z1245,Z1245⟩,(R u113 Z2514 113),(R Z4018 u102 102)⟩,⟨⟨Z596,Z5385,Z596,Z596⟩,⟨(R u26 Z1530 26),(R Z7261 u94 94),(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R Z2731 u125 125),Z4334⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5676,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R Z7422 u64 64),Z1833,Z1833⟩,(R u126 Z3195 126),Z4678⟩⟩,⟨⟨⟨Z164,Z4883,Z164,Z164⟩,⟨(R u87 Z1176 87),Z5903,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u107 Z2238 107),(R (R Z7688 u28 28) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3633⟩,⟨⟨(R u70 Z381 70),(R Z5214 u102 102),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u26 Z1316 26),Z6834,(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u49 Z2532 49),Z4082⟩,⟨⟨Z618,(R Z5451 u124 124),Z618,Z618⟩,⟨(R u127 Z1608 127),(R Z7320 u16 16),(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R u127 Z2821 127),Z4500⟩,⟨⟨Z972,(R Z5717 u102 102),Z972,Z972⟩,⟨(R u45 Z1892 45),(R Z7454 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u127 (R u126 Z3293 126) 127),Z4744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4792,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1021,Z5754,Z1021,Z1021⟩,⟨(R u40 Z2057 40),Z7517,(R u40 Z2057 40),(R u40 Z2057 40)⟩,Z3437⟩,⟨⟨Z191,Z4961,Z191,Z191⟩,⟨(R u87 Z1196 87),Z6406,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 Z2322 109),(R (R Z7753 u28 28) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3799⟩,⟨⟨Z500,(R Z5282 u124 124),Z500,Z500⟩,⟨Z1397,Z7103,Z1397,Z1397⟩,(R u113 Z2614 113),Z4216⟩,⟨⟨(R Z749 u16 16),(R Z5484 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1658,(R (R Z7357 u16 16) u28 28),Z1658,Z1658⟩,Z2871,Z4564⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4841 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1041,(R Z5789 u102 102),Z1041,Z1041⟩,⟨Z2102,(R Z7593 u28 28),Z2102,Z2102⟩,Z3519⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z5009 u124 124),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1227,(R Z6586 u94 94),Z1227,Z1227⟩,⟨(R (R (R Z2485 u104 104) u110 110) u111 111),Z7823,(R (R (R Z2485 u104 104) u110 110) u111 111),(R (R (R Z2485 u104 104) u110 110) u111 111)⟩,Z3875⟩,⟨⟨(R u107 Z558 107),Z5322,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1487,Z7200,Z1487,Z1487⟩,(R Z2676 u124 124),Z4270⟩,⟨⟨(R u78 Z815 78),Z5659,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1771,(R (R Z7396 u16 16) u64 64),Z1771,Z1771⟩,(R u126 Z2989 126),(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4865 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1106,(R Z5818 u102 102),Z1106,Z1106⟩,⟨(R Z2206 u110 110),(R (R Z7651 u28 28) u64 64),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3589⟩,⟨⟨(R u87 Z342 87),Z5037,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1254,(R Z6797 u94 94),Z1254,Z1254⟩,(R u113 Z2518 113),Z4028⟩,⟨⟨Z605,(R Z5393 u102 102),Z605,Z605⟩,⟨Z1575,(R Z7295 u16 16),Z1575,Z1575⟩,(R u126 Z2769 126),(R Z4360 u124 124)⟩,⟨⟨(R u26 Z894 26),(R Z5683 u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1853,Z7430,Z1853,Z1853⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z4696⟩⟩,⟨⟨⟨Z172,Z4890,Z172,Z172⟩,⟨(R u87 Z1180 87),Z6174,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2243 43),(R Z7700 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3683⟩,⟨⟨(R u70 Z391 70),(R Z5219 u124 124),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u26 Z1326 26),(R Z6851 u94 94),(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u113 Z2552 113),(R Z4092 u102 102)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5459,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1612 87),(R (R Z7331 u16 16) u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u127 (R u87 Z2831 87) 127),(R Z4522 u102 102)⟩,⟨⟨Z989,Z5721,Z989,Z989⟩,⟨(R u40 Z2006 40),(R Z7459 u94 94),(R u40 Z2006 40),(R u40 Z2006 40)⟩,(R u126 Z3305 126),(R Z4748 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1026,(R Z5758 u124 124),Z1026,Z1026⟩,⟨(R u40 Z2061 40),(R (R Z7538 u64 64) u94 94),(R u40 Z2061 40),(R u40 Z2061 40)⟩,Z3465⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4992,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1200 87),Z6422,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 Z2330 45),(R Z7772 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3829⟩,⟨⟨(R u43 Z519 43),(R Z5288 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1444,(R (R Z7144 u64 64) u94 94),Z1444,Z1444⟩,Z2645,Z4226⟩,⟨⟨(R Z774 u111 111),Z5490,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1673 u94 94),(R (R Z7362 u16 16) u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,Z2879,Z4572⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4846 u124 124),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1070 87),(R (R Z5793 u102 102) u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7602 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3545⟩,⟨⟨(R Z321 u23 23),Z5016,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1231 87),(R Z6747 u64 64),(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u113 Z2506 113),Z3982⟩,⟨⟨(R Z587 u16 16),Z5368,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1514 u94 94) u125 125),(R Z7218 u94 94),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,(R u49 Z2682 49),Z4298⟩,⟨⟨(R u78 Z819 78),Z5665,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1780 u102 102),(R Z7402 u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u127 (R u107 Z3037 107) 127),(R Z4632 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4871,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1124 70),(R (R Z5825 u102 102) u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u43 Z2225 43),(R Z7656 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3614⟩,⟨⟨(R u87 Z346 87),Z5193,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1301 u90 90),Z6811,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u49 Z2523 49),Z4036⟩,⟨⟨Z610,Z5403,Z610,Z610⟩,⟨(R u87 Z1600 87),(R Z7300 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R Z2783 u102 102),Z4478⟩,⟨⟨Z932,(R Z5699 u124 124),Z932,Z932⟩,⟨Z1879,Z7436,Z1879,Z1879⟩,(R u127 Z3246 127),(R Z4712 u124 124)⟩⟩,⟨⟨⟨Z177,(R Z4898 u124 124),Z177,Z177⟩,⟨(R u87 Z1184 87),(R Z6234 u16 16),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2249 43),(R (R Z7704 u64 64) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3713⟩,⟨⟨(R u65 Z434 65),Z5258,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u26 Z1333 26) u28 28),Z6865,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,(R u113 Z2556 113),Z4106⟩,⟨⟨(R u109 Z660 109),(R Z5465 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u127 (R u87 Z1616 87) 127),(R Z7336 u16 16),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,(R u40 Z2843 40),Z4530⟩,⟨⟨Z995,(R Z5727 u102 102),Z995,Z995⟩,⟨(R (R Z2043 u104 104) u111 111),Z7479,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,Z3339,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4778,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,Z5734,Z1005,Z1005⟩,⟨(R u40 Z2050 40),(R Z7488 u64 64),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3359⟩,⟨⟨Z184,Z4937,Z184,Z184⟩,⟨(R u87 Z1189 87),Z6298,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2270 107),(R Z7726 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3759⟩,⟨⟨Z459,Z5268,Z459,Z459⟩,⟨Z1387,(R Z7060 u16 16),Z1387,Z1387⟩,(R u49 Z2578 49),Z4194⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5470 u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z7343 u16 16) u28 28),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R u40 Z2852 40),(R Z4542 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4806,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1031,Z5769,Z1031,Z1031⟩,⟨(R u40 Z2066 40),Z7573,(R u40 Z2066 40),(R u40 Z2066 40)⟩,Z3496⟩,⟨⟨(R u65 Z233 65),Z4998,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1216,(R Z6446 u64 64),Z1216,Z1216⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7788 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3860⟩,⟨⟨(R u107 Z545 107),Z5315,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z7178 u16 16) u28 28),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,Z2654,Z4238⟩,⟨⟨(R u78 Z806 78),(R Z5500 u124 124),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7368 u16 16) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2890 u104 104),(R Z4592 u102 102)⟩⟩,⟨⟨⟨Z88,Z4855,Z88,Z88⟩,⟨Z1095,Z5802,Z1095,Z1095⟩,⟨Z2177,Z7627,Z2177,Z2177⟩,Z3564⟩,⟨⟨(R u87 Z332 87),Z5024,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1238,Z6781,Z1238,Z1238⟩,(R u113 Z2511 113),Z4010⟩,⟨⟨Z592,Z5378,Z592,Z592⟩,⟨(R u26 Z1520 26),(R Z7247 u64 64),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u113 Z2719 113),Z4328⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5673,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1819 107),Z7416,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z3075 u28 28) u64 64),(R Z4664 u124 124)⟩⟩,⟨⟨⟨Z160,(R Z4878 u102 102),Z160,Z160⟩,⟨(R u70 Z1140 70),Z5853,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u107 Z2232 107),Z7678,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3619⟩,⟨⟨(R u40 Z363 40),Z5211,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R u26 Z1313 26),Z6824,(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u49 Z2529 49),Z4064⟩,⟨⟨Z615,(R Z5446 u102 102),Z615,Z615⟩,⟨(R u127 Z1605 127),(R (R Z7311 u16 16) u94 94),(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u127 Z2818 127),Z4494⟩,⟨⟨(R Z962 u23 23),Z5712,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1887,(R Z7449 u28 28),Z1887,Z1887⟩,(R u127 (R Z3262 u111 111) 127),Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,(R Z5744 u124 124),Z1018,Z1018⟩,⟨(R u40 Z2054 40),(R Z7511 u64 64),(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z3432⟩,⟨⟨Z188,Z4956,Z188,Z188⟩,⟨(R u87 Z1193 87),Z6334,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2277 107),(R (R Z7739 u28 28) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3764⟩,⟨⟨(R u78 Z492 78),Z5279,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1393,Z7077,Z1393,Z1393⟩,(R u113 Z2603 113),Z4210⟩,⟨⟨(R Z746 u16 16),(R Z5481 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z7352 u16 16) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,Z2867,(R Z4558 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4838,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1035,Z5779,Z1035,Z1035⟩,⟨(R u40 Z2072 40),(R Z7579 u94 94),(R u40 Z2072 40),(R u40 Z2072 40)⟩,Z3505⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z5005,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1221,(R (R Z6566 u28 28) u64 64),Z1221,Z1221⟩,⟨(R (R (R Z2482 u104 104) u110 110) u111 111),(R (R Z7793 u64 64) u94 94),(R (R (R Z2482 u104 104) u110 110) u111 111),(R (R (R Z2482 u104 104) u110 110) u111 111)⟩,Z3864⟩,⟨⟨(R u107 Z554 107),(R Z5319 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,Z7191,Z1466,Z1466⟩,Z2670,Z4254⟩,⟨⟨Z811,(R Z5655 u102 102),Z811,Z811⟩,⟨Z1742,(R (R Z7382 u16 16) u64 64),Z1742,Z1742⟩,Z2946,Z4606⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4862,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1100,(R Z5808 u124 124),Z1100,Z1100⟩,⟨(R Z2202 u110 110),(R (R Z7643 u28 28) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3574⟩,⟨⟨(R u87 Z336 87),(R Z5030 u102 102),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1246,Z6789,Z1246,Z1246⟩,(R u113 Z2515 113),(R Z4020 u102 102)⟩,⟨⟨Z597,Z5386,Z597,Z597⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z7263 u94 94),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,Z2734,(R Z4338 u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5677 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,Z7423,Z1837,Z1837⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z4682 u124 124)⟩⟩,⟨⟨⟨Z165,Z4884,Z165,Z165⟩,⟨(R u87 Z1177 87),Z5978,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2239 107),(R Z7695 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3635⟩,⟨⟨(R u70 Z382 70),Z5216,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u26 Z1317 26),(R (R Z6839 u28 28) u94 94),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u113 Z2549 113),Z4084⟩,⟨⟨(R u45 Z634 45),Z5455,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1609 87),(R (R Z7322 u16 16) u28 28),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u127 (R u87 Z2822 87) 127),(R Z4504 u124 124)⟩,⟨⟨(R u87 Z979 87),Z5718,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1931 109),(R Z7456 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u127 (R u126 Z3294 126) 127),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5755,Z1023,Z1023⟩,⟨(R u40 Z2058 40),(R Z7531 u94 94),(R u40 Z2058 40),(R u40 Z2058 40)⟩,Z3439⟩,⟨⟨Z192,Z4962,Z192,Z192⟩,⟨(R u87 Z1197 87),(R Z6410 u28 28),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 Z2324 109),(R (R Z7762 u28 28) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3800⟩,⟨⟨(R u78 Z503 78),(R Z5285 u102 102),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1410,(R Z7109 u94 94),Z1410,Z1410⟩,(R u113 Z2616 113),Z4218⟩,⟨⟨Z758,(R (R Z5485 u102 102) u124 124),Z758,Z758⟩,⟨Z1668,(R (R Z7359 u16 16) u28 28),Z1668,Z1668⟩,Z2873,Z4566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4843,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,(R Z5790 u102 102),Z1042,Z1042⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7598 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3521⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z5012,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u87 Z1228 87),(R Z6594 u94 94),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u49 Z2490 49),(R Z7826 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3881⟩,⟨⟨Z559,Z5323,Z559,Z559⟩,⟨Z1489,(R Z7201 u64 64),Z1489,Z1489⟩,(R Z2678 u124 124),Z4276⟩,⟨⟨(R u78 Z816 78),(R Z5660 u124 124),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1772,Z7398,Z1772,Z1772⟩,(R (R Z2996 u90 90) u124 124),(R Z4626 u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4868 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,(R Z5819 u102 102),Z1108,Z1108⟩,⟨(R u43 Z2213 43),(R Z7652 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3591⟩,⟨⟨(R u87 Z343 87),Z5038,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1255 26),(R Z6805 u64 64),(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u113 Z2519 113),Z4030⟩,⟨⟨Z607,Z5397,Z607,Z607⟩,⟨Z1578,(R Z7296 u16 16),Z1578,Z1578⟩,(R u126 Z2771 126),Z4470⟩,⟨⟨Z906,Z5693,Z906,Z906⟩,⟨(R u40 Z1856 40),(R Z7433 u64 64),(R u40 Z1856 40),(R u40 Z1856 40)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z4698 u124 124)⟩⟩,⟨⟨⟨Z173,(R Z4891 u124 124),Z173,Z173⟩,⟨(R u87 Z1181 87),Z6182,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2245 43),(R Z7701 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3691⟩,⟨⟨(R u70 Z393 70),Z5249,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u26 Z1327 26),(R Z6852 u94 94),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u113 Z2553 113),Z4096⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5460,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u127 (R u87 Z1613 87) 127),(R Z7332 u16 16),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,(R u127 (R u87 Z2833 87) 127),(R Z4524 u102 102)⟩,⟨⟨Z990,(R Z5722 u124 124),Z990,Z990⟩,⟨Z2022,(R (R Z7460 u64 64) u94 94),Z2022,Z2022⟩,(R u126 Z3306 126),Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4802,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R Z5761 u102 102),Z1027,Z1027⟩,⟨(R u40 Z2062 40),(R Z7560 u64 64),(R u40 Z2062 40),(R u40 Z2062 40)⟩,Z3488⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4993,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1201,Z6430,Z1201,Z1201⟩,⟨(R u45 Z2331 45),(R Z7777 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3830⟩,⟨⟨(R u43 Z521 43),Z5294,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1445,(R Z7166 u64 64),Z1445,Z1445⟩,Z2646,Z4228⟩,⟨⟨(R Z775 u111 111),Z5494,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1674 u94 94),(R (R Z7363 u16 16) u94 94),(R Z1674 u94 94),(R Z1674 u94 94)⟩,Z2881,Z4574⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4849,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1076,Z5796,Z1076,Z1076⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7604 u64 64) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3546⟩,⟨⟨(R Z323 u23 23),Z5017,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1232 87),(R (R Z6769 u16 16) u28 28),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u113 Z2507 113),Z3984⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5369,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1515 u94 94) u125 125),(R Z7229 u94 94),(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,(R u49 Z2694 49),Z4300⟩,⟨⟨Z820,Z5666,Z820,Z820⟩,⟨Z1781,(R Z7410 u64 64),Z1781,Z1781⟩,(R u127 (R u107 Z3042 107) 127),(R Z4636 u102 102)⟩⟩,⟨⟨⟨Z139,Z4872,Z139,Z139⟩,⟨(R u70 Z1127 70),(R Z5828 u102 102),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u107 Z2226 107),(R Z7657 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3615⟩,⟨⟨Z348,Z5199,Z348,Z348⟩,⟨(R Z1302 u90 90),Z6813,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u49 Z2524 49),(R Z4038 u124 124)⟩,⟨⟨Z611,Z5404,Z611,Z611⟩,⟨Z1601,(R Z7302 u16 16),Z1601,Z1601⟩,Z2787,(R Z4482 u102 102)⟩,⟨⟨(R Z933 u90 90),(R Z5702 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1883,Z7439,Z1883,Z1883⟩,(R u127 Z3255 127),Z4734⟩⟩,⟨⟨⟨Z178,Z4922,Z178,Z178⟩,⟨(R u87 Z1185 87),(R Z6242 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2250 43),Z7707,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3715⟩,⟨⟨(R u65 Z440 65),Z5259,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z6874,Z1360,Z1360⟩,(R u113 Z2557 113),Z4108⟩,⟨⟨(R u109 Z663 109),Z5466,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u127 Z1617 127),(R Z7338 u16 16),(R u127 Z1617 127),(R u127 Z1617 127)⟩,Z2844,Z4534⟩,⟨⟨Z996,(R Z5728 u102 102),Z996,Z996⟩,⟨(R (R Z2044 u104 104) u111 111),Z7480,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,Z3351,Z4774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23142 ok23142)
