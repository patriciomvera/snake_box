import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s40077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 8781713156148537688168) (lf 57349)) (node (lf 128105521160329) (lf 7084387480700872769566) (lf 128105521160329) (lf 128105521160329)) (node (lf 46734412161093) (lf 122606553661476) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 103365502828586) (lf 16040927463) (lf 16040927463))) (node (node (lf 109962438189190) (lf 3342701) (lf 109962438189190) (lf 109962438189190)) (node (lf 1071961176731369638) (lf 900812290893873192) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12249124504285802504266) (lf 129756533588076) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13503584177088541573198) (lf 140753864228980) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10330573028832359645192) (lf 1080971124227833896) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 135802102669491) (lf 7822257256844736544822) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 1044938476770623496) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 6789194546121779052586) (lf 16846315699) (lf 16846315699))) (node (node (lf 95119098552453) (lf 927851487487967304) (lf 95119098552453) (lf 95119098552453)) (node (lf 34638576148511) (lf 927847082797678656) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956932425629850) (lf 846766899831537684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902398014) (lf 1062952878098710578) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 129205167038635) (lf 900806793335734302) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503843527) (lf 129756533358700) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960214593576) (lf 1071953479075741744) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5301723143) (lf 3391869) (lf 5301723143) (lf 5301723143)) (node (lf 11879686313) (lf 6863008545114027376684) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717199) (lf 846754804398145544) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 8560081973902582349860) (lf 1974385) (lf 1974385))) (node (node (lf 10805797013) (lf 1144008874291871788) (lf 10805797013) (lf 10805797013)) (node (lf 4362543159) (lf 954863182198439990) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038938879508502) (lf 1153055654153191432) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2089207) (lf 1098981674580869162) (lf 2089207) (lf 2089207))) (node (node (lf 15503532199) (lf 139651063988300) (lf 15503532199) (lf 15503532199)) (node (lf 140200551866551) (lf 9371873840927309676616) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517712) (lf 846774596413046804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904001) (lf 8560226100085774745656) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1351813) (lf 3457359) (lf 1351813) (lf 1351813)) (node (lf 15906218155) (lf 7084324435803647606824) (lf 15906218155) (lf 15906218155)) (node (lf 114912455614601) (lf 1044957720103157796) (lf 114912455614601) (lf 114912455614601)) (node (lf 7181262891) (lf 936849888300892216) (lf 7181262891) (lf 7181262891))) (node (node (lf 1225023082331226120) (lf 756694358199435294) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 133602945163411) (lf 9371783753541599313964) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965263) (lf 1062937482117349384) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107217) (lf 882808892064038948) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 990895282853200020) (lf 1080963973643788342) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 34638576115755) (lf 864793389479493690) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 7674638246268285353998) (lf 1777753) (lf 1777753)) (node (lf 17248985273) (lf 855787295105073200) (lf 17248985273) (lf 17248985273))) (node (node (lf 57728185999399) (lf 139648916504672) (lf 57728185999399) (lf 57728185999399)) (node (lf 175926222979120) (lf 954876377143345230) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892515) (lf 9002893894868871446548) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 1062957276816310340) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 11208417415) (lf 11208417415)) (node (lf 11879637135) (lf 7379535391378320605224) (lf 11879637135) (lf 11879637135)) (node (lf 8560262142083443769480) (lf 1044951123838697520) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315497005) (lf 140750240350270) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 1144003926154002462) (lf 1237015) (lf 1237015)) (node (lf 7852040213) (lf 94564443062316) (lf 7852040213) (lf 7852040213)) (node (lf 131955422773448) (lf 7674611221371986198536) (lf 131955422773448) (lf 131955422773448)) (node (lf 132506789224625) (lf 8560081975002093977638) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8191210140077751713934) (lf 1144016570873266234) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150620029082) (lf 9371900854828492554298) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007643) (lf 792721505279934484) (lf 1007643) (lf 1007643)) (node (lf 8523833459) (lf 8781587024572645507120) (lf 8523833459) (lf 8523833459))) (node (node (lf 128104447402149) (lf 7084324430306089467934) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115288670369) (lf 116011094310920) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852564517) (lf 1071946882005975076) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 1153035866567475262) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548875) (lf 3424567) (lf 1153052362329145452) (lf 548875)) (node (lf 8560118005452542083208) (lf 837756398552432670) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117111478853765) (lf 122606956314666) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 1062942981286101034) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171595) (lf 3375473) (lf 1171595) (lf 1171595)) (node (lf 1071961176328683662) (lf 954855485617045544) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 61028331806735) (lf 17181597884) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192090831) (lf 7674593222366639472676) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080595987) (lf 837764099630121004) (lf 2080595987) (lf 2080595987)) (node (lf 101717107859607) (lf 7379562420672666271798) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 140750105935880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679253) (lf 1153018273038991402) (lf 7852679253) (lf 7852679253))) (node (node (lf 1026915284316102818) (lf 109957605818435) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691405495) (lf 8855392024062220468288) (lf 106115691405495) (lf 106115691405495)) (node (lf 794717) (lf 846767999343181844) (lf 794717) (lf 794717)) (node (lf 141304358985975) (lf 1153035865762168882) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 86867861667870) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1004393987374891044) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 103366039699506) (lf 15638257833) (lf 15638257833))) (node (node (lf 13892706443) (lf 3506557) (lf 13892706443) (lf 13892706443)) (node (lf 16174686377) (lf 7600878308063751618604) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 7674512142180183867400) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913489) (lf 846774597486788644) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684845205) (lf 864791194952532022) (lf 12684845205) (lf 12684845205)) (node (lf 4362543159) (lf 927841585239539766) (lf 4362543159) (lf 4362543159)) (node (lf 2023641) (lf 765699907113009166) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 1153051258388316202) (lf 16577880247) (lf 16577880247))) (node (node (lf 15503515783) (lf 1144027568137027662) (lf 15503515783) (lf 15503515783)) (node (lf 12819292319) (lf 1080973869248675912) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315920) (lf 846777894947979284) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3187075) (lf 8781713129760258621496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 12685025453) (lf 7822194198753371848744) (lf 12685025453) (lf 12685025453)) (node (lf 114912455598217) (lf 950356289538883622) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 140749837697080) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 837759151492251678) (lf 10134659219) (lf 10134659219)) (node (lf 1089971177395601554) (lf 7822284272944942678060) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192781) (lf 6493992579054663139336) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074417) (lf 1071960076413943844) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777399830) (lf 864793393975787578) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11585104751532957909018) (lf 7822320309438543102010) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510288969) (lf 1062952875682791438) (lf 6510288969) (lf 6510288969)) (node (lf 17248886969) (lf 1062952877964492848) (lf 17248886969) (lf 17248886969))) (node (node (lf 57727649128485) (lf 6346436652957855711262) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691389105) (lf 1080980466318442580) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 1153055654958497812) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 1062963873886077008) (lf 3424537) (lf 3424537)))) (node (node (node (lf 73735) (lf 3162467) (lf 73735) (lf 73735)) (node (lf 16040468623) (lf 8855274917277769089064) (lf 16040468623) (lf 16040468623)) (node (lf 7181279307) (lf 140751649767472) (lf 7181279307) (lf 7181279307)) (node (lf 131957302051044) (lf 1044949473497514064) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10671546515) (lf 819747502097350696) (lf 10671546515) (lf 10671546515)) (node (lf 34638441930803) (lf 927836087681400876) (lf 34638441930803) (lf 34638441930803)) (node (lf 1745107) (lf 8560081958509419560968) (lf 1745107) (lf 1745107)) (node (lf 8892402629997261095088) (lf 7674674288259443916838) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 303139) (lf 105564055633984) (lf 303139) (lf 303139)) (node (lf 106115557187757) (lf 900825483691229248) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810635) (lf 855771900063236116) (lf 1810635) (lf 1810635)) (node (lf 17114816699) (lf 1153049059767681072) (lf 17114816699) (lf 17114816699))) (node (node (lf 101716168335497) (lf 7822194193255813709854) (lf 101716168335497) (lf 101716168335497)) (node (lf 7121298999747529801888) (lf 116009215361044) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15638241477) (lf 792724804620124198) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 8781713133058793504830) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 10994520700901422022666) (lf 864777994974527518) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1026930679425286276) (lf 122607493185586) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 801737501433020464) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3506545) (lf 11476787339) (lf 11476787339)) (node (lf 4362477613) (lf 927833888658145320) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929432590) (lf 950373883738456132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735759) (lf 6789167521225479897124) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269907) (lf 900827139401121836) (lf 1269907) (lf 1269907)) (node (lf 100617327796375) (lf 864791190456238134) (lf 100617327796375) (lf 100617327796375)) (node (lf 729111) (lf 7674728314962298044424) (lf 729111) (lf 729111)) (node (lf 16443547861) (lf 8707691958588081111082) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368103) (lf 113262784528460) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 9372026958916594040896) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 1153014973027663892) (lf 1810645) (lf 1810645)) (node (lf 140204578889919) (lf 855787295641944120) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2483200005) (lf 3539273) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 954849988864278558) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 1004400584444756004) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145161) (lf 1044932980823097394) (lf 16175145161) (lf 16175145161))) (node (node (lf 927828394254614662) (lf 3408255) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132504104607917) (lf 9371765739143089799212) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412365) (lf 792721504474628104) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695729) (lf 846777896021721124) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14832378005) (lf 927848737836482614) (lf 14832378005) (lf 14832378005)) (node (lf 466985) (lf 9371900852629469298742) (lf 466985) (lf 466985)) (node (lf 1728663) (lf 855771899660582926) (lf 1728663) (lf 1728663)) (node (lf 17249001717) (lf 8707664940288851722288) (lf 17249001717) (lf 17249001717))) (node (node (lf 26940786663461) (lf 116561319559252) (lf 26940786663461) (lf 26940786663461)) (node (lf 9371810785588751548574) (lf 113256140750924) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892581) (lf 1153022669609173012) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 882809993186279486) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 2617368583) (lf 2617368583)) (node (lf 15906218149) (lf 6863008542915004121128) (lf 15906218149) (lf 15906218149)) (node (lf 128107668971721) (lf 1044957720237375526) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846250155) (lf 127555966599272) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 900827138461597726) (lf 1220629) (lf 1220629)) (node (lf 3825623061) (lf 900814488574951468) (lf 3825623061) (lf 3825623061)) (node (lf 6510223433) (lf 8560027915313891016712) (lf 6510223433) (lf 6510223433)) (node (lf 141303419347177) (lf 1153049058962374692) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88521357582479) (lf 927848738104918074) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399648939) (lf 954865381221695546) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777877) (lf 8707800029585975410702) (lf 1777877) (lf 1777877)) (node (lf 1153056760913526968) (lf 7674701315354766327856) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 31339370061833) (lf 7379454321087469649950) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197744817) (lf 87970057707528) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 801730904363253796) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 1062977068025610344) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4899282953) (lf 3178857) (lf 4899282953) (lf 4899282953)) (node (lf 12819193999) (lf 7600923341861002149928) (lf 12819193999) (lf 12819193999)) (node (lf 1053955576127045770) (lf 950373882933149752) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 130307833233580) (lf 140751448309840) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12282159239) (lf 878307491728326696) (lf 12282159239) (lf 12282159239)) (node (lf 93694038668630720082395158) (lf 8855392013067104190508) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 1153019370268934152) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 936852087726800934) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 954868685058244672) (lf 1351843) (lf 1351843)) (node (lf 105565801365676) (lf 8855337980866691924032) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056415) (lf 1062937482922655764) (lf 2056415) (lf 2056415)) (node (lf 1711434936395595868) (lf 1153052358302613552) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 97318121808009) (lf 6863008537417445982238) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602264933327044768) (lf 1004403881905946644) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906676901) (lf 855775199403425830) (lf 15906676901) (lf 15906676901)) (node (lf 3244331) (lf 8707800059272789360708) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 8855301933377975222302) (lf 12550774955) (lf 12550774955)) (node (lf 5302198343) (lf 122608298491966) (lf 5302198343) (lf 5302198343)) (node (lf 13282160193960349040680) (lf 882802294725836848) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1417349) (lf 3449251) (lf 1417349) (lf 1417349)) (node (lf 62126769446953) (lf 9371900844932887904296) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858267791) (lf 140752455336016) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718439) (lf 6567833613938326896676) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671579275) (lf 954870334929666092) (lf 10671579275) (lf 10671579275)) (node (lf 9076626847213796245654) (lf 7822320307239519846454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778263) (lf 9002947931467330224136) (lf 778263) (lf 778263)) (node (lf 8523800679) (lf 936852087995236394) (lf 8523800679) (lf 8523800679))) (node (node (lf 88859811120682653817520134) (lf 116561319460940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114341567) (lf 1144024264971223112) (lf 17114341567) (lf 17114341567)) (node (lf 778271) (lf 8707655917696434176020) (lf 778271) (lf 778271)) (node (lf 9445881518900173848766) (lf 1071960077756121144) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 10000343173) (lf 10000343173)) (node (lf 11611234469) (lf 1144001175227203614) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614661) (lf 122608164306980) (lf 114912455614661) (lf 114912455614661)) (node (lf 8855486620552901755048) (lf 140749435043890) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5436219401) (lf 3539327) (lf 5436219401) (lf 5436219401)) (node (lf 7717969971) (lf 7600896322462261133356) (lf 7717969971) (lf 7717969971)) (node (lf 62127843434569) (lf 855771899257929736) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 8707691955289546227748) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1548437) (lf 100062001127478) (lf 1548437) (lf 1548437)) (node (lf 12416639145) (lf 7379562422871689527354) (lf 12416639145) (lf 12416639145)) (node (lf 2023623) (lf 140748226936846) (lf 2023623) (lf 2023623)) (node (lf 17249001657) (lf 7674674293757002055728) (lf 17249001657) (lf 17249001657))) (node (node (lf 31339370061863) (lf 131948912312355) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047669808) (lf 1144030862041055308) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 1062952876085444628) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 1098982775300456510) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 12819243179) (lf 819747497601056808) (lf 12819243179) (lf 12819243179)) (node (lf 8560262142083443769540) (lf 1004403883784994864) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742797) (lf 17181409440) (lf 7315742797) (lf 7315742797))) (node (node (lf 696341) (lf 89620801650718) (lf 696341) (lf 696341)) (node (lf 7852154901) (lf 8855337969871575646252) (lf 7852154901) (lf 7852154901)) (node (lf 131955422773448) (lf 7674593206973476683784) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419347121) (lf 846770199574429734) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8191075032088930599054) (lf 102261024383034) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911276715) (lf 927843784262795322) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 1153052356020912142) (lf 761883) (lf 761883)) (node (lf 1153055660596461752) (lf 1153025970023153712) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 89462576903014139050622984) (lf 8855193846986918133790) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 141300197728441) (lf 1004393985495842824) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 882795697656070180) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 1099008064067895404) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92368171745412) (lf 3342697) (lf 92368171745412) (lf 92368171745412)) (node (lf 16040583335) (lf 9371810772940340330536) (lf 16040583335) (lf 16040583335)) (node (lf 59929625468997) (lf 116011631607876) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826438324303) (lf 140753058922600) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5973155861) (lf 927848736896958504) (lf 5973155861) (lf 5973155861)) (node (lf 93696104730988573316399126) (lf 9372026947921477763116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632852) (lf 1153022668803866632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 140750106181670) (lf 16846332147) (lf 16846332147))) (node (node (lf 1351717) (lf 1080969474624847936) (lf 1351717) (lf 1351717)) (node (lf 69823350956091) (lf 105559559340096) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728667) (lf 6272631656766815633428) (lf 1728667) (lf 1728667)) (node (lf 208914994790492) (lf 8707691962986127622194) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 128104447385737) (lf 7822239229252087496734) (lf 128104447385737) (lf 128104447385737)) (node (lf 1614019) (lf 140752454844436) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 140748629737510) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178801) (lf 1153049061915164752) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 1153051262549065832) (lf 90117)) (node (lf 6789194545579406164104) (lf 7379535385880762466334) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681079912863791333380) (lf 116009618112550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 882798996190953514) (lf 16577798375) (lf 16577798375))) (node (node (lf 109962438189188) (lf 3162479) (lf 109962438189188) (lf 109962438189188)) (node (lf 1071953479747289230) (lf 8855337967672552390696) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12249124504285601153092) (lf 129757338894444) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13503584177088541540430) (lf 6494001601647080685604) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1261056277933637640) (lf 1144021519011135528) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 105015777091751) (lf 837769592691966006) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 1062952875280138248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 846773498377797674) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125905692598437) (lf 954873085252239432) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705591) (lf 8855365002464456196160) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810525) (lf 8707601874500905631764) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 1098981675117740082) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 8855337962174994251806) (lf 12550758539) (lf 12550758539)) (node (lf 13893165191) (lf 129757338665068) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 1098975076840013872) (lf 16175145191) (lf 16175145191))) (node (node (lf 5301854223) (lf 3416479) (lf 5301854223) (lf 5301854223)) (node (lf 12953460909) (lf 7084369473998944649260) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297862) (lf 7010402333927667777544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 9002803831672416895012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1319067) (lf 1144021519279570988) (lf 1319067) (lf 1319067)) (node (lf 3825655849) (lf 100062001201206) (lf 3825655849) (lf 3825655849)) (node (lf 1777875) (lf 720657313769357326) (lf 1777875) (lf 1777875)) (node (lf 2023655) (lf 140750106214442) (lf 2023655) (lf 2023655))) (node (node (lf 100616656707719) (lf 954876383787122766) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819325087) (lf 954873078608461896) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 8707664924895688933396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248952513) (lf 8707800052675719594040) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1613957) (lf 3539279) (lf 1613957) (lf 1613957)) (node (lf 103915728511141) (lf 7379472340983537303592) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147913) (lf 1098994318561935396) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 1044936279357980728) (lf 16040960235) (lf 16040960235))) (node (node (lf 149538950479880) (lf 878294296917508126) (lf 149538950479880) (lf 149538950479880)) (node (lf 133603213598867) (lf 7379562415175108132908) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395977) (lf 1098966279136378888) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107185) (lf 936852087592583204) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302559) (lf 1080971125167358006) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 8855301948771138011194) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288981) (lf 846777894545326094) (lf 6510288981) (lf 6510288981)) (node (lf 16443580601) (lf 882808892869345328) (lf 16443580601) (lf 16443580601))) (node (node (lf 57727112241161) (lf 139651063988320) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691421881) (lf 8855392031758801862734) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990891) (lf 1153049057888632852) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 1071964476071067716) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 16040468647) (lf 837761894768394280) (lf 16040468647) (lf 16040468647)) (node (lf 8560262142083443753096) (lf 1044957720908464176) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016382146554406048989228) (lf 1062957274937262148) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 253975) (lf 1144021518340046878) (lf 253975) (lf 253975)) (node (lf 1387139474911428628) (lf 1080958476085723180) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 16107839688) (lf 6789194527430081380360) (lf 16107839688) (lf 16107839688)) (node (lf 141303419117745) (lf 1153018272770555942) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12953329823) (lf 1144021520219095098) (lf 12953329823) (lf 12953329823)) (node (lf 9224227824150619963546) (lf 1080966172667281466) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608356753915930) (lf 801728704534691860) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523833403) (lf 1153035865627951152) (lf 8523833403) (lf 8523833403))) (node (node (lf 101716705222823) (lf 7379472335485979164702) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197695665) (lf 122608164077576) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 1098968479770247204) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 8707908142365311565886) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 1153055660864077932) (lf 77978150488493595035746308)) (node (lf 8560118009301034123400) (lf 8855274911780210950174) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125907571875973) (lf 116010289201200) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 1071950180540858410) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269899) (lf 3408241) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 92365419806760) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 17181409375) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 8560036937906308562980) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080595979) (lf 878304193461829676) (lf 2080595979) (lf 2080595979)) (node (lf 135802102669479) (lf 864791189114060854) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 7674701293364533772296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958565) (lf 846774597889441834) (lf 958565) (lf 958565))) (node (node (lf 8412490009117514285188) (lf 109964249792584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575611) (lf 9371900858127027437632) (lf 12953575611) (lf 12953575611)) (node (lf 6241820749) (lf 6494019607249497178132) (lf 6241820749) (lf 6241820749)) (node (lf 141304358985967) (lf 9003074055346641010738) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 1080950779504328734) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 950356289404665892) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145189) (lf 855781796473192498) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671480967) (lf 3539325) (lf 10671480967) (lf 10671480967)) (node (lf 16174817457) (lf 7822239236948668891180) (lf 16174817457) (lf 16174817457)) (node (lf 8781650092016033906830) (lf 738678308946083848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913457) (lf 8707664933691781955620) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1548443) (lf 878307492667850806) (lf 1548443) (lf 1548443)) (node (lf 3825655849) (lf 8855364996966898057270) (lf 3825655849) (lf 3825655849)) (node (lf 1777815) (lf 792721504877281294) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 1153055656434892842) (lf 17114783975) (lf 17114783975))) (node (node (lf 127005875298439) (lf 116554675683363) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114325175) (lf 1144024264971386952) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 7010591491709087449108) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 9003074058645175894072) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3490133) (lf 1105927) (lf 1105927)) (node (lf 130304812916909) (lf 774711501327269928) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668906181) (lf 1004399485067329574) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 104466222415934) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013707411) (lf 878304192522305566) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376418857106) (lf 864785692898099244) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510223437) (lf 6789140484234552836104) (lf 6510223437) (lf 6510223437)) (node (lf 141303419363537) (lf 1098981674178215972) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10551960982613777399822) (lf 878307492936286266) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105016045559987) (lf 900822186498523194) (lf 105016045559987) (lf 105016045559987)) (node (lf 794713) (lf 140750105985038) (lf 794713) (lf 794713)) (node (lf 17248755897) (lf 1071960077219250224) (lf 17248755897) (lf 17248755897))) (node (node (lf 31338833158153) (lf 6715371534432717832222) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691389089) (lf 1144030862041153620) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990819) (lf 747687708834709540) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 1071971073140834384) (lf 3490073) (lf 3490073)))) (node (node (node (lf 73733) (lf 3195235) (lf 73733) (lf 73733)) (node (lf 12819194023) (lf 9371783751342576058408) (lf 12819194023) (lf 12819194023)) (node (lf 5167996939) (lf 140752455073840) (lf 5167996939) (lf 5167996939)) (node (lf 1080994218402152620) (lf 1062963872007028816) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12282159251) (lf 837761900606865448) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796967) (lf 8855364991469339918380) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728707) (lf 1153018270757289992) (lf 1728707) (lf 1728707)) (node (lf 9445818464107209818288) (lf 8560118003799113007142) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 319523) (lf 107215269232704) (lf 319523) (lf 319523)) (node (lf 12953559227) (lf 7600959383852160712768) (lf 12953559227) (lf 12953559227)) (node (lf 2056413) (lf 882793497827508244) (lf 2056413) (lf 2056413)) (node (lf 16846315707) (lf 8781713125362212110384) (lf 16846315707) (lf 16846315707))) (node (node (lf 128105521160359) (lf 774706003769131038) (lf 128105521160359) (lf 128105521160359)) (node (lf 9445602264933595545776) (lf 122606285127700) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638241445) (lf 801732003874881574) (lf 15638241445) (lf 15638241445)) (node (lf 3424553) (lf 1153051259730493502) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 10994736881380184383522) (lf 7600923336363444011038) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8412670170696942895236) (lf 122607895838776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 828759099197292592) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3539313) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446957) (lf 8855364989270316662824) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858300615) (lf 1062965524495695952) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734831) (lf 846770199440212004) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269899) (lf 107213927055404) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 8855301946572114755638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680007) (lf 8560226073697495678984) (lf 680007) (lf 680007)) (node (lf 134706416615636) (lf 1153022671085568042) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10846928731713944436742) (lf 116553870311459) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115691372703) (lf 954873077803089992) (lf 106115691372703) (lf 106115691372703)) (node (lf 794719) (lf 6567833605142233874452) (lf 794719) (lf 794719)) (node (lf 9445881521099734106334) (lf 936852088934760504) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 4630683653) (lf 4630683653)) (node (lf 1351139265060642858) (lf 8855392005370522796062) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 99135164195684672269221896) (lf 950360687451242532) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145129) (lf 1062947379332612146) (lf 16175145129) (lf 16175145129))) (node (node (lf 3288457225) (lf 3441023) (lf 3288457225) (lf 3288457225)) (node (lf 1080969475564863656) (lf 7084387488397454164012) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62127843434573) (lf 801728703729385480) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722499121) (lf 7010591500505180471332) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1548449) (lf 954870335600754742) (lf 1548449) (lf 1548449)) (node (lf 4362543145) (lf 1080963973644025910) (lf 4362543145) (lf 4362543145)) (node (lf 1827015) (lf 936836692953399310) (lf 1827015) (lf 1827015)) (node (lf 16577896681) (lf 9002812845468741419056) (lf 16577896681) (lf 16577896681))) (node (node (lf 31338833174565) (lf 1080980471888609364) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 1080977167783411788) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 855787293226024980) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 936853188714823742) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 9597689991) (lf 9597689991)) (node (lf 15906349229) (lf 7084369471799921393704) (lf 15906349229) (lf 15906349229)) (node (lf 119311039013001) (lf 116011094589482) (lf 119311039013001) (lf 119311039013001)) (node (lf 15772246187) (lf 129754989854828) (lf 15772246187) (lf 15772246187))) (node (node (lf 5704425491) (lf 107212987531294) (lf 5704425491) (lf 5704425491)) (node (lf 7852204083) (lf 7600959372857044434988) (lf 7852204083) (lf 7852204083)) (node (lf 7583965257) (lf 1153011673687425032) (lf 7583965257) (lf 7583965257)) (node (lf 132507057856721) (lf 9003074047650059616292) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 105014166282391) (lf 954870335869190202) (lf 105014166282391) (lf 105014166282391)) (node (lf 138001394393267) (lf 102261024456762) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777865) (lf 8781587005880947834894) (lf 1777865) (lf 1777865)) (node (lf 1153056760913395896) (lf 8560145030894435418160) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 57728186064937) (lf 756691603917439006) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197744801) (lf 122606285029384) (lf 141300197744801) (lf 141300197744801)) (node (lf 7315726437) (lf 828752502127525924) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 1071984267280367720) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4899282953) (lf 3211625) (lf 4899282953) (lf 4899282953)) (node (lf 16040583339) (lf 7822284270745919422504) (lf 16040583339) (lf 16040583339)) (node (lf 44535388921925) (lf 1044957721445335096) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957302001836) (lf 1062977066146562152) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 819742003734659206) (lf 900827139132686376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93696104730989123407855654) (lf 9371900847131911159852) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 846777894142672904) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 1044938478783889446) (lf 7852679219) (lf 7852679219))) (node (node (lf 1368227) (lf 954870336271843392) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 9371846814931498893376) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 1071944682177413140) (lf 1826971) (lf 1826971)) (node (lf 208915397509228) (lf 1153055656837546032) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 128104984289445) (lf 7084369466302363254814) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602263833815416992) (lf 116011094409236) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16443547845) (lf 1044926383753330726) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 9003074065242245660740) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 9371810767442782191646) (lf 11611234443) (lf 11611234443)) (node (lf 13893181639) (lf 116012436684880) (lf 13893181639) (lf 13893181639)) (node (lf 108807456308923179341512744) (lf 936845490254381104) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11543855236) (lf 3187075) (lf 11543855236) (lf 11543855236)) (node (lf 7583703081) (lf 1080956277062631464) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967695) (lf 140753327874156) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 6789194542823244169252) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550660251) (lf 94568939520044) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651826838) (lf 900819987475267638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974919) (lf 1153035862943596552) (lf 974919) (lf 974919)) (node (lf 8523800631) (lf 1044938479052324906) (lf 8523800631) (lf 8523800631))) (node (node (lf 10847144912192639614982) (lf 10939531340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140200686117023) (lf 7822347338732888768584) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827023) (lf 9002803822876323872788) (lf 1827023) (lf 1827023)) (node (lf 9408965512754617893054) (lf 1098981675520393272) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3539277) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 9372026940224896368670) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 950373881590972452) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 103366442352696) (lf 7449976939) (lf 7449976939))) (node (node (lf 149536802717704) (lf 107212987195422) (lf 149536802717704) (lf 149536802717704)) (node (lf 7718002739) (lf 7822257251347178405932) (lf 7718002739) (lf 7718002739)) (node (lf 5436465225) (lf 882793497022201864) (lf 5436465225) (lf 5436465225)) (node (lf 13577312604388730732592) (lf 9002839860469435924516) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1810581) (lf 107214598307894) (lf 1810581) (lf 1810581)) (node (lf 12953526441) (lf 864793388137316410) (lf 12953526441) (lf 12953526441)) (node (lf 1630359) (lf 846766899428884494) (lf 1630359) (lf 1630359)) (node (lf 16577798329) (lf 8560118009296671146032) (lf 16577798329) (lf 16577798329))) (node (node (lf 26940786663433) (lf 131952334995552) (lf 26940786663433) (lf 26940786663433)) (node (lf 175926223028280) (lf 131948912312396) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925351) (lf 1098981673104474132) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 140750240579646) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 11879669903) (lf 8855256902879259574312) (lf 11879669903) (lf 11879669903)) (node (lf 7969930299079227113608) (lf 116011094638640) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584194637) (lf 936853186835775550) (lf 7584194637) (lf 7584194637))) (node (node (lf 14295408787) (lf 107212987695134) (lf 14295408787) (lf 14295408787)) (node (lf 3825508373) (lf 9371846803936382615596) (lf 3825508373) (lf 3825508373)) (node (lf 14027440328) (lf 8560036922513145774088) (lf 14027440328) (lf 14027440328)) (node (lf 132507057660081) (lf 6789194543922755797030) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8191210140627843104918) (lf 107214866743354) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138001260109995) (lf 8855364999165921312826) (lf 138001260109995) (lf 138001260109995)) (node (lf 680011) (lf 738678309751390228) (lf 680011) (lf 680011)) (node (lf 2056315) (lf 8707746005082144538672) (lf 2056315) (lf 2056315))) (node (node (lf 97318121824421) (lf 9371702681051725103134) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557105825) (lf 950356287525617672) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852630117) (lf 936838893184614436) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 140753327587436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 109960357789828) (lf 3178861) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040386703) (lf 900812289551695912) (lf 16040386703) (lf 16040386703)) (node (lf 100344827939109294114947140) (lf 116012436914256) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438291535) (lf 1071986464424575084) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1261038683465875464) (lf 954870334661230632) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 105015777091763) (lf 7084387493895012302902) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704738771141) (lf 855787292420718600) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 1153035864956862502) (lf 16443662515) (lf 16443662515))) (node (node (lf 3020234789) (lf 1080971125838446656) (lf 3020234789) (lf 3020234789)) (node (lf 35738356211743) (lf 1080969471202000960) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 6493992585651732906004) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 9002839868166017318962) (lf 2089087) (lf 2089087))) (node (node (lf 101716705222793) (lf 819742000042917918) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630403) (lf 90170691575844) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 792727003643379754) (lf 7449944167) (lf 7449944167)) (node (lf 3244337) (lf 8781713142954398154832) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 1153052362060709992) (lf 90119)) (node (lf 8560118009301034123428) (lf 837756397210255390) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115941660810297348) (lf 122606687879206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 936842191719497770) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3244399) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176731369614) (lf 9371846801737359360040) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12249124504285802504260) (lf 134154580099188) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13503584176538450182222) (lf 6789149506826970382372) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1261056277933621256) (lf 819749701120606252) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 105015777091735) (lf 8855274924974350483510) (lf 105015777091735) (lf 105015777091735)) (node (lf 8117540287063797563540) (lf 1071960074534895624) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 8560081977201117233194) (lf 2007157) (lf 2007157))) (node (node (lf 125905424130181) (lf 109957605818403) (lf 125905424130181) (lf 125905424130181)) (node (lf 69823216705567) (lf 9371873836529263165504) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321749) (lf 9002749779680795328532) (lf 6510321749) (lf 6510321749)) (node (lf 14093884494345342271550) (lf 140750106279986) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 15772115115) (lf 9371846796239801221150) (lf 15772115115) (lf 15772115115)) (node (lf 15503777927) (lf 17181597856) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404841) (lf 140749300826160) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671480971) (lf 3441021) (lf 10671480971) (lf 10671480971)) (node (lf 16174686381) (lf 7379517379178834346028) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 7674485120582419595272) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 1153018272636338212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12684894363) (lf 837769597188259894) (lf 12684894363) (lf 12684894363)) (node (lf 466999) (lf 1080963973643862070) (lf 466999) (lf 466999)) (node (lf 1827033) (lf 738678309348737038) (lf 1827033) (lf 1827033)) (node (lf 2023607) (lf 1153035865225297962) (lf 2023607) (lf 2023607))) (node (node (lf 12282290311) (lf 113262784675918) (lf 12282290311) (lf 12282290311)) (node (lf 17114325179) (lf 8855392028460266979400) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457348696) (lf 9002812830075578630164) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304291786944) (lf 1153035866164822072) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 11074183301) (lf 11074183301)) (node (lf 11879686309) (lf 774711499985092648) (lf 11879686309) (lf 11879686309)) (node (lf 119311039013061) (lf 1099000915631702052) (lf 119311039013061) (lf 119311039013061)) (node (lf 16846266603) (lf 1062950677867495480) (lf 16846266603) (lf 16846266603))) (node (node (lf 1204243) (lf 819744752982736926) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 864785691555921964) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843418185) (lf 140748226887688) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363561) (lf 1044938478649671716) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 34636696870927) (lf 1144014371850010678) (lf 34636696870927) (lf 34636696870927)) (node (lf 11584834533905444192282) (lf 9371810782835944980538) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 5973385289) (lf 936852086116188174) (lf 5973385289) (lf 5973385289)) (node (lf 16443449529) (lf 936852088397889584) (lf 16443449529) (lf 16443449529))) (node (node (lf 31339370061861) (lf 1144046257687216240) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691421873) (lf 1080977167783559246) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925315) (lf 9003074038853966594068) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 140750643232836) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819243151) (lf 7822257249148155150376) (lf 12819243151) (lf 12819243151)) (node (lf 1663051) (lf 1062972119417978928) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 1098986071956291652) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 450583) (lf 774711505823563816) (lf 450583) (lf 450583)) (node (lf 1387172460663029780) (lf 1144008871808434220) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1728595) (lf 846773496096096264) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 6789203551122010554406) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12886220958) (lf 900825489529700416) (lf 12886220958) (lf 12886220958)) (node (lf 9224218816401005428890) (lf 1144016568389992506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827037) (lf 828750302298963988) (lf 1827037) (lf 1827037)) (node (lf 17114816755) (lf 8707908134668730171440) (lf 17114816755) (lf 17114816755))) (node (node (lf 97318121824393) (lf 774706002426953758) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695649) (lf 1044951121154342920) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906709733) (lf 140748495519780) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 8781695118660283990078) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 8560118009301034107016) (lf 9371783745845017919518) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1026937276696404162) (lf 122607358967856) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781927) (lf 1098971778305130538) (lf 16577781927) (lf 16577781927))) (node (node (lf 1400971) (lf 3457393) (lf 1400971) (lf 1400971)) (node (lf 35737416605737) (lf 1080956277062467624) (lf 35737416605737) (lf 35737416605737)) (node (lf 100948774286038799349235726) (lf 17181696188) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735783) (lf 1153012775078117412) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3959676955) (lf 864785697394393132) (lf 3959676955) (lf 3959676955)) (node (lf 105015642841255) (lf 7600923349557583544374) (lf 105015642841255) (lf 105015642841255)) (node (lf 729159) (lf 9002866866674037407752) (lf 729159) (lf 729159)) (node (lf 958549) (lf 8707664936990316838954) (lf 958549) (lf 958549))) (node (node (lf 1026913085091496068) (lf 1080973874818842696) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691405471) (lf 1080969471202164800) (lf 106115691405471) (lf 106115691405471)) (node (lf 761941) (lf 846770198366470164) (lf 761941) (lf 761941)) (node (lf 141304358953151) (lf 1153051258925187122) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 1144001175227039774) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120437257) (lf 1004399484933111844) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 882803394237464626) (lf 15638241481) (lf 15638241481))) (node (node (lf 13892706439) (lf 3359103) (lf 13892706439) (lf 13892706439)) (node (lf 106114751766697) (lf 819749696624312364) (lf 106114751766697) (lf 106114751766697)) (node (lf 1712209) (lf 747685508200841224) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 9002812838871671652388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1319061) (lf 900827140072210486) (lf 1319061) (lf 1319061)) (node (lf 4362543145) (lf 954863183003811894) (lf 4362543145) (lf 4362543145)) (node (lf 1728711) (lf 801728704132038670) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 6789203556619568693296) (lf 17114783927) (lf 17114783927))) (node (node (lf 8486322021408760414342) (lf 116559172075604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551833759) (lf 9372026963314640552008) (lf 140200551833759) (lf 140200551833759)) (node (lf 876647) (lf 8707691946493453205524) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 1153051259327840312) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3539285) (lf 1006706695) (lf 1006706695)) (node (lf 15906250925) (lf 8855211866882985787432) (lf 15906250925) (lf 15906250925)) (node (lf 119310502109321) (lf 116011094556710) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 107764757299268) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 864780749256523806) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 8855301941074556616748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965261) (lf 846766899026231304) (lf 7583965261) (lf 7583965261)) (node (lf 141303419363505) (lf 140750106165284) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10551960982613777367054) (lf 900827140340645946) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105016045559979) (lf 8855337977568157040698) (lf 105016045559979) (lf 105016045559979)) (node (lf 729161) (lf 8781505941087655018510) (lf 729161) (lf 729161)) (node (lf 15638143161) (lf 1098981674983522352) (lf 15638143161) (lf 15638143161))) (node (node (lf 57728185999397) (lf 6862945487022662680606) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197744825) (lf 9372026969911710318676) (lf 141300197744825) (lf 141300197744825)) (node (lf 1597603) (lf 765702107344224292) (lf 1597603) (lf 1597603)) (node (lf 3522841) (lf 1098992670905106512) (lf 3522841) (lf 3522841)))) (node (node (node (lf 335881) (lf 3309923) (lf 335881) (lf 335881)) (node (lf 11476983951) (lf 7379562412976084877352) (lf 11476983951) (lf 11476983951)) (node (lf 15772278987) (lf 140752455090226) (lf 15772278987) (lf 15772278987)) (node (lf 1080994218402152620) (lf 1071971071261786192) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671546503) (lf 878304193193394216) (lf 10671546503) (lf 10671546503)) (node (lf 34638441930791) (lf 9371873825534146887724) (lf 34638441930791) (lf 34638441930791)) (node (lf 1990867) (lf 846774595607740424) (lf 1990867) (lf 1990867)) (node (lf 9445818464106941382832) (lf 1153022670817132582) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 352291) (lf 927847081589604387) (lf 352291) (lf 352291)) (node (lf 12685107373) (lf 7822320312737077985344) (lf 12685107373) (lf 12685107373)) (node (lf 1810587) (lf 936836693356052500) (lf 1810587) (lf 1810587)) (node (lf 16846250171) (lf 9003074054247129382960) (lf 16846250171) (lf 16846250171))) (node (node (lf 128104447402121) (lf 8855211861385427648542) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933595545760) (lf 950349691261059092) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443613413) (lf 828753601639153702) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 1153052359242137662) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 10994736873683535806474) (lf 7822284265248361283614) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1026937276495052932) (lf 14161510560) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129453998121) (lf 103365905481776) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624500363) (lf 3424627) (lf 13624500363) (lf 13624500363)) (node (lf 7583703085) (lf 954855486422417448) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967755) (lf 1071972723750453328) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 9002776810074652622884) (lf 16175194319) (lf 16175194319))) (node (node (lf 1532059) (lf 927848737165393964) (lf 1532059) (lf 1532059)) (node (lf 9076653869361651925158) (lf 9371810780636921724982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974931) (lf 8707800026287440527368) (lf 974931) (lf 974931)) (node (lf 2023543) (lf 855787294702420010) (lf 2023543) (lf 2023543))) (node (node (lf 10847144912192706764834) (lf 116559171977292) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 140200686117047) (lf 109957605851208) (lf 140200686117047) (lf 140200686117047)) (node (lf 778319) (lf 6789194534027151147028) (lf 778319) (lf 778319)) (node (lf 9445881521099733975230) (lf 1044938479991849016) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 11879686315) (lf 9371900839435329765406) (lf 11879686315) (lf 11879686315)) (node (lf 99135754527527676485877768) (lf 1004403882979688484) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 1071954578587369522) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5435940873) (lf 3473791) (lf 5435940873) (lf 5435940873)) (node (lf 1466419) (lf 7379535393577343860780) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 828750301493657608) (lf 5436465229) (lf 5436465229)) (node (lf 62129454063665) (lf 7674674287159932289060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1810593) (lf 100062001020963) (lf 1810593) (lf 1810593)) (node (lf 106115288719529) (lf 1144014369366736950) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023647) (lf 1062937482520002574) (lf 2023647) (lf 2023647)) (node (lf 16577896633) (lf 1153019372953288752) (lf 16577896633) (lf 16577896633))) (node (node (lf 22542605918217) (lf 1144030864524427348) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356228145) (lf 116554675683404) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990885) (lf 936852086518841364) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 1044939579771912254) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488486564) (lf 819747496258879528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035209) (lf 122608164356138) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 130854501482606) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704425491) (lf 927848736225869854) (lf 5704425491) (lf 5704425491)) (node (lf 3422855189) (lf 7822320301741961707564) (lf 3422855189) (lf 3422855189)) (node (lf 7584096337) (lf 6494001586253917896712) (lf 7584096337) (lf 7584096337)) (node (lf 132507057856689) (lf 1153051257985663012) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 105014166282383) (lf 102261024309283) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399583387) (lf 1080966172667117626) (lf 103916399583387) (lf 103916399583387)) (node (lf 761931) (lf 1153035863346249742) (lf 761931) (lf 761931)) (node (lf 1108019664322756792) (lf 8707718983484380266544) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 57727649128457) (lf 7822176178857304195102) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115557171377) (lf 950349690455752712) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852597349) (lf 103365100175396) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 140753059151976) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110512261111943) (lf 3228009) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040419471) (lf 864783493874843688) (lf 16040419471) (lf 16040419471)) (node (lf 59928551710789) (lf 1099000916973879352) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 1071984265401319528) (lf 1957999) (lf 1957999))) (node (node (lf 3825393673) (lf 92369916100648) (lf 3825393673) (lf 3825393673)) (node (lf 93696104730989123407855638) (lf 1080958476085887020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 7674674271766769500168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111830139851395719213236274) (lf 1062952877293404198) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1400995) (lf 105564055797824) (lf 1400995) (lf 1400995)) (node (lf 35738356244535) (lf 927847081589702720) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728715) (lf 1098966279941685268) (lf 1728715) (lf 1728715)) (node (lf 208915397509212) (lf 846777896961245234) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 101716168319113) (lf 7379517371482252951582) (lf 101716168319113) (lf 101716168319113)) (node (lf 1597507) (lf 122608164175892) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 1062940782262845478) (lf 16443547813) (lf 16443547813)) (node (lf 3326251) (lf 8707908152260916215888) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 7600959365160463040542) (lf 15772000427) (lf 15772000427)) (node (lf 15503794375) (lf 122609506451536) (lf 15503794375) (lf 15503794375)) (node (lf 13282128667113555558440) (lf 1044931881311469616) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 7583834161) (lf 1144006672785342504) (lf 7583834161) (lf 7583834161)) (node (lf 131405532717255) (lf 140753462091886) (lf 131405532717255) (lf 131405532717255)) (node (lf 17114718415) (lf 846773497975144484) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627475) (lf 107213927219244) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 9371846809433940754486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 1153049057083326472) (lf 581655) (lf 581655)) (node (lf 7986798647) (lf 1062952877561839658) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282306727) (lf 13087014988) (lf 12282306727) (lf 12282306727)) (node (lf 12819325111) (lf 927851480844189768) (lf 12819325111) (lf 12819325111)) (node (lf 2089183) (lf 1153018271562596372) (lf 2089183) (lf 2089183)) (node (lf 17249067249) (lf 140750106329144) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 12684992683) (lf 6715389554328785485864) (lf 12684992683) (lf 12684992683)) (node (lf 110514274869385) (lf 1004417077119418404) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 855785095008075832) (lf 7315742763) (lf 7315742763))) (node (node (lf 149538950201352) (lf 107214597963811) (lf 149538950201352) (lf 149538950201352)) (node (lf 102816619585683) (lf 837764095133827116) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192783) (lf 936836692550746120) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 1153022670682914852) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14832607381) (lf 1080963973643681827) (lf 14832607381) (lf 14832607381)) (node (lf 105565532897448) (lf 7600923351756606799930) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023575) (lf 846770197963816974) (lf 2023575) (lf 2023575)) (node (lf 17248985321) (lf 8707691961886615994416) (lf 17248985321) (lf 17248985321))) (node (node (lf 57727649128487) (lf 131948912312387) (lf 57727649128487) (lf 57727649128487)) (node (lf 175926223028272) (lf 139646433230924) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990887) (lf 140750106034196) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 936856487249707076) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 16040468651) (lf 9371765736944066543656) (lf 16040468651) (lf 16040468651)) (node (lf 8560226109437932765320) (lf 122608164405296) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584194605) (lf 1044939577892864062) (lf 7584194605) (lf 7584194605))) (node (node (lf 14295408773) (lf 1080953531370700830) (lf 14295408773) (lf 14295408773)) (node (lf 7852204069) (lf 927836086473424940) (lf 7852204069) (lf 7852204069)) (node (lf 131955422773448) (lf 1153012773199069192) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419314385) (lf 846773498109362214) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 8191210140627843104910) (lf 1080966176089964602) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7010609527555859234970) (lf 954865382027067450) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007691) (lf 747685509006147604) (lf 1007691) (lf 1007691)) (node (lf 1040507) (lf 8560226095687728234544) (lf 1040507) (lf 1040507))) (node (node (lf 101716168335525) (lf 6715389548831227346974) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197728433) (lf 1004399483054063624) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693637) (lf 1044925284241702948) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 140753461805166) (lf 3195173) (lf 3195173)))) (node (node (node (lf 900812293645844612) (lf 3195245) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040583311) (lf 7600959370658021179432) (lf 16040583311) (lf 16040583311)) (node (lf 12249052440094493458500) (lf 122609506680912) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13503584177088541573222) (lf 1099008062188847212) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1261056275651919880) (lf 92369916264488) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 101717107957927) (lf 7379535399074901999670) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307415701) (lf 882808890184990728) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846348531) (lf 1153049059096592422) (lf 16846348531) (lf 16846348531))) (node (node (lf 6778363941) (lf 1144019869408149568) (lf 6778363941) (lf 6778363941)) (node (lf 69823350956087) (lf 1144019866924712000) (lf 69823350956087) (lf 69823350956087)) (node (lf 1663131) (lf 6567779561946705330196) (lf 1663131) (lf 1663131)) (node (lf 69826975227967) (lf 1153022671622438962) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 128105521225897) (lf 8855256897381701435422) (lf 128105521225897) (lf 128105521225897)) (node (lf 1663171) (lf 116009483894820) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 801734202898137130) (lf 7047274535) (lf 7047274535)) (node (lf 3326257) (lf 1153051260938453072) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 548871) (lf 3359031) (lf 1153055660595642472) (lf 548871)) (node (lf 8560081976655523119240) (lf 7822257243650597011486) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125908377215173) (lf 116009886548010) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 1044928582776586282) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885902347) (lf 3342703) (lf 2885902347) (lf 2885902347)) (node (lf 1071961176731336846) (lf 927833887450169384) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1695823) (lf 17181409363) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 846768000416923684) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269787) (lf 878301994438541356) (lf 1269787) (lf 1269787)) (node (lf 135802505339063) (lf 9371783759039157452854) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 1098981672299167752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958579) (lf 9002803834970951778346) (lf 958579) (lf 958579))) (node (node (lf 774711505958748292) (lf 109962102308936) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216672799) (lf 954868680561950784) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 1153011674492731412) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 1153025970157371442) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 954849988058906654) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8486430125394151096454) (lf 17181696160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 828760198708920370) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124955787) (lf 3473789) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953460905) (lf 819749695282135084) (lf 12953460905) (lf 12953460905)) (node (lf 8781650092566125297806) (lf 720657313366704136) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946225) (lf 6789203550022498926628) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269909) (lf 878304194132918326) (lf 1269909) (lf 1269909)) (node (lf 35737953558569) (lf 1144014369366573110) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777863) (lf 747685508603494414) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 9003074050948594499626) (lf 17114783987) (lf 17114783987))) (node (node (lf 15503646887) (lf 1080977173353726030) (lf 15503646887) (lf 15503646887)) (node (lf 140200551866527) (lf 9371900862525073948744) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457348688) (lf 1153019371074240532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 8707908139066776682552) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 7600833269868454576168) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035269) (lf 140752454975524) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 1098979474886524984) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422724115) (lf 878301993499017246) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376620322978) (lf 7600923344060025405484) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5436448841) (lf 6125057697579801018376) (lf 5436448841) (lf 5436448841)) (node (lf 132507192074449) (lf 1062952877159186468) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960965571011592206) (lf 1144021519950659638) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11585104751532957909034) (lf 7600959380553625829434) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 729173) (lf 1044938477173276686) (lf 729173) (lf 729173)) (node (lf 17248887001) (lf 1044938479454978096) (lf 17248887001) (lf 17248887001))) (node (node (lf 26940786647049) (lf 1144046259834699888) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744829) (lf 1144027563506270286) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925283) (lf 1153051256911921172) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 1044949475376562256) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 16040583345) (lf 837761896110571560) (lf 16040583345) (lf 16040583345)) (node (lf 5302231115) (lf 1071972721602969648) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823917) (lf 140750643003460) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691241495) (lf 878296496611885096) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 7822347323339725979692) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 7674638242969750470664) (lf 696403) (lf 696403)) (node (lf 9445818464107210014896) (lf 846777896155938854) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1335331) (lf 900827140743299136) (lf 1335331) (lf 1335331)) (node (lf 9224227823600260169882) (lf 9372026955618059157562) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810643) (lf 103364831641620) (lf 1810643) (lf 1810643)) (node (lf 17114816747) (lf 8781695110963702595632) (lf 17114816747) (lf 17114816747))) (node (node (lf 128104984289447) (lf 7600833264370896437278) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197630113) (lf 1044957718224109576) (lf 141300197630113) (lf 141300197630113)) (node (lf 16443580645) (lf 765703206855852070) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 1153049060707205182) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 7379562407478526738462) (lf 1400875) (lf 1400875)) (node (lf 954873085387358340) (lf 116010423418930) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15503777959) (lf 140748898172970) (lf 15503777959) (lf 15503777959))) (node (node (lf 1663115) (lf 3482023) (lf 1663115) (lf 1663115)) (node (lf 3288703017) (lf 1144006672785178664) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465358) (lf 140752455188542) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 6567806592340562624548) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302683) (lf 878307491996762156) (lf 1302683) (lf 1302683)) (node (lf 135802505322675) (lf 7822284278442500816950) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 1153025967338799112) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 846777896424374314) (lf 16443662549) (lf 16443662549))) (node (node (lf 1026915284114751620) (lf 1144024269602144328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200686117051) (lf 1144019866924875840) (lf 140200686117051) (lf 140200686117051)) (node (lf 761933) (lf 8707628896098669903892) (lf 761933) (lf 761933)) (node (lf 141304358887615) (lf 1153055656971763762) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 927828391100006430) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 950357388916310052) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 936846589766008882) (lf 15638241449) (lf 15638241449))) (node (node (lf 13892837519) (lf 3383707) (lf 13892837519) (lf 13892837519)) (node (lf 132503030833321) (lf 8855256905078282829868) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535523156041) (lf 765699906710355976) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695761) (lf 1153019372147982372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12684894357) (lf 107214598144054) (lf 12684894357) (lf 12684894357)) (node (lf 532537) (lf 8855392018564662329398) (lf 532537) (lf 532537)) (node (lf 2023635) (lf 103364831592462) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 846774598292095024) (lf 16577781943) (lf 16577781943))) (node (node (lf 1384489) (lf 116554675683395) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 954876376337989708) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 9002839851673342902292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 1153055657374416952) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 12684992677) (lf 9371720700947792756776) (lf 12684992677) (lf 12684992677)) (node (lf 128106595131529) (lf 950373881725190182) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 114361827065936) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825623077) (lf 9371810775139363586092) (lf 3825623077) (lf 3825623077)) (node (lf 62128917192777) (lf 7674584199774221926408) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 1153025969217847332) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86441664369572064459407374) (lf 107214866579514) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001528627387) (lf 9371846811632964010042) (lf 138001528627387) (lf 138001528627387)) (node (lf 14564368585) (lf 1153025967741452302) (lf 14564368585) (lf 14564368585)) (node (lf 1153056760913527000) (lf 140750106263600) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 57727112224777) (lf 7084306415907579953182) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691323553) (lf 1144046255204073568) (lf 106115691323553) (lf 106115691323553)) (node (lf 8929278100447367282850) (lf 792723705108496420) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 140751448539216) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598025) (lf 3342691) (lf 598025) (lf 598025)) (node (lf 16040419495) (lf 864783492532666408) (lf 16040419495) (lf 16040419495)) (node (lf 13893197963) (lf 122608164470840) (lf 13893197963) (lf 13893197963)) (node (lf 131957302050988) (lf 1098992669026058320) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 12282224791) (lf 864783498371137576) (lf 12282224791) (lf 12282224791)) (node (lf 34638307680295) (lf 954857685445673004) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 7674647250169005228040) (lf 1728659) (lf 1728659)) (node (lf 9445818463007429755056) (lf 882808892198256678) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 417827) (lf 927848738507571264) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 900825485033406528) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1044923084413141012) (lf 1827019) (lf 1827019)) (node (lf 1144052310303654074) (lf 1153051258790969392) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 101716705222821) (lf 9371720695450234617886) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933595480224) (lf 1004392886789505044) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906676933) (lf 103365234393126) (lf 15906676933) (lf 15906676933)) (node (lf 3195179) (lf 1153055657777070142) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1138823) (lf 1138823)) (node (lf 10994736881380117200906) (lf 864777996316704798) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1630279) (lf 14966816928) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 855780696961564720) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1417355) (lf 3252619) (lf 1417355) (lf 1417355)) (node (lf 4362477609) (lf 8855392010868080934952) (lf 4362477609) (lf 4362477609)) (node (lf 114912858300559) (lf 140751650029648) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718443) (lf 1153014974101405732) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671579283) (lf 954857689941966892) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925142) (lf 7600959378354602573878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 679959) (lf 8781587002582412951560) (lf 679959) (lf 679959)) (node (lf 8523800691) (lf 882808892466692138) (lf 8523800691) (lf 8523800691))) (node (node (lf 10847144904496058220550) (lf 116553870311491) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953575583) (lf 1080973869248512072) (lf 12953575583) (lf 12953575583)) (node (lf 1040479) (lf 846773496901402644) (lf 1040479) (lf 1040479)) (node (lf 9445881521099197104318) (lf 1062952878501363768) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1122437) (lf 3440973) (lf 1122437) (lf 1122437)) (node (lf 103915460059301) (lf 1080950779504492574) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135754527527676485861384) (lf 116011094540324) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638012073) (lf 1098976176351641650) (lf 15638012073) (lf 15638012073))) (node (node (lf 5436219407) (lf 3506559) (lf 5436219407) (lf 5436219407)) (node (lf 3959873587) (lf 837764093791649836) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412361) (lf 103364831543304) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 8560118002699601379364) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14832607393) (lf 100066497658934) (lf 14832607393) (lf 14832607393)) (node (lf 12953526455) (lf 9372026953419035902006) (lf 12953526455) (lf 12953526455)) (node (lf 1826967) (lf 1071944681774759950) (lf 1826967) (lf 1826967)) (node (lf 17249001705) (lf 846777896827027504) (lf 17249001705) (lf 17249001705))) (node (node (lf 57727112241189) (lf 1144030866671910996) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047669808) (lf 1080980466318344268) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 1044938477575929876) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1062953978281427006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 11208302727) (lf 11208302727)) (node (lf 11879669927) (lf 7822239234749645635624) (lf 11879669927) (lf 11879669927)) (node (lf 128107668906121) (lf 950360688256548912) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 134153036365940) (lf 1941613) (lf 1941613))) (node (node (lf 5704425477) (lf 954870333990141982) (lf 5704425477) (lf 5704425477)) (node (lf 7852154917) (lf 900814489917128748) (lf 7852154917) (lf 7852154917)) (node (lf 132505178595529) (lf 846767998537875464) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347153) (lf 1153055656032239652) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 105014031999119) (lf 102265520914490) (lf 105014031999119) (lf 105014031999119)) (node (lf 138001394393259) (lf 1144016568389828666) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007709) (lf 1153049057485979662) (lf 1007709) (lf 1007709)) (node (lf 1153056760108089528) (lf 8781505959779352690736) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 57728185999369) (lf 756691605259616286) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115557171361) (lf 1004392885984198664) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258181) (lf 855774099891798052) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 1071986466303623276) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261111941) (lf 3309929) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819161231) (lf 8855301938875533361192) (lf 12819161231) (lf 12819161231)) (node (lf 59928820162629) (lf 122608298721342) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574799) (lf 1099005863165591656) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3825377289) (lf 107213658619944) (lf 3825377289) (lf 3825377289)) (node (lf 93696104703966975552176150) (lf 1144008871808598060) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762089264516544363790356) (lf 8560117987306438590472) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 1071960076548161574) (lf 16577896691) (lf 16577896691))) (node (node (lf 1466531) (lf 107215269396544) (lf 1466531) (lf 1466531)) (node (lf 35738356244511) (lf 954868679756578880) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 140748226986004) (lf 2056403) (lf 2056403)) (node (lf 208915397443676) (lf 7010591508201761865778) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 128105521160357) (lf 819741998700740638) (lf 128105521160357) (lf 128105521160357)) (node (lf 565315) (lf 1099000914557960212) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1098969579281874982) (lf 15369543845) (lf 15369543845)) (node (lf 3506477) (lf 8781695128555888640080) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 102815948431499) (lf 7822320294045380313118) (lf 102815948431499) (lf 102815948431499)) (node (lf 13490512007) (lf 127558315409512) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960348811304) (lf 1062946279820984368) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5301723147) (lf 3375485) (lf 5301723147) (lf 5301723147)) (node (lf 11216124835161333661736) (lf 9372026945722454507560) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 113813078204559) (lf 720654014831771656) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762366017742) (lf 7674638258362913259556) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12550627467) (lf 1080971124496269356) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 927841584031563830) (lf 1515577) (lf 1515577)) (node (lf 974871) (lf 1153051256106614792) (lf 974871) (lf 974871)) (node (lf 2023667) (lf 1071960076816597034) (lf 2023667) (lf 2023667))) (node (node (lf 11342766215) (lf 131954482479180) (lf 11342766215) (lf 11342766215)) (node (lf 105015911309471) (lf 8855365006862502707272) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826975) (lf 6789203541226405904404) (lf 1826975) (lf 1826975)) (node (lf 17249067201) (lf 1153025970560024632) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1220741) (lf 3440975) (lf 1220741) (lf 1220741)) (node (lf 130304812884139) (lf 6862963506918730334248) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107132035271) (lf 1044951123033391140) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960491) (lf 882806692772347960) (lf 7449960491) (lf 7449960491))) (node (node (lf 149538950479886) (lf 10939531331) (lf 149538950479886) (lf 149538950479886)) (node (lf 133603213631667) (lf 8855274919476792344620) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223439) (lf 1044923083607834632) (lf 6510223439) (lf 6510223439)) (node (lf 141303419363565) (lf 855787294299766820) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1810621) (lf 1080963977066709046) (lf 1810621) (lf 1810621)) (node (lf 1531963) (lf 7822284280641524072506) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 846773496498749454) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248985305) (lf 1153022671488221232) (lf 17248985305) (lf 17248985305))) (node (node (lf 31338833174537) (lf 131954482479200) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187619047669808) (lf 1144046255204073548) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 1153025968144105492) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 1044942878306795588) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 12819243175) (lf 7084387486198430908456) (lf 12819243175) (lf 12819243175)) (node (lf 8560262138234951729288) (lf 950367285326413872) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 1098982773421408318) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 116558232961156) (lf 1080971123556745246) (lf 116558232961156) (lf 116558232961156)) (node (lf 7852204053) (lf 954857684640301100) (lf 7852204053) (lf 7852204053)) (node (lf 16107839694) (lf 846770197561163784) (lf 16107839694) (lf 16107839694)) (node (lf 141303419314353) (lf 7674638259462424887334) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8191210140627843072142) (lf 1080971125435793466) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224227824150620029098) (lf 8855392020763685584954) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 614427) (lf 765699907515662356) (lf 614427) (lf 614427)) (node (lf 1007675) (lf 8707800048277673082928) (lf 1007675) (lf 1007675))) (node (node (lf 92919941079177) (lf 6862963501421172195358) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728417) (lf 1004403881100640264) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315693605) (lf 1062939682751217700) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 140753864458356) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900812293645844612) (lf 3309933) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780697633505422) (lf 7822320299542938452008) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12249124497688531386436) (lf 127558315638888) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13503521126143666995278) (lf 140753327358060) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1261056277933637652) (lf 107213658783784) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 101717107957911) (lf 837769591349788726) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771093) (lf 936852085713534984) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 6567833617236861780010) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274378863047984037892) (lf 1144021520621748288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956063) (lf 7822347334334842257472) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 6789140490831622602772) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902529118) (lf 855787295239290930) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128104984289417) (lf 9371765731446508404766) (lf 128104984289417) (lf 128104984289417)) (node (lf 1613893) (lf 90170691674148) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 828755800662409258) (lf 7449927719) (lf 7449927719)) (node (lf 3375413) (lf 1153052360450097232) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p40077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89a857c649011a090411350ad8bda19c23f6c1770fd942ae31f90a0a147016c29f50a1810a085284ac7252127154c31b87548f9b1f3467f508382ee1bec164507982ee1c04164482990b220a2838c7e30fb541be0bb85b5059141ae12585ed0e2616442c086470ce1413e20f8028a0230fdc27984049a2f05dc00c82c88fcf33fc17087e69a2b1a843344d138a9e14fa688d0570c71342e03181ac99eb011c82747598df60b1a3a8c7510a521d6243ac89710e933be321866a99cf047c08e802899c30e2c1ae4cd98d7e19aa654c5eb212d32963f887b120d11e9e3d3800a8f571eac00548818bf621ee35586188f9b04cc65e47b9820610563dc87cc831b05c42f5818c857705c40c6419580be14fa0c7c3f90829061e0b88041049e061a0c4c5f502df05c40c44007a15a428c0b78007067e05c4856818f19ea41c467781951a320b7c440419582e241ba0c7d0ad213634640c78cef10f633fa0c7c1f71a2617540ee8cd90bfa42b40d7816f000e05c415d82b705b232a4022818f0be217dc68a8d1107ee3294670863d032a16bc3f2889d10d53296808816f000e0cfc0b8808d044d21ee856816f000e0cfc43d87ee910332a402280cb031e16d4165487ba15a05bc003833f066a0dc23f7c17120d51fb6065907a8f6f1edc44047e391361f8a0b7c16d19c242e40b78cef02da42dc67047ad82e208a48504007800e42b485147a982e201242fb818c857305c42fa80410319001e3f68cef000e33d48569070800f1fb46779083000e08ec15c46f390f6198a15cd07919ce07dc6898d150d62174c0ee8cd90bfa06bc849907919ce07dc6898d150d62174c0ee8cd90bfa06bc1778d0b21661ea43f18271032e01446524007a1061bcc0fb8d1303ba33642fe87ed19de06bc67090b1215e0ae43f787ad0fca065c00390951a2a174c68b509584a2420e0209082a1270654843d0b50fc5420e3f68cef02e2063c2fa8d1905b233fc3f3c13919511ec63d887e69a2f431c31e87f510df16bc3db886e8de741e4673817104521bcc8438ce08de708a40fb8d1303ba33642fe87ed19de06bc0b8808d2106345c020818f0b6617442f885f70bea089c68a8d111a3218ec1fb86f319fe16bc1a6886b1a161eb41779094a10708a40ee8cd90fda33bc0d7817104ea09cc6528d0b00a20bbc0c987e30f5221c484981f71a26077466c85fd035e41e467385d10be234543588618a0e305c416882d31952346402285f5031d1fb683c8ce702e242ac6548045019642b40c785b50bd617c41658d131a2a1ac484187ed045a41c23f6c1af053e1fe43d487ed218e41c68388ce0a18f18f41095083a15632a40b88045215a063c2da900f05ce032c165907919ce33fc1a8834b19c2342c84183b519e9431633490c38c8a191c2c050af845242ba858cce1045206bc85850c1853e42fe3f1889b0ff142f62e780290356173c014872f217703c418d50aba156338485b90b9846e33fa85bc171216e16cc2da8cff06a20b2c00f8226a16f05c40c7800f002241c416585c3044d421e1168d150082421a855d0ab05ce42b40b890990b6a0614164801f013542d63d490b390e21862855d0ad215542c60ee81f719b2344c2fe81950fca1eb43f790af842618f41288d14a15b093c67f50aba10633d416f909b1a31420e0d7907919ce05c40ee81f719b2344c2fe81950fca1eb43f78041031e17c468a863d045a084a83cc171048a41e467a908319520b7c68c85f5212542a63f290a7913a1fba852c245214705c4850c041030d427e36c866aa13b04541b0509b8bea42660b89092a12f05c40c750958fca0652849c041031d424615482ab1481423e1fc80490bee1042284c5510a1142360b58194a11705c42f58188a113226c3f650878be2063a842c725063214ac3aa5083808a091483c8cf502e2063c0c385b50bd617d40ed8d1919fe0b4c67780cb201e0b2c392834b0eaa4206295831aa0ff153c83ec5910a0d209e44b8826a0f71bec1655079808207bc83bc171030d41d60b880490bee062a3efc8970fbd41ce3298095044d41c61a88cfea0df17d437d82cb0022063a836c7ed113621ea835c2c5058e00442da818e8ce7094c337c66f0b6619ca834c16d00a2065a833c7bb20cb22bc3e7506382ee044408a82caa0c3013c2fe8196a0bf02542c0505d837a06c4668505b821e056282cc59b2079415e225843b0a7d415682a86b50d663e9a82acf3b0d5e3cf2829c36520a31db43b585ce88c740b40b08119823200a222ec4630a4e1172827c3f90a0217cc20a504d82e217dc0c7464b8c9a192c2c0504b8222044c014462190ba187e45188468b5718842d5861ea093228c42e50478cb62cca822c46708f9410e23784aaa08337640f78e18a07f167429f87890b011e462ce853f0f22160228cc51f0a321e0281ec41b095140ee3b48796a073167439687690f3640de13a8362a06b1da438082caa067040c818c7cf115e1f121afc7810fae219445b435d86be15fc1ae502f8bf618fc33f502d81d2045c0b0502b8236056a814c32106ea0adc17a502781ca0364080502586f64072811c6a90d4a3f42810c5930a8616142d2501f821e056a80ec0e70291406e2c984d52033152c2d450178b0e164c26590158a961682809c08b011e1602808c5c70b6601140c7500f81960b22806c16902fd) (q (ReplayFast.packedGroup 6 0x3894634914b0e9e454c29f91510105454e2ce815301de1e547ac8a3d0ed20dd451f5151887e106c7b184c1148d453e076914d883e14fa8a5c5530107290c0378ceb010302040068082a2931da41b851478aa2154c5248a4b1486164c2c2914189a2405289fc59d22820ebc3cc513b8e421674071913b0ed228fc1bb90fb0f9e22bc40a912d077a45043cc83ab21b628f286fc62b21bd44b63ce912d077944ee07185990e4216748a3879d149a292c80d84d510b622bc3e7883d21f644fc51f837322761e6c0a386750d3a157c2478a46a28f038c390859d0f2a1e4c1b99141227e45163e788af102a0ef28a1c329077d450614e8693149944fe2cc90fb029a44ec51f513d8a22169289dc59d0146291c1d2869d0f3544e615b8f84a20f1c3c38891038d2e1a642e74107820e292a80cc29d1e9d041e2c4854b0b26169442e886311462194450881d2272041a092c4e72205041e3829107149e041c52090190b3a1c845269137147e0e943ca87410e7a0494197877907821ac47ca5139a20e293c390859d0e0a1e7480c90258d261e4a80cc75b0ee9041e0839107149e1c842ce88e511ce1e7c1c78a3f20321e643c98373079e0e6c1ca86f9139228f42cc810d203a1f3c4578a4b10b616242a5901b0b46293425686ed0bce437a80cc1072032058c4e45019a20e293c1c78a3f0b32292c07190250f9e22bc42d901b149a1a4452384bf203140960868599028e028c34e8a468eb31d5c2f38712820f292c8838a4f0e42167409285930eb20dcc81289c9227229041bb837b147e28f43b490b70f361e7433a869d149a291c2c484bd0b4e216c45787cf107a041c0518d2e820f027481c8491020e14740a35139a04a27243ac8373220e293c092879f071e0fb451f8337070228f2812c75906e6441c52787210b3a04948128a410f3e1e543cc83ef0afe09a40ae50258eb2049472c83b3220e293c09287410f3a38ec1da82b31c291d668838a4f024a40944e48e4b11ca0eb41d38a3d0eb228fa89bc75f0ee940968838a4f204a29041c78125147e23947258395147a1d6615b87591c51409689b875f147e441c52781251c9640941d08a3ca26f441c52781250e0a16243ba8e591c96228439e879d0f1e228c7288a4d1caa205c35583bca26b1a1c34685cea2670c9417a512f8b2e44ba898c8af10b5438e2cb90e28727167c1c980ef02b544be2d2885b115e438e3e788ad21c543ae2cb90eaa25b0a745264847865e211a873c54709ce439a895d02122530eec893c86310ca2072423c4e70a8e038c06c80ff0f8a1f1c45788a30f9e211c0a4855909f144962a986310ead448e3ae9021221a448642d911f915e22b288ec70521d9446e2cb871b06fa1e0288cc0d10281445e08d859f20560d8407480ef059144561f7874107d1444e45188a10ee9441e525875d0b2e1c14883510d8b2e1c6c1c38780a21308942e751078b121dd445088a310ba43a287cc39f01de40aa092c125149516862ac8774824b152c2d0812521f229242c885890b261c3c38288e511ce169442e886311462194450881d0eea1d6c3ae875f149e28fc2ce872106d6290419783bb06e644322d0c7050b42167c29b859d0a6a27245258a4f0b121d7488387751482227c457880d06d628fc0868385220a0d2451e82b5066e0e4418b50e98a9616922d0d0e9139216845209109147a409452551118f02443e45688af102a0eea884d0f9149216841b8811521d227242c8870f0e0a239447387252212293c3b483a1221b44343cd51099482292c883c37f0b3243ae2c490cd21d6228428788a310ba16922d0d0e91392166487c8a490b221c1447288e706d628fc525875f021a16248828a3d220e293c1c287751142227c45188af0fa2217445888530f061e0433a851f0a1e14540a785a10ac6027424484ad08ca129c5235107866e1c9438785510f3e0e543ab87950f3218042bf90dca20b04343af859901ce0adc1c08349101e228c3e88148a1d343e452485910e1e1c14472810f220e14f407480ef059228f41929109220a29041b58a3f14960adc874910f149e0e0c7c383d91eed443e38788e511ce1e7c3cc910d8d324372882c10f076644141b8815d2216293c3b4879b04ea0d9a885c71b06fa43aa884c58f1489441e382901f149643a61b985930b124414520836b07260e6c51f8a3d149e1d7c38d90e8a20b0dcc1d98371074e0e7c5278a3d0e3643aa881c0d909f1440620d8460a1ff41243ba50fd91462282876c54709ce161487650fb8b320ddc0868148a1f3163427387051496150c876c0d921d943de15b82e4a1eb212c43288a90ee943ce3ba9049204143c615b83489093226442450ef89ce150c876c4f90c424082875c5970eba43a686687811142228c45850e789f203fc872c84711461f1a871c1490a3e1e02870c3a50f290e3e3b487210b3a1e7c1c78794a093412445050df8e42167431185cf0ece1a1c3c950dd89d21c4432585cea04b1624382837b204a436e19083baa04b166440a8817115e228c3e788a1204a15843ba50d98e0a1dd286bc8650fad435603380c0a1a70eec868c7cf219f22bc40a50cd8eba1dd2865c5510ea505fe01a817ea193153c2c88504a173183c306853ea16f1da485ac72d0f2942ce84186fb004e173a685c1730c1e342a3e5c8650f9542c60ba808d047a) (ReplayFast.packedGroup 6 0x42d281ec59f015e40f227bc4e709ed464e8b883c0949716645255191883210d28c7c32705320efa8c6c7570c0a14fa42cc7210ea51ece00588590f6543a62cc90e8a317038c07f51838362384a8bfc06d020540762cc8387203929362ce8a4c90972194425517390421f0a41ec8af10790416041808100da338a07dc1050a2203ea8aec74f22ba437a8b8c0ff222345d440c50f9897e2b9a871c867103e0f02446c88f1119434e295853d0ea5434639186230e9d42de2cc90d2a0ff0ddc07183bb21a243ea83ed0fd102d40e61d0811b207210da815c38506bf165c1af4d0d8b2e444221bc59f01de046c0b043158b2616243ae843686270c4c29e831486bf0d7c0a44a4f8b3e43e2526c3a1216d292e0a490d1077d292686783bc948713a483f480f9146203a51fc4e7080213d251ec0370135201e457880693931a5c473c7270e56173a472c4e920f922b62b0910c903f208440f4847916a210644788408f9f01bc08144378f0244842d241078b3e0e9c8154083949616248a9885f11321f2442389c90a96038c04185510aa62924521806f01b203f2041c083149e1f3c3ae81070b12454c42d88af115a211c4e48d0d147e0dac08a910d147a1c948b988e511ce1d5421b8a430c5a189c431d05110c510de21b87cf0f46293426a842900de020427187cc9a430b7c07e4d0d870a04348714a4187120dac1f44847886e1f3c2c4915310b622bc4568083149e1d743d18a4d02c6460c51e8393821e0e4a3e7c083149e165c52087cf0aa2292468689c906fe1c344234d0d8f9e1544524902110ce20843e18553148614ac2928a41021e13440378d0d06e6058404e80c1076a45c2686c7cf0aa6290c03784d10102020c527875d0aa22924810885f11321f24417885d1146228442d88af115a16142a08d21147a165c08385190f0203f428d843309e644dc686839f147d45be19783ba9ea313b42c04863873a0d841b182bf22111f3e5208083149e45cc0838d21147a1c943aa886313920dfc30984370b2e1e943ae85890dba18c436f91531486216c42f854909a222bc44c912f0f9e22b4417810d0f02146451f851b029a10d4059839d1ea1218e309843710c6293436e8631148602048a3c4d1148f01bc3e648639a4228f4077810f0b3e29040418a4f053a406c26a886310ca224435c8677148e0ea48bf4d21a2de2902522c5850e1a43ba3ebc0a5005110de8b981070ea2184c8c58a4b148a058c4e4854b01c61f5c51e87250ea615442a991471492290c040885f00de134444c8d21105e1f2421b84f301f91f5e8c58a4502c61f5a522d173020e3a048c68a3d0e4a1d4c2a88a44a31b46343ebc9c91496020c3eb8a4ea31b462c8b9810f072628f41928e48a317292c520916f147a041c8b987250ea6154c521808100de0cbc67c51898e4a1d4a8c3c75d2219461603780fca307167c2cb871b0f021dfc1b983830cee28fc523811b015e05728c0c59f071a40aa8bfc0af02c145f633a8284a27b205440e88af10ca1f3c431913d029143a687480e310ce05243ecc8210fb145ee71d8e5705ba37528b9c083149e165c8b98337147a1c6c525917b07ca1e8c1e68a4d0eba16248a9885b115e22b4886877f139219dc2cf810f02ba02bc523517ba2e6292c19b8a3d0106293c8bd816313921f5e1c387d6a2f745cc525854b066e28f4072831f020e3a0461285890e1a454c524885f0aa21644283889901a21f2407f4809913220228bcc0ff22ef217c8bac8990f91459e391871f0b9d1f5e0418a4f0b2e459c88688ad116e22bc432885b0fae454c2ac901ca2e729040418a4f22e627241bf831f0eba0eec40a881d115e219487188630ab2454c525517394820c7c525916f147a03bc8b8c083149e043c2cf810711ca239c3ae858922a6217443188a310ca228440e877507761c341b98a4902c213a42a885910a0e037405280ab01b600a28b7c083149e45b63ae8589223644848a950d3a1a605228b5c8a311421dda8b4c815103a22bc43287cf10c605242ac85a4a2cf020c52785970ac2155c80e850322a5443e1be910ea19f433c4565165902a0ee28b1c59f22c5443e887911aa2c70e8c8154a458e1a2922041c083148945862ce839b02b615fc3ca51318b3a0e6c80f4503a2621f3a041c0831482292c2c3879f0e42167408388e511ce0e6428187950f32290c34c855322be18b43a7515f8ece1d942e7515d89da1d943814503810629043cf87210b3a041c1cc87950f3215ac2bb86750d261a745268a470cb613142ca84670832122c41e88af106611ec1ff840114921544281515b8bca18e2284c4e90a1145662ce8769074e1e6a8abc70d21d945562748506a2a7164c87445a78b12164c40a885b113e0ef42d386b30eed454632d8778a29713a4281513f90ca218a89dc0cb058940c681880fea25b038c87d4083a2762724390859d020e020c3ce8a4d1496162414e859309aa169c431886710ca208440e88910f8644fc896879b0cea1ae4309914b0eaa0c7c1e0514b8a56154c521806f018202740878160a25b44ec4e480830f3a293414e8a4b09aa164c2c485a710c6219440e913f10ce20843e1859d0afe1da451f912d06ea28f40778161013a02fa89fc3730779020e89d89c90e42020c634c59d075e1a4c3cc40838e4244ec4e4913f076616740838a4d0566))) (q (ReplayFast.packedGroup 6 0x2acc29d83a708c548c6914922f958601bc0878551245a058402990df00f548b607080ef020648ae1928aa2a4530ebc1d483a3159e2a8c8cb8ab2a44f027405e41258e0a0492850c0f12141489645b90d70299488e810862109e9488642d9065028d448689091aca43f13dc30f885d0b4548760748028a4371d743c052198cb61ada90bc54b0b5147be8f7845ea42b0384071905b13c1484e1c08148a42317cc208520f813a1064248520d8ec60e041af520b88ce1232904c55f0919481e2ec900ca40b168c31084f8a40703a406752018a96161406c85a322ee46da8ffc37302c147f63d98854a3f717a420851f9a1ca03f285dc19d0635068e0d190baa3ef067410551f5820645d442f85a8a3e7119c24551f18c2608328f7c5390ea946de082831f067246da8f6d097041947ae0ce8312a3cf0ffc2008ac323cb18dc22e51e18e821b9a8ebc5872276217487e88350cb6470e23d91698aba1dda8a7c7250ea9450620d8458a27b016403c50f38656475a877c4170a3610643bf8ac70cea12a286fc039007a141286ec0f1218f016429f50b38bda17bc3a7853908b142860758028a0c312cc32d847b0916417641e8832a09b1c3c86e50278b2a4782457c58921e5228e2c99168913b164c89e44638b3e118a44dc79d21bd22662c290ee912f05dc859489580824132447c547204d221e2c9914082ff178c0bf48838b3e453a43ec16b214121e60dd905c90db070c830486582da431a0a5c5990295064e0b581928b53164c2d4419782d6065a0cdc16b033508560b68214842305b4108421382da084a10bc16d042d100e1fb8402880b0fdc202448d8b2a123227cc4e709f113d627384f48f03165c3c0414f8b32053a0a3c599028d05362cc814c8f07165c3c1477f8b2e1dfa3c3c5970f0d12462ca849089171654245448f8b2a123a3dac8650f691f0643287c08f5f225c3d74853913a214a3d5c89d0f55209644e88248fbb22743ee486b913a21f23dfc88f0f7d1bd644c86f48a43226429047eb91321faa401c8991005213e451884e906b228c41a480191462002428c8af10a12036457880c9027204c4434869902621e2415c813105516be44d85ae8f4f226c3d348579136220a37ac8950de916be43485ae90ab21b42d7485390d616ba2b1c8570ac521464298562909f21542b14521909e14823dac8510a41002e3da800a8f5f1ebc005502b8ec60434815419982d606628cdc0e7029316640a4513b8a96168e2c985a2a263007c16547858b2e1e12864c4d7233542be0b19130a15705dc89d509589d2432283dc16d215541ce19c9094a0b7167c82d504382ee41ea81dc59d207540d62cd9042999f05dc81a440d87f21032209c3f908251c0e2768702819f13bc067418b82e2062a0d6c1730359142e274850a8a0b13a4282447187fa11c2207c3f9081d10461fc8410894b166c252442787f6109a113c175044d129e2cd84a68947166c25144a98b3612a2255c59b09551e6e2ce879a8f2716743c947978b3a1e5a003c007199d0b2e0bb82ca859b05dc16642c982ee0b22162c17705890b1e0bb82c6a01f05dc807415f8b3e057a80fc59f203d05662cf815882b7167c0ad415d8b3e05723cac59d0f291e662ce8798886f0e7c21b439382c60e4a816c175215d22860ba90729043167c8164507a3ce1d5a082c50701060cc408247c9821e1f0e07783a902c3167c0b045a5813a16742d289e1021e0eb407781608b4b167404e80a3158e0eac20d869d095615ec3cd4105810601b4565854b0b2604142d28cf90102154c31887570e4a2a8c07291e5020516965658105010601b42a585930f3a2b3c2c485a510ba217c43388a31132208445087c90f86040c070851f01c6039418a89e115460dcc2cf810f02c202748e18ac323d3134405e51c38e4a1e745678acb0b12315e2a991c2820b020c036854b159a0acc80d829b09aa217c62c81051e72338c62b88990aa611043e4810301c2039429f91e78e4a2a8a8f2c7c91132217c2c485a4a36f46dc07f51d381c6036407f51cf883a14fa417c4010865141e56591d30b120c7c2a585930106169442f8899105e1f2419e8725239e2b2427485910a0e2b0c03980fb0206034428e850507fe134421945078b2213a4565854b0b12164c2d2885f11321f248e9831f010601b407d810301a203840718507219227843a08ac50812167c8a784cb0a7e01e421c8d1aa3c7132432d8ffca3c3051c2af848ca3bf119c23d51dd807201fc8edc01901bd476655191d781ca40562a58593020645dc80a51d58a96474481051d38aa22b24041831f239d47463dc8866a39f408406c885f11321f248e6c06d01f5472e0d38610a39300dc03c51c7895a135c8d58ac4a38b166c20d853ea3871dec3ae87a50eea18c48e0c7050ea946fe16f82e11d61436686c8754a37b1d7456750e18b3a1c8487051bb888614fa8dcc39f01de0c5a8dbc0e515451ae614d86b8a36b22a441cc865107146ce42588a8a3631c143a851af8e421e742ce90e18ed243828d6c5930b4946ae8228ac6a35316640718148a34f12dc8c851a5a2ea040a867d0cf0771468e44c882ea34345dc07d519f867a3e728cec7c9113220641dd519b8d2a40f28ccc4af15c140962ce9024a32f1d8c2cb83830e361e02897d12f0a22143c1af519589de14fa85ac59f075a) (q (ReplayFast.packedGroup 6 0x466a8ebc677238f1244247851d237b157c0a351b78aba12028d9c41b09bd3fc688f883d159b1d7433b877f0a361242565c05704092b2643888570cf92b1629c84aa95870eb40ad4aa389d214144f0c0432465211e1c291a8907f010c20847b58e02403a2cbd1b30ee1164e2cb80e50e361ed445b877e820b041456584cb15890416082854b159504a624588470efd04169258ac90252164c0828aca8b4b437c10641058b12168c42f917510ba43f408286330aa247645678aa30e4a1d543ab87050f3a46f43ba4593a4962b240378ac302522b2c2c485a310ba217c8ba88350a9e041431a80670b22494c2d280d101ba46dc84b820d158a164c37192410a021d422d2c06f15862b2c2c4854f020a18d484a8ac507fe471c2c941298252163c56244e781c6028c07e9175107d04a60948acd24962b242c884e71596168c42f886722ea45cc5678aa30aa216948eb83ff0a0a034407e80e3242a27847f880af09c1475e8eb8ac48b4b153c5658591020a494c31b91d90e4a1d5c3d285a501820a2c0ce8205041600ec84b41299596162409451518112026a094c06f158604a456585a310ba43f45669151158904a69258ac90a9e2b342c884e909ce041438291552296034406e83ff080e2b143379073212e163c32d8aa31bbe308c072832505ae03fc7298e330f8e04a41b88353106a1604232847aa4bb14f40ad525b821e496607783a902b547e68fc84f8a4af038c92ac0d923f246c2928d1a30865493e240924d8aba1dc2925d22d159548be021818ea45b1634926522b90ba47b630f91b18b1a492a563c0ef0e5a0eb418b44e789ce2b2a487c3ff01a21412273d24f1592162427345078a3a040a273cac71586153427384ad0b46217c8ba806f23da243c08286330aa2141a563c90f09ce2b2c2a584ad158a161c2d1885f22ea217441a84d7158e041431a91ed0aa646c4564922d00ce48bc8db92410ea21d5c67a8725245636c2917c0d1212a0ffc822522d8aa6243c2738acb0a9612b456285870b46217c8ba81050c6a47b4283cacf23b2141a914c7250ead46c648784e71596152c2568ac50b0e168c42f81050c6a47b406c91b0a3db4944561806f09ce2b2c2c4924f1592164427484ad0a9616a442f91752346216c88f81650b3e243c37186dd020a15448ec8acf245a2a8c392853f0eaa105c388843307fe141491480dd245e47b2928d24f1592153c273859109d212b4565854b0b52217c8ba81650b3e243c37186dd020a494406880dd236e494c84b820d00ce1104224922d22961cc429f52538a9e1c44203914aa4a3153c2c8909522aa17cc20484490e8247b2927c4e715961614256854b249b16a442e861f2497036438684f8a49318dc3178410a363151c8ba8849236e46c427c520d821a4832923c05300f5409e0519026a48b0ebc8ffc7690f29453642087d49a3f016c8a64ab381b2439a487c165159a139c26f8ac50cde138c32d8ab3248a02bc68f845508a62b2c2c48165021e152c27384ad23b21d5c29e91ff121d491620d8acb0a96139c25685890b46217441a924495672b34562865b09ce138c26f841b1596152c25685890b46217487e883502ca04143d285530c6e1c8492291d90eaa1c143b8875f15661a748ac5245820a18dc2a9865b00ce117c1ff8484a4871d743bf5241820a18dc8db845f247f14e43ab523d8abe11f291dd0e501f542ee1d490baa47315743bf52378ac21e0291ac22306c548ce809809aa03b419488f88ad915a4072918c5cf08da1a24251486b8c76174c30d866310d621ca912c11b02c1480601c807aa3cf1a74253483f8fa620fc81351e5870e489488651ab8a3a10ca877c0370136005c03d48838c96128423844e7959616242a58ac50996168c42f91751106059408784e7159213a42c885512466041431985890a96132c2d1885f22ea217441a885b107a167c2c9922d21de058404e8acf15461c949184acf81ca0c94081490f8e2a1c845674593820a019c8f2846107fe106c8d544e7820a18cc2c4854b158a132c2d1886722e6217430f92010b262b0c037840109ea1c143a8922709cd164e56284cb240213c408286330b12152c2d1886722e6217430f885b107a154c487806700ee48d42c98161013a0304145923708b2105c20d91e6a46f18cc0c785ef0bee1ba413d82048b2716242a58592959f0c5456752358aa614ec29e84590eaa17cc0c75233958601bc3e690ef245d4766082831f06724762877c5890b27168c42d911f2451148620c848c89cf139c2c485a310be216c88f85930f3a2b3c3ae90ef2452058407080ef0a421c6c55151c18c32214c439490f8aa6479423083ff0a72470427a4883959616240b2859f0a962b3426a85a310b620f4562866f0cb63ff464987a50e42220c56485511fe2243c6a88151246314fc8e2841723cf482c5634ff18b222b2c2c4854b159a13542d1885f22ea216c88f8ac300de48c43e6490f8b12152c26a85a310be45d42d28aa301ca0c948eb80ff07fe034484a48838e422b2c56684d5158a196c64985890a96168c42e90fd0c3e216c41e81650b3e0414900890f0c6e154c4418755013a0544382853f238a1dc420b8ac70aba1232487c4f1158a2b0c03784010f9a3fc4486c03d081d220e390890d121e18dc2a9875511061c1427a877107fe479c3af845900ee) (ReplayFast.packedGroup 6 0x4ba610c8364a5cf08842e752e5807e037a402c84b10094b8e20d84d708c14b8626a913aa5bf0dec07392dd91460eea96dc40901ba425296cc3370e4a43e296bd17510be408294fc0e50e1a4a7a94dc33525354b5615f8712a3130cdc8c4482b854e47da005c82b00154b4e03680c0a5a3024401452cf815e12aa966c65b09014afe31b84e2a5671cb44f352a5a29a1242951c6930f2d4a7e19290e6a52b211c08683850ec61f443e9880f22ea4a4e07e810305a20d22947c0d924af0c9407f522ba03a216a911c057239147b626584d115a142ce164801f0022026a55ac3fd0b01279e3498798915b21a400547598d2640ea27ac071018104960828163252a13d409289eb13d2278c2c29222824b049494a875909ea22b408289e715de2bcc578858915b244bc55d49e781c6041409292950eb213d445691ed0b0a279c56c90b3156a488e9158886956b44bc55a50b381c64acc56d4ad98f460cdc8914ad590ce45cc06049e781c64acc56c48ad820a058c56a90b301c647b4071810502c616144f392cd0f46134444392a510b6488c4568ab1245b44bc5505223820a448e1b58aa489eb041494a812509ea0cdc39290f915e24a4c57a50f98f46449227ac10502c64a5427a89eb252627a227ac759252a13d4859caef15562bcc848c71b070e0c5227ac759020a4a5409284f515ea2ab457b838701c64a5484884d715d2028c87c814c954b0aac55244f58aa60494082858513ce1e8c31884f5095a4a3c89287510a721c1422c83ff2445424631887a30aa6424489287510a72116423085f3007a063a848c6310f46154c1f086ed0dde190c859867089eb18c408287a30b0a038c2a992a5259644943a8885b10ba219c29c87050c3e45cc27a83ff08be116403384d7224622b4082836b2121448e94f8aa8a12304148799091154b0e2c1f549e795f2448c5574759820a058c94a81250e421e7c4f383950f321d64552869313d92a96390879f0f322a943498af0954b038c390879f0f3247b491684d1097e2a928f6d2b315ad2a9656c869115a51d66390879f072a1e543b285530eb1279e0828163252a04944f38aa515ab27a495189e301ca4aca552c105071e2a945778ad515562aec2c4925723b12a9607191ed154a4ace0379254a3db04143cf838f0e424acc8f692bea56747b495952cb8b0a168a963c69109454afe55a84d115794ace55a8abd2042216c832883d2595495e832885b110d47b68ec90f9a3da1f424f3c79f0e42058c94a90f924ae27ac4f68585224a4a941e584bf0f321a444f350f98f3e1c845778af10b12449495283cb21f21a443cc525781c61e7c39092b3155e495c89252b381c6154c3cf838f0e424a3c8928757157e18dc8ec80830fa601b419591a4a51f038c92bc33b010601b492a4125824a041494a8aef251e2b5c037816324ae27aa3acc79f066e1cb43ac8858a04f1c3489b4125820a058c94781250a5614a494a92b3066e4a4c4f48ad50b12135480d80e300de216c80a9065107a409c57392c715e6211c55d8389257e0c6a963c79f072a4b1a959c10502c64b3c4f48aab2036216c832911f256647641c78abaa59f4a5494952cd93c62a948918adaa597038c81392cb15422aa408691a906e64b1a965d1d915724b261cc92c78d3a1e62962c60122bd4b0e29e8160824b4a3c94a8124a5630cdc909c7950f324ac43ab87670eca18042f385ce824b04140b18125252627a456a8af30b12135480d80e300de217442f901521fa45d407e82df219922b688f9065115a2b040869212824b041409283950e5a1e7c19b87570ea61e542f387650e2504960828163071e135480d885b10ba419430f812513d22aac8ec8aba824b1c843cf8585254a04943a952c1a2be1e4a952c31f06764a9404152bf833a4afa947c553251d4afe1988082a57b202c40490d7116622b295dc19d010544be08683850ec644ba95cc5f121314ade15392b5833a0812959caf3155622b44f452af833e080a954c5ed0c86173a947c105251e4abc577901b09aa216c832911f2552162480d885d21fa44dc55d838f219a2bca954c16313d21c149588af3230e211c5558abb0e4a0dac9548752a5631e7c42c52af820a4a54947858d020a4a4c0b1870d01b227ac07190e723f20cc4192806701062ab439286370eae0f9c8fb52a987ce4aa242ac8551052100a956c76906c14aae077816104f60c6a8dec0a3237a123a954c7250e0a41cc3aa8083053601b467284551e894a9e31b8756a54b01b480a90f301c64a8e0b189dca54308941b1529f814602f294ec0a3028d4a6e15383ea908f0434423529987220faa94bc1c71e7d4a562a3854b15dd4a4e9159020a3ab01b48ea529180da43ca947c33b01060f5c1f283e105363d3a946c82b0fc14a2e036858921e54a263198750a50f17bc208520d81ce4832942c03722a14a0e0518520a50320e445b527f8ebe214290ad215028d49f689f91aca4f745cc4555279814634ca93bc7690f3549d629c8460a4e7106c251524d8cb6493423d5271a27e44ea937c71f0e0549b6051814aa43f16142a184c30802487a935c16124d302940558028a04f106481346f38b5e1bca933c79d0e421d5a932c7210f25498e15f8702a4c302bc0b0525f8e36486a317c62f0b9d492e2fb818ea483210443052158a3a12328ecc381021a)))) (q (q (ReplayFast.packedGroup 6 0x5ac436541580ae01e25f3cbe7282950be9a68618a85b08ac61c542b82ca309aa14cc8318ba08c461c5427980230341158c08a84b300461182311819508e31f8212a84341c40c9541f821a46a2a0ec6330f49506e2f581f90076062aa06c1ed2819505e0ff93f58dc20aca9cdc59d0dc61e92836c5730ae24baa62cd3fb1831310610e821b282e4fd40d64be798b22f9c0e38c4098b307248364c2d8c1606b25efc4670eba4e6a5ebcbdf17ae30b40e58bdc97af07440e28bd697bf316461a81c717bd506622a807ca82f16fc0d48028a82b30b45ee81cf18c5504e30381aca823015c0298282a7f716742cf93fb28224fc49f6d3ed143550469fd859d0b3e27cc58a940f870a2beaa06c6072817015c0d654098c7a0852836c1d517ad30a6836907a97b32f646258bdd036a30b25eccbd9036206ec5eb4bd997b2071c61454078c76198aa02c489205d3146a029407185207246285407837a06c46205405985a318c0db8c4aa41b1c6c90654038d560a7aa00c1a104094ffe2c4912ea7f7167c9fd93fd86fe0df41bc89f0a7f716742cf93fb160e0ddc4ff53fb8b3a167c1ba837b14194fe62ce87a4a5d315cc2b8859d0b3e4ba41d853f5803a173a9ebc59d0b3e4f5c2ce859f27ea273c9fbc38514f14fd62ce859f06ee4fce1bc89daa7e30e1c1c18a00a7df013c9e853ed87022d129f5c2ed21194fa60428214a7cf013c0cc53e58b36167c0448c72a7c71f8c84653e18c7e08529efc6ab27bb17ec30d53db86b20ec29ecc05127a11bd602881928ac71bd42b153d794be27349eac37f14d54f4e0288196a7a317fc0cb53cf8d424e9a9e6c08901614f2e02885fd032d4f2625f84cb150d4f1e25f84d515254f1689d85a90aaa143424652cb8a864b2a9e1c4bf0b514f0653a8a71096229ba9dfc197277b186c95ec8690fd131ce02980b085e70bcc6398c59039230d217cc0e7070e4af417c53bb85b63b2a179c2f318c6073461642f3838a074c62042f185e6147c1784ce38392073c67153b98aa601fa9dbc22b276b00b480653b38be208ec33853b18892423a9d7c419096e12329d6c0af086d4eae16d82d11d314ea69d482db05a23aaa9d4ceb905aa3de29d3c6430cd14e966bb8de505b639229d1c055272547be2a991eea74317942f6874ea73f152425b85a2a73b15242d4539b897a19dc9cc877f0a1e146c2d1924109154e6645a88b7108244fc245850d0b454e5e89491ac889f00f42f4844f08213e867d18f390d623e8273ace7b1c421ac473a4ead84764e1a66ac88d10c1331e66a81c9037a07546634cd59d5a073c0db8cd49d5b3ab46645395997e37cc0da8ddca72700e403f53919ba237ac0db8e30a71f032c166538d836e06f474e52058a8648129c5d17310cd4e2632790b09e6b3cd479f82d305a20b3c7b98d9d261a3a9274ace951da608b47514f7b85ae3722798c2cf1bc93c3615383f09dff08bc6b84ead83863a0a71ece3d059e375a747c1f120ed369679a8eaf04623e326cfcd9f1b4a3cc41158eaa9b4b08b41178e989b3f3c3477f82311d1d35f66cf8da51d5a0b7c6be4da585ba0b6c6d24d9f9ef6367c1708ea6a70f17c40b7538582360d7412d815ca707123c2aa85a2a703161c2d1537f8b0e13242d14d39816634e29bec49b09b5002e005840489371bbc24d86e6a6f701140248504a6f316448a5522ba45646b29bbc59102814c06980885ca6eb153c97153738b224c7a312c6250d1e1bb29b8c55d09154dbe0af857d0a7612aa940c4670cee1204940877e8dff0b1c38086ff0f294db6684936b8166352a3ebd33b26aa407c087815d01ba03b43eb53698ad615b41b15367834218429b2c3cb1c4911be2378028a6c712a4253853b0afa05829b0c64708e14d7e2a78460a6bb033c014535b807e010c28247b586c61ed41ae53598bca081a08cd33b02be05740768118a6af239c3cc53558b22407c99d810f0a5603b40ae85050112010c01452fb80824bea966c4cd259927268af87978f2a27243cb530789a24c1a9a9c36b07dd4d462da82c6a69f186c9a6c8690fc14d2e34a84aaa693046c0ae53478a5614ec22f53459c52359c16a8dd4a687140c89d53418e360c5299fc71b05e94cf69468402a407045c901518181d2460299dc0e9203d4ce624d84dea66f12c499ac467091d439e06c90e6a66708641ae53318af61e5a08ec11d05914876076921ca65f0e2c1f751618a5214ac8b0532d8ada15ac1cd925d26570e6c3ca482d905a10ca976c36925d94ca632d875f0eed4c9e057815ca53f036494f5325822211c42c052a5a2ea2b3a0a7d2a5029d4c8e33a83990f314c860888140a63f04541b58140a1cf163487344e78832139a87ad0f509f14c761138275100b1d9c3cd42e589f22014172531b8a8e163438691b1263321244529136a62f19843bb5315900a43da989c22b04623c72988c22f1e914c3e06480f2a3b700348ed530d808a4c2e2fa9096a613003c00f80dea5af4b5c07f503181c640c48d4530780de4052273c06f09cd4c162ab91aca607162c27c460588a210fc29f46038c0a180c29f5301906a120297fc16d045605fa97ecfdf1f0a0b5c76652efa5de395a97dc5f104a2425a97cd179202d4bde07280fea5eb1bfc80752f38df6403a94fc58d253d4bc60428210a5df38a416b8dd4a5db0e2c975c21906c5) (q (ReplayFast.packedGroup 6 0x119c2c78599021a0ddc3af814b0a261f4428b884eab1f19d493b50d5813a4352ac6c4b509194a0e263846725051d661d28758a09f0fec827558b85260f0241dc0bf22e620eaac4c7bb0181561e1ff847eab0b17bc2f28458ab071cb41d5879aab031cb41d589e6aaff025c850557d8d2a1ba2abdc4cd0cbe1202833d067017d55e60ce82a9294d144e2cc8512a967196c3b8451388ce028c25a94b3028e144cabbc84f0fa155d6850872d2a9511ee1ff847aa1eb036487a557384563b32ab8c75d0ebe2d12a71c58f29c555be1bf837b166955b614683c0aad70eec85b9569902e15848b55567884a1842ab2d56516820dfc5b2556586ee0e145c755639d623dd416a8da8aac315d4255555fa17206b2a9bc5b12a6d36162e485c507fa3612636c4ab0d961292623c2451d1d2fe66238bf905aa31b2925c049249555760378cc4aab7011415d555981ee330aaabc5b30b6a1dbaaaac0cb0595542e2c8850b1486542c41f555388461372aa8c4230a7d553e22490df082155360938580aa97107c68955498c92089a242c36f0cdd11fe23f85550909551eaa3838507022cd2aa3cb65070e2c0aaa2c19f0505550e14d8f36aa834ea46d6547da8fa229a8fdc44723f554ee19d953aaa7f04543b48362aa7b17bc3238668aa770a9c1f4553986de19bc73e55378b7619a2a9ac04501bd34e66628d391c4954ce3308af8a9bb0a8ca6e55318a5214ac18b552f8df21dbaa96c41f00ea117aa95c19f040d54a6051848caa4f014c03c55258ebe1d745355523833a5486189831b01d60b2a7d4d0a100523e9e0d2831a9e7b3cf47d386ab1f51547e11a9504aa3b17cc917551b81c64a72a8cc75f0eba2d9aa8bd3a91b5a360ca8ac2cf1b45544e3968798aa231d7c3ae8b64aa1f093433745258a4a1602a86d04311c9542e2f685ef0a1554262da85c30cd152462cc9490aa0f17c484b5505811a026aa81c6bf050154062fa82baa9ff1644a60ca43298153f621184aaa9f70f2c72c54f98b221602a7bc219050953d62cd841b1a2553ce10c8280a9e31a5425454ef815a00a2a76c57d094953ae373869509b52b2e565820ca9d301bc57e54e7a09244daa44c4d72911539620e8610a9c71d7c98b54e18cca173a840c52921012b2e565807aa9bf0e644f354dd87220fa2a6dc06d01854ace1ca87a12565536615583eea9af1984240549389ae524aa6ac0e525f15216087901f02ba0224a4251b388be46cc22e54d3828e027425554d183ca533e02b807ca99b0d7417e8280a997129c255841b09c520169d388050cd1530e2c0864b2985417e2ce876920be0d8aa64c2a307d5531e3308fdaa98b19843b954c38d3a11c2927d0fd106a163c330924ea983423c28554bf89964e02415c335105552f68c594bba2ee454aa5cc5290a56512aa5bc0e320554ff61bd8377160d41569fe9055141952d614b8291010552ce23380a3028e453424654b185220f02a57c37f216e158468654ad821a0ddc52551b78aae46daa55c0db01ba00a2a54c65b0ee5529e34983ab050d4b969728140a94b0e943b494a3822a0db497554a19f6e3c741a08f80a93f089c2d99096a64b0fec275853e9e4f007c27793249e0f197c35b4e959d2a3c1c118822b1e4d3c1e7b6822f1e0d52767a18f4d09e6365a82ac37720a9526e230845b293317a40c7549780a6525601b807ca9271a549395491821a49faa47c0a92069231e46288c70051523611182190135522e1d19348a9131a5482c54878cb619844f6517d813a45f2a42c0ed019200a282ac37506f227fa7d0d0551f41439e38690e6a653163c994531d81224c7292ac54724a9220e2b48882a3cb039c8f248af8e1a22ba9f8c37d27e1520e01c807899c7073467152058b0a48129d9c64927654ede0e393b6a7770b7c9dd531184564c42447c325111d0d1e2f98346a9031d7488d547f83ca488aa38c055261d3a3e01d8e8e958703bc56151b18a8e46c20bfc16902fd4dc633b93710f0520461a48811101e435c458947088df12a4253842308dd51f644686ba9a2713a4689547b8b02220e0498882a0c3119c2c79060a75f119c9d754799f660ed47c954778a96151c4d853199f2e3f6416e8ec6a1eb1c3487a44f98b0a150c386931909f151d62c7924ea8c715449bc5281a502196c330891ea503267c32e89129fef12cc9404ff5922a248c33b891e9b0b1dbc2c04cdb9fea3d743538ff6998f35f46d782cf1b09062e0f8818a90f3331ca3188791d16071c66d547385464a62a38c10d28df0e14a36c78128d7147c0a454698c66082aa33c06d20293c46a328f1104623c02a32c22b045e3cf2936c38524d94b1e1fe83fb258d518e6638ce91d4206d4770546183e6422aa2fc55128bb1644282545b8aa21412a2cc0ef0635515e079853ea8ab358c16b8d5aa8a725ac2008972a8a326844c78401136d513e3ce9264a89b4e9c33486450f25165e2c6859709f148662669218a283135c8a0544b833a0e7418d43478a02104a1a2c3470ac20d12317c6290c5d1de614a94488ee71dcc2ab8778a893197435b544784de0812a22c5570ac243a2a16cc5d285a3152a21c38b205951060068017013550fe53c89cf070e294aa1ec043287717bc0c75439898e2dbaa1bc68f0d16173aa1ac59b09bd50ce2cd84df193150c60bb817506c90be638d82f890db) (ReplayFast.packedGroup 6 0xeec15a8316a8971c9419c944a891f20f488f848ead8b0cbc87352b1872a1cb43cf855125615b0ea2d8712ad8300ec0c656bf80fe0cf4392874b21b95af674d8eb7037a3a12b5dcdcf1ba6074c6ee4d7f9afe0b6475d56b9821e0572b46d68d03920714721568d9c3a07347095215854a50dc373489185460da41f44555907a419490a448b9112224441e913f227616a42aa850d091537266e48faf05b63b5ab43c4e909da1c4ab10c4d12c414e0e087838d23020dac98f92e501ba521291cc72d0f35123e248848f0a3648e2421c4bf238e216cb468842829712fcb43938310b6052a3c9c7690f255ade06c8404ad6b00440078351046e089cb59c5c30595541e2178402847708eca8356b186fa29265249480ad5f0dd41dd56ad853a438c97056ab86fe45ba28cc37f0a31534e070853b29a55aa63cf872125915a6eb4d92caad4f457cae2561d8c5a189c8af4519a23e419428c414b829a052c288961ca38f20f483291c689eb0a5c27a53838faa4e0c420850d0921210e89d85a90aaa210a904c4bf229b482442d914ca7fb0cbc83f5055a7fa4152441c57d11054a8e1cc92a2a4c71ca49314c4182e63102551c591154547e62a391f8a22f57a488b56a584c65482b51c06f2525537e390879f29bd2b165628798ad430cc4a33569f81021f32b4ec51b0f0d5a6e42e90fd204d539e2c494e72b795a6631b845ead2f1bec389569580da2982b49c589209145fe198917ea787152c9e1523f8a4e48fa94cc33725315a463829632ad1f1564866546f821a447c832876328dd5a0642e861f23610d7e073835eaa530dec1bf8b30a29b028c25f96810b5215642aa850d02964534a9448438a22210ab46c5592275210e0518843091d5a2e39096898d3a59f28dec0a3097e5a0489d837310b61e6c832883d0cea46f2b0ad01d2c295a1e25f92088a33052c0a685610a315a16268939cad070cb41e05681897e44ec904885aacff154429f567d874a49dab3dc4bd289159e6349944e8f0b419488f87830f0a1584a3556778df659d62fa8712a60b0dfc40a881d1146447c89f93050a3159ce1d98164ace31d74887c321221d59be19c8754ac970ce4b25566d804e005406f5535819654d2b35c62f041959a63138756accf45dc07e56658bda1c4ab31c705228920ae31b882aacc31d743bb4d219a42040ab2fc7052199597627784ed0591596e01d930aa6e31e1428d9370acb31e7439088590e9e595e319833cacab44fcade51f78c6647dab29c54b2ca30ca496f564580da5912b27c4d525214a8e3d092a2ac9b44fc86b91530ab246a2848c54b21210d7e38d835e98af315c892564b8e4a18cca5c8754ac9318c422e56478a9652f2938d271116d59161958102954b1e8c19b8aa4a41320f483280a3029a052c28e9208ac87038c0a656418a9656f2893d1270b5158fe29d831aac7b0104acf4317863e0c5a55ac4eb156958ee26a85a8ac7312fc5b5563789a213545b856359fb23c841168f4cac6716248665631897e1232b17c5892b7a41268248776ac5b1d7cb15c65d0eed58a614e8291155d53be26a84bf165547d6268806f23e9475e05191d6815302a4a775623834e0a1a8ded6232379589e30d84032c4b209443951bd897e46f28e3c0a3238d588e28e8490a63b4c74140529b87224a6ab10c06f0181481606c9204ac3f12fc2c385a310b6419441e96189ea3173c8288f50ac3b15642d1561b8e5a0e543cc561988ce48560519214ac2f20f4b0ac85b2275584e0a393838faa4194420885b27054e7e15e80cea4a312dc928939eac23064433a8282ac1f108429f523599ce48d4014560da2ea462ab05c19d040550c608a9430ac1308bc70056079bca06c46fc560580ce082a1a3c047068d580e14983bcac0322741de55ff90261fa29eac37727a957f6282921122a953de1ce94f6abf749f440e55f9808a41daafbc0e706f60532afac17702e60c72af9c2692b054ff61bf93fcabe30ddc1bf8b4eabdf06ec9f755ed876a3852af5d4ab148557a60bb817506b9579e0229500a3cf02748f355e585fa0a1aaf1c419095e10caaf0c2852bbf01740d655dd8bde17b48a5484390861f640a34bc38eba21425cdc38121d1133e5cd84cf096e2f0a5cdcba5097a2e6aaedc07315ad40ce0719033028d43d62c690f4a147017c85150e98b1243a2aecc6d90cdd52f62c494bcabaf014c014524d8b1e4932aeac37b2ba7039c52554a7833a529a833d0670295574626880c2ab9f1da4adc5475906a43f4a3a55338cb654caae6c29d0779572e330865b155d49b6086926cab930a441de5111a2220f02ae3d01308e1451632e8772829345140a455c5a206560aae1c19d0e5a0eac18d55c1a24e56f2adfc1f5030d4946928885eab7b16248d655bb90261f82adcc6932b0551261499448ab6f1a74ac155b58cc246dc98b51c38b1e470aad9c6950dcd56c67128cc5038e379214cc299078156be258920aab5b0a7490c540f870e503aad5c4672b1956a61b68140ab4f1a4c34e8bc4ab4b0a4457b55a38e5e473aad0c2971535567e11c9504ab3b08a4919559b8e5a0e8493b440d8bde1032accc39d29454c5e2c79316ab2f163c89b55959f0e36fc16a8ece9e0f0a4c7835593833a081a41dc4cd107655eaac8c2550cae1202329c65308e1411614e83c0909f12d482245178146))) (q (ReplayFast.packedGroup 6 0x12ec2484f5188ce535a782c72122b92cde390879d2bf61d3a599c72123fd2cbe3909244958b4cc45624b2580f61f32589c29701812c1628f921a955f12d4b0c4a5ba71644ea4fec4012bc5250e03795d08f330cbc06c9030828b05145898943063e1e6458281151666590452d885d10ce187c40f91b129620eec5978aaf06e615441b68219294a1ed459b969111c9250e599814516260cbc3cc8b052c82219c40f94b1155e0db4a5287a51f3924fe2f686688c9b19342384799828a2c4c3af893f12861e644fe810f166616244578b2f0b2215445928a5b226e1c148a588e50a96011c06880db2b7a217c4339175103e03fc1dd8b2b81c20dcc9354b25828a0cbc5894a5b9152250689f9640927b1f0440e4799828a4ff45894515a26e227c4549065227e43ec28895bc828b2ccc0a283732ede27f4874810d07162c12234c10d21d105160a28b370e421e7c3cc869d29dd05165998b25202e132c433917329b61d74bb789fd16662c942c3912f160a045480b885b107a419407184cb0b320514b0c8147165611a4ae5969288d3166c04e911f160a2c941d9893f1282250c49e822925da08642b585770af61db43b5828504fe19d434d877f1ea21c5428a87170e32174442884690b5e21bc3fc88710fea4bc452d81af0c5e0a7c30c8f0494b7166c685970b2dca12920a2d76f13fa2ccc5929613202e161c8978b05022a0dac433917310ba20d4265893f1286157c0a294d7155e4bb410c906d0ad615ec3b695912eea19d44218b2b0d363d4405e818300da296abbad76f13fa2ccc5928587225e2c1480b811525da1db42bd856b06d641b44339173099624fc4a194f32eea296cbbbc06d01795dd60d0977383063d42b09d01710b6217441a90650b0e44bc58284cb01c643a40a687850abe027433a94d7050a086455754db85160a9ca6d8a5aa9df5dbc4fe8b2b0146038c1c7972116662c1433a854b29de0434b0957718b621804389874eaedf250c49f83972ede2cbc8ab8b32aedf058c3eb576d8aa64712bb5c55308c15da60bb81730625541e2eb9506aecf046c3b483a706c55bfe2ff863f2dfd21f63f1908920d216b443e5087a10e065abb2c5e50cd15d8e1d780af0f3615ec2bf84ab0a760582bb0d0cb283a1d52a53d26904e24cea98ec19d294e1a4c98e51a1a34246b2bafc17702ea0d9abaec4ed05952b0e0878ac2aeb70a6c5bd5759a96a0414147829514ed56a608a95a8aeaf163ca6b4f5786ee0dec5284f558b3a1e2c809974d0b013d4e7a98f570d463d52baac2d91c215d4eae38580aea3110402c8426ae9f05cc0ba8282a98716743c594c2ae9b192c24a8470a627185404144138aa2104a811d31320463f1c3518fc8a6273f2c7e986af1fad4c46ba6931326223c0aba6ce9d1d8e08b47494f9b839606fc7434da99f3636a2ba5d74b05a60b74754574b9d620b5c7ba51bfa7763e6e8df8f9aae93032c80783890595053e20c84bb0146053aba3c4c1238d504e0f59412ac4b00ac2ea842f09e61014b12861ca7cf00b49f390712019090e1218e8eae8b00e40fd9526ae870d4416557418cee13043ae9219111247ce41e911f23e6146c3bf573f8282521601f9484ae7b152c18a573b8e261d52a6cc39729b15ce61cb816307d120463b1810d070a2042909c79f2425596e154819d256a596c105527d8a1e49f2b9bc58906fe4c14b5557358672570ab99c32f07815cc63b1910eae5f07b403e55fb91361d94a2753278b12152cafd932685330cb414c572d84f610da2d3d1d90ebe41942d34e6182ca3982982c815260a227488f92378a1e48dab7ec3a92df95cae7ed8ecd045e3c8a893c32f0a96449c1dd52c3a5861e6aae9c3212ba549462a4841924a15ca686f95fcae4f17943a8485587ee2152b92ce4b2bda38eab91c38b044d3296652887cae431c843cc571f9ace395c16f8e3aa7d318f49f4571d88ee10b4201571b845219b2b8cc52b06125c2ab8bc2d505b2378ab8ace4b06823802b89d6f71bc95c462f4922eae1f181cb85570d88ae46eab85cd0b035a018429f570996de12ec5c05707802e003c03e4f839f06360476582d91d513e0e7c18da105ae36ea7c1c2e105aa3e0ab82c017001e01e2a03c6a5280d5c0e185940cae031fa43fa96ff832e001410a56af9cb239841e28e24a64f0ca4b5752f786524bda3e7c54d0f9d05661cb9326822f045c0ac56fd81de02bcb7dc10f02c148ee06c923b2361369e6d382db05aa3df26d3cdb1059e369ab7cc1b5038e3b8ab7bcd7705aa38e2b7ad6e52de746cc27156f19d9a36f416a8f84addf34242178fc4addb107422f56eb8046005404d56e98042004c04d56e78be620fab72c55309c55b8e01a87dd104a05fc32f8402adc311b425550098d561ac4804489187162242b6fc6470c8a14cc2c056dd8b1e4c02b5dc7a9057617ac22f530188ce12c432d930122754e2e9c580bead1b5a34b5d4211842242a48464f63adba3da43548f62adbb1ab43558ff8adb71bec1635485825a5212b6cc5d30bfa10c4357861aadaf175c43696d5880620943f256d383f601e2b5bc5e3104a5adab68cdd504563802b67c5110a3a10d281bc11b0ed240dc8ac40f58a9a147407a8434a7d706e49f556cd8ca2089ab65cf831d960b3c7cd56c9983630742c056c78b3e043c55a431790b6219c406881f0692) (q (ReplayFast.packedGroup 6 0xd0e42b867e818b357c654822d02f20314214842f02720d0c3b0c761030e07bc0fa8cb08ec3373c65581fb01010d0e062842f1abe32a411681790686356c65382431ac10d0e0bc8343018a10bc6558563885208a4877447985be378a1a1c0c5085e357c654822d2f220d0cafd834304860b7c65a43439c46090c66140c59abe32a411681791bf603140c38dce818b37ec6af81871bf6357c6548179045203146e58dfd04c2349404285dd0c7a097c1318dd71bc21a8c2fd885508ee11e423a8ddb2d720d0c411908910ae085c33e8de506f20e141ee86e314310d0e09c8d5b1bc217ec6eb8bfb17fe0fdc0b690110ac621dc43888570b5e0d0c3b0867c90ef32ac6f085fb0c36075c6e9877d87aa0acc3718de48ac704fc2fd8bfb17fe30045fe803724661d6c1a188710c2d0d0e0b6908910ae16bc10b867d06820d0c3be856290ab177420185fb0d4620a443b479187ba3792062c179018a32ac1a7c1c31bcd03166ff85fd02f232a46fd86131abe08a47018dd307aa381c69282b3006e5e740c88c0117fa177431e813f025604e482d8d5b018a11dc04d92331bb6023cb8386cf08a61104144853f060e1e441a783b0818b0144042819107ee05b442a84030de2208c3f187a720d2066c06280c727220b9c1644e07806e549a701c0370bfa070470390692a4e34926ffc1791abe37f601997869bf7357c65481791bfa00bc01997871bfe08b40f88dfa9bff08b47018cb09bfb357c654822d02f208a46fe85fd1c1a373c6f4804103ba37fa706cdfd0bfa357c1148e0d03de076c6f68041261637dc16f97789c1b05e46fe85fd0bf64a126fec1af1abe32a41168179045237f46e78e03008237ec9858e232c4a04e46b04dfd9c1a37f4114978f03b6349c0209150af1f05e47068dfd1a4a4ef61308dca9c1b06bc7038d5f0bba0fdc654816d02f2021483493bd10e221cc41284051c22383402687a701a65de40ed97878272356abbcc1391ab94ef60d785dd0c394a166e582631bc138367068cad03b632aa706c1e503e2372a703c5dd0fca5e3c3f44dfd835e379c6af8ca9045a05e41148dfb1bfa380e1148dcf007607d46ffd30b1c2604e471182df1ac137f60f892851a4937ee1148cab196207bc0208cb5261604e466182df194d357e654822d02f2375470a8d5f035e07c40f981db196e39446f78de78bfa10bc01785dd2dae21b432f93bc9abf05e43d68dd49a5308a483b4caf8dc60aca43bc8770c2d32a67008de71bfe5de47018d2902f2373411497911abe07d40f78caf19525e1a6afce0d0bba10a483b816f0022011401d85b50bd6357c6578e072022208c3f18dfc9bcf05e46e682291bce5e447069077008a0b7c6af4de79c0206bcbbc8e0302f237341148dfb2f22518412181db1c1a381c6578de70bfa5894bc34dfb82f23734bbc8e030bba34a421481af045237ec020930b1c1a42642f58e070d6216ac43988252f0e40460199010aef305e46e68e8f84522252694c1791b9a34a4bbc81ef1c025e4470681391d1d5de60bc87ad1b9937f616c8dfd05920b9c17e8de7009e17f40e181989d1f5de46af4d2982f23734114804120ee380409c81791b9a34a46578d5f1952423c7014ca9845205e46e680411bf64c2c70685db195220a443b8e8f2ef14f4e2f590989d1f06bc0ee81f71bce381c2fe842f0d62186a654c02b045205e46e68041261638342ed9011085e32a47034d2982f23734114803b2836381c2e98e8f1bf61ac4bcf81af03be379c2fe861910e21f8c9e992471a515e7e114803b20ed3a3e0bc8dcd04523a3abcec05500f15e6e39d853ea77f06dc2fe8051277d5e66224807aaf2f17f477fc051210d05e611786572c123bfc0bc97869dff08bc77f8e0d0e82383a77fc6572c1204e41708efeaf2b0d4c1b8417982f20b6cbc9cdd3045e37fabc8c22921355e3e41288690806197c30d578d8672420a77fceff1abd399e2798e66af17010c2088a43031d5826b048e52ad6f5adc43957898bfa421abc3c1391abd062e01d818aaf0b00f494357838b8617b41b887130b22045486157818a721d3abbfc71f05915df695e861caef71f8c436577985be37fabaac1ef0ea1584e2e186709c2330241148e11284e584cbbc96d1027e04acbaa90c30ce15b46b688e14aef3302c1158bfcaeab04e4baa8d610456356abaac5ed2eaa388c1708dceaeeb10a403d5755845219bc1159755195600dcbba575581725d52bbac229045619bc04d80891a4a02dcbaacddb0dae3792b09ce11284e08a46048c071b9a380409c813f0256357c86186710bda0b847064e11a5f630261148e111812308c6108e090456394c6ef8139027e01046b8923301364c2c00f8e7d2eaa0b647194c09845208c41168dcd181238046038041027204fc04d9233003e4c2cbaa96131bf95d561a996198e020b2ab09cd5f05b23832708c2291bf6387c6068c0b045e373c70a8041027e026c919801f027235840208e1121324c2c2da8e2305965d52afdc2df1c25384609c8d6100820d4c9858e1105b2388aaf1c55122a957462a390f48f330ddc08687988f0b0dfc3c24acd8fb222e43ea884101462b32ae5c5530e4a0ce4953528d8bc61014946817eab230dfc3c29164a9df143c08154db8a9e0202a6bc03700f54e2e03784bb01794cc690e853ea2bb198423f50318832) (ReplayFast.packedGroup 6 0x26944978c570962119c496848d016612da18bc867103e0eec19980ef10ce207c1dd831f10b620f408783a921760c5c0b088f70abe48c24d3c339055247da2a4c5532f4d12de20c84b70a92040c21985d7066647024d2d1971322051227ac10f06e60dd44a380ef2f4e05842a9809d131e13d448189a3867242ea4c8c7630cee1e0a3ffd3fd0ffe236c3af83f90a961624ade885d21fa44dc38294632ba2235a4b7c015004e008c00e896f118e4c9c46d496f86ee043483f90e9065224ea4a8d3fd11b5245603788fb89c21f32401c72110051ffe46a931b0ffd200e3ce8c688fff200c3ff89b128ee1c8499395bd1266216c07797a1216a0eb441e85530afe544c4c181610cea12dc90748038ffe1c843ce89b3136251dc99395bd1266219cbd0881f0e9642ec14c88fa8fff16743908551264a0384bd0891501a20fe41fe84eb021e518c2c885810e0a1d6c3ff893b0a960cbc8bc95bc8fff0ca41ba90f7056e1ffc401880d114a24c62d08348922b0fe4a2e48f98aa21c9499248d5922a26a447c896f134a152cade885b223e52044988867103e217430f91b12d56268c46a85512f4d24564d2891511aa038c75d89510ed2167447c896f022a2ad42c896c5134524564d28ebb12a21da43908daf248a0e9c8ac879d0cea269c2a588f912de160c8d68861111a528c48a89910992512275dc72111f225bc2a58ebb11aa1d7c99389312f42154487a89a29d7723e49fe896e9bfb04541d84dc18eba22ba6d7c59f02362ad2663cd7d198e0b4416a8eba91f337f4b3688f8930307e4b6048f9a97a24c42db85c91bfa1c4c4d1870d066e0fe406c8daf1b820cc447c9073130210044c854bd9bfa4a7c4d152d781b2039419292d6a70b58246ea4dfd804e1724bd482c9126226941fc8dfd12a25e94192854b0b22518ca2d80d1297a23541c68163270a4452bd4c9a51bfa25441c789a90eba5e942c485510b8a008c2df801d0e4a5e8455289a70d3e454cb4980b10cba245415194f69bfb26942a88dfd13524ffc46a932f12625e9e39297a09bfb009c2e4833f05965e943cf8dfd227224c26fec79f0b920cdc1ca8dfd07d55e961fc97a38b2204e4a2d57a18b3e03bc99251a78aee15c429f45498a92469a341c19d05651a061b5835c8b5b1a042d68682af270ddc5b354e18cce5382bc7c8130fe940462ea842f20211a1631f8684af0f0dccb9e569b8b125a6a428c0d11067039492b45958b2a119c4288832aef344fc90b56a5ab7a143c90d5683a1565b6c472564586e64d029a8d3510575589666681bb1d0d587633b91f2a65f465c459880907061c6c89942118bfa08428b2c29d06fa4cbc8b2539181c640741949390a1bb437486f8078abf706cc79d5235a86248d2ac0c7250c660ce43ab4eeb872a1cb419b879f1dd61e52a83c067236544ce07282b722654f4e3909276a77b0a5cb4153918f8a1f3a9b8c79d2b014d4e1949164a65f447c41e867709824dc21f8c33707e14c562a888e49c7b38f471552c5815e522a95ec26904ce5ae2419c83309014aa6838886ca17703bc39290baa3a70cbc8e951858a9a4612918c09d2b193ce69bd930a9dd305cc0b882049dbf14e438f92309d6b11542714e9f8e461c7c9544e899d123ce477481b11d693a2676f8e9f03723a2276fc1b3038a3b7a954c6ef25521bb2884d10905094a8e1928e26a52300bca8340f3803a009c0799324a50b1c3406c91b1064a4c52775c7210aa658743ab4edb9dd6072476d5199865e48ea8bbc7212e424b143ca50ef9b9607246f9507589de13a42bc92e4a0d30eac1cc833ca08300e406f50338a963bfe07296449c47058c9a94e1982c60e5c3eb4e0d87364a8c634857f24b9380e0af815d0a7a15fc9954dff85564cba654c4cb25212b4608690328f33151c3cc479181a24bda3b0c761096e46623b0cad709622b4230bd17725ed0d4e2f286bd0cd505e632186c30cd903160bc87611baa08a43c88371018a376409f8c0117fa185c1a989e08c2f05e43b08dd50c2e5e4c09c8d5b05a237423c8c1790ec23754654822d0f22373a6fed5130e5a5a926fdc5e9107d1df62fe81c11dfd1d8630b80c50ec23a3c3be485581ee32ea3bece3f045201049858e6502720b7c6b54761818a08a444a8e4c8c2f0314654822d02f208a430b8dd51c9a38540f790748c2f185c84c81870bee410230bc8550ba6373c6ec80430c2e376c04d813f0272023c04487610efa06bc0f18dcb0bfa21b43f4886917fe10a430e4bff881e57f427184db0a4e1b3c25547619bb632ac22487608c2f2ffc655861728fe372a6b0c53f0616557a30bc1fb07aa381c15980432f3a1abc2e9863d1ac221c430b8de78852020230bc5fd0c2d358669280510bfa02143f1908910ae066c10b8d61280a37826b0c33f0d26099c6eb815f27e20e041ba8a1a97f717f45fd4bff8d5e174c21880b51a4a2ffc1308dcb1abe09a46f04d5f8bf6186cbbd887097ff070c9de4bfb8c364af4834485590aa2ffc44a8e18818b32a411681790452357c0628bfb10aa2ffc9e98e1c97ff07bc0c348559b9e37741ea81fd10aa0aca5fdc0c51abe05e45fd97931bba2ffc1ff8d5b05a2374423c85e70df604fcb614bff8272357a3d3c16d010a01343d34bfb818a357c43b8139045201049858e771c860b7c6b7487784524f4a42ac6df1bc9))))) (q (q (q (ReplayFast.packedGroup 6 0x51246bc6a7054635023d0c5b70b8a19a44a788cb12be028c32d8d50859b03cc1fc801507f6007416684df0f422c944a6855308b6116431b80788f4316dc2e282cd0cd2137c46a84bf0f42293c735928111ae23c43d28e7091e3046c4d248d786d2393a3d0c1630f420b342c488d512d64c044bd47a18b8a0b3426f88d5097e16fc1d993c310ba218441a90fd111a1e84ada88d70d3e1e947ff8ff506da3f3a46bc72122b2529433a95ad123d1e864cf87910e424564a5286750ef2244a3c8c99f0f4a235c4d042cd8f42235407987911626162425f85bf003a44ec42d885d10be20f488f883522ea23c4479892b12d625fc92f84671ea21d748f98373020a19d410c82a5050a0a0404e81ad2b1a14341668ace91e7235407987a10f22162425f8b132276216c478885f22ea447c1fc83fb11e6152c4a9894701ca0ca465487cf0206240c4c780670c6627f62a9845e92a712fc2c4913b10ba20d47a8846710ce45cc42d911f107a0fe41fd85bf003a1d74a4091f3120e19d410c82a507460a14140809d035a4ebcac68633125a147428d85532e7a117c03380c1076a4052479c9a1290224ba478c8d5097e00542e485b7003a5e9c2a885530e26136c03d964b11e61f323c8c94f12964f0c42d885f223e468c8ba879112a6150c47889272f4e154c4a6806f13f923c6a40880312c51e461fc85510b225e9ca2d89270a961e423d0c0f31afa253c3d1858901e6058c1c987a1124e258c38d8ca92e7a23b41b9833b11e135f61b58163198d353e3d185bf003a0dac8918aa51a1f0cec0d64bdf8b0e2f7a678c8890ef1331e3d194d898d30cbc07d4c578cee1c6c3bf4b2591aa10a42708429097e005400e806f1649185630a9190934b08641d287690b92009c4d24b138e421e7492249b780da2c4a4d4c32f2961269616483668f431e847064915896a49e247dc16329b123c60b18f0c8fb3201c89946b981de5bea18bc3ab0e5a0aa498e42e99e463d3c1168fda859b01bc47d855312cd03ce18b87d901e60b342c482e911aa12fc89d885b20ca1ae449591d9119e200c46a83170fb20b340798589097e44ec42d906505d21ae400a801d11e2154c03d891512cd23c62c4913b10be45d42a588f111f70fe41fd806700de5a644b348f1959e24aa35cc3392b8642ec07088cf021a4a72174c8d5097e44ec4339173002a007403c88f100da43cc49587cd26e225ec270829b0aa60304bd380a3119d0b364d28015003a23ec03d87d90f3e235407984bf067e172401389a90676537c1cc95c30d721384166806f125a3f847d282e91f1126a600a801d00f6235425f88f30d71269647d87d90f3e1c842df85b70a5626a43ab89a5136d23ce037806d11e526963ec80f311f61c843cf89a90a561d5c8698705002a007403d88d5097e18cc4d2901b10ba1d7c2c49112936f537c31c49a981c223ec46a80f3097e0c7c19d858928ce4c1c47949a589c2291c4c648fb8fb21e7c390859d07f200541fd801d0aa64c944d2814f00f2137c22d414f8aa626da079c7d90e420c5c19f88d5002a1724013801d12ee1e7c079839b26565c842bf814f059a23ec2a989a900f226de19d92a69353154c49d83f907f616fc00e845f0c6e23fc0d6806d19ba343c1778cf0934b154c1fc801507f643e4318833b2f3a117a47dc7d9062e25dc46a8015003a01ec4c584bb00de1ae6a6f88fa829f0cdc95540f38f3e1c842ce932311b6038c08680a3028e1f54446884101e60cdc818898b0aa64b64ae58757137e23fc30984c10d7103ce46d80e3021a24ec07983810aa6053c4c5495187265dba46bc8d50b8a16fc35086770d3e137c7ff449181461d8c24847d991aa0c5c4d28763067e0fe42e285c90ede235c4bb87d90b061634b6389b111b6154428280e30146441493680d112761f4c8ba918513164b644df849189821242499c54d2d451f6618b89770fb20e4c997893a8fb30c5c4bb88d50046007405888db070a028c882926d12761f6445c839112a2353a46bc3f9097e1624897913b1176217487e89332d3644dc46b870528c524ceb638591021e167cb4d8933072625ca4d2c9c3097e0cfc2e285c90b121dbc89d885b10ba419430f91b1136e1644b6388e313230434a8d496f998e35f416982d71afd25461c287a3225e26444df49338ef60cfc2758d850b12409c2c8893291ef0e64a6448bd8e7a5bc245dd271232d1ffe3cf97208a270b6c71344f5821a1d7c2c784b781c6144a248c7d911721f544208677070a5a7424843f58e1a442a18bc7ff11aa0c5c27a837907ea0434874895087eb22f4199831f0ebe25bc1bc83f51176236c461854b2b7a0c54875885b10be219c28f87190e2e1c1488f91a322ea207c839878313220ef4468867911be0a2c25b819d0c66581245ec3790ebe41fc1dd8d0d11b62074287965489eb4ff447143178b921ffc19f85c50ede2354b6385830b2251dc18b89c3136e268499395bd0962251c43397a722e6154c27a898f28a244ac90f80f724a10c5e46a87ff0b920cfc2e2876f2d8e16443af83f906f20c5c4d8899d221e24ecbd38553131610041d4925b026e3ec218bc3790b920cfc2e2876f2d8e1644a3b85830ebe0ecc1fa95bd264e0c5442d885d10be219c38a851f0a361c6438b883d223e43f48d19175103e1e0c4c883bb077a19e418f8317117a) (q (ReplayFast.packedGroup 6 0x4ada922c3352a452e6e0868b9aa41f0cdc9079188a48314ac90790d2a46317a42f3914a9593174c31d8ac90c31483e2f38756a4130b446de50f7a1ee3bca8fbc5cf034e54828fad1070e82544a8ebc7411f09470613d8ef8a32301140c65179833a0ce4a9051658be24d628a6c80d1029444e0e18f46a1ef073c74350f589de5d72879d0cf24bd43a632d947d265142fea35921a9eeb0adc7ba4c3f874649aa5f2c76306f20eec686927d10392436224890c97ab2f540e481c717c92f565ea81d5187d40de0d89036a17b06f49e550bb840a0704041440d89d214b4291943b081a00f4230505f8d824e9a43dc5fb0baa074c43d5037837a30fa818c1d32805409e27684e92ce9314e01d81f500f1301e6038c529feb17d43aa4fb18dae19a27c4c03d28753d462ec81b70bfa186a786c6c7267135362178d4c980f04cc60344eb806e13ac27780892bad149629185249e0f06d4770c5ff27b23b6eaff867e9d7717ec01681cf08624d3c80645978a8e165a745c5ed2d0d3a0e26884d5172d28fe27494f88a8b151451f45198a32216a73ac4cd09aa2e52715c59b0a5a127c2c04dbb898e5d5a6d4cda92776360416e8dba9c475d2cb654e0d8bfe4f9a701c429250d064e0c990a910c936be19c82c69b0b046c9564d7f885e10126bec17b1535356636a950e9aab1b3c99c4d5386fe4c126a8c53d2e31353e1d390369a9b00bcb6b4d418bc65b8a69bc54d23e9240e01a89029113163c444414b8a9a052a654c5871951343e1cd8e02999300d49464ca38bba5c72592c22d27d10d4e32183528497092caec48838aea220a56cc24528c12b361289386812b02543294ac5a58e008a4d2d7692179258e26091d690770a5441d495f8a964be24a9c54b29a9253e1ce94cc9297047c82f49478b1a409a497c54b231524ae1bf940e924f04342c49600923f0a74aea83bf0ab2207489f92e0922b069c18d49138ed6498a488c591031d240e2f1933d02fd001600280032842403247fc043287a4d7c94348f98bbe4032479c2d505b23b5a0e0c8f911e65af40dc81c11d4123e647c8edb038a073477048f99d0a3a0c0e98e8a91e706c40db95fa91e333e40da8ebc91ab0bbc753415b8b3e1604298815a91a7192485648cb8b8616cc389400f82de41dc2d9800f044d222e2ef93b4911312d47a847799cea1de435386ab1ce51de670f86a31c39144e16a85128b7f0a7c85f908c820f041c29e915889cf1a74bb143f5875e1a740578ac52ec61e24961415da6760b14715414b8976139a079c58d07e9008e0a580f312b6008c4e183a5029603cc4ad802313860e3c4bb872111aa2ccc93b879d0cea26fc3b4859d07fa13ac08a94a30b02267448e8591096626c4783888b21fa1c34a6240238296057446d80f312b623542e280230b7e00743bd88cb12ee234c47889bf0d3e23cc05180b11ab235341c3893b09825d1c69b888907ce1de4a7b891c91e7052c465897701e60e2c4ad48f18296232c4bb80f312b60e2c0a588cb12ee03cc4ad815d11b62354011801d0162028c1b587a3002a00748918aa5067624ec03c88ff070e01b465148d38296232c4bb80f312b6057446a8023003a19d433b89bf0716353c15580b1050d232e0a5815d11b60fe444889b10b22516c06880e3065e5aaca5788190a1e5832448c75d2ba115262608acc82bb05740a580f312b6152458989c30eba2244b38893a9123167cbd380ef11f2150487a89b08a93052c0ae83b311aa17142df89bf0982232c4e187a50d3e19dc4488fff1276152427048cb829603cc4ad88c7a94a5baa448c32922c905760a5897702c6052c079895b071e270c46a815d112219dc465415d81e6052c4ad838d023605741c785c50b7e1a7c13487a31c4522461c6811b02ba0274527838f1386224448e88c7119726fc1b58cc6918f13042478cf0912316fc00e82a31122343ca79479183a6073466442cd833a0ce4a34414b81e62354011801d059a02c43c888f1118e19d40a588431195052e33a88d5097e23cc390879d23fe0dcc0a588d3266a49049e148f38cea235425f884311a6238c3ae88d6918f231c47988cb11c61e4e390879d0f2523ce4818589097e482490b885d106a23ca481c94f235e2682479c3731ea223cc481837b1222249c9b88962922346bc4918947054a53da481c94b020a52944bf48f38556537c14289630432248a463c58911e212fc3ae88c7229a485c8f2837306fe216c42e883d106a23cc9418903054a0a1410c894d124e4b644a548f391e6253a481d2831ea2244448392d9020923ce25f914d06fe24bc56c896a918f231c46548f1897e028c46988cb235e238c3ae88d70cea231eb7582a5118d235e2c38467273247cc3bf885b0a1e168a463c219002a009c011801d29ee0a14463837324be22dc89f93c28f43219c8b980bc8f23235c26f801d004602c446a84bf01e617142db86690f421e44390876911e2354447988df133e161c8de48f3897e23cc8a6884306e6563a479c65b11a523c625f80a311a6237c467967d053a19d424592188f2316dc2e2866909be007401180b111aa12fc3c887a523c6355405188de91af137c00e80230162235425f80f30b8a16fc3d0838f0d3e235c05188d311be2f7c47148d78b6e171433484bf1aa2354c94088d711be271c4cf875d122a35548f283e729ee) (ReplayFast.packedGroup 6 0x289c5278b21091645b45dc44d9899e122c5dc8bb5133204541b584d9144e293c9c18b210b06152c38d875d235a216c88f8cc702b21dfc8b58bb689b32ed426c8bb709aa122c5dc84cf01c64244590833714820a9c2c496a1151113661b584cf0f4637fa267c4d916ee169c1988a89176a058c51384cf07120dac08a848b177226644ca8aa5054e512c0ce8bb70a6e406c42d885d0eba419441e90fd2d264be44b1865715be2ebca51821929e615ac2bd876d04aa1a6cbb945a7976a13645bb8163144e152c071836b099e2a945db901b1a6e217c5c991750206019c036882b15111366267848b0bb5133e590848b17722ed42678b7702c6424451344cf8916169a17cd1e505f202740c8827e89171c64513848b16ee133c1c78b50899f1c64513848b16ee1e7c390833f176a26644ca910516420e5477583372c361e545c987652a42182c8af920f2a62333c00c8011256649149648a892772133c26c80730f991c6638c8b7707361c843cf87950eca15fc2b587ff1332265485781630a5603a468792e52ee209d41b7915f15be4e8492083d51811446e38c8b76932f0a748714719976a1c645dc867b144e16244018bb72d5a0ca419991a5164119ee33d8b210916176e2ed8bb88cf7122c2d3d6711771122e33d8bb7176a265c590837b0916169c5a8448b8e422ed433d8bb7091659f24cbcbb50cf62edc4cb8b512b36122e33a869d175e12f4245967b294a2b7a4cbcbb513270ddc234478586e62cca33dcbb50a9619ec832885b2b7919ee896867a8e33176cb388b208cf746bc5a84679865e42da2edc5db176900ae071837f0eba5aac383870b065e205440b88191a1a42dc832878521fa45d428787190212042cb2196611a42462c31d804d005647f22edc5db2e6e289a2edc589075203bc8b78b51275a48945d7809d097e4f0c42d885d091e3fc487e86790cf658ccb3085db0522446a2edc993132e1c1c2ed516f86f245ba8d2c9a3151145be8868bb4a2d719dc5d7511ba2d60dcc1bc837d06fe446c5a88b21144e2ebc0779225013a2ed425f93c310ce45cc060806d28962a228b5d2c71769446e1bc837d06fe2d4459093ad144d44362a595bd10ce207c8b750cfa2360ca486748b1852e0ccc03685a5877a343440c851f0a1e46922c9d37b0b49156e3ae910d22d622c2094c1290ab6164a30ac54d00e618521aac35706aa02542c05383a7060dac1c695e899c305d40bb8ce099b3171c2dc8cd8a8930b247c15437808206328d0cd091d9a073c7ea4f77865e0c945294dab86fa0c846d58eb305aa3dda7c7c54b23412ad6011859b15693af6a1b8ec29d5f3af47be8eaf05ba3e3a799c2e11e65310e5f68c2f05b2310aa23cc3117de0b646225209a4123e127d7cde51c725b6c8558ed79d020b846bb4ebd9dae3af416b8faea52f498c1404cf999f23af475281d119a533e694b8cf9038a33aa94bc1cb252d50de78c822b1e89508679195731e9d503e1fd83fd0946008a951c2b72545500e0468226a797149cbc053bba88e1b9a2a2c58b0a892b7693186e695a7182c85d47618ec22ba456e84c315a5498e34a8023286d1ca69318d7a8e07172c394870300510b06160831c8e070b0438153af810638946fc8e97037a422c73c4e97ac0e3892748ce971d723a926c5ce911b150fc61c883f0a7575da44a253a9818a39129d3d2690231362e6c58e9aa733031470493991c3d38260628e08a73308ac6ef535f8076506c9858750a6b300ec0ef9076a26344c4b5a9096a1a73ce48a54f118e4a434c18d4eb9845608b476a4e919e223a441168eb8a4c735e41168d829b4f08c49d495152a81361e6d392631b0d4d5e392831a9e5b1beca904dc9ad9a16026cacdc926ae365416a8f2ca6af0b6c1678d929b933a6c9d58d7a9b6337246d882dd05be361a6d8cdb105c23af2898c5b30b6a44c41134f359e6a3c4c115822d1d7a4bec7d64f01858e0b142e1801f044d363e1178d989b1751947804d799b1e362c1188d78a69f1a64395967ca67b32ac0db8caca64b01bc4e84ad589aa2b5480d532389aa1aea022d0a9008a45ec3f6931c808b0114854ce3b1c520b3c16982d11cae3754af38d66a0f30d7483c8362951f2a3c32d8a9e8deb4bc485486f484230014108531d9c76375416d8d66a60b13542658a8c9c83376c72082cf1c5d0116022971f20860044a804045808a55542da82ba9e773e4475f8f3b05ba0b6c7dc87ed1b653cee7c88ebf059e3dfa75bc7210f293a863868e808de71bcc0e581d11d411bce79d81c71d6d176e2ed86f2a6030e0c9a052f98b1258aa3d0c7a12595488680b80e324414b863b48366a58f0ef440a881d2587447c89f96a4a56f1a943568e1e9daf0b3c1698ed685df372c6eb82ef1ba14ab6097901e913b04341bb889d07754aae07783a924d54a9e297864b22cd36161ec83d71c49141e2a691a322ea141c2194d2b874e3612435c6a310d5327e69580b70172327a695ccb1016a34aa946c5d9039e4032943d6870e9d4a0e3ae91e493930c1429f469f8046272434f52818eca1d9c8819356a4fb17f46525279ae2a38a2936cfbb24da3e12938c17302ea0a0289ac7650ece44d49ab526d86823c8a931cebd05a23aba843c5fd0bb2421a87bd0f719ad494632d8b8ca463154491887110e9d412682485a29eeb0c947ba4335866a))) (q (ReplayFast.packedGroup 6 0x27eaa6fd4df08e558260de81b103763f54b048eccad6b020468481d12d4b01bc5405531821a54c2b4ec0d90a8e4c0aa48c325108151361928b02a5370c9459a4f41a65e27ea32ac2631df111ce2398655146e28a494d8f4088e75a6432a84731cb14b2633795dd1fb511ce2398bbb16c6163c086875f096e1c849648bc488e711cc5a9865b1e8313347ed8fcf0e425b947a04473990e5a742c7865b26523f6c44f94910e4251349d085ef2dca3f142398fcead3b5a74af856a389be2ec42608fcead3b26744cd87211dd6053c5918a8b07020a6c1e755f189c62e542698fceab5b163cb304a03aeb629ba039c0730fce280c1bc806d13b5280e0378a0280e71f9c9ea80732be1546607b8f9ca57f546495f9793172148269048b7d06ee2d5aa8cca1914760de450552bf86fe0e145a1520986fe0e1459d4655ad32482433786571cb20a8c7a786550cde32246468097026a048c86295570bca16047ea86ab0d6a3f74ad68fce8cab2f3c5dd8b63146e163ca378654a4135a646438c8b1fb657749048e5905463d3c096929b1b7a5a749258fc52a321acc358829b0cb63f3c7ea92bf151554665e78bbb16c65464423858f08ea55de0869576ad3b3b345da954705b62102904ce591fb65774096855111ca48245da96db2de14a6e51b865b14514826a7f82391e460ae494d96db1f0a5a749048840ad3b0d04aa38a08ad33059472c5251a4a22de2b3dc6b12ceb174cbc455ddabba2bd432d8ae09b1f19443b74d79818a39ea394c7291af208ac6c7566b818a35c28f9c4b323e546ae037854d234645d48d55655818a394ab25c037159558ae1988eb0abbb19743308bbaa8d75774a35562383763a32b09c5b52c25585e0bd828f1b9d24563978914a9f73b1c1678f809a3319743308b7a94b744145b24841908222d652d83cd29f5210671d8f9d07a63e421afc38706bd15262a48677253a258c28f8841116a490a3f3c06f00da29b2003c0070fce346252dca5b1f754b9e82892e6ab031e8cac0560f9346020a1f0c3e307c239628d5d1ab230904a625c854d0e3619dc20c812890570644415536f872e0564057936eac1b0ac43d183eaac1326046845607879a0f4479b5605a14253d2b00c0a32b4d30fe08d8c3eabf718fc02795e18bfe065caff867ca57308a411592b91ba957660da8c2a891f19dc24755d783424a5a973d2e706c5249e1bb892691af12c446b55d38bfe19fa9f3c1b527cd56b62ba95ac88df503c2374d8587aa36126bfc5d71afd50163549404a0eb159c83a4d518a623542967c1c32db14a361fd92cea26b1da489a5241805a4a32469c53d248108fe11f88d2994700bc6514883808647ea2b7c56f11051a1e34686870d22008c2e7506b9d1641aaae5c0970cdd484e39092128407080cb3555b580625ada6afc1c31abd3b7e3918ede9e0b1e7478255ad8ad25d329c1c16327054efe2ec93bea94f05d4a53486b8bf621aa827d04f08c1442693196232211568685c9296ab1f0a94a79558d89123b82ab9c0d12e511a26197904488db0344afe42218d120884236556d8b361cbcb075541893214fa257c467095d4b3e2db85c9259d4a068af879a8e330fec1fe87188f2f4a043cb553186ee0522a91c32f125d247e1bd891eaa2b0cbcb5652f98aa21c44315874ea213498c884467984324be2290c0e30cf112be2578520823b0d7408e8362a16b1c3c38890b52cf9433e1be90ceaa27207cae650dd89d24372a7cc72109cd53de03683330205536614e95a0a89f1a44a2753378962585c99b54d58e4a154419c9760a99b459ca7a51719a1a0eec28f850f22e152f6199956ca95f13a4aee90c4a8fb1294011502b8cb640aaa3bc17302ea09faa39c22f1fb551ae861866aa8d309c47db5465a9c24852a2cc7230e3e5382a28c37d06fe27ea9e1c321065a29629dcc37d06f22c0a967d26307fa4b3c01153a78af205828a0c6310aa64502975c11b07464baa101c17302e2080a193c28d064d4be6af094f2a44b3eec1da8f9ca2230ca488892f6a41f17bc22e51fd80ee081a8f2c32f21c5473641082c8a34b1cb41d69458a2df0ebc8b7933b00464e9a8b7c3af09ce02bc29e815ea2d7359c72684f31cad45361d78284a26b0e9c08d8366a23750dc12a51038572095287fd0ff2b7942d634e802322050c9e19383b695bf0c8456f504986f6574a07ad18509a603d2815c4c90d6d20c6194919d25ed1ee6199806d078202ee49e80ba8cab227cb3046158c2a01cc3dc883088db11b432a47d58faa1efc05e4ff58e423d069d0944c9bff0cc48e64ccfa996137a604c57b0afa0d8247bc79f11ed2ee63a8871f0e252ede2bd857d25d92ed619b94728c0318043ab4baf9f2e08c47584b938d523d1a513cb931c950f3e5138f4f079e3eea513c3d3144d2e4e72c83d11c292dde7ce8dbd24120b7c8218fde96a316243af904895bf0dd415b8adf07711446a37885b2c761444287902a96430de48864adfa29a0d22544c3ad226a42d252dc3e51c95289e1f38f4093330a5452d49958bd63fd2415c67529e51c6625580228cf73a7c3a845dbaef222a2247c4bd091d169e390879a8b0703448c244d9815e0a12267cf4f07ca3852245d11b09162ee42678b5109b2289c1c98b2107061c6cb9e8bb489b3133c5a8848b17724ffc5da44cf89b22ddc5da84cf0cf6) (q (ReplayFast.packedGroup 6 0x11b43ed87e11106010c42b88691faa547c79193e908524f747ee8d551a9621f432a53e99f9e138c26d86a10d9e121c8178fdca7733b346848c89191a06bc8d081b503961b8477c8f9d09be138c303874d1aa2106cbcd446d9f8a0fdc7e785df1a1200b40bf87db0fc221a43db84e3085233249dc8099007e020c6de93c31faa4f747ee8d5504ba352c2368f22a7bb1a8c9ee53c383fa54629dccfc51f9e34242ef817f0fc221a43db84e30852547c9dc8f2288db1e9c069846ca7733324965886722e605fc3ed908905164ee477c826127d2352a9dcc87d017d1ede35086e10d9e3f547ee842f27b9112e7668d09191a12b49dc8fc500861edc0d791a1036a072c6fd844b08763be47ce949b0c0e354439d8d128f6f010c2ef8d0911161f843db91fd89961354a8f91fd0cc54ee676685df1a1210b423b8ca3120620a40da887f1df2501c1318fdc831717c4123818aa64b1b0499c52f19aaa098c6a58ef9259306dc94dc87d0fb605fa907c2751fb9126e01d8053093607e403e51fd8c7a3c8a8e9c26d1a954706114866ea21f3f3c7ed86ef08ee443a8cfc5ef107d4676218842d1faa443e6fd8fc491f719a4bb2920e915b19b4324942090830bf419e47618e765c2a3acc42903fe07942248fd51df23f3c3578f508b7f47047ee446d9b7a04b472c43eb8112352a108cfdd1df218ec77040a190820fac050811508da0e7c0778437072657a49d680ab014a4a342df87592a261d8410894b51e9d0846af482e7067e3224646826104b63be479187250c62154c3a78fd52b4606244318ecd0ba217b40db947304211d861cf95e9251a10dc10c835d057a02649344759a75a0e7c17386a1035e0aa40ce8f4f1df21d643b084290c6a3f542fe908d0fd221a47a8861b1d9a175c3dcc8951f891d8626d8fcf05221d823acc2a92bd24a34975821929e61dac347926329c24c92236c84107d6028447d846d115a23ec9e1846d874657a494688fb0d4206bc1548f4f0c663f543ac8b1108da52146de832501b23e745c387b90b221544052935b013511b65bc822908da0a7c5c087fb096a21d47e785ab20fb10a426d475985523d3c1d18fbb0eb2489483e83a31f761d6408a92eb043211b42b5875b0f6a41e4074919d16462ca4ae884b5221e2cb28cec75b0ad60df45de8bc72ba212d45e5910f9f9e1544472850509b61cd421c91a6a0fb56941be8291155921061f580a120fa4eb4420507d81420fac964884108db04541d180af0432208483c43eb814211b41f54aa58a8e474a456cb1114ea0cac8cf47938056433483e96aa88db5a643ac87931e9e0e2c8918fbb08da2a9419d95130c623f544568d4b233a0e1c8878a58a33b2a74887c06d03923424766803b2a4d22b605180b71f9e135c5e38387165111b655291230f263d3c19d89d72a26582403686311df2342402b8c2d08da1bb23dccf4f1a9602cc684803703d2523413f479385565a62348c6910f250fae05083eb2d3119e6a6c8b8d053629d21f5c7b907160fac19d92c9176a0cfc964822904320e2c1f58681115a3d3c04c95271a1219e499c88b581723f3a33cc2190cf216c4a9b82bb04a922b67a78f231a960a1413f92f105fa1fc43ef88ad185a504c0f481dd1faa34249208ecc915b015c0598d088f734b2415196988b2755bc5c78387162111b60368d0908aa314cb5e40a188da164c94d80a107523eec47d96fd01de043c0b080a5015616fc04e87b91e9e0a5c4d18a9d06f2299a3dcc28b055222b41bc87b914cd22b63dc8a9c8b7f0b9c3508b79170212d47e784db115a3d3c45a81af033a18d477c8fd50bfa16fc114809b008247f245aca7500da342422a80791faa00ecb5b48ad85520a94a2640a1a53611b42c988b525323eec9dc8d4b116a551c7a786a1052e02dc0598fcf1a1200dcaf880a100f6136c0cf84870d2a3be47ee82831dc240b431d8fda8143551c7a78e59025a36f40598d09116a4a6405b8fcf052e1a8421490c9089211547e290951faa0fdc019919d0eba443c49a8b2d165216ac06980a1013e22b28cecb35179603941948547233957c654e8a592e62299a45ace5902c622d2ae6c2290135551e15282a9055651349e1d3c3233d544e0408d0929bf01b4b52544d94ea01b4684970514794ee60aa8e58a64b060c12a529b88da200c2c9519da33a040a92ec229056540662b6856b075e406281ed6ef1fa9406692e87948fb30a8c1f74593908211b42c994f90fb22e345b18bcf06f23eec1d48b63179e1d8c5c6910f02891f663ec8fcf207a5bf480c503da53657c280cd4f90b261f647e78f4125323eec81e826720314a6e2628e749e8313345bc47d9a9f2164c64484e32dfa3d04b728e5925323eec0a991c50fb22d94581829d2d611f6638a87d90ec61e04a8988b88fb31c5459a95cd0fb2205294cd3b916ca0dd459a4f41adfa22d65a08b11265e2e3a420c4df1f9e21045dd84b51789210626f8fcf099a5a8a2c9c1631cb111b6236969888e701b4992446da9be11cc7a082ab25323d3caa38841116a5ad431992890e0a5b04a26929b28de48343e2884516462c6c2a2854d00de038c59680fd0b2215442c9846cad83449438a944d296e4a6ab5ad6b5224a18c438a8fd503a6299ca5b8a9cad7b3f54b5bc1c91d993d065048a3905565adc1f583911e815ade19b88b50706) (ReplayFast.packedGroup 6 0x112c7ee86c10cdd08461088fd5039212b432b822904823c8c2258fdd0d824ce42718d4b085211240428fc525fe332448187db0b0a4b2c844885d042a20d43208480889708447ea85d90392112c214844927be3f1443987dd25fd112e1088fd50d56072426d9785090e3f1481795bb25fd08463698eb482f30844126844b00822b3456c85f1035e076c7ea81791fba11b47e786a91fba3be4020959f01363c8c044863f2b1a352a236c24d0db6572c04d444b9d9a11b47ea85d92342112c7e78d09042209346448c8d0936117402185ef122248cc3228670893710c4432919f1cea1b0c7e28fdd0bf6186c439882509964a42236cd590421112e10886db2a1d0fae66a937e84234bec6848f4f116a34247a78ecd04223f541f584290896490411494212dd25414b75808d0c925524008803f022a36f4b7882db05c23e747ef90830bda1bec17e83010cda218c235d26329c9112e2ec81c70fc221a405993df1a964c947ee43eb9d9a17646848f4f038e138c3608fdd233e3f14b7793df10e221cc3f187dd02fe02cca1087b71a9508467668f4f0bca1b4c1088229115908464418fc50bc61b4c2718429095a071c32b93b51992240c3ed858525961f8c844885d016620d46a58481264a11ac7ee93e12bde16b479140878142021c1088c471fb63b341f5846d1d9a112c7e781af006e547c791822f0bbe113c7e2803508ee126c2148403105221fc8fe449b889e3f1423b80372a3e3c8c31e8865292e1a843648d4b0cc630a47ee444b889611b67ea81b728fe3be2185c30b0a7d0fae7ed80372a3e3c8c11783eb1f9e1ee47ea846d0936020c152930489370fac7e780372a3e3c8c1178429190e3f140fd81e50eb23e7477c887110e617f43f187dd11f20004192819888db3f547e78fdb006e547c791863d23da219415786e5292e098c2368d4a87d700dca8f8f23045e177c31e844b1faa0fac21484491f8a4bc40bf8fdd0fc221a49ee43eb88963f5401b951f1e46138c3678fdd0bf60faca4b807d1a96015c6528ef887d700dca8f8f2303ca0abc77c809b194a0faa225c6e11d69084604380a11e9e112c10889811faa06f40e98ef91f3a015c6294343af3a01f422084531ac108467ed8f4f04223f3c35980372b3e3c8c174863d068610a424d8fd50dde174c2f5930503be3be224dcfcf1fb6113c0fc8fc5260a11dc37584bf0d2a2a1a1a1c2111f9e2194377910f03f2134453d42119e9e00dc7ed93b11f8a1774acf8f2305d20844214845506863f546a586b1164a2fec3f890891df221d43fc805727be0a7c6298fdd04f24892108cfdb09c6136c243849b1a9656cc35081f910d61b1c02b821088973d3c0438c89191a3b3422581af038a07240d88f9d1faa3be402b940d2e060c24b86949490d700dca0c444b9fb63d3c7668231010e0284225842917863f3c3598c871f8a113c377886b09962b8a435cfdb1d9a3d3c22584291f9e09544358c8b816e352a435cf4f04623f3c6438fc5089e3f54265886b241d321e23b8902978710a4118844908aa3f147ea817f0d621f845cbc8690b55112e7ed8f4f1d9a08c42258fcf0f721bbc432c4cb1d051ee62278fc508ee1344481444b9fb63d3c766803709c6136c24395b30d4208c422786c71f8a3f740bf863b0fb6215cae98ef900ae5cba043c0870082112c12287b9035e41da3dccd091fb62b647ea82450082547c04d8f23011218f46a58865172e3be41a787b8972f091402081db20ed219604181db08db49f477c444b810e010468480a11e9e112c0d781d5031a3f52225c041089608a4a8282e888973d3c684844b116a3d3c684846d08524dac1a1cfdb1faa174c7a786b10082022404d82391e4618f42f58ef904f63f7437393df0bf6137c4388487068517ae2fe861b0b7f21a4b80446d9e9e34249b5937d09c5112e7a78d091fb622d47a78d0926d634242258451087e220c7e285dd07ee01040448f0d01363f7411c8f2308da3be40f096ba88db05b431d86a72bde17fcafd87e50fd21f8c43790a70ff21c5c432829f06f25cf2225d36b0bd6010427184db1e1a1a842438fdd0c76112c77c81e10575112eaf795ff2ba5021e6848fdb01423b342ef844b1e9e071c118888b0fc221a423684290166352c0438fd50d624f7c7a885be810f22d411881c7111610a40598d4b0fb642246438c8b095a220c7e289031992161c23a92cb10b63c347ee8b971e464f84043927f10c92e5e11881c7111602cc6a587db0fc61edeaf785ad84da3be2236cd090142112c23685ad29d6138a2d6c0a11d9a3d3c0e38fdb0462222c23684ad0fb6215c84487e3190e322c6fd8fc500de240c664858708ea4b2c42d84e309b61a8436384871fba57bc77c87b71e464f840438bc30b591ede05991d288db22d47a7444b9d9a34247ed844b045e3c8c23681b50f6d11b67ed8ecd089608bc791825d1fba177c684846d08522e5c7e7951f007e010c6de8fc51a823f54ada93dc9a83547c0218fc5085209747ee86e109be121c31d825b04ae352c77c8f0727b235043f24b97845e3c8c12d80b51a951ede12b8ef888db3f6c2ef846d1f9e547c271803f00861b846de8fc51faa1edc21795b488db09742368fc50cab010ca8f446da33a3f747ed86a5095a11dc53d8b970dca547c9e1803f1b79112e76685df1a12112c7e793b91116)))) (q (q (ReplayFast.packedGroup 6 0x5aee7459782a4270e6490953378b0e4cda381c5c90e0538360da8e0cad6f18bc3aa5269815e008c93452a18eda4a82b5acca9177d5a96283885e9aa70dfc6a95121a242465aa36c4bf136d4b0e25f8b749edb099413e86e89eb7227c96188a89aa720546a99065223e15642ab946c9b3336647ad84f31ed95a8e0bb8175226a252287fc58921fd5a3e2a8874ea0bb13442658b688d730eb435c4eb9818a39fa41dcf6f1d723ca23ddc4b520b9155614a80a308ce02fc41d87bb0ab2155299aca0b263628ca82ec88920ba4cd28e6c43723993a060db8cdc9ccf35dc7338e80acff153403784c7105d4c5e98b94b0aceb21148d8492ba0aa24aaaa3c06f24a94a4e2c695468f8b51bca5b87d10f8a143c4079292a62f4c5c40b469b8d364d9ab25c75b06cd5896585832b14dd24f649e80c2ac1310f46895603864a2c52affc0a313e557ee135826d2d7157c6b8b8e3705c23742a35ccb11c3a073c6e753f7939e4fdc52f455b8b1e156a4cac99521314fb69978b0e925724ac9f68b14a7e313a4a35492b92564fc2ae5c275269155a62488846a7e34fc44f951f3ab6619dc8f9889e82931974149960302921564ab451c3906a43f48e155c786720acaaddc37f0f2556ce32d95acab4b02bcb5c559f865e464a3c9c7930ab21482ab7c3a525c1538e2608ff0939308a41b84307860e27222b7c58b0901056e0878769074e041c0ad856f2d7146d6a7191b51111552644f968ea62f43f498b510b8b1e442aaa3c58f091551260628cc0a6bb004401f944899ff3efc67f4d7f812e412c096935c861716c46bf430986120c2a907d20f22ce44926bfc5bb0ce100be0178d7eaa3312d42658b80aa270b6c7c954eb848228f27dec0cd058933fe7e38cff085e3ef2a72c03b0575536604091c90aa6016422c41178aa21c3c3a740e981d2045a6fec10f1bf951f61fd83fd28f9421e0289086a93700441625497892e0252756c6331d5928f60468a3ca92b01b46724ca591ce3292a46c633067608125e1cbc30c21483e2f697269a8300e46a04829a41e20a476e547b899629baa39c4cd177921fe43f8e9d19ca073c7a351fd8cda47f4672544d83c2115401d94cea85f5e3ca02534d8c76578269ecd49045a34f28fed1fd1e8923e647c8e14a59f222c9a692cea83310a4271541384ca3edaa03c055218d4fa601d9500a377013cb3a473b8e761d34bce91bb0101483e414920f1d394f0e2a98080a7733c3c7cb822f1d614dfe16e8fcc9ceb134c73a537d867e5b6a78fcec9045e3c7a7dfd37d1f7e10c467e537d885610b4680536b898e132c5405325a64a3f42960cccd1a0608bc66f4da19b423aa41688d809b430b3c16d8da0a4ff49fc7e44f159e2a3afc1178fb6a1ef4b0487b5331947e1c4a93ed27d1de94c96762822f1e354b0696081b70386333297fcd3b045e34f2978c5d9039e50bc92052c19d8a34040da8ef2a52313a4b3f527f9e3208bc761527d9d0e48a61178ed8a44b048c3258ca0a41f06d467251fd816a34fa8e9c70f219508460b88210a34318dc270519d87060e1c505510f96224a7c5c350c181c65b1283bc12d026a5a1cb6186f90b593c362cf93309e0f487482d4edb9baa34bc72893bf1bdd3ad690e8160994304d4ae385ac8cdb19b467f80b7194123e647c8d2e9d07592c1064d61867248a26a2c03b282930a6392833c832b02c461481949a83476c03c4ca58c224b02645c0e300de3482643c1bd19ad30a602d80b097f702e47274bc38a4e1d3a592c15502c9140e281901695c7321463c84f317e5260684496fe92074304af748f9816632da3b0c6070e9a1d8245ac325028922b61188fd08687015c01b834290ff21fc66681d51d8921fe0e481c71a0120a6b1281c70362335a26ec487085213723dccdd50462394a3dbc5fb0bfe3bca3acd34d02fd1b0e17e9082882310a4208466d817202cc6a246638bfe3b6c9f745ad826a048c2c0449b8bc600d40da804f085a5b549e8446d9526135454844578862357a0cbc455010100060008196880717f430d887110e61f8c41281970002100a1a9c22906a5112e0de9796842317d4931418b8076015c0ef807882f3014c03e40a180ae07b443540878142021c0bc82110896062c766444b842209340bc80370136115c7ea80892a3e3c8c225846d0d86543a236c5d91f9e352c7ee86a9091218fc817888510ea11b40d7970488db17ec770861b1df210a40f2970688af1b54ae5444b842205e401b846c84234bec1084215890e41f2108c17904223f3c7a78037042a026c0448c8a842b05e41088fcf1d9a3d3c01b82290482025c79182151faa1ad40e484570c86126c214844b1f8a0fe4a1e85ef1222190477c85ad0cd119060e4860a8b5b322464680570b5a322a305c5d90bfa3d4443888730fc61f740cb8001201916b60b9860b20965384af586f928f5126e0e497851f8a10ac22544579faa17647a781c91f9e3f74376886508524f7c438887321121f749f08003201908561208f23045200dc6448c8d089e3f1410a8fdd0d7a2194221845709362194214844f08963f1210ac0371912323410a84290886115c225849b835e07140d88f9d1df25c0cbce853e8897132c4814215806e08540d781b100fa015c77c4215a5fe1f6c3f190892dfe41ec77c8d4b03da525a108cecd1e9e00dc10895051e46) (q (ReplayFast.packedGroup 6 0x4a7c51a8f750aa25a0a415d6452c190ac6158875d0e36152c1b7973d2b7a0dcc42d8807223e0a8c99982b5064a20aa158c0e5022a162477690d7032628ec15887a314c223844718325253e4c1c51a8a250b2243e4318925328b2439251dc0e5022a162477690d706de064c151973919c20e2c976821926664a844718a3b2e1a276c836856b0aee1dac83c87b5064a4a7c31780cd1a6e28d45168a250aa252bc8aa865b11da413479e4eeda1ae0dbc0c991610b1242448a98b9b10ba0c9494f883521fa591c5b080d10b2215448aa945b0e0a0ffc5ab8eed09961e8c9268b66a2c30dbc08a8ce111ee0e2c976821926661ed43d1906d0ad615dc3ad876b20f242440088027019a4a7c8b091978aa24554afe91cf2a9d45862c4915309162f3489cc65b2d25439695386e6a1af0dbc3cb4eed864a3e7266eceed19ba072c746503586de064c15197389feb16f431487232e7516662cc9577283d3c963578f469df7388c8558da897732ee43ab4d55823e4144673802906c20b0c9734d0fa3a61c44a3244639a1e14ec21184629a1f40d4255857d1d6930b6872918494c3064c1c696c691ef064ca6448ed8aa6473a3ecc7230aa659a23cbc19311ed0fbe1f791a48dff06cc66946818662550a1f7d72d2b350f862c3858509150e6606c8f8e8327064c1b783978f46021a0c9c36f03260c7c19b833b072e0e640b1810f07c20fbc0a28a5914aa152c98285a38cb62d421f7c1630dfe16242a593050b460fbc42d911f232e2a3c5a843e194a2299c53180e512a6439c068937714c90e661cb836f03260cec19b839914b2275c8828a6687330cdc19d854b0b120c7cade885b20ca0e6434089cb01c60434b6c814701660f82340c54b0b1244845cd89db0f3e021a1ccc58914a227344768f2511d6039494f909101a24c1c5328a6b28be29843cf8399080e1e5a1e6c79f26590e5e1e6836f03261a041cb83370dfe24dc49d931b1c322cb237fc6ff265e4a144e189c11c322f2a1cbc681079a064c5b18b53099a196c14d81630fb22d94ba083972b4a2d623ecc39b0f3e458468787ff1fea4ce47fe4681866e0dbc34096ff02891a061e6833706de064c340854b1df61bfc98096b48dff0e6c3cf86ff22710fbe1cd879f1a1e1ffc1f78d551f9d1a062c481932c9e1f621e6c3cd07ca0dbc04343cd866e064c1e681450d020e646164681866e05140c98681185b30b47acca3716c648345e74c2d828a16243ec8b9b265e5c323eccca916a91a061b7879f0fb10f3661683c9079a0dcc14d8680985b0dbc0c982a306760cdc18f911507de1e7c3a58c2d0b22452c51587a925dd3bee2c4964e985b435c77d8c2d01c627ea77dcefb1eb24c6c4fc4f5981c63d6286bd29301ca593c559932f253e2d727acc54b00da474480d4f2594ce591c4e64efb94a22c044f880e323a928ae85593210589225e2658a2a9017393c35a8e508f0f526c9a84681a6ca3d621b4d46b2e0e32ac0ea8ddc843f0da410f96f92c450da610f8cd30362337210fcceb2df23a9208fc11f003e087a0c9c36903260e340b195e923024d2404c926883270cdc1c5836904324da434082b529461dac3ad8577022a4a84a5282a320da064c19d831f201e026416480cd10161e1c77d480b8aa22394afe91cf112d1e1e3c38a3100da48ea3c3c21901c630b49498ab3070e1c6c17a880b1012435c459878702993bee52c929f15292ace5e5870d156530b68738b2c912f1c4444b419386d20e2c10c94a30d024da43b581930726058c807931e83270cdc1c5836904324da434082b529461dac3ad8115294a0a8c5db833b201e4c7c1f28099012e41e400c91c9063e30b42a582192b7a064c0d685b10576095432b96928327216c88f880704320cfc11494f304fe519c99c93051df63c943e6804f297620ac0c99692a9772a3cb494c2d863e152c10c95bd10ce45cca5d8d0b185a0a1404e80b1094612b4bbb54bb8a9656f442d911f100e086413f9467013a52ec4159477028952ee2c497032e19519e10c94f304fe1a54058517d8b0e45f2497d4bb125d45f626594669057039438d882a8f0f45f43c3482b85ee20ac3bf570d9476593c4ff4cad837a32b2b83d46b0392071c65f570380da5b62b7fc29b07c15bbe75f82d51efd156e32d855aadc70b2471156d98a96038c8e89152accf152c071966722a55b5e6e882d11ba55b5648a96a6ad97152c87f4a2b89aa28aab63c3692c1953261c594c88cf7135c33d56c1a34e1e6a33dc7a321f218c433d5287a50e3e72b5ec2dd1ab5266626a8998ac730e7caf4561d89a258e2b03c4bf1705572e3a488789b0b36141f04f319e6238e2175ce491c720bac6fc4f618d463d828e7c723239d53261b494c8aa9f1c44973547780da0a6c56a421f843e41e28d5c4d123554a0626b845c899f0684137928087c30f842674107820e572cbb353dd896658722aac4b30aa9115e3548456920706ec481434383d20d0a305c1b70c151d860f587608c8300f4bcc452f84561902291c52f0a452b262fd8ac8a51b553c486476d8ba64f72110c76d04414a1e1e39606862f573c18b41178e3e045a8e9c71f23a5354629b8d50a3eb17349465109a8ee442279ac2291e6918562a686149d3f0eac8fa47338e663a7a291c523250d4a9e29a92a695931a8c564518d8e464632922c3912489) (ReplayFast.packedGroup 6 0x42dc2a0850f102a205c2b0880721fa0bd43ba82b50e0a3c1448f8af090cb21944c98aba90cb566c33a869d10862b9a3e2c28b0f8a1f2a423c43d089a14fa031c063061120ae68e81b51df906ae0d59566901f3d8c7b890050d6a3ffa3e9c7d31eba3d943528f668fa71f4c35786a91ed51f4e7b08f5e8f97336c35686b320011f1635586b51ff51ee6b5e8d648f2f019cb33468185ae374a300cde52d5e08ac70745a387ca168a2edce1303aa32d22d1c7b91b09156e5d78f368a23225486945038bb658ca25bc75d21fd12462a585892cce5b6416f90fe86df46c4245435f8e461802158c491283d0ab62ab835e8547219428141938aa2560206bc0d70546064c1b783912c190a8e25b80d7055a0e4c51b88db0e4a0dbc0c982a30f8a1a044eb42ad8a96162406b836f032646b442e861f05461c9425b8393055a172446f85110d02491446142ad81ae0e4439284b707260dbc0c982b10f8a0ab44ec8897066201b42d18c6f19e616442a890dc855b035c39287c503260dbc1c882a30562152c2c491ad10ba43f486b84b70726225c15687970ab6138c3d747c583260e44bb4819d0cf60c6a3d7c1af00da5a7a3cbc54b0b1246b442e90fd07221c9434087c50ab756cc4e942f9a36228ca156c54b0b1246b442f917510ba187c41a8393112e28b432d91b116a228d450682f901a2156c6ff82ad13b5168e505969b1465147e07192948a0739d45d484c7177512de0c9836f01ae0e44b0687970e4a140c25b851f09c6168c158801d002a26fc4c5807b1cea291a2d1c19306de53743d785510b2f164404c812d2bf9147e0c9836f01ae0e44bb494dd0e4a165c2cd851f0b22494c2d183fd07f241dca3145a38cf653d228fc19306de035c28183910f2e583425b875d0e4a168c15889bf133a147c4d845a387221c943e285a300da2a5498d8a668cf70264abf459783260dbc06b850305460e443cb960d096e53745da87250046137c15885970cf51f168f592450df6424a2cbd2db0b22494c27485532ed21c9404b812d02464284521831b0e7a1c3c0d2819d0b2e472410e84612dbe440a25bd7690e4a038c5e789c3177a0ac42c784cd16ca1d7c086931b096e2f2c9948bc70b22154445487cb012e1f145d584e300de4614ab987cc8f8b4b6cb0247af8b4601bc5a5931b1745168e3ae80e30b46043442383850f8919ee3e887af0cf51f465e4931b16c51ebe05184c12ad23fc4b3a8b5c8cf72d6498d8bc08b4749545ae4597aed247da1e7c3cf144d156e0c9812d1481147e32d84328a07035c392858906de064c1c8960d01c6454c42e861f0a0644bc288855b16aa46c42658b5f2d421544534851f2489156e2c4912f0eba064c26a858922a6217430f80e30e4a46c4b4996a10cb6298c24592450aa2147e38793790eaa239402392488a23064c1b780d70722583415194dd0e4a045410c8bb7294641b415893690aee00742db801507f2431483b946304aa0aec84984e300f6451c8d889828a0716240c9836f01ae435c1c8960d22a6217c8ba854b01c61c94281851116ce2efca7384cb0e0a322cb508bad21262a7a288c72509aa144432d858922a6217441a91b72d2514462c4915310be45d42a580e316ae5a845a894e7151e1c1464590931731140e2c4915329460ac43ad89a12272271a21ac551025a2392158d76926660af404c80971f51085610a867e8127024c51f40d7a06a0ac486b836f0326035c59a893713f624ec3ae82a301c610d43d1960d11ee0dcc581810d283e1f443e9880f22ea2c8c2c784b7165219ec4998b1a886b0ac406b90d7166a27ec0a28b23086a2c0ca37889f2b6510d61588b23208e435c59a875d06de04541c592ed04324ccc83685770ed64da449d893720f21ed400880cd0866465c59644338e1a03642cb42f98b22140a06bc2b106de064c2c480d70a9656f442e885f0c3e468c8ba82f90f46583447b8373062a1c5428f851b224a14444fa84d100de10d48c284330c2603441ff875128be1c144fb854513f114462a5912f29d22bf4b3384d115fe034421983ff0802517c58042f98a9656f442e90fd028a0be4ad989f68a07561ca2d42f9828a152cade885b107a41943ae851112c60be40a296930cb62bfa17cc14505460dbc08a8ce107164bb410c9333254215ac08a875d0f6a41e40088027019a038c26a885d0c3e1624b5091b12d26195c32d825514aa122c58f81830aa25334afe40d78562435c1b7819313fe035c3d1960d11ee0dcc5838b270a06507a06bc54b028a406c26a80d7160e168c59340d7822a4bb43ad9139164d034e06b80d30f5d0ac681a836f03260ac4b06837329210ac615890d706de20ac38d875d05f228a451b858f0cb64cbc504811511ee0e2c9768219266615ac2bb87b520f24a7c00880cd146215448aa8ff72bfa1cc48e28a2e85f30a8c3ae836f0ab60e2c10c9333056a0be2415c0e50562435c1b78193179e2ef441584cd0cb60c942c78115156616442a888f707160864999906d0f6a41e4a57945f22aa00440668fa3242210e439892909057296c51c455b9eb248342ad8b5285633bb41b782b10a9628ec4159035140920ae0c9882a940b1d7438d80e50a961624b9e91212b7a467442e885f064a4a7c87e917501fe281c06885910aa245545028705296528ee1588eed21ae0dbc0c99035141a))) (q (ReplayFast.packedGroup 6 0x541404d801f0e1e0c441ae905307960f4c3ec4311824604cc2c6810709d20b2419b838906c615c482888ed0fb2189c18883e72175218e037849090370c54b3947ef8e0a53521c6c31f2c8d0c562c68107062a1fbc1b5838d2bd21d4a3f7c3150726163408388630ea7058c08781590046386218ac315014e152c2c495bd10ba43f4b2f80a70a9656f44339173103e16340838551020a043c2c8877b28c645541fc804701a2036c3a980ef29aa206c527839f025e57a49354753814e152cade885b223e520442f9175021e2414197910d165603fa18ac105014e152c2c681070ef61d8c1bc85510b120c5487f8be50e2a1c1418f832d0fde1d4a431c909265e2412418c91329725ada416c39d122a218a40dc08301de04140538333296a0efc1b996fd2df62ae404e84bf112d1f3e2a18585235a217c8ba8aa48b1b5a0481080a68a9348b4053443381b2487a1d0d33b24d25ae2159d6891551068e77f80828297572c10f40a782960acc08281a3157a0dd40538aac82970acc08281a3157a029c1978aad0776039415b88151032201c8ba913305e21f3c287819115ae20c45678eff0aa6034406c80670106041c31b85910a22290c10483712db6475a053c2b3020a052c05389ea8567068c55e82b302c627ac1d08af7241a152455643a183462af4159816313d60ecc092891b123a44149588aac85670acc55681a3157a0e849978af687431e7c1598aad03462af415b9285020e16442a885111f5d0ace48d891d072627ac071854915ee3bac9588ad72a8e041a0d1c1a305660e3c57b42b386d60acc4f58549155a0e1e1c3949085670dac48e8163270616443ae81070866331caee41a3820a052c4f5832f03462bdc589872115ea456414e86750782206c446921915c1068e082814b13d620b4053c393020a0e8421b80a7020e03641c98105065e151c2c691990e1a224403682e515ee020c15a8339158d029e077810f0b3e246c48e84e90b22068c55e87250aa24a4402f82b315d2029cab68e2b2956414438888e483470e4c0d1810485670e4c08282b307432af40d1c75f03462bdc1bc88b12c1d068e1c9810501de068c18f833311290ace04e8393020a03bc2cf87252522512c20b94b5065e0f0440a883d2b562b820d1c75f07660cfc1b881a315ee0de41dd881721fa251c083855122e2034447287052b2e2b820d1c7251236247498d81070b22068c3ce92311511068e2a885910e4a167c1d981a307420ce404182b321ba52521d0d1a50d063cda0d1c29d15e9052e0d1814b27fa2af20d1c3b302862274556414b822a052c2ce80e30286246c48e959b065e573c57a86992d8a068c083808309d216442a8904d0532192c8aa89132296206406885cf22ea03ec20395da82970ecc0a1814b15ed068e4f593fd157a0454071832f0766246c48e814b113a5b1457b8aad020e167439083390742566cae785910aa2068c9f888c3220e2392461c59109d252ac4a5812f2bba391244ec14b15ee27ac071810505ce0ca41bd90e7020e0eec85b8551102e15642b090fd2ad61dd438296592bb9052e082814b105b59c4556414b8eba27acae8814b020d15260a58891020d10661c4833725420a9c31792b482971544071814b020a0dfc19790b7077615642b0881722e243f40688397acbe23920a5c89d06d61064a2f94630e0a052c1cb811506d615242cd85510b224fc457a8ad706d62b84aee84c509c63f222a4c59b066e15442c8851109e210a496c93f12bba3b1c7cb8fc1066233220a5c0d115d2052c96c8af50cee152426091c72a91052e574814b15ad106644e836b07fe230c574891715ae23dc20c854d0cee12e403791c71059245e3ae92d915ea47cc57048c3913a0dac08a83370aa21644288859b11864b649f895dd26323b1c7cb850105b636e2461c89d06d6230c47bc39715e9230e56b889d06d60cdc2a885910a221c946fd87550eae14049b988c307ce3a0c98948c39f2a3b1416d8db6913b2af41c285510b221444408946f056a227c44e8705219a163c570489d866e15444728e23231204bc1e38e3c8aaf162444e43498ab2155c1a44895ab86020a17ac06f2d0a1344b52410795de0bd44f4889511862aac21b809d0a96041c08293ad15ce237e25f85a910ce45cc4d188969187041c08288c322da2bca461c589020e041417a89e906522254b568b1315e1041e44a82f513d2152c0b1838d269202741b5810715e60e4c8c0810f20f209d4ade936f10b62b9ca718cc715e1225655d82f513d2225408283931556230c9978af291870bd44f48895020a0e4c555854b2b7a217c8ba8eff01060cec17a89e9215e14ac48c8917242522562a582f513d222541b9837506f22aac57980ef2dfa5bec573809d097e15042d4886722e6225c18b832f208a2bc244bc083296a4b4a44ac89510cb207489f8864912b0bd44f483bb077a0ca4a5a89a31555150640a881d107a44fc9e242f585ea2bcc2a090911555219680b848a8a83038c2a0858910ca0414092833707120dac52083ed0f462bc426a82a72d42020a432c54b2b7a219c40f82f52d562bca3f7c755283a020a2a0c2f515e64ffc55d42f585ea04143cf85411556586c33a88432d522b9a2a0c2f5020a0e3c55d879f05ce0adc0928e390fde3eba17ac865155616241bd80e71232245c19092df0776) (q (ReplayFast.packedGroup 6 0x2b6c04186310672596a1e5c395014e04942c4836b020a0f2c2a5832f2b7a5ab443389ed103e1e743c283ba87971da42ce812506d60414053832f01c6591cb6280d1020e1544551439587960e9c390927716661da409280a70a9656f4433881f10be45d442e861f022a5d7c2cf836b020a0cbc8d883c1020e0a2c2c88551156a14441ca80d1255a038407f43cb814e04942c4836b020a068c49189210a960cbcade96ad10ba217c4338af90c3e43f48ba881f23620eec1e0810706e60a2ca5a85910fae04bc2a889a30c66516c28888e5156217cc382870f159e498c3b980670cae478410643958aa223941cd87410e7a2b4a1c9c33910610d7e05381250b12454c42f917501c60dac08296c52a46041c0689314840715440c9c13911c9053e2c48514824b053c42f9175029e219c8b9812504060d7c0c98393020e164408281a3022a029c1e58437072a027444b84cb15c90f2e08281a3014e27bc0b291192a450e564d18124872704140d180a70b0a408442f9175065e03647c788991bfe01bc382808320e62b6a0c9c0a7072a16440d1835f024a0e4c4f780e3040624844918115014e152c57290170aa20cdc42f851122ea45fc04181932a6619bc98c870f08310d7e101838f014e0d7c1cad157020d0d7e1018125022a40e40b290750ed216742c88141062f00fc9194203814e152cade885d0c3e0f2c0928203020a0c5c2c892b30e5a0e543cf8551066e1ffcb54923106be5da434b869e862f068c0928203020a2b040d1839313de038c08680a70a9656f442d9065028e02744c88aed0ebe0c5c4318ada862f029c0d18ae509965224a998b508407080c88680a6856744a4ade4203824a080c1bb814f10be219c8ba881f03462b04053854b01c653dc04183170d122afa101c0a70a96080c15989ed2c760c46433881f0d110ace0d189ef26e20492101c373014e049407796fb013a152c0d182032dfa237c5764203814e04942a582b32b7a219c40f831104060f02188c31729690ace09282b30622268ca5a431186e6029c07796fb013a0c44b7e8aeb097e15041e04311814e152c871963a85670494101c31f06664aec8d2414fac82029a092c125020a0acc188814f04060dec1ba89de840704941598311029e0414053820306520394053854b25b9053e0a78721029e1da408a83a506c6029c092831102ca0414159832901ca152c8ff927704de0974b9295bd0e92217c8ba810300ce58f41b4820701050c4615980a70a96049408295bd10be45d497b80d110ba187c188814f075e57a49a7810f07ea008c2ce87211a9e4564b7d852b07960e6e2c8904d11c90c46053854b2b82053c09281050566029c9938329208a200c55f42b3829e0c445508769014e16241cd89dd0e4246f4159439b814e152cade8861111a053c1888aa1024a04143908b1322b20514b14867520562a9a188c14f024a0414053854b0b1256f442d9065225a277405388032a2a0512101d32713bd053e09281a31562068c082832901ca029c2a58d3715b6154c5728587202e132c4af885d01a220d406c81070b222394a2d870507fe11f42ae90fe824b04940d18311029e2ac44ee8907120a043c1cd83cd2e7d053e092814f014e152c10192d7020d0f4e42f9175071b039494742038346080c56081250b2215445158511056e4bbc95187411f5d0c4610181a3014e0c441c68b9b15810e36092814e862304940d18ab1029f1e7c72c41258406029c2a581a3029e04945588aa1021a2a9cb0f96a9155104961d98125014e152c0d1831123da16a442d885f20ca45d48ec8eff1582242c48480830aa20e32188c0a70346153c18890171952216c041906523b22b044858909071b0cec9094311814e2e6c55b414f82c6068c05389ef13ba0394390879f064a34dc4f1814f010645f44f242038346080c1888163071e27ba188c0a70a960c44ade885d10be187c8ba838d079746c4083438d81ca029c2a5937301a2495a101c0a70a9656f442e861f2362041c18883252c8e034408a859107a65bac42f9175159e019c2a88eff22aa0e2c95080830e1e0cec101431183460e3c55841a3814e1634083859103460c442a8851107961c148aa80d1096e0e348bd44b78fb212dc18880a706d6162484885488fb3163408385910aa20f2c382915501a212dc28883110346029c19b91890b1245ec1ee96472cce0cc4033960b010512de18880a72e6e04121e9d09b29fd0c566a9837f07750c4618a858d020e029c2a583d313c601bcb42885d10be43f48ba8acf13ba0c4406885890eba03ec6ff84b70eee0cbc041948703260412188c0a7062a0f4c4f1968510ba43f42c681070aa2162418844b7862a27921e9c31513ca0c542c681070a9e029c2c3901710ba217c87e9175062203446ff8083072e2774b2f9072872f0c944a943118b1a0e5c08341a3814e0c54188854b0b1a041c2c895bd10be45d42a8851103460f2c38291552296034409783ff1bfe388c8d5808313c641cc849871f21650f2e053854b096d080e153820283470c5418880a70a9656f442f917502ca0cdc19d81a313b90c462c681070b2204b4af180a71036041409683cb0b1244bc3ae83112122454c55b96e70a925a4c32d92d9157d0c4640d8105025a0c441e5c58d28be041a188d6eb2dd2426c09181330b1a041c2f980432dce) (ReplayFast.packedGroup 6 0x3682146c02112ea05c4193808307860c8c196817b051a3a6a1e1c17502e20f24a104327804225d4193893707860cbcbb48f9d06da255c83f83a911b10f0e0ba817102e605dc19187a503821b4439e8255068304e44b74327804205c40b9817706820dcc1e1897513820c84a4088b9103e0ee4193808306da255c15b8f7d1d4e3b940d88322864f00844ba89c10642520445c881f06820dcc0ba81771e6a0c9c19143c382e205dc7118705004225d44e0910b1335095612a931101050d06010817102ee0d044ba89c1027236aa1a0c17102ee0d04b928321025a558a1a0c17502ee0d740b8894912fa0e0c79d432382e205cc47e83fd0f4900861a08021078e0f7406b817502e60c8c66c828086470d0401083d907ba035c041817502e205dc175cd8b1b3e04e4168872880430bac19d82eb00420d040b88173040a172c00985b902ee04fc09c896f2d8618dc90842eb86820f0c17580210682035c04185c702ea05c42dc817706460dac47582b70ce2367a191c17301ae020c0bd817702e20c8c1eb82ee85d70d0417583c387860f260b88177078b04e46c342eb804205c40b982eb078a52341e443fd8c6608121e4c17502e2004c0b988e904fe549c10f42eb8042035c04185c70b7219ac17583c5866e5da2175c17502e2051432e883a804300541a080d70106172c2e38171004a004c01085b902ee0f141ea89a505d60aac33581450cba3e347d682cf1da90bae1a083d507b605cc0bb82ea864705c40b9817702f60c8c75988d51d090d0606b808302ea05dc1e485c702e216e423a841907fa0d049368ea9045e427ca50447581ae020c0ba8171284205d40b880d701064c442dc85c70f4619aa1e4c0d70106171c0ba81710b7211d4988866b0f460f2223ac3d10793035c041817502e205dc7668f851e465084167822b07924a1a20cc17502ee0d7406b808302e2004c00d82a711d605ec03c806d19990d061fe817502ee0d740b883411e760f8c7dd43fd82ea05c40bb8f0b1d260b3c78783e324d9025e04b808287f7028c3ea951a87f3528c04143eb903245d440a911f20ca46a491b918a879700540ba92d082af3cfc789822d1f59009e1b6808280470fac815401d8e52367c16c8e94802b0ff41e58977004e14544c5854d00de005400e807b0046166c1fc85c90b9a0fec2db899d0832270c390879d289e1a1c3b487192e42256c04e8b25197610044d89291065e055c56888da8833163c1fe83cb004e14544c58015003a01ec28c897700de131c3e6875d07f21b5c8fa88db02ca0dfc9c88cbb17a232e4660893b073a11d42cc895a87fb009c8fa80270a2a0f2c1fe896700de162400a801d00f60fe40b288cf1976599c068945f28a50ff625b83cb002a0074013851500f610641fe91f502ca557446843fd8a9612dcade841910ce45cc013851523ea008c1fe83fb18da0274468806f23d112de1e584b70b12009c28a802307fa0fec4c7897f00de13449ce885b10ce41948b9854118da0274b1091f511c65b641da96428a830f2c25b80270a2a263c00a801d00f6146628c955c896f162400a801d004e145403d83cb004617242e685b70f3a513c56286870ed212b438c9721013a0dcc592913b10b64194b2184b72aba23444a68ac3264e24b228cd1f502c9145601183f9228112de8fa88ce8833152c1bf964d288a22dc3c18675281e1c64256809d0a3216a2013c3cb07f2009c20c897b137e145425b82971202267c80b885f22ea150431b91b300ce15244d980d918d115261fc945f01a231a22a0c9bf002a007403d84e3228e263228ac4cb133d12de20c89bf079625ec8f29216883312dc20c85472d0258ea25bc3cb07f225dc14e84b70a8214544ce88a9114e13343e0888d0d761adc3098675281e1c6486a96f48a8317142db86688a2b12dc1e58977053a10642788027133a4ca44ad85152f4e0594b3680d91ae1145649d88c72d62270a25bc65b133910661e583f9083225dc4d894630e0a0cbc822881721fa52a44ce441987961064188896a8833152cb1d8861111a219c8b9885d21fa135401383cb07f2196c20c8973053a4c8c35b86130cea1c6404e80c12a0e12da20cc3f928c61c143b940278aa615441e5802712ee25cc20c8966804f154c013898d0aa226cc4df84198b0a5a044434027879610640b28015004e1734b72926928f912de4c189b12036219c8b989428833005400e855300f6154420c898300de134c2718cbc8833005400e855300f61064382873f0e8a55746628e49131603dc44c44198aa259b400a801d0aa601ec1fc8e670e9610641978d648833106427988551c7d1066aac8e4686230c4480d43cdadfa05921e5c0d72dd50e56a52808286bf3a6475182d91af50d267148e3b05a6395a0d1c3e1227504966f68deb059e372a083c0c51ca6380495c8e14820b1674aba40a786ea0adc1dd8815103a203489f83492359020e041835f020a029c09285890346152cade885d0c3e43f48d881070aa20e54560913703271c140c94395814e56f442d90650e421e7c1ca870529ce43fc484890b0ac21d6c958879526562a841b9919b13bd0e563cf87210b3a1544274812510b21d3c8c483d707aa0cec3b093ae86bf020c09283b306e1020e09281a3014e0dac0828589072a0f2c4f7832f2ca6038cb6c96ad1a6e2ac41af806d15f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x172e00a904c8b93005444d45c5802a239a2dbc01522bd166600a904a8b1b00548284557802a414a2a4c0150b9d00a600a80288a8342a48bd92f326391466a1390c28a2b3b144568f46843308640414513a6fe3b0a25bc3311eed1276214863888f3208421b908288eb11d424e82db08f1127672382e11ba5121624285132dad12166b18d65059e356a23ac7b91ae910662f696968793127414243c786d640b21e2c015243a407a1e1c3d9067906fe66e88f1037e1bfa1d6c37301ae1804041409b875a035c0418133018a026c06b83c30b6642621e1c36b21610ee616c8e46801f035c00743ad8266121473f80d70136426c1d643198b86517c38942eb85d60c647bc82d91f550eb61ec8133090a391409c8133090a0eb416f8d70875b04cca9c431985d60b7c1688f8a85d737146d182d31b59026e1b583ad07ba0f54099813f02720c64175809b0022410c6d8409b87ba121406b8083018a326c04d43ad8266035c0418319090a4e621b3c55128be5824afe432385be3a5204dd0f5013648cc00f961886330bac06b90b10b865d0c008950485d7121418c832305d60f741e242eb81ae0bac041432381ae020c1ea83d727310c66191831901ae0f5c1ea84850106509485885b301ae5a1c146431981ae020c24283ad06ce097412d83db11420c621dbcc3b187a16021d6c13901ae0eb41db83b905a230cc14643b9985e0a321dbc0d717da0a321d6cc3518620b445f743678272369c6ca432381ae0c8c09c944718860a32191c0d701061214191834107b204e46d288f31ef50c8e1ea83dd1d5d0c66a658ccf01ea3902007c2a7001d0a36450808d025604fc6e440f5829e03d425a84bf1775053e26084cd09aa2ec207acbc509962eca079d6bb2159029e901926880430314735401d8042007405388cd01e6152c2c4814f2b7a03d442e80d921fa25c42a888e50e0a539cb5190cd12f9053e00e8021014e233407980d101eb152cade885b10be447c8ba80f5106624a207ac17302ee1c941d680ef12fa0c64afa831f06e62c1407f40a7803a0084079858902e205cc05380d122a6591cb33885f063e0cc403391a322ea23bc10486130c6618dc4bc80f512c9029e14680e321ce25c42a888e50e0a152c2c494e71292053c494922b12fa029c1db414f8b12454c42e90fd0e0a152ca738949029e1d04526963312f9053e2a5814e851b152c0b88177063e0c944b789290e0a053ebb480a786e6511487f401d851a04e414680f3029e029c191837306ce0de4b38875d0b12152c19791ad21fe2174433870521fa207cb3083c10cae0a2c00e808306da04cc09588c924b224921b3c58911c2043c2a591ad10ba187c8d889b507fa05d40bb94e721fe592c4b04323a21a03ca171c54b065e4e5a0b3c11502cd029e07980a7029e44341b983b705c6200c46442e386ea200c9b888c4829f029c07985cb02e216e40bb814f05c61c4c4b7831f06460d9c1b9837b076e4dc449243b782ea05dc08a92e086cf44ac43283ba86470bc40ba817706e60dfc4da8961115e0454b2542e382ee05c4079814f02ea0b8c1b9837f0646258408a83670eb6154447287052d950c8e05383058f3a1c844f342e385e203ca146c0f305c60c8c068828d02e205dc2a594e70e0a0c12146c32f0a9656f442f886722ea207c07f92f707760384492837305190c8e0b88177064e0c8a171c0f3076e57a41b9817502e20b8a1dbc3b72bd20dcc17888e12c72251419083458776250440e42f1865e0bc2171cf5b0b125984963865705160952053c0f30b12029c171951512b90b8e079811502ce0b8c4e28345063e0c849d5839d12890d162c496ac85e30eecb26881c85c70084079811502ce1e94197831505c61624b5688dc85c7171c0ba85b902ee0e8c1ae836d010619ac159c1331d71059e0ba81772add029e0b380f30b12152c993832f2b7a2f9443380a7103e0eb4b99829d0289059e079817102ee059c0a7c557063e053c38282d305ba5d2c4b7812f1ba1059e07988dd065e152c99395bd0566231443383732ed2207c19c82991181029e4e2854b014e251407787252bea0dcc26a91268203265cb1d40f381e60cb41e188d902020a7440189ba820305dc0ba80f300420cb41e188d9226a255c1d6893706ea0adc3af832f117e059c56f83b90ab2205440b8819100e203440090fd22ea0bc41a28947226e1ddc4d687050e0e1c2c31e85910aa24554b2c80d101ca44cc4dd82e30a1e1c74b16810110de06d43f093b4878705d40bb93fd12ae0454ab743ad8e5a05cc0bb83ad01de0c721dbc76928610c8e0b8817706450cb6010897486470c8cab14305825a4bba150c2a1010503ce0108975138203cc1b9837f06fa236449b80ef051b1c94afa40f3804225d44e080f305160cbc1db881721fa1d748b880d1065a1c14866858f133503ce010828d12ea27041e183c707921d74010897513360c14079910b135a0ff63829314860b172c0b8801302e616e40bb8937065a0ce439287132d0e1d043a1874511fa1644a2d9595043e3144afe8305108d0f261bf837d06f2236449b8a4f12ad0f1e4e0802112ea0a3418f817502e205dc09c82550cae266cad688ab103e0eec1b9837906ba255a00ec17502e205dc00e43c3825a0a340b8817702660c9a196d5d1262a26b2193d6f10e823e0a191c17102ee) (q (ReplayFast.packedGroup 6 0x1a362a8801d0b3a228493296590d1a172a0a4c14906f60a448a1881520ca57dc40e913f103245d482485590a9644ec05a8ace82930ecc4ba89c901ce0dec0a491af029925d6073837b029259c40a682912286412440a88170abe419441a95f7013a028c5e39489177a36ec5d549738aa2172c4724971914259e24b5c79d1d6d259e32482b692c716c47fa495fae8e1304678495b819e00a24abc1332731254606e84e90cde219402f886e929b04bc06d926920b5252e2e985fd0386186a4a3c5f12e352516113811b10c51f4e2fa87410e7a082c01d836c8f971aec66a85a88f8b1f4c3e286b10f95250e41d9290928318cc374493b8bae10ac2fd96269167027442c48098aa252ba1dec8b310120ef249bc05f005124ce5a187cf16bd08a61148cae862f08a418b49318452500a146c229051924b611491308cf708a4b0940f3845203ca041c67b0105165e2cb80828a2308a428848a7914e020a44ec89d010524969998082823f047c04140d781ae020a185c2290615248e1149150924308a44ca4897912e020a48ec2292881246e1148a3c844308840414919ab1e020a42ac8550105245e97580829217446c0414909a206020a483c22926b12416114935e920308a478048f784525d623ebc7d701051a0e114868291e708a4afc48f184523ce2477c2292f2923ae1148cee91cf08a485648e384524fd2470c22913c1237e1149460831308a40c448db8452426246cd5a9010523561149722914308a48a4489b84525b3237fc6ff01052046a7980828fa308a4b7447bb84524c2a3cfc2292a091e56114949e8ea708a4a0d46718452505a333c229211519969748082879f3104041438f84524e1a1c4c22926190e1e11490b2870b08a4450425184a2020a123c247010506060c0808286db08a484b425384a6020a127c24f010508e611c8082847b08f40414245848a020a124c2490105093612680828483090404140998132020a11bc237010508d611a8082843b0874041421b8436020a0b7c22902dd0cd63328082855f0abc04142a5854a020a15bc2290ce1089e11482268307060c04141638cce020a0aec0ef2b45056601590cc829b05340ae8086829b05740a6815912a228dc0a28163179e1d7419b82b716c604540a68159028a0e2419b872501ae26ec95095d1179216442a8851106da0cd439e839286db053406b8083153635f4b1542b782b205140a680d701060e1440883cf056a0e4414791eb1535058e3cf814c82bb026c0a6415982ba05344dd815907160adc0b192c522c60e84a9d852b0a7600dc02184df01ea2a6c22d87ae856f28dc0a6815d056e0e1c5e742b7829a0e3c0accb631136053406b8083021e058c0ac88d9178905760a6836b16c626ec9428bc90ea6226a0a6c36d179e05340418b8d0f2a051419087bb294a2d8c3af82b711aa236c51b83af0fa205741dd8551025e205440b88e5101a43f4382893091b71e540a2814d01060db45e794a5220a2d8a46ac795028a0534041836d179e52945b1889b0f2a05140a6808306da2f3ca528b63056e1eec5c68321075e3dfc7dd8f910fa25b6c855874b11c9234633788e49137441451b479586da2f3c0a680830f2a0db45e789bb067e0eac4688a3701de5bec3e880a5015619bc3ecc59107561544a2d88e50be61f64387889a91a34ff45c647bb86da2f3c0a68083171a0dd43cad4a516c50e6e934886486db1dec3d2836d010d0dc6acc808286db2e340a6808306da2d8c9fe932f146e05141d4877b029a020c1b68b63265e05145c68379065e1d743d28f9f067222c454d414d971a05341cd8371146e5bf4a588bc5102e20d4468437187360dc45e78b8d137226f41bf8521077615642b0881721fa0fbe015877487370cbc5c643718f7608a446a814d07560dc408a91490e5a1e54ac186990b3a2e344dd8a3701de268c9568a9b07de01b43a5919907362f223ddc22911aa05348a495832b4e19d4b0087bb177523565c688d5052205341148165065e38ecae38e1491ab23540a696fd178a2d8c46cd1b5177523560a690390f4a021a1dec37d267d05365c6814d146e0a440a28329021e0f0440b8835077a0fd45e288d191122eea1decb8d179e0df4468414d829a2f140a280e7171a0dec14888d516c60ef440a901d2d162f3a46ac2912a6105360a280e7171a0dec14880a3029a41949a948d1979e43cc5c648cf873a3e9a466c83b0ea923266038c5b045630da463d77b104523160628dde91871f8c4c048c18276553245fcfc91d8608c47a248b79ca637541188e1487bf0f7c9cc48ad84de07ac37341058e4a19ac18d4015802a04121cdc01507350e4e00a8392905b0054416467b802a19ea453c0151aa9227600a8d0e815300540544463802a118a44dc0152da9226600a96a6899f00542674897802a35fa44ac0151949221e00a920e90df00547864865802a3c1a431c0151d69216600a910890ab0054a2c483b802a459a418c0152555206e00a92a69003005493547ff802a30fa3ecc0151d3d1cce00a87328faf0054a7047d5802a3b7a3e0c01522ed1ee600a91068f0b005490e471d802a529a38cc0152bd51c2e00a8b368e0f005491a46ff802a485234fc0152b891a2600a94848cdf0054a55466b802a4282317c0150c5d180600a8ce68b9f00549aa4119802a04622e6c0150fad) (ReplayFast.packedGroup 6 0x575a4cbc065005126560968da893270d6c6c74991986e263e640823118b526366038c81045e30da07fcc9f1c3634cc0598cbc8057163c3ae802b01fe5aaa4c5cd0319ca08c466642c18bca0ada048c09102ea0f2c33582c0842f18fc04282169307022402e80288c0318041b24981864a0cbcb018891161d25fe5ee8bdb0b0125f60fa979e892b1254326497b86ae226a2dfc5fd0b7d25de711896f025e25ec4bb897b1c4625bc0978de292f7388c4b7812f05ba0b3c71b497785a637424bac21d050125ce6008c13059e30424b5c92b1c79257e7988e4892731c8485a493581de3ef23b7c7010edd24ce19e8750925f297c27c8a7280ff10a403f48f18b6e1e6a0aec59f02b922ce9c993a3218d22b60e28ce89157122c26584b517810d7e1af88ab1b260b5c6cd48ab85aa3cca450ced11b860b8480348959d4a36741708f72903b57c4a2a8d748d2f1bcc34b81cf1d351f660b284748d03391c3408e2687a70f4c89d47d38df65b0a3dcc2fd05f60a023d5c2e11ad905660ac82848f271614497477586060cf23b2c2290eca039c539969b14bd1d964ea969b13991a7e4ea931b13991a667f78ecf05ae3e1a34bc1d50de51a367f78ecf05c236fa343ced71bc91686220886e8b27154c26d44d98d2a1362290c1632b421f5a286c4cb287112ce26584cd02990fbe0cd960685e32d0498d8b8685df1714b3e422993ae039c53a419b89aa13045c0416b9452039c5bc409f849203140f382f107aa095c12d925d0d42096412e8187027e12cc1ab835107de143447082291b96356c6f08dd11bb20bbc692816b018e18ec2ff83f7006601440cd87e50fd21eac409809f0cfd08a60f381870492031412c82f107aa12cc1a883ef027e04ac1ab850d0b02095c12d925d0d4209740bd822905aa35746b98d230c763b842438094845305ec062825704b649743508d2d1c6a37ac31d958d1c5e08a4b7b44b3830e12cc14690f50a1b2ff45f482d5181d12ce6008c1902f64f5a178c249018a079c0c382f083cf0a9c12480c504ba09640f381ef06720f844e482a927a60faa1f7cc0117d60b5460843eb8f4a5c4a1f0c3511201079e12480c503ce0f84178c25705e10f8612c808d04ba0924bc880410f2a1d4415493d30f490ece12d82592d71079e0fe81e715b20bc612480c508ea121437d8351120243d412c95210a6a0a32166c2df2cd5039e9fe80e683271b443d2415986060a0a0a4c59112e5051e5228a6481ff205440b9065223e43f42d090be81cf039c07f81470292009c0ac832f05e20c541b98193166259043b4886712d6207cac5814483270524197831502b2009c00e85892c825b644338067103e5ccca5e958b0516064cacd8a4d0e5a1e7434b8a970726067419c87d32c15064e54c82cd179905663e781498326009c1d981590292566c33a87252b9e5a240a6895f178105661bf81588767009c0c980e3065e2a9406c854722ea464c40c8293077605341bf95cf0291064e07390c1165905661978521077615642b0881707d643f406c89af13560fba0a4d0c11795051e07f815906fe05241f0814702860ecc0b295cf0b22009c19785510e4a14440c982a9153a05ec0368c0121ba32aa0c9d5cf004e16442a885110522585c7098339153905662a8832f0776205c87e85210ac215640c9877482930f840a380e7076624e449a832f096614841dd8559102e052487e8159166912ce1d991af0b250f860138147029a0cbcac5881721fa009c0a696630405051e073832f062a1624b2096d910ce019c40f973305160f840a384b3065e0ecc0138591297a562c54f833929aa1544478960a828f0f84b208867103e5ccc145885d21fa0cbc2c496d900ce591c068831501ce051c2a880270b22239428894bd0e0a29743b98633041a195c11882070e8222b47484147ac82219c40f97330516217487e885b20ca0cbc2c4964701a20bc41b980e30aa2517c47285f30e0a1c3c3ba85611166051a1f0c32f2c8e0bc41b993d301a2167400e81150b220f82259c1450526009a1f0c69912e50a6686185ef056d05262c88115004e1e74ae7868c81ff052407f83e105e20cbc2a583b301ce050c00e96412c8e219c068881f09660a6495f81450aa2517c47287050be61c3c87f875b0d3d0a661b980e70766007414c865b24122bfc53187d906721544075950d23d512ceb20885d21fa0cbcb2380d107fa1dca1f0c0ff0766052449983e12a2903fe0a4814d01c60cbc4ba83b301c65b145ae8591065e05340738b03003a0dccab285510d0e48e433a869d0f722d64a31915507fe03445a9865b096641848e1850d0f8e03fa343c72d0eb61d945a9858f0cb61ddc455881f053245e4533414982920ecc3c995650d0d1e4e0a48793076627240a1801d05e20dfc82a854b01c60cbc3e782a52c82591c5b0885b01a21544832945f11ca1c142f9870f21fe498c2b08147013a0a1c14281a7043a15223c9c37305e21a1e5b2895512b21e4a0a4c3b313924dc43ce80e707662c0c0a485c98f9e2c020a4c01d0e4240943b285c90ece15ac2a8923124ce16dc343833d03422254157841d0842136c37640e7aca644140a480270642039c8738b5d103a0dec17383b3114205344bac5210ab255ac32d8b5291431544390801d0f3a596497c870f0b92094c37f481dace20524013965314b5))) (q (ReplayFast.packedGroup 6 0xaac51e816b004219d413182670d2a28ec4214021855628f41548a75054a1a8409980c5289238246bc863f1d721b8c286802104c212fc3318df4837f29d428187050e1a4c54539412582d60aac51e82a505521b7c36a86e10cce06fc092825b0565049637281330a1a096409283511391049618f8313024a38f41768a528dcb095c13081330a1b00840629449016a34d20dfc1bf04c205ac152817b0552199c36a82ab0a1a043c3e184b6837f0aa4152866702d60c7c36f81be8a1b0594530416b82d60aac51e82a90a1a1b84372833d2dfa18c452a8a4a8dcb143436a8a4c8a1b04cc0b5850d14c623bc37282ab054a272400e83a322c6173429588d317711b961558a3d05520cf437296fd14a9298e0b582ab021e0aa452d86db149b05ac152813307664ea2477c50d02d60aac51e82a914963e94372c2ab054a043c2cf82a9067a03bc3e183a90e4a154c1308269063a1d3c37286fb11de41aa286c2a9055605ac371850d0db2043c5268a5b94860cf2526cfa30266296a525c0810fce1f32286c2ab147a143482e82ab147a143426584bf02d643245ba43998b0a0e62286c16b055628f428690c9148f54645bc48c591222e1a286c2ab147a14345bc416b855628f415282a902d619d43668695108605ec0c388c4908729d44e7884314e105ae0b58a47055628f44b882a50552292c5264a619bbe296e09c809e949b29d453c8dc114e523160998de48e6b3b4474681c319a505ae5238971147a0a9415582a902d612b437086e314c21c1452d82a905560a9451e8971148e05ac37086e314c21c4408b86db139205ec39a8a4d02662312526c01d04ae08942a486110842107426d47358e6a2932530c5510fab1d3c614875082d705ac3ea4a5b94ea140e2818a788fab05946ed817b14ea29e44e7854b0eba591c17090fe82d715440b5863125b61f5422e913d08b105ae286905d02d52956b0e97088fab164400e92db24a61f54a8c92c302d51f5631884e90b364dd43ea979d108d293ea3d8a74949b04cc6e94a3d948e0a9451e8a4b82f604e4099809f1bbe1b646f24a478552061a522c0d91bfd290e099925892e30aac4b882a4948304cc2e64a3d85560aa451b8229147a200c54e4a3d946e0aa419782a50eba4c5c5454a3b863e12dc0779356946f152c14595c12e6528be6668133195528b60b091cd1269289e19f90aa940b175c2ea85d31fe527fe7e88d4d1f8127ee9148ef486770cec4c949f7abfe2c324f7cb3f253e2bea4f6cda12ac5145e5468a690a2e2762327c64f0c8609524f5c06f2d2927a64e880a314f90e368ba838c93cf014c01449e586e64ab24f1c4ef0b59274e36c8c88938b5e4412247a783de4292019c3f7006600bc3d3882292ef013c49d483f89d2492a3c8c1e10ccd1a0604b80288a33146414b829b17111466539829d152d0b262bc857709da13bc1b18365073e0b221d6c4ef01bd0cde6d480cb1c450c5e4bb8680820f271418b8139025a00fc06b879f020d0c5e1d6902d06d6192418b92fb01ae19ec15b85ed1f06035c19b838687e70bf4a0543ada5f6035c1d68133062e0f94a1043ad81ae0eb497d96d1025604fc745851913650eb618b83ad25f60f6434343ad862e035c19d8acd2da10c5e06b91c107e61e441d68105062e4ecca218994862f0eb41f992fb062d0eb61d6912320590eb697d83f30f2236a409683ac8e5f1cbcb1f861087e717b43c880d723820adc3238645107e04b401f8127027614943d18c892b3a0fcc29a8d590ead0fb6496820a875b0eb41f6483f8bda035c15b8645238219ec3899687063216442a8935b107e43e429a959c8f23026c0958139027e1e4474589b30bda0c64861883f0a6a43e23c8d2fb0e9b04e41efc13308e90bfe3a6853f05fe3ef20ebc1d70f210f763d183dd07bd0c5e08280d713862324a1689d3062e26564ca83e8862f035c6d48e2302760c5c380974893a70f944e3c1051386041c06b49c38f46026a1efc10501ae0f7c12a45418db24e121f3c4ad01ea416415143e3a60a05342668a8a820b271408243dda382035a082c9c302090f46a038078820b274c15383d107ce0f8c1ee89c7011a150498e803f0209278644d8580932f14c429684ef132d277e97f8d48938f0f9c1ee89c693bb031473949d387ba0f9c4e2825701ae270c9c249c7a70a035a4e2c0d7055647024e1c2a71325270632485f1056d007e00f80112b9926fe694816f002241ba174c2e9284126f63359195005112c625891de85d34bec17445c18b82163230bc54b0c2e59024ddc09526c209522b0c03f0f3d0dfe071837f077e292c40a88190ac2447c8ba94ef0f0124ee0de967a8d531aa449d49b98e462f0a082d7690209233600e88cc851b0a3411e43198b660c624cec04126b917062e0899c919f03c446740f381e6094a1c6c5470719264e3d680d6920b25f4482466581ae19924c1c701132524b60b9898284430cd41104237925a08da4dac1e9244526ce473825291ab235406b436186024bd215fc39d2bd216341b092a1057e15224d8c1770df6152244bc135244917ae0de85ea90b3026444b473b84021cea30ac39d10b112e625c86148e671cc439949ad86f21d8c19780d922e12696152819d133a4a5c3eb818304a926862dc81710b8e0adc988402b86fe00aa4cfc71d10c926762de85b10552) (q (ReplayFast.packedGroup 6 0x4c5438294c51779279659a929f179524862c4964105c6217443383730c3e43f440f91b113ca4c9c4908373003a29045b049e5803a2cc4a588027160e173489b812f07f90aae3ae95d1055616242a5916d2c822f9487f88670e0a207c4f2892116010aae3ae9671055615445308b0325320eec68688170e2a43f43aa87052b2e2c8a530c01d074629024f2c75d0aa24c543aa853d0e2a2794686498192ea026c49a832f1302580a4a6c7050eaa4de498a853d008e25324c0c75d13020c942a88b110a9643fc3828755262a14f438a9787255924d61d48934925f0cc41788a7301b224ba49ac0ef126925d63ce815b8266056a4b7c0990789056e3d2801d02b645ba1f7cb4326362e220cdc3ef0336053249ac133203d2486a58802691bf33dc6718cca8fb32cfc9f68b8a8f0f39dc16c8e308773389c1dc8d648e9b0d3c732423786a208da36fc1fb1305180e30186df1f160b546e246df85c20b5c6d146039da6360c16c8eaa87b31aac7f442cd859a39f21a0d3f701ce0ab69f989cc82df58542ac82ac81371cf43a4816f0136093c1a04323826620720b7c73d10ee04e404d874912dd026e39e816f07b20dac87a809b046e04e43c3828c813705bc04d810507b2035c39e887706450d4e36f81fd24b9064e2f48d1082df04cc3a4816f02721cf423a416f849e05bc3a487370e8e1cf44e4835106964f4c1a9819312420c8a0c9c16f13920d2c9e98133032609a4b5c419382de272446f834b27a60d4c1a887490e7a064a0b7c74d02dd064e0b293a9018a29820b7c1930e7a180c1a880270f4a1d24315863302de0c8a301c73d0e92180c49a81390fb124d64e4824e8f0f1e1c63a8c4505b62fda3c3c78705ba0b845f8478797de0b7c61a4227802e0064b5982268e9b1b7c3d246038e921cf43a687370e8e167c43b802721ea24d43d286030a7e18cc318818d0f0e0034b7e8426864704e41914729875225d2191cd8b06461ca204dc6d10135298e1d287a494c339f416e8dde949b0bec9ed4a3d84ba169a49bd20310c624dc4374a3b8932110426d48cf803a00a48418725119d0a8eb7991b3054622fa4fdc08d070a226c2d649e99fae08c476449db93920d444ab49d385fa07744df49b98e3a03a209ec4df027925de0398adc847f389473f8e791bf225dc662413d81ea39c209bc64904a60adc11f83510be204dc09e881c930701cc92e4939803a1c3c3888943084a1522469cccd19da0b5c68347d182e205d412a472f93061602372c0d112724c5230ac54b29ce56f4382885f262a45d442845418b22003406e831c891302a4a7e802882b704fc04c815b139111be0398614863b05049ad859885931c94078954b2aa64a42155cb3511222cb2154d41100f101ce4698072854b02a4237417d821e20c20bdc3a52a7d0576020892281170bec17e828880e7008403982ab2d3205ec08782a501de1b9403980212e56167c07783a90dca5bec0459259026a04b41548e0704d20984b7e807300421b5436d817d0e4a0c7416490c302ba26e421887010a9217447ee8fcf1df23f5422b8d08886304d48618ca082bb1d140ae42c9859243d20aec5ed026a04b42cf90c3136205748cf87d282fb1b546d4872f062617b44e990c31361022e3e882a480e70aac039817d02ca05ec3e18261055605f40b2808b02f60ea417382a9054a008436686e30db21b7c4ed927f264a10c40338a3b00420a9499286a121ee14342d584890f6e21c49f189fa82fb022c15280210a81022e32a808b2a3e022c15582a500421b64039938502ca05ec49187c28117276c03386e30dbe117415482a500421b6401f808b02fa096c130927f264a10c487b86199502132c53d417d8556059403987c302f5022e15280210db201cc0a08569270a096c12b82a900421b3437186df13b6019c253808b24b605ea045c45d1c9e18646974073811615fc4ed80670dbe1b643718021054a0aac1548123022a043c9c28259126216cc0be95b913d201cc72549e988ba010cae649db82f61b6401082a50552276c08780ef0f861b9470392c093b71b7c36c8021054a0aac15486a102ca4e1412d8257196e02042148eda92e314a429391ca91df2dd40518a1082f7234c01082ab05520cf425b8f9d0dc605ec7c948d385521eb41524843866e5b8a33fc1352b390bbe1d2811525420bba30cd0f71f7e27a2281cfdb1faa3f1477c834f1a11122601086e10a0600843508eb10dc23b1476687410d9a1b647658ec91d8e17542fd863b1592186443887e310ae19fc2448d3b04c209947438ebf06fa4232372c25904b65bea0e1c1c31b951b8676186e31d9905f615582a9067a05f2281c2ab0552293a0bec2a5055205bc28186e102f700841528eb102f605f437293b90db23e72372c0210d42097412d82571f32350c77380512b1a5e2431d8f950daa3e5a370c0211f261b8c7ce450d9e3e3f5a281c2ab055212da159d451166905ae1be837b13b50086099816b05560aa4010925b096d00861528021048604cc159817b1bca04cc01082430db22982159ca3d05560aa44b8802100ce273c53c8a750eba1242092c4cb01861efc4309016804305ac198812502d60aac51e82a914ea0acc01086d90db60c7c91f91472ed629b2159c2a9055604940b5831f04b2095c25b908106261c9418d914f06a2033482140218552) (ReplayFast.packedGroup 6 0x8f601b808913cd0626099809b027256fc3434187a85e41ea0afc1f529c904ae13a827302bd0086294900520061a9c7b4400f847a003c0c381390256008409981890136003c1a6825d20760a9c1a883ea854f27140954189801e04ac1ed83d506a20a9c0c48354801f2724095800f07b60f5418983e106a90a362c2854307a504ae095828d030e2722146c1392f2204ac099828d139104ae1e3812a851b0d441b6412b813602344bd836b027204cc0958385216216cc2e183f111b60f841468bf926610a3685885b311b604e41af86030462511c621828c830f061c1a881390645061e1a8835724de009c1a08133030d0d0600e809b0c9217c41c789471d5a4f2c2e54187804e0d441ab926f044a061c04d8905003a18bc1dc875103ba0d022e5d26310764d9c2a4423f82ca08fa2dbc1332e25168e29986090b9514a68048f6f0d461ac47b8449f9e8a2e4c7a544858b72171c33487d088eb14a493a446d80861e7a1f4c08d0ca616b21c9c72507250f7e37d88bc87bb246c10343d98c662ee42fa92888793025c337831c87870f7c6d443b983e65d52189c7250136095c12c83131e5a3c421c8d20307350db604d971286ab026c4af4341813608fa19dc1390266026c343415b82b6375a18bc17513410bc61c289e085d7305c83a88c085a70b4c3598f2485a73f1c3588f4485a33d247e886ab1fad0b360cf82cc820f041404d80d7138e041c45b8041011a0cec1f488d50b660db2166d4110415080e0838202854711b49e384c10299080e06b809b020a2644166813528520f744fd835b11c2080c48d810501ae026c39e87a30e7e0a8a166c1050136035c10183dd116e041404d94432229080e0838202845308a47ec42038136035c2d1820284971da444d423785c23b1a114cecb04623d32101c1050136095410183591329080e082809b04aa023406b899128520e14498889b0b860b1c1c885ad07d1026e4e1809a827f1c3c98a409b8266026a062cf53018a1ac43538fe4818b0f647f1409f81b22db204dc09f0272026c09f9791040608dc06292fb059a4ea2101c3b9040635d41688e3684070b4c16f8d628137027c04d824e81cf21b42fe977c8137027c07381f503ba04e404d8e8f2f22080c11b824b25f608a2125c24b1ade3574653834f1ad5092e3c3824b05b237dc3a68cc2849732cc6f5834f1c5908a67198d7105b239f2101d7911d1e026c06292fb2cd62774a248df51cfa398c463901083cf1544b3741bf8b6e169a09fc24f013d04be19c908481e7166caa0409f827203cc11e80f3004e06fc87a825301ce027c09f812b03ce1ce43a0874b067236bc98a82c51f7a170c380812f0405056e6b482e11cbd04be04f812f01360ec43c7815a8407316429f85811e4e127c1e441e781e6027c0738027037e026c0f3415b8f3a1de40ad41e788ea4ad4b6d41bf837e1212079c09f027203cc0df809f13920d4470840f381e627220dfc7411039039e09c8187037e027c097809b0266079c09f812b0406092c2428253004e025c87a94c30ef21e740734203825e079c09981bf013e1d0440e93150f3a080c013867313b5080e11493050ec9079e09981bf013e026cb4683690e820f0c8348e07103a0bf413f828706a24e22073c9d901ce29da0dfc09f037e092c09c83c30e8206fc3d2809f03ce061c4ab86bf0f720c8a0f3c1bf0e8227241a88133030e20720dfc09f025e026c0b282eb0f5206fc17883c30e72079c1b48081007a01e4bce81a518a2211c60190371815079e013820303cd0bc63d4802708ea5a3418b81e709fa453c85541bf85d61ea4097816504a61e9404f801d01361d042f9968d0452009c1a081e70e1e140493186e9095a449c0df42eb825e059404f809b004e0bac3a083551c860bc4b4693e90bb50d56013833105e35e8c0f342eb847a009ca31812f03ce04bc0b287a5013e026c04c824f06d20aa436594d883cf1a7c0738a73125e079a155d0f50e5d092e4e4813902661eb4079c475090a0d444ed942701e5079e06c80e70f260bc20c2c2a10679056e1f780e7266904de73787ab1bb5027e12480730f4a272409b93d3026604e404f824b027e27243b4859d022a308480994c2826f27241a58139026604dc0ad809f2a2e1d04301415b8f5a5e440f781e705d504de4e486d914c504be087812f14b604cc097815b055627241d1859f003a026c8b192c5291617341d08531030a2434490813706a924860398e10921b01cc37482751c21061629d87410e7201cc04d86d70d96061414081e900864d1c26d4185803a0d5c1a8822504da49bc3088549030a17e44868206855704bc155810f14860f0a462ca99263629aa406c0db2629185631e85ea8b43006400884ef0b4201ea155c25302b601cc097801d013604cc04c8097049e0e6c1d0886509de09dc7b687390e96081c51d886e825f24d44ba812f05562c5430a929f171518564ba812f05562c545c78a610c2a2d12155c09b12ea04bc00e82ab0aa220342a58a612ae2253487f480d92ea04bc1558b11265e29845a042ab918a22443ec80270b12152cade885d21fa5984330848a825f26044ba815b01360aac04d8921166a039409792992a222d94ae88bcb0aa2436c40a8817100e203487e902921e21c542ac90d8825f248401389e529620a4440b90fd148204bc0398e129483)))) (q (q (ReplayFast.packedGroup 6 0xfc80787ed20c619ac48a82be846f001476380311a0601c41308ef527de1f943ee807d01aa078c3f488690bfe3f6c0028fc1020a0d4c7e885d903cb10bc30e41e38086248a018c00500e2079400285b700fa01c4763974503f61b7c6dc803104c2096c77a8f1d1186065c3ed92071fa101f600280711d8e19d47e481e31a06014c11b82cb071e16dcba281fb07e21b7c6dc8fd1204600c42ec85fb240e1f84434861b085210ac03e803d1f810e3e002807103c6340c11b8e0707a600140388fc903c6340c11b8f490d5a0e3c7638fd1006e022492384292b9a182a1c7c2011c0d0b2e0028ec705963d2412a81b1071d0b2e0028ec707e23f440db82ca87e300146408c83006e1cea1e3cf490597098477a4237800a01c40f18d0303cb3e5c0028ec729f60b6c00e8db9019608f20f1c00500e23b1c11b8f4903c60b2c13081e51dea3e5c2ff83c70ba2178c2f08fc11fb253ec16d86fb1b721fb4807850125a90f1e00293e705da504a165c0051f9219d47e890230bb23aea0f2c00503c608dc7a480711d8e098477a81e504b63c720f2c005036a230c3ed93b50bc21d0c7ec41e3800a08dc7a481e3000a08cc7cb81fd0b09078e00282371e923b1c7e48fd10bb216dc4c184571dea078c7cb82db03c908de00280a181723f22038c0051a9201c47a480a10166340a119c00501ee07966dc812d1ca50356002924102fe3f444418fc0814300140388f491d8e079406a804b00ae3bd40d893d10fca1f74050817f1f82394c22496e707d5028600280370141035600281e501aa00dc03882551e923b1c1e38fd100f600140e485d9085211249ef891b0eb23f020f6c3431f2d07960028d4900e207947a440d5800a01c47a48d4901aa079605b8fc881ab001401b80711e923b1c06a81af03ca07b402b8fd10bb208cc3208fc102fe1f84434941927bd08ce00280a083cb001406a81af006e01c412a808d1a923b1c77a805127a21f943ee95cd000a05fc7e0844909c50356002803700e23d246a48ec724463bd402881b127a21f943ee80d502fe3f04224808081ab001403880a18f3e0952045c7250a7d01c60028d491d8e320464180711a0600dc04582351e3a41ec3f887df0f6203547e481e504663bd405094d106863f442248f970bb23f040e680352019079600281af03ca14a2119c00527b206dc0cb8fd081ab00140388d03011608d478e8d4920f61fd440994051fa21fc43d88ec71fb651fc0028d491dea4f640d983f08117001433a80711a0616dc6a48ec71306022c0d781e503fe408c77a90871fa1022e00280711a06352476381690ce2260c36f8fd1035e07947cb85d90bf63bd49ec87e5214e246c00f891d1e3a190431f82171f820cfc1fb88530de20b2ca7d407180ce00146a48ec71a0600b40268169016a3f24729812d1b72022c11a8f1d010a41ec3f887f30fbe209c9208fd111063f041fb85e302fe1ecc03880d50809022e00285b71ca604b46dc8ec71306022c00281fd046d022e0028ec71a92340c2db80b51ca6260c119812d1b72022c0f1823785b63e5a045c0051d8e3c740d78d490cea3bd410493d90fca0b5411b90a71f023f6410b808b26f908ce00281af025a36e409a812305163204641820f0caa27ec1198fc10fee095c41c8ef527b20b5416d87e51f023e5c412835b03fa16047e889ff08ca15bc01745b7800a150a2c2c9830a8704147ed4529a7b23bd2285c66704710fc63a48f9687d73f64002823707cb04b46dc43e18bce26c21edc00503aa071c7e886671d8d0f5e847924b08ea344a1eac0051ca50f4e0f48ef4878f001436e8fda871f09b477a4389800a1c347e6436d80a6535a1b5c00528410d7e00284ed119205d4324854886ab00141c48355285a232447386450c8e23021abc01d0a910d5632488e686a34db47a7434d8b5a094a1a5c00519110d060028fce86774dac30c84d115150c8e0b282528627001469e8d3e8603001472842a7800a5952129c0052da1093e00294c68493001497e4243800a388a115c0051cb106261f2810682af0014b954139800a22da099c0052709026e4fd88b6804f154406f400f8d2e237a002c005027204cc0c44005827208ac127822b0492026c0998de5004e04cc007809b000a383a013c13301363892002c24304560cec0998253004e055c04d8cc52e2656c4b6d82e705fa37e473f85df276e1f6c84480052811090e01389c90136093c121422b9392009e09c809b004e04cc6bb4027804e0a9c46589b304550a9e09980d1013608ac97d8686804f0344013809b0b220a9c2858e8f02661a1a153c0d102660074153834b0b9e0dac013945f0b2213a408a809b045650ac14c422b826608ac01342a78136009cbc885b68457026c0078eb88313035c007809b1d724bec9d283d50455055e09c809b02ae0624121c1332749055e0c4800f0136093c12192fb02ae093c97d82432f220a9c16f83130602090c04d81391b390c4e12792fb04865e4415382df013604e46e34301849e4bec1219791054e0b7c007809b045a04e46c842a7801e026c795900b045a3dca0c4d5bf0312035c1ea83d70457003c04d8e0f045637920c4c133013606241538c25184e00dc189830106721d141e843138266026cadf8189054e37940078e0f067a5b6c0fd8027045708ac71242a78266026cadf81392e25) (q (ReplayFast.packedGroup 6 0x46c1d1836283e74fdc9ea82ac83db001472741eb88421a6a0f2d55503c3001497741db800a3232043c005010d046699d8173125a04620e6c0052dde36ca0dbc00506060c344f641b5884a14fc03086108337001476180052a2503a60748265267500062fe87df0f6200049034199800a5084816819b033203e464694eb0f3e087c01f81b50bda3e0c1ac835b036e1b041439497069616b411541b7800a50843cf80430682117419d41b5800a259ca10419b800a508432482c083330014a10826d12360d420bcc00506a103e6002942102f21b4c1ee80052842192407c819d056e16d41c34179800a5084046864901f20504312817904de1bb40f583e11b5105e6002942112ce246c8b24141807e573207cc00525fa0d54b7840d581aa001407c81d5190d03e600280f903763be43628ef281f3001468486c51a0103560028f4f1dba33943629112818700149c68f4703623b12050c005105101c6002814080a3001493e4031800a00c47eb80511ca63f6c36580711902048c09a8f550f49014600280511e923f2403880a1053a13547a040a1800a00c47eb80511e923f2405b8d490172340c13e80530142314c13a8254814300147cb80511e923f247298fdb016e352403880311fae32046418fb7076a02843628fd103a61a5452a827b08523bd417685fd211a2e5c3f440a1833612842d6878b0f4901c6002805100623f5c06b807104ea057412a4071800a01447a480d7052a00c47eb8c811906352405980b71a06394c7e48037025a19fc7ed8db90eb61b2c0c4814d1f2e03e4b174051800a150c00283d500a2340c0388f97025a03dc6dc4071800a0f5403880a10e860faa050c00500a2340c0388ec707aa028477a8fd100fa260c00f812d1b720b847ec82d52f1a3e0203ed2a9248101c60f7807080a300140188fd700fa00147ed800507aa028477a8051000a09140188fd704ba3c7413482671a923edc061874107d5030e0028ec71f2e06cc17686f526320b6ca7d833f0fda36e2028c00501863f240188fd701423bd44c182670dbe09a40d781f103fe3edc7cb8d491d8e3f4417680510bb217f40cc87e910d20354269861c81ab00147e885d91dea1df47cb40c3800a019c0508ef5051600c47eb84ad04d203540618d49130619c43df917303e23f4443088931d8e1adc9df939d0299035600282451d8e00c47eb825d1e3a09a46a480d50102001422a84491fa24b247e040d5800a3b1c0d781fb10fa3e5c3ed931905b605fc6dc8fc108920d1a050c0050062098c7eb407d8d9a3f6a018c1b5000a3d2403e81791f9200c405b81da80fb00140bc8fc9006209147a4807d016e352203ec005006209147a482391e3a18fc0bc8fc90d5a010403e80a11a0603547e885fb2a4e077c77a88c32e0221c4409902f097616aa06ac03103f20352050c005006209147a480a102f3001401881b51e9205e468180b31a9207340db8ef503ba078413b8f971fa23edc1da81e5047240c478e87fb0ff218fc43a908910f6084c7ec833f29420674b6d41e5800a00c40bc8d03036a3d2405981db82ba35220dbc00502f2340c0da8f4901663524018815d000a05e468181b51e9202cc6a483d503b606dc59241db836a064433a803104720a020e6c00502f2340c0da8f4907aa073477a95ef0fca209401883e5000a01040c687a905723f447e090111fb107360028031008254047ec81cd07aa06dc03e812d29fe36e43d48a7309e63f020e6c00502f2340c0da8f49016635241ea82771f6e00c4020805d011206dc0b88291076a3e5c0b28785108221620dbc00502f2340c7ed818904663e5a0c5c5d7080505e6018803b039a491c00281b50cea00c40bc81f905a23f440c58ef5039a3d240db8f1d0c7e10a422481da82f300140c58ef5039a014c0da8f49036e3c7431f8031007619d40bc886b085211247e882d103b73f042eb815d0bd5062e0c58030839b00140da81b71e3a00c401d8f4900fa352404296111dea077ca67944d085211247e88fc10bae4f7c4389089120e4f820dbc03104720014018803b036a3d243a98fd10bf606dc0fa81df1f2e3bd40e68d4903b63f6443d88710fc64faca3441db806200ec3dd41cd800a00c485e87e910d221ec3dd8fd8836f5e7c01841b5800a01f401881b703e207cc0ed8d031fa23bd43db81b527de1fa443481cd1f82175c0f241cd9d1e00c20dbc5b700e200c20dac245006101f601881b5035e01f20dac005035e00c47a481b51a0607541ed8fd10472242a0dac005006201047a481af0cea062c77a81bd1fa2142c15440d5a86e00c203ec5b700e3260c1224031800a3b1c038807d006203546818053000a06bc6408c8310d63f440db81cd03da3bd206ac005038e06d41e34031800a01c403e803104aa0354681891b00a63d2476386411f82178c0bf87e110d20db4214845527be3f4206ac00504123bd41ea80710062095403e8ec71902320c06a812d1b720b547c08227059602bc11b89fa8597001412a8c8119064f3424b825b8b5a0d6c4fd4227815a089c11bc35b07d108260028071006209b412a40d5800a00c47a4807d1d8e57bc83880d48063001476380311a0601f4038816904c2096c1328ef51e3a17fc9f7863f01121f943ee80d503c63f041fb85e310a61bc400e85b7046e4c644c18f97041253ec16d85e71b72) (ReplayFast.packedGroup 6 0x43c2cf80730502136404c843102310d561d182190b82245a18cc0730c661b9c15b8649041108ee039823b0c661b9c3a7835527420ce424f852306ce045433d82b72cca0c6432485910a22235414c436781ae24ac1d882328477026406b80730c661b9c3a786e5012659942de93a12d2e148c19c86ed093e0074a1d823b03ba067c1b3821904d6109649580d71cc10d9e06b80730c0224ac1d881cd050a4c3c07993cc8477035c19c8073093e00741b3823b050237f42ab83b086cf035c19c863300e6081c1b38565280e059444d94710a7e110403d436780e60d9c212940686cf0cd4039842506ce4504a6b4367aea20d9a212c665148640b414043679e4e515a049c0730c661b9c19a93a1003a164408b85490b9607ac21281a10a7614cc20e8f270126081c90090df06cd024e2c8801d26f608ec2cc802901260a0a372c0730c661b9c9d0874f003a15ac2bb85710df21914b3285490b9606d40d0841d29ae081c28882508baf11542d587f50f460d442eb8881118621c2354c1150aad13e606b8a4709964b0a25bc0d7096e0cf4165449f90061e741c5c0d702ca08aa101c0d7221d027e06b809f16da2ce427c8b6e8313296406b8a532c82219c40f885d21fa187c2c4832f23620cf41e082e314ae0b2c1b981891396043c14e94b1028a080c5288be50f3a2972101c589072a086452e89c3219a1c14406418981ae294cb20885d0c3e46c452b858905c6219c40f885f22ea23a4b5595231eae1b9452e40d381ae0cf2042c0f7084204b434b404d84aa0104018836d010a05b41f5804d013a23e4096869713b6034c3f887bb2811041e0cc839281af035c0438203020e06241c54393846e084e1098752806b00d4354434b8696076c2c0438b825a241a082c1050061035e06b8992870f2b34153410585a21a8c3c340d781ae0e2c08240d7820a035cb1e835c81af035cbc888db0b6a16cc0b88393070d0016002849e94ab001467f42eb800a0baa405c00510150b4e00282d287bf00141ef4317800a0c5a242c00509090f2600283c88a8300142a04503800a140a114c0050451210e0028842866f001419b48d3800a234a4c8c005132127a600289e88dc30014370464f800a193a18ec0050639290e002909c82f700140bd42ef800a0bba4c7c005131d2636002898c9483001496042bf800a0afa286c0050a1928ee00293b8937700144dd4a2b800a47f24c5c005131527fe002932493f7001493f49a5800a2692300c0050c0127b60028f149193001446449e7800a40f245fc005117d245e00289168a2b001428a4349800a0d22193c005064d20b6002882c8a27001428949e5800a2dda2adc0050ab527860028efa93bf001451548a7800a229a492c0051249047e002811e93bb0014950499d800a267243fc00510fd23e600288f893b70014a4e49d9800a2fea3dbc0050f6d19b6002866c939300148b549c7800a2b8a08ec005023927160028c08921700144854909800a24224e1c00520f126ce002917a9343001498e4995800a42a2022c00500892606002926c92f700146954975800a3af24b3c00524f1257e002976692af0014b8f494f800a3e6a383c0050e0d25360028f82928f00148114935800a46fa497c0052de124760029724922b0014af4490d800a57b2483c00513d92416002894e91cf00144ef48df800a4b9246ac0052859231e0028bf4917b0014a3c4665800a199245bc00528511ed600287b4913700149a24893800a40e243ec005222d155e002855690f700147434875800a30e2435c0051899214e0028c7e908300147794829800a3b12413c0051f9920760028c848ff700147da47f9800a3ee23fbc0051f891fd60028cfc8fe7001478b47ed800a3d0a3f4c0051c991f7e0028eee8fa3001463c47b3800a3f0a3d8c0051f951eae0028f4a8f4700146824793800a3f4a3c3c0051fb91df60028e548ecb001477b475b800a36023acc005186d1d4e0028ecc8e9b0014764473b800a3a4a397c0051d811bd60028ebe8de300146ea46df800a3ac212ac00504a91b360028bf28d8b00146c646b7800a359a34fc0051c511a6e0028c548d2f00146cb467f800a316a339c00518b919c60028c7c8cab001463d4653800a3eca320c0051b7918be0028f7e8c4b0014725461d800a36d230dc005182918660028be08c1300146374603800a305a2ffc00517c50d8e00283628bc3001479745d1800a31da2e7c00519f516de0028fc68b5700146804585800a3d1a2b7c0051e99150e0028e568a53001476e44f3800a3a7225dc0051e8912860028ef0892f00147614457800a37ba22ac00519ad10860028e14880b00146c44403800a32da1f8c0051c750fae0028ce487d300146a343e5800a34ea1b2c00506c90d76002835c87bb001478c43db800a38021eac0051db10f4e0028f1a878f0014791438f800a3c821b6c0051e050d460028cde868f001469742ed800a3cda174c00519e50b460028fd4859700147ce42c1800a3422156c0051fbd099e0028d4a846f00147a74233800a3eea109c2310061082600282e8820b001406b8087020a0624083820925f604b446d97910b6624c4b1a822705be084c01842098312041406b82030412026e0028255132250a404d4227800a00c46c6822d1b2d084e0028f0f045a3cda104c00513da0d5471141fb800a))) (q (ReplayFast.packedGroup 6 0x9c3b78703067a081c00e80290e961c7c350807b022e1b5c2d082550762082208bc4290b6a04fc0c781190df60f0c3a585c30ede11642998f27022e22ac09a89c882330c9c48341178b6e125c30584a0804f035c00880730432095435f8027120a0cf406b8011004e1d0400e80730432095442a86bf02c61b4404b809906aa05940f081170fae0b0c01494112a55045e0d0936703d60a0c10380590161009e039821904aa0cd400e885500221afc0b186d10dae025c04c8115004e03e4a008116804f0cdc1e180271199045e06b8255022a007439f968701f216f4b328591022e233c15e80cd019657f4476976d05e6231c0c4819b27820c843044117822a241c1b2866f0ae206d207cc9b10aad027e32082e10559000e2ec888110e221cc84487dd27c2000c903409385fa345c0d6409182aa0a02008c09300221eb40088073020d004606b8093003a03e40088855066a058c048809f0aa6221c971874f2d0e0cf408c8199125e33d422f96ed0a661f5c08b86f9261211c446041998df626c417e846a8233024c008801d013e2154048855305721d3a04fc0110126027c08c801d02c6498c37c83350d1e26c434a96870572025c32681db118224ba08cc091012601cc37684b709b6035c1e6822a813f02440088163003a024c04f926303321f5a04fc0d7093e024c00e80f900222154048968f12661d440b18073122608ec56688a104921d4c44a82fb03921a344628119013d08ee98491db2ab6092438080990e0504661bc89eb0581024606b80110d7a024c03980910e860cf4566824904821ee206fc7f7058210b41a0409f81ae29d45378a7314be027c261969a812301cc31880110da603e40498341286e33e419d4011812601cc0488909043204643a1801100e6024c00e80911212086408c821d0c4618ac2a4874323a60f7c04c812d01be26e41084011831a464400889e48233024408c801d0be61bfc08b951c8233035c039809301f2046404889090dce1a5413a827304de136c9a396fb047d024604880730dce1a5408c80930b2606aa048c119012601cc31886c71216086411d8091015e136a048c0d700e6024c485801d0c56087441d86230a9213b424f81190d8e086411d826d04e218c426d859b015a1264a1b80990796024419b892b05fe1a6211dc09300e6127c11d80d704fe0cf40b2815f286e078213fc0d7021e1f0c19e423b8422043c3e1943713c1084606b81650089057e06b8a4d2bc9046604980730dde1bac485827304ea086c00e809903020e2a07cc09300e603e408c86ef0c62020208cc09301f201cc00e80810c62154c22486e72e0a04646a081ab121209d48e480370032057a0d5c0d70fa9057e06b801d27d2242410c8273208606040b2889a8233045ca31871112ed03e619a801d10aa024c08c86d302be1d5c2a880f882bf035c08c86c10da6058c00e88550126057c3eb81992cca1d142c8928d2d86520c0d5833c8333035c86889711265057e08c80930da6045c0b1815f003a2154040855303321d3a08cc163066a007442a809302321af4931811701f2057c10893c30e9d084608b81998832350449740f98ea210649f480f8823301cc37686310126020207cc01d110e4774483409381ae0664319801d01261a3c24f8119067203e43eb811704223e240fa81e902c6148c34a868b00e608ec04b812d02ca19342cf835520ee225c3b7894c847700741208037012e08ec13e83a118e508ee06b8117003a09fc4328dfd0762155c16186fb20821a1a108c0d701f2058c3478073003a0844a95820704f209ec04c80970b32229c43184248423094407cd2fb00e603e20ccc1190672024c34a863300e60074377819904aa09bc13a808d04e6081c01b81810726082606b849f0d42086449584db02ca10a46f88dd70c1639720ccc0730c661bbc00e80930d161a540cc8209030620ec2c9874e841318cc08c81dd03ea3a3c2814199af22024c108870f0df21a2c34785f513620464813874503ea01cc31986ef0d2a007404c809709b6492ca96934708be1664098853302765d4a0c0c10f10c504c62cc895a8233024c3198073023204c40bcc20504de0952098c0930d1e00749448633023204c444e80730dde1a542c983d882634a2431980732f224eec12a4119803a024c3458633110e01cc97d8e82812718cc03986e701264a24319801d25f60834102803700ae2b2c2cc9125110e14d438f86450c8e28fcb32409381ae18cc03986ed0dce127c00e83390262024c29385530e8a4d9c08c87d702f215a42b5926f25f6026409d813509b612ac05780a9058624ac1d8815a82f3035c00e863300e61b9c09880930a4e4d9c2a881190fae058c0bc811504320d542ab82c302ca237a0bcc0730c661b9c37683390262024c2a987450232136c12092fb03020a0c0f481788303035c057816513be078208cc073023104c6039801d10aa046610489c10331024e19c863300e61bb4373849f003a1d3c9d0823b0b3e043c18c83350a460d54b6d952f012604641b38581012e0e4405784ab0a76108c82d8131240600a40c0892e872301cc37686e7066a0d9c04b810f0b3e007404c843111820e421b3c10f0b3e15a4ba98569021e167c00e8097092621bc29f801102a6237a08cc6330e9e01cc37393a104760c6419a849f003a0d54a9785230482) (q (ReplayFast.packedGroup 6 0x2bc13e81170dba136c2148553064e1d040fa84210602115c2eb877d140a357a193c01d04161684398871f069255544ab418d81ae0cf402241178dd225040c6407ba4b601ec08b431ba4b600741d0933b123a0104162874103c10c6622e802a85ff0334064815a85571cc439c883b0bee0cda08ec7692b720e9410c811c82df49cc015410193ce1b5c52a405f8be219a2015c10105fe05bc18d8a23021e0c645a6805f00560dd40a283f513460aac27087af150500ae0b7910d00550c6e18c82ff02de04045a6837708d200aa080c49f00bf00ac02f810102de0c649fe8b4e8203017c512816f00be152c0878319169e4c9cade8b1d10ce45cc3e196fd13460274080946d15090c660b7802b06320a4415c4211a382084218cc05f06320c6c193849f14490c9e015816f0636590442f917500be0e54013908f2a461f3c068945f174d0c6e17f805f072a2eb218cc05f02de0c641b983a7073e2c74190816f068a00aa18cc05f122a00ac48b856b0ed2590442e861f23622e9c2a8935b0b2e025c1e24311812e26ea17fc02b062205ba0dac6a103690b8e2c483292d590af632d8030847709a425d405f81ae0bfc15e816f00be00740b7802b0b121d7411d95d1065e45b41718b19062a0dcc2e689f4857b035c15e82ff8ef61e9411d822a857b01cc06b801d04761dec015831906360bfc15e85910aa2150431283b11bfa01c406d839b012e0234708431b82de0df41bc8afc863300ac18c831b05fe0af218dc0d702de00ac18f8315067208ec30d801d0aa2150411584210c061d043a496bf262a4de418084030f5207540f089d105f61a2218cc0d702de00ac11d877b123a0dcc17f82bd008a1fbc87542ff9b8200aa15ec16f16422d2211dc02b0a9605bc15e8319022a1d74b3885892ba243fc171870506e608ec02f8b19262a1ed4148821884770af417f875d2ba200ac11d8ba4863305bc015832f0eba1624ae88be504762d2217fc29d02dd0b1e199806d06fd0af60b7802b05734794b2042ab805612fcb7e810082df035c01582b916e6152cade885f22ea217487e861f23622db40b78b0910660344b48931482df035c015854b2b7a217430f91b116da0aac06b802b02de152cade885d0c3e46c45b6896501b603740be42b982de043c1fa80d705722dc40159637242e040442e88350a962da432d8889072a2d4459c42b9900605be15c816f057a1a4406b802b057205bc82e921710ba20d45b4810111120e5215ec16f05720e5406b802b16d2405c42e88350b0e138c5b8816f141e1554abd8101133211948f3416f81ae00ac0b796370f4a138c0b28e7082df035c5b9875d141e00ac82e816f1612035c0158a0f0922019c4d387e68573035c507802b16720ae49ff8b728573127c06b802b141e2ce40869637242e216c832883d23b22c2415c8101155e2da215cd5b70d3a15eca69973501ae138c525405f81ae1c9424f81150056152c197805f057213a42c885510eba43fc11d83150e0a180c03894d5116611cc20142b9865e1d744578315143d017e197802b01de017c3ae9641115e219c40f83c1052e512c53f405f886e03bc2cf8725003a4a4402f82ab014a19ba155d3152dce517a11dc54b0eba43fc38284348057035c5b782ab16960ae40158a2107462eac3ae823b1636433c15e8291056a249211dc0d705722eac3ae82ab16962dbc0158a21022a1f0c05580a5065e574411d8ba2857b520419480e507790ae61558b4b0ed20e54b3c814d036b19740da42ab81ae2dbc1558bab065e127c0a69045102e43f49948b948557035c5b783790572288499782ab16350ae606b93fd16dd0aae4d183a90102537c2e7402b975626244c2802b172909fe04c8680847f035c3d28340847703bc4c3810f0cde4e7c4188099262e2e52108c661006104060808b9c84130e3442f410181ae082450e8b6b04222d1c2a59641065e219c080881f173e5ccc5898297174229f48b689a3162d084606b8b6b041228742a5832f164204045d08803173d08261048211168d082606b8b6b04125cdc5d0421181ae16245b5912f124e2e8424f829d173d082606b91af173e1da45b5820906f62c5c1b8964105264792104c0d701c6152c8d78b9f16d6228c197958b0729076e07184bf26864a720dad1c10061037e36886d301bd06660618529039221ea0adc94d0e82241a079c7010df2253203dc073012e004424f86d70dba095404c815b01e608143a08339033204646d782c5003201ea0ccc12d215607820adc0d7003a09b4135818102ca056c3a0821113424ad4979896a82b7035c0f089b305fa24ac855815a822f035c04c8073012e004400e811721ea42ac16396db058a4c542da85bd0e3e0f0c00c818f0e921d2c19e807b10de07a4b248427015e28aa08bc073012e007404c859f093e0464096861b073621944dc80af04aa26ec19a88c12a5e0782079c0d700e6025c0138011093e007436b86cb04aa0264079833d13c20844b6d8907025a267a079c0d70132025c00e87250106045c3a0874b0332059430d81e105f6057c70380f3032a21e49eb8c18833300742cf810f24b605f43e1812d026a033ca4b82aa822f0c6c1d4821080f7026406b849f02321bec1e185c3004e1dbc09f85b500e6025c0c78703067a081c03d914101ae01cc04b849f0022046437d83c30b86) (ReplayFast.packedGroup 6 0x13cc2948553026a048c86180df085210ac515845d0112010cae688fb0d42182a215c13502461b5c8d994af2879070e016813502461a1c0e186730cfe430c21580df08ea114429d934708c217bc7d844758aa6037a228c02d01be04d409190c302e6114420f845f0a7e17bc41d4451a17200b406f81350246430c0b9812d2abe05943e183a92dfa022422886d709bd114622e8475008650f42f789371362542a215cacd0d0e13cc016812d0d2e26d416d82ec8387083c9118173005a04d4096812301be10ac25680b90cda117430c85ff0112017402181c2885700b406f8687026a04b40918acd032e05cc336897508ba19c432a808900ba02640e1c8ff287a17bc86180290a7610740e1950a832f04d409186d7286a065ca1e8445295d065e36b96f481bf00ac8cf80df02ff138c22e402d8d0e2b3421086f102fe23e4346840313b200b436b859704820f6c0cb83010bb2481c3ed87e10fc6215c434886d08ae09ec3be86ab27be137481741978d0e10840bf840313b21b5c2cb80990d1a23e456686f123f61fa40cb842908a210fc66483878c06186c39e87371392007468f853f019209fa0cbc6d72a6e456a0bfc687084205fc7038347016e065c0f6417f81020e1c3f48acd0de20c042ec8687084210ac2148699199205fc3f0886927be1df432186bf0d6e24fc4e446b78d7e186c093813b0d4a3d541ac46a587c607b234cc6871236096a1c3c0370d0e10848cf844903da02dca93834684b70e1c129415b825a025412d815a8d2314ac335970e8d1f1a3c35986a50f551a3e25d86a70f611a36566887f0e92072e346868f07d6072c279468f83a20714517468d85d21b7c0e382ec8d17262c28a842f0e5d066621787ec8187030c0cc88408d0f11cc126468381be0c62215c6f103920c02080c1ed0fd210ac18040df81be040203dc68300f601c2341c113008204543ca46818d4e1a8c2c2467b8f461ecc21787928cf311543ef842f108119761ac8fe08c9315ac2bf807088bb117452a802a802b4b6c2a78097002a0f2203ac075005518ae1ac80868c471d0498a46098b2215441e4460181de20b22f8c41b005512f60538180891f12f4247885b242d005e259842309aa1092006c173001a005c02e88628baf01cc150839e87df01ccabe40d781ae0fba191c0d706450d4e06b83528bab035ca1f451981ae14622e7c0d713dd173606b88ee8b97035c52745c181ae27da2d0c0d70ee9165e06b88f68b27035cb12456d81ae24aa0f9c0d703e5159606b96028aaf035c928455581ae19e22a1c0d7164914d606b8a028a47035c68c451181ae5352280c0d70d05139e06b88e289c3035c9fc44d981ae4e6a261c0d727f5126606b896c8927035c4bc449181ae29d2239c0d71305059606b816488e3035c58a446b81ae24a2234c0d716f9112e06b8a6e8883035c5ba442d81ae2842213c0d71615109606b8b7a8847035c5bc441981ae25a2209c0d716fd0fd606b8b8287bf035c5c243d981ae29c21e6c0d716790f2e06b8a12878b035c58643bd81ae2e021d9c0d717150ec606b8b3e874f035c58743a581ae2e1a1cfc0d714ed0e6e06b89ce8727035c539439181ae29e21c6c0d714bd0e2e06b8afa86ff035c59d436781ae2d021adc0d712910d6606b87a4868b035c50b433d81ae286219dc0d713e50cde06b8a14864f035c500431b81ae286a175c0d707610b6606b8b88858b035c5c8429381ae2e3a112c0d7168907ee06b8b4283df035c58841c39362033a0c6d395039e070a0c2c553082504ce0c2861b1d1e180c03d81e101d2049c0c6813300f623820c6d5550b860632099c35b053204ca0c6c9311241061603d8e8f030a01c444d8111022a410a0c2c5f300f63a3c28080110e825a1c38996970df225cc470415f8b220f2209bc59102764bec44d841901d3150c37882e10d6d01ee03d80e901ae01ec2c8813711965e44099825d126201cc12c93d30f4a08aa09bc13b12ae01ec09b807301ae04cc12e856b04561e9412c85a6826f07bc3d640e9a3821b64115407b8b22384409b867b25f603a4b3281e1136601ec81641379c2258f409c40e99c2216442b6856b0cf64becb3281e1205a0d6451681e1011a26cc33d91c12b9a2674adc815f0d7e08aa03dce110446089403d85910ad615a42b3856504da03a48e092fb056e106400886d70bca1d2c39c82eb026e53ac0ca949306d2081c19d40e982ba04e203dc56b00f6522c1d1891703f61c7443e83b3008219ec09c407ba4b601ec0c680e880f7496c0c2807b031b1d04115407b81ae496c2c8807b031a406475087d880f71d2439c807b01ae496c2c8854308420a4c24f870d0fb10a4e06b859107de1e9440584e709bd061606b818481d316440748e11054e09f603991c081d3150c480869f03c20b6402086b726121e5203dc0d724b601ec074833c80f7035c92d807b030a0c6a03dc0d7075e01ec3d2418da4b60634074801d0022025c04c8865015e04f2074c22b24b61d043a485430602175413e80e903de0b140f0427d9c22108418d82712bf60a4c13e407b81ae496c35080730022595c18d874100f6384421083010a8609c4afd85d504fb0d1c225845680f7004439c874b0e82007403d811791ca025c4a8407ba4b606340d78011013201ec925807306361a8400e809725f658f41cd886504ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf41c740a18e9a01f4397802f0142007c51780b913f6139c0fe8a3b01ee1d6c09682a6817300c465180b510460f943f1826108e601440d793ee814301f4397802f0062177439d8a2f003e11744ff84ad085e17ec35184731abe06bc43d876d10e2422442b86e10c7e1404130825f028a19f447389ed0706085a042c07d003e1b6c36a845c80fb3a3c02195cd011e248c3cf801f08e606bc01780311482239c05a82a713f604d409691fb17fe27fc21485d300e6333c13180e700a1013e018894704ba27ec35789fe806701cc00f402f84fa007e00f8033287a13a48cf804323820c5c027802f11fe1b4431a8667020d00be017801e809f17bc4888533083e166414c404d88be00aa019c04d08ba00cc00f86d1046e0d0405c82c0809b007c0178033a382007a017c6d700f9007e00f80332c7a00ba019c15d003d00be18988f9025a089c02783eb06da02843f683f7003e00bc3c88585009a00cc04280c713a61782050ce8f003d013e00f802f0f22033c0f1846d062602cc10a402f805e007c02780a11d1e1614294803102720d3c3f640a190ee007a027c0310272007c059831303c621dc067402fac7a007e050803113160954236801f052a0a3c11880b3019e0f9413a89e90c7609b443d804f2bc21dec10986dd06b1007e12a822d03321a5c017801e833304b40b4c26d11f100be27982e1053d007e0188255045a09bc3d5863b08da1fb41fb84f30bbe262c0b4808d0332145443f85fb0eda21c443985af104a00bc3848229003e573401f869705aa0b6c2f086c30ab508b612a846d045a00ac0cc856109e61a5c16d82e10ab61d0c114422d931614a401884f304aa11b43f6808d0852573401f92db0d2e56d4116865f1ea2099c2c2429f845213cc16d87430ab5099e27982e104521d0c042422d81b2122a050ca2b04ce00c4116898b04aa02e413a84f30d1e1eac136863b014214a433184b50936078c3f64267917e08b6747887708b904e61f5822d06a1021604282ec819f04e406742158062262c116963d06a104e6147845d02720b0400086d702e600c44c5822d00820d44046826d04d623e40adc18102c904e6147845d0166021c00086d7006208c409c815d04da095209cc3132c7a0f92067d6f508b901f611b82c1020e02cc0ae826680131a043d586b10f25000606786e300121b5c03e82550062000445b851513162644236815b250200ac345842f04621fb2000c0cf0dc61b2c36b800900621a8409c84550b5628bc3d185fd0c7600043058885042904e601881390b0a21043c988292bde41c4445413982721d9443d87b725e104e68dd803080fb04e43788457080601f41804009819e1b8c00486d700621b2c350963d055210a41c3845723760c020ccc3eb033216120b6c3d3085e1fca004c0cf0dae00c436586e30d4258f41548429070e0f24294876510820f5431d87b70eda174c0b6822d025a21c443484052112215c3fe9409284619f414f80090ec60de42d780f70e2e34321e4c3c90b0a1eac2e98d5e879302cc1ed863d07910f6e8dd83d28793013c11682a30f260fa4af7934d12061f94853942306f2150c3fd42a3845a0a8a1c3c3eb08aa16ac1a885d3045a1852154c02b211e136c33c867b090e18ec3db866307d60d44ae98813045a5c02151c5d30bd5033e039845d1456010c04482a325f605c42fb86e9211e492c2a78461209e14ec20f811101b6033c38c86fb24c50a8e0398a2b040e00b4374824b84ea0952107c4910726172c90241978736591c24840dfa3620e4a061c5a706b102461ed812d0d8902060168081012211cc2cb8667131e13ca048c0810c3604b436684e90132526439e881d138e146433f8ad905c21d62040c0810e921cf44ab80810e8e1d2439e8737003a0fc4301803f02760f4420180c30122180c9bc83c90f52220c6fd905700c2253c35240c381021cdc3a387490e7a180c01f83d12932030c56c89b28187100c3a38091084223e428c89d909c610fc1c3409188e6165c2104081825a50dc3a4873d078500b60168123025a04d404086d109c202442f286d121890246368868709d219fca1e85190e7a271a040c687159a030c040859b10ea19cc429869b039209042cb82910dae12441ec84bf0ce1020606180810122037c0cb41c384960d620cbc687159a53ac1ee836d07a61cec0e483e281bf138c22994eb180e0aa2048c081018600b4343868d01be065c3438a2b08ba022402195cd07c609041ee408181021afc36b802d0d0e037c3418a2b008623fc491840d0a4e14ec20d841f04824f342288090810300b404081c30dae04b48e4841f00aa1164ac2840d108e1cc4bc541c38dae536ca1e94d8818710ac9e1842b010210ac0338687159a070c061820f005a04b415184ad0dae1124a1a9095055219fc43587d111921d642aa851925361e82154c03707a21c841ac42a38d0e2b340e180c3005a04d409182a9054610c420d958508ea1162218c2a9085210c223ac40d218910c63438acd0386030c151802d024603d425d86550b6e125c25084310a5e0d64355878b0f610a8e2cd82a30ce10aa635f842b006e1a1c10782a88857070c107802d026a048c34380df09ba11d4215866d08ba1184880840d0bde14cc20f93cd21860554a81866888571b5ca1a842a89bb00b406f8687159a070c339867f0b0a) (q (ReplayFast.packedGroup 6 0x5ec1ca825929622434ae442f9802a053417c837306f60ddc0a281650a96038cb20885f22ea53dc5348339146e247217cd10d0299013e027814684b3096451e42ab82ea2512050c17501410a8e35882a2831b019c0c64025804a0aaa177c1cf259d0b762c8831c85670acc0f741e78e4a079a0b3c16705dd0b6e2c384b085af246c11a42d580261502169c429081d00ae230802a8593116401542c188b600aa15fc40900550ac626b802a8553111c01542a7889200aa14fc43d00550a3e21d802a84fb10e401542698c6a00aa133c631005501de03b802a84af101c0154253881600aa118c627005508be221802a845b18b40154229888a00aa113c44d0055085e2a7802a842b107c0154213883a00aa0fec553005501f60b9807c802b053419e8015028a18ac0fe9327072a282a0fec015028a0cf40fbc01f00ce05b6b20854b01ca0ca48e8401582da00ac19e88dd0c5605340b2964110ba219c30f881f05f216444d4801482db0cf40fb8a330b2201bc2a8814d2c821344197816c83ef01bc8cc833c83e352dc287851e802f309c3048017059239c20f1c1af04560fc40fa81dd03ee00020ebc21906c9071e39a882b039e3a020e1c0eb273d06662969560832b18dc015417f872a2d520b6c0cf10bd057618480d2828f0b4c01841418b3a1cac29f413d95b227ea09cc531274d04de0f8801e82571fe437a82d70c5d03de10e800281cf153461684f6819f45d4283890f01f5031e149836701734cbc0f7409f813e1d4a001c5c70c9e000c06782550c8a03dca08827f09de191c05c80c70b76170c3eb80e70b3e1674a1a84c327ca0f9c175865c800703dc2e385bb0b8609543eb85b30006049c09d8137027213bc095859f218904e6001812d0276171c2dd85c304aa03dc0938099012e1f5c32286470c9e122407a84df2d9104de2e180c70172000c9c7825501ee049c04c86450c8e193c1428665118228fc1d6400380060954083c135026d000e00180f70b8e16ec2e182550fae1914323864f020e333c1f381650b3e45342d68359192d041e12a86470c8a000c07b8099012e171c083412b803213bc9e6859b2189041e091854302ca167c3c289e31001000e07b8099012e171c2dd85c304aa1f5c323864f00e215e42b98111021e122407a810709be0d643e6872101fe386c7368e051bb606540e380030e8e39a207bc2550c8a191c2dd85b301ed033e01b94110b31031e06780c704a5033e0638255026e033a083c099091204f2067c5bb0b8e170c06385b30d5202e480788d8818f04540bd82550b86171c2dd8135018e1f5c067859b06b203d4a1940cf8b76171c12a86470c8a16cc35480b92cba16b2063c2550c8a191c2dd85b306be23542c040b98b7616cc05c8115057d02e612a81070c9e171c8e080990106031c1418285034a067405c40c78b8e041c12a91c101321914323864f018e504427593e50b3216b409b90c2818f041c2d982552382031c2e185bb0b8e226417386450c8e193c067812b003213bc2d6859f0b364f32095c099054a24b407a8123026a1f341db812b06b250ca095c123026a14942d694af189e3254a1e8e0d0bc63242067c10704aa470404c80c70b8e1914323864f24b6033c15280f503d9033e00c84ef02224f342cd80ce820f095432286470b7616cc19a80f786be23541a640c784aa031c19a86d706d5031e12a864f020e031c14180f7015a137a07bd4350b8e470432286470b5a02642cc80ce818f171c12a91c1013250d4327819d01ee031a083c5c704aa470404c80970b66041c2e185bb11320b9c32286470c9e13bc274827f02fa1224a1e81a52822050409c8147025504e60d2828106e6504414e8139028f0ce495741418af2159c6248c2b18ce317c4bf85e31c1904e61c683d907360ac41c8412b9526145c1cf410784aa12b42e185bb0b66171c44c864f0cae06bc09591c1020e50d404c829b052e14d406380f703f60b1439487630b1e0cf4086813909de1394054859507e904e62e38255025647040418099012e50d40d786450c8e193c460813910f20704a0887b9026104e62dd85b30c721c94302412b84aa16ec2d986450c8e0cd41af88d50b5a496c1914107835e095432785c7238250d404c8083018e03dc08394112391041e0d785bb0b6621e431c87250c0a3124aec8bda81ef171c3228647034a24b42cc84ef01cf16b4067c1370b01031e041809905060a140d280b9861a216403c88f8801f003c0eb86f3115a334205ace6b1cda1a9c70d40a18f0a04aa048c9fd0055023e0a38a66810b0dd41c0839a80130024018407d84d6133a019c551214619ba017c6170735007e00f807d005e2b643d380850bea47bc0178033003e01f456c817e810b236c0174051811e1252017c01f005e098c028801f005e09743648085148211cc13488e7016a27ec315869d234102162f288ea80a3007c017807d08ba1b3c8e0807d003e00bc12e8031148227fc028834f0e5e08bc3f9402f810a007c12b802e810b0244017801f010a09640468087038628f41ac4085803e01f423981af010a00042814091803e00bc03e847303fa024404681411341024623981fd025a0f0c48386fb0bce04b409a96c2805f00bc050807d003e00c4520850d045e1fcc1e38473035e02e41e9816d0eda56d404840b9806208bc1a98a3b05ba) (ReplayFast.packedGroup 6 0x52fc42f91750996161c0f3838d00da02ec1c587250b221544b508dff0662038407180d1019e0c9ca2f859f04fa4a42112c37f008a152ca5f885f22ea079c522838c807b0dfc02284cb03ce0e3403687cd06fe011426580bb07161c940f38de703fa00f460d8c1d280e472201ec1e71bce07f41bf80450a9652fc42d883d071a02ec1c5872502ca167c0878225079a1f0c04e952728ee56bc01e8015082e099c1644225806e379c2f8952700f212942ba940683cf079c112837e83cf079c112c0630089079e02281e70c66005430981950cb6131c037854d297e217442f90fd234645d4b678d210ee5079e022901710ba187c87e81e70e0a1dcc32d82250029079e05d838b03ce46c41d84225893e58cc11241db934e005205dc2e7058a02ec1ad82c7021e01142a595bd10be45d416c822526820dcc171806f03fa0dfc1608011072e173c06884e90b22076c98a82bf2db61cc404b893685830b04171c0450a9656f4952885e85b30b1440182c7858a127c05d8327044a424402242c5802a011405d84d506fe196c2a582e72b7a217c8ba885d106a16242e796930b2215440ed855d08f50b06033801e857b1ea4a2e95e726f10abe396859d1379018e886806305710aae03b80af29d901f62e2807c80ff501c29f807f053d072e00a82670421023e350862a80c7011415780bb00c60dcc00e849f011e2c1c6e0875d1602152c87f87050d124c52047c06303960a5c4d18a6501b2023a0e5c2970aa213a403180ef0e4a127c2cf8373003a5bec85189a32a4a02242a590ff0cde0ff2031c04505560a7400a849f0ada018c506854b2b7a1d7442f90ff22ea1c1498a851101a237fc4e64063853a005424f856d0022011415583b505161624b2396d901a2019ca2f9315134e018c3d4874103950abe14e8014855702ec15585c913e10aae1558339052e29943e789cc85570dcc14581651239018e0718143076a0dcc145855109d2007c00e829d1a6e059400a8267123a08ac0af860300c6000212cc5f10952093e34a8014844717c4a78414d882e20bc2f840bb808a053424f80bb008a45b411180e5065234dc10b82e712c2590430b81f710ce034440f88e507765b6c04c809706e612f2111c2e7008a0594111837b0c4a0c84175891f0205088e0228165045605348b6879d1419040e24f801481770c84022858901765ab400a929f22da200c5b040bb85ce011405d912b06e615b4182814c81770114b298a06808b02ec24f8367008a040c5814045808a299c19c8367065e08261f889a302c905fe0398014808b05fc0b280bb0e420d9c199806d035e167430d923b008a100c1158b5d0e96501c16a807882ff0d9c199806d052e02eca7c880316b20054260893d078102ee1b38b6502fe299c14b80bb16064a6452440bb96ca1d741b3817f14ce0a5c03683330412282407785a506e65bec04e80bb02fe299c9de836684230ac42f882c884130a5c16341fb855e00520bfcb6512aa25641b3817f2b7628220bfc36716ca59c44d18b02820705345a98211002a13340bf8a09021e167c14e832901ca53e45ac84df08ce08242c7822314ce20dc03684b922ea07f408181fb0a8e2d72111d2cd0029082615084ba83f700542c894af057905fe14e832906f657541df85590abe205c41a92cd16a5002e240847d0bba0fdc005417b8be212a20a6c2e300290516274803281af07f42f8802a802b00543154077815e1f0a00ac015075e053403b84bf09960054a7c8bb280ef035c00a80770d7202740a6921710ce45cc4db885b107a1cb4077859f29f2137c0a28a8d152612bcad78655082e07f429f41459346005203bc077029a00542a5877b01ae0514072832902f606bc0fd895d2b7a185c0b6885b10ba03440338069100e20f441a801f02fe53e42598b5b08ce16240878099012e12044318659013a029cad79337056a146caf082f683f7035c0a29327029905ee06b8015028a01dc0a694f9264e05345ad8a69097e4a2a08fc02b29320b0203bc14d002a152c08780d712f6257c10c89dd04464f4c148889304ea051415580e5065234dc03b959f08f2034c4df893480ef01dc00f411b861e5dfa06bc0d705b205342a58591023607ecade94e710be1c148ba8551262a452c06883ff1bfe20cc8d5839f028a06540f340d789e2035c08dc17b023e00540a6854b01de124c2cf87252b7a217442f861f23620b6427485510b224a44918811b0b1a084c8c6806f09a20c7c067411b802a167c08f80ef0e4a05342a595bd10ba187c8d882d92522105c2c8885b107a10dc04e811b147e38ac232963107e9047e08f817b82f60d620edc8510a09047e21284b3023e07f4a0c8340823f109400a817b029a405c42f917510b6447c0a282c50e36046c249859f03b60b642748591295e093c90d924301ca152c65488b51066175c1b986751a6e034404c89dd124a047c408945f22aa1e1485c82571361076e0a68209202d05ee3b4801529f2245c1fa814d0b12152c8d6885d106a222421240158c561c840bd814d002a09640fd81db173605120edc62b02f61c8412c81fb03b60fd434e8015021a05342c495b70af6152c071915310b6217c832917529a65cd48bf839e83b70054086814d0b12076a12cc14d02f6162431580150ed25a248de83f482f70534b20862b05f20594433881f0ed2))) (q (ReplayFast.packedGroup 6 0x9a404b824504a2492c10b8911107e05c401993b104fa012c028c165025a21bc39894c080971a840d7815f00ba082c39c805d0096428c5e9805118c631948dd8c4a80a3308c602893b183d00ce1348097048a094410b81710066057c10a8075005500ce13481c902e204ec0b2812d02461e14a60864b0b46250a010c097048a094492585f70092104410b8911107e05c40de802106b2167439081270066428ca6082dd0b32059443780510b460722093c02106b21c842ce81bd012e0914128924b0bee01242088217107e05c409381c9016a1e3c0a3c15b02bd049e01083590e4216740de8015012e0914128924b0bee0124208821712221ea441f8171276209f4028853f02ca057c030820b0e8253fc0938f550ef100860de8015048a09440108147267206f400a825103a600c435886b31ff2355c9d880b31a39074e122823683a3050c0b241bd809206f20e2cc9918d61ab464e41bda4921ea209dc59f02c904ae1588014811b1d54147853e807f06f406485370a6205d40dc8127007e04ec04688c105e219ac014865100e608e403082870d2654bc2b6812a837b02540648175037a27141c280730d2a0a1c030827e837b14ec9a541bba9f20d620dcc1b9025a1a240bb81e6837305d434441b3a0fa1b7402641b1800a16dc35587b082af1cc40ab40d784ce0ac406b418b81ea137c3e6418786b207f481f417982ee05d448a8981007905a600a84b309aa266a09bc1370079055e39c8242806700742748721006504f610c825482730e5401e41378746249208fc219007903e639683a901de14fc8d395f302710146a0c84df03fa17c4437404f8196013c36c91c0809f03e42398051009e18cc0ca813d09a60052027c473026e0144027817e80a3032c07c84730dc6136400a8359003e311c0ff803113fe2634351850d0f1601442d640cb826a048c09680f908e6032c0ab830b013e24bc2f689b10c8a191c1a54107842600aa07fc0430e0d03e616b801e8197236c2fa83b88177008437380148153108c1458675257a1a7405d8a2880b7026402d80cb003602a2065c01d00b603e407f827f03ea08ac3a080ca81d314ac29d82c8819703a406581e081ff026407c805b0152025c07f811f04d20c6408385270be2057c058943d1eda0e82083c319020e23fc0ee824b0391047e07c822b03da005425984d50982108c5d8829d0be21d2418c8e1d11fe1abc70f40a983da006410a807501fe01740838269002a135426084b301522ec2083c02b0632081c10b924a80b7026401d81ed020e016c54584bf150e047c00c8169015203fa0b4ca8b097e2a1c26a81690029047e2f88099023d016e0f6803b020e026426584b5152217c402d811f83fa057c03c811e80b700ec0f684cb096a2a44259807b01f20264115874900b605a6029822281f303e40ca80f9007607b40b48a8b09aa01120b4c1ed04ce12ca083c8fd099623d207cc0f900f6108202dc2150032387460681ed01fe0c64658892d00b623fc6f483d71c3e0bbc6e740f9813203e400c807507da03fa07cc1071dd203e4925821702bd03e6083825103da03e400a84b309aa3e84197842281f3041c774827f09de02642cc8251039208e40c18097045607b40fe82110592057c27c864d0a7614cc109891d0f1e05a446589b101f204c4a9788c082d3255c0658348820f1bc404c8ee9041a01d42cc827f020e09040bc81c8820f0954083807107e2032c167869e8203131c2688422817756445de40b5842a501c01540a184d2005203dc03b01422a2c03d84c703d9028603d8de7228d01ee01d80bb00f600540f680a1097e132c543826707dd028654584b504ce0fbc548407b80f602ec12a803b0202026404b829d016a08642e5827504e602846998e5b0736028c0f9869d07b1040601d81ed0522172a05bc63d054501ee5668031286e00ec5668301028e07b43d4810108ba1fa49118477016e381c0c58d26807700ec0d7816904b601ec48540b5816a4adc71086b31cf501ee0d78acd00f600ec3a481b280f7061c03d81bb1bd905a60b4803b036206e43a481bb830e460c6e941b982d206ce03d8e96836305a403d8e97007605a40c3807b0e9237b20c3c07b030e37a40e28dca830f06e40d98dce82d300ec0d7850a80f700ec00181af286d000e210803b00f605a40dd80ff281a000c17e830303cd000e01d860700f606bc00181b1030d06ee01d807b035e181c13b95df03ce000c17e81b187c226ca0b4c03b00f60954369829b002901ee0d881688077108401d807b21de0da40d8c1af244501ee0de81b11bb900ee03d81d1037600ec0d78239044901ee0d788f300f6096a0e8c1d1084106ee0d7803b0842010415d85b103a6024c0dd81d51959024e2da85b1012506ee6f981bb197d074e210803b035e0fcc0e8c457037a0c0201dc4212d1a06bc0e881d30bb600ec0de94151bd90746b468e4303a206e465f8d451be508962d081e683931f14112418783ce061c1818994830f079c13b834703ce096c3328421030e100c0e881d507e2186c3b08300830f503418081d303920fc4a06827904b60b0430d877d0686061c0f642c19b9a301c7058acd06861aac112c6e90029079e4b3835d0079033e45c881f231d02ee016822a80c719bc09f404584ce005201ec04500c600f411283b0807b00f41bf80450a96) (q (ReplayFast.packedGroup 6 0xa401080f70a9200bc01f819d033e15b410c835d0b1a0b0c07f403f86e607cc2c683f8805f171447840298bde17a40e44025872a0572004c4e92879000e017824100ba012c15382a9005e0024136827104ea000c05d80250002030a012c03f0042017491785b52a3a010c02582a9005e002413a80bb054e09b410382710432086c10e8175000609f41148577005221bc0129268805315c42bb80290106022a014c5710aee02ec01e8189010a031400a82b1108602c439c90a28013008402e802f043608740ba804b055209f415382290012564ca95820704de09ac03180650be6094c014818100fa5b04066930f129901f6017804b054e008402e82a900120874103806300ca17bc13780bb0e720832032c17500f9018e017804b054e0aa4010805d0012081c137803f00c648bc2f783590175018e02582a70042017415480092a5600bc10d8175008600a4277802f0042017402582b1012a0a9c1548009040e09acac9803f0432086c0ba818f030215b42e895570b5a23e2004c05d007e00bc10c821b02ea000c02582a70086063c00484df012a018c13782730d961a4c4cb81811a7207ccaab8c8f0b59018e017805d0012137c01f804b0006010ca1d82a9054e02ec0788021009608a4153802f00ba000c10c803f0086063c2f9800909be018c10d8175050e06040f98065025a253404983c280c705d4385400980ba00fc025804328760aa415880150012012c158859b007e017401782190086063c10d8175054e09bc24a869d132e555c03140659c2e32e40598d3080c716b41ac8d3880bb08d4017403f805e08d402582a7055200840318207007e137c00a8229000600bc10d821904ae0afc02e803d02ea09f4120806504e202bc05680c503e60214157818880cb012c154802104520a9c001802f0436086412b82bf00ba090405d8175007e137c03181710b22081c274827d00ca33d403881650e6221ba031c04b007e137c01082a70552000c017821b0432095c15f805d02ea09f4136826b0956118c2bd8165018634e201fc04b057e095c0178003055209f4153822900420ac410d821900ba025403984e90432086c10e8175007e018c1368271040e03842a4883b10de03b2031c03f0482025410c821b043a05d4031854901e620ec30840f3843605d413581a9028d018e03980bb02ea0004135818101da54ac03140ed89d220ec3cd81f3027e1744460403f80e6090405d80ed007e03c6135800081db15c410d821d02ea09b407680f30dfa0512076c54901c31c8c308403f80e6086410d821d02ea0604143803f0a9206a4070403f8ae203cc37e8701007e4a4202ec17504ba09bc1398275092a081c0c0805d0d961a4c9318d3903e6048c0968c8f01e628fa017c15b005d02fea1e8254805f05ac00184ad07fe05dc14582a100e600bc04e813d01da02fc3de87bf106a21840d18a8b13ae2a54833858b247903b60bb807309be00bc056813d009608a400e80e182ca057a017c01d009609f4010817700e6137c255857d0ad20664b70948f05420a9c1148163005e48bc15f806519ea01c40b2883b10dd01968aa866f00ca03b4078816501a626ca017c1630512012c13e817700e6137c255857d0ad206642cd801500060a8414582a9045217bc2f9810506b20e541d783ab0f1a00f40c487550a7e0c7c070816500e203440cb94ad005d058e025827d02ee01cc26f84ab0af600540b582a904be058c2f780c31fce3fb43518fea82c7012c13e817700e6137c255857b0afa097c1b18569045248bc15f816302ca079c0af81a513bd061e09f854882ef00840bb416b804205ac0bbc0f704aa17bc7d8808682d7000c1b9815b009609f411482a100e6137c043859b018618ac2b585770af615fc3c4839529f212ac0c390a3007a02140c480eb02ca079c0bb827e82b700840ad807300bb137c02e808682b7056c12a416380e604f4231415d82d617520adc5ef20bd017634e83588007056c02582a9054e0084001816500b9056e010804b05520a9c0018879038e1b8c0dd84de827b02bc26f400382e604f4130825f00062084087800d04fd000e09e804b04fa098c13080730006137c25585690afa0594038413d80960aa4153802102b600840258229054e09f41548be7001e0c240d780d28007000c09e81af00960aa413e822902ba0984131825f19ea137c255857b018606aa0aec13d025a06bc02582a904fa0a9c1148021001e2f9c30d815c800704f4096802100e6000a0adcbd518c230ac0e78bda827b04b402582a900420a9c02ed395031a4cf2017c02f13ad012e010941902b6012c02e805102c604f202ec15b20fa5064010805d0086025c02885b50b72058c12a81b1086a267a0d8c0430d2a05c42c8816503ca01c20b8c57d022212220adc0732831049e0dc8164816f17bc028405d8be6014602184108097010c16940058362001435a86ad0f250126466870f06ad00ce407801480431ea40d780490bee20fc0b889112496104410b82510472091404b80210d4209a401986ef01764ec413e804b02ca048c40d886e809702ec69c827b0096383c73f8e79016e37e2025cf6f1ed23c246758ee3129618f42df40338f5217dc02484110042025c12282392496085c488883f02e2012c019827d0d960144aa2815e80a305c4028404b8f5217dc02484110042) (ReplayFast.packedGroup 6 0x6a20d5cb2d0206224459a41a9803a590488682b910ba0a5c30f81892362040c5989529164202244fc418baeea41f401280530331060e096945a80eb07f403a82150316000c0154173a62a518c09681618266000c0f6408982e6060c01340438e4a167c07792910b22043c0dc816128b64c5404480430b46573400641a7855a190416f82ca834b2cb4b388bca82c7008401341518066047c0a8808d02c5068e127800c8343083410280572ee9067e08180c6832f154415e411d935e26acadd8bca81d707f40e5406380c6047439380ea80f3379c03c82150591064e6f3822707a100d63c7804a805b1fb401684f30f5606bc01a41798e9205e43e0418f8b3a012a0c6c01b0371062e0ca82150099061e3509418802b06cc00a40d781ae00520c2c6a109bd005e350801681871a8406141698d4205a201ec1d7007905ee350818a82ef078c00a41758c0200f2040c6a10101031e19f80c68003000400a413382660052013c03d004e0052008c0110029047601e811d002905ce01e83550029017e350805e81ab035400a409b867e026a0b8c6a10909059e0b3803c82d7070c01e4163934a00520aec6a11011056e8e6803c82b31a848e0415186e200f20a5c015044200f20a3d6890079051619f89e082831a842ab413d965e00f2098c6a10a45049e01e846f0029045601e89190029041e870803c820b270c01e40ff8ffe00f207ac6a1218903ce01e91af002903c6399801481db1f5c00a40ebacfa00f2070c6a12ec903368dc803c8193512c01e40c5922a00f205fd579002902ce350880481631a84a9e40ad8d425422053c6a12a1d02561fc803c8127163401e408d8ed600f2045c769007902163ce801480ff1b7400a407d8dae0052039c6cb0029019635f801480c71a4c00a40618c66005202ec1150079012e350835880670e7401e401b874600f2009c01b00265dd2017c23705a21ad41a04025a80e5dd2006c003001a01cc00a804b010e00940068073001e09940614025801a01cc00a802509a60a3c001857b094603d2012c00d001e0994019802500ba169c3b3801d005e0144118405d800600340398015009709344a34033801a01cc02e40298e7a52640939314801f003c0068073006600a4144804b075e0176001823e8097000c01fc16503d900ce0068073002a000c26984cd098213540bd8bb0805308d40064025801a000c03980150bde17a44a3400f801a51fc006824d00e600541508003128e17a4303849d0006003412f8173001e06fc00680730c55003e0fe8062801b010c0018033001a00a40108185001e00fc1798c51003a015c0128741031e025c468403f800600cc0e4840d004200cc006803f038206bc02580d2807f000c01981c9001e00a40c2800d035e008407b817300ae00fc2de81a700ba557c33486ed05fe09fa01fc003005200340d78185001e008407b8173107601842a484ed007e14fa030c53b0a5a01fa007c003005200cc0e4800d035e008407b800f10f205cca1e824111fe183c685854902b21c3c406892c80bb008427784e9079e02fa025c021006600340e0887918a2000c0e48029287a09042088281042e0a7c183403f800600a40c78411042e00cc00681af0a7601848e4802a8067010c0018029030a00340d7802101ee113c0c7841109d208c4133803302e620ec2a4870f007e00543a48d51038a064a01fc173035e00845eb808d012e1a42019c043000600a42088267031e13a42278185001a00845ec821f02961cdc39e801d1d12023498a80c9054a03d2012c6ed00650036001800d004a0a0401f8241039100fe01080f7000600a401292712e2201440018231007e061a012c00d000600a401080f70096167c1d783a3012e019427485910086014410b805d2e9e0a0c432817b004a363c650405d82aa02ac02e4065800600a4917405d803a057a025c003005201440b2805a804b04b4091813b2f161be4ba9400d800600a40068043004a09ac0259411004203dc13582550cd2010c208829f017e085c2748173012e19bc13f978b036e26d448389b1019a050401382ea809700840018043004a09ac05f80290822085c07b804b012e00fcbc5805d00c7181c083405d89d205cc2a4805d13621bdc0d286652e1501760b9866f04fe06b4075830d0261012e13b80030042010c014826b082205ec05f84e902e603dc0ce81a1033e152404b89110b3219bc188978b0df226c43328580804b000c0148051004a00fe096805a804b000c0148021004a03dcbc5803f0342012a01fc00300525e2c0c78051042e009401080f7007e012e4d881cc807f181ca0a8106801b05cc0018029004203dc087803f00ba00342a486070342010c0288079031e085c083403f8042025c2cf8173000600a407b827704d60954004804300a221940bd812d00963282012c173000600a401080f706e6009401f81a10a9201760b98097021e06e4021978b10c61bec053403f804a167c1b98173000600a401080f7012e043c0dc800d12de00fc01e804b00ba15240d684ed2dfa328202ec3730c1a069c3cd818906ea0e0c1c8404b8b3e05cc2bb978b00860144a8e86f90f0a085c85c8548807f008404b81b912de167c001802901ee08641fc8255017e0a14bc586690aee1dac0a884fb0a41009601f81a7034206240428025007900fe1b981730006)))) (q (q (ReplayFast.packedGroup 6 0x211428e80e5107a07bc246809d0f91008600084230cc200440098705298a00c445485ed056e20e4323864311120ef42b180648023007c0098001007a00443a082e9064a008201ec03d0aa20004081832d00de01b4022849100ea057c0b28001065a268c0638088807b00041968013074a4c6c02e80110e7a1d0439f804100da12440fd820d12c617d4b3b80930079010600980110e8200041d291b1109a105444782e9004307bc19881db0921004e00080130042080c000801300420e9438684232362212445294c50082124498d832d02a10106000801300420e948d8884d082a2912010c00100260cb42c880410042019c037806d042e1244472914b0142036c00f80030056085413f404180260004192833103de124408185108043518c98a80d10002004c211858f07fe010407d87c7106a43f4010866122d2120a010c4fd09d20004009832d0006008402381651366180c0af822b008a1ce405a40478042000c27e80db09d20004009832d0b3e06e4023815300a2234c124829f02ae14fa028c001023614fc2f8829f09f21f32023c9b303c20d8408b4041800204041ff80130846141c41b915d000600a609681ec80270104009802900a201bc00081010f9a000ca314041808e004c014804100a201bc00081010a9616248d6885f22ea468c02b831f0786034407e80592d9e07ec8f8405780de0004080901505ea039402b842680b301bc8ba854b000246ac07e80fb01ca164c02bc401074d011e014804100a20084037854b000216248d6885f22ea011a009c02900820144037854b000216248d6885f22ea004c0108047959e109c2199463074d004e0098041005201bc00081010a9616248d6885f22ea2b3c28983991f1e0bd41d380d107fe1422009c02920fa093c014805101325dd40098de7008e07e402b40478052379c023805100de0004080854b0b1246b442f91752346016430982012d9e160c1e140598a9616248d6886722e602f404e81fb017609041414013805241f42cd80510006379c0fd8047002601cc03f807d006e5dd402c80532dc2015c10285f910761d2c0c54057805201446f381fb03ea08e416640518ac6007a023c05703be07a4bba80390785010602089a300820674023817f000200a4080816503da0144115807f067214440978037034254d44ab4051805201bc2014041805201bc00081010082379c83e96fd02ca100a023c02900de0004080854b0b1246b44339173244e1ae405f81651bce100a014c0290e4202140fe80450e9d00a62a58589235a216c0238029003a0142014c00109f2132c0148469084e02bc80e842c80a3011c028806080cb04ac0b740618a9600042c491ad10be45d442e861f10b646c41b783b3074e40749978ca9159e0cdc1c98067003e0222028c0470a9600042c491ad10be45d442e8835042e4de447283ff01a220cc213915d0346213c1e24047800201440b28061042e4de409981a3003a13e4023406182fe01440b2803b0a9616248d6885d0c3e00040fe8045229e0ce406f40518a9600042c491ad10be45d442e861f10b620f408796fd0f8613e404e801d008e268c8d8839300a214748bf40518826482c2454047842e4de4472804701b605f40b28160808301bc016cde70f9900a60958258801f01bc18c400180a2010419780010456188c1f84001803a0cbc028802d0082059409d810f000205540a9802900a201042c8802d09d21544a2f93150e624d6c29f81930b46007c0074029859612dc17d8197023100060b2801d005a01040008043096d0006020802d00a205940308291012e007404c81811c0e1e1414b813b09d21544a2f931500861cc401490a32abe0002030c05100820cbc0bf82370c460bb2028c12d00820cbc016817f045610841f8807b095a1d040b94049821e164404b809903f613a42a8806128be4c5409f80f10e2221bc02882130b4603b40e4402d819205fc020859109d203343af832f0092007ca588291262e019c15c82370ce60bb4514897d0402043c04d8585127a019414c802c80930104066832f01aa04ec0b28591134601240108182809300440308551003a05fc04b80f701ae50040a287110091035e030855102fe13a43a0873911a2501ca9540d582ee08ac1f8874106724c5451381e0819b05fc19780cd003e52c41488067103208dc176917503ea03ec27982e10e8215ba066c32f003a0224013816502ed03260bf814301c6059406490fb065e05dc2108291004d03260a19065102a216cb2093fd003a0cbca5883bb00c605441bd82b28083010406480cd2c82152c0fb932702da216c033911f290203cc06a801d253e59440448a3481ab03941948d3701ae4f241468a98819b040c02082e7253e0692064c06d052e05b4b5880c923322f2a064c17f010a0a5c11b4041a526007419781a90082040c066848b023a2f2c518875d021e03bc98b80c9102e206487e87eb22ea43344d18a9500da0a5c6ff88b101a20b841b9837902d60764418819102fe00dc06a811481930cbc9de83bb152a0de406440cd8e4a0cbc2a3919926362244b6280d90e1a01b454e80e305ca0ce451c82b501990106b20885d0c3e46c415c8297052244341b9832f003a040c0d58379062a01740d681b902d6009c0208830835b05944ea833907e106ae54c8339041106a60d582b90522) (q (ReplayFast.packedGroup 6 0x1c440ba81648073041c234401d808202840238f6f009e39fa00cc011010e1ce401c874b019a518c05f8749262a000c40684e9003a04b413f80b5003207b201cc0890022021c00580390e920c7c02280910782019c49e40398112021c3a480cf00161d2c00880bf019a11741c488270caa122ca0380410062011425d82472da6125c01c82e10c39033e04480cd063e004400183ff008a002c1e08389102e122c02091c28113021c066874901aa034c1d280d70112033c18f809100ce48ea06bc70d0846009c41340d381aa108c06680870e921d2c39c8089019e02fc00e80d281ab035c04340d389d21644a31931501ba000c06a80b501a6182206bc0210e72005405f80cd242e152c42e885f0c3e45d406b836f09d2518c98a80dd01a2001c4198339084d035e010854b0082033c5a8813881ab380c01840078896064c036801f0006001a069c041019a4c5409080a3006101e61e880790012324a067c0a100610196020947480ab01540328655298503363a08086812302f404840c98bda00fa02cc5ef00b2012c0b740c78e42051a048c0bb000617c404840c58be202ea061c0bb03d900d630980a6800300d400040bf831e0002017c02f000102f60c38000800b001400040bb830a000200bc017000102ce0618000816305ec000408181020002056c48f0001023e047800080bf017c00040a982e20002053c7cb0001028e0ae80008143056400040238046000204dd3230001025ea3b800081274f74000408b9fe20002044c141000102160988000810704a4000407fa952000203ecad5000101ee874800080eb2f7c000407381ea0002038cc57000101ae070800080d35d040004065928e0002031d6dd000101868a2800080b702cc00040598162000202bc0ad00010156053800080a748640004051a3c60002025d3cf0001012614d8000808f0a540004045853a0002021c6770001010632d8000807f3454000403d898a0002019c4c90001009e266800080431354000401989a6000200ac04b0001004e35d80008017002c008c1b50001002e00080110016053ca7c81648023000400584d528e6012c00084cd09aa108c14e84d303fa00440ca8d612d622c8a008c001099a13542118a8b00222c8ca40837d019d004600084cd09aa134c0a785f1095a07441558a288017000426684d508460a74005848b0022151c3cc80d9135a28a48888bbd15862c8a008c001045604e4025400b800212b426a84d3099a085c0a7816908460b540af8019065e016c05482a48003004c38280110a96539c01085910022152cade886722e6009c0b2801300ba01c400e84ff19ea005400084bf271602f4033801f02be0854022804c80030054010802702ca13c4008854b2b7a219c8b9885d106a16240098705000200cc265924f03da02f401e806f00d601a4910812b0abe04240858499001500ce00880210b22009c0b2805d00e203440098cf50a9656f442f9175000200fa00ac01100421644013816500ba01c4068801319ea152cade885f22ea00040198015007f10b422080e3230a03aa00ac033013a00442a595bd10be45d40108591004e059402e807101a237fc0098cf509fe007442e85890e0a0004265924f03da057c01e80e32cce4614033812b042a175c00a8d38807b009c0b28021003a004c2c8805d00e213fc0af801101a2152cade885f22ea20cc274800106760f2c04187250b365542019c0110a9656f442f917500421644013816500ba01c40688dff1066007442e80130e0a000424384bf014617342e0839b249e0542010c011004e004c3828001004243b419b40218022152c009870529ce0084008854b2b7a216c01e911f10ba004c38280010916132c927803300c60e9c8c383b2807b00442a595bd10ba1624013816500261c1400080c50042122c265924f007a192404580d10766599c848806d074e05441c9403d8022152cade885d0042122c26580130e0a493c04a4027804e00442a58589235a217487e96910025009e00880130e0a43b4081801d007a009c2a580010b1246b442e856508e211a41d989530996493c2c8870f0e220344b618003009100f64d18027800200f40098705041e00442a580010b1246b442e85cb00261c14225924f0aa20af4a738026807b00442a580010b1246b442f917510ba004c3829033007a109c265924f00420e9c2c88551057a034c6ff80d10336000ca2d403d807a0074008854b0b1246b442e861f0752010c1b7403d80da00442a58589235a219c8b984cb244e1f22010c011223a004a008c00100220e9401f800100220e9406c84230b16004ca8e803d068a03ac071840101cd004601e859b004200440338001065a004c0818551052601040b2834502be07c402a814b127100fe000803d0022019c21180130e0a5a744268415111e5bf40f7403d807e000401e803f0083008400985910e22011c020813702c64bcc3e9403f807e00041de84f900420044033832d002605941a281fd0206038c05183fb052649540869283074a07bc0af870f0e22014c093403fa0fa000427c802100220264bba805300aa00fcb7d805107520102028c021000213e483e801101325dd401f805500320cb407f4047875200041968042807b0e9406c803c808300040cf403d8002108c2c58547077a119c27c801100ce004c382930323f2) (ReplayFast.packedGroup 5 0x960128047018e010c0034047800e009401980c2808700540208e7e806f02140184025804a00dc042804701963dba01bc007004a00dc05d8487017a405c430888d0036041c08f80411e52010c1c8804900a6026c2fd94232f1e1a12021c0070082041c0fe801b003206547d68d610ac900de0288006804b001c00a901710ba20d4019802507fe11fc0428138804b04b409a801528b6009401b8139010a011c0278d98806f001c3908063028e104a012c007202e2174019870500c900862ce8fa318e2016c29f85ef0bca03a200ec0bd0189006e0108165003600740378007017a009c3e689a31bcd006e003801d017a01bc2a6802102760594013801b0ec6010c01b804d0b0e4e04890885f2346451c05780550cea066425484a70a4e14e40a68569004a437c1d34055800e00840b2801d0a9a006c3b18043006e01342c39121015e009c9c0885f2346216c88f846b00de02f40168189021e04ec3c1877f06e6146c0dc93632cfe01540a483a6809b02e400d4043800e010c46b808303dd00de00383bd078a161c890401b8ef60054003877b004e007405e804d00de00840b28d1b0036025409b808d02b600dc0559774809b028404280151ff900b60038027035e00b200ec00700420594013877b00c20134034858700e2062445d801b002a007403a8095026e0f6404680af02b501c60038069009201b40924069800e0134030802102ca1dec2488069077a02bc00a801d0172006c04a8137011a056a034c007009201a2026c00700c200840b2810f004e1f2403b809d009a12441de804900da022cac4404d812e02b41ec402b8056000c0264061800e00840b2810f004e1dec020858f0eba006400a81fd032a00e43ab87050a7a1c543b8889f1152447c049913f0f02485c1b9926107790156391862903d500f602080270a962d42010c77b002a08aa00bc007007a02f40f64007800e004409c808e800f00840058007008a0594087806100e2005c1ba837916462ef4b7e87c9134602ec052823b068212ec059856b0102015200bc2330ca6005c00a4071800e01141d483af16465ac45de4061800e011415c4021800e0cbc00c83f0802f53e405d40078846008400b80bf002a1c840038589242e217487e8061226e04e201cc7550ea21c8400a40078e0a1c34044848b09d21544a3193150eaa03749248006802f02242118021002e1c1438681a70ea2122c06e946323f60d0200bc4230042152c2d48621084600842c485a910b6217488f90fd226e018402e8017084e00e4216813d08d21d7492f807106e6110408f80af1042041201cd22b0071005e044872500ba10641b790cb002e))) (q (ReplayFast.packedGroup 4 0x3600380170176000c3af858f0082002400f82a1004e0a2cb20854b0026217401180a721fa19d43098771001a1c1400780b100fa379c04e81fd01d25bec16483af002a4f2a007c067001d005e00380410012007c15080270516005c033806d00de12440fe85f10a9600d40154017800e166c0208009003e0a8400d802505261c84a7c8165002e07f41268099198230841e84025800e00241458124802705940614009800e000c01e8007011e0064001875f0b1e01040098721001200c43bb80571152212c01283a52cca1c343aa856f0a8a06540248490804b023c2ce85910145007e05080368027001c013812303da0444089857d011e02a400e80bb0d3a12ac244823d003e0262004c0030aa24c6c1d240038022000c00d81390525000e01280a10272001c01286570066006c014803b0006517c1d992cb10c2223400480430c26065400980490721010e2d9801528be07f400c8bb880130054064805f013d000e003803b004a028432b803300ba006c1ff800300120ecc965885d00b220d416d83de8013028400185ef0012164400a8c9900e500ee01280b7000e00a400d945f0766100400a87f68053001c019803b017600a201dc0250036063418d80430be2001c0fe80d1003602842c3824d025a00ec1c881950f2e00aa021c12d002d) (q (ReplayFast.packedGroup 3 0x3403540018006003c1458019001200140178001001622f2007c007001201040188011004e093425d40098006001c0208031095a00240258045001e184c03d8167011d003e0018007003201040188009007e191c025801d017612ac04e80bd03fa01142568011012200e40338705018249ec03f400da5f603da004c007008200c42f285ed017a07f400c80388007001c0208009003e0a8401380030036005c05d800d052612441de859d0e4201b401684f5016207f41a283af001e08bc116817901f2008419581ee801f001c006801700360a4c05d8009003e0a84248806d005a07f405887210b3a0104013809900f1) (ReplayFast.packedGroup 0 0x3804100620044007828b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40077 : (runProg 6 (evenMask 217) (s40077,get4 s40077 0) p40077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h30 h62 h64 h70 h76 h78 h87 h90 h102 h112 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,Z7843,(R u1 Z3 1)⟩,⟨Z1035,Z5258,Z1035,Z1035⟩,⟨Z1742,(R Z6236 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2602 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3817,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u87 Z1196 87),(R Z5385 u112 112),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z1967 u6 6),(R Z6586 u30 30),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2811 u23 23),(R (R Z7397 u16 16) u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u12 Z589 12),Z4300,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1390,Z5657,Z1390,Z1390⟩,⟨Z2201,(R Z6851 u30 30),Z2201,Z2201⟩,⟨(R u113 Z2937 113),Z7568,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z921,Z4596,Z921,Z921⟩,⟨Z1584,(R Z5769 u112 112),Z1584,Z1584⟩,⟨(R u109 Z2328 109),(R Z7193 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3234 u64 64),(R Z7701 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R Z5280 u112 112),Z1077,Z1077⟩,⟨(R u107 Z1827 107),(R Z6278 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2654 u60 60),(R Z7340 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u8 Z307 8),Z3874,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u87 Z1228 87),Z5443,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2038,(R Z6739 u30 30),Z2038,Z2038⟩,⟨Z2840,Z7429,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z698 78),Z4366,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u26 Z1414 26),(R Z5681 u102 102),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2225 43),(R Z6883 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7603 u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u87 Z969 87),(R Z4648 u102 102),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1611,Z5801,Z1611,Z1611⟩,⟨(R Z2456 u64 64),(R Z7239 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3299,Z7754,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3684,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1131 70),Z5317,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1870,Z6332,Z1870,Z1870⟩,⟨(R u49 Z2700 49),(R Z7356 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4190,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1296,Z5463,Z1296,Z1296⟩,⟨(R u8 Z2059 8),(R Z6775 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2869,(R Z7454 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z720 78),Z4499,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1477,(R Z5712 u112 112),Z1477,Z1477⟩,⟨Z2242,Z7112,Z2242,Z2242⟩,⟨(R u124 Z3091 124),(R Z7652 u30 30),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z998,(R Z4706 u112 112),Z998,Z998⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5838 u112 112),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),Z7276,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3397,(R Z7778 u30 30),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1180 87),Z5364,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1888,Z6474,Z1888,Z1888⟩,⟨(R u62 Z2754 62),(R (R Z7376 u16 16) u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z512,Z4250,Z512,Z512⟩,⟨(R u26 Z1327 26),(R (R Z5483 u102 102) u112 112),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R (R Z2100 u72 72) u112 112),Z6812,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2885,Z7507,Z2885,Z2885⟩⟩,⟨⟨Z776,Z4550,Z776,Z776⟩,⟨Z1515,Z5742,Z1515,Z1515⟩,⟨(R u45 Z2311 45),(R Z7176 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3117 45),Z7675,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1019,Z5212,Z1019,Z1019⟩,⟨Z1668,(R Z5994 u30 30),Z1668,Z1668⟩,⟨(R u49 Z2531 49),(R Z7304 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3496,(R Z7807 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,(R Z7850 u64 64),(R u1 Z14 1)⟩,⟨Z1039,(R Z5263 u112 112),Z1039,Z1039⟩,⟨Z1772,(R Z6244 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2613 113),(R Z7328 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3826,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1200 87),(R Z5391 u102 102),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2006,(R (R Z6598 u30 30) u64 64),Z2006,Z2006⟩,⟨Z2816,Z7405,Z2816,Z2816⟩⟩,⟨⟨(R u45 Z631 45),Z4326,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1394,Z5663,Z1394,Z1394⟩,⟨Z2205,(R (R Z6855 u30 30) u64 64),Z2205,Z2205⟩,⟨(R u26 Z2956 26),(R Z7577 u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4603 u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1599,Z5775,Z1599,Z1599⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7206 u30 30),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3238,(R Z7722 u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z5287 u102 102) u112 112),Z1095,Z1095⟩,⟨Z1837,Z6296,Z1837,Z1837⟩,⟨(R u124 Z2663 124),(R (R Z7344 u16 16) u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u87 Z342 87),Z3878,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1234 87),Z5447,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2047,Z6758,Z2047,Z2047⟩,⟨Z2846,(R Z7435 u30 30),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z703 78),Z4474,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u12 Z1419 12),(R Z5688 u112 112),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2229 107),(R Z7055 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R Z7629 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u87 Z981 87),Z4672,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1615 87),(R Z5807 u112 112),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7248 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3318,Z7763,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u70 Z1135 70),Z5321,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1876,Z6354,Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4210,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1304 u90 90),Z5467,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2063,Z6781,Z2063,Z2063⟩,⟨Z2873,(R Z7458 u30 30),Z2873,Z2873⟩⟩,⟨⟨(R Z747 u16 16),Z4514,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1489 u30 30),Z5719,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2247 43),(R Z7141 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3096 124),(R Z7656 u30 30),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z1002,Z5193,Z1002,Z1002⟩,⟨Z1656,(R Z5853 u112 112),Z1656,Z1656⟩,⟨(R u113 Z2518 113),(R Z7292 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,(R Z7783 u30 30),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3765,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u87 Z1184 87),Z5369,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 Z1898 45),(R Z6490 u64 64),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7383 u16 16),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4266,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1361,(R Z5489 u112 112),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6824,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2889,Z7525,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4558 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1547,(R Z5753 u102 102),Z1547,Z1547⟩,⟨(R u109 Z2315 109),(R Z7180 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3147 109),(R Z7681 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1023,Z5216,Z1023,Z1023⟩,⟨Z1672,(R Z6170 u16 16),Z1672,Z1672⟩,⟨(R u113 Z2551 113),(R Z7308 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,Z7812,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1063 u23 23),(R Z5269 u102 102),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1780 u102 102),(R Z6252 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2626,(R Z7332 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1215 8),(R Z5398 u112 112),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2021,Z6630,Z2021,Z2021⟩,⟨Z2821,Z7413,Z2821,Z2821⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4336,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1400,(R Z5667 u112 112),Z1400,Z1400⟩,⟨(R u43 Z2214 43),Z6863,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2986 124),Z7593,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z936,(R Z4624 u102 102),Z936,Z936⟩,⟨(R u87 Z1603 87),Z5785,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7226 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3250,(R Z7733 u30 30),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3660,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z5298 u112 112),Z1108,Z1108⟩,⟨Z1856,Z6308,Z1856,Z1856⟩,⟨(R u124 Z2671 124),(R Z7348 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z348 u72 72),Z3882,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1242,Z5453,Z1242,Z1242⟩,⟨Z2051,(R Z6767 u16 16),Z2051,Z2051⟩,⟨Z2853,(R Z7444 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z710 78),Z4488,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z5697,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u107 Z2234 107),(R Z7060 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3079 124),Z7639,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z990,(R Z4676 u112 112),Z990,Z990⟩,⟨Z1621,(R (R Z5818 u102 102) u112 112),Z1621,Z1621⟩,⟨(R u113 Z2506 113),(R Z7256 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3322,(R Z7769 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u70 Z1140 70),Z5352,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1880,Z6384,Z1880,Z1880⟩,⟨(R u113 Z2725 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z459,Z4220,Z459,Z459⟩,⟨(R u26 Z1310 26),(R Z5473 u102 102),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u8 Z2067 8),Z6788,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2877,(R Z7482 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z755,Z4528,Z755,Z755⟩,⟨Z1497,(R Z5726 u102 102),Z1497,Z1497⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7159,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3100 124),Z7661,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z1006,Z5199,Z1006,Z1006⟩,⟨Z1660,(R Z5965 u16 16),Z1660,Z1660⟩,⟨Z2522,(R Z7296 u16 16),Z2522,Z2522⟩,⟨Z3462,(R Z7787 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3793,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1188 87),Z5375,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z1939 u102 102),Z6546,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7387 u16 16) u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4276,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1381,Z5495,Z1381,Z1381⟩,⟨Z2155,(R Z6838 u64 64),Z2155,Z2155⟩,⟨Z2893,(R Z7533 u30 30),Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4566,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5757,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2320 109),(R Z7184 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7686 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z1027,Z5247,Z1027,Z1027⟩,⟨Z1676,Z6196,Z1676,Z1676⟩,⟨(R u113 Z2555 113),(R Z7312 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3521,Z7819,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1070 87),Z5273,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u43 Z1789 43),(R Z6264 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2650 u60 60),(R Z7336 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3861,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1219,Z5407,Z1219,Z1219⟩,⟨Z2029,(R Z6672 u64 64),Z2029,Z2029⟩,⟨(R u87 Z2831 87),Z7423,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 Z659 109),Z4348,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1410,Z5674,Z1410,Z1410⟩,⟨(R u43 Z2221 43),Z6872,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3016 43),(R Z7599 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z960,(R Z4628 u102 102),Z960,Z960⟩,⟨(R u87 Z1607 87),(R Z5795 u102 102),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7234,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3262,(R Z7738 u30 30),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u70 Z1127 70),(R Z5306 u112 112),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1864,(R Z6316 u30 30),Z1864,Z1864⟩,⟨Z2677,(R (R Z7352 u16 16) u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z372 8),Z3886,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1258 26),Z5457,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2055,(R Z6771 u16 16),Z2055,Z2055⟩,⟨(R Z2865 u64 64),Z7449,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4495 u112 112),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u124 Z1448 124),Z5708,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2238 107),(R (R Z7067 u16 16) u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3085 124),Z7646,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z994,(R Z4693 u112 112),Z994,Z994⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5827 u102 102),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7261 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3339,(R Z7774 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1176 87),(R Z5358 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1884,Z6456,Z1884,Z1884⟩,⟨(R u62 Z2742 62),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R Z4234 u112 112),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u26 Z1317 26),Z5477,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R (R Z2096 u102 102) u112 112),Z6800,(R (R Z2096 u102 102) u112 112),(R (R Z2096 u102 102) u112 112)⟩,⟨Z2881,(R Z7492 u30 30),Z2881,Z2881⟩⟩,⟨⟨Z772,(R Z4535 u112 112),Z772,Z772⟩,⟨Z1503,(R Z5733 u112 112),Z1503,Z1503⟩,⟨(R u45 Z2301 45),(R Z7171 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3104 124),(R Z7666 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z1010,Z5204,Z1010,Z1010⟩,⟨Z1664,Z5976,Z1664,Z1664⟩,⟨(R u49 Z2526 49),(R Z7300 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3467,(R Z7792 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3800,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u87 Z1192 87),Z5381,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1960,(R Z6574 u30 30),Z1960,Z1960⟩,⟨Z2801,(R (R Z7391 u16 16) u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u12 Z581 12),Z4288,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1386,Z5505,Z1386,Z1386⟩,⟨Z2178,(R Z6847 u64 64),Z2178,Z2178⟩,⟨(R u113 Z2924 113),(R (R Z7538 u30 30) u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z883,Z4574,Z883,Z883⟩,⟨Z1576,(R (R Z5763 u102 102) u112 112),Z1576,Z1576⟩,⟨(R u109 Z2324 109),Z7189,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z7693,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨Z1031,Z5252,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6232 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2574,(R (R Z7319 u16 16) u64 64),Z2574,Z2574⟩,⟨Z3545,(R Z7836 u64 64),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R Z7845 u64 64),(R u1 Z4 1)⟩,⟨Z1036,Z5259,Z1036,Z1036⟩,⟨Z1754,(R Z6238 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2603 113),(R Z7325 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3818,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u87 Z1197 87),Z5386,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z1968 u6 6),(R Z6588 u30 30),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R Z2812 u23 23),Z7399,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4312,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1391,(R Z5658 u112 112),Z1391,Z1391⟩,⟨Z2202,(R Z6852 u30 30),Z2202,Z2202⟩,⟨Z2942,(R Z7569 u30 30),Z2942,Z2942⟩⟩,⟨⟨Z922,Z4600,Z922,Z922⟩,⟨Z1585,Z5770,Z1585,Z1585⟩,⟨Z2329,Z7198,Z2329,Z2329⟩,⟨(R Z3235 u64 64),(R Z7703 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1082 87),Z5281,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1828 107),(R Z6280 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2659 124),(R Z7341 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z309 8),Z3875,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u87 Z1229 87),Z5444,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2043,Z6740,Z2043,Z2043⟩,⟨Z2841,Z7432,Z2841,Z2841⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4368,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u26 Z1415 26),(R (R Z5682 u102 102) u112 112),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2226 107),(R Z7037 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7604 u30 30) u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z970,Z4652,Z970,Z970⟩,⟨(R u87 Z1612 87),(R Z5802 u112 112),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R Z2457 u16 16),Z7244,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u124 Z3308 124),Z7755,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3688,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1132,Z5318,Z1132,Z1132⟩,⟨Z1873,Z6342,Z1873,Z1873⟩,⟨(R u113 Z2708 113),(R Z7357 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4192,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1299,Z5464,Z1299,Z1299⟩,⟨Z2060,(R Z6777 u16 16),Z2060,Z2060⟩,⟨Z2870,(R Z7455 u30 30),Z2870,Z2870⟩⟩,⟨⟨Z724,Z4500,Z724,Z724⟩,⟨Z1480,Z5713,Z1480,Z1480⟩,⟨(R u43 Z2243 43),(R Z7128 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3093 124),(R Z7653 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z999,(R Z4708 u112 112),Z999,Z999⟩,⟨Z1652,Z5839,Z1652,Z1652⟩,⟨(R u113 Z2515 113),(R Z7286 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3399,(R Z7779 u30 30),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1181 87),(R Z5365 u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1889,Z6476,Z1889,Z1889⟩,⟨Z2757,(R Z7379 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4252,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R (R u26 Z1328 26) u30 30),(R Z5484 u102 102),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),Z6819,(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,⟨Z2886,(R Z7511 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u78 Z806 78),Z4552,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1516,(R Z5743 u112 112),Z1516,Z1516⟩,⟨(R u45 Z2312 45),(R Z7177 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3121 45),(R Z7677 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1020,Z5213,Z1020,Z1020⟩,⟨Z1669,(R Z5996 u30 30),Z1669,Z1669⟩,⟨(R u49 Z2532 49),(R Z7305 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,Z7808,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R Z7851 u64 64),(R u1 Z18 1)⟩,⟨Z1040,Z5264,Z1040,Z1040⟩,⟨Z1773,(R Z6246 u16 16),Z1773,Z1773⟩,⟨(R u113 Z2614 113),(R Z7329 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3827,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1201,(R (R Z5392 u102 102) u112 112),Z1201,Z1201⟩,⟨Z2017,(R (R Z6599 u30 30) u64 64),Z2017,Z2017⟩,⟨(R u87 Z2817 87),Z7406,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u45 Z633 45),Z4328,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1395,(R Z5664 u102 102),Z1395,Z1395⟩,⟨Z2206,Z6857,Z2206,Z2206⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7579 u30 30),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z932,(R Z4604 u112 112),Z932,Z932⟩,⟨(R u87 Z1600 87),Z5778,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2334 45),Z7215,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3239,Z7728,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1096,(R Z5288 u102 102),Z1096,Z1096⟩,⟨Z1849,Z6302,Z1849,Z1849⟩,⟨(R u124 Z2665 124),(R Z7345 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u87 Z343 87),Z3879,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1236 87),Z5448,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2048,(R Z6764 u16 16),Z2048,Z2048⟩,⟨Z2847,Z7440,Z2847,Z2847⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4476,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u12 Z1421 12),Z5689,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2230 107),(R Z7056 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),(R Z7632 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z982,(R Z4673 u112 112),Z982,Z982⟩,⟨(R u87 Z1616 87),(R Z5810 u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2490 49),Z7249,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,Z7764,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3713,Z88,Z88⟩,⟨Z1136,(R Z5322 u112 112),Z1136,Z1136⟩,⟨Z1877,Z6356,Z1877,Z1877⟩,⟨(R u113 Z2718 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4212,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1305 u90 90),(R Z5468 u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2064 8),Z6783,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2874,(R Z7459 u30 30),Z2874,Z2874⟩⟩,⟨⟨(R Z748 u16 16),Z4516,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1493,(R Z5720 u112 112),Z1493,Z1493⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7144 u30 30) u64 64),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u124 Z3097 124),(R Z7657 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z1003,Z5196,Z1003,Z1003⟩,⟨Z1657,(R Z5856 u112 112),Z1657,Z1657⟩,⟨(R u113 Z2519 113),(R Z7293 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3437,(R Z7784 u30 30),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3767,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u87 Z1185 87),Z5372,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 Z1899 45),(R Z6492 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2782 u126 126),(R Z7384 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4270,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1362,Z5490,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6828 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2890,Z7526,Z2890,Z2890⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4560 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u78 Z1548 78),Z5754,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2316 109),(R Z7181 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3150 109),Z7682,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1024,(R Z5217 u112 112),Z1024,Z1024⟩,⟨Z1673,(R Z6172 u16 16),Z1673,Z1673⟩,⟨(R u113 Z2552 113),(R Z7309 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3510,(R Z7814 u64 64),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1064 u23 23),Z5270,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1781,(R Z6256 u16 16),Z1781,Z1781⟩,⟨Z2628,(R Z7333 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z3832,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1216,Z5399,Z1216,Z1216⟩,⟨Z2023,Z6658,Z2023,Z2023⟩,⟨(R u87 Z2822 87),(R Z7414 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4340 u102 102),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1407,Z5668,Z1407,Z1407⟩,⟨(R u43 Z2216 43),Z6869,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7596 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4625 u102 102),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1604,(R Z5790 u102 102),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7227,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3258,(R Z7735 u30 30),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1119 u6 6) u30 30),Z5299,(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,⟨Z1859,Z6310,Z1859,Z1859⟩,⟨(R u124 Z2672 124),(R Z7349 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u8 Z359 8),Z3883,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1253 u72 72),Z5454,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2052,(R Z6768 u16 16),Z2052,Z2052⟩,⟨Z2856,Z7445,Z2856,Z2856⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z4492,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨(R u12 Z1430 12),(R Z5698 u112 112),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2235 107),(R Z7062 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3080 124),Z7641,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z991,Z4680,Z991,Z991⟩,⟨Z1625,(R Z5819 u102 102),Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R Z7257 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R Z7770 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u70 Z1141 70),Z5353,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1881,(R Z6414 u30 30),Z1881,Z1881⟩,⟨(R u113 Z2726 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4224 u102 102),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u26 Z1311 26),Z5474,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u8 Z2068 8),(R Z6792 u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2878,Z7484,Z2878,Z2878⟩⟩,⟨⟨Z756,Z4532,Z756,Z756⟩,⟨Z1499,(R (R Z5727 u102 102) u112 112),Z1499,Z1499⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7160,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3101 124),Z7662,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z1007,(R Z5200 u102 102),Z1007,Z1007⟩,⟨Z1661,(R Z5968 u16 16),Z1661,Z1661⟩,⟨(R u49 Z2523 49),(R Z7297 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,(R Z7788 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3794,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1189 87),Z5376,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1944,Z6552,Z1944,Z1944⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7388 u16 16),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z559 u76 76),Z4280,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1382,Z5498,Z1382,Z1382⟩,⟨Z2175,(R Z6839 u30 30),Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R Z7534 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1572,Z5760,Z1572,Z1572⟩,⟨(R u109 Z2321 109),(R Z7185 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R Z7687 u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨Z1028,Z5248,Z1028,Z1028⟩,⟨Z1677,(R Z6198 u30 30),Z1677,Z1677⟩,⟨(R u113 Z2556 113),(R Z7315 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3524,Z7828,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1071 87),Z5276,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u107 Z1815 107),(R Z6270 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2651,(R Z7337 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z3866,(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R u8 Z1220 8),(R Z5408 u112 112),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2032,(R Z6700 u64 64),Z2032,Z2032⟩,⟨(R u87 Z2832 87),Z7424,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4350 u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1411,(R Z5675 u112 112),Z1411,Z1411⟩,⟨(R u43 Z2222 43),(R Z6873 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3018 43),(R Z7600 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z4630 u102 102) u112 112),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1608,Z5796,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7236,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3263,(R Z7739 u30 30),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,Z5309,Z1128,Z1128⟩,⟨Z1866,Z6326,Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R (R Z7353 u16 16) u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z3906,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R u26 Z1261 26),Z5458,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u8 Z2056 8),(R Z6772 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2866 u64 64),Z7451,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4496 u112 112),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u124 Z1457 124),(R Z5709 u102 102),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2239 107),(R Z7073 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3087 124),Z7647,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z995,(R Z4694 u112 112),Z995,Z995⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5828 u102 102) u112 112),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7263 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3392,(R (R Z7775 u30 30) u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1177 87),Z5359,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1885,(R Z6458 u30 30),Z1885,Z1885⟩,⟨(R u62 Z2748 62),(R Z7371 u16 16),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4236 u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1321 26),Z5480,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),Z6801,(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨Z2882,Z7502,Z2882,Z2882⟩⟩,⟨⟨Z773,(R Z4536 u112 112),Z773,Z773⟩,⟨Z1510,Z5734,Z1510,Z1510⟩,⟨(R u45 Z2306 45),(R Z7173 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3105,Z7669,Z3105,Z3105⟩⟩,⟨⟨Z1016,Z5207,Z1016,Z1016⟩,⟨Z1665,Z5982,Z1665,Z1665⟩,⟨(R u49 Z2527 49),(R Z7301 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3488,(R (R Z7793 u30 30) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3810,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u87 Z1193 87),(R Z5382 u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1964,(R Z6578 u30 30),Z1964,Z1964⟩,⟨Z2804,(R Z7392 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4292,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1387,Z5653,Z1387,Z1387⟩,⟨Z2195,(R Z6848 u30 30),Z2195,Z2195⟩,⟨(R u113 Z2928 113),(R Z7556 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u26 Z894 26),Z4576,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1578,(R Z5764 u102 102),Z1578,Z1578⟩,⟨(R u109 Z2325 109),Z7190,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z7695,Z3211,Z3211⟩⟩,⟨⟨Z1032,(R Z5253 u112 112),Z1032,Z1032⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6233 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7320 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3547,Z7837,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R Z7847 u64 64),(R u1 Z8 1)⟩,⟨Z1037,(R Z5260 u102 102),Z1037,Z1037⟩,⟨Z1755,(R Z6240 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2604 113),(R Z7326 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3821,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1198 87),Z5389,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z1969 u6 6),(R Z6594 u30 30),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2813 u23 23),Z7401,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4322,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1392,Z5659,Z1392,Z1392⟩,⟨Z2203,(R Z6853 u30 30),Z2203,Z2203⟩,⟨Z2946,Z7573,Z2946,Z2946⟩⟩,⟨⟨Z925,(R Z4601 u112 112),Z925,Z925⟩,⟨Z1588,Z5773,Z1588,Z1588⟩,⟨(R u45 Z2330 45),Z7200,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3236 u64 64),(R (R Z7704 u30 30) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1083 87),Z5284,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1830 107),(R (R Z6290 u16 16) u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2661,(R (R Z7342 u16 16) u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u87 Z340 87),Z3876,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1231 87),Z5445,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2044,Z6742,Z2044,Z2044⟩,⟨Z2843,(R Z7433 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z700 78),Z4470,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u26 (R u12 Z1416 12) 26),(R Z5683 u102 102),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u107 Z2227 107),(R Z7053 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7622 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4656 u112 112),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1613 87),Z5803,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7246,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3314 u112 112) u126 126),(R Z7758 u64 64),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u70 Z1133 70),(R Z5319 u102 102),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1874,Z6344,Z1874,Z1874⟩,⟨(R u113 Z2712 113),(R Z7358 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z406,Z4206,Z406,Z406⟩,⟨(R Z1301 u90 90),(R Z5465 u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2061,(R (R Z6778 u16 16) u64 64),Z2061,Z2061⟩,⟨Z2871,(R Z7456 u30 30),Z2871,Z2871⟩⟩,⟨⟨Z738,Z4510,Z738,Z738⟩,⟨(R Z1487 u30 30),Z5716,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2244 43),(R Z7139 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3094 124),(R Z7654 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z1000,Z4718,Z1000,Z1000⟩,⟨Z1653,(R Z5843 u112 112),Z1653,Z1653⟩,⟨(R u113 Z2516 113),Z7288,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3432,(R (R Z7781 u30 30) u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨(R u87 Z1182 87),Z5367,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1890,Z6480,Z1890,Z1890⟩,⟨Z2764,(R Z7381 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4254,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5487 u102 102),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2102,(R Z6820 u30 30),Z2102,Z2102⟩,⟨Z2887,Z7512,Z2887,Z2887⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u112 112),Z4554,(R (R (R Z828 u72 72) u76 76) u112 112),(R (R (R Z828 u72 72) u76 76) u112 112)⟩,⟨Z1517,(R Z5746 u112 112),Z1517,Z1517⟩,⟨(R u109 Z2313 109),(R Z7178 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3143 109),Z7678,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1021,(R Z5214 u102 102),Z1021,Z1021⟩,⟨Z1670,Z6010,Z1670,Z1670⟩,⟨(R u113 Z2549 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3500,Z7809,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1041,Z5267,Z1041,Z1041⟩,⟨(R Z1778 u102 102),(R Z6248 u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2616 113),(R Z7330 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3829,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1212,(R Z5393 u102 102),Z1212,Z1212⟩,⟨Z2018,(R (R Z6600 u30 30) u64 64),Z2018,Z2018⟩,⟨Z2818,(R Z7410 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u45 Z634 45),Z4330,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1397,Z5665,Z1397,Z1397⟩,⟨(R u43 Z2212 43),Z6861,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7584,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R Z933 u90 90),Z4608,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1601,(R Z5779 u112 112),Z1601,Z1601⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7218 u30 30),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3244,(R Z7729 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1099,(R Z5291 u102 102),Z1099,Z1099⟩,⟨Z1850,Z6304,Z1850,Z1850⟩,⟨(R u124 Z2668 124),(R Z7346 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u87 Z345 87),Z3880,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1238,(R Z5449 u112 112),Z1238,Z1238⟩,⟨Z2049,(R Z6765 u16 16),Z2049,Z2049⟩,⟨Z2850,Z7442,Z2850,Z2850⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4480,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u26 Z1424 26),(R Z5693 u112 112),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2232 107),(R Z7057 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),Z7633,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z986,(R Z4674 u112 112),Z986,Z986⟩,⟨Z1617,Z5813,Z1617,Z1617⟩,⟨(R u49 Z2495 49),Z7253,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3320,(R Z7765 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u70 Z1137 70),Z5323,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1878,(R Z6366 u30 30),Z1878,Z1878⟩,⟨(R u113 Z2719 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4214,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1306,Z5469,Z1306,Z1306⟩,⟨(R u8 Z2065 8),(R Z6784 u30 30),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2875,(R (R Z7460 u30 30) u64 64),Z2875,Z2875⟩⟩,⟨⟨(R Z749 u16 16),Z4520,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1494,Z5721,Z1494,Z1494⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7149,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u124 Z3098 124),(R Z7658 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z1004,Z5197,Z1004,Z1004⟩,⟨Z1658,Z5859,Z1658,Z1658⟩,⟨(R u113 Z2520 113),(R Z7294 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3439,(R Z7785 u30 30),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3773,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u87 Z1186 87),Z5373,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1930 109),(R Z6532 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2783 u102 102),(R Z7385 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u107 Z556 107),Z4272,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1365,Z5493,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6830 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2891,(R Z7530 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4561,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u78 Z1553 78),Z5755,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2317 109),(R Z7182 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3151 109),Z7683,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1025,Z5218,Z1025,Z1025⟩,⟨Z1674,Z6174,Z1674,Z1674⟩,⟨(R u113 Z2553 113),(R Z7310 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3517,(R Z7816 u64 64),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1065 u23 23),Z5271,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1782 u102 102),(R (R Z6258 u16 16) u30 30),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2647,(R (R Z7334 u16 16) u30 30),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3837,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1217 8),(R Z5403 u112 112),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2025,Z6662,Z2025,Z2025⟩,⟨(R u87 Z2823 87),Z7421,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4344,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1408,Z5671,Z1408,Z1408⟩,⟨(R u43 Z2217 43),Z6870,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2999,(R Z7597 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R Z958 u23 23),(R Z4626 u102 102),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1605,(R (R Z5791 u102 102) u112 112),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7228,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3260,(R Z7736 u30 30),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u70 Z1124 70),Z5302,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1862,Z6312,Z1862,Z1862⟩,⟨Z2673,(R Z7350 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u8 Z360 8),Z3884,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1254,Z5455,Z1254,Z1254⟩,⟨(R u8 Z2053 8),(R Z6769 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2859,Z7447,Z2859,Z2859⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z4493 u112 112),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1444,(R Z5701 u112 112),Z1444,Z1444⟩,⟨(R u107 Z2236 107),(R Z7064 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3082 124),(R Z7642 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z992,Z4690,Z992,Z992⟩,⟨Z1630,(R (R Z5823 u102 102) u112 112),Z1630,Z1630⟩,⟨(R u113 Z2508 113),(R Z7259 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,(R Z7771 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1143,(R Z5355 u102 102),Z1143,Z1143⟩,⟨Z1882,(R Z6416 u30 30),Z1882,Z1882⟩,⟨Z2731,(R (R Z7367 u16 16) u30 30),Z2731,Z2731⟩⟩,⟨⟨(R u26 Z469 26),Z4228,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1315 26),Z5475,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2069 8),Z6794,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2879,(R Z7485 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z758,(R Z4533 u112 112),Z758,Z758⟩,⟨Z1500,(R Z5728 u102 102),Z1500,Z1500⟩,⟨(R u45 Z2299 45),(R Z7162 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3102 124),Z7663,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z1008,Z5202,Z1008,Z1008⟩,⟨Z1662,Z5970,Z1662,Z1662⟩,⟨(R u49 Z2524 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R (R Z7790 u30 30) u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z177,Z3795,Z177,Z177⟩,⟨(R u87 Z1190 87),(R Z5377 u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1949,Z6564,Z1949,Z1949⟩,⟨Z2787,(R Z7389 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z573 12),(R Z4282 u102 102),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1383,(R Z5499 u112 112),Z1383,Z1383⟩,⟨Z2176,Z6842,Z2176,Z2176⟩,⟨Z2916,(R Z7535 u30 30),Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4570 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1573,(R Z5761 u102 102),Z1573,Z1573⟩,⟨(R u109 Z2322 109),(R Z7186 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z7688 u30 30),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨Z1029,Z5249,Z1029,Z1029⟩,⟨Z1678,(R Z6200 u30 30),Z1678,Z1678⟩,⟨(R u113 Z2557 113),(R Z7316 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3525,Z7833,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1072 87),Z5278,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1818 107),(R Z6272 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2652 u60 60),(R Z7338 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R u8 Z1221 8),(R Z5411 u112 112),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2034,(R Z6708 u64 64),Z2034,Z2034⟩,⟨(R u87 Z2833 87),(R Z7425 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4352 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1412,Z5679,Z1412,Z1412⟩,⟨(R u43 Z2223 43),(R Z6877 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3019 43),(R Z7601 u30 30),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z4632 u102 102) u112 112),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1609 87),(R Z5797 u112 112),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7237 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u124 Z3295 124),(R (R Z7740 u30 30) u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u70 Z1129 70),Z5315,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1867,Z6328,Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R Z7354 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z3926,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1292,(R Z5459 u112 112),Z1292,Z1292⟩,⟨Z2057,(R Z6773 u16 16),Z2057,Z2057⟩,⟨Z2867,(R Z7452 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z716 78),Z4497,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5710,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2240 107),(R Z7098 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3089 124),Z7648,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z996,(R Z4695 u112 112),Z996,Z996⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5831 u102 102) u112 112),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7264 u30 30) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3393,(R Z7776 u30 30),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1178 87),Z5362,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1886,(R Z6460 u30 30),Z1886,Z1886⟩,⟨(R u62 Z2749 62),(R Z7372 u16 16),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u78 Z503 78),Z4238,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1322 26),(R Z5481 u102 102),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z6805 u64 64),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2883,(R Z7503 u30 30),Z2883,Z2883⟩⟩,⟨⟨Z774,Z4538,Z774,Z774⟩,⟨Z1513,(R Z5738 u112 112),Z1513,Z1513⟩,⟨(R u45 Z2309 45),(R Z7174 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7673,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z1017,Z5210,Z1017,Z1017⟩,⟨Z1666,Z5984,Z1666,Z1666⟩,⟨(R u49 Z2528 49),(R Z7302 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,(R (R Z7795 u30 30) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3811,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1194 87),Z5383,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z1965 u6 6),(R Z6580 u30 30),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2809 u23 23),(R Z7393 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4294 u112 112),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1388,Z5654,Z1388,Z1388⟩,⟨Z2196,(R Z6849 u30 30),Z2196,Z2196⟩,⟨(R u113 Z2930 113),(R Z7560 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u26 Z901 26),Z4586,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1579,(R Z5767 u102 102),Z1579,Z1579⟩,⟨(R u109 Z2326 109),Z7191,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3229,(R Z7696 u64 64),Z3229,Z3229⟩⟩,⟨⟨Z1033,Z5254,Z1033,Z1033⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6234 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7321 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3551,(R Z7839 u64 64),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R Z7848 u64 64),(R u1 Z11 1)⟩,⟨Z1038,Z5262,Z1038,Z1038⟩,⟨Z1771,(R Z6242 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2605 113),(R Z7327 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3825,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1199 87),(R Z5390 u102 102),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1996,(R (R Z6597 u30 30) u64 64),Z1996,Z1996⟩,⟨Z2815,(R Z7402 u30 30),Z2815,Z2815⟩⟩,⟨⟨Z618,Z4324,Z618,Z618⟩,⟨Z1393,Z5662,Z1393,Z1393⟩,⟨Z2204,(R Z6854 u30 30),Z2204,Z2204⟩,⟨(R u62 (R u26 Z2953 26) 62),Z7576,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4602 u112 112),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1591,(R Z5774 u112 112),Z1591,Z1591⟩,⟨(R u45 Z2331 45),(R Z7201 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R Z7711 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R Z5286 u102 102),Z1093,Z1093⟩,⟨Z1833,(R (R Z6292 u16 16) u64 64),Z1833,Z1833⟩,⟨(R u124 Z2662 124),(R Z7343 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z341,Z3877,Z341,Z341⟩,⟨(R u87 Z1232 87),(R Z5446 u102 102),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2046,(R Z6748 u16 16),Z2046,Z2046⟩,⟨Z2844,Z7434,Z2844,Z2844⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4472,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1418,(R Z5686 u102 102),Z1418,Z1418⟩,⟨(R u107 Z2228 107),(R Z7054 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),Z7628,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u87 Z980 87),Z4660,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1614,Z5806,Z1614,Z1614⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7247 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3317,Z7759,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,Z5320,Z1134,Z1134⟩,⟨Z1875,(R Z6348 u64 64),Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R Z7360 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4208,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1302 u90 90),Z5466,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2062 8),Z6779,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2872,(R Z7457 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R Z746 u16 16),Z4512,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1488 u30 30),Z5718,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7140 u30 30),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u124 Z3095 124),(R Z7655 u30 30),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z1001,Z4720,Z1001,Z1001⟩,⟨Z1655,(R Z5846 u112 112),Z1655,Z1655⟩,⟨(R u113 Z2517 113),(R Z7289 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3433,(R Z7782 u30 30),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨(R u87 Z1183 87),(R Z5368 u112 112),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 Z1892 45),Z6482,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2773,(R (R Z7382 u16 16) u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u43 Z531 43),Z4256,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1360,Z5488,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6823,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2888,(R Z7522 u30 30),Z2888,Z2888⟩⟩,⟨⟨Z830,Z4556,Z830,Z830⟩,⟨Z1518,Z5749,Z1518,Z1518⟩,⟨(R u109 Z2314 109),(R (R Z7179 u16 16) u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3145 109),Z7679,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1022,Z5215,Z1022,Z1022⟩,⟨Z1671,Z6012,Z1671,Z1671⟩,⟨(R u113 Z2550 113),(R Z7307 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3501,(R Z7811 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z5268,Z1042,Z1042⟩,⟨(R Z1779 u102 102),(R Z6250 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3830,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u8 Z1213 8),(R Z5396 u102 102),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2020,(R Z6628 u64 64),Z2020,Z2020⟩,⟨(R u87 Z2820 87),Z7412,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4332,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1399,Z5666,Z1399,Z1399⟩,⟨(R u43 Z2213 43),(R Z6862 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2975 124),(R Z7588 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z934 u90 90),Z4620,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1602,(R Z5782 u112 112),Z1602,Z1602⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7223,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3246,(R Z7732 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1102,(R Z5293 u112 112),Z1102,Z1102⟩,⟨Z1853,Z6306,Z1853,Z1853⟩,⟨(R u124 Z2669 124),(R Z7347 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u87 Z346 87),Z3881,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1240,Z5450,Z1240,Z1240⟩,⟨Z2050,(R Z6766 u16 16),Z2050,Z2050⟩,⟨Z2852,(R Z7443 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z709 78),(R Z4484 u102 102),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u26 (R u12 Z1425 12) 26),Z5694,(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u107 Z2233 107),(R (R Z7059 u16 16) u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),(R Z7634 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z989,(R Z4675 u112 112),Z989,Z989⟩,⟨(R u87 Z1618 87),(R Z5817 u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2505 49),Z7255,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3321,(R Z7768 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u70 Z1138 70),Z5326,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1879,Z6378,Z1879,Z1879⟩,⟨(R u113 Z2720 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z4216,Z455,Z455⟩,⟨(R u26 Z1309 26),Z5472,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2066,Z6787,Z2066,Z2066⟩,⟨Z2876,(R Z7467 u64 64),Z2876,Z2876⟩⟩,⟨⟨Z750,(R Z4524 u102 102),Z750,Z750⟩,⟨Z1496,Z5724,Z1496,Z1496⟩,⟨(R u107 Z2270 107),(R Z7151 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3099 124),(R (R Z7659 u30 30) u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z1005,Z5198,Z1005,Z1005⟩,⟨Z1659,(R Z5865 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2521 113),(R Z7295 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,(R (R Z7786 u30 30) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3774,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u87 Z1187 87),(R Z5374 u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z1931 109),(R Z6536 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7386 u16 16),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4274,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1371,(R Z5494 u112 112),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6833,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2892,(R Z7532 u30 30),Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4564,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u78 Z1559 78),(R Z5756 u112 112),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2319 109),(R Z7183 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3153 u126 126),(R Z7684 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1026,Z5221,Z1026,Z1026⟩,⟨Z1675,Z6176,Z1675,Z1675⟩,⟨(R u113 Z2554 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3519,(R Z7817 u64 64),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1068 u23 23),(R Z5272 u112 112),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1784,(R (R Z6260 u16 16) u30 30),Z1784,Z1784⟩,⟨(R Z2649 u60 60),(R Z7335 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3854,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u8 Z1218 8),Z5404,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2026,(R Z6670 u64 64),Z2026,Z2026⟩,⟨(R u87 Z2828 87),(R Z7422 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 Z657 109),Z4346,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1409,Z5673,Z1409,Z1409⟩,⟨(R u43 Z2218 43),Z6871,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3011 43),(R Z7598 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4627 u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1606 87),(R Z5792 u102 102),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7229 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3261,(R Z7737 u30 30),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3674,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1126,(R Z5303 u112 112),Z1126,Z1126⟩,⟨Z1863,(R Z6314 u30 30),Z1863,Z1863⟩,⟨(R u124 Z2674 124),(R Z7351 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u8 Z363 8),Z3885,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1255 26),(R Z5456 u102 102),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2054,(R (R Z6770 u16 16) u30 30),Z2054,Z2054⟩,⟨(R Z2864 u64 64),Z7448,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4494 u112 112),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u124 Z1446 124),Z5704,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2237 107),(R Z7065 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3083 124),(R Z7643 u30 30),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z993,Z4692,Z993,Z993⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5824 u102 102),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2509 113),(R Z7260 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R Z7772 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1175 87),Z5357,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1883,Z6454,Z1883,Z1883⟩,⟨Z2734,(R (R Z7368 u16 16) u30 30),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z474 12),Z4232,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u26 Z1316 26),(R Z5476 u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2081,(R Z6797 u30 30),Z2081,Z2081⟩,⟨Z2880,(R Z7488 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z767,(R Z4534 u112 112),Z767,Z767⟩,⟨Z1501,(R Z5731 u102 102),Z1501,Z1501⟩,⟨(R u45 Z2300 45),(R Z7166 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3103 124),Z7664,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z1009,(R Z5203 u112 112),Z1009,Z1009⟩,⟨Z1663,Z5972,Z1663,Z1663⟩,⟨(R u49 Z2525 49),(R Z7299 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3465,(R Z7791 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z183,Z3799,Z183,Z183⟩,⟨(R u87 Z1191 87),Z5378,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1955,(R Z6572 u30 30),Z1955,Z1955⟩,⟨Z2795,(R Z7390 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u12 Z579 12),(R Z4284 u102 102),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1384,(R Z5502 u112 112),Z1384,Z1384⟩,⟨Z2177,Z6843,Z2177,Z2177⟩,⟨(R u113 Z2921 113),(R Z7536 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4572 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1575,(R Z5762 u102 102),Z1575,Z1575⟩,⟨(R u109 Z2323 109),(R (R Z7187 u16 16) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),Z7689,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨Z1030,(R Z5250 u102 102),Z1030,Z1030⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6228,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7318 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3533,Z7834,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z5279,Z1076,Z1076⟩,⟨(R u107 Z1819 107),(R Z6276 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2653 u60 60),(R Z7339 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u8 Z304 8),Z3873,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R Z1223 u23 23),Z5414,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2035,(R Z6732 u16 16),Z2035,Z2035⟩,⟨Z2834,Z7428,Z2834,Z2834⟩⟩,⟨⟨(R u109 Z664 109),Z4356,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1413,(R Z5680 u102 102),Z1413,Z1413⟩,⟨(R u43 Z2224 43),(R Z6880 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7602 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u87 Z968 87),(R Z4636 u102 102),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1610,Z5798,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7238,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u124 Z3297 124),(R Z7747 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3683,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1130,Z5316,Z1130,Z1130⟩,⟨Z1869,Z6330,Z1869,Z1869⟩,⟨(R u49 Z2694 49),(R Z7355 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R Z3955 u112 112),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1293,Z5460,Z1293,Z1293⟩,⟨(R u8 Z2058 8),(R Z6774 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2868,(R Z7453 u30 30),Z2868,Z2868⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4498,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1466,Z5711,Z1466,Z1466⟩,⟨(R u107 Z2241 107),(R Z7109 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3090 124),(R Z7651 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z997,(R Z4696 u112 112),Z997,Z997⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5834 u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7271 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3395,(R Z7777 u30 30),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1179 87),Z5363,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1887,Z6466,Z1887,Z1887⟩,⟨Z2750,(R Z7375 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4240,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1323 26),(R Z5482 u102 102),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),(R Z6809 u30 30),(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,⟨Z2884,Z7506,Z2884,Z2884⟩⟩,⟨⟨Z775,Z4540,Z775,Z775⟩,⟨Z1514,Z5739,Z1514,Z1514⟩,⟨(R u45 Z2310 45),(R Z7175 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7674,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z1018,Z5211,Z1018,Z1018⟩,⟨Z1667,Z5992,Z1667,Z1667⟩,⟨(R u49 Z2529 49),(R Z7303 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,(R (R Z7796 u30 30) u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3816,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u87 Z1195 87),Z5384,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z1966 u6 6),(R Z6584 u30 30),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2810 u23 23),(R (R Z7394 u16 16) u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4296 u112 112),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1389,(R Z5655 u102 102),Z1389,Z1389⟩,⟨Z2197,(R Z6850 u30 30),Z2197,Z2197⟩,⟨(R u113 Z2934 113),Z7567,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z906,Z4588,Z906,Z906⟩,⟨Z1582,Z5768,Z1582,Z1582⟩,⟨(R u109 Z2327 109),Z7192,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3232 u64 64),(R Z7697 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1034,Z5257,Z1034,Z1034⟩,⟨Z1731,(R Z6235 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2588 49),(R Z7322 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3563,(R Z7841 u64 64),Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40077 ok40077)
