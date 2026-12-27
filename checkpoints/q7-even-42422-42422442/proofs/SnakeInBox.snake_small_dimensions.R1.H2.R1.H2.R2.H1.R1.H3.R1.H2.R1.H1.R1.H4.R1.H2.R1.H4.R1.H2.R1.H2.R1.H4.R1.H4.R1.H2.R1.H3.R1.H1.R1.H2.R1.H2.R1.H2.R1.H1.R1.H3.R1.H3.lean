import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s24162 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13691805772) (lf 57349) (lf 57349)) (node (lf 1062952877965025450) (lf 954863182198341686) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 121510062301381) (lf 15838576652) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856700463) (lf 129757942218856) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10403045515) (lf 1117004870861127756) (lf 10403045515) (lf 10403045515)) (node (lf 7852204053) (lf 116009482878988) (lf 7852204053) (lf 7852204053)) (node (lf 974919) (lf 127553281785876) (lf 974919) (lf 974919)) (lf 134706416615636)) (node (node (lf 1810581) (lf 136351656640566) (lf 1810581) (lf 1810581)) (node (lf 138001260109995) (lf 14966833214) (lf 138001260109995) (lf 138001260109995)) (node (lf 778271) (lf 8781496947082539794470) (lf 778271) (lf 778271)) (lf 3252619)) (node (node (lf 128104447402121) (lf 1116994970222805022) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111478853765) (lf 134149546344456) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 7010591508201761865778) (lf 66528037642313) (lf 66528037642313)) (lf 3391829))) (node (node (node (lf 1335443) (lf 116561319460894) (lf 1335443) (lf 1335443)) (node (lf 34637770743823) (lf 9371846811632964010042) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967751) (lf 6272631656766815633428) (lf 131405666967751) (lf 131405666967751)) (lf 62129856946281)) (node (node (lf 9961593105863866925062) (lf 1144050657881211000) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015777091735) (lf 950349691261059092) (lf 105015777091735) (lf 105015777091735)) (node (lf 1630359) (lf 9002776810074652622884) (lf 1630359) (lf 1630359)) (lf 2039929)) (node (node (lf 3020234789) (lf 16107044928) (lf 3020234789) (lf 3020234789)) (node (lf 12685107373) (lf 792708304429219848) (lf 12685107373) (lf 12685107373)) (node (lf 1990885) (lf 8707655929791062081578) (lf 1990885) (lf 1990885)) (lf 3293467)) (node (node (lf 32438747504683) (lf 1080976068271767582) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 1044925280483049484) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 8560226096787239862322) (lf 132506789388489) (lf 132506789388489)) (lf 3195235))) (node (node (node (lf 11074183301) (lf 954870335600754742) (lf 11074183301) (lf 11074183301)) (node (lf 91882494649641645491191848) (lf 954876376337989696) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62128917192783) (lf 8560054943508725055508) (lf 62128917192783) (lf 62128917192783)) (lf 132507192074417)) (node (node (lf 5704425477) (lf 11274813480) (lf 5704425477) (lf 5704425477)) (node (lf 66524816023607) (lf 950362886608748582) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007709) (lf 8707664933691781955620) (lf 1007709) (lf 1007709)) (lf 1121530463204868280)) (node (node (lf 819747502366670982) (lf 136353267253326) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 34638576082975) (lf 90169080578056) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258181) (lf 8707746001783609655338) (lf 7047258181) (lf 7047258181)) (lf 3195179)) (node (node (lf 26941055131685) (lf 1144006672785342504) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 1062942977795899404) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 107764488110136) (lf 7449960491) (lf 7449960491)) (lf 3482023))) (node (node (node (lf 1188972292462395396) (lf 112163272884288) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1089973376418857106) (lf 9150539933640156676168) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728659) (lf 8707664924895688933396) (lf 1728659) (lf 1728659)) (lf 16846315699)) (node (node (lf 1515657) (lf 12214255662) (lf 1515657) (lf 1515657)) (node (lf 94905178124558541550665770) (lf 14161428530) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1663131) (lf 114360215797796) (lf 1663131) (lf 1663131)) (lf 1711434935858593852)) (node (node (lf 26940786647049) (lf 4295344158) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806208975238779568176) (lf 8560090965708674318344) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 101166881374256) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 33538124849165) (lf 1116994970222805038) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 846777889042399244) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 134153036005436) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 16107462768) (lf 1106053) (lf 1106053)) (node (lf 34637904994347) (lf 7822320307239519846454) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854109071898132676) (lf 81373390077966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110620845065368920025317422) (lf 134156257230956) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624500363) (lf 1117005970372755534) (lf 13624500363) (lf 13624500363)) (node (lf 7852040213) (lf 122607358050316) (lf 7852040213) (lf 7852040213)) (node (lf 1777875) (lf 6272640672762163413028) (lf 1777875) (lf 1777875)) (lf 8121147447)) (node (node (lf 10551960982613777399830) (lf 112162668904506) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150619963546) (lf 15570985064) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600517712) (lf 114360350015526) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529)) (node (node (lf 101716168319113) (lf 116553870213150) (lf 101716168319113) (lf 101716168319113)) (node (lf 7822338331541218279556) (lf 792714901499052044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751488355205487820872) (lf 101167015591986) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359067))) (node (node (node (lf 872488965) (lf 136350381572126) (lf 872488965) (lf 872488965)) (node (lf 61027123585063) (lf 9372026955618059157562) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532717199) (lf 6936714443421567451156) (lf 131405532717199) (lf 131405532717199)) (lf 62129856913457)) (node (node (lf 13825597578) (lf 12482723870) (lf 13825597578) (lf 13825597578)) (node (lf 105015642841255) (lf 14161182740) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385289) (lf 6936768495413189017636) (lf 5973385289) (lf 5973385289)) (lf 13872496542763149099064)) (node (node (lf 774711505958748292) (lf 113263120072776) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356244527) (lf 1062924286097981448) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990887) (lf 8560090984400371990570) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 90068884532267570048622626) (lf 116554675683358) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729259970569) (lf 765703198936973324) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 8781713126461723738162) (lf 136905372803273) (lf 136905372803273)) (lf 3211625))) (node (node (node (lf 1006706695) (lf 900827140340645946) (lf 1006706695) (lf 1006706695)) (node (lf 11879678120) (lf 1144027563506122816) (lf 11879678120) (lf 11879678120)) (node (lf 62128917192777) (lf 6789194534027151147028) (lf 62128917192777) (lf 62128917192777)) (lf 132507057660081)) (node (node (lf 14295408773) (lf 139649252048936) (lf 14295408773) (lf 14295408773)) (node (lf 8120639529) (lf 11140849702) (lf 8120639529) (lf 8120639529)) (node (lf 1007643) (lf 6936804524210208047140) (lf 1007643) (lf 1007643)) (lf 1007723)) (node (node (lf 1035927981061849222) (lf 136353669906516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823216672799) (lf 8560036922513145774088) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693605) (lf 127554758180906) (lf 7315693605) (lf 7315693605)) (lf 3178801)) (node (node (lf 33538124898341) (lf 9150512896649229615148) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035209) (lf 828759092217905164) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 129754720993336) (lf 15906726059) (lf 15906726059)) (lf 3408249))) (node (node (node (lf 1188989886728839172) (lf 10939531328) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 7852204083) (lf 9150539935839179931724) (lf 7852204083) (lf 7852204083)) (node (lf 102762089264516544363790356) (lf 7010591491709087449108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528306159701)) (node (node (lf 3959676955) (lf 14227767342) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559979) (lf 12348710968) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321749) (lf 6494019617145101828134) (lf 6510321749) (lf 6510321749)) (lf 14093884496544365527102)) (node (node (lf 57727112224777) (lf 139646432821278) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187618913452080) (lf 101164197019656) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7449944167) (lf 104465416306736) (lf 7449944167) (lf 7449944167)) (lf 3506497)) (node (node (lf 103915728511147) (lf 136347495432238) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 1071960072789655564) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 130854635290686) (lf 132507057823917) (lf 132507057823917)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 92369915805726) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 1116992771199860790) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464516) (lf 96766553096206) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192058063)) (node (node (lf 1207006484530044938) (lf 1117009266760155220) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 34638441930791) (lf 134154579509260) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777815) (lf 6494019616045590200356) (lf 1777815) (lf 1777815)) (lf 17114800375)) (node (node (lf 319523) (lf 131953878499386) (lf 319523) (lf 319523)) (node (lf 4362575931) (lf 15973736558) (lf 4362575931) (lf 4362575931)) (node (lf 843877) (lf 130853024677926) (lf 843877) (lf 843877)) (lf 3178765)) (node (node (lf 128105521225897) (lf 139646432968734) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630279) (lf 9932275724) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 9002857882564526833714) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 13087014958) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622125) (lf 109957605818432) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297806) (lf 9002749779680795328532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129722499121)) (node (node (lf 3422724115) (lf 14227767326) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322663) (lf 1004399484933111844) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 8560081973902582349860) (lf 8120901705) (lf 8120901705)) (lf 136905641238745)) (node (node (lf 1026915284114751620) (lf 136352864600136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356211743) (lf 6124985639985762959368) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925315) (lf 8707691958588081111082) (lf 1925315) (lf 1925315)) (lf 3309861)) (node (node (lf 129205167038635) (lf 139646433230878) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 1062940778772611084) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579048063176) (lf 134152364916786) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178861))) (node (node (node (lf 11208302727) (lf 954865386523361338) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 131948912312384) (lf 1466419) (lf 1466419)) (node (lf 114912791199944) (lf 8560081965106489327636) (lf 114912791199944) (lf 114912791199944)) (lf 1085498367650955440)) (node (node (lf 1499287) (lf 11543248940) (lf 1499287) (lf 1499287)) (node (lf 16711622839) (lf 1004407181917274154) (lf 16711622839) (lf 16711622839)) (node (lf 1810635) (lf 9002839860469435924516) (lf 1810635) (lf 1810635)) (lf 17114816747)) (node (node (lf 22542605918217) (lf 17046683744) (lf 22542605918217) (lf 22542605918217)) (node (lf 139650796044470) (lf 6936741458422261956616) (lf 139650796044470) (lf 139650796044470)) (node (lf 15906709733) (lf 6789203556619568693296) (lf 15906709733) (lf 15906709733)) (lf 3326257)) (node (node (lf 59927477723179) (lf 100059853537326) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262138234951729288) (lf 1062946276330831884) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 8707746011679214305340) (lf 16846250155) (lf 16846250155)) (lf 3539321))) (node (node (node (lf 13490004101) (lf 136352529055808) (lf 13490004101) (lf 13490004101)) (node (lf 3422855189) (lf 1117009263874277460) (lf 3422855189) (lf 3422855189)) (node (lf 9003002018649834406084) (lf 9002857866071852417044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121131093)) (node (node (lf 1269899) (lf 17046683694) (lf 1269899) (lf 1269899)) (node (lf 103916399648923) (lf 1071972722408276028) (lf 103916399648923) (lf 103916399648923)) (node (lf 761941) (lf 8560081975002093977638) (lf 761941) (lf 761941)) (lf 1148555360443678942)) (node (node (lf 57728185999369) (lf 918834384642424862) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663171) (lf 8781496930589865377800) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 114361021104176) (lf 16577798375) (lf 16577798375)) (lf 3195205)) (node (node (lf 130304812884139) (lf 1117009263874179118) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535388872717) (lf 12751192076) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 127556503011396) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 11543273516)))) (node (node (node (node (lf 1597575) (lf 102265520603166) (lf 1597575) (lf 1597575)) (node (lf 61026184060943) (lf 1116994970222854202) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465414) (lf 101164599672846) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144046262788374758)) (node (node (lf 43432789794827) (lf 131954482479200) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015777091763) (lf 1826828) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827015) (lf 7010528450110397169700) (lf 1827015) (lf 1827015)) (lf 16577880247)) (node (node (lf 1368227) (lf 13690830912) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 16376389748) (lf 4362575917) (lf 4362575917)) (node (lf 876611) (lf 6936768498711723900970) (lf 876611) (lf 876611)) (lf 3326221)) (node (node (lf 8560118005452542083208) (lf 1080973869248479262) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490512007) (lf 828752495148040204) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404841) (lf 7674728338052042227762) (lf 132506789404841) (lf 132506789404841)) (lf 3490145))) (node (node (node (lf 4630814725) (lf 100066497396790) (lf 4630814725) (lf 4630814725)) (node (lf 35737416605737) (lf 112156629106752) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412365) (lf 91269397528596) (lf 53331750412365) (lf 53331750412365)) (lf 132507192107241)) (node (node (lf 12013756563) (lf 94569274638376) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1098994318561935396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 6789203550022498926628) (lf 16711885001) (lf 16711885001)) (lf 1121531563521933496)) (node (node (lf 88859811120685952419553314) (lf 131955086458956) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823350956063) (lf 81372987424776) (lf 69823350956063) (lf 69823350956063)) (node (lf 8929278100447367282850) (lf 8781496949281563050026) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227943)) (node (node (lf 1053936882281627786) (lf 918826688061112360) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 828755793682972684) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 9002857885863061717048) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162479))) (node (node (node (lf 13355835527) (lf 1080971125435793466) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 1144050653250650176) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 6789203541226405904404) (lf 696403) (lf 696403)) (lf 16577896691)) (node (node (lf 1220745) (lf 116559775957036) (lf 1220745) (lf 1220745)) (node (lf 34638576115755) (lf 1071979318672736304) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 9002857874867945439268) (lf 1728715) (lf 1728715)) (lf 1144052310303654074)) (node (node (lf 31338833174537) (lf 94561087356958) (lf 31338833174537) (lf 31338833174537)) (node (lf 139650796044470) (lf 8560081958509419560968) (lf 139650796044470) (lf 139650796044470)) (node (lf 16443613413) (lf 9002812845468741419056) (lf 16443613413) (lf 16443613413)) (lf 3359035)) (node (node (lf 59926672416805) (lf 100062001020974) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 882803388063301644) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 114361826410556) (lf 7584194637) (lf 7584194637)) (lf 3391869))) (node (node (node (lf 1006739467) (lf 1080973874818842696) (lf 1006739467) (lf 1006739467)) (node (lf 4094107669) (lf 1004400582565707784) (lf 4094107669) (lf 4094107669)) (node (lf 729159) (lf 8707745989688981749780) (lf 729159) (lf 729159)) (lf 1117027414004498644)) (node (node (lf 1269909) (lf 113261912113206) (lf 1269909) (lf 1269909)) (node (lf 105015911276715) (lf 14966816828) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810637) (lf 8707664934791293583398) (lf 1810637) (lf 1810637)) (lf 9408965512754617893054)) (node (node (lf 128104447402149) (lf 102258876825630) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115941660810297348) (lf 114358336749576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 129754184122416) (lf 16577781927) (lf 16577781927)) (lf 3424585)) (node (node (lf 130304812884133) (lf 9150422830154240180278) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 13959299084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994217999302828) (lf 127557308317776) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 13087752250))))) (node (node (node (node (node (lf 90117) (lf 14228414548) (lf 90117) (lf 90117)) (node (lf 1062952877763674276) (lf 1080963973643763766) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 15972810764) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438094895) (lf 130857453863016) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11476787339) (lf 1144026468625399884) (lf 11476787339) (lf 11476787339)) (node (lf 4093943829) (lf 122606552645644) (lf 4093943829) (lf 4093943829)) (node (lf 581655) (lf 9003074038853966594068) (lf 581655) (lf 581655)) (lf 136355885383892)) (node (node (lf 1810621) (lf 139650191573046) (lf 1810621) (lf 1810621)) (node (lf 7010609527555859234970) (lf 14161576004) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 103365233573926) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 101716705222821) (lf 1144016568389681182) (lf 101716705222821) (lf 101716705222821)) (node (lf 125908377247941) (lf 9529573388) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642281) (lf 8707691962986127622194) (lf 66528037642281) (lf 66528037642281)) (lf 3490133))) (node (node (node (lf 1597587) (lf 13087014942) (lf 1597587) (lf 1597587)) (node (lf 61027123585067) (lf 9150503897146556252218) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858267791) (lf 6493992585651732906004) (lf 114912858267791) (lf 114912858267791)) (lf 62129856946257)) (node (node (lf 9597698182) (lf 11274616862) (lf 9597698182) (lf 9597698182)) (node (lf 135802505339063) (lf 1004407180440879124) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023575) (lf 93469494558756) (lf 2023575) (lf 2023575)) (lf 66528306077753)) (node (node (lf 88255274378863047984037892) (lf 16643981376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685099180) (lf 801715503818178568) (lf 12685099180) (lf 12685099180)) (node (lf 1876163) (lf 9002803834970951778346) (lf 1876163) (lf 1876163)) (lf 3359007)) (node (node (lf 25841543503883) (lf 1117004865827602462) (lf 25841543503883) (lf 25841543503883)) (node (lf 57729259986953) (lf 1062939679260966924) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388457) (lf 114361155321906) (lf 132506789388457) (lf 132506789388457)) (lf 3228003))) (node (node (node (lf 13221666949) (lf 107214598307894) (lf 13221666949) (lf 13221666949)) (node (lf 11216124826914795126824) (lf 113256140750912) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53331750395977) (lf 8707628896098669903892) (lf 53331750395977) (lf 53331750395977)) (lf 132507191877809)) (node (node (lf 14295408787) (lf 113260972589096) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136297) (lf 1004407181648838694) (lf 66524279136297) (lf 66524279136297)) (node (lf 761883) (lf 8781451909986754379812) (lf 761883) (lf 761883)) (lf 2056315)) (node (node (lf 1035927981128999074) (lf 139651802185806) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 69823216705583) (lf 6494001586253917896712) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258149) (lf 107763548586026) (lf 7047258149) (lf 7047258149)) (lf 3244331)) (node (node (lf 33538393350187) (lf 7600878308063751618604) (lf 33538393350187) (lf 33538393350187)) (node (lf 128106595131529) (lf 1098971775351734284) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 114361557975096) (lf 16040960235) (lf 16040960235)) (lf 3506545))) (node (node (node (lf 9740205152082650513412) (lf 113262784528448) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4094107699) (lf 1080973869248675912) (lf 4094107699) (lf 4094107699)) (node (lf 1744981) (lf 9002812830075578630164) (lf 1744981) (lf 1744981)) (lf 9224480056519836713138)) (node (node (lf 1777801) (lf 12482723886) (lf 1777801) (lf 1777801)) (node (lf 94905178124558541550665754) (lf 14966734898) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056347) (lf 127554355527716) (lf 2056347) (lf 2056347)) (lf 1711431637323710524)) (node (node (lf 57727649128485) (lf 109955994992670) (lf 57727649128485) (lf 57727649128485)) (node (lf 1441187619047702584) (lf 8707664918298619166728) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 8707709976285125509168) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 59927477723173) (lf 1144016568389681198) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772278987) (lf 1062950674377408524) (lf 15772278987) (lf 15772278987)) (node (lf 132507057873069) (lf 127556100358206) (lf 132507057873069) (lf 132507057873069)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 16644595832) (lf 1138821) (lf 1138821)) (node (lf 26941189349391) (lf 9150503894947532996662) (lf 26941189349391) (lf 26941189349391)) (node (lf 990906280989769924) (lf 90169483231246) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203907735787) (lf 134156391448686) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1206988890263601156) (lf 1144027568137027662) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11363716799950966112292) (lf 116010422517772) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1827033) (lf 6494001601647080685604) (lf 1827033) (lf 1827033)) (lf 8523800691)) (node (node (lf 10551960982613777399822) (lf 113262180548666) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224218816401005428890) (lf 15839420524) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457348696) (lf 127554489745446) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227913)) (node (node (lf 128105521160357) (lf 6442975262) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412634141899923931268) (lf 882786895388639244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487820840) (lf 7674692309255023198258) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 139648916504606) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 918844280247222336) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532684431) (lf 7010501419716539875348) (lf 131405532684431) (lf 131405532684431)) (lf 62129856716849)) (node (node (lf 13825597574) (lf 524318) (lf 13825597574) (lf 13825597574)) (node (lf 105015642841239) (lf 14966489108) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 7010555471708161441828) (lf 8120901717) (lf 8120901717)) (lf 136905775554793)) (node (node (lf 1026915284316102818) (lf 116561655005256) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356244511) (lf 9126903816) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 8707664936990316838954) (lf 1892547) (lf 1892547)) (lf 3178789)) (node (node (lf 90068884478223274941366282) (lf 1117009263874179102) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 792724797103849484) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 9003074055346641010738) (lf 136905372803241) (lf 136905372803241)) (lf 3228009))) (node (node (node (lf 2617319431) (lf 918836589504331834) (lf 2617319431) (lf 2617319431)) (node (lf 131953275011240) (lf 116554675683392) (lf 131953275011240) (lf 131953275011240)) (node (lf 114912858317001) (lf 7010555462912068419604) (lf 114912858317001) (lf 114912858317001)) (lf 132506789224625)) (node (node (lf 3691241495) (lf 11543101484) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023593) (lf 14966636582) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608356753915930) (lf 7010591500505180471332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1007675)) (node (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (node (lf 69823216607263) (lf 91268592222216) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852564549) (lf 9003074050948594499626) (lf 7852564549) (lf 7852564549)) (lf 3211569)) (node (node (lf 24741897609229) (lf 8855392013067104190508) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 855780690384781324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 130854232637496) (lf 16846282987) (lf 16846282987)) (lf 3424633))) (node (node (node (lf 11342520455) (lf 13087014976) (lf 11342520455) (lf 11342520455)) (node (lf 4094058533) (lf 1117004865827766348) (lf 4094058533) (lf 4094058533)) (node (lf 102762974726248130400632852) (lf 8707691946493453205524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852679253)) (node (node (lf 3959644171) (lf 786478) (lf 3959644171) (lf 3959644171)) (node (lf 105016045559963) (lf 12348809272) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321741) (lf 6567806593440074252326) (lf 6510321741) (lf 6510321741)) (lf 140204578889919)) (node (node (lf 31339370061833) (lf 837769590141796382) (lf 31339370061833) (lf 31339370061833)) (node (lf 565315) (lf 7231970428395444469768) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 8707746005082144538672) (lf 7047274535) (lf 7047274535)) (lf 3522881)) (node (node (lf 130304007577771) (lf 139646432968750) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 1098981670956531724) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057627309) (lf 134153170223166) (lf 132507057627309) (lf 132507057627309)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 10939121694) (lf 1138823) (lf 1138823)) (node (lf 61026184060967) (lf 918836583665762362) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472298815684) (lf 8560090969007209201678) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 140203907735759)) (node (node (lf 9887797121270128132100) (lf 1117009268907638868) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638307680295) (lf 679948) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 6567806592340562624548) (lf 1728711) (lf 1728711)) (lf 16712130791)) (node (node (lf 352291) (lf 136351925076026) (lf 352291) (lf 352291)) (node (lf 4362575931) (lf 16375513171) (lf 4362575931) (lf 4362575931)) (node (lf 876645) (lf 134151559610406) (lf 876645) (lf 876645)) (lf 3195149)) (node (node (lf 128104984289417) (lf 927851479636181022) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302198343) (lf 765702099425329164) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205353373736) (lf 103366038880306) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 136350381572142) (lf 4630618117) (lf 4630618117)) (node (lf 62125695688749) (lf 1080973869248479296) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092016033906830) (lf 90169885884436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129454063665)) (node (node (lf 1812127763) (lf 786462) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 950357388916310052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 8707655926492527198244) (lf 14564368585) (lf 14564368585)) (lf 136905641238713)) (node (node (lf 1368103) (lf 139651399532616) (lf 1368103) (lf 1368103)) (node (lf 69823350956087) (lf 6272559592575707807752) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925283) (lf 101166478721066) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 129204227498123) (lf 1117024657037197342) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147973) (lf 11140382732) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063144) (lf 7674692312553558081592) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 954870335869190202) (lf 13355786375) (lf 13355786375)) (node (lf 3959873587) (lf 136347495694400) (lf 3959873587) (lf 3959873587)) (node (lf 131955422773452) (lf 8707655917696434176020) (lf 131955422773452) (lf 131955422773452)) (lf 1085497268139327664)) (node (node (lf 12282159251) (lf 109962706092076) (lf 12282159251) (lf 12282159251)) (node (lf 16711622825) (lf 14161362986) (lf 16711622825) (lf 16711622825)) (node (lf 2056413) (lf 101166076067876) (lf 2056413) (lf 2056413)) (lf 17114816699)) (node (node (lf 57727112241189) (lf 139654083887216) (lf 57727112241189) (lf 57727112241189)) (node (lf 139650796044470) (lf 8707628889501600137224) (lf 139650796044470) (lf 139650796044470)) (node (lf 16443580645) (lf 7231925414389403238448) (lf 16443580645) (lf 16443580645)) (lf 3424565)) (node (node (lf 59926403964941) (lf 918834384642424878) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 1098975073886666764) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 8781532987974186729532) (lf 15772246187) (lf 15772246187)) (lf 3187075))) (node (node (node (lf 13490266249) (lf 139648916504640) (lf 13490266249) (lf 13490266249)) (node (lf 7852154917) (lf 9150666041026793046100) (lf 7852154917) (lf 7852154917)) (node (lf 8117540287063797563540) (lf 103364025614356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 958549)) (node (node (lf 1532059) (lf 102266795671606) (lf 1532059) (lf 1532059)) (node (lf 138001394393267) (lf 12617146428) (lf 138001394393267) (lf 138001394393267)) (node (lf 761933) (lf 8707655927592038826022) (lf 761933) (lf 761933)) (lf 1148555360443547838)) (node (node (lf 97318121824421) (lf 100062001020958) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 103363220307976) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 8707908134668730171440) (lf 15638257863) (lf 15638257863)) (lf 3227973)) (node (node (lf 103915728511141) (lf 136347495694382) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162573) (lf 1062957271447273484) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 9003074065242245660740) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1597486)))) (node (node (node (node (lf 1204363) (lf 109962102112286) (lf 1204363) (lf 1204363)) (node (lf 34637770743847) (lf 1144016568389730362) (lf 34637770743847) (lf 34637770743847)) (node (lf 100948774286038799349235726) (lf 103363622961166) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1080995317913796814)) (node (node (lf 43432789794823) (lf 139651063988320) (lf 43432789794823) (lf 43432789794823)) (node (lf 101717107957927) (lf 1004399483456716814) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023647) (lf 7231889378995314442276) (lf 2023647) (lf 2023647)) (lf 17114783975)) (node (node (lf 1400995) (lf 13825065024) (lf 1400995) (lf 1400995)) (node (lf 532541) (lf 666607512983797768) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 7010555475006696325162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162383)) (node (node (lf 8560118009301034123400) (lf 1117002666804314142) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15503843527) (lf 855774093314916364) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915945) (lf 8560172053591711318066) (lf 136904835915945) (lf 136904835915945)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 900827140072210486) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446957) (lf 1080976068271767616) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 6494019607249497178132) (lf 62127843434573) (lf 62127843434573)) (lf 132507192107217)) (node (node (lf 7748434236364146507923) (lf 11274666024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 14161313828) (lf 1515577) (lf 1515577)) (node (lf 1777865) (lf 6936777502612443775012) (lf 1777865) (lf 1777865)) (lf 1121531563521802424)) (node (node (lf 88859811084653856798556166) (lf 116562057658446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148527) (lf 6125057697579801018376) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 9002857878166480322602) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 8633913990596238000266) (lf 900812290893873192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 855777391849848844) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 103366441533496) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342703))) (node (node (node (lf 11208417415) (lf 1116994973108994106) (lf 11208417415) (lf 11208417415)) (node (lf 837769598262853778) (lf 9371864833728054919240) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745107) (lf 6936777493816350752788) (lf 1745107) (lf 1745107)) (lf 16846332147)) (node (node (lf 1515669) (lf 11543511084) (lf 1515669) (lf 1515669)) (node (lf 32439015923739) (lf 14161412144) (lf 32439015923739) (lf 32439015923739)) (node (lf 2056403) (lf 103365099356196) (lf 2056403) (lf 2056403)) (lf 1711434936395595868)) (node (node (lf 57728185999399) (lf 1144008871808172062) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356228145) (lf 8707655911099364409352) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906676933) (lf 97868346441776) (lf 15906676933) (lf 15906676933)) (lf 3391803)) (node (node (lf 33538393350157) (lf 1144014369366392878) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167996939) (lf 1044932977064558604) (lf 5167996939) (lf 5167996939)) (node (lf 7584194605) (lf 127555966140476) (lf 7584194605) (lf 7584194605)) (lf 3416479))) (node (node (node (lf 1812045835) (lf 1117002671837872200) (lf 1812045835) (lf 1812045835)) (node (lf 7852236857) (lf 950362884595482632) (lf 7852236857) (lf 7852236857)) (node (lf 974937) (lf 107762072190996) (lf 974937) (lf 974937)) (lf 136355885498596)) (node (node (lf 1548443) (lf 116560447045686) (lf 1548443) (lf 1548443)) (node (lf 138001528610995) (lf 1044957721847988286) (lf 138001528610995) (lf 138001528610995)) (node (lf 794719) (lf 97867675353126) (lf 794719) (lf 794719)) (lf 3187075)) (node (node (lf 101716705222823) (lf 900822184887795742) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681115943859833552900) (lf 127552476479496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 130853695766576) (lf 15503777959) (lf 15503777959)) (lf 3391821)) (node (node (lf 846773498580123812) (lf 9371783759039157452854) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082885) (lf 1062977062656868364) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 129756331606096) (lf 1957999) (lf 1957999)) (lf 1335360))))) (node (node (node (node (node (lf 90119) (lf 1335392) (lf 90119) (lf 90119)) (node (lf 1062952877965025444) (lf 1116992771199598646) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306960662733) (lf 16375513100) (lf 130306960662733) (lf 130306960662733)) (node (lf 110621361578709332567834702) (lf 134155988795496) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 13624270987) (lf 954876383787122766) (lf 13624270987) (lf 13624270987)) (node (lf 7852236837) (lf 122606955347980) (lf 7852236837) (lf 7852236837)) (node (lf 974871) (lf 129752305074196) (lf 974871) (lf 974871)) (lf 2023543)) (node (node (lf 120958896783508) (lf 12482773050) (lf 120958896783508) (lf 120958896783508)) (node (lf 9224227824150620029098) (lf 14161674320) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2089183) (lf 104464745218086) (lf 2089183) (lf 2089183)) (lf 3350935)) (node (node (lf 97318121808009) (lf 109955995140126) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747289221) (lf 738671705165299724) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129453998121) (lf 8781478939281100046386) (lf 62129453998121) (lf 62129453998121)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 131952334995486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810447) (lf 954865382027067450) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967695) (lf 6567779561946705330196) (lf 131405666967695) (lf 131405666967695)) (lf 62129856946225)) (node (node (lf 113259295359110) (lf 11543085086) (lf 113259295359110) (lf 113259295359110)) (node (lf 101717107859607) (lf 1004410478975811604) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002143725928598) (lf 6567833613938326896676) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13872496543863466164280)) (node (node (lf 95119098552453) (lf 17046683712) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 846751500762972168) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 96768432144426) (lf 1876131) (lf 1876131)) (lf 3408159)) (node (node (lf 58827026571307) (lf 113256140750878) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729796874309) (lf 1098968476816801804) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 8707908135768241799218) (lf 136904835899561) (lf 136904835899561)) (lf 3309923))) (node (node (node (lf 13221798021) (lf 1144014371850010678) (lf 13221798021) (lf 13221798021)) (node (lf 11216124835161333678120) (lf 1080977167783411776) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 62127843418185) (lf 93468420816916) (lf 62127843418185) (lf 62127843418185)) (lf 132507057856721)) (node (node (lf 1745045) (lf 116559507521576) (lf 1745045) (lf 1745045)) (node (lf 4362543145) (lf 11140751398) (lf 4362543145) (lf 4362543145)) (node (lf 1007691) (lf 9002812838871671652388) (lf 1007691) (lf 1007691)) (lf 1040507)) (node (node (lf 1035920284480454790) (lf 14227865684) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823216705567) (lf 6567788562548890320904) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852630117) (lf 114360618450986) (lf 7852630117) (lf 7852630117)) (lf 3309867)) (node (node (lf 26941055131661) (lf 9150404810258172526636) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668971721) (lf 11408850956) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846266603) (lf 127555697705016) (lf 16846266603) (lf 16846266603)) (lf 3252619))) (node (node (node (lf 9740205152082650513412) (lf 116559171977280) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3825623077) (lf 9150666034429723279432) (lf 3825623077) (lf 3825623077)) (node (lf 64327135043605) (lf 97866467393556) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 1777849) (lf 524334) (lf 1777849) (lf 1777849)) (node (lf 94905178124558541550600218) (lf 950362887816708152) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956932425629850) (lf 129753378816036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544902529118)) (node (node (lf 31338833158153) (lf 6442827806) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187619047702576) (lf 8781451894593591590920) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9003074085041038983332) (lf 103365904662576) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408193)) (node (node (lf 59926403915789) (lf 109955995140142) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 12348489740) (lf 13893197963) (lf 13893197963)) (node (lf 130307900154029) (lf 9003074061943710777406) (lf 130307900154029) (lf 130307900154029)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 17046986878) (lf 1204357) (lf 1204357)) (node (lf 61026184060971) (lf 7822347328837284118582) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062963875027697860) (lf 8560036925811680657422) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132507192090831)) (node (node (lf 1207006482449645572) (lf 116561319559252) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1499191) (lf 116011093688332) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 8560036937906308562980) (lf 1777863) (lf 1777863)) (lf 8523800631)) (node (node (lf 10551960982613777367054) (lf 116560715481146) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227823600260169882) (lf 15839518828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348688) (lf 9003074048749571244070) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293449)) (node (node (lf 128104447385737) (lf 131948912050206) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670170696942895236) (lf 1044916484389896204) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 8707709977384637136946) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 1116987276527599660) (lf 4630585349) (lf 4630585349)) (node (lf 61027123585039) (lf 927851479636181056) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125297862) (lf 7231862348601457147924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129722695761)) (node (node (lf 113259295359110) (lf 13422362654) (lf 113259295359110) (lf 113259295359110)) (node (lf 135802505322675) (lf 1004396186398179364) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288969) (lf 7231916400593078714404) (lf 6510288969) (lf 6510288969)) (lf 136905775554745)) (node (node (lf 8412490009117514285188) (lf 13422559304) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956091) (lf 6124958618387998687240) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892515) (lf 97867943788586) (lf 1892515) (lf 1892515)) (lf 3195173)) (node (node (lf 90068884532266470469812234) (lf 131948912312350) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135164195684672269221896) (lf 846767993437601804) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789159081) (lf 129754318340146) (lf 132506789159081) (lf 132506789159081)) (lf 3309929))) (node (node (node (lf 2617368583) (lf 918841538850160698) (lf 2617368583) (lf 2617368583)) (node (lf 16107577516) (lf 1080980466318344256) (lf 16107577516) (lf 16107577516)) (node (lf 132505178595533) (lf 7231916391796985692180) (lf 132505178595533) (lf 132505178595533)) (lf 1085498367919587536)) (node (node (lf 1237139) (lf 100067101294636) (lf 1237139) (lf 1237139)) (node (lf 12416639145) (lf 1004399485335765034) (lf 12416639145) (lf 12416639145)) (node (lf 1827037) (lf 8707691955289546227748) (lf 1827037) (lf 1827037)) (lf 8523833403)) (node (node (lf 26940786663461) (lf 16107044960) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551866551) (lf 6494019600652427411464) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852564517) (lf 129753781469226) (lf 7852564517) (lf 7852564517)) (lf 3244337)) (node (node (lf 59926403964965) (lf 9372062976718496792620) (lf 59926403964965) (lf 59926403964965)) (node (lf 7969930299079227113608) (lf 882802288551657484) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 134152767569976) (lf 16040943819) (lf 16040943819)) (lf 3449251))) (node (node (node (lf 13490004103) (lf 131954482479168) (lf 13490004103) (lf 13490004103)) (node (lf 4094058517) (lf 9150539936938691559502) (lf 4094058517) (lf 4094058517)) (node (lf 134704738771141) (lf 9002839851673342902292) (lf 134704738771141) (lf 134704738771141)) (lf 8121131093)) (node (node (lf 10404224882845061103626) (lf 16107044910) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 138001528627387) (lf 14966784056) (lf 138001528627387) (lf 138001528627387)) (node (lf 794717) (lf 8707628905994274553894) (lf 794717) (lf 794717)) (lf 140204578824383)) (node (node (lf 57728186064937) (lf 100059853537310) (lf 57728186064937) (lf 57728186064937)) (node (lf 1614019) (lf 7674692286165279014920) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 107763951239216) (lf 7449927719) (lf 7449927719)) (lf 3547567)) (node (node (lf 103915460059301) (lf 1117002666804314158) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551710733) (lf 12616957964) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 9002947964452679057476) (lf 130307497500845) (lf 130307497500845)) (lf 1597470)))) (node (node (node (node (lf 1204359) (lf 100066497314846) (lf 1204359) (lf 1204359)) (node (lf 34637904994319) (lf 102261024358458) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 8707664921597154050062) (lf 1695823) (lf 1695823)) (lf 140203773485263)) (node (node (lf 1207006484530044932) (lf 1144030864524427348) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 93696104730989123407855638) (lf 1728524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023635) (lf 6789167521225479897124) (lf 2023635) (lf 2023635)) (lf 16712130743)) (node (node (lf 417827) (lf 139650460008506) (lf 417827) (lf 417827)) (node (lf 499771) (lf 16376291444) (lf 499771) (lf 499771)) (node (lf 876647) (lf 6567833617236861780010) (lf 876647) (lf 876647)) (lf 3244301)) (node (node (lf 8560118009301034123428) (lf 954873077803057182) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6912860231) (lf 792723697592205324) (lf 6912860231) (lf 6912860231)) (node (lf 136905372803303) (lf 8707718984583891894322) (lf 136905372803303) (lf 136905372803303)) (lf 3440993))) (node (node (node (lf 2483200005) (lf 139648916504622) (lf 2483200005) (lf 2483200005)) (node (lf 35737416622121) (lf 1117002666804314176) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 8560036929110215540756) (lf 1712209) (lf 1712209)) (lf 13577312605488510795824)) (node (node (lf 12013707411) (lf 16643981342) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 950360687451242532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 9002803831672416895012) (lf 16711885013) (lf 16711885013)) (lf 136905641107641)) (node (node (lf 30239724216359) (lf 116561923440716) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356146207) (lf 6493920521460625080328) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990851) (lf 7231970447087142141994) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 837764100167843978) (lf 1144046255204073502) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035271) (lf 792726996127137804) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 8707709980683172020280) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309933))) (node (node (node (lf 10134610055) (lf 107214866743354) (lf 10134610055) (lf 10134610055)) (node (lf 7717969971) (lf 139646433230912) (lf 7717969971) (lf 7717969971)) (node (lf 131955422773448) (lf 9002803822876323872788) (lf 131955422773448) (lf 131955422773448)) (lf 1990771)) (node (node (lf 1237141) (lf 112161729380396) (lf 1237141) (lf 1237141)) (node (lf 136351858475176) (lf 14966669354) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827019) (lf 8707709969688055742500) (lf 1827019) (lf 1827019)) (lf 16846315707)) (node (node (lf 26940786663433) (lf 139654620758136) (lf 26940786663433) (lf 26940786663433)) (node (lf 17047216314) (lf 93467615510536) (lf 17047216314) (lf 17047216314)) (node (lf 15638241477) (lf 8560090987698906873904) (lf 15638241477) (lf 15638241477)) (lf 3359031)) (node (node (lf 33538393350181) (lf 927841584031383598) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443753096) (lf 11811553292) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 107764756545596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3219847))) (node (node (node (lf 900812293645844612) (lf 918844280247222307) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852154901) (lf 1144050653250650208) (lf 7852154901) (lf 7852154901)) (node (lf 9003002018649834406036) (lf 8707718968091217477652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905641320661)) (node (node (lf 12550627475) (lf 12214337590) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 14161510460) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832804045) (lf 96768163708966) (lf 14832804045) (lf 14832804045)) (lf 1148555359906676926)) (node (node (lf 101716168335525) (lf 1116992771199516702) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412161093) (lf 104462731952136) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 127555160834096) (lf 15638257831) (lf 15638257831)) (lf 3293509)) (node (node (lf 130304007577765) (lf 139646433230894) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 1098986069003108364) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218401956012) (lf 129755526299716) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 12215148598)))) (node (node (node (node (lf 1335435) (lf 113262784528414) (lf 1335435) (lf 1335435)) (node (lf 25841409253391) (lf 7822320309438543102010) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 129751902421006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1144045712696983758)) (node (node (lf 43433863667727) (lf 1117024662070427760) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669491) (lf 1004407180038225934) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826967) (lf 7674611236765148987428) (lf 1826967) (lf 1826967)) (lf 17114783927)) (node (node (lf 1466531) (lf 14227767360) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 747672307484426248) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 7231916403891613597738) (lf 1892581) (lf 1892581)) (lf 3293455)) (node (node (lf 8560118009301034107016) (lf 1144024264971190302) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893165191) (lf 882795691481792524) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 8707746006181656166450) (lf 128108608430249) (lf 128108608430249)) (lf 3539297))) (node (node (node (lf 11074084997) (lf 918841538581725238) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446953) (lf 1117004865827602496) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412361) (lf 6936741465019331723284) (lf 53331750412361) (lf 53331750412361)) (lf 132507192107185)) (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 14966620196) (lf 4362543159) (lf 4362543159)) (node (lf 2040025) (lf 7010564478907416199204) (lf 2040025) (lf 2040025)) (lf 9187586568371679461560)) (node (node (lf 88859811120682653817520134) (lf 13825212494) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148511) (lf 6493992579054663139336) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315726437) (lf 103365502009386) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 1053944578863022218) (lf 954855486422417448) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455598217) (lf 882798990016725004) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 9002866893062316474424) (lf 7449976939) (lf 7449976939)) (lf 3375473))) (node (node (node (lf 13356032135) (lf 1144016570873266234) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376620322978) (lf 7822347338732888768584) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728707) (lf 7010564470111323176980) (lf 1728707) (lf 1728707)) (lf 16443662515)) (node (node (lf 1777813) (lf 136350985551916) (lf 1777813) (lf 1777813)) (node (lf 67623924949035) (lf 14966718512) (lf 67623924949035) (lf 67623924949035)) (node (lf 1728667) (lf 104464611000356) (lf 1728667) (lf 1728667)) (lf 1711434936395595836)) (node (node (lf 57727112241161) (lf 100059182383134) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738222010417) (lf 96766150443016) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676901) (lf 7010591507102250238000) (lf 15906676901) (lf 15906676901)) (lf 3506491)) (node (node (lf 59927477755949) (lf 102258876825646) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893214411) (lf 1062947375842476044) (lf 13893214411) (lf 13893214411)) (node (lf 62129722466349) (lf 129754989428796) (lf 62129722466349) (lf 62129722466349)) (lf 3441021))) (node (node (node (lf 2885787659) (lf 1144024269602144328) (lf 2885787659) (lf 2885787659)) (node (lf 3825508373) (lf 14161084424) (lf 3825508373) (lf 3825508373)) (node (lf 729111) (lf 114359142055956) (lf 729111) (lf 729111)) (lf 136355885498580)) (node (node (lf 12684845205) (lf 12214599734) (lf 12684845205) (lf 12684845205)) (node (lf 105015911211163) (lf 1071979319612260414) (lf 105015911211163) (lf 105015911211163)) (node (lf 778319) (lf 101166210285606) (lf 778319) (lf 778319)) (lf 3195139)) (node (node (lf 97318121824393) (lf 102261024309278) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111747322053) (lf 9003074032256896827400) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 134152230699056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055)) (node (node (lf 8707709976289488486564) (lf 918834384642506806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323595) (lf 15570108428) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574799) (lf 134154378182736) (lf 69826572574799) (lf 69826572574799)) (lf 1597504))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1597536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349415) (lf 1144014369366474806) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629957) (lf 8707529813608332689422) (lf 130306960629957) (lf 130306960629957)) (node (lf 110621361578709332567834670) (lf 130857722298476) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11476885643) (lf 113262784675918) (lf 11476885643) (lf 11476885643)) (node (lf 7852236821) (lf 116010288283660) (lf 7852236821) (lf 7852236821)) (node (lf 103367511432038938879508502) (lf 134150351650836) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523817079)) (node (node (lf 10551960965571011592206) (lf 109963645616186) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150620029082) (lf 14966980688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600517712) (lf 107763280150566) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761)) (node (node (lf 128104984289445) (lf 112155286831134) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670172896167502018) (lf 765693303332175884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500509225) (lf 9002839868166017318962) (lf 66527500509225) (lf 66527500509225)) (lf 3424599))) (node (node (node (lf 1089541) (lf 131954482479134) (lf 1089541) (lf 1089541)) (node (lf 34637770711055) (lf 1144016568389992506) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 6789140490831622602772) (lf 113813078204559) (lf 113813078204559)) (lf 62129856913489)) (node (node (lf 113259295359110) (lf 376862) (lf 113259295359110) (lf 113259295359110)) (node (lf 135802102669479) (lf 1044957719029415956) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 6789194542823244169252) (lf 6510288981) (lf 6510288981)) (lf 13872496543863466033208)) (node (node (lf 125905692598437) (lf 112163608428616) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244535) (lf 1044909887320064008) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925351) (lf 7231925411090868355114) (lf 1925351) (lf 1925351)) (lf 3473695)) (node (node (lf 90067113590792198824411146) (lf 1080977167783411742) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 11006148620) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 127555295051826) (lf 128108474212521) (lf 128108474212521)) (lf 3178857))) (node (node (node (lf 1105927) (lf 900822190994817082) (lf 1105927) (lf 1105927)) (node (lf 11216124835161333661736) (lf 1117005965339246656) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62128917192781) (lf 6567833605142233874452) (lf 62128917192781) (lf 62128917192781)) (lf 132507057856689)) (node (node (lf 14295408773) (lf 11275075624) (lf 14295408773) (lf 14295408773)) (node (lf 8120705081) (lf 14161330214) (lf 8120705081) (lf 8120705081)) (node (lf 614427) (lf 97867541135396) (lf 614427) (lf 614427)) (lf 1007731)) (node (node (lf 8486322021408760414342) (lf 131955623329876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638307647519) (lf 6936723444023752441864) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693637) (lf 8707908131370195288106) (lf 7315693637) (lf 7315693637)) (lf 3326251)) (node (node (lf 59926672416811) (lf 8855355984270085161004) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311039013001) (lf 801737494051029004) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 9003074058645175894072) (lf 15906726091) (lf 15906726091)) (lf 3375481))) (node (node (node (lf 1188989886728839174) (lf 116561319460928) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 3825623061) (lf 9372062992111659581512) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632900) (lf 6936804515414115024916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121131123)) (node (node (lf 972878684649324680) (lf 13422362670) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105016045559987) (lf 1004407182856798264) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810525) (lf 134151425392676) (lf 1810525) (lf 1810525)) (lf 14093884496544902398014)) (node (node (lf 57728185999397) (lf 136347495284766) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047669808) (lf 97865662087176) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892455) (lf 8707718983484380266544) (lf 1892455) (lf 1892455)) (lf 3440961)) (node (node (lf 97318390292645) (lf 6442975278) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 882808885621522444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057823949) (lf 129755123646526) (lf 132507057823949) (lf 132507057823949)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 17047249022) (lf 1335429) (lf 1335429)) (node (lf 34637904994343) (lf 9371873831031705026614) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062970472298815690) (lf 91268994875406) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 140203907735783)) (node (node (lf 9887797121270128132100) (lf 1080980471888609364) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339772796967) (lf 122608297689100) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023641) (lf 91270471270436) (lf 2023641) (lf 2023641)) (lf 16712130803)) (node (node (lf 303139) (lf 12483035194) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 15973638254) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 129753513033766) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326217)) (node (node (lf 101716705222793) (lf 136347495432222) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172895966150788) (lf 1062930883167813644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751456828358694338600) (lf 8781496953679609561138) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 102265520603182) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 954873077803057216) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 7674584206371291693076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129722695729)) (node (node (lf 1204243) (lf 13690830878) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 950356289404665892) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 7674638258362913259556) (lf 8120967257) (lf 8120967257)) (lf 136905775456441)) (node (node (lf 1026913085091496068) (lf 131954818023496) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356211759) (lf 8559928836122088685576) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990891) (lf 6936804527508742930474) (lf 1990891) (lf 1990891)) (lf 3227941)) (node (node (lf 102815948431499) (lf 136347495694366) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877768) (lf 1044926379994693644) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835670185) (lf 130853829984306) (lf 136904835670185) (lf 136904835670185)) (lf 3342697))) (node (node (node (lf 9597689991) (lf 927843788759089210) (lf 9597689991) (lf 9597689991)) (node (lf 16107577512) (lf 1117009263874179136) (lf 16107577512) (lf 16107577512)) (node (lf 132505178595529) (lf 7674638249566820237332) (lf 132505178595529) (lf 132505178595529)) (lf 1085498367919587504)) (node (node (lf 1237127) (lf 102266124582956) (lf 1237127) (lf 1237127)) (node (lf 136901614297257) (lf 950362886877184042) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810643) (lf 8781478931584518651940) (lf 1810643) (lf 1810643)) (lf 17114816755)) (node (node (lf 31338833174565) (lf 16643981408) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819316918) (lf 6567806576947399835656) (lf 12819316918) (lf 12819316918)) (node (lf 6778560549) (lf 134151828045866) (lf 6778560549) (lf 6778560549)) (lf 3309873)) (node (node (lf 33538124898317) (lf 837769590141796398) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560226109437932765320) (lf 1044931877552914444) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 104466221613116) (lf 16040943787) (lf 16040943787)) (lf 3506553))) (node (node (node (lf 11342520453) (lf 136350381572160) (lf 11342520453) (lf 11342520453)) (node (lf 7852236851) (lf 1117005965339394126) (lf 7852236851) (lf 7852236851)) (node (lf 134704470204565) (lf 101165002326036) (lf 134704470204565) (lf 134704470204565)) (lf 991349)) (node (node (lf 1269907) (lf 16643981358) (lf 1269907) (lf 1269907)) (node (lf 103916399648939) (lf 950363987596787772) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820749) (lf 93469628776486) (lf 6241820749) (lf 6241820749)) (lf 140204310388927)) (node (node (lf 57727649128457) (lf 900819985864507422) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630403) (lf 8707709954294892953608) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 9002947953457562779696) (lf 16040927463) (lf 16040927463)) (lf 3178821)) (node (node (lf 130303739125925) (lf 1144024264971190318) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 1062953972912341004) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152652) (lf 114362363281476) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 11543085091)))) (node (node (node (node (lf 1335431) (lf 107214597963806) (lf 1335431) (lf 1335431)) (node (lf 61027123601455) (lf 1080966172667019322) (lf 61027123601455) (lf 61027123601455)) (node (lf 61028331806735) (lf 97866064740366) (lf 61028331806735) (lf 61028331806735)) (lf 140203773452495)) (node (node (lf 1171471) (lf 1144030866671910996) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 778252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728663) (lf 6936741473815424745508) (lf 1728663) (lf 1728663)) (lf 17114783987)) (node (node (lf 1351843) (lf 13422362688) (lf 1351843) (lf 1351843)) (node (lf 4094124077) (lf 16375513183) (lf 4094124077) (lf 4094124077)) (node (lf 843843) (lf 6789194546121779052586) (lf 843843) (lf 843843)) (lf 3293453)) (node (node (lf 8560081976655523119240) (lf 109957605818398) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893181639) (lf 801730896981164044) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404873) (lf 104465550524466) (lf 132506789404873) (lf 132506789404873)) (lf 3473761))) (node (node (node (lf 4630683653) (lf 837769597188259894) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446959) (lf 1144024264971190336) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523156041) (lf 8707610881700160389140) (lf 44535523156041) (lf 44535523156041)) (lf 13577312604388730732592)) (node (node (lf 12013723795) (lf 17046683678) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1004407181514620964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777877) (lf 96768029491236) (lf 1777877) (lf 1777877)) (lf 1121531563521933528)) (node (node (lf 88858040197222780681601030) (lf 13690994764) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956079) (lf 8707529810309797806088) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990819) (lf 8707709972986590625834) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 1053944578930204834) (lf 1144050653250650142) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912455614601) (lf 801734195516096524) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150634525732254580904) (lf 8781496956978144444472) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342701))) (node (node (node (lf 11208351879) (lf 1080966176089964602) (lf 11208351879) (lf 11208351879)) (node (lf 102816619585683) (lf 1144046255204073536) (lf 102816619585683) (lf 102816619585683)) (node (lf 131955422757064) (lf 96766955749396) (lf 131955422757064) (lf 131955422757064)) (lf 7852679219)) (node (node (lf 1515671) (lf 113261241024556) (lf 1515671) (lf 1515671)) (node (lf 1531963) (lf 1004407182319927344) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 8781496945983028166692) (lf 2056415) (lf 2056415)) (lf 16846250171)) (node (node (lf 57727649128487) (lf 900812289282998302) (lf 57727649128487) (lf 57727649128487)) (node (lf 17047216310) (lf 6567833598545164107784) (lf 17047216310) (lf 17047216310)) (node (lf 15638241445) (lf 8707664940288851722288) (lf 15638241445) (lf 15638241445)) (lf 3506487)) (node (node (lf 26941055082509) (lf 954863182198259758) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 846774590507466764) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 8781587031169715273788) (lf 1941613) (lf 1941613)) (lf 3375485))) (node (node (node (lf 1138699) (lf 109964249792584) (lf 1138699) (lf 1138699)) (node (lf 4094107685) (lf 1004384089891045384) (lf 4094107685) (lf 4094107685)) (node (lf 9003002017000365523092) (lf 104463537258516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905641205973)) (node (node (lf 12550627467) (lf 109963377180726) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 12617244732) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810645) (lf 8560090982201348735014) (lf 1810645) (lf 1810645)) (lf 1148553160883421374)) (node (node (lf 92919941079177) (lf 1144014369366392862) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681079912863791333380) (lf 107761266884616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 9003074054247129382960) (lf 16040911015) (lf 16040911015)) (lf 3342661)) (node (node (lf 130304812916909) (lf 837769590544482358) (lf 130304812916909) (lf 130304812916909)) (node (lf 59929625468941) (lf 13153894412) (lf 59929625468941) (lf 59929625468941)) (node (lf 1067481769849749676) (lf 134153572876356) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 13087719478)))) (node (node (node (node (lf 1597579) (lf 116559171977246) (lf 1597579) (lf 1597579)) (node (lf 61026049810471) (lf 9150485882748046737466) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300559) (lf 134149948997646) (lf 114912858300559) (lf 114912858300559)) (lf 1974385)) (node (node (lf 9961448981879698046982) (lf 1144050655733727352) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015777091751) (lf 1071979316391034894) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 8707628904894762926116) (lf 2023623) (lf 2023623)) (lf 16577781943)) (node (node (lf 1351717) (lf 786496) (lf 1351717) (lf 1351717)) (node (lf 499757) (lf 765686706262343688) (lf 499757) (lf 499757)) (node (lf 1925349) (lf 8560081977201117233194) (lf 1925349) (lf 1925349)) (lf 3326223)) (node (node (lf 1400875) (lf 112156629106718) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 936838887815544844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803301) (lf 107764085456946) (lf 136905372803301) (lf 136905372803301)) (lf 3162467))) (node (node (node (lf 13221568645) (lf 927848737836482614) (lf 13221568645) (lf 13221568645)) (node (lf 11215908654132681343016) (lf 1144026463994478656) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 62127843434569) (lf 7231889370199221420052) (lf 62127843434569) (lf 62127843434569)) (lf 132507192074449)) (node (node (lf 5704425491) (lf 102265856147496) (lf 5704425491) (lf 5704425491)) (node (lf 8120639543) (lf 1004399485067329574) (lf 8120639543) (lf 8120639543)) (node (lf 761931) (lf 7674647265562168016932) (lf 761931) (lf 761931)) (lf 1121531562716496056)) (node (node (lf 127005875314855) (lf 131955220676686) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705591) (lf 8560027915313891016712) (lf 69823216705591) (lf 69823216705591)) (node (lf 7852597349) (lf 104465013653546) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 1417261) (lf 1116985074618466344) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 1044928579017981964) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 104465953177656) (lf 7315742763) (lf 7315742763)) (lf 3457393))) (node (node (node (lf 1122313) (lf 109964249595968) (lf 1122313) (lf 1122313)) (node (lf 1089971177395601554) (lf 954873078608461896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990867) (lf 7674647256766074994708) (lf 1990867) (lf 1990867)) (lf 16577880243)) (node (node (lf 12416360585) (lf 139649520484396) (lf 12416360585) (lf 12416360585)) (node (lf 94902964506261946789871642) (lf 950362887414054962) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056395) (lf 107763145932836) (lf 2056395) (lf 2056395)) (lf 1711434936395464764)) (node (node (lf 31339370061861) (lf 102258474074142) (lf 31339370061861) (lf 31339370061861)) (node (lf 11806208975238779568176) (lf 7231925392399170682888) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 8707691961886615994416) (lf 16443547845) (lf 16443547845)) (lf 3522875)) (node (node (lf 59926672416781) (lf 102261024309294) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 11945787404) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 130854501072956) (lf 7315497005) (lf 7315497005)) (lf 3506557))) (node (node (node (lf 2885804043) (lf 112163273048140) (lf 2885804043) (lf 2885804043)) (node (lf 7852204069) (lf 116008409006092) (lf 7852204069) (lf 7852204069)) (node (lf 778263) (lf 8707908119275567382548) (lf 778263) (lf 778263)) (lf 1117027414004498644)) (node (node (lf 1548437) (lf 131953610063926) (lf 1548437) (lf 1548437)) (node (lf 138001528610987) (lf 1098994320306765886) (lf 138001528610987) (lf 138001528610987)) (node (lf 1040479) (lf 7674692302657953431590) (lf 1040479) (lf 1040479)) (lf 3227907)) (node (node (lf 128104984289447) (lf 1080966172666970142) (lf 128104984289447) (lf 128104984289447)) (node (lf 125907840344261) (lf 129751499767816) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 6936804531906789441586) (lf 1908841) (lf 1908841)) (lf 3457359)) (node (node (lf 1062946280693907620) (lf 927841584031465526) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871749) (lf 1099008059235991564) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574767) (lf 9003074085033454960744) (lf 69826572574767) (lf 69826572574767)) (lf 13423370312))))))
set_option maxRecDepth 524288 in
private def p24162 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ec27686c51ebd3dc63ed87c89edf1b2c3378f2a9c4338840844f6d88b219b42354ea1869a3a827b5c42501513da62c987c89deb13ec25784ed1de91d6e3ed875a8eab1f943aa4f679e3a1f1a3c2c7e50f0a121a7b2c6970d3614e21b3cf2706cd397e22d8e5e9ec7132478c476b8eda1daa3bfc7c10efd3d8633786a69ebf1b9c78f850a9e5f13fc1a58f2e8a0f12b422485069ebb117c2724f5b8aea16d279bc6950f3312f435d47238ec61da43f2879b0e461e6479b81089eb30a146634f578bb238227aac6930d1e14e2773cee702113d4e3ed87d90dc13c6e3b187690fca1e6c39187990212130c2854f1386663c4c78d4f518c2610b2796cf2d0e453d3e212861a9e9b1b4436785389e97117c36786629e931ca4792836488eb116c27a84749e8f116c23a4f3f88b613dc79f4f4589da13ec3b187910fae0d9428686310dc13d0e2a885f088e3116c2384f418f361e6279fc0c508e93cf605a825a9e770e642524f398da60c8a779c59f1de53a962b785511d493cde23e850a9e6b08dc1b34f338d960c4c36f4f318c16183c29c4eff86363bfa797c5ff0dd13bde27f8ef69e5b1f943c84f2b862a1b7a77bc50b0f221f9439187e31ded3c3e27f8f0e9e5338541b18f278f323c963cd87689e470c6c7704ef9897216a435f47819df21e02790c6c51c2a3c6478fc7911e3b1f943f14f1b89fe1a3419986e69e3313fc34683490dcd3c5e26186de9e2b1b9c789c7e30fca1d8c1b14f1186721404787c4ed1dc23bec3ec847b0fb61e4c2854f0d81d21b2c28080cb04a60cf4171875b0fb61c940844f0b8d1a0ccc77d4f09872e0f4a783ce2d0dbd3c163ed87d89e07140419580e902113c063c1879b0fbe1b7a77fc6df1c5a385277ec459094e11ac7178e149df713fc3628ee10dce1f6477cc7db0fcd3bde08484850dcd3bd636f850b1c5b38b43ec4ef38d2214142ca85390da2182c3784ef188b619dc2e585389ddf0cc477782bd06c53bbe28087630eca1f943ed87230fb2385c26486de9ddb199436f4eeb8f361ca2774c7990f361f3a773c3631dcb1c8c3f287629dc7034434e82b29dc31b1436f4edf896a1aea091c03902453b7625984f708e51cd627a837d08e51c1e03187350fa61c1a2bcc57b0af21292760c5cf0c313a86369869d0de538d608c857b1d410a9e08c8e35054e12942bd8ec09c6b04640a182d50d2638d276dc52f0a6602e41304ea38abe3a8a76cc5510be53b5e0f883229dab15642fb4ed3810e1392768c4b909493b3e2e481b69d9b14bc2f84ecb8c8e15442ba817f0b651ede08e87b69d93170c10142258b82089403f81aa9d8f15d40bf8e8a9d8b15bc30c4ec380fe08740d54ec180ba051275fc08303710dee1b583f506f53af63a287178f1e1c5c0454ebb9cd21caa75cc11d0cba097a3bac78f0ee93ade741872a9d6b0474290825e9d6701f40454eb18ae214e2757c07d01253ab61b5846506f13aae03c808a9d5312cc2524ea7877e16d2752c6390b693a8e23786829d4301740a34e358af61292360c0431c691ae635c848f0d811eae3e287aa9d3f170c2f840f581ee03d40124e9d87420fa473747138faa1c4a74dc7430e02394237ec6fd000d3a662ae85f09d2f17442724e9586d6152c232837a9c23045c7084e93880e0ffc272412f822e155c0974e918aba3a3e08b812e871f0db41c74e8d8ade16ca2fcc5bf022601f41fa85f89d17015c0a24e898e261f543a54e878ac204ae08b812a8bf317e40d54e8587ea39942f047b7816a396a382c7050f6d3a0e3e987349d0301f41fa85f903591ce608b80450ac604ba380c7010e7139fe2df81a89cfb17bc73dc5c50b8e139273cc7350fa61d2239fc01b035e098237dc73f0df61d241214e778cba19ea0d3c07d038a069a73ac7370e831f543a0441382e6045c73a812d0a3a147c2094e758012002c0a28527037139ce2e481b88263045c0984e719cd21c42737c36d008a158c1c54e6d86da01142b1838c9cd7045c2ab812a9cd31f4c39f4413828a004c0dc440d882613442064e679c620412732c0931cc71ed4730c78f0e2d397e27b84749cbb1c543b9c7c50ee5396e32e82609cb301f40e980928253045c0944e57822e01142b1812c9cab1ecc397c7c50e5d1e8e38087a30a35394e2e781b88bf3178439f87d30f6117d62fa851f0bf13946089804d043a04ea055c7e50e4502a60548013015519fe32e867e9c9f047407780f304c1393633989489c97012c2b5813a9c9316c40c38e478aa2080a722c0f11c8702242724e4189161224040808509c938fe04185c9037938f61b38e3b8f961f343b345bb803200242af838c8b7316ec28e85b8967f055c0a68b3e99130444087811319110efe1df83b3094938e62e7861a9c6f0c2c1eac6d70daa14e21e7c3d5091a0f3a71ac36d08de157c1c745cd822e158c09845cb8b9a172c2724e338976039a718c0ef01e20092717c7930b271f6c3c045918b2614442c84e2d8fb61e4a23fc48508fe1b9a715c503072e0f74225842e9c530f742044e278da619841304e258b9e06f2711c69d06a9388637387290f361faa70fc1b5037203cc2e88e1d8ba61392182c2f5010e06ea181c30509c60c0a70dc5530b613866163831106c5385e1988e129c2b13ec25384e90a15384e06581089c2301040984e0f816a097a706c10f0245) (q (ReplayFast.packedGroup 6 0x1c527b8c66f1ee1358e0e081d903aa34da0e4c1c9039a358a818c1c103ae2f0a817c041205b1584098502b8982142a1e2cf1f0a110ed61e283b5094915c62b985710949408e225840a9eb3408c8158f591b2540ae137827319b5408e67390231bc11f8e3f1850886b314141ac502989da142a234c37508d13d9e33786c51ece13fa813c6a71dd21422812c00b0371408e1358db09ee33dc47b750218e821d2a76ec331019613ec1b143818702032476e501f8e0a17823f1c7e30f210f2e25c85a90795407612c8680a0373c1436f4e998b923a6280ccf630f21405e2268430a02b0dc4272501386e6102a808c4e90a11403e3398f2aa01b15bc7a6500b8ade154c29c50099e9a1bc2803c5d3011206e2802c0e9068a1b3471050038d0e1a9a795c6cb1e5540063c4877506ed3ffe72e83769ffb16bc35f4ffb89f213927fcc7770e653fde30b86150a713fd62ad838a873f0e7c2524ff38d961c827f8c37308213fbe7e181069fdb02ac0854feb8cde37827f4c5531c361f86294867a8ebf1d7c3f04fe79e82142a7f2c65b0cf53f8e36986f89fc302f40734fdf857e1a9a7e3c39708593ef62c18fc687f317647de83f89fbb01ac0678fca9fb7157c1c64fd9897a16ac16986be9faf0e342ad840e9fab015c0a44e29889a38a27e9c34d0df13f4634886be9f9f1a44378466384b2198a250c48d0942039a7e6c5a50a713f2e25e82d301cd3f262b1838e9f8f0b243544fc58efe1e5a7e1c48308353f0619e80e91f2d3efe1cb84529f53113c7d443ad8ef20eb27dec4c50db53eee09f869f0af93ee634a86be9f6f16bc2d2838a9f6b1b4c3794fb38de61bc419285fb021a10743bf87269e77015479d4fb1890a1a9a1efc3df0a713ebe26484fe9ec702ac78e8e139ec6384a7d6c3e30c1a10b27d5c6c50d0e1b927d0c0831ca53c661a48fa11e31172e2e5842907cd3ea61cb842e9f3b0dd47ce4fa787c2102a3c3c58b0f0e1ea27d2c5590be13e8e1ef84e49f431fac7cfceeb02193e76274866d1c2a38be71784669f3711a42c987930a113e363438f698d8a13fa7a5c57f0d793cbe2af838a9e373da4233468387ba10b233ec6830a4219f277fc3d908353bf62848e2f08d53bc62e5861a9d9f1c0c3c44ec38aaa0e2a2e6c0450b993a061ec84188087010c1c54e7f87fa1392725c6c51e5d39261f08024800f001c38a4e1f8e622cfe73080948fcb1a5435e47db872e0f2a01dc03b007e11ca3eac05309491f4e1c184708f9b19d477847cb9c9216e23e2c5471d011eee2768efe89f713ec78d472389f61c8a3dcc11b1c3d1ebe2748efc8bf3074c2fc47a5850e3e323d0c44f1e95048e2a781228f3f046c767479b82223b0a1bdc54706f51db60aa8b3e8e7f007439f46e782ba392a0d3c113034d143e0898e7e821714040854137822204da27ec4fb0a1d04ee088813a8273044409c41ab822606aa0d6c113035906a608981a886ef0dac1bb437986d60de220dc4fd083511ae22c846a88cf1164233450d89f6143227fc4ff0dcd041e2808106821b140408646e989fe1ba2372c4ff0dc9106627e8418883b13f420e475f8eda1d7a265c79b0995001e3e280068e171f1438547878faa1e1a37ec7d50df91dc63ea87708e5b1f5439644878f9a121a3c7c7cd0f951d4e3e687528dff1f6c37f477b8fb61dea390c7e50e411d663f287588ec31d843dd478d8ec21eba3bbc7610eed03b63c780ec8e3b1e3c38e470d8f1e1c3228dc7d30a351e2e3e987b88e371f4c38d451b8f3e146a3c4c7a50a351e1e3d0851a89971e3426547218f12132a37fc78b0995121e3c3848681db1c8407640078dfe001a7ccc56b027b044409e450789f6141a7cbc0cb02131404084450989f6142270bc5011c2d3e1e25e8f869e7b047479e4edd88b63b7274ac0371d29089608982249d7f046c75f4e8b82323a2a71fc11b1c7d19fe2b0867e9cb7047472d4f958aee38e2713c11d1c4d389608d8e24870f0db41c3438d86da0e32331c45f0cc50c1608d83048177118405d412d822e04b20a3c119028d052608c8148836b046c0da4145823205120a1c1190285050608c814088ef116c23b447388b611ca1f3c37107cd0e261b6838887170db41c5442f8a0610ba1cfc36f073d06f608d81bc836f046c0db41bb823606ea0dcc11b037110c62818430885b140c21644338a0610ca37cc5050df11bc628286f08deb141437a4261823a098212fc11d04bd096e08e825a84bb047412e4e0f823a383a379c5050de51bde28286f69d8f0464763441383ce104a7c9c03f08153e4607981049ecf3d9c3534f8f8a060e5c2524f8d85020a246644f8b877212927c4c7830fbd3c962ab85b48a1713ec28542c385861a243534e3b9c760d823bcc7cd0ef11ca63948f2506bd1f8e3f284ff0fc61b9a77bc2bb0d75388677b847d08f638827c3c69505a21afa234c45908d13e1634886ba8e07001c3c787029ca7046c7294e138a020d247094f8382e22d027a8c501068e384a7a5c3971ea11e0e3cd87828efb1f943be4e73823639ca3e0c6b71e963bca39ac45b0e691efe3e087be9f03124425186ba9eff04d414b4ee78a023b9a7b8c6a70fb33dc43ec4f7d86c63b947814f7b9e0a1d92710c4ff1c413de67b486a69e2b13fc78a4ea18a0a3a827bbc3dd09c93dd6362866f1de93dce34384af1ebf) (ReplayFast.packedGroup 6 0x3c6a88bcb3b096e3cbc79f51159b8237241fa8be4a2272f4c2328b889a3b34740ef81c51a8134766b581d31a39444606680baa21f047408c82b4a21b125422f897784c20ad237fc32b12ed01a622c84ef0dfd019e033800100d11a96352847b0d51442e34384f30cde0c6c77d4f1b9e361aa27f9c0e91fe5205e40a88170049440e258909aa1bb1a7434b825ea13713cc1ba8f789f1313cc33683751e663e24233446989de11a24bbc327065a25da72ac1e51ca93e760ab909a9e3312b47ce45cb89a2172a667c0cb1e311eee33987ba867f1724667433386660cfa859c34b21b9286e50d90b2a12307148484efd89d23bf2857c281215d07260e081c8a1fb14148815073807a41ca0dac08303693e9e27c8fa68f4314143d04123821e048a1bdc03306f53e6e25384e91f35388636283391c411d76171875d0eb63bac3f390fca2133d2408546f58d361a5c7a68f310de93aa622d8ea8a20f10f41c98418a20b13942e5c0850b95440e22e836f097a1a442525101891e0ad2780c6731e012d6627c8b58967713dc59d50ff9e0a3b82646c36d0a6a148c25b867b08e12d661b6837108212d268388c6d04ca30c23b6c185025907860f08b590eda32340b08b48a1fb03a41a290fb89fe1216242810885fb0bf42724fcd8a0a11741b78cd78d3a335a59dc4b7167533c65e48be3038e2ee25acc1e116b232c40a88cf087970db41b783ca9b6f12d427b84729b1f12d42394d85897a11741b7869519af03442524ccf83d617ca661ccc319ae333c1358db699af09941318cd69987330c6c282771b1d1f6e441887d06ea225a2e2d08d0bde171437842e1889e1f6a16fc2e109920b7a371c59b1f991b7636e84c10dc543e62ed8634a1ef047408d830aa133013484c46e782221b9a87acad503962a62879c57502852c360f28b0ca1e32b7454c81c515a943be2ab818d007a04b2873c18121cd43b63868730a14b071485250eb8aee051a54dca9b132143a61a289f68bf3151c2fc50e78aea01440a350e58b7e06aa50dd0cf14360d2c1a18978943714144c883411435438e2bb8142a1b7015c0a050cfa19e436a870c34b1435437e2de85e0a1bb0ce41a489d0a1b7141486d89e30672257a86dc50506560cb44b450d980a2051257ec05102812b660288ac38aea051254fc04900c108b654f8ac3042e08b2561cac315ad2a7e54f8afd042a2b6286bc33906660cb44b550d58e2e1cc285fc4ad20310cfe1a4833f12f142ce28289dd12c20d144f54abf809642fa54dc33d143508b61168229153642cc55f4ac38432084c54e90b31585434e0be90d180a215dc0a24221844201fc0d550cf8a0a0cdc19a832913054336025813ca1970eac2c650c98b8206aa863c629218b15a42c650c3809a08ac85f50c1843e42fa84bc005212d42fe2b6813aa17b179429c50bb81063892808c4a720213cb6796810ca17316343c6873ca16f01fc1059021a04208fa85ac5771d1542ce281808300ae02b2858c4bd0d7d42be13c827d19b142b601983771cba0232855c02b1c1942a602e8057085d429e2e481eb1d7d39562a490a31caa1782827c569209d429603e909ea09f150c82790a29e9f170c2bb863b1e9d428e0188e0ca1430ef4737509f8b8208341219021a04206aa84dc04d213542761218e89011d426e2b590998422090c84bce790275425628885150bc1424e3bb870ea12301f410381aa98b3424462c828319714246136826b184d32fe30186e888370e4c21e841a883b1804220841c98bf09f41338ca4985f30bc62f827d197d30be1328267185d423e05b82ab04bd42362e185eea11731f4670827d1b854226308839b0859421e27a83dd089a179c1c18408a10b0f0c2aa803f0719420e2a885590d6d41b6256843d0a113f1625684fc890711e424185091e5a04223f4c4f9020917f622085fd0fd21b9423d84810a123f1420c47e98fd21fac3bf8f41083211e42844cf7895a11243f14c8b807e15541e1838a968717242ae81ef0be52cf60f7906c9677031423941e183c2058c0ab816f1675078659e816902a62d0a0eac1d503c2359259ecc8b1679078665b81e117a907560ea8cdb03ae2fb20eac1d503b62e9a5a2ccf702d2054c5a24cf799ee05445b040818102028a840c01700323d9201ac035007200c45c54efd894e3bf283fcbed039634f283ecd5b1ac209a413382651afa315c8178cb6a0f709cc6435079996e2e9c0ef8ce4a0ef34fc6b481c517e141d62e781b6991705746455073830a04a2824d04912e941c68389073198a0a04612507384fe09f463150719b0e31641448cb8a0df41bc5cb81c1178d41be0e581c51949324e5db8d1503ae324a836c55d02553f562bb8fd4a0d740cc70650698dea1bdc34d8f4ca0cf13ac284506589d6111c28450638ca61094327506180820114239505f868e02740865019a032142a82ec65d20b7156433d505984ba198432f86f2a0af19ec2af84728e6b12cc39a50559eca1bda1cac3951d9d414e36586dea0a3148412e504f8b1a41363c687329e1b0c54786504b8ce61eba824c25313013fe67fc8376a08f1634822c06320871c343d65041884a114a81fc3d908393de63368f7908cd40f6077903b87ce139281cc0ef04b53bd633786cb062a3bd27b8c4ed1ee140de26587de9e033c04235503597a6072c69150338e5e))) (q (ReplayFast.packedGroup 6 0xe5c7d68f5d0bce0dfc7144f5d8a720f547ae518d845e194a05dc257017529162248a44945b1104516517b873612928b0c12119a51bd637a86f2948b10f452251378ab60e3a893c0f321ed3f4e34e8fd2a21708ec1b250f98e460d92874c44909f9426e0688352a04f11cc7978f469fcf3f9c3b45013808204a27f9c3350672276a7f6c0cb066204327ebc11d02320ae24e7c331139d27ee19c89fa943b447c50e47c782aa2afa2c1c23d0b061a9214ac2c7095e0cc476e87c704de0a52181c11d02360c0a7dec041144d3ec619a8f349f2738ec4684f898cde44da7bfc0cb068e3dfa7bcc55b0ab211c23e8ca37069627920d0c0e90d9606823c1cf410f061424233843520251e067b284a4860b1724182475f9f1a1e043e843179c5a41b2172c4f909c23e4c71841a18682068418b85db05ca1d7c3704f6d8bae33c40e981df1a2d38ee18f8e3a87f313cc1fc4f679fae102a7a4c4f10cda3cca79fce630bc1273e19a89ce9e4f46343c94eff8ed60d9271dc5db0db9386602b80a282133d240844dbd866a027411b91088fb312bc81447d189e23db21bec37d167512c62588f668f9f124c27246a59c761a923e4c7230f0b08dc1b247579e4e40a21d6c3ad0f290a5634480cb052a1d5c7a08eeb0f091f1e8c387c70f9e02ac7a087859c2e130c28546a98bd6103a353c4af204d18067f687628a030c6c33782c706c61d9c3c78501224e130c773450188fa3ec2277c23b21f1108621084a488b308f41b443d788723bfa1e8c4af05823b721c8c61301110e0611b88e886930d2487442c389ee031408242978076039a044c69d069a3f8a034c91f01122514255866d0702231c165806911fa1a2419880cb05861f1c3aa8297026a23aa034c381118e0224277910b128a247c0348ea1121d01a633684ab08b213cc0348f330f921f5c7de8ff3129a0f5c1ec87a112790e0604489450cda12ac22c84f309de12ec48f910b0a0201cc1c088fd0d120b0406586a71ef21f1c1b9878507220f442bf85ad0fb225321c0c9450cda1f4470c890e8113247c30088c7059613bc88583e90112467447e408989763cfc3508b3b0abe19ec32e8807100a455c7b28fe50cca0e0427b845b0a0a03448b08f8f1c6240f470c84e5004a243c044834d0619180627780c5233623f4065891f06620b048bd45878ab60e1a277c92d123e180446382cb0b0e1aa44a2866d09dd1aa649684b109ee12dc0628f3f0cca1aa43e48f052332243c0798105061e0c8436e85df11b5180649684b1123e442c30089451f12243c3e8909b11f91f464a2866d0d420b341a688eb0cfa0cd41638dbc8c0324b4258891f07d213dc25b80c51e7e445c332803b234223f434482c106621a9c3e487d11e0a1dac8cc890f01e6180408251a181a20b34073519f869e1bca8cec331019645ea8cdc0d100e60b34719519989e63cca885c91f221625428c8cd9718ee09c466e4e19858e03a419583111c3211f47734e19865603a416383111c323b9c8c88766a32f1c0438a4e3d9c7a1a9a7bdcf331ef60d8a8cac3d509c9426e34482c12135464e19c8f8ca3231e3c7d8518f86361b72885c33922153a06190810489031204740518d9e0a1b7218cc23b06320da28c5c34b11c9449689287c8a3131a7437849eb868227aa721ce430f71461e34482c10d4d46162a885b0a3071b9c0258706a2ef134c8bb518189e60c742ef83631dce3d4e3b284c91ea545f619c917ca2ff0cd419889d8a2fb0cd44fa517b89e6449a4f3ca550696279a300c30f06c510ee21d809d0c0103c6712916301e213928bcc5250a6e19ea8bbc4e3020945d61a089e6a2e7147c2f481bd03fd1f8628e87e098b331646648d7f04e2319a8acc51d22b145c606882b680d3140407486cb00d145be0f585f4a2db013c05147e79ece1f9c13c90fea2d72af4555827115c53f260228fc8a2d3010474745b9879216e28b3c0b504c145960a0814300b615e28b1c089037945861cc8ea8a2bf045c08d81faa2bb09ac668515b8b0237e2761c3bb1d853db62558f6c8b8f156c2e385eea2b3149c2f751578a3e14bc33d5155a28e416a8a9c65b0db2147c7f2515183ea17d28a7cdb9050633428a6c529028944ae0ca912b03390aae15682ab0949122e24584e4a297197489a51498ab2156c23b51478a4214bc2f74ff38a023fca52fc4ab0962297a833c43920cd44fe2ae8130835f06bc1844a278ac23a3a4efca27068a0d2c4ef4a27a27e289a7b3c6871ecd451627b84e4a287140c1cb8ea8a28313dc78dd0571cbd13be2c384ef06ea3c6a89fc34113e944f67168f2aa26344c43eb47e386861f8a89dc5e30a7144e626f86f09f7f0f447df83cea26f1e3c7efc6891fbd0fae028807480d33c142c984f3095619b423383eb00d138be22183751c5e142289ac5610cf544ce27b87b8a2633c747c6512f89ee3e42896c45708590fae1f586daa25701440a45129888624ba88fc66521af12dc79f47d9863619bc88f87d90d4927ee198832b13f51bfe86b86ff1305449e18d83631dce1d9426491259e0a0c6c33786dea07f0d847bd86dc9e770f9479d80a28c03180481f51239ef60d92890c0090016028a064c3391dce132478a40c381860324012511f8cde176436e511d8b32168c7a6511b9966072469051198376147c098503d8036118481e4f1b8956) (q (ReplayFast.packedGroup 6 0x1a5416886bb0cca21cc25e831f0d2a0b4435d8f870aa60eb4490891d1c9623921d6c0d1221e03cc27c845b16760db448d85031eee15c41ea431f8d8a0c7c19c83ad0f761b1427688fb128e24ec3468ccf19ee025c715892a863f0c7c47a8f2112390c7e36284ed018a0df44ff91bf11a214343c887931ec63c1418f8a0288ff1b1449183ad09fd106e77f879c875b435c1c9c66510e50c7627686c51466239471084c70bfa23b2064c29501920c741c987eb12a90e4e4aa84bd0d2a0b441c986bb0cca24944a5847f07590c7606480d101e613e414a831d083612f434a82d11f0e0e4c7ec8ef9221e1aec2ca859f0cca407415a814520be014452e891b01ce40a4507847f817a1eba20dc29501920c7436280f309f220b443787931e0a22442768a4f13ca106a18ec0d1063a12f434a82d11f0e0e4c7ec86bb0b2a167c332901d056a05148ee80511fc21eba18ec6c501e60c7423f84ff8f76252223fc4ed149e479c85f431d89da03cc27c846321ae03148ed86650a1a04143c9830f21fd032607984f9052a11fc06489551072249427f831d064227fc1ab80db0606417c4a144ff9c2a252a18ec0f309f21e743b5894307ba113430689db101a237c407831d23460d942cf85e7231903260798e1308c6435c062837d0cca032223fc0f309f20a5451789c9097a20e4432847f064227fc1ab91ab01b6477a23fc3390d8a11fc70a84fe88ff0ce43628791141e02ac78e8f63094e1ba423f8ef70bf6043418e8097202e270a4e4ca2f0d8a03cc27c882d23a221bc448c7bb141d21be70a90291126224453684ad232520b607984f908c6435c0628c8d0cca27fc4378f11063a27244169086945f28bc41c8a40945f13b44808f21203212b44a4837d12612806085810d099211fa3f5c2d10d2a034488784bd01e613e44a183dd089a183421791a30b3e179c35e855f1c5113fe814847d08f612b427f87eb1dd624ec08683dd1401283e19c86c50f2202ac78e847f0dd224ec08685fb235d279605e904a883719cc8ea43ad85a21a5406884ed097a27fc073831b129638543c887930f3a1df4782876b075a16ac03986bd0cca1b7c262919d083624ca1d6c8df119208e4162836887270b4434a80d1221e12f407984f908c6435c59d80c506fa19941b6837301ce421c02f831712360c6c7888942862f13b418b8873232a14343c887931e0a0c6c36f919d1fdd0c5e27691b9062e465451b850d095a0e4c1d6431789da28cc770831713c9280604b893b1f5224aa432c4ed145e23d4790886510ce3eb450049ff81e60c843f4483989da03cc27c90d7167603141be866506da47ac41c88731dde21148438a0e90e70c6c788483981e613e441c887309da03cc27c8f630fae46e452348399072421c4ff51eb88c603268dc80c8a35724ec79088f89c2729044a58e131c29276e198833513b5290651988e91e422382517ca2f1481384e7098790a17f385448e4a5d895a129c52e4a2f9e4227fa500ca01217e28ba064c4ed23d640a4286906d08fa11ec8d59195122e0af406451eb89da1e4c7828ee1124a47a67778902a0370af476e4f4b888213ba18cc23b0bb638ec18c86370cca0aec7a54eef86363bba7afcee706c6132480d87649def3c4433283391ebe13ec3428ef706c540ae2b0868089f70ce43b1876909f63c747a0902b08fd3c4e362831b057a3c4a8f3d04b0ce61e4c05e8f0523ab46e4770431f863e47528f2c6930d7d478e3398e3aa3c313b42538f00a3a70b9c15b441d8ab21a02083c77d0156027408384c70839292636286e0948f474c3328ee110e721cc8438a4890df21bc5279087148d477e181905ea3bb252c4748a33869628ca8edc43d12921cd44985195887a46544a551ab887a46ac47d51d988c2117c12f510b863a442a8ebc7cd23a53c7e28286d3202a103c205855b1eb9392e70a8f1f1c953f7e04e8fde94671b1465f8a330fd611f47d3cf41205128ce5198cbe9f3f19947884a459f4e030a519c7eb013a3e7a516ca2d148a28ca516c449145947562ed86e0a3a712d423a51d1940a29647908a4ea0bf140c1ee844d211218342178f5d0b3e179c35c855f0811384e78e80ab23a2032c709905f11e1474648188e10d8a0d2c65f51cf89da14328c9cfad210e2982306c6d70c1a1f3a217c019003e0dbc051842e8f9f140c1ee844d0f9e1a0a240c43909013f7e19a810c93ef0d044fb42959fbe12bc81482951dea1e4478e9193239223844788ea111c53f7e33784af20521e543c787931e0a1e4478e84ed11ca3dbc7ef890511ea47347508924a39b0d2c7c651cb888224ea8e4c3350a01405622e9014a38f13b437051c5817a3a028dfd1bf122d470e208840d07ba11528e0cca319ca074c5d3406b80d646828dfc449124146f62768ee0a377157c20851b9861e1fa28dbc3dd08613a060798e80a36b38b437051b3866a2382233c4e908cd273e19589cea3630f743e784329ec30b1c7b051af812e405e1ee9016a10f116c28183dd089a42248434f778a063dda7f7c77d015613242628fee9fe336ec6e481d11a653e6e27c80bd1fe23e6a8d6c7710f513e2625790291f121e528d5c73511ed0b961728104a35313b47b751a787ba112c7e351a587ba185c7ae51a38a0642247ae519d813a23c28cac7351265421e84391949f5b11341ee90890a06) (ReplayFast.packedGroup 6 0x9cc638428385120a0c1388d909407189486f4a018c46437a478c02d11e2018a39ec73d0e8e27ee09d80050355279604e80cb0219276e3098f652011272614c825a9387270c13e82711b11270e637826518c9254e0a8816119e9250e7df8456928325044a18c3304da331a4a1c28304d631924a0ccdb18e609c46c9493f96e60ea46ea493b8aa61aac33d492b91da08f447249298c5218bc70348f987ea395218ac31523c123c6876812291c315041d4806721260dda46cc7df1e824042465cd691a0a055c0aa814d1bc62dd44018cdc917b197412e46a989f20f7422686a891230124439c02900c521be29e856b075618b42c646e58a821b9c1bb87710e6d180e3018cc51b2209dc6c346038c0633641328db88c07098c8ae4475896e13d482b847489033c743be860309021b92218c42d08620e7405148659ca6004c0a248398d02363c33d482d83da0bbc3e2826100364462401c03d025d1f0e2f08b3f0f691ef60b190a289fb0134108813a806b00d427e8b85006e2e7227ec02f006630b225fcc2704ea334220cc7bd0f861df47a0850d09fa12fc23c84188feb321c6e6827d19cd1fc622d845f0d011fbe1978f348fd73a8434e81bd0ba21bc23e9c6d30de11f3e35985530fc216da3e2c00d00160bbc0f681bb0a5e09823c2c0290a7a0fd437fc3a906ed1b7617c8e248d930aa47ea46c783de44fa346c25b04ba005429481488cc7319c6368285184d18363488fd88bcf3c0423d8efa8ba7172475f45cb895e3dc22e3c05102fa0512085c0e90656042a263c339098d13fe068869509fd141e15e835e89ff0b4488744ef80e21152263cf1d01562802262c677096a1f4a23fc9fb0dfd11a627085ca88cf129c23343ad8d32198a1cac4af14bd0c7e1ff85c6863312a42344257a19e286a09ac5d322c5041e2768e208193044c3e240c189da44f481440bf8cba1a0204dc50523490266064829508fe1a4427c80f30a0a1b4c80a84ed020e0c7c068834d1fa60b447eb85fb1dc60adc12c857704ae02641ee8f770c2a3fdc78f84350a1a1e743cb876b0f7e13bc04d84ff11960c6c19a87848137116c47488d9066a0c6c1908aee8133095c06486d3063e3f4c14a813508fe1a441a680d105a20adc2bb85fb1fae041c27684bd09f203cc28290151f2a0c2418780ff0642475c26387910f260c643be85931e0a129c1d688d70fde1fc422087bb209619cc7f784c50d921b1c05f80c108ce1b7404c809b0832151c1ca44c78a1a38548e543ad8bb619cc36e43198f2e1efc3ce876b0f263c1449d88d908820c6212bc31f01920d3414a813508fe0b44771825704b21a4406882b71fae1b4c7e9810709f203cc2829015075a0f747bb8ff708b623b44a383350ce62bfc2ac91ba875b0c6c2bb85fb097a13e407990151f2a24fc18480ff23ae039c4a38051094e38543dd86730f221e4c262877d0b263c1488384670dba24bc1b985d700e23924208431f820e13b40648295026a11fc34886d301e613e418f83dd1eee116c26385e70c2a185c1d6850d1c2a10d44018f1e875b0c7c34885e70a0e185427c80f30da63ddc22f84bd0a0a40543c8879d01561dac1d682371f620d9456d82bb061e093c35f90f70dc5179e27680f309f23f8c2f3832508fa032c81488e10f3a08dc30644c789f203cc06486d3026a041c18f8f7708b623fc2fe8946863f13b4263831f0a0f0cc48d944c789da23fc19884c6863f0c7c2868e150a0e110449d837d12510c7e3c8879d01561dac1d68237063d0eb627688e11c2e0eb426487bb11d1131e49f88ff11da032c04e810d01561e4470a906d128e0df4497410781920a5409a847f0d221b4c28280f309f2248408380d1069a3f4c16882b7098e3ddc22d891d1c2a412c3398793017a3c144ff8f92898f15dc49087fb09da13e4079901512363e5422083090a1a03fc190879323ae234478291e31239041e09a89210ff613b4064829508fe1a4425e84f901e61414369901511ea032c083891b07ba3ddc22d845f123a38543c880ab0bce3fdc4728347021a025c71591bf21062c2c7cd85db098d179e36985051fc60c942f3410789da11042868791020e23922f3cf77092646c43418097086a179a306c76b063d179e796850c89ff27fc2f68f9a88ff3a84276890112460eb42fe8948826b13b427c80f301921b4c18e8505202a04d423f84bd0d223f3c7ec8ea10de6183c19285e70c1a13fc47c460d89da0c6c77782bd0cca19cc76e86b7095a16a449544ff917a23ec470831b0f7608d404e84fe8bcf435c33287cd1dde1fd227fc4c9221111fe09a80c9052a3a8427684f901e61b4c18e89011282032c19883ad129238543c880ab021a027447743ada1ae1994777431d8c261f3a09ac0c90da60c5c3488fcf1fb23a843078613028602a447a891b11ca230404e8135181d0c5e14a892281930a54064847f097a0c7407984f9124a179c34a82d11f0e1aec2a98665062e1a0422f86d51eee254c4a1894b11e20c6c3dd84c91b790c5e06884ed01e6118c59d80c506fa0dcc073805f062e0eb481484ad12650eb622d80f309f21e4c78284ff0759179e49285e71206252c2fece150f2202ac70b84c90f75179e27690d70cca47a227fc9430d863dda263c9ff11a111fe18e8954875b435c332831b0dbd0c7e18d8364863b0c7423f84bd063e)))) (q (q (ReplayFast.packedGroup 6 0x2e6240ecb6902a2334a405d07b18651fe63378a688fdb32141388dac8efb1524855475b9c1a144427e45fd848239e409c443b935219b44d74437931219b44c74419888210647a543cb8efa21ac3be84370fda0f2c034887f1692226c19c8500886f1d6c3be885487b313c43fc43cb8efa202c3ad85fd10aa207444d888d069a20c441188430196027443586d30d222d2443f83d91fbe1c9c3bf843b11323ecc21a8437079621da446c77d0eb62154405881d1cba226a40ec77d10d61df441185fd06720db440e8b3b1119207636284f10ce63c8c3eb8f1d197e20c23fcc31b10391df63fc877c90031a443e9477d900217f421c83d90ffa1fb48e7879101561df43f9809d1f863f7a3fcc7ed0ff217f43f98a331692203a3fcc75b0ff12e6e27a8d8e96931b4c282837108ba03cc7fd47e38d0e12bc36687e2911719b444b488989763322443cce51802072c6a64885894e38ba25fcb4920e209a413984be90c7346c6558c99038a2e6a142c603107e0a140d7483f8c0609ec0d7475b8ffa1d6c403481d8ce63c2a3adc6cb062613b43f6832b01d21c96391872506c611f481487910f261d6440e472589da0c4c365832b01d23b9c78187250eb6207678282e304d23cca204c36d06e213e420445fd910e17f44448295103917f61b68b3b110a218c22e836f097a40344458cc9107e17f440e500d86da2cec442886319a31b143dd4b49a0e22d24133827119a1200e0c68802a003136c26b84a49a3740040eb81cb1a3540065e581c1177528a61958a289ffb07cc7434fef8bd244ea311c5bd0c453f9e73d8f429d5b14fc1d48eac9fc7158405f4fe183ce1db27ebc189144d3f4e2df909091b313b446c900e9f7f07d40384bb997922e640e08bb89f733d048e74fb5a05211ec7b44fafa0a23a3a7d6d061205923ee15e88fa91a7235422188d29c3b38741864fa983022b627d3c08522d911ae278846a9f471a4c2ca86be8dff12d47dc44a9805a1bfa235c4a908d527961a389e4948f1a44523900d0de53e6e348868921610d7e074835e9f2f0a7c8714f9389ea421a300c44f1f8d0d7e300835e9eff154431c85f09efb01241d48063208616427b8c2e704b93d8e10e804d1ca2027c38e873a8c4f15041d2862706ee46b42c445f38b8618f42f9471f8ad216343d38e83043e1b9a311c6230ada105c05086090ec21c7a2eec15d0ad60ea401685470dca1b9c2ee90b89e6b06fc0944ead806e3ab2796c1bf0b9904f6025856b02ba04f2790c1bf007a04a278fc1bf20e53c060bf8f5a9db3191c76c476d807a1db277fc03f1fe93bee297855906461a0427b80f31cf53bde2b081bf096a04c427b90609ddf0fc44934eeba35a1642772c52f0bed3b76708902d0d0220e423690609da319841304eb7a22e0e2274dc0c5096e039a3e0c6910f811d5e189875706c939763488fb49c9b08d41af4e4b849e079c0cc4e4989e212a47804e299e561f5c3ef80ab1e823c0c710c47d2051385e25c8f8e8dff150437f49fb8ada170410f89fa8f373a0c7348e510a2a1e6a709c1910b69383e14a80689b7b15442f74db98d1219326c8cddf1a7a087c68148e9862623a26c3c69505a212f47c386bb0aa602fa6bfd1d91c1e198427249f986620cac4fc4d198b7e01f40498cf79ce206aa66cc45f04c129a63398a68992f19bc64b49cf8cde19cc4d5495d939e33644b5832912b93366193832f12bd335e1478c2c99ab39740494ccf875242b2664c50519ad1f5606787d4998b0fd48564cb983a63242654ce4d0ce20e02527c66f0ce6293a64bc673112529ce337867314e527464ee8961067a2742646c0d1069d16ce2da85b30d2a3b420e4cc8d1ac6072468c4c8d995233540e38c9698db36ec66d814f1a051e9632086888d4737843518dda8cc7198c3d2914e850b0a1465c426f84de180a0d7c1af04d209fc65d41af999209cc6bf4071830e39aa036c06d00e2009407a81ae925724ac45d4c67897a0b4c7fe4c6381ca035c2524c2d8056433475b8e0c984f03cc17b8e42967f07cc83942a7854e459257fc54903ca428a4e5c5df0bb2272a4a5c0d105652526223850c928b14742ba86810d7924767d387de8ebb05fc56143938d9a03a41a2875c870324741c08393129522c67f38364870322c44a283811291251e1988500926b3e8c29c490d80ba051247dc32f06be3b944f246899de61b3c7e745cb8d12172a474c23706520d92462c45f1fed116616284588eab3f04365831301563d121c0c94511620e0447d8aff013224d4275833101960af418d8ee71dba0d8c264847b0ec61d943aa8f0511d21b847bf85d9118a18344a3438187020cd44744381928a0e04750890c870303a418884ed0e460d8c1b282c5118a18341c0894695ff22c419880cb057a2434577c3111ef90e4e577894511620e4c4a4c29512912bbe78988fa87271a544a282d10f320e4c45844fb8ec613ec3918f1d08f63eba394c2bd0e523e5a01dc03b204d29b62a886b894bf0dac8004a5d9d361e6a523c6910ded29062ba8e8a871b15541c642218b7e08821c3c3bb070d28be24882a5145d0a9e15282a6946f01f42df81ac945f38d40a3805b0949286e2b6814d21310a0e0f790ee84db09b41418a0f050a09ac631426d943609b466c8275197509b613682871989286e6128c2904de30c2507c28318b6) (q (ReplayFast.packedGroup 6 0x40407c901504d6019412784e309b203743c08285830e06442a9826f84de0a12271c5030da6139424a87d284d7026c07c810100ca093c0c38191049a02a42818f6b085215bc21784e30ada1bb430a84e5224e3d742a885530406020c36e883f050a09ac55a456d8c323b0476444e39ed610bc0548429013603e4080824f030e06441268503069e0d545b790bb01a21bb4101910f09ca1544462409b80ca093c0c3819109c6026c1ab919b1fd20bf2271c24f0322064c2508187049a02a42d285af1fba020405187e90106021422b8203211a10b204dc24f030e06440c9824d0136169c71984a3191a01544ff80a301061714101409b849e061c04d8fe904d9026e04d824d05f2138c12689ff08ae093c0c88193094202a421684d11d01026e127819103261284054856d0136134427c912c813715b48908b6f01520a3c04d859c8b77470c22b459d8fd2115c89c84308adb09342b790bb0f95138e2b787ca85fb198c857827704f630c2147c013003a007c733406585fa138c14782fd00ca0b5c1aa856d0152140c2b786ed0b761392147c59d05fa0a3c1278187049a13e4101908d09c516ee127819100ca0b5c1a7835501a20bf414781870326093404080f900b2080c2dd8e3323091676147824f030e391c12642fd80ca0b5c1a7824f03223b1c5194065851e093c0c9814b049a06fc76380650b3a2b0456782fd14f5167603285fb09c70a3c1278187049a080c2a8856d0322064c05485030136138c2ce842d151a040473e4a8d8aa2115c6de914722b212ec07385330a6232348478e368b3b140c2ce8e7c89c715b4147824f030e0934101809b0aa202a428184f90bca1fa47bb81ad06de0e6c02c80a3003a3d747a68354835b469c126850301ba035425285711b1e1f2a04dc4e301e6283a032c065069e0a341aa828f1c5e093c0c38193029609340df8ec70152080c2a8809b085615bc0d68a7b0b7622242d845bb897a33220d6cd3d00560a340d685130a2a42ac6168731175a398475941ad80561a741468ae50a22153c2a685bb15be06b439b8745219a39840458bac8b773dac217856f0a0601dc03e80a3151a2f9c5f5801700aa0efc2dd8e1b0cea3fda572d0ab0e5639a40d6857380fa2fb204dcd3916e234045f4807d15be1cdc86685110a2a42ac75d81ac80cb093c0c9806514f62dc47b5842f0ada0a3c1278187049a02a4281820301e615bc2a885c30c321b4c89384e50a7213e48a340658ada0a3c127818703220934054850304061544079857300ca13e42f28ae50c322d24369912701350196126828f049e061c10180a9037e052c717856d00563b1c57883a1164a34e46808be900fa012c56f870900c92c962a8908c95e3093c1268191030e080c2a8819308ae4234079850315ca10b42cec101094115ce281856f0ae61674572842d080a115a572caf109ca0bec661456d851e38bc76380a909be0f7420f83e50852028c0048047049e061c0c88193029609342b682d7141f0d3c8c4835485fb170410f82fd1cea2afa2b6c1bf0406283c572856d0e122c945a390c116a12c96015806095cb375c69c8b7117d201f456f870910e60e841d38ff51ba52b7e39687412156144c0d64a0f8e6e1cec396870d024615b45b88be91ba621cc1d08ff48adb1d042b68b4716a2170417e456d8e5a048c3a090ab0a2615342b681ad05fa01f45d6456d9a7634d43608d2f04fa30f217ec21f03510a3e717824f030e06440c9814b049a06fc76380a903d6283c17e8adf026a10a417c828f1b6a09946c6428f8a9215b457f8ae50e560fcc741828e8adb2eb45928be917c22f5c2b68cd695cb152457f872b0e663a0c382828f1402330a147cdd719fe36cc5b68d8b0ada0a3c8664adf810610c436e8e9915be099457242fd941e020c0518055008e093489081eb1c5e093c0c88193029606fc054841f16d6112c17e841096d73b0c5b54b6f9c460d3a5b5c45707422dac01580650e121cb409188551ba12dae5b58b6f164a0fd44354a0f8106028c02a824f0322064c05484d1141e10c427c81011c66115a507c4cf0106028c02a80591c5e02a4281856f0dba3b0437784a5020212f425d8e1b141d3a6628184291cf308ac85d450f826e39d42874e2f849e061c66d46238b82087c3114d8f8d2a1a441ab4623957e39d40d542fd9d360e32115c2ff05f90136026822b00f2188a34cc6991d611a36154868c9a2f23ac11b894c992b444c5e64bb99772345c65381c51929345e0eb81cb1a2d0f1627684af078a3eaa68dc3a906f13336321904089f70ce427d4a2f894628ba4e8c95d13a11b9601686e491c300b4470486b807221aa54fc029153d32fe041916c8b970afc2e547bd83ae1ef2442c4eb110928ce2308a328193074c0644843838e210a64cc1ef1d312e662e18f7e94d30a647b8493b8cb224ea217c371085d11a626c84688f0700f47eb430583e20c12262c4f50989026e30a809a8b07129c3c140f18b9e03c2165c2cb0b0528ce24b910c819316fc064442f885e0f2a4d4c4ad21d10d2619c83489137060486c48998d2615d4858488d81d213b418990f8875b1b541d6487f9876072c5c4487789f213dc1c7486b8a9e3fe409148558a923832421c20b00fe4392047c08f20662bfa047c03107e6023a05cc2f10172396a418c27104ea339a411cccd03be) (ReplayFast.packedGroup 6 0x10bc04d80a90de21f4c26f86cf1c4e0d3c646842d08620e6c00e8f4d06be19347f7855d0ab2092419182cd04dd0d7e126824f059a049c15a817d1d36128433e80ff04dd0b266c787d31f0e0d3a064c05900aa02a430986ef049e0a1406482d321610a1625d80731e11032605480590c26093421591210192116c88b80c5096e27fc664834e819302a4214912107de0164064834d0152184c1268321049e1bbc30a86ed0c2e10ac214842f00aa44842818eb7050a133c631867d059219f41c78ca906be0e9470244b1a14e451c249c25f06150a16190912701e613947ae91d9024e0c2c33e90a70ac9032605480590c26093c215842900aa44841a782cd07de3adc14280c91b850fbe27c8f66850b02a42819121085201643768613049e0d3c1668c8d0856185c1f790bb049a015475b82850bae124c2448a3301ce05cc07f8202892712c42728103092512c607d8493819219f41644285a2423adc02c80a90856185c1a78613049e0b341f7824d00aa0a140fa80c903321b245828cc901ba30ba1f7c0e30b8e28cc66440c9871e0fbc5848bfd1992038c06443ef87560e945818b7701c633221c7c38d14c6299414a8998871b249c223892c850b37ec7008df5074a0a1449342ff893e1bbc21642fd85a6363c35f42ada2420bec17682b5051e3862135c28517ee37bc1f98df481932dec6f88df9010b0e9c777405986ae034402a8f8700b20d5421791210152140c0798085023a0aa417c82e704b20bec15682fd1d3609ac08080dd1e120e3415584d901923d9c75b40c9823a0b5c064814b033219fc1af8b0914fa0bfc47040c9952a1364124824f0c3e42247f78b0b06be0324569438d8a06124c21384e484d70d5c068805901520d5402a8f87010a04741738259055a0bf474d80f3224238cc08284f904d50bf62179121009e038c06c8e672282133c33e8f8f00ea061417e408586aa03cc1ab80d100b201540548503035a06c41c6838f22da03640428e8109ca092424a817d05690e3e07980d10a06039c07f830b0106429c70c82b5092a3ddc88287b90c9a392a1c6c35506ae01640d881ad01a201547c391210152137c176826d018a03647848f6704d719f475b835f05fe09aa1afc67d195237da17fc2ff07e20b2217fcbe517da09ec60242c99b86376413d8dfc850b0a146fd83f118010a161f783f517f109b689080e7051e45b20d8c1ad01a2448424780dd056a386472082ed051d06b607980d109a6040c080830b010632fc70c910101cd01661ab83550152140c14c82a301e60b3406d824906423a0426784d318c60c2c02c80830145019633e826c80ab02a402a864b0c8e019407cc3dd09f2103a032c0a900aa191c325864103620a1407c859f0b2a363c032834f05a21e6207cc0a900aa192c320864703620a1407c8249224206b42bf832505fe0e3c1af8321069e0d548c484df0c020b221afc0a900aa192c320864703620a1407c8249224204bc1af820301b6020c137843105f204d21afc26d05fa0a6416a42ff8c8e192c2bf83250b42155416442fd8cc60bf48578c2904fe31c2164c22f19520b2417f838106ea266c4ab8985058a0c6c35242ff9c1e0e04164837512610b266f98ded07e62fd2142c0550c9610bc2a9867d0d0214dc3d28355050a0d5a0d8d1210a06116c88b90d70976180449d8f3a835b06b405480550c8e192c32081b10b52165c2d0867d00c906c605480550c8e192c32080f90492448409781ad01360c840d88801069a1f4c33e82d521ba09be13781af0c0506c60d680a900aa191c325864101f209241908325059106b605480550c8244841a78355051a462426f8601222e0154320864b0c8e4484054832501f204bc12481ad064206c4164c357050a09ac51f8a3d137228ac16484b0850b0154320864b0c8e3b1c054859f0b2a363c032901d0d66034415a426b8cfa1fe418d8de0836320041a689fd141625c48e489d2835b0154325842f0c82191c763809b015208bc1928097069e0d545b7918909be1b3c713843101a2007404182b51de6080c15d830f115e06b45098501144506b61af8a3d1dea28e207cc42f0b5616642d1867d00ca0d3c1aa918909be447400e843080cb10bc06a80a30862005c1f1806481ab0074041808507aa1754032c9db0a720eb41ab4055849a015419080648137005400d80a280cb093402a81f7049e06440c98ec7224202a40328355069e140c07d80ff02061284646919b1d3628cc1c684e508221bb4896406586aa0d3c05484df0852462202ac24f030e06441268ec70152140c04d810101f201541a780650406154406a84d907ba39f206ac55116de0d541a7850301f2040406e80d514663f3488784e50ae23d32032c0f90202140c04181bd026a174451984e480ab026c07c810100ca093c0c8824d1d8e02a428184e306ae06b408d808305fe0be40d880a3202a015415a82850d3106b6271835704d6026c07c8101049e061c0c88193049a3b1c0548503040615442ce80d50b4a139473e82fb035a127c15a45a58b4a2b4c03e8a948b4b052c0df8a7d161e2b4c3118ac68b3b0d5c07c80a90a06136426f84270616037415544e3813603e41278187049a02a41a686d309c6080c185859d07ba0f8c6de459d81f204042818d7e89c7020c051805500b209340d882f90da6449c05485030136))) (q (ReplayFast.packedGroup 6 0x13d47bb44b18aae061c2da43cd89720f32255c179216912860e3820b0df6210a248cdcf0922364a249c6cf0da23cc482a449185b234f2245ccd304ce331a09fc13f056d12268aa8fea88bb12d422e86770d6d121671686da885f12442178f8088bb15542a98470887709f465e4437801a01d2218d1230dc110be2a986be885726041948966884f12dc78d412f808204ba211c46119b1106e2428f68870f15541c343ef8432090a1f2ce8904850f8e31285bd07ea1782155c15705550e560ba8f96871f055c8cb82aa871307b417490748707117c22e900a86cf3aec87243198a7a1782185c17721b10bf628a909085f714640d542f98b820b2431485690e8e1d8430342ed9d7a0b2610690c8855b1ddc38c8094855715ac27e42a9807e44da151c54302a615ac2c6428f8aa219142da428584261f1a137c3a90dc909b631e85c30c35097e0248062839f42542c541ad82fa2b620ccc4890915042e0df81c71c222e1a080cf6d19e2071469840e39eda357a06ec0dd03ae077c0e28c9e81bb03545d181c1178103560e381d9172503263d387a91d061c4c7cc80010125028e18d8f0e810315643f840658a3a147c30c4059926e22cc707894e80ab026c054850300b23dac20f805506ae0d3c36987d3092a1a5c03280810146139404181030925019602a835700b23dac1a787d30d2e1a1424a84a3091e1b4c06a80a9083e10d4281822f064a013c079806b09ca139c08184f90202039c15d8065089e0e5435080c901ba0a542848367086d037635089371c1e10ea064c3950d4e38f449b8e0f13150196350809b049e060c12f806480ab01647b580dd141e02a420f850301e60154035c45b2289015606a806b0cde0152035c0591ed603748c480a90846140c15182cd01b6093c63184cf00d5015606480d500b23dac06e8a0f01e61a84054841f0a06038c0d682a90cfa0152071c4e50cfa2c52064c0591ed603745079189064203fc081806b0499015602c8f6b01ba283c07980a9083e108c02a8503162a13940d682ab05f2038c13680c881bb035435080a900b2107c2118f6b00aa140c26984db02160924127864901a2073c115834d0daa0bb413780db01b2037410191350cde4004158819904db344c702815d1701073e05480590216093c068844d2242113c88b824909b6134c06a86a108463dac0d880550a060d545b78cc90da21b3c63180dd221e073c4ed86790afa3864154828f03e612fa0e7c0d10136147474589768217026c085818302e6073c2478491056a0bec76841cf80b202a421184db039e33241aa41cf821605cc0c1818500b23dac054814b09b6134c06a841f0a0608ac17680d1033106c600c801f014506663508e9b0cfa19bc064cc051bc2382c6a78d13170201f4064410b815201642118055021606c41428199055e0ac480041b18216015406a86a1059a12dc06e8199055219f425f410b81c602a402c80d901a2038426d84d3084633241aa82ed04d9035602c8f6b086a0154192809701aa06c43e9834f045e3e1c0e78923129e473c3c880ab0216244a0e7c981131e26bc189841b239d06c606a8059086a025c6c7869d116a248c4a791cf0f2202ac7f6890081ab03540d88d8f116906c60d880d506ae0d540548059083e108c7b580550a063e1c06889af136e259c0e784a5099e116c58789ab0bfe38544d98793089a113c03585931346266c05e8318839f26bc07980a90a06122425d84b709ca266c4d584f91346273c44241b186ae0d5405480590846140c26d82fb01a2318c0d8900081ab0d5407983570152016420f84230a06035422d84f709ca0bb40e7428585420a8c80041cf89ee034406284b720020a8c13640d586ae015404b8f8712460e044a789551c2a131c3c840c9839e188a035c3570152016406880551f0e0d543249121089e11341c4841f08463dac281826f04923eec16680c900d646840518185003e19f42b280d4819303cc064426f9d020d52064c489091e0ab42724059864a015402c80c906ae3e1c491826f13223dcc4c5426f864a015402c80c906ae3e1c491829514aa09bc86b8a4f149613c47c6875f09561f9a137c0c900b202a402a835506ae3e1c491867d052a21a4079842f018a383c51c8f9313fe0932064c05900aa02a40648613049e0a1416482fd04dd0b2625e826f924609bc48f8295237e456c4c640c981520324246848f227210b2064c05505920164217912101520324137830b05fe10b421886f1073600742698f4d12460e0c88b891f052a261c78c89888707102c1c183ee8617016402a82c901520324137842f0136448426c84df09c20f741f283e3084e332450786f1222e3adc8b68e1901464204342869b0d2e005c33e838f0c9a3fbc2ae824903320aec48f8923052a261c881898884df28c451a8295130903261378fc680b3015405480c900b23f1c25d826f9e120f948b6405980aa016406482c901364484054826f093e2dbc34e86eb05fe1a0c07983e507c6445c75b80a3210219f4185838f849a093c190812709621592185c0a900b209bc17f83e50146005c5b7809b21ba01540649121093e1a0c88b83e3210238648b680f30dd61a5c34d842f045e19348538fef0aba0c2c124830f03320aec192864d0bae0b241c784299e520e021c7d03f06bf19bc3398a7084df015402c80c90592) (q (ReplayFast.packedGroup 6 0xeac1d38ddb1baa19047378ddf19b616f40f285490f8517d60df85f486af01f403c83571a792a365468ab388ae3762546c059151a2a862239128951b299402c4a7d88ae37641f98a65927211244934a5787e60fc46ee8eff1ba929561f983f51bb228e61de8dd4942f2dcc66d87f902a215447808d02933f377c2cb8c1a930b0a6c7ac47d19cde37521c6cd3d03a62fb2054c7d11309016602c80a90719252e1f983f1142d0d5e8538c1a815303cc57a8af9129622cc054835701a2267c6c782d1097a3f641ef82c31b0d02a64598a39183602a43098801133d294e0f78e72947323ac04e899f127a184c40049e7884a38e21c6c38d00b1258e4a68963123d0e361c68d651a2e247a1c6c38d1297373c5298a391d42252c4f34a39a2fe42cc51c8e5d14a9294e4b2898b12960cbc7508972871b093c459899f129a363c6338457071a37624d8c5410e3d26be7ce8d02926f0b1c16289be888b084c681438d926e11141c64489888a24da02cc05909111e9645588e5013a246a11ac66505763dea02cc05913622be4306891f135e13fc6c28f87046a1e946b24a39947201a45294a2fa1a6340a514c5c9026a3b4c0de49af867628ba4cfc94f1c1e24da244ca571362267c6ee8a29091226ba52bc9b1126e01a45328ddd129e28a625e88e0942f37742c38dd4936b0d14482498d931a285c5148a56931b26344da832d12fd285e19c8345142d29ee09a8e96935b36ec66d8c6d02ca434c5b9499f935a17644cf4a65926e17644a642ed8bea06fc5a1855d1a7a423403e82ed1bbd298e73882c893630d544d84a4b8a423b3251fc5d10db109360df824c947b3de44dc4a3b82aa323a51ac5211dc911c625b85cd08e127de2ed85df14750ec61d88ea885d712dc4fb8f4685670bac17882b2936316946e7469f90062dca09fc69f027d252e8be894b136128ce6ad8271196d22ee11888ba846b23ac11a88c6945f0d3c6e744cb8d96132a446c32b111928ae0a88c2c8afb14f42be4367839a0d9a06ac1df01a9288e2a08d1a811f01e4047486f892e28ba3dec15d10dd138e01584e28acb0fd42b2442f894610ba26ac5430f7911a626a84689427183c3058613079614e2036c30300d91c1e0148706928b14a44a2458389d2160a38fc15d0e3d282e0e48db893ff0c8461348cb8296232a4fec5611db927e603f8f6293ef197421349df8a061a7c8bd48699f721da21b7c36f06e221a24e9cf771de1229e19b88a692a33c4c4a847c9866a1f223b3c7530ecd24d63098fce898b116c26284f507ab0f5449a49d188b63de473e49c3808a0f3a31ac5d90c6926e673d85f0936f0cdc196895e93570ba417782b292970cdc19c89648b5308c447544b98b22410c03342e18b5212e4170490d8d2a252a1efc71d05690dfe4c3840d081e0dfc1ef471d894a15e4486409f8e3a027a4d1c5511e01262611b88b0930f17b485e49779b9e0d6c6dd48dd91de08c446e439f83c63592066c015019a0e7a313c5690c4d25c6783902892af14a44ab49679e9a3f3a4b1c23d118d1ca6198872892af14bc30d47ef87561bea31ac4470c6910c611b85d908610b0616087ee91c31a4484185c48deb1ae434786808927124c37a48c585a23cda44bc897112a0092457cee9230d1af62ab85610d790a1e13c8287200521a621983ca8997132c3ef8f6e907f110c7e247f996e6336c0b48dda8feb31a466582711b011f9e6be8ce702c22e020dbc1b71b12331c13f8db08f970a246ac47c795422acc13a8ab88f032e5c65281df198106de0db8cd304e637323b0d06f19251d7e5ff827517b91c260e281d31aae09d46bb46fb809615ac82346dd805a3df20f1c6dd1a7a076c5e241d183a234141048cee83a3081c1078d3e83930dbc1b8842d0795070e0e481e303a2070c0ee8c9e83a332cc0e88c9083c707246b181e322351bbe812812c8b4b16944ef8965068626c2375c6eb02ae055459346eb963a05bc5d746e58dca30340b78b2c8dcb055c0aa8b2e8dc32c845d5815d179d1b760e281c317d91b5601e913e8b4b277c4be40dd81ba1692368c03d21de40b435c46c983be3452352cc3b03be2e1a34dcd231786077c6a5469985022f92080c101038a074c62941019712071c5c740e38202038a238cfad08e11a160e081d71789198e3318cb68d07170c31c8ec48b4b169434181e519711a0e5ca81cd176916be5d281c519410d9e03e836715fd122e4e1848b1865067603985af033919fe33f8683189209c46a8468384fa0994623467f994e317c61146639a4a072c5ea464d9af207945ea4623974e32dc0e28ca28173108c05c46158fea185413f828118651856637828919a5181e1298d968877181c21d8c5c8c0f09941338c2a8c0705e473540b9817213922ffc22f20f207640eb8c008bab1a4437945c7852a257a2d3c6d30619169606e8cb31a42072c5e845a386ca1d8c3b485a19e3a3d047da434793f225d41938980836f09941348ce681ef06e480381b701ee1392047c1e5011d0cee4ae89d10b420cec1a389788b4327dc4b6459f81d20cac39183628b3b0b1472645998cba29a22cbc04f084a029a2bec62121bd15962a3803306ed029e04180a68a33146419b833912c514664f783351339139e38487130119138e2a181691c19136e025815100c5134e2e0821f0355133e0149182898f) (ReplayFast.packedGroup 6 0xe8466d854f010a37740878d6503aa05046ec83c91bb613540b187310e6639843c68eab218e306c6ef82a58c7641020a0c03307e23ffc04a410f97da010c02980851bba336c1ab810f037e072c69e85c91db2376c2438dd90c9245ba087cbed0086014c0428ddd06ae336c2a783a100b208641f88dd90c920edc1e483c708a6376c8b78d3d055a377c2b4810f15ea2be402782ed0296059c0a98dbb1a063a2c0a082a50af10bb62e08af515f2048c3958e831cd227ec0d58d03044605f474590db1b9e0abc2bc410f9bbe17042a7810f17da00cc1b58c1b0866089426884e10e8604143b987a3017a0de433587ae855b33348698c1b1a06054c3cd872b024508660198cd506ed021666d8033074229542b281e50559014e1b9804307422fb45b980531aca08641f18ddd05da0e7c5a1861f010a161c1e742ed97da010c1d080531aca2dcc1f18ddd043200cc2d682ed1bb605bc2a086110e2a3aac0458c1b000a01f40318d3d0e1e07bc7d0878d218e377a308c16f0f561c2c863806304be377c0258c1b1e9e340a176cbed0086014c6b283a116e608642d683e31bba00cc32282ec8b5b0e841f18ddd00660dcc6ec83cf07e2025438a87110ee639a41bb8513083e34f45a185878b5a2cf220fc07d212206ac681820b0aea05e47458c1a87c700cc0ef83f5055a159210ccbed1aca00cc66d81d502c2048c4788731000a1c5a029c04300a60f8c10c864922a108660fa821887c7014c5b98bed0066010c1d08ddd0a8e0fd42b287750eee1eb438c870f012a06fc0e98d3d0826340c10c83e31bb605742b588910b1a306c3108fa11bbd0f8e3258187049508661b98071079d014e5b98bed0066010c1d08cdb0a9e014c6ee83570432376432485f506ae0f8c6ed84e30e561cc47348e611d56306c66690a71bbe34f402a85c11b9e088c0d543e386ae2bd457c808b0e2a1cbc855814b02a205946818dbb1d9615d443786af076908661f890ac80a7336c5b9803307ea15940f2886b0eee1fe40a887191a063aac7638c1a8087010c333804300a635945f683e30b0e107c01e8219088b06fc89f4219807a187c3088dd90c8a18ec6ed8ddf0f161c447308e690e9e086460d804f00ea052c0bb8445048508662ae8225043234f412181ef029604b23c5c569007a00cc7558c1b009e01d40a581771a06084c0459097048518460198a570c221c5438887731cd21e2c6ed8541074a0dda3c5c6390506377c396cd3d00fa0b2220fc5870c3e0f8c5f680330086014c6b28af515f2336c0ea854f0b6e1cc4399872d1cc21e343a58eab0c22306c6ec86450c7611446ed8ddf083e058c8638095048642941ba82171a7a0e0471f8dcf09ee08aa2dbccdb024613540a5815f029a376c6dd8d030aa2439c2ba85b705361acc7ac458787c62fb402180531aca161c5a18d3d03c62acc03e80330c22121c3888ddb1cd2115c1648dde8b0f2fb40198d6519b607542c387311cc22acc308ca570129161e09184d5029605346ed8d030aa23d6a1f1cbed0086014c2c38dd90f161f0c30f8ddd0a8e35940ef803308a21f4460d8eab0e321c141f18ddf0c7e18446ed830b135d1f4601e804f20c6063403a47c397da014c1028ddd07ea35940ef88d48f17161c559460982ee434222bc56f08ad161e5f68ddd07ea151c0298d6503be00cc0218605012a377c38a872f0ee615941d28ddb0ade200c5f68d651bba077c66d81230296053486c8d0288af063479240858c8a18ec6ed83871bbd01ee5f680291aca336c0ea81610a9e41ac04a404380a635945f68b7300b22bd457c807b010a376422b86450c76187c6ed8ddf02de429469e83871baa161c2ad84f7008645dc08280f314510e1e0b790a51a7a17241d48541218e1ea43d6872d0e1a13544488cdb183607bc75f408597da2bd457c80851baa39bc2c3855b03aa13dc02188d31d0245dc51481fa81db2a84532407b97da2dcc01480531aca016457a8af91bba077c53e807b1bb211440768dd51cde336c10281610efa1cc47308eab0116306c03b807d20c634f4899838681db01645b98a7d03be00a41b983f50a8e249c04a893f0e32376c382863f07c6377a03dcbed1aca37740ef83f311a6249c10283a70fa1014e5f6807b01da014c323864906ae376c6ec8eff090e3752029c0ed0c3e01ec5f68ddd0c123764325864308a2376c6ef85bd00a6336c3c5866680a7061401e807500a6013c21984d109c20364082478b97da23e43c2c16701c236ea243c3a5090d182652b8ddd0c12376c49383a50ccf375401f8eb68c13295c3208c8b1bbe375401985470c0a06fc0f290ef19b5181604a8e63140103b603d8bed00b2115c6ec8a5714c901ee5f68a8d00f603b46ee448787e20e8e2a090ac81db2dcc3248dd90c8e376c1d5863d1bbe187c57a8af9124e0fc44a58dd509ee39bc7fa8cdb0ff2002c82781bf03961ee469e407b8c3e2dcc3e18dd90c96190c6ef807b082a1142059c53d07ea333a03dc5bd1bb615a429e8b7300b22bcc57b86671baa39bc66d87f903ca1df472a904f0e561cc439984eb07da3f1425683a30f161e343c887950c0a18242c58f1d0d0e1b143f191cd090e1c84059807b01d9199e2de85690a7a00a41fa83a90f0a21d43b7877514be1e2c3d686050b1a162434384ed02e2199c35347c387e6249c1f9861f0052))))) (q (q (q (ReplayFast.packedGroup 6 0xa40ef80950e2a1c4438c8e610f561c043b9870b1cd21c143a782011a7a01146ec840d0c6242540308ddb0a7a05bc865406197da077c014800507d2025438a870b042e340c0258060842f05e439c420183be16fc20f8ddb0c5e0c62022c3e903be01146ef8af515f207ec6ed862f02de12a484a82431baa0fec20082011a0613f41078c1b1cf2373a100c201153e306a100c5770b9e109485d8fd51d4218720fdc0290c7e15bc4f38c1b009207ec681806182aa01820fdc56f0aae3e540bc8e2b0b69011650182850afa151c2a28d031bb637546f08179008a289a0dac22b0369010e49f84a9235a010a0b0cd6512ee234203dcb731aca00141f48cdb005605841008bed03aa01ec6ea8095080e100c1ff87151cc23764397874f09aa42ac6ed854d1bc207ec10b825f9732377a10bc62b214a085c69e41fb880637641ff840706da35940ea8cdb02c2457c0fd82171bbe15bc4c3865d1b2625041328ea30d6636ea10bcaf515f218ac1f782431836085c71f822b1b9d08065b98d6519b60584015800507d237740ec88550e62398404a8bec8283174c0f1410f8c520e1a082c5471989030e31f8456811f0a246394085805a150412f9043218d015e14f8dce80a7081c2b5858d0f1a1cf2023c57502f23a2a021c621218900165f680430742014c6ea80570ab600141de803f191637646ed80470d8e34f403e82ad1aca18cc082839f213e377c02c82430e9a1d243d58e690356144c28a858c80b3082c1038c1b1a0605dc85a404780a6375402b855b17da336c02381bf039634f42e485f6808f014c6ea80051916376c2a18bed0062010c1de8dd900ae0aa427b803f0ab60db41d08af9008e35940b1863309aa413c39887331bbe39843c685c31d56022c151858d183601dc03e8d030ace013c2348d3d023238947188f5c808f150c5f6803106ae022c38a872f0f0a3832002c0531baa015c02c8045010a359436381e317da010c02b80531baa156c02c80450d8e34f403e8b73010a35940828877022e00a41b683a1000a37641dd8ddb01161c54385861100c614fc0238de10d82399a002c05716e601640298dd5008a3f240428d65020a2fb402184b30ab621dc08b802906da0e8421a800501861eb46ed83d3011e18cc1cc87150b22399c38586c110e61a8c748804b1b7605d4681410582963a42061cb7317da014c6ea8059008a00a402b80430742023c38a870b10e6012c74881791a05023e045807700fa294c69e408580a6375402c805703ea173202ccbed16e600a40298dd500ae156c02183a119b601646b281d502c2021466d8e0d0a9a378436089410cba393c08284f70d010016014800480b32fb45b9855b06da0e8402c8cdb16e606fc0e585f31a7a377c2e490a7067e3b6460d861f1bb61fe42a185691122410c2c6405997da0d5c66d802901161c54388872f0e1639a42718ddb00b2306c76384db1a050166323833f1a7a336c5f68891044a052c0a881651bbe340c6dd8e8d0ade17cc08c8f97148e15b202bc0531baa010c1d08bed1bba015c1e083bd191629546ec8ddb0c5a016404786531271023e0c28738810701f42df8c730bc200bc73240599bb637746ec862d17da336c0f280831a0601641028653138d016657a8af900b2306c0be8e8b21b603442bc408382a60a8c8268afe80b30794018853d011e18140a98a2f1bbd015e6ee80531baa0db402183a117da2dcc0148059022e01142b18fc910ee043c6b281df0282306c1528dd90776376c0b7862f0a7a1bec68180571cce030c04182010b990a965b98bed0086014c6ea8ddd00b2043c6b281df0282306c2b1804510ee3f2408b802906da0e841f980950e2a1c2c74785cd029608044398083008e030c733410f8086014c6ea8bed00b23cb40298dd517da010c02c8563008a21dc5b983a115ea2be40878dd90776376c29e8141183633346ef8621041a34f438f8d0302e61ce2106c1e701061ee20a0c0531baa158c0228bed0052010c1d08eab0e2a1c2c448814b1d1d043e0298dd517da010c02c8563008a2dcc01483a107e6025438a870b1d1e052c0b988730096340a02ccb7300520e8466d81e500b235940b0877d010b1cc4002ce610e1a022c002806280b3336c0f28b7300520e8402c8dd90776376c3fc84e30e6239847558c1b199a377c310904e80b3336c0f2854916e600a457a8af907e6181404a8ddf0e2a1cbc706814b0ff205444d685550c823a342b78d0310de1abc1df405380862fb40298085007a043c6b283b71bba11140218053074202140878bed1aca0edc6ee81410792376c2a0843500660dac02c83c71a7a044c03e821909d60f3c60d82a51bbe18a410685c10ad20b2417c87430f561dcc3d190c70b120de4345816d0cd21a9a1e7c07d00663aac38a87110e0239a415582c91a0618246ef43c7807a1b1a0a0cd6517da37640a081bf073e43bc5a18ddb0ca2121c7d08079183505061f880330282025428985410e22376c7348283083e34f21dbc3a107c5043e0428053021e3774176c55d055b07d43b6410f810a014c02183a117da29540878dd90792376c78f85650eea1ed42a382190afa01e46ef8ccd1835043e08781bf03a61db48778d3d0a3e376c75f8c1b00f2121a087c5650eea1ed42a38219140201f403c8ddf1a7a306c0f38fa0810b014c5f680330086) (q (ReplayFast.packedGroup 6 0x141f4857d0f661cbc66d86210b7a0164681815315fe2fb202cccdb09c62dcc022800507d205f457e8bed1caa059c6dd829b01be2502026cddd009a1a7c0228bed1bbe00141f4802900b2061c0f38e6a809b37746ef8045000a0fa466d8bed0062013402ccd3d00fa024c3888e69044a439460d8ec71b21013666d8005008a377c6ee805916e62fb4018819307d206b46818cbf183601e402680931bb21c5432585b90e5e2bfc63686b301be023c6f0405999b615246ef8bed00c201646814061808a0544855872b1d062afc8618229183601546e7405999b600ac2a48045000a0fa457a8af91d8e05fc2ba8c1b028a43cc755805d00b61c54302872f1bb22bfc32581650b6636ec2a98984808b00141f48af515f23594022806101f2376403d80a7007a157407a8ddb0c6601640df812d029605dc0c48d030282375420383ff03c63e8460d82ab04223a0c3a4824512ee08ac3cf41418ad618cc2a083a50b1a1e9c3d48e830ee20aac1bb8c1b00023e840fd40599aca03e46ec80f51bb618cc053807b00c2011400283e917da050469e805900fa02443888e611cd21d3c0d382430296055c0b68d031b7601448758395053612420a0c55d007a07bc7d0812d183605dc4d740f5850a029e0ea8cdb1aca029c6ed800507d20802053ccdb00c201ec05381bf1731029e6b28005008a01ec07a8d03029a0fa40538d3d17da00c404a87150e221cbc7348e0d0a264242053c07b00c201146b2800507d22fb401880950e2a1cbc38080a7183603d4681814d0eb503d62b7889a814f046c57a8af9009e42ec05386831a061b4c0a681231baa0db401f80f51d2501ee030804500f606fc36a81d480f735946ef800507d201ec69e8bed00fa0504164407b80f601841e3804482830a943a2407b9aca00141f48cdb040a336c07c8dd91aca377c3158141183601ec50d8d02828303e46ec8d651bbe18ac00283e90282340c0a6821317da00c41f280948283029c02240f980c201146b2800507d2100c6ea8bed006603e401e855d02c206fc0f190ef025a376c0bb8d030282377c7d08c1b00f206ec1554141808a03e4030855d007a05840df812d02ee340c0a5800517da100c6ea803307d20504141cc1b00f2097e86181bba32e02320a0c06102c206fc0a08d6482c3018407c8045000a2fb42018dd5006635941f481611bbe18ec0618ddb0a8206ec69e807d0126086438a83a10e02182468182ab1836109422a41bb808a03e40b08ddf0186376c030855d007a00145f684031baa00cc6b281ef0b2e04b460d81771d560e3c681416180c203e42ae8045007a00145f684031baa00cc20283fd1aca0fa457a8af9021e34f42e4828303de376c0968629029605dc0c48d0302c2084c11581bb00ee4272087c07d14c6024a07cc061000a075466d8bed080637540198d6507d203e40878dda81f3018400281d517da100c6ea8033008a35941f483c90b6e1cc47308eab0126306c03e8cbf1a79029e0c08a4080c301146b2800507d23774030829f1bb618bc29e825f1bb22fb40ef82a91bbe182468181570ad63e740508c1b1a7a013c07c80a6855314f42be86050f6a000c152ce6101210a8e39c8dd484bf377414f8ddb0a7a35943178061008a00141f48bed03be097c6ef86091a06055c2b580a11a7a165c7ce8c1a84bf3774002804500c20a7c5f682a31aca077c6ed862f07d215f43da87051cc21d4412f8d0302ae084c121425f807a00141f4817704be306c03c8090854701146b283b714710a7e03082859006011212fc04f00e9030e1e480c280c337746b2800507d2336c0ec8061040b376c100cbed0062043e70f84d4814316fc103901f0e7901866ee8d6500c237643188cdb03b21524022800507d22fb4102840d0062421404a860509ea1c646ef840f0e0a0f842f085bf1ca634f2030cddd1aca336c0ec800507d22fb4102803100c2340c03d8ddb0c5e058c26a8e550e6216f42df8e611bbe34f404980771ca501860188d6503b21524022800507d2053442a872b0e621ccc7348e610e0a3f4c030407b9f520112030ceab1406267c69e40459aca00141f48b7300f6011403081bf014237645f681e30b92043c6ed816f075605e475f8c1a82f300a403c84e71121043e5b98d6500f6011403081bf03c6043c681825f000a2fb401483e9050a1cdc389808d00ee39ca087c5c90aba05e437740a1837e00141f484031baa2fb40f1802d0b92043c6ef863b1f42306c0248079011a1c5438887730e3612a46ed829f0ade340c10880a1082a186a087c5c9000a2fb42018dd5021e376c3228f4280c3011403d8b731aca00141f480611bb22fb401480950e2a1c2c1008ddb02de0eac033421782ea42d2100c00500f601146b28b7300c22fb401483e9012a1c5438087111cd2080410b8d3d083e145414f8d0300960554103813a853f18e42b785c3095605e4752828f9c56186a10bc045000a01ec6b28b7300c22fb401483e9012a1c4473482010c723262100cbed1aca377c3968ddf1bb207bc2e98c1b236e105c46b41fb8276081c69e4061800a0fa42018dd517da00b404a87150e221c043b9870b1cd212a46ed80611a06012c0aa82851bbe07ec69e841f040e145409d406197da100c6ea83e90aea05e414783a106ee144c20f8b3d1a79011603d8b731aca00141f48ddd17da) (ReplayFast.packedGroup 6 0x69e4da88aa830f0d24199896c8213176c11d910b0212130c7a94185846e13cc19a8431099204220b8c32912d1058619c89b6829306fc191414186862582096c6c50d0e44947b04129805a288a091c48d093e420a027c5050dda013a05bc0b704b503e625a86750d6d03d6006825a81e313e417240c3885a0bfc1cd9008812b156453640938aee2192048c1bf037102160e68084811f0ea477584a8810b1e6c395877c810700f4513404d8d561ac47c5804c80f7012c4394077825604a428f902480eb0a641a8406580c232ec1338c2880c3099413e8c5a80bb15ac2c5405b8cea3b7a02bc6730701013e11580f0800702440018094809b01d425e87d4808b39a44fd404387420e2a01cc3a9010900160228043009a00140fa863d0aba3a7a002c043008a013400283e919b6013c0a5805b16e6434c68181531bb63a941d083c9078637646ea80570072153c1bb8d3d0eee1c645f681cb00c1016e66d85c30c7a017c0a887f9142e340c2b78ec7051d013e66d804d0086011400283e9009e2dcc02d8dd900ae34f45f680310396018438a872f1c1a048c2a18dd51bb6064c1e18ea480af01340218045000a2bd457c81eb1ce6015c5f68077080e2e646ea84871bb5016e0268043008a00141f48af515f2100c2028dd517da015c69e81cb00b30184819812280af170c31e81eb0f3e03dc36980650be1013e66d8043008a013431e800507d2017c0278d030096016469e8bed0396018403d87150e22376c380870b0f3615442b7887318360e8402b8e131b7501660268043008a07ac8538c1b17da2e64047404f99b6017c021804d0b86011431e80050aee09b430c83dd009e42a40a2814902f63a846dd827f04fa09946f08c730f6e364a027c045009a010c2bb826d0c7a00147a7844b17da306c4d1808e809b011400283e91bba01346ed853d17da0164027814b00b62dcc02e8dd9081a18b42b18e571fc245a40df80831a7901760218045009e052c02e405b809e052c02c8005008a010c6ee804d1bb62fb41f4802902ba05c46818dbb216a104c1ca8c1b1a7a373c0e98e591ce20882027c059000a01140218ddd009a376c29e83e900b62dcc8698185007a340c2b580931bb2103431685631cae3f840df8d3d0b7e29742f08c1b0f66013c3d5807507421632049c18500b902362df81d314b90176321824e80b737740268ddb17da14f4014805b1a0601746ec862d0fdd01760268ddb00b6340c2b58005008a010c6ee8bed005201641f48af515f2017460d8079016602346ea871507f6100438086e71ca2089c69e8dcf03ce08ac83a405d9ed6010a02dc045008637740268ddb17da01640b990b50826306c69e807f01660a8a02cc04d1bb6010c0228cdb00b21fe40a98a2e809b0134022804302961904127404d800a0114021804d1a062fb42b786411bba016466d8557030e12c402e8d3d00b62dcc06183c30819016e00283e9009600a402d87151cb101760f385cf0ddd016e1d0870b10e501660028bed1bba0fa40f280311c3e2bfa02bc04b00aa373c10d8291026d0136021856f008a190457a8af902fe438c0a2801300ba016c2d9855700ca3a8471282030495010e022800507d2377c021804d05da2dcc02b8ddb00b2340c0ae8bed06ae00a40498c1b214e36440dd8abe812700a412f405980ae376c0228043009a0bb40fa800507d205cc72b8bed1baa24fc1ab83a280af01140218fbf009b010c0228cdb00ae013460d90a720fd013666d80591bb6013468181530086377c022800507d2430c39b871317da0d5c018808c809b336c02b907f00b2015c66d804d0086377c02290a71836401c5f6808f02fa43642bd84330126376420b81211185024e324824a811f376c00283e916e61fe40bc83ab127e100c6ec405980ae336c02c907e80af336c00283e9011e376c2a180931a7a015c681815317da029e03090332145015e021807b16e6377c2e0804d008a00141f4817d1172059c6dd8bed06ae01843888e69044a06ac60d822300ae436a03dc00507d2138c03d87308127336c047804d0086336c6ed8543000a0fa47398bed00ee00c404987150e5e38343c287f8811f336c0218ddf008a00141f480591a7a17040478d9117da0d5c67b8060811f01146ef800507d23b1c60d82250e8a01ee730807a80b30114021864719b601342e48f42809b010c6ef8045000a0fa40df81eb0bd62fb469e83570b82018438a87110e5e39a40d582251b22306c7638ddb0a86428c0a5824e808701140268043037e41cc6ee805919b5010e02681bf1bbe3774047838d16e63774022800507d2104c68180a71bb614f4310815d00862fb401480f901ea0a0a07cc02902ba13d473683a10df503d60228af515f20832053c0710089023e66d8ddd009a01660f28bec80872dcc0218dd4809b377c6ee8045000a0fa40268ddb0afa1ec43d98e690ee601640478b73014e340c07a8d3d0ae6134a07ac1851fc2079c2b085631bc2375474a901318e5029e01e818515ea2be420980511a7a089460d8e8b00ea2bf406884bb0af1023e02c8ddf000a0fa42be87b51cc21ecc3b987ab0f623a0c0228af515f212a46ea808f1a0605743de86e7218637646c8822918360fec20081e7036a373a047c045000a0fa42098d3d17da01f4014809280b301646ef407b97da01860188eae80b3))) (q (ReplayFast.packedGroup 6 0x3c14264911f0dbd07f688f881e839313fc4194107900a045c08e8107035f056c15d8313077619940d780ff097d041e0838119023a07241928327102a1a7406882b88393209418d8805022e04740e49179105206dc2e5866f05962054166881083930b5c010800f003a047400b84ff102e094c1a78d96820f0b5c4028021001e007408e80170392041c41582ff105213fc40b83530c0d041e402810710190726195832d1055070e163885b09fe0af441b41b189fe2112086c6d3224d0196418880a80c3045c08e806100c9008e0fe81c30421007e3b1876901563d04710810c80330c84108401180220db459d4011861a0f2c1b88807065e0044438886710c219b4442885f00321e8430085fb05810066008830d10e2219c336832f10c214d429186790a6217bc7ab886c80231fcc0d8834b065e201c00883810cda12bc1e59029073e1e443c9883d1e3a3c141d18f4911060e4442640118362201c1a584af09da0c341e58371071a072430084350a121e4478e83a30022325c40384ed095e072421a85090f2a1e3c3c98f052332461c00c888510a6022442040199092022441d4011900e0044011801f0032225c445888510f90e8e19b8f8c871b06c41a58807079617ec3098295058219b441042c1865e201c18685350a4619e41e5836d1bee0b046fe83c5089e1f6a160c36d061a14d429186791bee0fc460241b18a6214ac0d886190bf60cbc403834b052a209c11b84af20521e743cb876b0f7e23a41608635109a3a8441e434b865e201c18688931102129c1a5889d20ca08dc3cb87bf0c6a17ec0d8434b900e0c3444984a7065e22041e5837120521e4478e834b0c0221ec64b888486970c341e585fb0c26228436283370dd10cbe1a587f307961aa4108832f04621ff2197c3cb06961134204830d192e0cba1a5c5310a462d642f885d7100e0c34008837109f20d2c7b38435071a0e8c44988710b061f7c8c743a38a6a0c3429186790a5616c4702880709da12bc28487930b263c141d1886d111e21e47a4846b238a21621d1c5810ffd0cbe18685350a4619e41978d7c871b0c3464b434b87960db41b884f920450cbe324863d03910c361e585031b0a0db459d830d06da2cec29185350d0212f487e80d71f0904166bc8bd51ada304403c81048647329465a827518450c361c0880f0fee0f643fe42ed85da1432125c24b12be278c19c89dc84970c8c19a90e082e305c4125830d0647260c19b8978861b0a5419a834b14b1092e2e389e082e30504125832b02e10846468821107020e3446f83ad1149084686b8665018a13dc22d83c9065e0edc187838d11b60c8c814821101e61e74361876b07460bac1e082c7052a0d8c192830d12b614144ff43a3878e0e8a1e4c32f076e0e3446d84a7095e0e0419183c111be0f1e72e834d11990f061db832301e6031427b845b071a0bac4e689c50a0a0d344ff85a6865f236c15e832f08fa129c1c090d70cca0edc18788db09da22941dfc3311ebd0cbe46d83b7061e406c15e90290f3a1dac1b1832f12b10ede1db838107820efc45243c1818a44ba1dfc8d1076e0e0486b866511b6233c1ddc4ed1c510ede1d188a511a20eb646d84a70ce6030418d88cf20363a8446643a3871a237a1cfc4af115e1f621ccc4f70f9a397a1cac66501450e3e113833906c50e3645288d111b613b41c78381067208ac1c6410781d2041a1c6c38d21ad0e3e4688cd111b50a3e25384e9051d0e363328f2286d31104434836882b713b4189859e80bb056c02e438b942a45d44c543878a4e277c1f34379a1ea2af21b7cb0d15310d5e14d814c818f12dc063429783a63492063c0c7052d09e633a83ac84c703b449684891299018662c806104f2098c61241b183620dba156c2ad16f10d2646c8380868b23ac4f2893c82cb33f45a58165191d0a3e2ec848520c906560ca828f22550d0e53d81bc867f097445e865f0d750cce2cd91e486331bd435f42ffa26246a20a7c14f16810be66718dc502ca2dea176c4e907010b9677a88a881eb03d47d742ad9a1205746fc414d829a0ab44a98a3a829b0ab45a0814d16950ab65ae8953196d0aae3db8e5b01ce005421b4277891e1a5c78d41f588b6131a0d3c4ed03e900ee25b803a82c305840d3410f838a043a06ac1df01a90676169819c810b0544042406184ee01820b7c0291d5500e60b78038855308e445d40f98d1e03e2152c2d11219016e347805a854713cc21840cd88c2033214fc15d0df5042e36b8e1c81ab042c06a429181023bea147c69312890a1637586e085070574267426da06216ba12fc4a3191a1bca114c3390451093e2218916844f0ce4113424b93220a5452c42038cda080a122c5ff0c9a41e2121c6630d0a188a115c7d70b421f7a0a0c32d028107965e281e5194508a61b282278ec613ec0558f1d0986130487d422585c611f4134820284470cd44c4422198a635ac2328d7684271994101421189da25c2101c4ed0405083622d84b50e39081627c89d2840724748294201837e23720fdd0d7144907d68da87d883df07146a641eb9ea223920f3cc09182e09c4605418f831e1afa0eacbd503aa35e20f1cb7716560fd45bf41d587ea35b201dc0d90075061e23f81868377176c2ef89a083732a1c0e58aae836b1b0c1864187830e2a6c5034141868a05020d6c45b1479) (q (ReplayFast.packedGroup 6 0x524079894709f20c7453789f3046223ea259c4bd096303fc07344a985720d5224fc4f11dc110467968410875b447c1c043838cca435c4e742b98d3a1414068800f0c1a12f416883ad1fa2182c4628ef907060aac1ef409381a23b8c15c82cd0125124e29e856b02ba16321ecc55d07b1042e6b38cf30436348207bc10b01ed124634d8d7703a62f4a110cd15025a074c5e341c383860882247c54107520a7a246cbdf172209d4602448998ae356c13a8d7c890f32745cf81c5195d121670a86731e4d089e79e87b7118906fe0df8a348423089c1084061837e01821bfc37f0421024e0df809280ef06fc03b447f837e292a238c1bf08e111ee0df89b888df06fc739446b837e272a07bc1bf01ed11a60df860288c306fc3684457837e3f9a1ddc3bb0421114e0df9012889f06fc735444d837e174a221c1bf13f90a460df8290886f06fc76a4071837e01c2219c1bf1d0d01b60368210886306fc79c4429837e401a20fc1bf2059105e0df8fa4882b45cc1084413837e390a204c1bf1f41101e0df8e52880306fc83e43ff837e40ba1fdc1bf1d7d0fc639f821087df179410841f983f20842092c125042104c60df813083ef07dc10841f383e608420f8c1f1042107b60f6821083d307a410841b383660842095c1bf025509260df824887cf178c10843e58bd608421f1c1bf0bed07fe0ff821087c317b41084127824e08421eec5e904210f660df85f087ab13c433983390d8a179a1e9cd6f189e0a246574399841e1772022ce8300890046008839886ff00441bf40c38022030a078c01101e10f3e0089068879700444b343c980220f521e3c01109890f160088f548783004424943bb80223fba1dbc011148d0eb60088f9a874700443e0406d802201b21c8c0110d110e3600889da86f30044371437180223fda1b6c0110f990d2e0088f64866f00447a6432f802238c2190c0110a710096008802485f30044007867d08de29120f2c887238207340f2416785f20c840b3816916d10c867c18cd2863f05044f58990835b28b45188a43087e2942087c48b0cea393c6db831f09ee003c0d68321117a396c34a80d30d7e043c19789d0821f004422d89870ade15c426b810e835b06b4108432f95da2af413e8aaa862b156405f430386062bb2186d1bf123d0c0e55e827f16310bfe65b8d6104fe35f211ac23515050b2e07f861485832af454c81d715b90a0e5698adb038a2a52136cce7039630120d6cf79035a17c42e48378846b071455841658ec219fc5dc826504ce07220acc53d053d02a628c80a8829f059440e8159029d043e1f4806b0fd22af454c8b1103e207dc0188ad5021e2b72113c0111f463fba10fca85155a075c56641c9984207145c241c383861a6c01084650d49070e0e381d3192903560e181c904ce035461d41c98d922eda0e1c101038e074c1338bc6836b0ea414141b181c604b41338118835f14bc8ab8db70d01045e08b81af1b0609d46e341af822e0a041338daa825b355c5ee81c51a55047664282671b59046e1078282823304046214117990631841348c6a820f1e046ab81d717b9025e3c08c3304ce208a030c2911da9008e67481df1751008668e8bbc803b09b481a8cb4801f1fec030800e802f13b4257812c801f008c18788050042003c00e8017020e025c08b882b1e263dd419b81c9102d045e4028023061e045c08e811908f6046c36280a303623c5208dc097020e20aa08cc4ed061e045c08e850b0f3a1dac1b182bb0915025e083880509da008c1878119012e1b2c77a87bb022e0474414881f096a397c11a848a812f201404b8107023214142768023061e14cc010800f003a005c40c80f306421b4c08d8211069a204c40b8231057a3e244588f29105212b440f8935103601ac1be83e682330c9408d88190652204a083c023061e201429b81170a4a04740d781070d0212fc15d811908520c9419a882f0237046c08e80f30b4d046608b811d036a087c08c41b5823604741928339112a21743dd80f30369041e40281c3064a0ce419a8331020e211414a84ff113d041e08e8117100a06bc0838e5d105d041e08e8117100a06bc14a810710b5070e08e8117100a06bc2768023061e140410f8119020e070c42d8363096a1d943918e5f1e0a1324776421f844e3c441b181b18cca0aec25f41198a020b0444f82bd0361041e28280f30da601ac27b8097100a14dc299801d084e24d404c83e680c303fc011c1070046201403080bd022e04740d7904b018a2142030c0611031041e08b811d1281018636580bd018a0c5440f4023900a018418183250236045c18d802280c3449c361810d06060c94415831b05821eec15d8061018a2252011c22b09da29242d185d7045e008a04bc805020e0c6c08c8857038620bc40c823709da0da47d883350f92088c427801f099212b404b82a3108e38ac4254119900a0c6c08c8809043e0b2c19a833910690b2e18d81fd04220c8400241fd89da07f210fc0f309da046c08e810d0b4e0c84192821103fb042411d847d11610466412880510260c6c299811b023214b4292823703fa18646c88321042217c42ed8d4d1a1e087c70341fd81e60c6c276811b0042003c00e811d002e04342d38321064a0d3410888b1102e176c25382bd03fa40fa160c4ed0042003c00e801706c63ca43b28723112e) (ReplayFast.packedGroup 6 0x8b4118817d0412175c19d829d02e21bcc36181a7071600444b241a7861e09e400881a7085509e60d389e882e305c42d2424f83f2016407f801905a2093a12bc257160109460e8892a849f108c0e688bd04ba19848a384f91eee255c7e78351067605f211ed0d509a908ee86a8e0c8463328c62282891a9d08b665b8c57051235f206fc05901be4552108c0111181057e2118ae1157609cc58a409584ae0d54580405980b207e407f8095091501660fc822d003207c40fc81f70cfa18540db82ff060603f421191670cc208448a38e931b9a353c6738df7180a0fa40af8058845b13dc07f86150916452473b420d8d2217140078081083a1414294865b040a0f2a0b1c03319aa3a5206fc40307d207c40fc81f7041a19f406f8163042237dc6a78ce700b23012108ca73149e08dc337867313e1058e65b8bd51a4a01646b640df8cfa052c16a8163196e35f4144827318ae356c06f835682c719f40b18a73047a293a0b1c14b19ce1f9c0b185b91c0908361fe840508060f8407f847708e63f9407d819883fb140c21041fb880a39fa0e6c2f1207106ee32e8838835b0f7400780bf0cba39dc25a8210833b28cc62b4181a2aa1ad4470417f89ee116c07f80fb229245ac73e414581fe01960328cc7028a36c2087c18706a637ac66e82731b2d025630a8095017e12d4087417d9bd633741448c7682cb338463e82711b4505161448c64827f093c48f4121923e111c49040cb9242247c220891a818f06b400880c7129a266421e89a6818f032c063843f132d032e22484411325031e4d28011148502764598011123d026e6968271188901464fb80110375007e15e82c712e9004600f801101d20cac18786cb09da1c92026c34f076d007e00f80cb11f9007e026801f01260b440688695097a004416b83550a0a026c15a8051013a2b0c1ef81450fca14743f8409d8126034434a82d1056a0604858409b809a004416b8355003e0ae468b825101d20cac18783650ec61d6436582e2809b007c16880d10d2a12f4008832b05ae0a9415b8423009a1c7457382c5118d0136068801f05a21a5415b809300a2004416b8149054a108c12884bd0656003c187813f00de05f40c08177009a0cbc3f28d170cba396c15c83bb0036026c0ff8103026a389451f839309ca08b44fa409385a20344259404d861605f40c08cab1aba1f9413e87b71895007e008832b0a02253a008c01f009a027449b801f009a07ec0b2809d01e60064008830f018e26fc090817f14ea0d3404989f304a20cd42ce8767051505fe0fd8019009a007c04e80c7137e08e40b2830f06721b140ce836082cb199486b835e818f007c8e488ea8127022434e80930b4d02760fd8011059a3a840fd8019009a007c18780c70cfa0d7c04e82c714ea29c419c83d51bd6099c1738db0818f040c07f847105d6122a04ec67d06be3732026c1fb00223a840fd8019002203441688695063a26ac25e88c51f0e154c23487f1013a059405e827d01ce122c55e81030302361c063804c82cb004416881fb003e00640688695063a3e1c234820d135605944a6823b039a05fc8be840105ce41da0e6c01f03f60044168801901a21a5418e8f8708d208340b2894d118a12f418789c10bb60f544de80c5021e32120b2c8c51f0e154c3f882d101a21a5418e88990566003c1878fd91df227044dd86c51c9226f40628b3b09ee09e40638aab07923cba04ec2d119a634cc0e081cd1ac23724154824c803f07ec008801f013a0064118829511dd0276117801901a212f434a82d1135603fc07381fd02ca2ee4173835b10c5007e0fd801101a20c3c114809d097a1a541688ea1003e03fc0738b3f063a05f4151431da3a60ad2154c6471f0d0a8e00c88c9041b0b148b0401f83f6027400f801083fb00f435e8130813b07ec008830f04523a8414a8954803f3e1c1688695003203442008add05ce361c04c8103056e2cec10680c71f6d004606588fd03f603cc00c82a3097a032c007830f0552141436981fd11fe200430689350baa183c19282e7074610cc07f801109160aec1b18f29003e275c04e8a0c83fb0a8c154869103f61b4c00c80cb001e0c3c2ed81fd090a0c9419a86f90bf610644ea850501e6185c4eb80c509ee0db2154c0cb1fe607ec06580191206032c1878cd11e22168c332823121ae275a151c0cb054628448e489d88547032c14a89008403031421341fb921e0a5427681fb061e0804489860d11c6244419a87c90446132425384ad05460e04483837d1211080645f890f052a07ec065830f058a23cc48980d10d2a0ae4488823d08b20da43b4890b1e8238544d483812286241a0fdc915121e0c3c0fd8cd1070107ee7cf90d6833b1d8c3b280ab1e3a3c1478b841a821339ec2ad83e28197042406582bd061e0cc477384c31e520eb41df4109857a032c1988aef0212006415e80cb06620c3c77384c3077e199433981fa82130424187819d0e52132426180cb057a0efc3dd83ac833b080411c822f061e04241e882bd0662406c1c78f29095a25544648381126613dc238819c840308ec11888ed061e04241e882010c1a0aa2084c95108620c740658331061e04244a68935068a02ac3b185a90a0d0db625a836d1cbd0c764a3831d1e2629d218ec947057a032c198831d230229aa18ec33101960c3c084894d0862)))) (q (q (ReplayFast.packedGroup 6 0x4b6148805880c3198403040d581ba07fa061c41700b1028621b80588123071c050405382ae014a047c0c3079d01d619c88a680c30c0451f403987fe158420f84331e5a00f406a82050fe205e411e902b0cb600e403a8061166e29dc0dd823080eb1a840a58c53034606fc30f85ab07d20882030c3ff01aa08f47f1902b0a5e060415d841f0016018420b81f680c300e411e902b0a5e3f8c10286a101aa060415d843302963cb41ff861f0b5601841f481bf036231e463f83fb0dba301a030c205086616ac30f80390d4203540a58f2d07fe018463c808f18fd018610284330b56187c01c823d2056196c0bc85610fe21a840a58f2d07fe01840478aa5171607140dd8c3e80c300e411e902b0cb605e42b087f107fe08b455381ba807308f4815852f1fc603540c0841f0016099c01c8417012204b201cc4331e5a0354102823d1fc640ac0c0826704221a840a5861f0b5600e40df8da500ea367201cc433083e00f40c082bb040a16ac30f83ff1e5a035411e8fe32056099c10882510cb614bc0bc86a10296002c2b083e9049e0714125814905ea101c1fd803900c2066418c42518d42052c6ab8d53034606fc30f85ab07d2023c6aa4211847a3f8c20f803d04222d5a11ecef7040908460bc85610fe2035420f803d1fc640ac5b18a791646196c0e28b4f03770c1403084e482f3081435081810866052c20f803d004e002c79683ff0ac213440dd84430422068c0df85ab07d20ff411e826702f22de45ab8b6116be2c8c31381c516ca101c5a7417984ce0fa430f81791aaa023c6a941798c3e0fa412781c5049611341288d9b1b42304c1d3817884a3023c25c83ab1b31093e5ed808f17b1092e694808f1a4d08f6219841f007a08141ff8f2d0422068c2d584d1088606fc1fe83e90c3e1a840a5800b0ca2101c110822d0462023c61f81c5171508c659981c5163508b662081c5171908866288b35011e3132108c4d10ac20ffc79681bb01aa060415d8210807336945b18d9d1aae36a401c8c14842310a40d8420d988a099c69642059e5a2cec33e41f7812206c206ac0d503e3107c00581f081ab175c0c083ff0ac203541ff865d1e5a073a0f7cbdf04ce2e420c0c41f00163cb41ff8561035e02441ff8f2d039e19740c041cfa05636dc89a40638dce1cec386804b0752018a0d6ccf3036a35ca0d2c5dd176506060e781ef0302088414b81cf1e5a060468e836b022a10cc0fb818b02ea052c20f803d004e0ffc08c8d2116b633cc6b980b100fa0ea4025856b0a8206b4381870704aa1b9c0d2878883df07e40ef81ee83f32f140e38c0083ef107c00581cf01c607c679683ff0ac206bc04841cf9e5a0ffc0d18061039d068e0d185f508fe2e6c20e4061899a13e403041cf8886196421984711fb219f2010c1c7004600845dd8bbf07322c7a0d6c4330296107c01e8f2d03022d6c6b58cf31ae6012c7cc83a90e0d068e8ab84168303107c01e8b2107fe2e24013800b08663cb45e6836b17a2151c0d6852f0caa19745e3811504ce02c45e4818b02ea2f3c5d58181009615ac0488bb50b7e068c76741ad888613dc81541a783123c820c0c7831e5a2c842ee8bcc81ef0bd407b416587e6000c38a87190f561c140e7414381561e44393877f20ce11e41eb40d388761fd205cc21b06cd02b66cb8c7704ce36fa03ac3a9097101660d6805907ce05940c0865d001e0f740a1905d0782069c1dd8315096a020403a83e503e207e40fb801909ee22f472d80df002a006c069838713be02e40568a9d15a22a8c5478ab715f62b5c03f802f047906b60b281810cba00648b341818032050c02c83dd03f2003c07f83c10409053625e86b6828705940a6805905ce27241f38a690cc2050c28283e5001e0f74294838d020640f20a6c05902ca06b40fc82ca828707e40b282e706a20a6402c81ad059501d60b281810422050c1738074828707dc0f880590c7207e40b28181001e08341dd82110c3e050c0a6801901bd05366b48de917e2429469f4143829608b40a180e1029908b614d825901be232a108c1f900b20594007820d07761974165420d830201640b283dd03f214a42ca867b0032459c12e86150532081606f817c834f0bcc36c418180b218e40b283dd07ce07e4007834b07220f040c086f120ba19848b38a690c2906761c0891706ea24620c0c34b0fa505c600c834e82cb03fc02c81f9003205940b8817f869e0cec8c8417189520a920b2c019013a0594008831682cb0b9445a41418422228a06fc24b063e0504194801112d102a619180a9188e09cc62a40a984e21f2a02cc171003203fc0fc818123220cec0fc805901fe00640b881f7033a06040bf919100ca15640f881a701be416c7f2867d02ca19643798735131a169422480a8834f0194040916b0d6a0b3c153825082ff01948a3817f083906060fc805901fe00640b881a701f6019435a86ad0ab202048b5800f069e0d54150820d030212946db86750e6a0fbc201832102ca0e6c06341a783f205c407f8065010245ac00c8059001e037c8aa905b0cfa059427c86590e6a069c270840b069e031c2368385054212941ce832e834f03fc0fc817100ca45542ac8fe50fc202048b58019040a283a0b8c01901fe01640f881f903ee108c12780fb20ba05c414c8a6906a20d64294865f0cc2451c10286f082e3) (q (ReplayFast.packedGroup 6 0x122a01dc01905a612f407f8193031e3e1c34888bd01a5009602c80ff1fba003c037832f04a20b4c25e803b222200940ff81b306420de433b8f87032900ee00c805901fe3f74007806f065e01cc12884bd04ba098408186951f0e361c0ff803b019a0de42e881f4822f0b4c07f8115897a0cfc19d80ac80c3108c03041138e723ef451381cf00124532085c21d06cd042624b849d13fd041e7498108818312bc060839f12d5007e02c8011003e0c3c105898120923ccc3eb87dd0eb21d4c16f828b033e047c0ff40dd8cca435c06e40e38b7e038a080c01900b2097412d852f0cc2197c00d86f1037a19040ff40d3830e0d4c06940e38a8e0fd42f08e63000503761c18011149d02a62aa8ea6812f14bc00d81bc80f73b6c0de40639c8a07fa028c40d079a12641cb903a806f00a40454023804619fa016c62f009600b41d49045092500d611785ff008207e4600805103ba300c5f68409071200e45c18bf11e5a301401b8035042a2fdc09885210aae20b45fe8bdf04d22f940d38175034a2caa020c22f03be076c0e28ddd1a9a00e4704806300821f14118406383be076c6ee8f2d1bea08bc01c8e09038a35340988f350a42155c4168e011b5a09a46e481a702ea2dfc0898d0e80a317fc11781f9180218942de81dd17da00e47968c0517ee15141b58037029600d409885210aae20b45fe8bdf0ad20454134865717ca1e1c28d81890ce21dbc0948b2a806b010401a40379e6a114c01ac7c50919008e04b81d703b22f8c13281068043052417780dc803b008400e824d04890086796824d007200740a480ff020611dc01082ef091a093400e80ff0072040c79684770042008c0fb805080470524126801d01fe00e40818f2d08ee008417782e9022e069c03b8023022e052c0c5817500c600bc01b8b7d1bfe34346f980351bc9018e63f8c7918ea2cdc61b83a9023500de01782751b3a369467c8d9516c600d61078062804735dc62982751aad00860a48f2d0072047c0108491006a3474011811902ba1c2414082e71abe069c0548b5b021605e40d640239e5a347401c8149004212440e181d306f630ec3b7827505023a0c68a80e3034e02a45a68023006e113c0df8d1f051a04f201bc1a7169a3cb468e854b0296062c68f866f00f500d601c802109223cb40e18bd1176a2e245e6846b04ea0a045e380e305ce069c0548bcb16422eac10d826f02f22f3a010cf2d007200d40108101038e1d7c5f98bff05ce00dc1408bef01c608240d38b2901522ec40aa806317f605e60c5844e81530a6c0ba81be804300e401a8f2d17821a6c5c3827505022edc07182e7034e02a422781bf05360082054c18b02ea008201ac1c503be09da00ec24d02920074079810319320f6487881791cf500762fa83e9049a052407980ff020608b40e581b5003a06e422b847b0a76156c8a480a905e607ec01a83d303822e546588c91195a01f41d290ac83830a2443f403581fe00d40eb81c105122e1a01ac0ff006a093424381c9170a2e745d08465074a0ddc3198775149a19bc3d682390b2107260e28c21193611941c040a9803a02a43b0827304ea07220dac24d029203cc081822d01fe0bbc05482790f8e075c0da4279829203fc12680f302060bdc20981cb8292072c177916a845b17d41168559018611ec2e481ca846704b4061407b875215ac03d858e82bb352c64f8f2d1a82152c0ae8c4304ee114c69b823304f63fc213bcd4b02ba03fc62142339e5a35040d3823316a505767968d410a960a0413a8d311a56069c5a98233089e06fc6a3828d05363ab4676876f0ad6057474190cc846700cc0a5818b02ea060c6a38ced1a420ea42b5806300f608cc2c6426d8ee60dea116c4d90fe202048dd407580ea004411641b995a606e40e081c5150103de17482ef01ed094625e82d30665018603084e4842309b46a741eb9f460c820a1c8f50286241478688aa8287094449188f5013a1b4c02b891f1156026448c81eb126a239448d87a5028627920f5c91f09da24840d885d90f221e4c0558f050db613240f5409d813a0e0427b891f124a01d406288ab09da40147c88904813b247c25384e9042224140798e150f2a1e3c3c98f050b261e44231892500ea1b14825809d0ce602f4143846712461fa41b9819d12320a3c49082e112361204472425584a2248a108c9250422247a128c91f052a22aa127c03d1385092e1d589b0847b128c258423599c6323c0ae8b40846336b413a8c8480eb01d4492422d80ea22da110c00f078a053203dc3a90f5a1c3403d420b84160d1c4c7833d1409087e290914084170d1c50c418f8326063a0b0c8030f061afa04ec673093d01d60b0809d061e015c03a8f0e82c322ac008918b02c200443628019013a0c3c04c822b1232177c8e340578cca015a0b0c161120a00444544161813a13b40b0820b04234014455420b8d9a02743dd83ad0145027e1ca90d680af435c02b40498416210c024809f0e8906d653f8a9104ea2a2a0bccc990505044e0da823302f104460888113022a33aa0e5c21f046a072c0e08a88840b2aec55e84e483ef10a40dd8410837f3cd4095800d1d6906ee237800b0d8d048e33b90d6811f24d426f8613141610b4091808e836313ac4a440a78396029a0d7cea10571068e28f81ae83031a4413b4179805a123a0abc1a708c1) (ReplayFast.packedGroup 6 0x11441d0858d0f4e1e34741875100f101ee3a18e690e021d2403cc139057a090203ac56b00ea09042fe874d057e1eac02e4075858e0af4064805c80e70fa40398e6e80d7018c10381c5167e062400d81770296200c01a8fd30e861d1c73487010e0a1d2412082bd02721444027909480c7071402c807d167e062400d8177100600f46858d0f0c5e14f42df8035009e17843d88e6910860b246078d1100b701647d38f6b020601cc2078eb6809f16fc0e983e907e639bc85083a11bf234240298d70806b200c0e9814b02ee00d46b68df11a0e14f47e982070e8639a43d5874900ba0b1c120403583a6038a019c03d144e036400f80331d09007e6fb828118f5006e0058d611a66071402c81ff1b9200f44018dc50c5e006c74787390a3a37042fc820721b233f200dcdc90a7a18bc2df814b02ee33f42b5805301220e841f48e6f2229004e34c8b90801f002c01a8d79052e2f52005c00b0032013c00d8011001e004c4bf80091dea26ca009c013001e007c01cc00901b9007e00581ed00b207a470480090071004e00f8013001219f427b80750d3a1bcc3678200809f006c0088013001e002c0f4894d12fa259411b83291ad1007e00d80110026007c4b9897d064e094c6cb9059117a002c0f6817d1e7a043a00fc01b0022002406e80c1001213b400581e9003d00e66738549180a35f431786250c6238147058dfd2176307c03c8061029616e43f3401b80120952009c009001607b4009867d007203fc00d86148073004c33e800b03da020c07f806504b6025c534401386aa03fc00940238046380c70086251ae9004e004845b09ee04d40278a0f0d9e109a007c0130016016401c845b03d2141427b81ed0012003c03186cf01fe016a030c0310475016e27b84268027016c07780fd0025016e00581ed06aa002401c845b09ee025406f8cdd026a01ac03091531b2e09cc6f5400f801607b40f4800f1c4a10543f5834f079d00e6004867d0102040c02d800b03da057c01c830300c1016e043807a8073002c0f6815f026a00e403084d700b5018609a80610686139436783f080733cf48b382990cc200e2040c00b03da002433e81448073095c2724013801607b41aa80df02fa396c8c8400d8d6619f449d87cf05aa2cec06883b31d51002e01c800b0b92052417782f7001a028404080c309f2192407b846f0376004c00482f922d5016e58c820505122aaa005c149001a07c4004814905ea0bdc214867d09ee01ac1b7800a8073016c04980390b923b5c050808105ee13e407b403980b600e4122409380b600e4160405b801a0522020c00f00b612d40f5400d81fe024c17781ed037602940208489001a2cfc21482f705ea040c084819901cd0296177848c81270bbc0a24083836e18541778f3c809b2f7c5d38271172100fe00c84f700ea00fc06284b721ae060410f8fe5233d00fe03a8019009a0d3c01f404d89ee1a4422e80f900b2003c06a8197009a01de50983711f2901363488019069e1bda01fc1f3031601d40078127078205d400c81ed00b2050c4ae8de71bc635a431781d111d9008e4948d790c4218bc6bd402195c22aec1388aa880370a64032400d830601da005c019157a2aec4ff81e4801300240058d8701a20b447c386950036008425e809316760f0c01f82ab07d60c72005c01b0042002445e801904923ae40068a2705de090a004c01b01521584010812b0032006c01080a9009a1acc35682d1097a289c0048561025601640418fbd1ffa1ce40d18b3b039e1fc4294865b028e035c07d81030282002c3278653233e07f430e400b850a009c005800900b21ce418780b7128616ec1f48f770742029408289630dca0e040118079090a151c10c40b7849e103413182ac815302a400c804d01b60b440bf4051846a2d14028827102a63202054c04d01b60134010916b003602a404082490d661ab416880e118c638d40f08140815300841248244804737c468380231bea05645bb4051968a09c461a81691661013602684bd047a024c858805100760084227812f00320d4c08a4051809a006c25e823d2162154c0498021001e0edc01d844f02e1013600d8021010600ee07f848a804b30043178bfc804737d43178df08037006c00c8023007605e40a6869100e9008e07f80650036006401082ef0492090a00dc8c502920094026825d0cc2108c05b85210a5214bc347825b0036088401181cd00b2008425e8505020212942da80a907720ed40818050809b03fc03280258076036c012403b897a1e6435c880304790096462802101ea12f4007803b0d6e155c02680248077231401080f50d2200960c383531bd6365c13a8c76804723141a98187021e089c0be4021897a0b4c07f80210d723e04073818d0c29008607f825105a612f400780211f9608f42178fd9003a0064011833704bd008e16980ff004212f411e8fd9003a00640498fcb2136045a010c0730042126c2818fd908aa031c5834021804a055c07f8fdd001e01bc1978073097a0944010818f0d1e1254081800f029200ec4ff841d03c9008601280211fb20072010c0ff05a61a3c01281571fba003c037832f00e609440a4803b083a0084011403b878e445a012c4bd0032009440181611f0e1a441a98116804b01cc16980ff00760334012849b0a063f6422a80c72115033616980ff0cba))) (q (q (ReplayFast.packedGroup 6 0x2c00d80091a9e2e046738c0500ca382400f8d13010a054405c8c1f00aa05f2004c01b001e0024010916b0022005400c8c8e802b004400d800922d600840078015003305ec07282a6802b33ec1388c38802300cc00d8009009a016409980150032464402a81e7003a004408587ec803b00040058ca316821e6c388816e80330164000800b0032328c5a08ce5198e086c02582d90526143a00cc01101721fb200ac00922d6003c000814b001a0142008c00b013500260198059001e0064000800b0b3222f414d801119462e9c5a08ce519ba323c01480090436157c68c83f519bd00460078019117a0a6c2cc803300b20004005801116aa2cac5bf8b7516960024018821b0abe078c68c40118016003c00c88bd0536322472d80af051a1664019801b00b200446778d0f1766152400485530abe342c683816907ea029a008c02b00660164005804b02a200446a68c011bce01f410d81370e6e1d0417d86fc80230544025802b0066003c00c85490efa28ac39885170ad61c0c12b801103220032008c00b1a9201f45fe400f80320524007848b0c2a1974022400f80b2005401c800b03e6007401181ef023a00d401e800f0022099c696807d006e1c447348fd3059233ec2558dae802300f40f9805900163114023805a801f05ac02c811d001600441338c45001e3022008c00b1a5a305c007c5bf001e004485b40238072005400e80230aae00260048e76804707cc02c80010016353c5c08d7d180a382403e803702d61c54388870b1cd22a7c7e982c9183e344c2558e0a803b07cc02c80190002002c00e8c87162e353c5c08b131afa30147028e0904ce01f401b862f1b621c4401d8e691a26439434682091bd5007600c801d1fc6452c37f88bc803b07cc02c800b03de007408e803502da18bc01e8023015a0d6c123874b0e2600dc1064023807a007402c811d03e600d4317816d0016013c1338c45155612840118c08809f00f400e8059023a07cc01a862f02da002c6968ae30942008c60b403d800200f459c4023803a07cc01a816d00b2047429e8022806b315c1338d5a804700740f9800b006a099c622802318ad00d600e81f3001634b46ad80238b7e008c027401d803a3202011c07d0052022c38a870b002607cc02c830f07d20fd41fb83f3006a0174011864f129a414c3ef8f41107e019a01ac1f300b2000402d819b0e7200d202ec1131faa049415782b100ba00d403383a11e5d017663d8c7d1e5e0ec47e4401580720064000800b1b9a2da46998ae915d600cc02c8dc90b7e2f9403e801503e6358401b80130e221c647308e690e0a1d3c7e988430592439467e8c191b96082485a84ab1b7e052c6e2868d0c5e14f46c482470bc20b6c16e919909e60fb481b401597ca01646e48001001634cc00c848b19a6396c00a801b0a9201f4030814f0eba059a02dcc57190a010461c404f806e18bc79f403780fa00da024cbd51af235a403e821b21c900fe0258137027a081c6ba401f82f60a6c00f403380320522001c03f07d20a340198002808300a47e9807d1d79006607f8018807b00045b4826716cd00d66e082671b3d00766e282671b4d006600c80f30016002400e867d08b613dc59d820108e20bac32d916b020e079200ec00901ba0064000800b1a9e2e0400e8035180a187c79681c503a637dc6be8e0900e2092431e86491c0a05cc7058dfd0496344a019d1970279004e03e80291d7a28da007c07f00910006070800100162a4c54b8bc517ca00cc59f803d10062f540078bfd00b23004012803b176605dc5138c0501b2004a01dc53d0b7e05b4103856b00f61cf404890e503521e341ed80eb00ba13cc2654033800203845f28a9900162e9c13f827d04ca30145c88bdf016a396c01981e5003100ce0968559006608ca00dc00b0486006a000c0e1000200ec020865d01fe01160818009084e19f2020c0e100020b2a01ac00b042100ce82e8041017d007e00482d4803701640ff4001806a01f40008739007a289c59f800f100603fc02280e10066006c027801f0c5e0fd46be816318ad013e7028281190100ce01a80450b7e01f401e80011d1e14ec39c8b3f001e0384019801a808b2cfc01e800f01fe000451380591c12321414080e1003500d601e80010e72289c59f800f00b2002c6a680351a9e350c00187150ce609b2000cb3f007a003c02c88030016052c0c4801b000235246a68d250c5e14f407f8c450502099c6a78d2d0cba013c0228d450ca605941638920809f197407f81ce808b42841de8e6d001211d201ac00b167e00f400780591a9a0fa41f983f51a8a42846a14001967e062400d8177029600f40078059100600040318d7519ea35e42b585bf006a14f4046804f182217843d8804500b635ea007c445001d018e30f8177167e000467a88031aea15ac03e814b00b235e4011853d011a18b46088d71084a410422a83e907420ef410c8d6c80032cfc0c4801b0296200c0e2805900c6081c0358023000201cc2b5823f0e9a1c0409c8075851a050a039c207038a016403e8e010b7e4082000c207038a016403e8011057a01cc7008fd30e861d143808e61026e000404540738c5e15ac31989f91bf63dac60e406b80c6081c0e2805900fa2cfc0c4801b0296200c0358e011f3a15ac60e807b03560b242898e0700ea0fa4039826b084a) (ReplayFast.packedGroup 5 0x744964001800200640048ea112f500260008ef5125900064568917125a005c00e8907125a1a7404485fb069a1b4c079800904b2002c00082d122e201dc0918099001a187c07682ed0f2e1efc31a8926801b003448b401f863613b40c2847d0445007619580e906261b2c0ad8f4501561d641128f02802f24b448b8ea1143e223411b89ec800f001c456400d846e239a003c007125a005c48b800d06ba0ce4276822b237a33448028a1c800f245c496838f0622001c483400d801a005e0038916801b245c496800d063608a2006c97b002e00344ca4017922e25ec196809f1259003648b832d125a129c3ab4007925a3344079800d000e3c4c5044007932a0ce400b8a61125a007418d80a31b0e09a40034017802e24b200ec0f3001a1b1418d87bb071e265200dc019125a3a847c4896e80330a544964015835e001418d8142800300040864013800203c2008c00100d9003e00087e8801b0004161400b80020c22004c001060d001e0008d92800b00040024003819e1f54073400181fe0004005803300b200240f980150032000c5bf8d4d1af2343c01b820702aa012c38a87110e0239a417e813a8007006400a8039001e00cc004801103e6002c00187390036001c5658cef1a0e003403e80b31a15001e0198059001207cc00a80190072003c0018739003600445138027039e1974003800b02aa010400e8ad50019001e00581111a4a315c0ea8d6d19ea356c03e8e5906d6012c0588006800700440f980590016052c0c58003003600a400f8d2503aa33d40098e58803f002c00e8cef1a16341c03e80b2803b002c0208d43005a352200dc0590002002c5aa8b3916ba2d2c0f18207005e3462001c18b024a00442b081f30002002c0018b5516722d745a58b7b0b7e081c017853d0c5e346402983e90085000e008818b029607cc00580290006349467a807d0116004e0058d2500b21c5438887011cd200fc0248a3704a616646ad40038316002c0018d0b00823522001c14b0022002c29e862f000633bc5628ac900fa16fc01b80130e221c647308e690e0a1d3c87285e1048e07441f683f70d9646642cc87d719f60b6c39040038052062c09281f300020a7c1d08e6f00063f6a00cc015006600240f98059001e00040058b2b178a30045ea8bb30b7e055400c818b004a2ff429e856b005a014c0488e9d17ed0066019800903e62f540008b2b002a2ecc0aa805918022a6401c800f00221ce40068bf7005a2ff200ac039001e00cc004801102ea044a008c1f300b200040058d4f170230146be8e0900fa00dc3888e6910863f4c1648c1f1a26085c70540098066016400780390002)) (q (ReplayFast.packedGroup 4 0x2c3c8800f015613747e088f501a20b440738003065e13bc00940018286247c00388ab0002003604c890480030024490809d123e13b4348800709f222ac3fd80d1097a0b440008e17234e112c472845f0c2e06841bf400181a203a4490891f09da027428287fb00020c342568fc50f2a1de447283410016003c07384dd00be1f54241832f075e01bc2c288c0801703141a44009802a0272003c8ab0ff6027448c8009086a002c491891f000e10e4047891a8017246404e80690872001c09f891b02860e5c3d084d91111002612a8919013a005449085d9001201d447a891f09e6034402b84bd05a2039c8e787930ef63c141fc8f2b1c761b6c1b989050d862cec07980bb069a00440ce4009923e02f406280571dfa0e02002c31b0009001e09089188003000400580070012245c00a892d12f6266c2578313001a265410990d6801b001c4968001002a002c4cd84af001225ec48b83130405002e000892d000e005414a893080130024000c001125d0026003801b002a24c2000c8ad000223dc48b892d0012241c04c88e7003e249a004c3310ea9001e0038932800300040038917001208dc4f740098002001c0048a5b125a26740d887970f7e0a5453384470bb218dc2bf8f8680130004003892d0012288404c899c80130004003899d122e) (ReplayFast.packedGroup 1 0x504aa001c455891f001a002404e80010196247c34880070a0a22ac3fd91cf097a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24162 : (runProg 6 (evenMask 217) (s24162,get4 s24162 0) p24162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6711 := (m.poolC false [57, 63] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h76 h78 h80 h87 h90 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24162 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4020 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1145 u70 70),(R Z5666 u96 96),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1980,(R (R (R Z7033 u64 64) u70 70) u128 128),Z1980,Z1980⟩,⟨Z2797,(R (R Z7845 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z231 65),Z4640,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1323 26),(R Z6042 u70 70),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2222 43),(R (R Z7286 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4846 u8 8) u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1510,(R (R Z6628 u64 64) u128 128),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7536,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3322⟩,⟨⟨Z1025,(R Z5265 u79 79),Z1025,Z1025⟩,⟨Z1772,(R (R Z6883 u64 64) u128 128),Z1772,Z1772⟩,⟨Z2645,Z7689,Z2645,Z2645⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4232 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1162,Z5724,Z1162,Z1162⟩,⟨Z2028,Z7189,Z2028,Z2028⟩,Z2841⟩,⟨⟨(R Z323 u8 8),Z4728,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1392,Z6174,Z1392,Z1392⟩,⟨(R u107 Z2239 107),Z7421,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3052⟩,⟨⟨(R u26 Z894 26),(R (R (R Z4864 u8 8) u72 72) u96 96),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u78 Z1553 78),(R Z6719 u70 70),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2508 113),Z7574,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3447⟩,⟨⟨Z1044,(R Z5288 u79 79),Z1044,Z1044⟩,⟨Z1837,(R Z6941 u70 70),Z1837,Z1837⟩,⟨Z2666,Z7718,Z2666,Z2666⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4492,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1223,(R Z5768 u96 96),Z1223,Z1223⟩,⟨Z2057,Z7222,Z2057,Z2057⟩,Z2873⟩,⟨⟨(R u26 Z479 26),(R (R (R Z4789 u8 8) u72 72) u96 96),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1420,Z6366,Z1420,Z1420⟩,⟨(R u45 Z2300 45),Z7440,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z983 u87 87),(R (R Z4886 u8 8) u72 72),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1586,(R (R Z6792 u64 64) u128 128),Z1586,Z1586⟩,⟨(R u49 Z2525 49),Z7614,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3519⟩,⟨⟨Z1096,(R Z5411 u112 112),Z1096,Z1096⟩,⟨Z1878,(R Z6967 u70 70),Z1878,Z1878⟩,⟨(R u49 Z2694 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4560 u96 96),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1305 u90 90),Z5804,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7244,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z4814 u8 8) u72 72) u87 87),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1488,(R (R Z6530 u64 64) u128 128),Z1488,Z1488⟩,⟨(R u109 Z2326 109),(R (R Z7478 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨Z1001,(R (R (R Z5225 u79 79) u87 87) u96 96),Z1001,Z1001⟩,⟨(R Z1647 u64 64),Z6834,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7651 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3613⟩,⟨⟨Z1112,(R Z5539 u87 87),Z1112,Z1112⟩,⟨(R u109 Z1925 109),(R Z6992 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2757,(R (R Z7796 u64 64) u128 128),Z2757,Z2757⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4034 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1150,Z5674,Z1150,Z1150⟩,⟨Z1990,(R (R Z7052 u64 64) u128 128),Z1990,Z1990⟩,⟨Z2810,(R (R Z7851 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z239 65),Z4664,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1327 26),(R Z6056 u70 70),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2226 107),Z7398,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z747 u16 16),(R (R Z4851 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1516,(R (R Z6686 u64 64) u128 128),Z1516,Z1516⟩,⟨(R Z2457 u16 16),(R (R Z7556 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3352⟩,⟨⟨Z1029,(R (R Z5271 u79 79) u96 96),Z1029,Z1029⟩,⟨Z1779,(R Z6905 u70 70),Z1779,Z1779⟩,⟨Z2649,(R (R Z7696 u64 64) u128 128),Z2649,Z2649⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4242 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1166,Z5749,Z1166,Z1166⟩,⟨Z2038,Z7193,Z2038,Z2038⟩,Z2847⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z4773 u8 8) u72 72) u79 79),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1397,(R (R Z6230 u64 64) u128 128),Z1397,Z1397⟩,⟨(R u43 Z2244 43),Z7425,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z930 u90 90),(R (R Z4869 u8 8) u72 72),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1574,(R Z6727 u70 70),Z1574,Z1574⟩,⟨(R u113 Z2512 113),Z7583,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3465⟩,⟨⟨Z1064,(R (R Z5298 u79 79) u112 112),Z1064,Z1064⟩,⟨Z1853,(R Z6946 u70 70),Z1853,Z1853⟩,⟨Z2671,Z7727,Z2671,Z2671⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4520,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R Z5773 u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨Z2066,Z7228,Z2066,Z2066⟩,Z2882⟩,⟨⟨(R u78 Z503 78),(R (R Z4798 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1428 26),(R (R Z6399 u64 64) u128 128),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2311 45),Z7444,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R Z988 u87 87),(R (R Z4891 u8 8) u72 72),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1591,Z6801,Z1591,Z1591⟩,⟨(R u49 Z2529 49),(R (R Z7626 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3545⟩,⟨⟨Z1100,Z5491,Z1100,Z1100⟩,⟨Z1882,(R Z6972 u70 70),Z1882,Z1882⟩,⟨(R u113 Z2714 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4570 u96 96) u112 112),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u26 Z1311 26),Z5825,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2177,Z7249,Z2177,Z2177⟩,Z2949⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4820 u8 8) u72 72) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1494,(R (R Z6565 u64 64) u128 128),Z1494,Z1494⟩,⟨(R u45 Z2330 45),Z7489,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1005,(R (R Z5234 u79 79) u87 87),Z1005,Z1005⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z6847 u64 64) u128 128),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z7666 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3618⟩,⟨⟨Z1123,(R (R Z5548 u87 87) u96 96),Z1123,Z1123⟩,⟨Z1943,(R Z7006 u70 70),Z1943,Z1943⟩,⟨Z2773,(R (R Z7816 u64 64) u128 128),Z2773,Z2773⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4190 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,(R Z5699 u112 112),Z1154,Z1154⟩,⟨(R Z1994 u70 70),(R (R Z7117 u64 64) u128 128),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2819⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4682,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1365,(R Z6094 u70 70),Z1365,Z1365⟩,⟨(R u107 Z2230 107),Z7411,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4855 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1520 26),(R (R Z6708 u64 64) u128 128),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u49 Z2490 49),(R (R Z7565 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3372⟩,⟨⟨Z1033,(R (R Z5276 u79 79) u96 96),Z1033,Z1033⟩,⟨Z1784,(R (R (R Z6916 u64 64) u70 70) u128 128),Z1784,Z1784⟩,⟨Z2653,Z7703,Z2653,Z2653⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4404 u87 87) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1203,(R (R Z5756 u96 96) u112 112),Z1203,Z1203⟩,⟨Z2046,Z7200,Z2046,Z2046⟩,Z2856⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4778 u8 8) u72 72) u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z6304,Z1404,Z1404⟩,⟨(R u43 Z2250 43),Z7429,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3092⟩,⟨⟨(R Z934 u90 90),(R (R Z4873 u8 8) u72 72),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1578,Z6750,Z1578,Z1578⟩,⟨(R u113 Z2516 113),Z7593,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3495⟩,⟨⟨Z1077,(R (R Z5306 u79 79) u112 112),Z1077,Z1077⟩,⟨Z1864,(R Z6955 u70 70),Z1864,Z1864⟩,⟨Z2675,(R (R Z7732 u64 64) u128 128),Z2675,Z2675⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4530,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R (R Z5779 u96 96) u112 112),Z1254,Z1254⟩,⟨(R (R Z2097 u72 72) u112 112),Z7233,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R (R Z4803 u8 8) u72 72) u96 96),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u76 Z1449 76),Z6420,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2315 109),Z7451,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z992,(R (R (R Z4897 u8 8) u72 72) u112 112),Z992,Z992⟩,⟨(R (R Z1620 u87 87) u96 96),Z6809,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2549 113),Z7633,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3551⟩,⟨⟨Z1104,(R (R Z5522 u87 87) u96 96),Z1104,Z1104⟩,⟨Z1887,(R Z6978 u70 70),Z1887,Z1887⟩,⟨(R u113 Z2725 113),Z7778,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4580 u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u26 Z1315 26),(R Z5854 u112 112),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2202,Z7263,Z2202,Z2202⟩,(R u26 Z2962 26)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4825 u8 8) u72 72) u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1498,Z6590,Z1498,Z1498⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7507,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1009,(R Z5250 u79 79),Z1009,Z1009⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6853,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩,⟨⟨Z1130,(R Z5574 u87 87),Z1130,Z1130⟩,⟨Z1956,(R (R (R Z7015 u64 64) u70 70) u128 128),Z1956,Z1956⟩,⟨(R Z2782 u126 126),(R (R Z7826 u64 64) u128 128),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R (R Z3991 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4210 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1158,(R Z5714 u96 96),Z1158,Z1158⟩,⟨Z2017,(R (R Z7136 u64 64) u128 128),Z2017,Z2017⟩,(R Z2835 u87 87)⟩,⟨⟨Z315,(R Z4696 u112 112),Z315,Z315⟩,⟨Z1387,(R (R (R Z6100 u64 64) u70 70) u128 128),Z1387,Z1387⟩,⟨(R u107 Z2235 107),Z7415,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4860 u8 8) u72 72) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u26 Z1530 26),(R (R Z6712 u64 64) u128 128),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2500 49),Z7569,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3380⟩,⟨⟨Z1039,(R Z5281 u79 79),Z1039,Z1039⟩,⟨(R u107 Z1819 107),(R Z6936 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2661,Z7712,Z2661,Z2661⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4474 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1212,(R (R Z5763 u96 96) u112 112),Z1212,Z1212⟩,⟨Z2051,(R (R Z7214 u64 64) u128 128),Z2051,Z2051⟩,Z2867⟩,⟨⟨(R u65 Z449 65),(R (R Z4784 u8 8) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,Z6342,Z1412,Z1412⟩,⟨(R u107 Z2276 107),Z7434,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3100 u128 128)⟩,⟨⟨Z958,(R (R Z4879 u8 8) u72 72),Z958,Z958⟩,⟨Z1582,(R (R Z6763 u64 64) u128 128),Z1582,Z1582⟩,⟨(R u113 Z2521 113),Z7602,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3501⟩,⟨⟨(R Z1091 u87 87),(R Z5374 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1873,(R Z6961 u70 70),Z1873,Z1873⟩,⟨Z2679,Z7739,Z2679,Z2679⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4540,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1293,(R Z5787 u96 96),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7238,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4807 u8 8) u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1477,Z6484,Z1477,Z1477⟩,⟨(R u109 Z2322 109),Z7459,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3153 u126 126)⟩,⟨⟨Z997,(R (R Z5208 u79 79) u87 87),Z997,Z997⟩,⟨(R (R Z1624 u79 79) u87 87),Z6824,(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u113 Z2553 113),Z7641,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3589⟩,⟨⟨Z1108,(R (R Z5527 u87 87) u112 112),Z1108,Z1108⟩,⟨(R u45 Z1892 45),(R Z6985 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u62 Z2748 62),(R (R Z7786 u64 64) u128 128),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4608,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1319 26),Z5988,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2212 43),Z7274,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4842 u8 8) u72 72),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1503,(R (R Z6600 u64 64) u128 128),Z1503,Z1503⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7518,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3263⟩,⟨⟨Z1019,(R (R Z5258 u79 79) u96 96),Z1019,Z1019⟩,⟨Z1755,(R (R Z6873 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3654⟩,⟨⟨Z1139,Z5660,Z1139,Z1139⟩,⟨Z1964,(R (R (R Z7026 u64 64) u70 70) u128 128),Z1964,Z1964⟩,⟨(R Z2786 u126 126),(R (R Z7836 u64 64) u128 128),(R Z2786 u126 126),(R Z2786 u126 126)⟩,(R (R Z4008 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4026 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1146 u70 70),(R Z5668 u96 96),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1981,(R (R (R Z7035 u64 64) u70 70) u128 128),Z1981,Z1981⟩,⟨Z2807,(R (R Z7847 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z232 65),Z4648,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1324 26),(R Z6044 u70 70),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2223 43),Z7288,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z4848 u8 8) u72 72),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1513,(R (R Z6650 u64 64) u128 128),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7538 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3325⟩,⟨⟨Z1026,(R Z5267 u79 79),Z1026,Z1026⟩,⟨Z1774,(R (R (R Z6900 u64 64) u70 70) u128 128),Z1774,Z1774⟩,⟨Z2646,Z7693,Z2646,Z2646⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4236 u79 79) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1163,Z5729,Z1163,Z1163⟩,⟨Z2029,Z7190,Z2029,Z2029⟩,Z2843⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z4768 u8 8) u72 72) u79 79),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1393,Z6204,Z1393,Z1393⟩,⟨(R u107 Z2240 107),(R (R Z7422 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3067⟩,⟨⟨Z906,(R (R (R Z4865 u8 8) u72 72) u96 96),Z906,Z906⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z6720 u70 70),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2509 113),Z7576,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3460⟩,⟨⟨Z1045,(R Z5289 u79 79),Z1045,Z1045⟩,⟨Z1847,(R Z6942 u70 70),Z1847,Z1847⟩,⟨Z2667,(R (R Z7722 u64 64) u128 128),Z2667,Z2667⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4496 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1224 u8 8),(R (R Z5769 u96 96) u112 112),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2060,Z7223,Z2060,Z2060⟩,Z2876⟩,⟨⟨(R u78 Z492 78),(R (R Z4792 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1422,Z6372,Z1422,Z1422⟩,⟨(R u45 Z2301 45),Z7441,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3105⟩,⟨⟨(R Z984 u87 87),(R (R Z4888 u8 8) u72 72),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1587,Z6794,Z1587,Z1587⟩,⟨(R u49 Z2526 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3521⟩,⟨⟨Z1097,Z5447,Z1097,Z1097⟩,⟨Z1879,(R Z6969 u70 70),Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3831⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4564 u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u26 Z1308 26),(R Z5807 u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2155,Z7246,Z2155,Z2155⟩,Z2942⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R (R (R Z4815 u8 8) u72 72) u87 87),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1489,(R (R Z6532 u64 64) u128 128),Z1489,Z1489⟩,⟨(R u109 Z2327 109),(R (R Z7482 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨Z1002,(R (R Z5226 u79 79) u87 87),Z1002,Z1002⟩,⟨(R (R Z1648 u16 16) u64 64),Z6835,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z7656,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3614⟩,⟨⟨Z1113,(R Z5541 u87 87),Z1113,Z1113⟩,⟨(R u109 Z1930 109),(R Z6997 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2764,(R (R Z7811 u64 64) u128 128),Z2764,Z2764⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4040 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1151,Z5684,Z1151,Z1151⟩,⟨(R Z1991 u70 70),(R (R Z7081 u64 64) u128 128),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2815,(R (R Z7852 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4672,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 Z1329 26),(R Z6058 u70 70),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u107 Z2227 107),Z7399,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z748 u16 16),(R (R Z4852 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1517,(R (R Z6698 u64 64) u128 128),Z1517,Z1517⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7560 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3353⟩,⟨⟨Z1030,(R (R (R Z5272 u79 79) u96 96) u112 112),Z1030,Z1030⟩,⟨Z1780,(R Z6910 u70 70),Z1780,Z1780⟩,⟨Z2650,Z7699,Z2650,Z2650⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4250 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R Z5753 u96 96),Z1167,Z1167⟩,⟨Z2041,Z7194,Z2041,Z2041⟩,Z2850⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R (R Z4774 u8 8) u72 72) u79 79) u96 96),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1398,(R (R Z6232 u64 64) u128 128),Z1398,Z1398⟩,⟨(R u43 Z2245 43),Z7426,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3080⟩,⟨⟨(R Z931 u90 90),(R (R Z4870 u8 8) u72 72),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1575,(R (R (R Z6730 u64 64) u70 70) u128 128),Z1575,Z1575⟩,⟨(R u113 Z2513 113),Z7584,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3488⟩,⟨⟨Z1065,(R Z5300 u79 79),Z1065,Z1065⟩,⟨Z1856,(R Z6947 u70 70),Z1856,Z1856⟩,⟨Z2672,Z7728,Z2672,Z2672⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4522,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5774 u96 96) u112 112),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2076,Z7230,Z2076,Z2076⟩,Z2885⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4799 u8 8) u72 72) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1431,(R (R Z6400 u64 64) u128 128),Z1431,Z1431⟩,⟨(R u45 Z2312 45),Z7445,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z989,(R (R Z4893 u8 8) u72 72),Z989,Z989⟩,⟨Z1592,(R (R Z6805 u64 64) u128 128),Z1592,Z1592⟩,⟨(R u49 Z2530 49),Z7628,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3546⟩,⟨⟨Z1101,Z5495,Z1101,Z1101⟩,⟨Z1884,(R Z6974 u70 70),Z1884,Z1884⟩,⟨(R u113 Z2718 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4572 u96 96) u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u26 Z1312 26),(R Z5829 u112 112),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2178,Z7253,Z2178,Z2178⟩,(R u26 Z2956 26)⟩,⟨⟨(R u45 Z638 45),(R (R (R (R Z4821 u8 8) u72 72) u87 87) u112 112),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1495,(R (R Z6567 u64 64) u128 128),Z1495,Z1495⟩,⟨(R u45 Z2331 45),Z7490,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3250⟩,⟨⟨Z1006,(R Z5247 u79 79),Z1006,Z1006⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6849,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),Z7669,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3619⟩,⟨⟨Z1125,(R (R Z5550 u87 87) u96 96),Z1125,Z1125⟩,⟨Z1949,(R Z7007 u70 70),Z1949,Z1949⟩,⟨Z2776,(R (R Z7817 u64 64) u128 128),Z2776,Z2776⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4198 u79 79) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,(R Z5709 u96 96),Z1155,Z1155⟩,⟨(R Z1995 u70 70),Z7123,(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2821⟩,⟨⟨(R Z272 u14 14),Z4684,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1371,(R (R (R Z6097 u64 64) u70 70) u128 128),Z1371,Z1371⟩,⟨(R u107 Z2232 107),Z7412,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4856 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 Z1523 62),(R (R Z6709 u64 64) u128 128),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u49 Z2491 49),(R (R Z7566 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3373⟩,⟨⟨Z1034,(R Z5278 u79 79),Z1034,Z1034⟩,⟨(R u43 Z1789 43),(R Z6933 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2654,(R (R Z7704 u64 64) u128 128),Z2654,Z2654⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4410 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1205,(R Z5757 u96 96),Z1205,Z1205⟩,⟨Z2048,(R (R Z7201 u64 64) u128 128),Z2048,Z2048⟩,Z2859⟩,⟨⟨(R u1 Z417 1),(R (R (R (R Z4779 u8 8) u72 72) u79 79) u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1409,Z6306,Z1409,Z1409⟩,⟨(R u107 Z2270 107),Z7430,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3093⟩,⟨⟨Z936,(R (R Z4875 u8 8) u72 72),Z936,Z936⟩,⟨Z1579,Z6751,Z1579,Z1579⟩,⟨(R u113 Z2517 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3496⟩,⟨⟨Z1078,(R Z5307 u79 79),Z1078,Z1078⟩,⟨Z1866,(R (R (R Z6958 u64 64) u70 70) u128 128),Z1866,Z1866⟩,⟨Z2676,Z7735,Z2676,Z2676⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4532,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1255 26),(R (R Z5780 u96 96) u112 112),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R (R Z2099 u72 72) u112 112),Z7234,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u107 Z554 107),(R (R Z4804 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u76 Z1459 76),(R (R Z6446 u64 64) u128 128),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2316 109),(R (R Z7452 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z993,(R (R Z4900 u8 8) u72 72),Z993,Z993⟩,⟨(R (R Z1621 u79 79) u96 96),Z6814,(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,⟨(R u113 Z2550 113),Z7636,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3566⟩,⟨⟨Z1105,(R Z5524 u87 87),Z1105,Z1105⟩,⟨Z1888,(R Z6980 u70 70),Z1888,Z1888⟩,⟨(R u113 Z2726 113),Z7779,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4586 u96 96),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u26 Z1316 26),Z5857,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2203,(R (R Z7264 u64 64) u128 128),Z2203,Z2203⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4838 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1499,(R (R Z6597 u64 64) u128 128),Z1499,Z1499⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7508,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1016,(R (R Z5253 u79 79) u112 112),Z1016,Z1016⟩,⟨Z1731,(R (R Z6855 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u113 Z2604 113),Z7678,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3635⟩,⟨⟨Z1132,(R (R Z5578 u87 87) u112 112),Z1132,Z1132⟩,⟨Z1959,(R Z7018 u70 70),Z1959,Z1959⟩,⟨Z2783,Z7828,Z2783,Z2783⟩,(R (R (R Z3996 u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4218 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1159,(R Z5716 u96 96),Z1159,Z1159⟩,⟨Z2018,(R (R Z7144 u64 64) u128 128),Z2018,Z2018⟩,(R Z2836 u87 87)⟩,⟨⟨Z318,(R Z4708 u112 112),Z318,Z318⟩,⟨Z1388,Z6124,Z1388,Z1388⟩,⟨(R u107 Z2236 107),Z7416,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4861 u8 8) u72 72) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z6714 u70 70),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u49 Z2505 49),Z7570,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3382⟩,⟨⟨Z1040,(R Z5282 u79 79),Z1040,Z1040⟩,⟨(R u107 Z1827 107),(R Z6938 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2663,Z7713,Z2663,Z2663⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4480,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1216,(R Z5764 u96 96),Z1216,Z1216⟩,⟨Z2052,Z7215,Z2052,Z2052⟩,Z2869⟩,⟨⟨Z455,(R (R (R Z4785 u8 8) u72 72) u87 87),Z455,Z455⟩,⟨Z1413,(R (R Z6346 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7435,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3101 u128 128)⟩,⟨⟨Z959,(R (R Z4883 u8 8) u72 72),Z959,Z959⟩,⟨Z1583,Z6779,Z1583,Z1583⟩,⟨Z2522,Z7603,Z2522,Z2522⟩,Z3505⟩,⟨⟨Z1093,(R Z5385 u112 112),Z1093,Z1093⟩,⟨Z1875,(R Z6963 u70 70),Z1875,Z1875⟩,⟨Z2680,(R (R Z7740 u64 64) u128 128),Z2680,Z2680⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4542,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1301 u90 90),Z5795,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7239,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R (R Z4808 u8 8) u72 72) u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1483,(R (R Z6490 u64 64) u128 128),Z1483,Z1483⟩,⟨(R u109 Z2323 109),(R (R Z7460 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z998,(R Z5221 u79 79),Z998,Z998⟩,⟨Z1630,Z6825,Z1630,Z1630⟩,⟨(R u113 Z2554 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3591⟩,⟨⟨Z1109,(R Z5531 u87 87),Z1109,Z1109⟩,⟨(R u45 Z1899 45),(R Z6987 u70 70),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u62 Z2749 62),(R (R Z7790 u64 64) u128 128),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4612,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1320 26),Z5994,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2213 43),(R (R Z7277 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z4843 u8 8) u72 72),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1505,Z6612,Z1505,Z1505⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7521 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3318⟩,⟨⟨Z1020,(R Z5259 u79 79),Z1020,Z1020⟩,⟨Z1756,(R (R Z6877 u64 64) u128 128),Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3672⟩,⟨⟨(R Z1142 u70 70),Z5662,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1970,(R Z7027 u70 70),Z1970,Z1970⟩,⟨Z2787,(R (R Z7839 u64 64) u128 128),Z2787,Z2787⟩,(R (R (R Z4010 u8 8) u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4030 u8 8) u72 72) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1147 u70 70),(R Z5669 u96 96),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1983,(R (R (R Z7036 u64 64) u70 70) u128 128),Z1983,Z1983⟩,⟨Z2808,(R (R Z7848 u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z233 65),Z4652,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1325 26),(R Z6052 u70 70),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2224 43),(R (R Z7289 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2999⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (R Z4849 u8 8) u72 72) u96 96),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1514,(R (R Z6670 u64 64) u128 128),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7545 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3328⟩,⟨⟨Z1027,(R (R Z5268 u79 79) u96 96),Z1027,Z1027⟩,⟨Z1775,(R Z6902 u70 70),Z1775,Z1775⟩,⟨Z2647,Z7694,Z2647,Z2647⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4238 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1164,(R Z5738 u112 112),Z1164,Z1164⟩,⟨Z2032,Z7191,Z2032,Z2032⟩,Z2844⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R (R Z4769 u8 8) u72 72) u79 79),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1394,Z6208,Z1394,Z1394⟩,⟨(R u107 Z2241 107),Z7423,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z921,(R (R (R Z4867 u8 8) u72 72) u96 96),Z921,Z921⟩,⟨Z1572,(R Z6722 u70 70),Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3462⟩,⟨⟨Z1046,(R (R Z5293 u79 79) u112 112),Z1046,Z1046⟩,⟨Z1849,(R Z6944 u70 70),Z1849,Z1849⟩,⟨Z2669,Z7723,Z2669,Z2669⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4510,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1226 u8 8),(R Z5770 u96 96),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2061,(R (R Z7226 u64 64) u128 128),Z2061,Z2061⟩,Z2878⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (R Z4793 u8 8) u72 72),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u26 Z1424 26),(R (R Z6397 u64 64) u128 128),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2309 45),Z7442,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R Z985 u87 87),(R (R (R Z4889 u8 8) u72 72) u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1588,Z6795,Z1588,Z1588⟩,⟨(R u49 Z2527 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3524⟩,⟨⟨Z1098,Z5451,Z1098,Z1098⟩,⟨Z1880,(R (R (R Z6970 u64 64) u70 70) u128 128),Z1880,Z1880⟩,⟨(R u113 Z2712 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3854⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4566 u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u26 Z1309 26),Z5811,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2175,(R (R Z7247 u64 64) u128 128),Z2175,Z2175⟩,Z2946⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R (R (R (R Z4816 u8 8) u72 72) u87 87) u96 96),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1490,Z6534,Z1490,Z1490⟩,⟨(R u109 Z2328 109),(R (R Z7485 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1003,(R (R (R Z5230 u79 79) u87 87) u112 112),Z1003,Z1003⟩,⟨(R (R Z1649 u16 16) u64 64),Z6836,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2574,(R (R Z7659 u64 64) u128 128),Z2574,Z2574⟩,Z3615⟩,⟨⟨Z1114,(R (R Z5542 u87 87) u96 96),Z1114,Z1114⟩,⟨(R u109 Z1931 109),(R (R (R Z7000 u64 64) u70 70) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2770,Z7813,Z2770,Z2770⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4046 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1152,Z5687,Z1152,Z1152⟩,⟨(R Z1992 u70 70),Z7090,(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2816⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4676 u112 112),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1360,(R Z6066 u70 70),Z1360,Z1360⟩,⟨(R u107 Z2228 107),Z7406,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z749 u16 16),(R (R Z4853 u8 8) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1518,(R (R Z6700 u64 64) u128 128),Z1518,Z1518⟩,⟨(R (R Z2459 u16 16) u64 64),Z7562,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3357⟩,⟨⟨Z1031,(R (R Z5273 u79 79) u96 96),Z1031,Z1031⟩,⟨Z1781,(R Z6912 u70 70),Z1781,Z1781⟩,⟨Z2651,Z7701,Z2651,Z2651⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4358,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1168,(R Z5754 u96 96),Z1168,Z1168⟩,⟨Z2043,Z7195,Z2043,Z2043⟩,Z2852⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R (R Z4775 u8 8) u72 72) u79 79),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1399,Z6300,Z1399,Z1399⟩,⟨(R u43 Z2247 43),Z7427,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3082⟩,⟨⟨Z932,(R (R (R Z4871 u8 8) u72 72) u112 112),Z932,Z932⟩,⟨Z1576,Z6734,Z1576,Z1576⟩,⟨(R u113 Z2514 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3489⟩,⟨⟨Z1067,(R (R Z5303 u79 79) u112 112),Z1067,Z1067⟩,⟨Z1859,(R Z6950 u70 70),Z1859,Z1859⟩,⟨Z2673,(R (R Z7729 u64 64) u128 128),Z2673,Z2673⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4524,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R Z5775 u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨Z2078,Z7231,Z2078,Z2078⟩,(R Z2887 u128 128)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4801 u8 8) u72 72),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u76 Z1447 76),Z6404,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2313 109),Z7449,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z990,(R (R (R Z4894 u8 8) u72 72) u112 112),Z990,Z990⟩,⟨Z1611,Z6806,Z1611,Z1611⟩,⟨(R u49 Z2531 49),(R (R Z7629 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3547⟩,⟨⟨Z1102,Z5507,Z1102,Z1102⟩,⟨Z1885,(R Z6975 u70 70),Z1885,Z1885⟩,⟨(R u113 Z2719 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4576 u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u26 Z1313 26),Z5840,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2195,Z7255,Z2195,Z2195⟩,(R u62 Z2958 62)⟩,⟨⟨(R Z639 u14 14),(R (R (R Z4822 u8 8) u72 72) u87 87),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1496,(R (R Z6568 u64 64) u128 128),Z1496,Z1496⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7497,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3252⟩,⟨⟨Z1007,(R (R Z5248 u79 79) u96 96),Z1007,Z1007⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6850,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩,⟨⟨Z1126,(R Z5556 u87 87),Z1126,Z1126⟩,⟨Z1953,(R (R (R Z7008 u64 64) u70 70) u128 128),Z1953,Z1953⟩,⟨Z2779,Z7821,Z2779,Z2779⟩,(R (R (R Z3984 u8 8) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4206 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1156,(R (R Z5712 u96 96) u112 112),Z1156,Z1156⟩,⟨Z1996,Z7124,Z1996,Z1996⟩,Z2827⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4690,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1383,(R (R (R Z6098 u64 64) u70 70) u128 128),Z1383,Z1383⟩,⟨(R u107 Z2233 107),Z7413,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4858 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R (R Z6710 u64 64) u128 128),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u49 Z2495 49),Z7567,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3375⟩,⟨⟨Z1037,(R Z5279 u79 79),Z1037,Z1037⟩,⟨(R u43 Z1801 43),(R Z6934 u70 70),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2659,Z7708,Z2659,Z2659⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4418 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1206,(R Z5758 u96 96),Z1206,Z1206⟩,⟨Z2049,Z7210,Z2049,Z2049⟩,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4781 u8 8) u72 72) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z6310,Z1410,Z1410⟩,⟨(R u107 Z2271 107),Z7432,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3094⟩,⟨⟨Z941,(R (R Z4877 u8 8) u72 72),Z941,Z941⟩,⟨Z1580,Z6752,Z1580,Z1580⟩,⟨(R u113 Z2518 113),Z7598,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3498⟩,⟨⟨(R Z1089 u87 87),(R Z5309 u79 79),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1869,(R Z6959 u70 70),Z1869,Z1869⟩,⟨Z2677,Z7737,Z2677,Z2677⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4536 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1258 26),(R (R Z5782 u96 96) u112 112),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R (R Z2100 u72 72) u112 112),Z7236,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,Z2893⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4805 u8 8) u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1461 u90 90) u96 96),(R (R Z6448 u64 64) u128 128),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u109 Z2319 109),Z7457,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z995,(R (R Z4902 u8 8) u72 72),Z995,Z995⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R Z6817 u64 64) u128 128),(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2551 113),Z7638,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3572⟩,⟨⟨Z1106,(R Z5525 u87 87),Z1106,Z1106⟩,⟨Z1889,(R (R (R Z6981 u64 64) u70 70) u128 128),Z1889,Z1889⟩,⟨Z2731,(R (R Z7781 u64 64) u128 128),Z2731,Z2731⟩,Z3868⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4589,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1317 26),(R Z5867 u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2204,Z7268,Z2204,Z2204⟩,Z2975⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4839 u8 8) u72 72) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1500,(R (R Z6598 u64 64) u128 128),Z1500,Z1500⟩,⟨(R u109 Z2360 109),(R (R Z7511 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1017,(R Z5255 u79 79),Z1017,Z1017⟩,⟨Z1742,(R (R Z6862 u64 64) u128 128),Z1742,Z1742⟩,⟨(R u113 Z2605 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩,⟨⟨Z1134,(R (R Z5580 u87 87) u112 112),Z1134,Z1134⟩,⟨Z1962,(R Z7020 u70 70),Z1962,Z1962⟩,⟨(R Z2784 u126 126),(R (R Z7829 u64 64) u128 128),(R Z2784 u126 126),(R Z2784 u126 126)⟩,(R (R Z4002 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4228 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1160,Z5719,Z1160,Z1160⟩,⟨Z2020,(R (R Z7169 u64 64) u128 128),Z2020,Z2020⟩,(R Z2839 u87 87)⟩,⟨⟨Z320,Z4712,Z320,Z320⟩,⟨Z1390,Z6140,Z1390,Z1390⟩,⟨(R u107 Z2237 107),Z7417,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4862 u8 8) u72 72) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 Z1534 62),(R Z6717 u70 70),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2506 113),Z7571,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3388⟩,⟨⟨Z1041,(R Z5284 u79 79),Z1041,Z1041⟩,⟨(R u107 Z1828 107),(R Z6939 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,Z7714,Z2664,Z2664⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4484,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1219,(R Z5765 u96 96),Z1219,Z1219⟩,⟨Z2054,Z7218,Z2054,Z2054⟩,Z2870⟩,⟨⟨Z459,(R (R Z4787 u8 8) u72 72),Z459,Z459⟩,⟨(R u26 Z1414 26),(R (R Z6348 u64 64) u128 128),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7436,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3102⟩,⟨⟨Z960,(R (R (R Z4884 u8 8) u72 72) u112 112),Z960,Z960⟩,⟨Z1584,Z6781,Z1584,Z1584⟩,⟨(R u49 Z2523 49),(R (R Z7604 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3506⟩,⟨⟨(R Z1094 u87 87),(R Z5403 u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1876,(R Z6964 u70 70),Z1876,Z1876⟩,⟨(R u49 Z2682 49),Z7746,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4550,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1302 u90 90),Z5796,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7240,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R (R Z4810 u8 8) u72 72),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1484,(R (R Z6492 u64 64) u128 128),Z1484,Z1484⟩,⟨(R u109 Z2324 109),(R (R Z7467 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R u62 Z3180 62) u64 64)⟩,⟨⟨Z999,(R (R Z5223 u79 79) u87 87),Z999,Z999⟩,⟨Z1636,(R (R Z6828 u64 64) u128 128),Z1636,Z1636⟩,⟨(R u113 Z2555 113),Z7644,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3595⟩,⟨⟨Z1110,(R (R Z5532 u87 87) u96 96),Z1110,Z1110⟩,⟨(R u109 Z1918 109),(R Z6988 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2750,(R (R Z7793 u64 64) u128 128),Z2750,Z2750⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1321 26),(R (R Z6026 u64 64) u128 128),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2214 43),(R (R Z7282 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨(R u78 Z703 78),(R (R (R Z4844 u8 8) u72 72) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1506,Z6620,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7530 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3319⟩,⟨⟨Z1021,(R (R Z5263 u79 79) u112 112),Z1021,Z1021⟩,⟨Z1768,Z6879,Z1768,Z1768⟩,⟨Z2626,(R (R Z7687 u64 64) u128 128),Z2626,Z2626⟩,Z3680⟩,⟨⟨Z1143,(R Z5664 u96 96),Z1143,Z1143⟩,⟨Z1972,(R (R (R Z7030 u64 64) u70 70) u128 128),Z1972,Z1972⟩,⟨Z2795,(R (R Z7842 u64 64) u128 128),Z2795,Z2795⟩,(R (R (R Z4012 u8 8) u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4032 u8 8) u72 72) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1149,(R Z5671 u96 96),Z1149,Z1149⟩,⟨Z1986,Z7049,Z1986,Z1986⟩,⟨Z2809,(R (R Z7850 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z237 65),(R Z4656 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1326 26),(R Z6054 u70 70),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2225 43),(R (R Z7292 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z746 u16 16),(R (R Z4850 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1515,(R (R Z6672 u64 64) u128 128),Z1515,Z1515⟩,⟨(R Z2456 u64 64),(R (R Z7551 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3351⟩,⟨⟨Z1028,(R (R Z5269 u79 79) u96 96),Z1028,Z1028⟩,⟨Z1778,(R Z6904 u70 70),Z1778,Z1778⟩,⟨Z2648,Z7695,Z2648,Z2648⟩,Z3719⟩⟩,⟨⟨⟨Z35,(R Z4240 u79 79),Z35,Z35⟩,⟨Z1165,(R Z5746 u112 112),Z1165,Z1165⟩,⟨Z2035,Z7192,Z2035,Z2035⟩,Z2846⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R (R Z4770 u8 8) u72 72) u79 79) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1395,Z6216,Z1395,Z1395⟩,⟨(R u43 Z2243 43),Z7424,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z922,(R (R Z4868 u8 8) u72 72),Z922,Z922⟩,⟨Z1573,(R Z6726 u70 70),Z1573,Z1573⟩,⟨(R u113 Z2511 113),Z7581,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3464⟩,⟨⟨Z1063,(R Z5294 u79 79),Z1063,Z1063⟩,⟨Z1850,(R (R (R Z6945 u64 64) u70 70) u128 128),Z1850,Z1850⟩,⟨Z2670,(R (R Z7726 u64 64) u128 128),Z2670,Z2670⟩,Z3793⟩⟩,⟨⟨⟨Z88,Z4518,Z88,Z88⟩,⟨(R Z1227 u8 8),(R Z5771 u96 96),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2063,Z7227,Z2063,Z2063⟩,Z2879⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4794 u8 8) u72 72) u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u26 Z1426 26),(R (R Z6398 u64 64) u128 128),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2310 45),(R (R Z7443 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨Z986,(R (R Z4890 u8 8) u72 72),Z986,Z986⟩,⟨Z1589,Z6797,Z1589,Z1589⟩,⟨(R u49 Z2528 49),Z7623,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3525⟩,⟨⟨Z1099,Z5484,Z1099,Z1099⟩,⟨Z1881,(R Z6971 u70 70),Z1881,Z1881⟩,⟨(R u113 Z2713 113),Z7764,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4568 u96 96),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u26 Z1310 26),Z5815,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2176,Z7248,Z2176,Z2176⟩,(R u62 Z2947 62)⟩,⟨⟨(R u76 Z615 76),(R (R (R Z4817 u8 8) u72 72) u87 87),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1493,Z6540,Z1493,Z1493⟩,⟨Z2329,(R (R Z7488 u64 64) u128 128),Z2329,Z2329⟩,(R Z3234 u64 64)⟩,⟨⟨Z1004,(R (R Z5232 u79 79) u87 87),Z1004,Z1004⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6838 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2575,Z7663,Z2575,Z2575⟩,Z3616⟩,⟨⟨Z1122,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1122,Z1122⟩,⟨Z1939,(R Z7002 u70 70),Z1939,Z1939⟩,⟨Z2772,(R (R Z7814 u64 64) u128 128),Z2772,Z2772⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4048 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1153,Z5692,Z1153,Z1153⟩,⟨(R Z1993 u70 70),(R (R Z7094 u64 64) u128 128),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2818⟩,⟨⟨(R Z270 u8 8),Z4680,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1362,(R Z6072 u70 70),Z1362,Z1362⟩,⟨(R u107 Z2229 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4854 u8 8) u72 72) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1519,(R (R Z6706 u64 64) u128 128),Z1519,Z1519⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7563 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3359⟩,⟨⟨Z1032,(R (R Z5274 u79 79) u96 96),Z1032,Z1032⟩,⟨Z1782,(R Z6913 u70 70),Z1782,Z1782⟩,⟨Z2652,Z7702,Z2652,Z2652⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4378 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,(R Z5755 u96 96),Z1201,Z1201⟩,⟨Z2044,Z7196,Z2044,Z2044⟩,Z2853⟩,⟨⟨Z406,(R (R (R Z4776 u8 8) u72 72) u79 79),Z406,Z406⟩,⟨Z1403,Z6302,Z1403,Z1403⟩,⟨(R u43 Z2248 43),Z7428,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3087⟩,⟨⟨(R Z933 u90 90),(R (R Z4872 u8 8) u72 72),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1577,Z6743,Z1577,Z1577⟩,⟨(R u113 Z2515 113),Z7588,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3491⟩,⟨⟨Z1076,(R (R Z5304 u79 79) u112 112),Z1076,Z1076⟩,⟨Z1862,(R Z6954 u70 70),Z1862,Z1862⟩,⟨Z2674,(R (R Z7731 u64 64) u128 128),Z2674,Z2674⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4526,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R Z5776 u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨Z2081,Z7232,Z2081,Z2081⟩,(R Z2888 u128 128)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4802 u8 8) u72 72),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1448,Z6414,Z1448,Z1448⟩,⟨(R u109 Z2314 109),Z7450,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z991,(R (R (R Z4895 u8 8) u72 72) u112 112),Z991,Z991⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),Z6807,(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u49 Z2532 49),(R (R Z7632 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3550⟩,⟨⟨Z1103,(R Z5521 u87 87),Z1103,Z1103⟩,⟨Z1886,(R Z6977 u70 70),Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4578 u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u26 Z1314 26),(R Z5844 u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2201,(R (R Z7256 u64 64) u128 128),Z2201,Z2201⟩,(R u62 (R u26 Z2959 26) 62)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4823 u8 8) u72 72) u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1497,Z6570,Z1497,Z1497⟩,⟨(R u45 Z2334 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3255⟩,⟨⟨Z1008,(R Z5249 u79 79),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6852,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),Z7676,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3632⟩,⟨⟨Z1128,(R Z5558 u87 87),Z1128,Z1128⟩,⟨Z1955,(R Z7012 u70 70),Z1955,Z1955⟩,⟨(R Z2781 u126 126),(R (R Z7822 u64 64) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(R (R Z3989 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4208 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1157,(R Z5713 u96 96),Z1157,Z1157⟩,⟨Z2006,(R (R Z7127 u64 64) u128 128),Z2006,Z2006⟩,Z2830⟩,⟨⟨Z300,Z4692,Z300,Z300⟩,⟨Z1385,(R (R (R Z6099 u64 64) u70 70) u128 128),Z1385,Z1385⟩,⟨(R u107 Z2234 107),Z7414,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4859 u8 8) u72 72) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 Z1528 62),(R (R Z6711 u64 64) u128 128),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2497 49),Z7568,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3378⟩,⟨⟨Z1038,(R (R Z5280 u79 79) u112 112),Z1038,Z1038⟩,⟨(R u107 Z1815 107),(R Z6935 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2660,(R (R Z7711 u64 64) u128 128),Z2660,Z2660⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4470,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1210,(R Z5760 u96 96),Z1210,Z1210⟩,⟨Z2050,Z7211,Z2050,Z2050⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4783 u8 8) u72 72) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z6320,Z1411,Z1411⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7433 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3099 u128 128)⟩,⟨⟨Z957,(R (R (R Z4878 u8 8) u72 72) u112 112),Z957,Z957⟩,⟨Z1581,Z6760,Z1581,Z1581⟩,⟨(R u113 Z2519 113),Z7601,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3500⟩,⟨⟨(R Z1090 u87 87),(R Z5311 u79 79),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1870,(R Z6960 u70 70),Z1870,Z1870⟩,⟨Z2678,Z7738,Z2678,Z2678⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4538,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1292,(R Z5785 u96 96),Z1292,Z1292⟩,⟨(R (R Z2101 u72 72) u112 112),(R (R Z7237 u64 64) u128 128),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4806 u8 8) u72 72),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1466,Z6464,Z1466,Z1466⟩,⟨(R u109 Z2320 109),Z7458,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z996,(R Z5199 u79 79),Z996,Z996⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),Z6818,(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2552 113),Z7639,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3578⟩,⟨⟨Z1107,(R Z5526 u87 87),Z1107,Z1107⟩,⟨Z1890,(R Z6983 u70 70),Z1890,Z1890⟩,⟨Z2734,Z7784,Z2734,Z2734⟩,Z3873⟩⟩,⟨⟨⟨Z194,(R Z4604 u112 112),Z194,Z194⟩,⟨(R u26 Z1318 26),Z5964,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2206,(R (R Z7271 u64 64) u128 128),Z2206,Z2206⟩,Z2986⟩,⟨⟨(R u109 Z664 109),(R (R Z4840 u8 8) u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1501,(R (R Z6599 u64 64) u128 128),Z1501,Z1501⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7517,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3262 u128 128)⟩,⟨⟨Z1018,(R Z5257 u79 79),Z1018,Z1018⟩,⟨Z1754,(R (R Z6868 u64 64) u128 128),Z1754,Z1754⟩,⟨(R u113 Z2614 113),Z7683,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3641⟩,⟨⟨Z1136,(R Z5653 u96 96),Z1136,Z1136⟩,⟨Z1963,(R (R (R Z7021 u64 64) u70 70) u128 128),Z1963,Z1963⟩,⟨(R Z2785 u126 126),(R (R Z7832 u64 64) u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R (R Z4004 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4230 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1161,Z5722,Z1161,Z1161⟩,⟨Z2026,(R (R Z7172 u64 64) u128 128),Z2026,Z2026⟩,Z2840⟩,⟨⟨(R Z321 u8 8),Z4726,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1391,Z6160,Z1391,Z1391⟩,⟨(R u107 Z2238 107),Z7419,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z883,(R (R (R (R Z4863 u8 8) u72 72) u96 96) u112 112),Z883,Z883⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z6718 u70 70),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u113 Z2507 113),Z7573,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3390⟩,⟨⟨Z1042,(R (R Z5287 u79 79) u112 112),Z1042,Z1042⟩,⟨Z1833,(R Z6940 u70 70),Z1833,Z1833⟩,⟨Z2665,(R (R Z7717 u64 64) u128 128),Z2665,Z2665⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4488,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1222 u8 8),(R Z5767 u96 96),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2055,Z7220,Z2055,Z2055⟩,Z2872⟩,⟨⟨(R u26 Z469 26),(R (R Z4788 u8 8) u72 72),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1417 26),Z6356,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2299 45),Z7438,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3103 u128 128)⟩,⟨⟨Z971,(R (R Z4885 u8 8) u72 72),Z971,Z971⟩,⟨Z1585,Z6788,Z1585,Z1585⟩,⟨(R u49 Z2524 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩,⟨⟨Z1095,(R Z5409 u112 112),Z1095,Z1095⟩,⟨Z1877,(R Z6966 u70 70),Z1877,Z1877⟩,⟨(R u49 Z2688 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3829⟩⟩,⟨⟨⟨Z141,(R Z4556 u96 96),Z141,Z141⟩,⟨(R Z1304 u90 90),(R Z5802 u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7242,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u76 Z605 76),(R (R Z4812 u8 8) u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1487,Z6498,Z1487,Z1487⟩,⟨(R u109 Z2325 109),(R (R Z7473 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u62 Z3181 62) u64 64)⟩,⟨⟨Z1000,(R (R Z5224 u79 79) u87 87),Z1000,Z1000⟩,⟨(R Z1646 u16 16),Z6832,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2556 113),Z7648,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3596⟩,⟨⟨Z1111,(R (R Z5537 u87 87) u112 112),Z1111,Z1111⟩,⟨(R u109 Z1924 109),(R (R (R Z6991 u64 64) u70 70) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u62 Z2754 62),(R (R Z7795 u64 64) u128 128),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4632 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1322 26),(R Z6034 u70 70),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2221 43),Z7283,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4845 u8 8) u72 72),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1507,Z6622,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7533,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3321⟩,⟨⟨Z1022,(R Z5264 u79 79),Z1022,Z1022⟩,⟨Z1769,(R (R Z6880 u64 64) u128 128),Z1769,Z1769⟩,⟨Z2628,Z7688,Z2628,Z2628⟩,Z3684⟩,⟨⟨(R Z1144 u70 70),(R Z5665 u96 96),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1975,(R Z7032 u70 70),Z1975,Z1975⟩,⟨Z2796,Z7844,Z2796,Z2796⟩,(R (R Z4016 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24162 ok24162)
