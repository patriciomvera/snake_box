import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s17033 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86869740617758) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 846770197963816974) (lf 1417261) (lf 1417261)) (lf 6510321749) (lf 107214597963804)) (node (node (lf 110512261243017) (lf 113263120072776) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737953558581) (lf 90166933258276) (lf 35737953558581) (lf 35737953558581)) (lf 7315742763) (lf 107214866972730)) (node (node (lf 720655664502898824) (lf 8456732768) (lf 720655664502898824) (lf 720655664502898824)) (lf 97926681079912863791333380) (lf 3195149) (lf 86871619387416)) (node (node (lf 8191210140627843104910) (lf 122608298065982) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 53331750412365) (lf 3391835) (lf 13690830876))) (node (node (node (lf 7158066364012550996100) (lf 819747497601056808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384593) (lf 801732003874881574) (lf 1384593) (lf 1384593)) (lf 12986944728738600517712) (lf 900827138461597726)) (node (node (lf 7453250302387237781643) (lf 819754094670823476) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105016045559979) (lf 103365502402602) (lf 105016045559979) (lf 105016045559979)) (lf 9224480056519836713138) (lf 5829855753602429288464)) (node (node (lf 1237015) (lf 950363984375562252) (lf 1237015) (lf 1237015)) (lf 15503843527) (lf 3522847) (lf 100065759117336)) (node (node (lf 1351717) (lf 87970057879560) (lf 1351717) (lf 1351717)) (lf 12544200349672429731908) (lf 3244397) (lf 8322023452))) (node (node (node (lf 1613957) (lf 900814489917128748) (lf 1613957) (lf 1613957)) (node (lf 1482805) (lf 103366039699506) (lf 1482805) (lf 1482805)) (lf 1925315) (lf 524323)) (node (node (lf 918828891447050372) (lf 100062001102902) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12685099180) (lf 12617367660) (lf 12685099180) (lf 12685099180)) (lf 8523800691) (lf 7600815242275805528080)) (node (node (lf 12282159239) (lf 12617777235) (lf 12282159239) (lf 12282159239)) (lf 5302231115) (lf 3162419) (lf 837753100017549336)) (node (node (lf 88859811120682653817520134) (lf 74773770469384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1827015) (lf 3441021) (lf 98966650126366))) (node (node (node (lf 40134926016521) (lf 12214829110) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 107762877595716) (lf 1499191) (lf 1499191)) (lf 15369543845) (lf 98966986260532)) (node (node (lf 1187857) (lf 954873077803057216) (lf 1187857) (lf 1187857)) (lf 105015844192414) (lf 16846250171) (lf 837748703850086416)) (node (node (lf 10671579275) (lf 950357389318963242) (lf 10671579275) (lf 10671579275)) (lf 121509793800333) (lf 3178821) (lf 954849988058529820)) (node (node (lf 57728185999397) (lf 882793497290637324) (lf 57728185999397) (lf 57728185999397)) (lf 1007699) (lf 89619862372368) (lf 6863008537417445982238)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954849990877544478) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 747687708834709540) (lf 59926403915789) (lf 59926403915789)) (lf 8389369941) (lf 109964249595932)) (node (node (lf 1138699) (lf 13691240524) (lf 1138699) (lf 1138699)) (node (lf 31339772715033) (lf 103365099765796) (lf 31339772715033) (lf 31339772715033)) (lf 15772246187) (lf 918844288233209928)) (node (node (lf 1466515) (lf 122604673761288) (lf 1466515) (lf 1466515)) (lf 125908377215173) (lf 3375385) (lf 7379409281792660979736)) (node (node (lf 10805821592) (lf 846753704886501384) (lf 10805821592) (lf 10805821592)) (lf 53331750412305) (lf 3408225) (lf 1015836))) (node (node (node (lf 4630585349) (lf 92367432974376) (lf 4630585349) (lf 4630585349)) (node (lf 92487031319406406334308386) (lf 91270203375654) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 843877) (lf 107212987940894)) (node (node (lf 42333143965709) (lf 918833285130879028) (lf 42333143965709) (lf 42333143965709)) (node (lf 103916399648923) (lf 1098981675117740082) (lf 103916399648923) (lf 103916399648923)) (lf 64329148440629) (lf 684626316653428752)) (node (node (lf 3691192343) (lf 122604942589964) (lf 3691192343) (lf 3691192343)) (lf 1646665) (lf 3309861) (lf 10201333784)) (node (node (lf 88255274414894044227608610) (lf 846766899026231304) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 16443416773) (lf 3342703) (lf 113256140750876))) (node (node (node (lf 2617368583) (lf 112162266251316) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864357) (lf 10738073656) (lf 64325255864357) (lf 64325255864357)) (lf 1876069) (lf 13423370312)) (node (node (lf 9961593089371192508422) (lf 954863183003811894) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 35738356244511) (lf 2023655) (lf 100065222246416)) (node (node (lf 10330573028832560988168) (lf 14161281104) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 15772262603) (lf 3178809) (lf 900803496814116888)) (node (node (lf 1035927981128999074) (lf 103363220701192) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1630359) (lf 3383707) (lf 109961766567966))) (node (node (node (lf 79791760605869319544422404) (lf 116560715481146) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34638441930775) (lf 10738270288) (lf 34638441930775) (lf 34638441930775)) (lf 7449927719) (lf 878304194132918326)) (node (node (lf 44531361882121) (lf 113256140750912) (lf 44531361882121) (lf 44531361882121)) (lf 175926223028280) (lf 14093884496544902529118) (lf 79173159223312)) (node (node (lf 156132597514252) (lf 1004407181917274154) (lf 156132597514252) (lf 156132597514252)) (lf 120960038027404) (lf 3424585) (lf 837761893560287260)) (node (node (lf 92919941079177) (lf 103363488907276) (lf 92919941079177) (lf 92919941079177)) (lf 1827037) (lf 10201096216) (lf 7822239229252087496734)))) (node (node (node (node (lf 1597573) (lf 94569274638376) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 103365100175396) (lf 95119232770189) (lf 95119232770189)) (lf 8389369885) (lf 13087260700)) (node (node (lf 5033517067) (lf 14227865684) (lf 5033517067) (lf 5033517067)) (node (lf 35737953443865) (lf 91266444886054) (lf 35737953443865) (lf 35737953443865)) (lf 69826438324303) (lf 109964250038344)) (node (node (lf 14295441541) (lf 122606285062156) (lf 14295441541) (lf 14295441541)) (lf 8412634141899923931268) (lf 3391773) (lf 711652312329994264)) (node (node (lf 303139) (lf 639585919246123016) (lf 303139) (lf 303139)) (lf 12396576851988690042896) (lf 3539297) (lf 100062001020956))) (node (node (node (lf 9463472261) (lf 92367433236520) (lf 9463472261) (lf 9463472261)) (node (lf 102816485367955) (lf 93469226237994) (lf 102816485367955) (lf 102816485367955)) (lf 1892581) (lf 12080930868)) (node (node (lf 112709673787531) (lf 954862085505450036) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015911276715) (lf 104466221989950) (lf 105015911276715) (lf 105015911276715)) (lf 13724904574675183108148) (lf 927820693310242832)) (node (node (lf 10268893331) (lf 122608164126734) (lf 10268893331) (lf 10268893331)) (lf 57729796874249) (lf 3227943) (lf 810731504132325400)) (node (node (lf 99517413531813) (lf 846767998537875464) (lf 99517413531813) (lf 99517413531813)) (lf 974937) (lf 3195253) (lf 8456503324))) (node (node (node (lf 13355786375) (lf 12080627764) (lf 13355786375) (lf 13355786375)) (node (lf 12148170917) (lf 104466222415934) (lf 12148170917) (lf 12148170917)) (lf 7047258149) (lf 1015843)) (node (node (lf 113809185431687) (lf 100064014860342) (lf 113809185431687) (lf 113809185431687)) (lf 69823350956063) (lf 2023669) (lf 9664462864)) (node (node (lf 10805780617) (lf 14966587500) (lf 10805780617) (lf 10805780617)) (lf 15772246155) (lf 3506491) (lf 954846690329395224)) (node (node (lf 1384489) (lf 74774039101448) (lf 1384489) (lf 1384489)) (lf 5973385289) (lf 107214597963811) (lf 10604232734))) (node (node (node (lf 110510650499207) (lf 13422362688) (lf 110510650499207) (lf 110510650499207)) (node (lf 93696104730989123407757334) (lf 134151156957292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1621353597059760168) (lf 100066497658934)) (node (node (lf 9731956877) (lf 109959619280968) (lf 9731956877) (lf 9731956877)) (lf 1597507) (lf 3187075) (lf 79173293703184)) (node (node (lf 1279072873654468620) (lf 1098994318964588586) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 100948774286038799349235726) (lf 3211601) (lf 900814488306286620)) (node (node (lf 10994736881380184383522) (lf 747685508603494414) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 1810587) (lf 107212585041944) (lf 837756398552432670)))) (node (node (node (node (lf 1204363) (lf 11275321384) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 90170691747876) (lf 103915460010125) (lf 103915460010125)) (lf 1040479) (lf 819744752982736926)) (node (node (lf 13624254603) (lf 1032288) (lf 13624254603) (lf 13624254603)) (node (lf 11585104751532957909018) (lf 103365233967142) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 111830139851395719213236274) (lf 13087244384)) (node (node (lf 116558434287748) (lf 1004396184787566604) (lf 116558434287748) (lf 116558434287748)) (lf 5302198343) (lf 3359007) (lf 6641602569237720039448)) (node (node (lf 1351843) (lf 87970057486344) (lf 1351843) (lf 1351843)) (lf 1728707) (lf 3211625) (lf 109955995140124))) (node (node (node (lf 1155205) (lf 11543756844) (lf 1155205) (lf 1155205)) (node (lf 8929061901273753084066) (lf 93469226434602) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1925351) (lf 13087719478)) (node (node (lf 112711552835717) (lf 837769592691966006) (lf 112711552835717) (lf 112711552835717)) (node (lf 9224227824150619963546) (lf 12617318480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16443547829) (lf 711647912404434960)) (node (node (lf 10671546515) (lf 116009886548010) (lf 10671546515) (lf 10671546515)) (lf 110514207752328) (lf 3195179) (lf 819738701508034584)) (node (node (lf 8412526037914533249156) (lf 765686708812726280) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 974871) (lf 3187075) (lf 6715371534432717832222))) (node (node (node (lf 13356032135) (lf 112162400469046) (lf 13356032135) (lf 13356032135)) (node (lf 134702859460773) (lf 12617777260) (lf 134702859460773) (lf 134702859460773)) (lf 7852564549) (lf 1597566)) (node (node (lf 7600770206283894702214) (lf 954865384040333370) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 69823216672799) (lf 8389615675) (lf 810727106220032016)) (node (node (lf 1946378251) (lf 116011094540324) (lf 1946378251) (lf 1946378251)) (lf 44535388872717) (lf 3440961) (lf 83571340443672)) (node (node (lf 31338833174537) (lf 747685508469276684) (lf 31338833174537) (lf 31338833174537)) (lf 5973286937) (lf 819734300642795536) (lf 7822230222052832739358))) (node (node (node (lf 110511187370117) (lf 786496) (lf 110511187370117) (lf 110511187370117)) (node (lf 1107989974220161174) (lf 747687705076613156) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1621353596925313064) (lf 100066497904694)) (node (node (lf 88520417976457) (lf 112158642765900) (lf 88520417976457) (lf 88520417976457)) (lf 1663171) (lf 3178761) (lf 83567178907672)) (node (node (lf 10551960982613777367054) (lf 14966816848) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 999912930287337614) (lf 3424597) (lf 12214255644)) (node (node (lf 837764100167843978) (lf 882793497424855054) (lf 837764100167843978) (lf 837764100167843978)) (lf 2056395) (lf 1335324) (lf 918821190502973470))))) (node (node (node (node (node (lf 90117) (lf 900806795349000222) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 103363623321614) (lf 24741897609229) (lf 24741897609229)) (lf 6510321741) (lf 107214866432028)) (node (node (lf 6198790635083801870468) (lf 116561655005256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339772813337) (lf 103365099520036) (lf 31339772813337) (lf 31339772813337)) (lf 7449960523) (lf 109964249595968)) (node (node (lf 1204243) (lf 1004379691844468744) (lf 1204243) (lf 1204243)) (lf 97926681115941660810297348) (lf 3293455) (lf 6641539518842936737816)) (node (node (lf 8191210140627843072142) (lf 122608298082366) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 44535523155985) (lf 3539291) (lf 13825064988))) (node (node (node (lf 1089541) (lf 819747499614322728) (lf 1089541) (lf 1089541)) (node (lf 11544101008) (lf 91270202982438) (lf 11544101008) (lf 11544101008)) (lf 1585320401457348696) (lf 954870333990141982)) (node (node (lf 1155085) (lf 819754096684089396) (lf 1155085) (lf 1155085)) (node (lf 105016045559963) (lf 103365502418986) (lf 105016045559963) (lf 105016045559963)) (lf 2007157) (lf 6715299469142098378768)) (node (node (lf 1677910035) (lf 1004407179904008204) (lf 1677910035) (lf 1677910035)) (lf 13893165191) (lf 3178789) (lf 102264782405656)) (node (node (lf 29140078370853) (lf 87970057912328) (lf 29140078370853) (lf 29140078370853)) (lf 12544308438262711230546) (lf 3342701) (lf 8456241180))) (node (node (node (lf 13221798021) (lf 100067638165556) (lf 13221798021) (lf 13221798021)) (node (lf 31339638579237) (lf 97867273142322) (lf 31339638579237) (lf 31339638579237)) (lf 1925283) (lf 1335360)) (node (node (lf 918828891648401540) (lf 900819989488533558) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12685050028) (lf 134153036005484) (lf 12685050028) (lf 12685050028)) (lf 8523800679) (lf 756683910691487760)) (node (node (lf 1253401) (lf 14161510560) (lf 1253401) (lf 1253401)) (lf 7181295691) (lf 3227955) (lf 837753101896597528)) (node (node (lf 127005875314855) (lf 882808890184990728) (lf 127005875314855) (lf 127005875314855)) (lf 2023647) (lf 3506557) (lf 100066161770526))) (node (node (node (lf 40134926082057) (lf 12214845494) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638441930803) (lf 107762877792324) (lf 34638441930803) (lf 34638441930803)) (lf 1892455) (lf 98964368547892)) (node (node (lf 9346855575561) (lf 927853678659469376) (lf 9346855575561) (lf 9346855575561)) (lf 12819316894) (lf 68727732084845) (lf 837748703984304144)) (node (node (lf 12550660251) (lf 116009885696042) (lf 12550660251) (lf 12550660251)) (lf 120960038027460) (lf 3195205) (lf 86867861291036)) (node (node (lf 57727112224777) (lf 87970326315020) (lf 57727112224777) (lf 57727112224777)) (lf 614427) (lf 107212048416784) (lf 7379517371482252951582)))) (node (node (node (node (lf 1106053) (lf 86869740879902) (lf 1106053) (lf 1106053)) (node (lf 11611234469) (lf 765702107344224292) (lf 11611234469) (lf 11611234469)) (lf 6241820701) (lf 116561319460892)) (node (node (lf 1006739467) (lf 116562057658446) (lf 1006739467) (lf 1006739467)) (node (lf 35737953542185) (lf 1098981674178215972) (lf 35737953542185) (lf 35737953542185)) (lf 137454725709994) (lf 927851487487967304)) (node (node (lf 12147957907) (lf 122608164077576) (lf 12147957907) (lf 12147957907)) (lf 125908377247941) (lf 3408153) (lf 7526983234382605828120)) (node (node (lf 10805821584) (lf 630578719991365640) (lf 10805821584) (lf 10805821584)) (lf 53331750395977) (lf 3440993) (lf 1032220))) (node (node (node (lf 2483134469) (lf 927833888658145320) (lf 2483134469) (lf 2483134469)) (node (lf 92487031301390908245950482) (lf 91270203408422) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 876645) (lf 810740302842593320)) (node (node (lf 42334217707533) (lf 98964368523316) (lf 42334217707533) (lf 42334217707533)) (node (lf 138001394393267) (lf 12617318456) (lf 138001394393267) (lf 138001394393267)) (lf 68727329300565) (lf 9663905808)) (node (node (lf 3691175955) (lf 122604942622732) (lf 3691175955) (lf 3691175955)) (lf 57729796874309) (lf 3326245) (lf 10201563160)) (node (node (lf 88255274378863047984037892) (lf 738665111048454152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1098999269653364932) (lf 3482023) (lf 116554675683356))) (node (node (node (lf 9597689991) (lf 116560312827956) (lf 9597689991) (lf 9597689991)) (node (lf 1387172460663054386) (lf 10738270264) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 7315726437) (lf 13691805772)) (node (node (lf 87420906365067) (lf 954863185017077814) (lf 87420906365067) (lf 87420906365067)) (lf 69823350956091) (lf 2023607) (lf 102264245534736)) (node (node (lf 1261056277933662216) (lf 14966587472) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 13758980235) (lf 3277113) (lf 918817895189413912)) (node (node (lf 1035920284480454790) (lf 103363220717576) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 2023575) (lf 3408255) (lf 116558836432926))) (node (node (node (lf 79791760605869320014209030) (lf 12483035194) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 34638307680279) (lf 10738303056) (lf 34638307680279) (lf 34638307680279)) (lf 6912794663) (lf 100066497396790)) (node (node (lf 1225023080250851340) (lf 8456503360) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 21475369022) (lf 14093884496544902398014) (lf 900799098767605776)) (node (node (lf 1279072873654468620) (lf 950367284923760682) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 990904631520952460) (lf 3359055) (lf 92363272028188)) (node (node (lf 11342766217) (lf 103363489103884) (lf 11342766217) (lf 11342766217)) (lf 1810643) (lf 13087473688) (lf 819742000042917918)))) (node (node (node (node (lf 1138823) (lf 100066832859176) (lf 1138823) (lf 1138823)) (node (lf 12684992677) (lf 855774099891798052) (lf 12684992677) (lf 12684992677)) (lf 14832804045) (lf 13087522846)) (node (node (lf 9597722763) (lf 14228095060) (lf 9597722763) (lf 9597722763)) (node (lf 11511025036863824265240) (lf 1098969576328593446) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 69826438291535) (lf 927853686511222860)) (node (node (lf 14295670937) (lf 1004392886252634124) (lf 14295670937) (lf 14295670937)) (lf 8412670170696942895236) (lf 3440925) (lf 711652312464211992)) (node (node (lf 319523) (lf 738678308946083848) (lf 319523) (lf 319523)) (lf 696403) (lf 3162467) (lf 100063880069148))) (node (node (node (lf 1122437) (lf 11543248940) (lf 1122437) (lf 1122437)) (node (lf 133603213615283) (lf 103365502828586) (lf 133603213615283) (lf 133603213615283)) (lf 1925349) (lf 12214255651)) (node (node (lf 112711552835723) (lf 98964368785460) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010609527555859234970) (lf 107764756643908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16443662549) (lf 86871082516496)) (node (node (lf 10671562903) (lf 1004407180038225934) (lf 10671562903) (lf 10671562903)) (lf 99135164195684672269221896) (lf 3309863) (lf 810731504266543128)) (node (node (lf 6641602578041397330052) (lf 747672310303211528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 729111) (lf 3277173) (lf 8456732700))) (node (node (node (lf 11208351879) (lf 102266795671606) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573477) (lf 107764757299268) (lf 134702322573477) (lf 134702322573477)) (lf 7852630117) (lf 1335420)) (node (node (lf 113810124972175) (lf 918836583665762362) (lf 113810124972175) (lf 113810124972175)) (lf 34638576148511) (lf 2015476) (lf 9664692240)) (node (node (lf 87971199107208) (lf 14966587502) (lf 87971199107208) (lf 87971199107208)) (lf 1679437) (lf 3350935) (lf 954846692342661144)) (node (node (lf 31338833174565) (lf 1098953083654373384) (lf 31338833174565) (lf 31338833174565)) (lf 5973385241) (lf 13086752803) (lf 6715425577628246376478))) (node (node (node (lf 110511187370119) (lf 13690830912) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015642841255) (lf 747687701855387684) (lf 105015642841255) (lf 105015642841255)) (lf 13282128667113555558440) (lf 107214598307894)) (node (node (lf 88520417992841) (lf 927853681880711244) (lf 88520417992841) (lf 88520417992841)) (lf 565315) (lf 3252619) (lf 79173293932560)) (node (node (lf 156136825397260) (lf 14966816824) (lf 156136825397260) (lf 156136825397260)) (lf 100949364644900102929432590) (lf 3293521) (lf 918828887084204060)) (node (node (lf 10994736873683535806474) (lf 765699907113009166) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1827019) (lf 107212585271320) (lf 837756400431480862)))) (node (node (node (node (lf 1597579) (lf 810740298346299432) (lf 1597579) (lf 1597579)) (node (lf 846771849111306380) (lf 90170691797028) (lf 846771849111306380) (lf 846771849111306380)) (lf 778271) (lf 819741998096760862)) (node (node (lf 11476787339) (lf 1032316) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957843482) (lf 91266445082662) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16846332147) (lf 10939777120)) (node (node (lf 116560313385106) (lf 1004400582834143244) (lf 116560313385106) (lf 116560313385106)) (lf 13893181639) (lf 3408159) (lf 774702705234247704)) (node (node (lf 1368227) (lf 103364831543304) (lf 1368227) (lf 1368227)) (lf 1990867) (lf 3309929) (lf 112155286831132))) (node (node (node (lf 11074117765) (lf 7527082324569524437036) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 93469226631210) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1990887) (lf 12482723875)) (node (node (lf 774698310208405636) (lf 837769594571014198) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9224218816401005428890) (lf 12617351248) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16443416757) (lf 711647914283483152)) (node (node (lf 12282159251) (lf 122606956314666) (lf 12282159251) (lf 12282159251)) (lf 110514207752328) (lf 3244331) (lf 819738703387082776)) (node (node (lf 8412526040113556504708) (lf 801715505831755784) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103367511432038938879508502) (lf 3219847) (lf 756691607138664478))) (node (node (node (lf 7305658333200028598407) (lf 113261912113206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443220149) (lf 12617777262) (lf 16443220149) (lf 16443220149)) (lf 6778560549) (lf 819754099167117364)) (node (node (lf 927820697673220230) (lf 102262903668794) (lf 927820697673220230) (lf 927820697673220230)) (lf 105015911309471) (lf 8523833451) (lf 6863008529720864587792)) (node (node (lf 3959660571) (lf 122608164306980) (lf 3959660571) (lf 3959660571)) (lf 59928820162573) (lf 3506497) (lf 10603446300)) (node (node (lf 57728185999399) (lf 765699906978791436) (lf 57728185999399) (lf 57728185999399)) (lf 761931) (lf 819744752043212816) (lf 810734800788160542))) (node (node (node (lf 92919001391241) (lf 1015872) (lf 92919001391241) (lf 92919001391241)) (node (lf 1107986125593821334) (lf 846770199440212004) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1925227) (lf 107214598553654)) (node (node (lf 9731940489) (lf 113258154164302) (lf 9731940489) (lf 9731940489)) (lf 1613893) (lf 3211529) (lf 83571205439512)) (node (node (lf 105014166282383) (lf 14966816872) (lf 105014166282383) (lf 105014166282383)) (lf 122059683872910) (lf 3490133) (lf 12482723868)) (node (node (lf 1053944578930204834) (lf 87970460565518) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1663131) (lf 1597468) (lf 927828389891932190))))) (node (node (node (node (node (lf 155653) (lf 954849988864278558) (lf 155653) (lf 155653)) (node (lf 59926403964965) (lf 103363623354382) (lf 59926403964965) (lf 59926403964965)) (lf 8389402717) (lf 10939269148)) (node (node (lf 7379382255801213173892) (lf 13422805064) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737953558569) (lf 103365099716644) (lf 35737953558569) (lf 35737953558569)) (lf 7449960491) (lf 116561319460928)) (node (node (lf 1237139) (lf 1004392885984198664) (lf 1237139) (lf 1237139)) (lf 97926681115943859833552900) (lf 3326223) (lf 6715326495137909162008)) (node (node (lf 8191210140077751713934) (lf 14966161512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 53331750412361) (lf 3318163) (lf 14227767324))) (node (node (node (lf 872488965) (lf 837761893963087912) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 103365234393126) (lf 1466419) (lf 1466419)) (lf 1585320401457348688) (lf 107212987695134)) (node (node (lf 15944059559941) (lf 837768495059386420) (lf 15944059559941) (lf 15944059559941)) (node (lf 138001528627387) (lf 103366038847538) (lf 138001528627387) (lf 138001528627387)) (lf 68727329415253) (lf 684626314640162832)) (node (node (lf 2080579607) (lf 1004410478438940684) (lf 2080579607) (lf 2080579607)) (lf 15503777927) (lf 3227941) (lf 10201071640)) (node (node (lf 24741763391493) (lf 6125057697579801018376) (lf 24741763391493) (lf 24741763391493)) (lf 12544308438262509879364) (lf 3162479) (lf 109959619084316))) (node (node (node (lf 1006706695) (lf 102266661453876) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864371) (lf 12617777208) (lf 64325255864371) (lf 64325255864371)) (lf 1990851) (lf 548928)) (node (node (lf 1171471) (lf 918834387998048310) (lf 1171471) (lf 1171471)) (lf 1564735) (lf 8523800631) (lf 774698309201002512)) (node (node (lf 1261038683667218440) (lf 14966816928) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 5302214667) (lf 3424565) (lf 837753102030815256)) (node (node (lf 127005875298439) (lf 103363220471816) (lf 127005875298439) (lf 127005875298439)) (lf 1826967) (lf 3539325) (lf 102265185058846))) (node (node (node (lf 79790579942186610048679940) (lf 12482773050) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339772796967) (lf 107762877825092) (lf 31339772796967) (lf 31339772796967)) (lf 7449944167) (lf 107214464335924)) (node (node (lf 44531361898509) (lf 112158508154944) (lf 44531361898509) (lf 44531361898509)) (lf 12819284126) (lf 1711436586065756252) (lf 900799095143661584)) (node (node (lf 12550627475) (lf 116011094589482) (lf 12550627475) (lf 12550627475)) (lf 990904631520952460) (lf 3293509) (lf 86869740339228)) (node (node (lf 57728185999369) (lf 846766899294666764) (lf 57728185999369) (lf 57728185999369)) (lf 1007643) (lf 107212584484888) (lf 7527091324072197799966)))) (node (node (node (node (lf 1138821) (lf 86869875097630) (lf 1138821) (lf 1138821)) (node (lf 12684992683) (lf 801730904363253796) (lf 12684992683) (lf 12684992683)) (lf 8389369933) (lf 13087014940)) (node (node (lf 2885787659) (lf 13825441870) (lf 2885787659) (lf 2885787659)) (node (lf 35737953542169) (lf 90166933454884) (lf 35737953542169) (lf 35737953542169)) (lf 68726792233005) (lf 109964250021960)) (node (node (lf 14295441555) (lf 122604674154504) (lf 14295441555) (lf 14295441555)) (lf 117111747289221) (lf 3424537) (lf 7822131139562495524888)) (node (node (lf 88521290481808) (lf 720654014831771656) (lf 88521290481808) (lf 88521290481808)) (lf 53331750395921) (lf 3490145) (lf 100059853537308))) (node (node (node (lf 4630618117) (lf 927833890671411240) (lf 4630618117) (lf 4630618117)) (node (lf 92487031319405306755432466) (lf 1098969579281874982) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 942183) (lf 819747502097350696)) (node (node (lf 42334217805837) (lf 918833288486420532) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916399583387) (lf 12617351224) (lf 103916399583387) (lf 103916399583387)) (lf 68727329169461) (lf 79169132396560)) (node (node (lf 3691241495) (lf 122604942639116) (lf 3691241495) (lf 3691241495)) (lf 44535120437257) (lf 3162407) (lf 10201579544)) (node (node (lf 88255274414891845003001860) (lf 738665112659066888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 729171) (lf 3424627) (lf 116556688949276))) (node (node (node (lf 10134560903) (lf 12080382004) (lf 10134560903) (lf 10134560903)) (node (lf 1387172460461703204) (lf 10738303032) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 7852597349) (lf 13826023502)) (node (node (lf 113809185431691) (lf 100063880413238) (lf 113809185431691) (lf 113809185431691)) (lf 35738356211743) (lf 16577880247) (lf 9664200720)) (node (node (lf 10268893321) (lf 14966587496) (lf 10268893321) (lf 10268893321)) (lf 15772278987) (lf 3359035) (lf 918817895323631640)) (node (node (lf 8486322021408760414342) (lf 882780299124572168) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1108007568218308758) (lf 3506559) (lf 10603986974))) (node (node (node (lf 79791760605869320014209028) (lf 12483264570) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 34638307581975) (lf 10738303080) (lf 34638307581975) (lf 34638307581975)) (lf 15503777959) (lf 900827140072210486)) (node (node (lf 79724190736521) (lf 8456732736) (lf 79724190736521) (lf 79724190736521)) (lf 175926223028280) (lf 14093884496544365527102) (lf 918813497277120528)) (node (node (lf 156136825397274) (lf 116009886089258) (lf 156136825397274) (lf 156136825397274)) (lf 120960037978252) (lf 3408207) (lf 927833887449874460)) (node (node (lf 11342749833) (lf 103363489136652) (lf 11342749833) (lf 11342749833)) (lf 1810635) (lf 878301993096364056) (lf 819742001921966110)))) (node (node (node (node (lf 1204359) (lf 11274813480) (lf 1204359) (lf 1204359)) (node (lf 11611185293) (lf 882795697656070180) (lf 11611185293) (lf 11611185293)) (lf 794719) (lf 878300893987373086)) (node (node (lf 10403029131) (lf 14228111444) (lf 10403029131) (lf 10403029131)) (node (lf 1531963) (lf 103365233737766) (lf 1531963) (lf 1531963)) (lf 1648378493627318350) (lf 116559172321364)) (node (node (lf 14295670917) (lf 1004393985764278284) (lf 14295670917) (lf 14295670917)) (lf 8412670172895966150788) (lf 3490077) (lf 756688308603781144)) (node (node (lf 352291) (lf 747685508200841224) (lf 352291) (lf 352291)) (lf 942163) (lf 3309923) (lf 100064014286876))) (node (node (node (lf 11074084997) (lf 109962706092076) (lf 11074084997) (lf 11074084997)) (node (lf 102816619585683) (lf 855777398426681386) (lf 102816619585683) (lf 102816619585683)) (lf 1990885) (lf 12215148598)) (node (node (lf 112709673787525) (lf 98964503003188) (lf 112709673787525) (lf 112709673787525)) (node (lf 9224227824150620029098) (lf 107764756840516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16443662517) (lf 6641539514444890226704)) (node (node (lf 10268893319) (lf 116009483894820) (lf 10268893319) (lf 10268893319)) (lf 110514274869385) (lf 3326247) (lf 6863008534118911098904)) (node (node (lf 8412526040113757855906) (lf 747672311913824264) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 778263) (lf 3252619) (lf 92369580261406))) (node (node (node (lf 13355835527) (lf 12214337590) (lf 13355835527) (lf 13355835527)) (node (lf 16443154611) (lf 12617777232) (lf 16443154611) (lf 16443154611)) (lf 7315693637) (lf 1597564)) (node (node (lf 113810124955787) (lf 954865381221597242) (lf 113810124955787) (lf 113810124955787)) (lf 69823216705591) (lf 8523849851) (lf 9664708624)) (node (node (lf 1269787) (lf 950352990869733412) (lf 1269787) (lf 1269787)) (lf 59928551710733) (lf 3375425) (lf 83571205996568)) (node (node (lf 22542605918217) (lf 846754804666581004) (lf 22542605918217) (lf 22542605918217)) (lf 6510288969) (lf 878288798419763216) (lf 7379508364282998194206))) (node (node (node (lf 110512261111943) (lf 13825065024) (lf 110512261111943) (lf 110512261111943)) (node (lf 855784546461073558) (lf 846768000416923684) (lf 855784546461073558) (lf 855784546461073558)) (lf 13282128667113555558440) (lf 100066497888310)) (node (node (lf 9731956873) (lf 112158508318796) (lf 9731956873) (lf 9731956873)) (lf 1614019) (lf 3293443) (lf 774702701744455704)) (node (node (lf 10551960982613777399830) (lf 14966128696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 113813078204559) (lf 3375445) (lf 94564442800156)) (node (node (lf 10994736881380117200906) (lf 87970460139534) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 2056415) (lf 107212585287704) (lf 837756400565698590)))) (node (node (node (node (lf 1335443) (lf 6863008542915004121128) (lf 1335443) (lf 1335443)) (node (lf 1417385) (lf 1098968479770247204) (lf 1417385) (lf 1417385)) (lf 1827023) (lf 878301993499017246)) (node (node (lf 13624270987) (lf 7379517383576880857140) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124557991190806554) (lf 103365502173226) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16443662515) (lf 13087260768)) (node (node (lf 116560313335940) (lf 122604942196748) (lf 116560313335940) (lf 116560313335940)) (lf 15503794375) (lf 3473695) (lf 774702707247513624)) (node (node (lf 1400995) (lf 882793497022201864) (lf 1400995) (lf 1400995)) (lf 1728659) (lf 3342697) (lf 116553870213148))) (node (node (node (lf 13221601413) (lf 837764097147093036) (lf 13221601413) (lf 13221601413)) (node (lf 8929061900174174208146) (lf 93469226663978) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1892547) (lf 12482797626)) (node (node (lf 7527046280383705464964) (lf 837769594705231926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103916399665325) (lf 12617367632) (lf 103916399665325) (lf 103916399665325)) (lf 1103514964915290292) (lf 711647914417700880)) (node (node (lf 10671546503) (lf 122607493185586) (lf 10671546503) (lf 10671546503)) (lf 13490503816) (lf 3309867) (lf 819738703521300504)) (node (node (lf 10847144912192706764834) (lf 103363220275208) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 1728711) (lf 3391869) (lf 756691607272882206))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (node (lf 16443154597) (lf 134153036365940) (lf 16443154597) (lf 16443154597)) (lf 16443547845) (lf 98966985769012)) (node (node (lf 927828394321764490) (lf 102263037886522) (lf 927828394321764490) (lf 927828394321764490)) (lf 105015844192414) (lf 8523833403) (lf 819734303461523472)) (node (node (lf 3959676955) (lf 1004407181514620964) (lf 3959676955) (lf 3959676955)) (lf 59928551661581) (lf 3522881) (lf 837756396002066460)) (node (node (lf 57727112241161) (lf 87970325921804) (lf 57727112241161) (lf 57727112241161)) (lf 1007709) (lf 819734301515366416) (lf 810734802667208734))) (node (node (node (lf 110511187435657) (lf 1032256) (lf 110511187435657) (lf 110511187435657)) (node (lf 1107989974220062870) (lf 846774597486788644) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7449976939) (lf 918841538850160698)) (node (node (lf 10805715085) (lf 116556554829908) (lf 10805715085) (lf 10805715085)) (lf 55531042054213) (lf 3293449) (lf 83571339657240)) (node (node (lf 8191075032088930599054) (lf 14161510508) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 122059683840142) (lf 3359063) (lf 524316)) (node (node (lf 1053936882281627786) (lf 846766899428884494) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 2056347) (lf 107214463729692) (lf 954849988058808350))))) (node (node (node (node (node (lf 155655) (lf 954849990743326750) (lf 155655) (lf 155655)) (node (lf 59926403964941) (lf 103363623370766) (lf 59926403964941) (lf 59926403964941)) (lf 6510321693) (lf 13086752796)) (node (node (lf 7379454313395251101828) (lf 113263388508236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737953558553) (lf 103365099749412) (lf 35737953558553) (lf 35737953558553)) (lf 16846250155) (lf 10939777088)) (node (node (lf 1269907) (lf 950352988990685192) (lf 1269907) (lf 1269907)) (lf 117111747322053) (lf 3522833) (lf 6862900447727854010392)) (node (node (lf 88521357598865) (lf 720652915320127496) (lf 88521357598865) (lf 88521357598865)) (lf 44535523123217) (lf 3375457) (lf 786460))) (node (node (node (lf 2483101701) (lf 92365419708456) (lf 2483101701) (lf 2483101701)) (node (lf 32439284441139) (lf 882796797167697958) (lf 32439284441139) (lf 32439284441139)) (lf 1585320401457315920) (lf 107212987924510)) (node (node (lf 24740957921293) (lf 837768495193604148) (lf 24740957921293) (lf 24740957921293)) (node (lf 103916399648939) (lf 103366039273522) (lf 103916399648939) (lf 103916399648939)) (lf 68727329415221) (lf 684626316519211024)) (node (node (lf 1677910023) (lf 122604942393356) (lf 1677910023) (lf 1677910023)) (lf 8486430125394151096454) (lf 3260709) (lf 116558433779736)) (node (node (lf 88253503491431971867082756) (lf 738665109437841416) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16443482325) (lf 3285391) (lf 112158642372636))) (node (node (node (lf 2617319431) (lf 12080119860) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412517) (lf 104464342564920) (lf 64324987412517) (lf 64324987412517)) (lf 8929278100447367282850) (lf 1597504)) (node (node (lf 43432789811215) (lf 927841587252805686) (lf 43432789811215) (lf 43432789811215)) (lf 35738356244535) (lf 2023667) (lf 98965710602256)) (node (node (lf 1261056277933662230) (lf 122608701145156) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 13893214411) (lf 3359031) (lf 900803496679899160)) (node (node (lf 819747502366670982) (lf 103363220668424) (lf 819747502366670982) (lf 819747502366670982)) (lf 2023623) (lf 3359103) (lf 10603724830))) (node (node (node (lf 79791760605864921497911300) (lf 112162668904506) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638441930791) (lf 1098986071956291652) (lf 34638441930791) (lf 34638441930791)) (lf 7047274535) (lf 837769597188259894)) (node (node (lf 44531361898505) (lf 112158642372672) (lf 44531361898505) (lf 44531361898505)) (lf 175926223028280) (lf 1711436586065690716) (lf 927820693310537744)) (node (node (lf 12550627467) (lf 122608164356138) (lf 12550627467) (lf 12550627467)) (lf 112713499443340) (lf 3342661) (lf 11274616860)) (node (node (lf 11342766245) (lf 846770197829599244) (lf 11342766245) (lf 11342766245)) (lf 104576584825608356753915930) (lf 878288798956634136) (lf 7600878300367170224158)))) (node (node (node (node (lf 1204357) (lf 86869875327006) (lf 1204357) (lf 1204357)) (node (lf 11611234445) (lf 90170691354660) (lf 11611234445) (lf 11611234445)) (lf 6241755165) (lf 13087244316)) (node (node (lf 2885804043) (lf 13825458254) (lf 2885804043) (lf 2885804043)) (node (lf 31339638497305) (lf 103365233541158) (lf 31339638497305) (lf 31339638497305)) (lf 13429720636300764741676) (lf 109962102554696)) (node (node (lf 12147957893) (lf 1004380791624548364) (lf 12147957893) (lf 12147957893)) (lf 8412670172896167502018) (lf 3375389) (lf 711652310450946072)) (node (node (lf 10805772432) (lf 846754804398145544) (lf 10805772432) (lf 10805772432)) (lf 53331750363153) (lf 3514795) (lf 954863182198259740))) (node (node (node (lf 4630814725) (lf 92367299018792) (lf 4630814725) (lf 4630814725)) (node (lf 102816619602099) (lf 801734202898137130) (lf 102816619602099) (lf 102816619602099)) (lf 106994141370981130044981282) (lf 900827139132686376)) (node (node (lf 81000833945388945089052676) (lf 927840487741177908) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 138001394393259) (lf 134153036005432) (lf 138001394393259) (lf 138001394393259)) (lf 13724936101522781798452) (lf 900799095143366672)) (node (node (lf 3691175943) (lf 122606285078542) (lf 3691175943) (lf 3691175943)) (lf 57729259970569) (lf 3211559) (lf 810731502253277208)) (node (node (lf 88255274414894044026257412) (lf 747672308692598792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 729159) (lf 3178869) (lf 8322285596))) (node (node (node (lf 11208302727) (lf 12080611380) (lf 11208302727) (lf 11208302727)) (node (lf 12685058227) (lf 10738319416) (lf 12685058227) (lf 12685058227)) (lf 7047258181) (lf 1597536)) (node (node (lf 87420906365063) (lf 100064014630966) (lf 87420906365063) (lf 87420906365063)) (lf 69823350956087) (lf 16577781943) (lf 116557896908816)) (node (node (lf 88520954929289) (lf 14161281132) (lf 88520954929289) (lf 88520954929289)) (lf 13893197963) (lf 3391803) (lf 927825094578389016)) (node (node (lf 1035927981061849222) (lf 74773770665992) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6510288981) (lf 3539327) (lf 10604216350))) (node (node (node (lf 84122371432583) (lf 12483280954) (lf 84122371432583) (lf 84122371432583)) (node (lf 93696104730989123407855638) (lf 134151156957288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1621353597059760200) (lf 954870335600754742)) (node (node (lf 88520417992845) (lf 927851482857455688) (lf 88520417992845) (lf 88520417992845)) (lf 21475369016) (lf 3162371) (lf 927820696531877904)) (node (node (lf 1279072873654468620) (lf 116009886122026) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 61028331806735) (lf 3457359) (lf 11543085084)) (node (node (lf 92919873962120) (lf 738678309348737038) (lf 92919873962120) (lf 92919873962120)) (lf 2056413) (lf 900827138058944536) (lf 819742002056183838)))) (node (node (node (node (lf 1597575) (lf 11275305000) (lf 1597575) (lf 1597575)) (node (lf 12684992653) (lf 90170691551268) (lf 12684992653) (lf 12684992653)) (lf 778319) (lf 819741997224189982)) (node (node (lf 11476770955) (lf 1015904) (lf 11476770955) (lf 11476770955)) (node (lf 34638576115755) (lf 103365233934374) (lf 34638576115755) (lf 34638576115755)) (lf 7852679219) (lf 116561319805012)) (node (node (lf 98966248243332) (lf 950352989259120652) (lf 98966248243332) (lf 98966248243332)) (lf 1630279) (lf 3522845) (lf 756688308737998872)) (node (node (lf 417827) (lf 765699906710355976) (lf 417827) (lf 417827)) (lf 1745107) (lf 3178857) (lf 954865381221548060))) (node (node (node (lf 13221568645) (lf 11543740460) (lf 13221568645) (lf 13221568645)) (node (lf 133603213631667) (lf 882798996190953514) (lf 133603213631667) (lf 133603213631667)) (lf 1876163) (lf 12214362166)) (node (node (lf 112711552868493) (lf 98964503232564) (lf 112711552868493) (lf 112711552868493)) (node (lf 9224227824150620029082) (lf 107764756873284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16443547861) (lf 6715326490739862650896)) (node (node (lf 12282175639) (lf 122606553661476) (lf 12282175639) (lf 12282175639)) (lf 13490503876) (lf 3162411) (lf 819738699360550936)) (node (node (lf 8412490009117514285188) (lf 846770197561163784) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 581655) (lf 3449251) (lf 6641584558137745408030))) (node (node (node (lf 11208417415) (lf 109963377180726) (lf 11208417415) (lf 11208417415)) (node (lf 12685058213) (lf 12617777256) (lf 12685058213) (lf 12685058213)) (lf 7315693605) (lf 1335422)) (node (node (lf 113810124955783) (lf 918836587021303866) (lf 113810124955783) (lf 113810124955783)) (lf 69823216705567) (lf 8389615723) (lf 810727106085814288)) (node (node (lf 2080612379) (lf 122606552809508) (lf 2080612379) (lf 2080612379)) (lf 59928820162629) (lf 3408193) (lf 83571340214296)) (node (node (lf 57727112241189) (lf 738678309214519308) (lf 57727112241189) (lf 57727112241189)) (lf 6510288921) (lf 13087408144) (lf 7527082316872943042590))) (node (node (node (lf 84122371432581) (lf 14227767360) (lf 84122371432581) (lf 84122371432581)) (node (lf 1107989974220161190) (lf 747687703466000420) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1621353597059530792) (lf 107214598537270)) (node (node (lf 10805715087) (lf 112158642536524) (lf 10805715087) (lf 10805715087)) (lf 1630403) (lf 3350935) (lf 819738698689249304)) (node (node (lf 10551960982613777399822) (lf 122608298721342) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 122059683872966) (lf 3391829) (lf 12080021532)) (node (node (lf 129205167038635) (lf 103364831592462) (lf 129205167038635) (lf 129205167038635)) (lf 1826971) (lf 107212987154460) (lf 900806791725056030)))) (node (node (node (node (lf 1597587) (lf 819747495453573160) (lf 1597587) (lf 1597587)) (node (lf 1417361) (lf 765703206855852070) (lf 1417361) (lf 1417361)) (lf 1826975) (lf 107212987432990)) (node (node (lf 13624500363) (lf 7527091336166825705524) (lf 13624500363) (lf 13624500363)) (node (lf 105016045559987) (lf 103365502369834) (lf 105016045559987) (lf 105016045559987)) (lf 16577880243) (lf 13087260796)) (node (node (lf 116560313385092) (lf 122608164110348) (lf 116560313385092) (lf 116560313385092)) (lf 13490512007) (lf 3490079) (lf 98966247473176)) (node (node (lf 1466531) (lf 87970057682952) (lf 1466531) (lf 1466531)) (lf 1744981) (lf 3178861) (lf 6442975260))) (node (node (node (lf 1351813) (lf 7527172396562072010796) (lf 1351813) (lf 1351813)) (node (lf 8929061901273685835922) (lf 1098971778305130538) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1990891) (lf 13087752250)) (node (node (lf 918828891648401546) (lf 918834384642506806) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12685099188) (lf 12617351272) (lf 12685099188) (lf 12685099188)) (lf 2023543) (lf 92368640737296)) (node (node (lf 12282224791) (lf 14966587448) (lf 12282224791) (lf 12282224791)) (lf 13490487432) (lf 3326251) (lf 837753097870065688)) (node (node (lf 10847144904496058220550) (lf 74772159856648) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 2023635) (lf 3416479) (lf 774706003769131038))) (node (node (node (lf 40133852274697) (lf 12214599734) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098981675319574692) (lf 104464342908990) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 16443547813) (lf 98964368424995)) (node (node (lf 927828394321764486) (lf 102263038115898) (lf 927828394321764486) (lf 927828394321764486)) (lf 12819316918) (lf 16846315707) (lf 819734305474789392)) (node (node (lf 10671579283) (lf 122606553202724) (lf 10671579283) (lf 10671579283)) (lf 112713566560397) (lf 3547567) (lf 86865713807388)) (node (node (lf 31338833158153) (lf 103364831576076) (lf 31338833158153) (lf 31338833158153)) (lf 761883) (lf 107212047908880) (lf 810734802801426462))) (node (node (node (lf 110512261177481) (lf 112163608428616) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076653868811560468630) (lf 103365099323428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315742795) (lf 102265521143866)) (node (node (lf 10805715081) (lf 116556689047636) (lf 10805715081) (lf 10805715081)) (lf 46734143692805) (lf 3326217) (lf 6198817661073102192664)) (node (node (lf 8191210140627843104918) (lf 14966816876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 999912930287337614) (lf 3359067) (lf 13422362652)) (node (node (lf 1053944578863022218) (lf 846767998940528654) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 9224371956932425629850) (lf 100066497314844) (lf 86867861569566))))))
set_option maxRecDepth 524288 in
private def p17033 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xba228bc55f0a2d171e2e484190b8e13aa2dac407082a108c2c485118b7e14445aa45438b6a150a16ac4dd08320b5426284ea971f101c26e815b05ae2c4e5898b8d87660ec456a4b8b89ba0b5411340b5816a00821d0c39307412dee585855696ef103c5bb44f5824a2dea004c0090b0a13d2563c40702ae148620d852082cf059c1a583fe8e33106c16c8ac687470e4c1d1457b8b1e15ea283c55f0a0d15ae148828b0e31052e2e4856a828b052c1d9814497130f941ee816c970f2d9c2ac43ab872e0eaa5c2c12916d12e0e0aa816c97030f4c0a34b7f8266107c0c3817d02a6032c085806e8b1b16342c7855b05dd2c1e20d8b0696fb2c942ab4b7b82da2d4c0a34ad588322b52597c419165d2de620f813f02c606125bbc0a902d52dbe1a383fe84ef105420284d516dd09d613a83cb04ed2dd628a858f0b852b5656a8174966b107c59a4b05960a0baa5b9c07d02a501be03b806f0041153e2df854e8a8f17242a3457d86320eee2e4857d07752cde1f28b368b57157c2ae456f8b5615ba5b8c05f029115c620d82d90ae12dbe2758b4108450ff616382e8844f089c1fe4b6d87360ffa57cc16d15f2171a2b8c4d50ae22b1a5b5c3d5071e1082598c40716612d4611282788a3315542ad85c90b1e14642c68b5102e9148659881250b2205d42af852096d3101c1eb8b31028e162c5b3c5b70a192d9626484c7088d15c62b88b36960f2c1c0ba4b6389aa2d7a5b0c5550ab617242c785190b1a05d41ef842296bf0b3c5968b38960b2c142e34b578832101c5ab4b4b969614625aec039022e00640604b45882a0e2c210451f8a3e2d1417543ab860e0eaa5adc39707552d662c7858c96af0f5c5a4842296ab056c0b64b539616142a57fc157024a2bfc0ba4ad795ae051a591c12516452d461d9842296230e4c5884b4f89b213925a6c22f056d2c4e20c8b12969717242c34b138846161c2e485190b8e2c4a2dec4190b792c562088b1482c30584065817c8aef0f4c1c9857696930ba45a3c58d168b163c2ad4b4389aa2b2459b8b418b0e2cfe2e485c6967b132c09f8b3b845e09e259cc419098a0b3c2754b378832131416c84ea966b0b6c09f8ace962b0b4458a4b3387be1392598c3d708452cbe2758b2d8b8e17242aa82e896570b4420d85bd880a2c0c58b85bd076216fc2c48422965313141678b16964f2b742724b258b7e16f2591c41b059205740ba4b218b8215e41d14b1f8b122b2258ec57b0b1e170c2724b1b89ca2b7456445798b6e15e258cc40b08f30e4c1e783a308f22b2258bc41909aa2c0c27585bd0b7e172a2bbc3a3028e15dc2df850a962b106426a8b030b7a16fc28d85cb162705d41dc84ea96230e8c2bc85b70a2605b256ecadd0b792c3e2c7851e961b2b7c0b64b0b8b7e1442584c2cd15962c1e1748519160b17242aa4b0389aa1392580c15715962bfe0b68afd8a322be62e4850e8a5b04cc56741ab805e06aa27cc0670a5a16e427c446d899211b257ac039018107c60c88297040a07c2061c0f1017502fe05f800d01852bce0cf8af295c712145714af38212095457c4ae3811e07ca570c09b03f915962c285649367075c4d949d3863e00824e8c04107520472236c46d079927360208ae082cb059c0b280208a0316ec28044ef89de00224dfc05303fa10e40e745b18b6216ec2cc49bb833200fc12b81ba8a8316e42a043f987f20da22cfc42f0b3e16e42c9431585ea0c524dcc059079916ce2d385b28433066401d82190365168e02981ca89ef13dc2d149918b7214b229cc199008611840dc45318b3e123a279c4f30a6107c624081f08a5f14bc2dd85389317079c0cc889f036e10c42198afe913f002c00681cb087207f22a4c5410b721522188c2f500861184188483b85ea010c23083128a6f16e429b444393a2274c2214007832e076c1328006888720ec4c5803f15fa06640dd81b30892079c4e789b3088626e40e8889f017603f44cf489f88ce024c4c88aef09e314b4278859708e1110e57e8199088620ec4c5809703f920ee01f8afd0332028c41d89b913a606ec0d98af5086a118422f81e7139a0d9c4e2835d15e626fc4d989bb04ca0db444f400795c6001c1154aff8396004c0fe483b840e20ec4e9c257138920ee051803f15fa26fc0cc81bb086a118422f89cd13a60d741b3883b048a26ec11d836d8996134a1b3c36d07da0d9a57ec21313892bee1a5836895f3127411e4af78332010c23081b68b431684292c5b50a492bd601f81bb086a117c4df89d3048a27144dd8af3854e042411e4af18a6e16e42cf4aef832a01240df40df8b92146206ec0dd0026037a576c04708ce06fa575c39707992b6620e8ad895d3025c10780ba9243248449183cc890f121c0fe44df89c2137c2234ae795a20614572c16100412b8e23381c095c30bd41d4845d062911e62c484778b7e15da214c479085211da56fc51115bb16fc2c44adb85b6217a1dac3b9076a13aa1bcc41d06360d1c1bc4ad986360df256bc5190b92142256ac4eb0ae3147c2c785cc87fb056c14c42b58ac616ec2b842b3856a0ff41594ad388ca121424a4ad18272057c0c24acb8836055c5654acf82c605fa566c281058e089c1374acb859a2b1a564c415079e10042114ac7825a05d204cc09501320ffa221c443086600fc0dd423b821208ea562c1910355) (q (ReplayFast.packedGroup 6 0x1f0c16888549897312c4378c4d18960b444324c4d9896107c3e24c4b883e312c62682cb0f8d3136625841f0fa1312e16b82c910f9261610081a908a2115c4c24c4981e20372623c469037d30f661e82e2988b30fc489841f126e310e07e818a9883055c203816a987f095c10a891e987b0fdc1fa822f057530ee26283cf04ed30de23985850a69168622b8c370b42123a61cc46508a2308c61bc02b158930d60338c338ace13fa548c319070a0dc253cc32106ed0c2e209834706160d8a4e0c3d5070a10824dac3d5084d26b62038b49084507664da8a8114f207644d649b59382074c0ef89b4938327040ea8a9093cf268451481d5143108fe084823e8407080c53d89e7040a279253dc20714f5080e4f68a8704062a82618c00d00320462283c5070b2130be22f81b494f7082453d4c2d97de2d52615c1ed036505ce01c811c82e3103c056817082d305a41ef8172968b100c5a24c2981ae03540104beb97d6108a568cb5b0212010408b45ad95a22e540c285ad07f6309e191837e972b0f2409e837f15cb0d3c010418186fa0dec1e483fb030905fe0bf8b9502fe060c0c0813d15c9309604980da984711cc610c5850a552d2e096815705b22d2c0ba4c1f82c6060260ec3c906752ea65a58ba881a30c8c068837e9837131413b417f82be04e40bf4c19895a11e25f1cbe30601305e2398067182b13f42cd4c138b122cc2608c1290b752b5e1e9815715ad2e2e5c5854f0b960b522bec4170af915de20581290aed157e0ab855e95af04b456b8ba8963b2c741d14c0f891a139a606c03f1817117c0dd4c09824a2b5c2af431580820c52603c3dd08452c7e58f8420980b034c0be41478252051a24fc49f0475300e0ad841102dd2f3e2038bce98030b3409685b905d12ffe0408ba695e3123c57881f2963f171c2c3411f96162c7a08dc11f001e046a5fec4930b052fee11b822f09792fe601d80ba97ef026c010459d813616725fac4d516412fce2058bf182ae2c345984bef95be2cc2141c283028d2fb604b81fc97d71c642c34ba1809e2e825f4cb5915912d2e5a58ac88913122404f81fc97cf057416b84dd16252f9601d81ba97c7159c2954be182ae05d2193c327079915be096856e97bf0d2c1b54bdd858a2b3a5edcbcf15be108a5eccb5908452f5e04980ba97ab0c6c1bb4bd382c22e6a5e8c58917572c2c5928baa979f055c0b64bcd96b210925e5c3410afd2f261fd8368978f00f422e83128a6310bc298447f88fe15fa5e2c07b02a52f0e2628bae9783118418a4bbf8796054a5b0c13302a515a6183889e866715a4199456f82ba2d8228ec56f0a392ef601b803106cd2eee01c80ba966f0f94275471981be2cfc59b8718869b0d341bb4bb982c606125dbc019022d2ed618c837082830d241ff413b828204ea5d9c3a108ee16242104bb1820e05f25d7c4d509d52eb60be816305bd2eae5c484e496d717042724b69868e0dda5b0c4dd05a62b5258dc3e306e12c46162818495ff00242c14aed808611840dd4ae7961616a24dfc34706fd227e18d83368b930c2c5ad413b827600822dfc405163516ee20a8b688b7310545b0441b88362bfa2dbc40b1621146620a85188b5b107c5734479880211e22d4c41102d9169e20a8b6a8357116c0d545a588222c0a2cec19d137d16560ee8aec8b1f067444f4177883605da213c415084d08ae0cb822a8453065c114422d832e08b20dfc193037d06f60c981bc83e706540f941f5832a07d2180c2f306010c0e1798302860b0bcc18241a9832206a20d7c191035d0dc620b8370874b0e4c1d24425882a1092275c41909d505e620d817889db106427644e9883213a21b9c41706e506b60c881ac834f06440d345158b1e14522b1c5bb0ac512662db84988a8b16dc2a245818b7e16022bfc5c90afd15362e4854c8aa7154c2d445858aa616722b3c5530acd15ce2c285728a07161428144fd8b0a13f22a5c5a70a9510be2dc842e89df16e427745938b72169224cc5ad093110be2c9842e8b07165421743e78b060f9a2bfc57f07cd16062c083e68383064c0e04ba9825a05d620d81748843105421043ab88260eaa571c13302fd14b620f852c95c3065457149ab833a2b822d1c19b0b45121e0ce8486837706640dd41b9833206e2187c2f5061d0c4e17a831289430e6c25041b5833206d20dbc199036d06ce0cc81b2839b066c0e641cf8336073a0fcc19d03f1072e0cd81ca8393066c0e441c78336071a193c2f7064d07fe0ce81fe83f706740fd41fd833a07f21bdc41d06f50dde20e837686fb10741be437f883a0dfa221c443135508f60cf823c847f067c11f4239833e08e211dc19f04752e9e09b81528307107c0c1417d883e05f2567c41f159d05fe20f817e8303107c0c04b7985b62de24c5c20b13152b4620f8ad0830b107c0c24ba5863a0f325d1c31b06792e860188082973f107418d83cc973b128c2694b9b82a604340374161883e05825c2c2db027e09e2590c4ad16410a2620a828917092e662088b548b9f12b42e74b9782ae15c2590c39308222c842724b31882a2cc25cac0cb019e00822e7c4111621108e20a84228abf106c09281748ab3102c5aa450d85ce2cbc2ac83b9076216dc28681468abb105426e82cb0b6a0bac1d8855d09d6157c2e74b938a22155a2b4c5b70ad12e4628685b70ab2) (ReplayFast.packedGroup 6 0xa7c13e4c2789aa139a600c4a316052fae2d784ae979b128c23c4b6987ae0a1c6004b21868e309a443c3d7024a0b642628beb110e0f7c56a4b1b979a17322c1c4a50956160a1dbc4e1164105e60a580df018e05e40bb83b716352c8620e834716422da25a3cb47084d30861a580a0813f0da41b38349013e086c10e8538983b04dc29b4c0f880a2c0a56ecadd09cd2dbe1a3836896db0d1c1bd430b872e10741a38a7906152a6e20e8b6e951b158c2cc49d3868e2f524e7c41d14f2273a185c30b13a5273e22384df16d90c86190837c86670e1419989c083ab273c54681d515352f6e2038bda981b0c841e64bc1840a28ca5d9c02708ae06b25d2cb2f16fb2df417445358aa614d25d0cbd90ab509fe0cf819b04fd2df62ab8b0b171124ce1688932969b16245858bce80ff0f1c03f491d88122472290c4050a4116be21785ae8aa305742a84b41814e05ba28fc51f02e92c861de83fe963b0c1c19f4b1588122d3a4a6c4d9129a1392199c3330b152c3e202842295cb0d54273438385a221421a0c3410705133e2678ba4881b103460749d389be0ffa1a7c22f069d0e0e1c183708a030bdc4e944fb8a0213ea569c193008e13e24c0c2d1113120d615d8835057125ee166885e80ff01fc19e41cd88da07324bcc00b017925de09b827c92eb010c5e0429d807e06e20cbc195032e0a7211fc23f04bd07fe084823c80af071c0e4805708d9027e04f81fe92d3031c1b849678096020a187c45f042a0c3a4afc45f0371257620e831b15d5255e56e8b4e92670b3416488bc8bff24cc2ff87f4929b2df4175439985ee0e641e6405b826a016a300c19f033609ea2ffc2c9129901b60258031010d01ae30085ff00410006035800100d9254e30c861d00411e5616582c70f2925461fd817c929b0b1c16587ee8b4308242d04947880e2faa141c1290505126625685be872b0e5424c493182ae2c52496c4d5167112e60f584b8835700d46154191832206aa495c3cf08022eca494c25d1819244626a82d11625154614c85510a9e2c3c2e5891086470df41bd832315c9173e2e783e51641249e0b1817c924b061c099815302c201ba490c401079e2f6a48fc341152124762568b1c923307b40db4913983a054a488c15d05af0b5c349c4eb0d170ee40ba438b8d260e041c5868a8d271a4c1c28688921f0bd417b807d0671243617a82f7066d242e1cc82f7099604dc1e6490988162c021a7c2bd0362097a066c0cd069e0dfa482c3d30b6d240e5a082d4910f0f741f28520896b194c32a8446878b12d448f41a7878a25140d380fd124916564b3820512fd064e0c98594897303ec5d04471809e020a1e1c43903f90c566108470861f00ec0db41af8b1a2b220d3c3c5034e0f0c0d741a7862a0f0c0d383c5035f221c49241a7834e0fcc1f48911127e25144818259097612e40d78369126e25344a9830f03c20ca461c488781ee24c22c9c01303f90f0e2c983c2907f00d40db4835845e0b9225ac4b512b5164e41a891f123a240c493892b04b224b4494891308ca11f41b7845103c211c424a85930b2d20d649280ff034e20fc41a89051206088412c88871021241607f81a1034e088440889051212078c4ba4835907e03fc1e0833d034e242c4bc897b066220d2443c90512ad20fe1e284b5120609744ad44b5841225fa1e2c25b12050f0e488841d07e60fa41b4894b12a2254c1b7835b110d0c56488894512a2082412b8936835f251c48883f307820fa44a6833712a20dac4a5832b06ba20fa0d3c41f034e0af4171820104820f041e183c5096a0c541068213042e25a44ae892113020234240802b03e614ec2928457035d12d620f877d10f221f43e38b8f10c9071602981c6834f069c4bb81a7083e312c0e284b50fa2313c43144b5896a1f1c16787c2896b0b4416c8854862b107c18a886f05a21f1218ac41f05920b2c3e841f786de2b4a0e2c3f707ea2d320d3c973083e0b94171822f078a0f0c13d8c3d033a07dc0d381d107e60f041f4891904be083c10f84bb096a12e41b48315121e0cdc0e289cd120b24140f281df12bd241648681e1120927360198086930b013c0e54923809e071a2b7c4c50add069e0d3821f1249069e48c81a7040224dc4a9895108fa248a470c3d511c124ce16882cf05961f82492c41f0315248e2d0835b1295246e20383d517d5246612e8902921f072c00b844692070f0c269453785c609e2139c51905d508a60238c4681bb107420f80f501b907c614b8263045106f613381bc834f09046228273034e085c4818201083a107c10689851232148c4958537090207c4487804b01ea07cc04480d883e3023c0f941a784e60af41e083c3078a107c4928923124a09cc495820d123231141008241004e069c291853703e2093c48d4925842e09ca491c2e31241245602381c0856f038406e4273988a30fc100824107820f0c1e2841f056e2614291852b132213dc491820f1256248422b8933122a24b423e82e504e6097c49583f307d2123c493836906ae27344924933841e24cc487892d130701246234933883a107c10f80dc9247090462289850a4614dc15b8201083a107c61e892312d2260c5708c49126530f620f8c3d05c931360278020856f0fdc1fa82c518960adc117841f189a31443e882cf0f8d314616c8c4f859a21f2626c41f10c6))) (q (q (ReplayFast.packedGroup 6 0x31cc0f38a3b132e287c2338a3d08ea276c2cc803b003102ae0028a0b040202aa032c005141608040328a37015711844dd8a3280cb0014505814d1476079c50f846700ca112c0e88a33132e0cbc17d820104ae00fc055847513b6166400cc563003105360028a0b0402041601f81b304ae28ca042c04708ce07740e0401980520cbc1818a77073e0d4c08e801915e901960028a0b040200d40d581ed000e095c536400781f606fa002c2050412276c032899701f600c449d8939123206841008bc1020a09041158005034a096c12780bf0176253c51780130032125c515808506520eac21481190b2e050c0a68081132215042a4800704c2073450f40858026310404281eb0286287c13285488457081451d8919020a081412d894f049e28bc24b820913b601944cb8031040203ec05d824103422f0422b81e1035a148c29589910a8216140038a1f03d610a41948c40837f310405d410786a60c02082c2050412276c032899701f600c410080bb00320474102820913b601944cb8031040203ec05d80bf17ae27cc1a5845718f631040e881eb1456287c2338049037d0196102820913b6115c0d08201004e01945328bc103be041c01c8a3918b60cb42b281050a5202fc05d81ad00320d2c124811d06c60e9c51f410783422f040ef806514ca009c102845704822ecc294856518b628e2082c0e101e227cc51c8045186a316a032c2011232081410489db1926019401e802700ba115c0d08c97035a148c29385b31782041451f825b192904162a08143191e093c517849709620e7c08c80190206041c08280bb045608b453e826104c60a5416e8a34991f050c08d8117073e042451784b1892e12c2032c2050412276c01e802700ba115c1008c91192e06b429484fd191e019264bc241192a253c1248a30992b00f41d4811d023604c40a94c9383be28c2648c0e1007a2f5c4f980e71471323e02289f30187024c0614a6594ca28525e0ca0f040a28c2538c58508e529b664789de929f28fc1028a70927324e4102894e94cb29941028a36945728ec1028a6c92332f0452c4449806a246221fc43f097902ae10089bb04ae11241008025007e06cc0e881e7147a081c5368a65192228ac233804708ea16642cd856309fa0c040558066947b28f451d8a37143e311c197846718e93246536832f14c9323e52c82071465302e10080be84b309646054c8d821e00821a6c28d0b750c6e0ab840704e50c2618d889f12ba0d341848b6496a3056c5a84c8b831e062c0998bb895af0b341438ad69913102c164841a990f057428f437386320e1c1b940eb880e029c0754ad585a22b1a206c12502ae0b4456a417182e20f9420643a388160e8a5b5c57907ca2daa642c28d190a05a4585855705dd32160748b8785de2e1c0a24c83870e2ed2488c15712212dd65ba85a499030ecc2114be181be2f8263fc50f16162cfc2c484eb0762108a63ec133030e249a075c0eb0849301e0628185058a0baa22fc4a3181d0a7616f8a5084eb117c14e419f833e066c13a4a77889e301a278c4f114ee07740ea44f18342078c0ea41bf89e206fa63dc413060e0d8a2a4c2450a912d265a48b30939b04dc13e8153009e273204ec09d01b52cf6168815709aa2cbc1dc8b06954b0b6c59e4a7d81fa03c40be4247848e09141248a7c848f29fc1238aa498f30a045844c77881605b22a4c2930a9208aa63aca8d08e931ce10981aa98e3132c13c4c6f87ae09da636cba700660472635c43118d312f42694c6797420baa5ecc3b117b116be14685af0961319625185a4884f13542134c638282111a59dc4cb1675318626282cf1749317e26e8426966f01640e548f5880a0f5c5d088f48b7315542dc8519167e0ec459b4427850e2d7a16bc42705ae161a5a3c28d07ae2d1c174433387aa0c641994c5d816602e40104c5b86ae0cb41804c5986de0e4214bca51052e28ca267c137099d2eb65d682e49883004c00680868457125c1154b71811e2b8429ec0c90a0614f247ac28707f91406168841a828f0a1c0a343d987b22dc219cc501004201cc19c4507826a061c067817c881f103c20888f480b7101c6208b0b0b12109202bc05700b503ae28380ea922b26442a08915085a08aa619c44f065e0004619830098af2b7c5cc4aaf873a0e5c08e429d84ba0a72554c045004a038c0334a8b8896119c198847282f30e240bc494b95522a2c1218aae929325244a583fe98ab2ab41328aa696a3161c2a68b510531171e26a82d102ae147c17583b90b8d314e204841a98a32c2c5cc432788da0c9a138c4c504e1313e201838d08492f2e20b840317950e6e1cb839b0979312e59885910b560b2c1754c49879205f2623c02508960d74603c32f06012e561678b8d960a24b25bfc2cd025a055c28f4b1796fe057c492496987622c5a4abc407084519ae3358933826e132c30042e785020b9a213c15d09ba2e342134179880a10920bbc1790b0e05da2e4c4b70b9117fe49985fe80db03b40364911880a244228ec1391729122e1a4848a87b710144ab8b0e85af057459f80df09ba0b5a0bbc0c70712301c21383df07b60ebc0bb851d12d130e638c8c38988b00dc189845d09a530fe1c789b4980f0e2421281790b0d171e2e385548b730b442aa855b0b722cfc5ac8c07076930f626a828116bd30e62c384249857) (ReplayFast.packedGroup 6 0xc1605b8366847b08f432342dd845a19ca14cc385121a1822123c2471295099658d82d4848b091430684110d3109162028304847b099412285f105ba0a6414a8445003e0c3c11e8672861f0574164812d0a3d0b761228265083e0b742f8890b0d3a19cc5c68698861714442e542dd85961a7216bcb0505a907360c381cc853f2c2c2ab82ea85331894122c64d05ba0c2c12286270c9a0b7418582450d3e0b2432682dd0616091414f82d6847b242c26581a7047a3072122c4d9080a0c9c164815d1626146418782e9076604b4587867b0b0e1624485854d164a069c14c8b4f048a1992193c4d905ea004400f801b002e0c9c3148587059616f459f84a305aa254c48583e9034e2d6c30a84990c450c9e20289c102f2188448785d4861f0b24643430393820c0a185c2650bd50c0e48685ee85bb099416e85eb09b2107c09983990616161c2c88b3f0b560c0c16382ea8617107c099839912161364564830f0a1e153459f8303058e0b5434b81130616089c332430f883e242c185840516a90c2e008801f0036005c308860b00d6044c61e85fc85bb107c132869f0be6242c33b82d50b9a2d6416e8305880e183a16ec425053f19341c2890d0d19099613282c9053e2b1c16e8698853f099416e860e84cb17ec132869f18961a62132c2650bee31442c48b310c49099620f8265027e0962132c011003e006c00b826508220a7c21388f50d390c0e25f84cb0cf60b2c27542dd82ba0b242908b230a362c2c5cc860c854b0a44177429f8022007c00d80170ce630b403542658c1a23d403541178976045a131c3d312390966265839884af2c9458a424f859e306a11dc919142108b6265822b883e04fc1cc402388fa008a111cbd116610866105844883ff024c4bc8c2483eb2c3c1d88bae83e319241c2864c839b04cc5e241c197122ce20dfcbe90b9906de1d183a108b22faa0dac3fb06c5064e0c98c4e836702a462781ab95be05a20d0c9b9064d0656143857682eb055c5e78afd02e9064e56f8b76829b28a40f08a08820f151c5664105850e04a4081c55916a62e0205fc15707a63022055c4130615023e208841a80cb102c20d401986b61682003cb0b0ab10016100800500ca284416180050032081c03289d71422080450b800701c203ec078899313de023c14a82c0811f01142408a1b011e0dbc29e81f4800f001400c820700ca275c0038a15007a2f045088937126a120410080bf01760d8404480990582090414a82ab054a283450981f50a76150c0f88497020d019600380190156040c5308201040e2784531803b04b2299c22982570186086463989f903ce2674513833100c9040e055820108c226ea055c007040229b45298a4508c22bdc2248be503a2079c4cd8a57144a119c0238a551516165c4c881c104ca0944520406988ca0412032c46703ba01a2011c46906de032424a85530a09001e011800514320194014805d0046001c22a8019040e08044f18a4b0076096453789bb04ae10d410c81d103ce28a40558a43048a09940a6811b16ba045c1cf835302060c1448a8560829b28a45258a4304ca29bc122805d05f6244c5d3889d065a29a2055c109047607fc08b829f177e25da032c023000e01944d0825718e501960028a190047001c0028023065e0cac50b825718e6267a011c023000e006405582070402053412b81b318e606d400589870862072c03289d8829b095c10c40bd8402088a055c019040e001410089d7017a053450d80ab06ae285a055c45501560c020a6c029132603ec05f40ab88ca159405540bd86a6006400282010046081c4eb80bd13de053407080fb132600a40228a770ace13fc03381e5141d05361008023044502f6078822280cb07740a6402388aa006410380050402074403280230052073423380bd13ae264c07d8bd700d227ba083c25b143902f60e6846703a2115410381ed034201a661b8aee80cb02f4233842d000e00641038005040206fc0e6806903ce288c4ec803b04b228b40328241048a2f945108435021208ec5d3811680d3001400c8207000e02f40838467039a0114047842d03a211540ca89d7178201a462d8a1680d30bcc2b0856709de13fc0818069028600e408b824104b6019450e410788ca286c233820103ce27640c989f0817b06dc0d581d108aa006410382010456079c4ec89f108ea00ec04980f10b3202f42b18106845700140db81d108aa0064103822b18ea0c02115c9d713de024c100835315e906de0e881b708aa0064103800504022bbc11585990b36158c27e830106a60734022806701c208b40f380bf13ad08b605f89d88457074422a8474839b06fc4ca81e7132506fe0f581ed141106de22a8c36835707440a68019040e001410081a103da275c4f781a5806203ec5eb41a18402264c4c3898d032700ec0614007800a284400381d103da079c4cd8a57144a0536233832f08aa041661b8192800f00145088a6d000e0062055c59b08dd001e1878a5d040200ec0db843114ae06cc1208251148a29040558329065e001c4cd40ab892e01944cd80ab0852076c4c28a248157125c22a82f3090206542cb842f08ca296a032c455005207940328301091a12bc2d8842880cb15942cd84288033001450582010032041201fc03f0365006651981d1015628dc22a806506520014505820104ae)) (q (ReplayFast.packedGroup 6 0x20dc0b9871b1082018c5c3417383ea2d2438e40d18dea1dd43b9877107ae2d1203bc0d305a6061c099818300ee03444998bac80ef01dc088817302010fee10f82c286ff0a2c142865a8677034c1bd837d07f63122068c0d3004214744a880d0861f0fc415d400b8016004c06042f7808e119c60b42d385f20bdc1bf8010823b0054005811c85930d1c53c414d8592053451142c98592292c0e98a188593075c0ed8a0e8427084c409422788a614c206cc0d90f6904b6163822706760b9a06cc0d9025a0b4c208841702ae15c4187882881b3208440e881f05920362169c7690ed60b4c643442188222c0220bcb01104905562098bde81d7101c5a082eb01d6055420b441d89ae11fc2734417818a2c420fac2eb0aaa156c59f8b5903e906860d0827a881f10445d5440384a6257a1fbc09b01b50fd644282d10f910fa622881e315890f660ee83d887c30d6443f43d9804a2b4a1dfc0f118490a5e14b8a408747143c1d98be0874324cc338439995ce304a006c00d176d0e5656f8374872324cc33a438b880e30b2007c00f010d0dd620385a68123056c20284151616153c592858116822ddc14d84e509ce120c04881f308a614fc27b848e86d703dc0c7436580a611b40e5433b8a9a1552181c1a104f90bfe3458bae85fb137416582d985d22cbc5ec855a8427206416c87b4808301044aa8213008225544948267877e134a109c21312c9092622881d708ce11ca020c96312ca01041df825b09a501061cb839d05fa04740198041120e25ac22d8249122e00ac0ef81ad0a5215944b78c4712d909261208249048625c44b0896d03c20bf448b839d13a209544b58267120d0bf601c8aae84cf25bc4b6832f0412099a12ac397073a00cc12a811c85eb0a5416f42b586020ad41c842f188d2260c29a849485330dbc064c9830a66140c064417b82f603dc0c5427388ca009c0f1833118462b12135c41d077a0dd41ff426786ba0292114c485045214bc0f9424580220be417b8376847b0a14177422d88262d6a0f8c2d10b7106ae0148c32814b00bc05241918822309a0c2c3d3074105de1e983a282d7101c207415d882617220a4c5a3087226aa08cc157168103660ae840504e5029622d8be3032101ae54081dd14e5016e219843e803f0f1c19e401b881602940b540179916307a008c64f0cb206ac0088017003e192c326806b098a016c1c08403082e03641eb812908422c7c2c383e107760c6400d40d981b20f541c084030842161c0a5891f018a31f42f540d98bd6243c324406b845a18e202dc22d0c720b3c323401f8c26007c32c8011121a0e2c02d86890cda100c61c405b921a0e2c4da85870e3218e200fc6470cb2132c26984a30caa24c42fd401b921a192200bc64d0bae005c32c83890c2605dc1688646802f004421a86470c9a08f42eb801f080a0e2421285870882162c5b38b3f05ea0bdc00b845507ae006c33d8129050e0f640a4869100ba0cea00dc389080a10942c38b3f125a18e200bc163083e04cc1cc84bf0266006c00b80db030a0b145d78658803f19f40f885891616180c05481688023016c2eb805b023200440c5864d0022007c00b805b0036036421e892f1216073c03589f0818f2434348406b8c2618e41c489f504ce05da00fc0c70c2500460d5805b0c9a006c00b81330022036c49340118caa19641c48245084a16245928587167e107c0998399097e08b41a982f509aa13ac1628c8b018a2434135801116721a14209845f16b5004617a8011003e006c00b806b0cde104c6328b5a84d713541c48245084a161c59f84e9092612442c48b2505e2004400f801b002e09ac03585d1184e16940758453091e12942cf426b879e0e4c26a8245084a161c59f84e909261244275814b0b16105c1788b390ba61a0c18c8a9107760d14135812b025e24ac17e82ff00122bfc2c183948233004400f811883e305e4340405b80b606ae11e863e80b717ec14c81ab0606242c1f4890f05ea0be41b280a303e2016a181c64d048a06ac2fd8b4d08e906ae14c8011003e06ac1818119822e0462181c2f505f20c0a0d5c36b085a0a6432680a30bee09141fa81ab08e90fd617c890f121618841f483f507ee12061c2894886d710b414c82f505f2062448583e906c50c0e48583e906d50a663268011003e006c00b824509020c0c14c861100d60b64262860f09aa2c7c1ea849886071204122864d095e1a7c33b89470e32221c1ea85870606243c34644af8902055c32c85710c7112062168011003e006c00b862912a6187c26282cf0902243c31083d504ee189a240c5f70bce11160948444822f0bd4008801f0826045c5ad442d8c9a10b42408646893318241eb890f0bc9120659a8639086a1204213865889032cd421a824508aa0734487852d058a196460d84d516be0f54142862e888b0a1c2dd442d85ea061c122864d085a181c23a858916160d9c0518168885b061c3268445085a1202246cb8909cd1206008801f023111d6598830288af135456e4445830e0914008801f0036005c05180ef16f21154222860f00d6109c30844558be60c0c2f685f50b0e2cfc496444583562cc2220c01b002e036c5bc443789460c9a21ac441088a10f421b84b4885b0bd417c841306c9106e0c3813316e50d5e5f78558864f10445cc85170b8a2d3a12bc2570b11) (ReplayFast.packedGroup 6 0xe24075821d10710bce1e7840b18cd098e077826318f90a7e2148001982a0002131c1870ac1065e26a85988253028c1b340ef81de04a420c840b0726098c1e78ac90b0e16242a68b0b164a0a7c3958b0309aa0644252872302b60b2c14d81971806160420e82770bd2081c1aa846a853f03bc094826309de102c564858908ee061417d8b0b0ab22c940c8816906ba028c1b3886684c703bc0d08128832b0a7c45c412986ae1cb41e988990b922c3a081c261020613ac2058427125a172c2e68b0b16b22b245aa87408207102c08187450eae0b1c28e40ef8a8e04a407781950e56102c44b8ac908f2161c2c48b3f161611dc0c282f308b221845bc8b35031e034c427828d0b7612a463b8b8902d20ee4093812302b200b4328888d0aa213a20cac1950e52306438f419581de135420583d3036e098c2588b0f0b122c2c23b8b2502d206140c880a305f60d741b3884881df226c077873318321d5a077c40b07a6173c45a88a3161e2de459a8589031e2c2c23b8b2501de2e240b4818509ce0bec1ae8367115904a62a381290a0a138c331865f032a1cc2271c1290a0a0b3c262842709c61cbc1d98276825304a43ac8901116e12361468c108253123460c84e302521cca246c8b50eae123413145478a8e2a944308aa510c61c841e98aa5081617945878589161611dc5928169030a0644051835d05f60d9c42c45e5954a217a2a3c5470bae1cac49685cd16b22b2439445d78252109c14385bb112d175614382850e2d123e2478b788ba7034c63e4551801212445fe41a1881615420afc133083e061c49281a102be30122e8cacb10c517262c48b0b08162d54437455190d60b2c28f454f84e209ea2a3c72d050e04a42dd88988a6f154411285368a3b0f3c633450b8a1614722a1c2cf05961b6a24cc7db0a0a1faa081c129050e126408185bb059e2372284c5430d4a142435445438a861adc5f986dc8a8704a456b82870b761ae228ec7570e26147439e450b8a16233c5f987ee8a172b5c143880d18221fba284c6a316961a8224bcc510b9511ae2618226877716c44304271879a11b459b426f8a861f420dbc40b0b91065620c839302520f4c262854f0a120eec16782870a8e09c4235819504de125c2858477167e102c28281b7167117264828b6b02ed16e6165886c8b6f0b2c43545b3858e21ba2d8c505109d16be46685051165168660c88508a930b3c2a4815715ae2ea43aa452f884e2e5c297824e8b3f2c044684599850a2d7a0d0c133099611d4636841b073a04240d0456f8b322e3c2b788cc8b33202c3f6890315910a7e2ac82cb053d13be56485891616156443644eb89d62b242c38589167e2c2c277873b05aa1d0a277c55909dd15de1658c6686af237c48083570eb115ae20584ad12d22fd22b3c2cf0e4115960ab8c768ac70b3c175456181ea2d822a7c3d3028d152616784990e21150e5bf886289b71f4c2138702836f136c0db45058502318225ac157096a0b442a188a1122214122a1cba90ae222ca25ac8b5096a228a127c70f0e261c44127870489c7138c39987310e5e15061678c3a89c70a1c24c85bb059e22d224cc3d30931123626a8757091a138c0ca453d895a103a29ac28b05021ee2299c72f05021ce212bc52f0a661c3c388870704ae2c3a299c90502ee056c23b87f10fe616245874531964e2c3a275c4eb0ea914be1e783d30e1d12be25787108747055c63b83a30b6d14a65e684d28a470a14140881a8a4312b4193424b895a092a28fcb9305d514760ab84b48a370894145824a8a2f1f0460c87ce8a230a1458440d981b21eea282c9211199140e3f587d318321fb227bc3d309ed13f662988cc89ef2cc45f985890b162c2c5b38559028e1f82277c8db088a22ea275c8db020a233226bc0d3137d12361e9840b028e142c5858b250919130639c8c790e5d12d61668ba8896321342568896895f1fcc08287ec89330a1c5c8814682df056c0b7449596f605a2247c063079911fe402847f11f9120e2e68b59189d05c65928b0b02e111fe4648b9711fd11d620f893312162c5a135c26b10ee225416581f5112511a61c4842488cf0b2c0fa445f80962c8202fc05f066511562c38b3f09ba0b2c27584bf16a111061658180887f0e2c3a9426b84d61e1221ac1871669105e249822684d721a41358417086a132c20387cb112a224c59a8b85030e1b3c26984a317f6117458185c316b230fc0bc8883113e222a21ac877112a224c21a81f4887b20243f487d9187a201a21ac2cf10b910b6166831a882f21dc1e5c8951222224a135c78510d21c9c13583cb154a21dc59885910b56212c14682ee87971c9c44a887715aa1f2a1bdc58912ad09ae393885d04d61e1205ac0b101690cee1e584d284d72cc42c885ab04d621da176c3c9177105ce167828702e509ae14382ee82e70f5c0b94183814e05a20b9c17305da0f745d0410785020b1c4d683fd07660ec40838554825b1364096418189aa10141eb85bd161e09dc2c385890b2213042618b3f164a16ac2768c2705d2114c23e85ae82e72ce41438b2c81a32afc542820913d502760f189bc80ef075c4d7406380aa0ef41ff826b013900fe110833b00ee0fec10f80fd01a62db40c0837b15b20df41628489078e018c419803f0405018e0318203185e134a031c8110ad60bb42ad8b5901a2)))) (q (q (q (ReplayFast.packedGroup 6 0x10dc1d5400d8b12003415f841302ba2c2c592820702d22e245aa84a30146237c116809f09ce0c340dd81f914f620f2079c01d0976045408983ab022e0db416f88990cae051c07980d30b5904b609681470e8a1cf40838732825b237448088cf025a22d2079c4070e8a1d3c3a48b5515be270200ec16301e604cc0c385d30a0e04440b0801106ae00745cd40f3872e107c12684cb027e2cd416d8b79038203cc58e8302849b2264120c863044f11143964225880e2cc421183d50e91081e5858b55081e237a0a3c40707ae2cc42c4858b16162d9c5aa81471179070606982ed09ad0416135889081b309ac47f4065976200fa003c105000e019406c892105a207042658b9d0745070616884b5121215ac46640d981b20704265880b173a2c620e0c7dd0a0a1fb206cc0d90996134c25185a50b862d6456487db049615aa06cc5030a821262032c1c100ca041400380d9040e0b4417985c711b613741688137099614da103c00700ca070406c810505c604dc3e68ac908aa1f1206cc1c1020a001c06c82270bfe081c11242278b8e0412112c56f1175081e0ab856f1752236a06cc0070382041406c856f0fe5036600381c10bfe041406c81c1000e0b8410385ff03162944160820100ca291c0828241028607440d88a5f142611440d485270a56152c2c282930852131449683d104ee125c3f84207820a001c0e085ff0442036606c819703ea1faa0e0c105000e01940e082d10816171c28e88968383070409b8b3b058a0db425187cf0b7a1f320e0c207159216245858587167e07043e1420790162e543f54105820a248444c41b792021084467410580ca001c08287f5101e20340cacc571591046e15082a704f104163e8810512422402082c1050fa2168445a84ad13020e8a082c26f0fa204dc59d82c50636226205fc58701be1742053c80b084e1faa032c0a700ca02fc1a185c70ea902fe205850080cb029c03280be820709c413e40bf8e5a322443740a7800e019405384cb173a095a053c065000e029c0818704814f019400384af014e13dc2138194814f1fd438981050fdd01960038065014e02fc08d84cb0a5105de16281f482372b242c885ab044e0a6c38282a50f7102fe0038065014e081c265811b05a21ca462980bf052220ba08dc80b0e1e2e740db410f850a1bfa053c50b014e043c5f9872c821f203c38987bd18320a443ef85bb169204841628b3a814f102c418880d0eae0a440ab83d309e90196003810f0236089403280a706aa244456a872a814f043c003811b044a01945648589164a102c1a04065849605dc2518065069e12c2032c0650f7e029c24a82ea844b001c08d8207044e0a6c3e14207800e089408dc39f040e098c08d410f849a2b242c48b0b021e15941aac0070a2d0a6e4888ad50e75043e1268007021e2b242c48b2508160a6c1a0c34105e50d0e488872a86830b141688b3b0f9e300419d429b800e0884284410f84c6088408742638a160bcc1628b3b179a0cea126c007049a081a0bbc1770e1e24c43aa417782ee15d42bc80df0b82157c2d2880a849b092c3e6806580ca1ca2125c2d10f9908960038225044e1fac27e8738844f14bc2a44225859e0b443f54207901a2604406890118a61d5a0b7c28b104503be2d9886281d7148c410828b114102a6167885e814b0b3c16588b8812308244ef400781de029405480eb02de024444d8ac9000e22942828b1911760686251836c81230f3c1c98c19161e161c2c48b3f10a20244422416f81d605bc44d8ac90342001e003858883430e7c45286e10d0219fc282815f117505be1e7839f18322c3c2c38b3f0b4224b436382450c62057c42140eb912e03ac2db856b109903ae45a852111b902a605280ef081602a40d083cf01d605bc2bb886c82df2b242c48b250b0e2cfc1c9892d0b4a128c048836d10a5024626a809081d703ac1228653162e1b4a075c0eb08ea119c36540eb95921624585840b02de0b7c0c380ea834302a405281a081230b2c04884ec82df2b242c48b250b4a12940c88587167e24b426a8b0b0a9a0f3c20c840b072617642a186db0bba09dc276815b02de130c23e85810536081c1aa82268153029444c889b079e02a2075cb8315c502a6587858916162e6443740a581de03ac26582630a52225c55284cb170a089421a86d1109a102c2e784ad07a216942e185c10a2a15ec2a28169074a092c12680a701520a2c052426385b62de409984cb04fa014c21a852909962e145bc80c5154a0e7c3788901116a173c29e83af07a215b447884d317f6117444f88fb068223dc612836681d703ac131834307762b242c38b3f183224b442143438b5e217c61e884c86330e1c18c8bb506e60d041a1841684c722642d0889a821f1bcc60c86d881d7098c077810f01d610745648587167e11644308ac90b2216ac2b14459925a042c09982450c6a07d41628bb901af035c06a8c8c81d7107456485910b5604cc075856310c103ae56485910b5616245928b0b0b0e2cfc26a892d0b4a064425184a509a612fc274847d0d9218dc319885b03660e2424980eb044d107644b8b9510bd0d5e32b823d848a0082087c10f11321b540d98888821f08f40858657048a043c6148b6c847b226444d83cf161e16442d5835710c608f440c4357879e2c3c2c885ab0b122c2c09986d5111e) (ReplayFast.packedGroup 6 0x2a608381b3048a0364099839702c6107c05480eb10b102a6209824502ba04cc1cb8163083e050405483cd05b604545bc40a9882605741cb8163083e02a40a083cd062e048442b83ab063a12cc0aa4121871e0dd42c885ab10b6301c0b5410781b204cc1cb8163083e041c364811789960b6c5bc82590321045613e806308da137a083c9330bb503665ca81130b610336006818f166a036443080d9001a063c59a8021000e029408284d50e422cc40668587040e2cfc1a6812117ba0ed2066cb350c6618dc0c082c5019a2b3a06cc00d000e008405280d902e61caa06ccb950041029608280a501b20b7406c83a102660e5c0b1841f10be03ae26581cc81b32e5444b40a5814a063c59a885e814b225c213872880430034052889901b21b54010815b032603ac1b684a3064e226a075c8d1118a10dc20383ab11860e545aa4021804221ba06cc021014a226406c811310de041c42840d9801a0084052889901b2063c08a80d5022e03ac1c5875881d7045c0ad82bf128213643968407082a2cc42c3858901d615fa08bc745114e2cc4146858c822b051c39e40d9801a0084052889901b20984203812d097606cc08a83ab044a2b7c08b40d98de61b8c47a86a881ab12ec1b640a5800e036204cc4cb091d0086003800d112a02641138021036608ac0998021080e0e5c20f86f30dbe029426582db0b1209f40b886c5043a09c2010c22b049a03141208133072e058c20f814509960b6c12c827f079a2e1413e8055046a08dc236815511f2095c06a81110041095e1cb846d02aa0f3418b80c511e60e240b54145872e19ec4688679118a057420980a90282231c1e68389028909365bc8862848304cc1cb8163083e1bb436f85e10bc6132c16d8b8504fa08dc23681548457063c59a8240844f22541cb8163083e1a7434d88cf099604fc0e6c2db16f206461e6827d08da0db425b84df074e018a0aac39702ba104c063c4df18c50266003800d013222640d986d4814b178c2f08423084a0f541c086eb06121bba04cc889112a226411381330132058c20f80a5018a05541c78389018e223c05585690d1d0556209815d072e226c12286570156050444783cd028b0c5c0b540a5912a044c209815d0266101c0b18017124e0b14052855b16b2169c2128389028a0d1c1bc83b70d1e1a444e74145828a23ba052c2e710a10266203839702c6107c37986ed0bc2178c052815d082602ac099811302821bbc1e686d9062e0a040c880c502d60e14375830702220c74086833909be02640aa416b880e10942c3816b0b1106460b185e30bc202ac3778133002e249c16282e90ab62d644e081450dd505062648b6509be05020b5c14b01d60dc20a2c30702a20cfa075c3e315cd02a654d84e109be2d9460640a58de21114354400d801a001c054810501d6107c0a28191026607340c38161045607040528407049a22ec33b816b05f909362038133030e058408884d501de19a4333817f02d60b1416c40a5883e04cc0c3816103820afc0c380a5053908ae0c382bf04c20b3c14e41918e56041439480eb01ed051608280eb02261ca439580f78e4603be26a8407059631fc5cc40eb81d6101c07b8145026607340c384350ba614b40b08011058a03bc0b582d909aa21820b5cb9b06fe18b2077c133030e05840b580ef050219845cd416b832e30f43158b9a828b03dc0a2801d0e4105163958c3d0e3d03de0898aa50e42044c3958567171903ae07584350e5103ae07b8145039a061c29680eb058a0ba42aa8b3f15b624b444b41458eaa14cc5b1873881ef044c39440a9800e003405480f7166216245928145024e0db425185a50b722d5c146884e82b30b1413e4145820a12ec1b680f7024f05cc625885281ef049c0a288db1166137416580f6828b16dc0a284a30b4a17142d582e9051a21320a2c36d014a175c45c88a109ba03da093c10509760db4082812711b6317c4664127814a109c45c8411024612fc1858bae824712ec26940a9801a02a400e816b02e621840b98b310b162d9c2c48b251616161c59f84d50322303c2298207069a0a342d484a702420ee40938123076a05a40a2815909d20b14012847d177218dc3198aff01a6124c42d420782e6210a0b5caa50442081c148816a840f05cc409416b8b1a2cc2066c4bb067502a6006816b003a02a201fc0cd007d02a62eb88a1051a02a40ddcb7d0a1905ae0068aa50bae217a07bc28d0a1903be2628ba481470b3c143842716ae23f2006c00d083e001c07b80ef057e06ec0b58133030e058405181c19266242c5cd40a3830e028a0b5c0f702d604b444c84cb09a6128c3968b31040e16220ddc69711fe1a5445888d9087e041c0af88ca81df001c00680f701b212ec44c836d02d6044c08a8221037603bc5a485d510c506ee20a87450eb21cf40ad84d9058e17541fe89ad0aae16ac1d68b0b164a0f9c5728c02822f051c5aa8744822b23dc46b8c2d0e9903de0b180f7112a04542838133030e04440b0810d06ad045600e88990e5a2cc41eb858b16ce2144141886281ef2a9444a81131132222439680f391362cc42c48171107208744318b310b2216ac2ea82ee803b2cd407b8b78801b001c06c801d01e60afc0068133030e058405184cb045624cc5cd40a385be03bc528400d81b22264203800d166208943a28759013f)) (q (ReplayFast.packedGroup 6 0x274c0364177841e2fb20bac0fb00622ba2057c02501162aa427d80ae82df014c1fb416b9552305423941598062259a0aac77d0f2a1dea0a2c77d0ef60b2c3c5412d800a2962048ca5901222842093ca8704862a9a053cb75014d01fe088807e8247001c43a412185460aa413c4119800e21da08bc00710f5045626682371709043e0038846821b001c43c4107800e21f207bc0070f8d03ce003872481df004406982d281d7091419140b181622bea06cc02707d103362058184817f10ec63540238092008a034c1dd00d102a602e84f0814f104408c40a584b60eaa047c36f05e101fe0068c7a80432d64234400d86960c1c0868338800f0034003807f0042023c05280a9014e02fc0668407179e2c2c2c48423076605d4168889a819b101c265818b1222045409b8bcf1616155c2c48b0f02f2169c1d98175058a0bbc06689cd12ba22bc145882c819b2ffc44240bf801a1f3c006800700fe008404780a7014a02a41cb84070996062c05f8137024a044406681b901b213543e087b5051624fc16c827102b103663ef87bd051624fc138814c819b02fc203836d17fe128c20785890b962c3c2d383b110060fd45d740bf86da128c08381ba814f023c052840703161acc05380bf0de62f3c1688b0b039902fe265891101b21aa409b8bcf0a262c2c2a28589161e0ecc1ea81750dd60b145ff84d304f21b0c251851a814b1f3444b85c71131023e04780a381aa09aa047c08f0996028c09188fc81470354052408f81aa2012010c07f001a001c01080a3011e2dfc0a2891110c5029e36c89110dad028e04781210b8e0552047c7cd087a101c04780a30fa618743f686190fde03bc0d987e10fca029c2c3858902962c2c5928b0309460eac1168b83025a0bec055816d02d20e3c3f383e3176a038c19940a78b4e05e43f185690fcd028e05187dd0a0a203a051c0a3187a1f42051c7df059e06cc2de8c1b0fae128c1ea83ab0fa9023e35b86bd0d7630f435a4021801a01fc0038021022609ac23f405f890624b2010c02100be03ac25d80f7080e0a6c4888ad518721a9c0cb838d07561d2a02fc021014e023c25d816b011e029c20380a3084e2cc430e861b0c2e186435b8589030206cc58585ff0fca2e0c1d5822d01561f8c17d805f0fcd028e05381770d420eac0d9870a811f1c3405187e880430334075808f080e167c25d8157017e0eac07980210dbe064c46240f38d52064c3a6408f92021d5c4bd808e81d709ac46480210ea1033605387ef088a1c4a03fc00d019a03cc08b807f01d6043c110840703e2244416882e9109e0a2c40b410f8b8e225a075c10f11320884203813702ae0e5c075851905d22144145881881d7132c162838304fa049c40c407f822e0034079819101d605bc03f81b68323045c079820709a6128c498814482df2264428816f03220a2c109420781e6045c0aa842d10c507360ba858919010646584886281d70b4407584bf05a2055c090841115f22eba03fc40700fe2c045e788c316160f541bd416f880e055c28c82e910a20a040b74155919e31e445a4117801a03340798117021e1f343e884cb026e08840aa81f50f9d05561cb82c504fa1ed43e0812784e20a2c1fd8972824b12dc2694117801a03cc08b800d04421f440c887cf080e049c26a853505b1045e3ed87eb101630f4406410f821e05541b684a3022e055c0e6893105a21d544598125051a2c1a0e6c98103990556087836d094605540dd87cf020f303c2e18b59020d06ee20387130446203a0aac7db0e1e2034146824b0375043e0878155040e244456a829b18f21cc2103c2070e6631e439e4207824a2da41a688a2839b1d5c047890082ab25ec090808f0981043e053810f02d6136c61e87c2821f1c4c3ef848d0fdd03ce06684bb06da03ca083cb310e0103ce0668113019a00340038155021e065c0e680f3020e1cec288871481e712ec0cb83ab1222081c39e80f31189081e2ea8b08839b01fc0914197817e041c3ac873b12361d1a05fc911017e0892087c10f101e05ae3f681730e21043e110819102d6043c3f787050c36185c0c0410f850e043a0c8c7c3059e1f420bbc70907aa093a0b5cb490e0a2d8c3894155801a033405380f781ee12fc09140f781ee055c0aa816b119e1ce426a840c82d70a1c2b8875682ab2cf458488ce814f1c3c053880c828f0f545ed414590c231e4427412d900630f43f141278fbe1f4c0cb87b6824322cc63c88cc822f04543958ad5024a0d3445b411592221cb40928ac7069a0e0a083cad5158e0b3446840f78eaa008446640eb979e05d458583b306f50366092834c819b003400380a981520f2c3e540a9900a23f4052c5c711fd00861438b08801b0294010800d000e041405480cd01ee036409980eb0aba21b2075c0ef02ee03ac4298c7115e60db206cc0eb01b204fc08385b9022a0e2c39541158e8622946428b46820f06cc23384070c7a18ec39188670302088c20982c509462b4463840f78da603bc36540cd820a044c08280cd09760db443080f710a618cc31b8440819b044c06640eb859e2e5416b850511490366093873b01de1cd2066c2cf02e62e5416b87428153008405288970b6e104428f886a8133058c20f8098814b058c010800d083e001c0828397014a033409980d901520e4408b88608153036405489330c69) (ReplayFast.packedGroup 6 0x139c27282c5094e005c06280a510e201fc056c1b310e50296548831907c6065204cc397002204cc20f84cb05b6049413e846d06da137c04c409f873e029200dc00710fa001c0568009003a006c0c386cc8037006c00e800702321b3401fc13317a5006e003887b079e001c5fa88468013027c00e803f020e00740898021000e21ec26a8aa5003a042c003824510ee21541e781bf098a306c27482c5002e031400480d710e900260038877159216245928407092612446008389000e21dc5648589164a2c2c2c383cf154a215460d84c50c8a190420380091606001c43b86450c8201bc25584a5085e165c2378ab88013052c1628393154a001c2be8c83025e04ac134826d07c60d1400d8195001220cc2c1821d03062a4a052c00710ee211c60c887a81330e9c04c4021800e0084432409f803a093401fc0ef162d008600e8007014a00843358113023d008601080d3014a03cc01f815b003a064c0888007001a22fc5c588e6801b104c183800d06c500860ad80f30326007401f841f014a04cc003890b0996257426984a3004201fc472402182b6064c2038007013e2d3c47180210b85044600388ab013e22a2069c111014900fe01f80d302b6101c0aa403f800e00fc14983d5054e1ba2088c113003903ce00386cd007f007420d801d030e03cc089803f00220444032814105ea05fa0a0c0070cd6047e32e8b8b0d0d03ce003814081a7001c43840a582b6101c0b6811f04d50196099818702c2107c0e0890b02bd0076003806501e62cc400e83d70149007600e818f166a0562066c3e50329007600e800700ca03cc1eb8b31014b162c5b380cc803b00740ac4065814a043a01fc065079204e401f406581a6058403240cd85062152052c0a502b203cc00380cd043a0a2440a40cd954a2152056c0ef0bbd02960ac8007106603cc056800710f612ec5988589000e05c41228643014a21ca056c26b01e6001c4198b310b122c2c0b480ad10e62cc42c48477161603320acc0f3000e0e2c43240af81c602ba006c2f9001903b6076815884bf01bc12f426580de0b0a0fac06f057d026609f809883e301bc41a400d822200320e0c1370381057e499815e838f077417b40bf899202fa031c3c100c506562088b40830707140e3813d1771057616881f082830b4c2da406f80de09dc037887a825323040038790814b0e5c0b1841f028101be11c80a500de09e2052c06f10f9028e41980070edd01be0378195014a028c037812902ba1e345a181130f39057626a81130f3a0f3c0ae412989aa10145cb815716260b1442a8137167501be037827f0305028e03780a30252001c0ca875c814b01bc052827f032b0b440fa418380de1f1a052c4d500de02943af86f9110e0f5c3c6815d83420b1a052c06f0252062439282bd10662cc42c48171161611dc202815d04d60b6412282af055a0674244887317e202ac20980a50fee12043fd415d979e03343fc406f80de09e443e806f80de0a3405182a300df01bc0898129154a01bc25d815d031e06543c686f9098a31bc1628182832b063c15e883309761c9416c82a103070cec567415d8efa04a415e88330e4a2cc42c481710252058c03784bb072e107c077864310e605060ae84130282134a037c06f025209ac3be824d1592162458582bd030620ca094c0a310c901be0948133030e2d84085864300dd04a63be80a3032a09ac15e8833159216240b888731592162423b8b0b0e4a0336066816905f604a20cac4050e7e23541608b310b122c2c23b8b2502d20334613835d05f60c1446940a3814609e4051887c82ab2c342d340a388ce10140ca80a317ce1d7a051c0a3032a181c3028295080a2c5c35682cd0f1a05541328c1b071e0e341e787990f3602943ce42cd8996044c3ce83cf059906560518113032a09aa051c0a304f221f4051c4670e4a0f5c5878587167e0b5405182a70f19028e3be819501450b662028b31000a115a0f8c2eb0aaa07c406f8b3f07be0f7434942d791da001c3d94117822e1e22037c16101de01ba169c3cf11c10b3626984a307b50b1e202853085530e5c13842a798ae2c3a152c801000e1d920cbc601189a065a151c0070ef50a7613c887c85371ff4003876085271b9400386ae816b02d41b3428d954a001c5ca8778850f001c3c0427f800e1d6a13cc0070f1509de003878884df00144d14263800e1d9a130c0070efd089e1138ab9138a0cbc559425b82722ec212cc00711d1095e21884330b26072a127c18914b106de01a804f036e133c04341fd840207f2108c09704222fe2126c6cd000e1aaa07cc0f914b102ee10080ba836b0fc40da424b9336277c0748a5484830fbc1fc423f87e22f2211cc879046f001c3c341fb847e08e20e9c1fb03ae2aac0e98a84845b2a241028aa28457014c1df4227844e2ad419889c2844f0cac19689c68427084c55f42259352272410289b683af075c0fd41bb83762aea04ec09d150a26a40f28a7e813b02740ef81e1138d027604e8aaa83af076c0eb8a7e844728144ea820913f907260e381c900260f0a109ca85040a2a7a103c9fd040a28020fdca9714ea078454741cd95762a0c10489e883772a741028a82837308040fd41b7806a11c20cbc13b04f5064612884a0830b11f4047402f88b600bc1808a8d04910606198806882f307ac036c04b077e))) (q (q (ReplayFast.packedGroup 6 0x4ec06980f1150e281455d802703c61144022833100ce13fc2c2847308c6002c0e5402580222afc008802904420094502813b02da052405240258022037c4e48abb066227b4012822101c2011409d816d150e078c2288067158213fc2328a708053004454c8029016a2722014c0110052077455f4029802208840148047157e0cc455d4029802200a40138025156e2a1c06989ec808f0044023822101c2019c27f8585157e046412481c7010a2adc543844d00862b0c2018c548003004405780df139201ec5438abb01c22b0455f84650662078c22880d708e6050c00040af802201ec54380df1392009c09d8abb06a6038407c89ed014a088455f833103c611440e3811b1532001c0a480af140903e600880df139201ec5438abb044203c45608b6d140a2afc1b781e3105600243b640df802202d607f8a5880f704ec00880b506a6038403d89c9044205b455b80d7157e050c0cd81aa80f702d406f807b01ad037e00880f90271035e008824e819b004452b40a78022266a048c0110259005625d84a3002a024405382d7054a1e840ae87ae814f04a405387630f620b4426a80de814f029c1e780d6814f0b1c26a878a8123001c366810510f602443ff80a711d5024656483cf0b120b1c58580cc802b00543c480150976128c04881298f3e1e8c3ce84d50b7d024600a84bb094602443c5840509aa2ca42de82c705960f3c3cb8aa50f1d02463d587b103aa102459485c5025216ac55285b705d500e60088090802f005c01c815515d201da0aac011017a074401c8ae902fe063c1018213037608940cf81430662039c14f4017802202940aa825f017a08340f284d306da131c0fd82b10a5a005c101817103dd05560aa84d306da127a0afc01103c9055600881c280ef004411d406b802229b201fc03f03b201ac03b89a680d7078c03540ef949603bc4cc412b8062024c103406f81f602f2032c189016a063a031c2310479013e205840108121eba00ec44b03010046095812f003a06d4008807f05160a3c392401d825605540af801d002204ec0c689dd149e292c5268a31149211f4225835b011a2bc200ec01103ea018c02780150efa07240b9801c80c707d400a879f0402013e59a836b16f100fe0ec81e103b5004601f8015002100fe095804f0022001c10540118efa07fc3ad823900ca0044056803e80230194008877d015a06d4031824d00de156c5ac8c4f187e06bc3d3800d0f4906be3c48c3d0ef101be1748779059e1e2a031c0110efa018c0da406580221df40da8785035e018e140877880230db40fa84cb170a01bc032813303f20aac0318b7900a604ac097801080c72de426581630266107c57583a700c5013e027836c810b011c27c8084842f21e4004877c842b0774504420f845a2b02106c18b012107960c78090818b264c0f28a18800b0314002826f01ce27ea08dc11b104d076e0ed81e51349081e025823c840b099c12e8205073a2742102c3bd066d070e12380a8836f2ab40ed8a98833f081c502419b957e27240f28aac830f0384605411f833e047a092c0ad024904660148118807f061c01f41078336041a090c1c3036d03ae1f7830e808301044be820512b1003e56c800f01d5046e004876a820f024c029823c8207041c15d40dd826e132c081404f83ea01bc097813704ea132c0da81f901ba2e9c0278033155e083413840dd8276062a027c2ab046a12742658137024207e408d806f015a2e9c636804f00660e9c12a84b7047a083c1f9815f01ba0282107c3ff08da0d44079420d926e24fc121893c841721f442a87c7172e21ea100c1b50f5e1ec461e8790803b06d400e8c3d0df900b6195802d089e0802101c151031d08061ac82b483ff001c3c5815d046d037e06f82ea83f330ac13d40df8aaa155c06f8b3f164a2ccc17f409f88ba31141cd809e83ab102458141b580de02a205ac0b5027504f61a4810f15d502d6110816d016a04f40da8a7c827b088409cc16d06cd02d6110816d033204f409c80b482e71e2c0b9877883931ecc3c981730df50466227832f038d028e08c80a28383080412b41bf840220fa0d9c201039106c61008bba8017080400541a5840206920a4c2010291065e10081fe818708040614195840211220c9c20115d9060e100848882ff08045eb4171840216720b6c20115ed05a6100858e82cb08042434161842a028a0afc217014502e605c80a282b7082c0514159841e028a0aac20d014502ce05980a2829706c40514141840207e209dc21f014504be10e80a281830804060412b8402099205bc0b70145049608784d2823f132c086827c807f091401f4119848a3172088c245032d031e12280c6821f09145b2410d848a04ea083c24502c903ce122844681df078c50740b5848a02d206bc7ad16560a6a069c21515ed03160028a6a817f132c16f40ad8c86001c2fc40ab848a06745fb40a9821e1dda052c21b0406028a04fc3350799026612c87a880ff098c40a4021815207544d98442803b1bdc0048738803710ec2648c68802b0024086400f802a003a008c0bf039500260038643000e21f400d80090042004404f811902c6001c12280ab01590046010801b01c2002400e8007013e21dc04c887b000e101c43b801101c2007426a81230712109442386410c8a21542c3858902962cfc5858b251786) (ReplayFast.packedGroup 6 0x262c005800101fe03d40df843303fa0224055802700a6008c016401f827600e400f4029827600e4110816d003f007c005401d82422b64009c1230f05002e0088029003a02f40058013011d002e014801d017a074412680010306004c08d8033041200ac0054033812603a4046401383a2079c009402b849a004c061806f066200ac0908bd502dd00ae07380e9008900a60028c0b003b088403f822102da0272009c103049a00440008013017a00140f7819312ea0c445d18329022600ac01e8197006600740738028807b09340c780e28057019c03d80af0056112c034401d849a039c02c801d008d00ce02480ad00ce0614019403981fa03ec09d80910022025c01e80050181006e01380b50656033200bc33d024100561438872802704bc03f400f93ce078c10a4005800a004c01e8095002a003c0b64015800a004c04a803d0176004c07d8221013a01fa009c23f0009003e11080ba800b003c110801308c2064c0028015024a134c1a483c706d2104c41d81950679004e007800501ae023c110812b030611741b4815f0232104c099801509a2006c04f805b097a04740f781b9022a073a007c00502da02f4047818306d201fc1f584130026003c0e0801f007d004e03f8bbd02d200fa007c07f02da034408d808f017a03841a983130652003c05481a300020294225846508de166c2b98c59020a03d40a4803e801f01fc05e800f00fa0272007c07f011e067406b80d1017a003c0098141002e007c0d9803e803f03fc01c4017899608bc086854e802710e403f801303960392007cc3103f900161b0800f000a02c400b816d01fa059403b40178442001600b819308c208440ca8015032600f4269801f1076044c0bf818f000a093200bc0170752003c00b849b08ba005425e400f807a022c1de839d072e0324020800f033a025c00b80bd047a2f1c03a833c801f003c04540c9872e081441d400f81fa003a045c35f06c20ffc04581a7032600f40648ae901a504ae11080168023004419f8120810302040904129868e2f54090412785462192090c26110e1040e110807e811703f404540d981b203e41b7810280230044113411b8022073208cc0110419042600881d28083004402041058022088a081c011041d03e600881ba81d7004407540f18022040a072c01103ad0276008809c81c7004412540d18022034206fc011052d0366008819e81af00441e240d380221652064c01112b5030e00889ea816b004452940af80222af2056c011139502ae0088a5a814b0044544409380222792047c0110149023600889a8811700444a2408580220ae203dc011152901be00889e880cf00444e24059802227fa029c0111449012600889b0808f004450140458022275201dc011057500d600882b2806700444c7402d802227da015c011157100a60088a06804f004452a40258022284200cc0111489003e0088942801700444e589c5131211f400c4001802200045604003852a2bca000c001004e003c00181e70179000e0088a99002200ac01289c9157600a455f8331005a2814047800b0856000c0e3402d80222aec01289c9157e0cc4015802d07b227b2016c011001e009c015802513922afc08c8ab70086030a015c011004a27240078abb004e03a407389ed140a00ec0614025801e009c0008032801f004455d8029004e00044be897f008e27b4007802501d2272452c815b005607b401a817b1542259c5568ab1090a02340a781f306ca14ec54c84f3037900960088027004a2724014800103da1afa012c011004a2a64008802702b600b455040258052009c00081e70d7d003e008804713da2aec014802700022814045836f01ca009454c800f139201145b8815b1541003e0cc803503d2003a023c161004d00ce0f680bc805b0044014802702c208a404689ec8053004401381d1005a00dc4f68033140a00a40728aba805b004401381d10066281402389c9005a27b2023c001008d00ce00880330335011e05e8160806f01bc0b0403380220744013800112fa25fc0198011036e2afa019c5a302420712015c01108ca2afa013c011150e2ab401381e1157d009e0088abf0022009c01b89c9155a00cc543845108ca0c540088a87035206b401581a513d900ce008804b024e02b40198109015604ac052403780222a1c01b801115762afc2288272806f004455d803713da03a40144037808e009c04d8036808f004401380a5012600de00081b0804f004455d8011006e2814013815915422b8429f855303ee2afa01bc011006e27240138a0500de07440f58abb1532023c23d8485008d00de0088027140a2a1c000803718160044502800115762db4073836f0dce001c3584037802205645508ae10a76149406c8abe804f00445438027014900b6071802980020932013c011033a28144f6808b00022aec072836f004e272455f802d156e00dc55681e100162a640f5800f801e1b02013c011140a2aec4f68abf08a211940f1833102d5009602480c88017012414c40018022000406f89c900162adc55d832d067e009407883e113d9009600880290442009c56081cb0016037c19f89c9156e2aec1968a0506420092023c1771541009e00880df1392002c55b8abb065a00a40298a0500b20cfc560837d004b0dbc440400b8022037c4e48029044200040708025157e)) (q (ReplayFast.packedGroup 5 0x49a011c21700d500260048366803f029c07781df0189006659a8126801b0034053400f8136012c0374009801204bc29c4009801225d4089802d0012052c03f800f00320002007c97505220a1406a802280130004004806902b6052c007801f04a200d200fc0c9034e02fc16f82e3027e153c12984d2801306640048029005600cc0a8810b003e028c57d402b88c2010c01c402988c2010c01c8043001205841b4834b0332005c015803080131184021814b07de104c01f815b001211842458199021e00a40798275032100260ad83ef06c2104c0008461008600fc1f883ed034e03240cc803d091600ec08780a1079a04c4004403b8916043c1bb83cd02660ada00fc10b0089003e0ad800f04a203aa007c15b003e042c007807d034e03240b3804500d6058c128803a808b11840218199047a04d40a980090073044c01f401f803e003c03e816102b6010c2308039007e104c5b78075009100e62458199047e00ec119802901e5007e007807d0296010c038804d009605840ad823f010a00ec11780691759003e00f805900fa052c0d3804308c206640ad800f047e00ec028805b045e00e4209803f005601940648056807308fc01d822f046606640218051034e118406480c7064a015c032805a803f016411f807d0086066401c815b010a03c41188045003d00e6023815b03e1003e007807d00b2020c0218461033200e410c805181e230840314039834e03240218461033200e40268051007e104c09e83fe8107016411f407d82c20902003c007028901ee003877880f3001c3d5407780d6009a03ac38700ed01260348026805b001c3be401980d20062004c02d001100c6085823c801300cc11e4007800e21e4018800910ed00c60038879079e085c5ed87c6803b00740188077008201441be4037871208e2005c049030e01d402e8069001600dc0d2808101f22db406c8077871e0262014c029002d01d60ba800a80e70e3c11c403581be00d40934045808a08f2020c0e1008101c6070808280df038406d406b81c2062a034c0e1031d017607080bc80b7040412640398072093202cc0b70499012607e824c808f033c126404581960932007c0f504990006000824c801b017400740098012003201bc1ed006d01061948086807f0ca4189403d866a048201cc071024100ce0398120805b01e4090402b863e0482014c31d0241008e39b80070ded0036003820b01ee001c321811702ae21f426a83990e4a008c439800d028e0482011c1370996055c1cb8bdb179e0eb41ea850f179604845cf8012803f0b9411782e2800304ec01c80290002004407f806a800304ec11080e1003e) (ReplayFast.packedGroup 4 0x2d0472000c00281170002005402f829c800b01ec001811700020a742028015189e162459281a11605000e0038005025e000403f80770092002c0308067177a010422f8133000a000c004808f047e0004007815102f9002e000800700ee00140248133083e000c097807f0012023c11f8129001a005c007800b02f900360028003025e00241b383c7077a00f413880208017054400b40078002001c5b682390712004a003c001000e01cc0944007800a000c004808f0136000403a800f00de015400b4003800a0584000812f00fe000c034800701da003411582c90b45001e0028001000601a40978161000e12e400f807e800f0014000800300d2009c097807f02c2002c006400380060014097807f02c2001c491809c800f0014097807f02c20422001c005025e058405980b9026e132c1b684a30022107c001800702f6037408f839d020d001e20f807f022e00040148023000e25340848405009e0aa403c400386da04dc002812f016602e40a9801900da000c12d8110802304dc002812f0002310c03b801102a605e40054011800a04bc03f816118860532005c03700390016000805d000a002c00881ed03d600041a9806900a602d4012801b005e0332005c001000a0174008808106ce0014005801a800f0a54003402996f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17033 : (runProg 6 (evenMask 217) (s17033,get4 s17033 0) p17033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h74 h78 h87 h88 h92 h96 h108 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have good : Claims4 f s17033 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5275 u96 96) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R Z7098 u30 30),Z1095,Z1095⟩,(R u45 Z2330 45),(R Z4144 u78 78)⟩,⟨⟨Z187,(R (R Z5552 u23 23) u87 87),Z187,Z187⟩,⟨Z1414,(R (R Z7448 u92 92) u116 116),Z1414,Z1414⟩,(R u49 Z2688 49),(R Z4548 u126 126)⟩,⟨⟨(R Z401 u104 104),(R (R (R Z5868 u112 112) u126 126) u127 127),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1754,Z3373,(R (R Z4923 u23 23) u87 87)⟩,⟨⟨Z774,(R Z6616 u118 118),Z774,Z774⟩,Z2051,Z3735,(R (R (R Z5107 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5358 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u120 (R u88 Z1246 88) 120),(R Z7309 u16 16),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,(R Z2457 u16 16),Z4220⟩,⟨⟨Z244,(R Z5593 u112 112),Z244,Z244⟩,⟨Z1494,(R (R Z7601 u30 30) u118 118),Z1494,Z1494⟩,Z2942,Z4734⟩,⟨⟨Z512,Z6070,Z512,Z512⟩,(R u107 Z1827 107),Z3467,(R (R Z4967 u23 23) u87 87)⟩,⟨⟨Z883,(R (R Z6774 u16 16) u116 116),Z883,Z883⟩,(R Z2177 u10 10),Z3813,(R (R (R Z5155 u78 78) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5476 u112 112),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1307,(R (R Z7344 u16 16) u30 30),Z1307,Z1307⟩,(R u113 Z2516 113),(R (R (R Z4381 u23 23) u87 87) u96 96)⟩,⟨⟨(R Z298 u78 78),(R (R Z5667 u96 96) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z7791 u30 30) u118 118) u119 119),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,(R u43 Z3011 43),Z4792⟩,⟨⟨(R u107 Z558 107),(R (R Z6257 u16 16) u30 30),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u45 Z1892 45),Z3553,(R Z5007 u112 112)⟩,⟨⟨Z960,(R (R Z6843 u92 92) u116 116),Z960,Z960⟩,(R u107 Z2235 107),Z3876,(R (R Z5222 u23 23) u87 87)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5530 u23 23) u87 87) u126 126),Z160,Z160⟩,⟨Z1360,(R (R Z7377 u16 16) u104 104),Z1360,Z1360⟩,(R u113 Z2558 113),(R Z4462 u126 126)⟩,⟨⟨Z353,(R Z5755 u96 96),Z353,Z353⟩,(R (R Z1621 u96 96) u127 127),(R u109 Z3151 109),(R Z4857 u126 126)⟩,⟨⟨(R u109 Z659 109),Z6406,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1987,Z3632,(R Z5067 u78 78)⟩,⟨⟨Z1004,(R Z6925 u16 16),Z1004,Z1004⟩,(R u45 Z2307 45),(R Z4046 u127 127),Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5302 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z7293 u16 16),Z1114,Z1114⟩,(R u45 Z2335 45),(R Z4156 u78 78)⟩,⟨⟨Z194,(R (R (R Z5565 u23 23) u87 87) u127 127),Z194,Z194⟩,⟨Z1421,(R (R Z7458 u30 30) u119 119),Z1421,Z1421⟩,(R u113 Z2726 113),Z4592⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z5992 u92 92),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1771,Z3432,Z4928⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z6722 u30 30),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,Z2058,Z3759,(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5381 u96 96) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1276,(R (R Z7315 u16 16) u116 116),Z1276,Z1276⟩,(R u49 Z2490 49),(R Z4252 u127 127)⟩,⟨⟨Z262,(R Z5609 u96 96),Z262,Z262⟩,⟨Z1498,(R Z7703 u30 30),Z1498,Z1498⟩,Z2956,(R Z4750 u127 127)⟩,⟨⟨(R u43 Z522 43),(R Z6084 u116 116),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1837,Z3495,(R (R (R Z4974 u23 23) u87 87) u112 112)⟩,⟨⟨Z905,(R Z6784 u30 30),Z905,Z905⟩,(R u74 Z2201 74),Z3825,(R (R Z5173 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5513 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1322,(R (R (R Z7356 u16 16) u92 92) u104 104),Z1322,Z1322⟩,Z2522,(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R Z323 u23 23),(R Z5693 u112 112),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1575,(R u124 (R u107 Z3033 107) 124),(R (R Z4814 u23 23) u87 87)⟩,⟨⟨(R Z590 u16 16),(R (R Z6270 u16 16) u104 104),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u109 Z1924 109),Z3581,(R Z5028 u127 127)⟩,⟨⟨(R Z984 u87 87),(R (R Z6852 u30 30) u118 118),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u107 Z2239 107),Z3881,(R (R Z5226 u23 23) u87 87)⟩⟩,⟨⟨⟨Z165,(R (R Z5536 u23 23) u87 87),Z165,Z165⟩,⟨Z1366,(R (R (R Z7383 u16 16) u104 104) u116 116),Z1366,Z1366⟩,(R u49 Z2588 49),Z4472⟩,⟨⟨Z366,(R (R Z5769 u96 96) u112 112),Z366,Z366⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z3232 u64 64),(R (R Z4866 u96 96) u126 126)⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),Z6420,(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,(R (R Z1993 u104 104) u118 118),Z3654,(R Z5077 u78 78)⟩,⟨⟨Z1018,(R (R Z7003 u30 30) u104 104),Z1018,Z1018⟩,(R u109 Z2313 109),(R (R Z4067 u23 23) u87 87),Z5252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5313 u23 23) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R (R Z7298 u16 16) u30 30),Z1127,Z1127⟩,(R u45 Z2339 45),(R (R Z4188 u78 78) u127 127)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5572 u23 23) u87 87) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1430,(R (R Z7526 u92 92) u116 116),Z1430,Z1430⟩,Z2801,(R Z4620 u127 127)⟩,⟨⟨(R u74 Z500 74),(R Z6040 u16 16),(R u74 Z500 74),(R u74 Z500 74)⟩,Z1780,Z3452,(R Z4935 u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6742 u104 104),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2072 u56 56),Z3764,(R (R Z5133 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5411 u112 112) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1286,(R (R Z7322 u16 16) u92 92),Z1286,Z1286⟩,(R u113 Z2506 113),(R (R Z4370 u23 23) u87 87)⟩,⟨⟨Z277,(R Z5642 u127 127),Z277,Z277⟩,⟨Z1503,(R (R Z7772 u30 30) u118 118),Z1503,Z1503⟩,(R Z2970 u60 60),(R Z4761 u78 78)⟩,⟨⟨(R u107 Z542 107),(R Z6136 u30 30),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1856,Z3501,(R Z4989 u126 126)⟩,⟨⟨Z920,(R Z6797 u30 30),Z920,Z920⟩,(R u43 Z2213 43),Z3843,(R (R (R Z5186 u78 78) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5520 u23 23) u87 87) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u74 Z1341 74),(R (R Z7362 u16 16) u30 30),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u49 Z2526 49),(R (R (R Z4413 u23 23) u87 87) u126 126)⟩,⟨⟨Z333,(R (R Z5707 u126 126) u127 127),Z333,Z333⟩,Z1582,(R u128 (R u124 Z3079 124) 128),(R (R (R Z4821 u23 23) u87 87) u112 112)⟩,⟨⟨(R u74 Z602 74),(R (R Z6280 u16 16) u118 118),(R u74 Z602 74),(R u74 Z602 74)⟩,(R u109 Z1936 109),Z3595,(R Z5042 u112 112)⟩,⟨⟨Z989,(R (R Z6870 u104 104) u118 118),Z989,Z989⟩,(R u43 Z2244 43),Z3926,(R (R (R Z5234 u23 23) u87 87) u127 127)⟩⟩,⟨⟨⟨Z174,(R (R (R Z5542 u23 23) u87 87) u96 96),Z174,Z174⟩,⟨Z1385,(R (R Z7393 u16 16) u118 118),Z1385,Z1385⟩,(R (R Z2650 u56 56) u60 60),(R Z4494 u112 112)⟩,⟨⟨(R u88 Z382 88),(R (R Z5810 u112 112) u127 127),(R u88 Z382 88),(R u88 Z382 88)⟩,Z1678,Z3318,(R (R Z4897 u112 112) u127 127)⟩,⟨⟨(R (R Z696 u10 10) u30 30),Z6442,(R (R Z696 u10 10) u30 30),(R (R Z696 u10 10) u30 30)⟩,Z2018,Z3690,(R Z5093 u78 78)⟩,⟨⟨(R Z1064 u23 23),(R Z7054 u16 16),(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R u109 Z2317 109),(R Z4104 u112 112),(R Z5263 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5339 u23 23) u87 87) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1138,(R (R Z7302 u16 16) u116 116),Z1138,Z1138⟩,(R u45 (R u43 Z2394 43) 45),Z4206⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5580 u23 23) u87 87) u112 112) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1489 u30 30),(R (R Z7535 u30 30) u118 118),(R Z1489 u30 30),(R Z1489 u30 30)⟩,Z2916,(R (R Z4704 u112 112) u126 126)⟩,⟨⟨(R (R u74 Z507 74) u78 78),Z6052,(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,(R u43 Z1789 43),Z3460,Z4953⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6769 u16 16) u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 (R u107 Z2139 107) 109),Z3794,(R (R Z5148 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z5430 u23 23) u87 87) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1302,(R (R Z7326 u16 16) u104 104),Z1302,Z1302⟩,(R u113 Z2511 113),(R (R Z4376 u23 23) u87 87)⟩,⟨⟨Z292,(R Z5658 u112 112),Z292,Z292⟩,⟨Z1516,(R (R (R Z7782 u30 30) u104 104) u116 116),Z1516,Z1516⟩,(R u124 Z2987 124),(R Z4779 u112 112)⟩,⟨⟨(R u107 Z551 107),(R Z6242 u16 16),(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R Z1885 u104 104) u108 108),Z3519,(R Z4997 u112 112)⟩,⟨⟨Z933,(R Z6812 u104 104),Z933,Z933⟩,(R u43 Z2224 43),Z3866,Z5196⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5524 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1351,(R (R (R Z7366 u16 16) u30 30) u118 118),Z1351,Z1351⟩,(R u49 Z2530 49),(R (R (R Z4420 u23 23) u87 87) u127 127)⟩,⟨⟨Z348,(R Z5742 u127 127),Z348,Z348⟩,Z1591,(R u45 Z3115 45),(R Z4837 u127 127)⟩,⟨⟨(R u45 Z627 45),(R Z6314 u30 30),(R u45 Z627 45),(R u45 Z627 45)⟩,Z1956,Z3616,(R (R Z5056 u126 126) u127 127)⟩,⟨⟨Z997,(R Z6918 u16 16),Z997,Z997⟩,(R u43 Z2251 43),Z4001,Z5241⟩⟩,⟨⟨⟨Z182,(R (R (R (R Z5546 u23 23) u87 87) u96 96) u112 112),Z182,Z182⟩,⟨(R Z1409 u92 92),(R Z7406 u116 116),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R (R Z2654 u56 56) u60 60),(R Z4510 u127 127)⟩,⟨⟨Z390,(R (R Z5837 u126 126) u127 127),Z390,Z390⟩,(R u113 (R u65 Z1723 65) 113),Z3351,(R (R Z4911 u78 78) u96 96)⟩,⟨⟨(R Z749 u16 16),(R (R Z6580 u30 30) u104 104),(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z2044 u104 104),Z3710,(R (R (R Z5103 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z1089 u87 87),(R Z7061 u16 16),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u109 Z2325 109),(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z5269 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5284 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1101,(R (R Z7140 u30 30) u116 116),Z1101,Z1101⟩,(R u45 Z2331 45),(R Z4148 u78 78)⟩,⟨⟨Z188,(R (R Z5553 u23 23) u87 87),Z188,Z188⟩,⟨Z1416,(R (R Z7455 u30 30) u104 104),Z1416,Z1416⟩,(R u49 Z2693 49),(R Z4556 u96 96)⟩,⟨⟨Z406,Z5956,Z406,Z406⟩,Z1755,Z3388,Z4924⟩,⟨⟨Z775,(R Z6620 u119 119),Z775,Z775⟩,Z2053,Z3741,(R (R (R Z5108 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z35,(R Z5362 u127 127),Z35,Z35⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R Z7310 u16 16) u92 92),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,(R (R Z2458 u16 16) u64 64),Z4232⟩,⟨⟨Z247,(R Z5597 u127 127),Z247,Z247⟩,⟨Z1495,(R (R Z7602 u30 30) u119 119),Z1495,Z1495⟩,Z2946,Z4739⟩,⟨⟨(R u43 Z516 43),Z6072,(R u43 Z516 43),(R u43 Z516 43)⟩,(R u107 Z1828 107),Z3488,(R (R Z4968 u23 23) u87 87)⟩,⟨⟨Z894,(R (R Z6775 u16 16) u118 118),Z894,Z894⟩,(R Z2178 u10 10),Z3817,(R (R (R Z5156 u78 78) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5509 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1309,(R (R Z7348 u16 16) u116 116),Z1309,Z1309⟩,(R u113 Z2517 113),(R (R (R Z4382 u23 23) u87 87) u96 96)⟩,⟨⟨(R Z299 u78 78),(R Z5679 u127 127),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R Z7792 u30 30) u118 118),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,(R u43 Z3016 43),(R Z4798 u127 127)⟩,⟨⟨Z565,(R (R Z6258 u16 16) u30 30),Z565,Z565⟩,(R u45 Z1904 45),Z3557,(R Z5010 u126 126)⟩,⟨⟨Z971,(R Z6849 u30 30),Z971,Z971⟩,(R u107 Z2236 107),Z3878,(R (R Z5223 u23 23) u87 87)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5531 u23 23) u87 87) u127 127),Z161,Z161⟩,⟨Z1361,(R (R Z7378 u16 16) u116 116),Z1361,Z1361⟩,Z2575,(R Z4463 u126 126)⟩,⟨⟨Z354,(R Z5761 u96 96),Z354,Z354⟩,(R (R (R Z1622 u87 87) u96 96) u127 127),Z3163,(R Z4858 u127 127)⟩,⟨⟨(R u109 Z660 109),(R Z6410 u92 92),(R u109 Z660 109),(R u109 Z660 109)⟩,(R (R Z1990 u104 104) u118 118),Z3633,(R (R Z5068 u78 78) u112 112)⟩,⟨⟨Z1005,(R (R Z6927 u16 16) u116 116),Z1005,Z1005⟩,(R u45 Z2310 45),(R Z4048 u127 127),Z5249⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5305 u112 112) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1122 88),(R Z7294 u16 16),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u45 Z2336 45),(R Z4168 u78 78)⟩,⟨⟨(R u1 Z195 1),(R (R Z5566 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1424,(R Z7459 u30 30),Z1424,Z1424⟩,(R (R Z2731 u118 118) u119 119),Z4596⟩,⟨⟨(R u74 Z488 74),(R Z5996 u30 30),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1774,Z3433,Z4929⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z6725 u104 104),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,Z2060,Z3760,(R (R (R (R Z5114 u23 23) u78 78) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5398 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1278,(R (R Z7316 u16 16) u118 118),Z1278,Z1278⟩,(R u49 Z2491 49),Z4262⟩,⟨⟨Z263,(R (R Z5615 u96 96) u126 126),Z263,Z263⟩,⟨Z1499,(R (R (R Z7736 u30 30) u92 92) u116 116),Z1499,Z1499⟩,Z2963,(R (R (R Z4754 u23 23) u78 78) u87 87)⟩,⟨⟨(R u43 Z528 43),(R Z6088 u118 118),(R u43 Z528 43),(R u43 Z528 43)⟩,Z1849,Z3496,(R (R (R Z4977 u23 23) u87 87) u126 126)⟩,⟨⟨Z906,(R Z6787 u104 104),Z906,Z906⟩,(R Z2202 u108 108),Z3830,(R (R Z5178 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5515 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1330 u10 10) u30 30),(R (R (R Z7357 u16 16) u92 92) u116 116),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,(R u49 Z2523 49),(R (R Z4392 u23 23) u87 87)⟩,⟨⟨Z328,(R Z5697 u127 127),Z328,Z328⟩,Z1576,(R u124 (R u107 Z3035 107) 124),(R (R Z4815 u23 23) u87 87)⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z6272 u16 16) u104 104),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,(R u109 Z1925 109),Z3585,(R Z5034 u126 126)⟩,⟨⟨(R Z985 u87 87),(R (R Z6853 u30 30) u119 119),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u107 Z2240 107),Z3882,(R (R Z5229 u23 23) u87 87)⟩⟩,⟨⟨⟨Z166,(R (R (R Z5537 u23 23) u87 87) u112 112),Z166,Z166⟩,⟨Z1372,(R (R (R Z7384 u16 16) u104 104) u118 118),Z1372,Z1372⟩,(R u49 Z2591 49),(R Z4474 u96 96)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z5782 u96 96) u112 112) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z3234 u64 64),(R Z4875 u127 127)⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z6422,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,(R Z1994 u118 118),Z3680,(R (R Z5078 u78 78) u96 96)⟩,⟨⟨(R u88 Z1021 88),(R (R Z7004 u30 30) u116 116),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u109 Z2314 109),(R (R Z4068 u23 23) u87 87),(R Z5253 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5328 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1132 88),(R Z7299 u16 16),(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u109 Z2360 109),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5575 u23 23) u87 87) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1437 u60 60),(R Z7529 u92 92),(R Z1437 u60 60),(R Z1437 u60 60)⟩,Z2804,Z4624⟩,⟨⟨(R u74 Z501 74),Z6044,(R u74 Z501 74),(R u74 Z501 74)⟩,Z1781,Z3454,(R Z4936 u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6764 u16 16),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 (R u43 Z2103 43) 45),Z3765,(R (R Z5136 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z5421 u23 23) u87 87) u96 96),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1287,(R (R Z7323 u16 16) u30 30),Z1287,Z1287⟩,(R u113 Z2507 113),(R (R Z4373 u23 23) u87 87)⟩,⟨⟨Z283,(R (R Z5645 u112 112) u126 126),Z283,Z283⟩,⟨Z1513,(R (R Z7776 u30 30) u104 104),Z1513,Z1513⟩,(R u124 Z2975 124),(R (R Z4770 u23 23) u87 87)⟩,⟨⟨(R u107 Z545 107),Z6140,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1859,Z3505,(R Z4990 u127 127)⟩,⟨⟨Z930,(R Z6800 u104 104),Z930,Z930⟩,(R u43 Z2214 43),Z3847,(R (R (R Z5192 u78 78) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5521 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1342,(R (R Z7363 u16 16) u30 30),Z1342,Z1342⟩,(R u49 Z2527 49),(R (R (R Z4414 u23 23) u87 87) u126 126)⟩,⟨⟨Z335,(R Z5709 u96 96),Z335,Z335⟩,Z1584,(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124),(R (R (R Z4824 u23 23) u87 87) u126 126)⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z6284 u16 16) u119 119),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1943,Z3613,(R Z5046 u127 127)⟩,⟨⟨Z991,(R Z6872 u104 104),Z991,Z991⟩,(R u43 Z2246 43),(R Z3934 u96 96),Z5235⟩⟩,⟨⟨⟨Z176,(R (R (R Z5543 u23 23) u87 87) u96 96),Z176,Z176⟩,⟨Z1397,(R Z7401 u92 92),Z1397,Z1397⟩,(R Z2651 u56 56),(R Z4496 u112 112)⟩,⟨⟨Z384,(R Z5822 u127 127),Z384,Z384⟩,(R u49 (R u1 Z1688 1) 49),Z3322,(R (R Z4903 u126 126) u127 127)⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R (R Z6536 u30 30) u92 92),(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z697 u10 10) u16 16) u30 30)⟩,Z2021,Z3694,(R Z5094 u78 78)⟩,⟨⟨(R Z1065 u23 23),(R Z7055 u16 16),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u109 Z2319 109),(R Z4116 u126 126),(R Z5266 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5347 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1146 u118 118),(R (R Z7304 u16 16) u119 119),(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R u45 (R u43 Z2395 43) 45),Z4207⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5586 u23 23) u87 87) u126 126) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1490 u30 30),(R (R Z7552 u104 104) u116 116),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2924 113),(R (R Z4706 u112 112) u127 127)⟩,⟨⟨(R (R u74 Z508 74) u78 78),Z6060,(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,(R u107 Z1815 107),Z3462,(R Z4961 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6770 u16 16) u30 30),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 (R u107 Z2140 107) 109),Z3799,(R (R Z5149 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5435,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,(R (R Z7327 u16 16) u116 116),Z1304,Z1304⟩,(R u113 Z2512 113),(R (R Z4377 u23 23) u87 87)⟩,⟨⟨(R Z294 u78 78),(R Z5661 u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1517,(R (R (R Z7783 u30 30) u104 104) u118 118),Z1517,Z1517⟩,(R u124 Z2988 124),(R Z4782 u126 126)⟩,⟨⟨(R u107 Z554 107),(R Z6244 u16 16),(R u107 Z554 107),(R u107 Z554 107)⟩,(R (R Z1887 u108 108) u116 116),Z3521,(R Z5000 u126 126)⟩,⟨⟨Z934,(R Z6833 u104 104),Z934,Z934⟩,(R u43 Z2225 43),Z3868,(R Z5206 u126 126)⟩⟩,⟨⟨⟨Z139,(R (R Z5525 u23 23) u87 87),Z139,Z139⟩,⟨(R u74 Z1352 74),(R (R (R Z7367 u16 16) u30 30) u119 119),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u49 Z2532 49),Z4422⟩,⟨⟨(R Z349 u87 87),(R (R Z5745 u112 112) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1610,(R u45 Z3119 45),Z4838⟩,⟨⟨(R u45 Z628 45),(R Z6316 u30 30),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1959,Z3618,(R (R (R Z5059 u23 23) u78 78) u87 87)⟩,⟨⟨Z998,(R Z6919 u16 16),Z998,Z998⟩,(R u45 Z2299 45),Z4002,(R Z5242 u112 112)⟩⟩,⟨⟨⟨Z184,(R (R (R (R Z5549 u23 23) u87 87) u96 96) u126 126),Z184,Z184⟩,⟨(R Z1410 u92 92),(R Z7414 u30 30),(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2681,(R Z4512 u127 127)⟩,⟨⟨(R u88 Z391 88),(R (R Z5846 u112 112) u127 127),(R u88 Z391 88),(R u88 Z391 88)⟩,Z1731,Z3352,(R (R Z4919 u78 78) u126 126)⟩,⟨⟨Z758,(R (R Z6584 u30 30) u116 116),Z758,Z758⟩,(R (R Z2046 u104 104) u119 119),Z3713,(R (R (R Z5104 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z1090 u87 87),(R (R Z7064 u16 16) u118 118),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u109 Z2326 109),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z5270 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5298 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1102,(R (R Z7141 u30 30) u118 118),Z1102,Z1102⟩,(R u45 Z2332 45),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨Z189,(R (R (R Z5558 u23 23) u87 87) u127 127),Z189,Z189⟩,⟨Z1418,(R (R Z7456 u30 30) u116 116),Z1418,Z1418⟩,(R u49 Z2694 49),(R Z4568 u96 96)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5972,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1756,Z3390,Z4925⟩,⟨⟨Z776,(R (R Z6676 u116 116) u118 118),Z776,Z776⟩,Z2054,Z3756,(R (R (R Z5109 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5363 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,(R (R Z7311 u16 16) u30 30),Z1254,Z1254⟩,(R (R Z2459 u16 16) u64 64),(R Z4236 u112 112)⟩,⟨⟨Z258,(R Z5606 u126 126),Z258,Z258⟩,⟨Z1496,(R (R Z7688 u30 30) u92 92),Z1496,Z1496⟩,Z2952,(R Z4746 u112 112)⟩,⟨⟨(R u43 Z519 43),Z6076,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u107 Z1830 107),Z3491,(R (R (R Z4969 u23 23) u87 87) u96 96)⟩,⟨⟨Z895,Z6779,Z895,Z895⟩,(R Z2180 u10 10),Z3818,(R (R Z5164 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5510 u23 23) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1311,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1311,Z1311⟩,(R u113 Z2518 113),(R (R (R Z4383 u23 23) u87 87) u96 96)⟩,⟨⟨Z300,(R Z5686 u127 127),Z300,Z300⟩,Z1572,(R u43 Z3018 43),(R Z4812 u127 127)⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R Z6260 u16 16) u30 30),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,(R u45 Z1905 45),Z3566,(R Z5011 u127 127)⟩,⟨⟨Z982,(R (R Z6850 u30 30) u104 104),Z982,Z982⟩,(R u107 Z2237 107),Z3879,(R (R Z5224 u23 23) u87 87)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5532 u23 23) u87 87) u96 96),Z162,Z162⟩,⟨Z1362,(R (R Z7379 u16 16) u118 118),Z1362,Z1362⟩,(R u49 Z2576 49),(R Z4468 u127 127)⟩,⟨⟨Z357,(R (R Z5766 u96 96) u126 126),Z357,Z357⟩,(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R Z3181 u30 30) u64 64),(R Z4859 u96 96)⟩,⟨⟨(R u109 Z663 109),(R Z6414 u30 30),(R u109 Z663 109),(R u109 Z663 109)⟩,(R Z1991 u104 104),Z3639,(R (R Z5071 u78 78) u126 126)⟩,⟨⟨Z1009,(R Z6937 u30 30),Z1009,Z1009⟩,(R u45 Z2311 45),(R Z4052 u78 78),Z5250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5306 u112 112) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1123 88),(R Z7296 u16 16),(R u88 Z1123 88),(R u88 Z1123 88)⟩,(R u45 Z2337 45),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5570 u23 23) u87 87) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1425,(R (R Z7474 u104 104) u116 116),Z1425,Z1425⟩,Z2754,(R Z4616 u126 126)⟩,⟨⟨(R u74 Z489 74),(R Z6012 u116 116),(R u74 Z489 74),(R u74 Z489 74)⟩,Z1775,Z3434,Z4931⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z6732 u16 16),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,Z2064,Z3762,(R (R Z5128 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5402 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1279,(R Z7318 u16 16),Z1279,Z1279⟩,(R u49 Z2496 49),Z4266⟩,⟨⟨Z267,(R Z5631 u127 127),Z267,Z267⟩,⟨Z1500,(R (R (R Z7737 u30 30) u92 92) u118 118),Z1500,Z1500⟩,Z2965,(R (R Z4758 u78 78) u96 96)⟩,⟨⟨(R u43 Z531 43),(R Z6092 u119 119),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1850,Z3498,(R (R (R Z4978 u23 23) u87 87) u127 127)⟩,⟨⟨Z907,(R Z6788 u116 116),Z907,Z907⟩,(R u43 Z2210 43),Z3837,(R (R Z5182 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5516 u23 23) u87 87) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1332 u10 10) u30 30),(R (R (R Z7358 u16 16) u92 92) u118 118),(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,(R u49 Z2524 49),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z330,(R (R Z5700 u112 112) u126 126),Z330,Z330⟩,Z1578,(R u107 Z3041 107),(R (R (R Z4816 u23 23) u87 87) u96 96)⟩,⟨⟨(R u74 Z593 74),(R (R Z6276 u16 16) u116 116),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u109 Z1930 109),Z3589,(R Z5035 u127 127)⟩,⟨⟨Z986,(R Z6863 u104 104),Z986,Z986⟩,(R (R u107 Z2241 107) u108 108),Z3885,(R (R (R Z5230 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨Z167,(R (R (R Z5540 u23 23) u87 87) u126 126),Z167,Z167⟩,⟨Z1377,(R (R (R Z7388 u16 16) u116 116) u118 118),Z1377,Z1377⟩,(R u113 Z2617 113),Z4480⟩,⟨⟨Z380,(R (R (R Z5788 u96 96) u126 126) u127 127),Z380,Z380⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z3235 u64 64),(R Z4882 u127 127)⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R Z6430 u116 116),(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,(R (R Z1995 u104 104) u118 118),Z3682,(R Z5081 u78 78)⟩,⟨⟨(R u88 Z1027 88),(R (R Z7005 u30 30) u118 118),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u109 Z2315 109),Z4076,(R Z5256 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5330 u23 23) u87 87) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1133 88),(R Z7300 u16 16),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u45 (R u43 Z2383 43) 45),Z4204⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5576 u23 23) u87 87) u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1466,(R (R Z7533 u30 30) u104 104),Z1466,Z1466⟩,(R (R Z2810 u23 23) u56 56),(R Z4690 u127 127)⟩,⟨⟨(R u74 Z505 74),Z6048,(R u74 Z505 74),(R u74 Z505 74)⟩,Z1782,Z3456,(R Z4950 u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6765 u16 16),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u45 (R u43 Z2114 43) 45),Z3773,(R (R Z5137 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5422 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1292,(R Z7324 u16 16),Z1292,Z1292⟩,(R u113 Z2508 113),(R (R Z4374 u23 23) u87 87)⟩,⟨⟨Z286,(R (R Z5646 u112 112) u127 127),Z286,Z286⟩,⟨Z1514,(R (R Z7777 u30 30) u116 116),Z1514,Z1514⟩,(R u124 Z2976 124),Z4771⟩,⟨⟨(R u107 Z547 107),(R Z6234 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1867,Z3506,Z4991⟩,⟨⟨Z931,(R Z6801 u116 116),Z931,Z931⟩,(R u43 Z2221 43),Z3854,(R (R Z5194 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5522 u23 23) u87 87) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u74 Z1343 74),(R (R (R Z7364 u16 16) u30 30) u104 104),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u49 Z2528 49),(R (R (R Z4416 u23 23) u87 87) u126 126)⟩,⟨⟨Z341,(R Z5711 u96 96),Z341,Z341⟩,Z1585,(R u45 Z3108 45),(R (R (R Z4825 u23 23) u87 87) u127 127)⟩,⟨⟨Z618,Z6298,Z618,Z618⟩,Z1953,Z3614,(R (R Z5049 u112 112) u126 126)⟩,⟨⟨Z992,(R Z6892 u30 30),Z992,Z992⟩,(R u43 Z2247 43),Z3984,Z5238⟩⟩,⟨⟨⟨Z177,(R (R (R Z5544 u23 23) u87 87) u96 96),Z177,Z177⟩,⟨(R Z1407 u92 92),(R Z7402 u30 30),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R Z2652 u60 60),(R Z4506 u126 126)⟩,⟨⟨(R u88 Z385 88),(R (R Z5830 u112 112) u126 126),(R u88 Z385 88),(R u88 Z385 88)⟩,(R u113 (R u65 Z1714 65) 113),Z3325,(R Z4906 u78 78)⟩,⟨⟨(R Z747 u16 16),(R (R Z6552 u92 92) u116 116),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2035,Z3707,(R (R Z5097 u78 78) u112 112)⟩,⟨⟨(R Z1068 u23 23),(R (R Z7058 u16 16) u92 92),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u109 Z2320 109),(R Z4120 u127 127),(R Z5267 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z7305 u16 16),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,(R u109 (R u107 Z2419 107) 109),Z4208⟩,⟨⟨(R u65 Z233 65),Z5589,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1492,(R (R Z7599 u30 30) u104 104),Z1492,Z1492⟩,(R u113 Z2928 113),(R (R Z4708 u112 112) u127 127)⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R Z6064 u92 92),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,(R u107 Z1818 107),Z3464,(R Z4965 u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6772 u16 16),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 (R u107 Z2141 107) 109),Z3800,(R (R Z5151 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5463 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1305,(R (R Z7328 u16 16) u118 118),Z1305,Z1305⟩,(R u113 Z2513 113),(R (R Z4379 u23 23) u87 87)⟩,⟨⟨Z296,(R Z5662 u127 127),Z296,Z296⟩,⟨Z1550,(R (R (R Z7784 u30 30) u104 104) u119 119),Z1550,Z1550⟩,(R Z2997 u126 126),(R Z4783 u127 127)⟩,⟨⟨(R u107 Z556 107),(R Z6252 u16 16),(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R (R Z1888 u104 104) u108 108) u116 116),Z3524,(R Z5001 u127 127)⟩,⟨⟨(R Z958 u23 23),(R (R Z6839 u30 30) u92 92),(R Z958 u23 23),(R Z958 u23 23)⟩,(R u107 Z2232 107),Z3874,(R Z5207 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5526 u23 23) u87 87),Z141,Z141⟩,⟨(R u74 Z1353 74),(R (R Z7368 u16 16) u30 30),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u113 Z2556 113),(R Z4430 u96 96)⟩,⟨⟨(R Z350 u87 87),(R (R Z5746 u112 112) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,(R (R Z1619 u87 87) u96 96),(R u45 Z3121 45),(R Z4844 u112 112)⟩,⟨⟨(R u45 Z634 45),Z6320,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1962,Z3619,(R Z5062 u78 78)⟩,⟨⟨Z999,(R (R Z6922 u16 16) u92 92),Z999,Z999⟩,(R u45 Z2300 45),Z4003,(R Z5245 u126 126)⟩⟩,⟨⟨⟨Z185,(R (R (R (R Z5550 u23 23) u87 87) u96 96) u127 127),Z185,Z185⟩,⟨(R Z1411 u92 92),(R Z7435 u30 30),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2682 49),Z4524⟩,⟨⟨(R u88 Z393 88),(R (R Z5855 u112 112) u126 126),(R u88 Z393 88),(R u88 Z393 88)⟩,Z1745,Z3357,(R (R Z4920 u78 78) u127 127)⟩,⟨⟨Z772,(R (R Z6586 u30 30) u118 118),Z772,Z772⟩,(R (R Z2047 u104 104) u119 119),Z3716,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96)⟩,⟨⟨(R Z1091 u87 87),(R Z7073 u30 30),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u109 Z2327 109),(R Z4140 u78 78),(R Z5271 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5301 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1105,(R (R Z7142 u30 30) u119 119),Z1105,Z1105⟩,(R u45 Z2333 45),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨Z190,(R (R Z5559 u23 23) u87 87),Z190,Z190⟩,⟨Z1419,(R (R Z7457 u30 30) u118 118),Z1419,Z1419⟩,(R u113 Z2725 113),(R (R Z4586 u96 96) u127 127)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5978,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1768,Z3399,Z4926⟩,⟨⟨Z808,(R Z6715 u16 16),Z808,Z808⟩,Z2056,Z3758,(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5377 u96 96) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1255,(R Z7313 u16 16),Z1255,Z1255⟩,(R (R Z2460 u16 16) u64 64),(R Z4248 u126 126)⟩,⟨⟨Z261,(R Z5607 u127 127),Z261,Z261⟩,⟨Z1497,(R (R Z7701 u30 30) u118 118),Z1497,Z1497⟩,Z2953,(R Z4749 u126 126)⟩,⟨⟨(R u43 Z521 43),(R Z6080 u104 104),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1833,Z3493,(R (R Z4973 u23 23) u87 87)⟩,⟨⟨Z904,(R Z6783 u92 92),Z904,Z904⟩,(R u74 Z2200 74),Z3823,(R (R Z5171 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5511 u23 23) u87 87) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1316,(R (R Z7354 u16 16) u92 92),Z1316,Z1316⟩,(R u113 Z2521 113),(R (R (R Z4384 u23 23) u87 87) u96 96)⟩,⟨⟨Z309,(R Z5692 u127 127),Z309,Z309⟩,Z1573,(R u124 (R u107 Z3028 107) 124),(R (R Z4813 u23 23) u87 87)⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R Z6268 u16 16),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,(R u109 Z1918 109),Z3572,(R Z5027 u126 126)⟩,⟨⟨(R Z983 u87 87),(R (R Z6851 u30 30) u116 116),(R Z983 u87 87),(R Z983 u87 87)⟩,(R u107 Z2238 107),Z3880,(R (R (R Z5225 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z5534 u23 23) u87 87),Z164,Z164⟩,⟨Z1365,(R Z7381 u16 16),Z1365,Z1365⟩,(R u49 Z2579 49),Z4470⟩,⟨⟨Z360,(R (R Z5767 u96 96) u127 127),Z360,Z360⟩,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z3182 u30 30) u64 64),(R Z4861 u96 96)⟩,⟨⟨(R u109 Z664 109),(R Z6416 u30 30),(R u109 Z664 109),(R u109 Z664 109)⟩,(R (R Z1992 u104 104) u118 118),Z3641,(R (R (R Z5074 u23 23) u78 78) u87 87)⟩,⟨⟨(R u88 Z1016 88),(R Z6962 u30 30),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u45 Z2312 45),Z4056,Z5251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5312 u126 126) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1124 88),(R (R Z7297 u16 16) u92 92),(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u45 Z2338 45),(R (R Z4184 u78 78) u126 126)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5571 u23 23) u87 87) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1427,(R (R Z7522 u30 30) u92 92),Z1427,Z1427⟩,(R Z2757 u56 56),(R Z4618 u127 127)⟩,⟨⟨(R u74 Z499 74),Z6032,(R u74 Z499 74),(R u74 Z499 74)⟩,Z1778,Z3451,(R Z4932 u112 112)⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z6739 u30 30),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,Z2067,Z3763,(R Z5132 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5410 u112 112) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1281,(R Z7321 u16 16),Z1281,Z1281⟩,(R u49 Z2505 49),Z4280⟩,⟨⟨Z269,(R Z5637 u127 127),Z269,Z269⟩,⟨Z1501,(R (R Z7739 u30 30) u92 92),Z1501,Z1501⟩,(R Z2968 u60 60),(R Z4759 u78 78)⟩,⟨⟨(R u43 Z532 43),(R Z6108 u16 16),(R u43 Z532 43),(R u43 Z532 43)⟩,Z1853,Z3500,(R Z4986 u112 112)⟩,⟨⟨Z908,(R Z6796 u92 92),Z908,Z908⟩,(R u43 Z2212 43),Z3842,(R (R (R Z5185 u78 78) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5519 u23 23) u87 87) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u74 Z1339 74),(R (R (R Z7359 u16 16) u92 92) u119 119),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u49 Z2525 49),(R (R (R Z4404 u23 23) u87 87) u112 112)⟩,⟨⟨Z331,(R (R Z5701 u112 112) u127 127),Z331,Z331⟩,Z1579,(R u107 Z3045 107),(R (R Z4820 u23 23) u87 87)⟩,⟨⟨Z596,(R (R Z6278 u16 16) u118 118),Z596,Z596⟩,(R u109 Z1931 109),Z3591,(R Z5041 u127 127)⟩,⟨⟨(R Z988 u87 87),(R (R Z6869 u104 104) u116 116),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u43 Z2243 43),Z3886,(R (R (R Z5233 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨Z172,(R (R (R Z5541 u23 23) u87 87) u127 127),Z172,Z172⟩,⟨Z1383,(R (R Z7390 u16 16) u116 116),Z1383,Z1383⟩,(R (R Z2649 u56 56) u60 60),Z4492⟩,⟨⟨Z381,(R Z5801 u127 127),Z381,Z381⟩,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z3317,(R Z4888 u127 127)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z6434 u118 118),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z2006,Z3684,(R (R (R Z5088 u23 23) u78 78) u87 87)⟩,⟨⟨(R (R Z1039 u92 92) u116 116),(R Z7053 u16 16),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,(R u109 Z2316 109),Z4088,(R Z5257 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5338 u23 23) u87 87) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1135 88),(R (R Z7301 u16 16) u104 104),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u45 (R u43 Z2393 43) 45),Z4205⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5579 u23 23) u87 87) u112 112) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1477,(R (R Z7534 u30 30) u116 116),Z1477,Z1477⟩,(R u49 Z2902 49),(R Z4692 u127 127)⟩,⟨⟨(R (R u74 Z506 74) u78 78),Z6050,(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,Z1784,Z3458,(R Z4951 u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6766 u16 16),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 (R u107 Z2129 107) 109),Z3793,(R Z5142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5429 u23 23) u87 87) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1293,(R Z7325 u16 16),Z1293,Z1293⟩,(R u113 Z2509 113),(R (R Z4375 u23 23) u87 87)⟩,⟨⟨Z289,(R (R Z5652 u126 126) u127 127),Z289,Z289⟩,⟨Z1515,(R (R Z7778 u30 30) u118 118),Z1515,Z1515⟩,(R u124 Z2986 124),Z4772⟩,⟨⟨(R u107 Z548 107),(R Z6236 u16 16),(R u107 Z548 107),(R u107 Z548 107)⟩,(R (R (R Z1884 u104 104) u108 108) u116 116),Z3517,(R Z4992 u96 96)⟩,⟨⟨Z932,(R Z6809 u30 30),Z932,Z932⟩,(R u43 Z2223 43),Z3861,Z5195⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5523 u23 23) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u74 Z1350 74),(R (R (R Z7365 u16 16) u30 30) u116 116),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u49 Z2529 49),(R (R (R Z4418 u23 23) u87 87) u127 127)⟩,⟨⟨Z344,(R Z5731 u127 127),Z344,Z344⟩,Z1588,(R u45 Z3113 45),(R Z4836 u126 126)⟩,⟨⟨(R u45 Z622 45),(R Z6312 u92 92),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1955,Z3615,(R (R Z5050 u112 112) u127 127)⟩,⟨⟨Z993,(R Z6917 u16 16),Z993,Z993⟩,(R u43 Z2249 43),(R (R Z3996 u23 23) u87 87),Z5239⟩⟩,⟨⟨⟨Z178,(R (R (R Z5545 u23 23) u87 87) u96 96),Z178,Z178⟩,⟨(R Z1408 u92 92),(R Z7405 u104 104),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R (R Z2653 u56 56) u60 60),(R Z4508 u126 126)⟩,⟨⟨(R u88 Z387 88),(R (R Z5831 u112 112) u127 127),(R u88 Z387 88),(R u88 Z387 88)⟩,(R u113 (R u65 Z1720 65) 113),Z3328,(R Z4909 u78 78)⟩,⟨⟨(R Z748 u16 16),(R Z6572 u30 30),(R Z748 u16 16),(R Z748 u16 16)⟩,(R (R Z2043 u104 104) u119 119),Z3708,(R (R (R Z5102 u23 23) u78 78) u87 87)⟩,⟨⟨Z1077,(R (R Z7059 u16 16) u30 30),Z1077,Z1077⟩,(R u109 Z2321 109),(R Z4124 u78 78),(R Z5268 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5353 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R Z7307 u16 16),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,(R u109 (R u107 Z2421 107) 109),(R Z4216 u96 96)⟩,⟨⟨(R u65 Z239 65),Z5590,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1493,(R (R Z7600 u30 30) u116 116),Z1493,Z1493⟩,(R u113 Z2934 113),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R Z6068 u30 30),(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,(R u107 Z1819 107),Z3465,(R (R Z4966 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6773 u16 16) u104 104),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2155,Z3810,(R (R (R Z5152 u78 78) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5473,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1306,(R Z7330 u16 16),Z1306,Z1306⟩,(R u113 Z2515 113),(R (R Z4380 u23 23) u87 87)⟩,⟨⟨(R Z297 u78 78),(R Z5664 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z7787 u30 30) u116 116) u118 118),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,Z2999,(R (R Z4785 u23 23) u87 87)⟩,⟨⟨(R u107 Z557 107),(R (R Z6256 u16 16) u92 92),(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R (R Z1889 u104 104) u108 108) u116 116),Z3525,(R Z5002 u96 96)⟩,⟨⟨(R Z959 u23 23),(R (R Z6842 u92 92) u104 104),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u107 Z2233 107),Z3875,(R Z5217 u112 112)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5527 u23 23) u87 87) u112 112),Z159,Z159⟩,⟨(R Z1355 u92 92),(R (R Z7372 u16 16) u116 116),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2557 113),(R Z4461 u126 126)⟩,⟨⟨(R Z351 u87 87),(R (R Z5752 u126 126) u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,(R (R (R Z1620 u87 87) u96 96) u127 127),(R u109 Z3150 109),(R Z4848 u127 127)⟩,⟨⟨(R u109 Z657 109),(R Z6332 u116 116),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1976,Z3620,(R (R Z5063 u78 78) u96 96)⟩,⟨⟨Z1003,(R (R Z6923 u16 16) u30 30),Z1003,Z1003⟩,(R u45 Z2301 45),(R Z4012 u96 96),(R Z5246 u127 127)⟩⟩,⟨⟨⟨Z186,(R (R Z5551 u23 23) u87 87),Z186,Z186⟩,⟨Z1412,(R (R Z7444 u30 30) u92 92),Z1412,Z1412⟩,(R u49 Z2687 49),(R Z4546 u126 126)⟩,⟨⟨(R u88 Z396 88),(R (R Z5856 u112 112) u127 127),(R u88 Z396 88),(R u88 Z396 88)⟩,Z1746,Z3359,Z4921⟩,⟨⟨Z773,(R (R Z6588 u30 30) u118 118),Z773,Z773⟩,(R Z2048 u119 119),Z3733,(R (R (R Z5106 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z1094 u87 87),(R Z7086 u30 30),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u109 Z2328 109),(R Z4142 u78 78),(R (R Z5272 u96 96) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17033 ok17033)
