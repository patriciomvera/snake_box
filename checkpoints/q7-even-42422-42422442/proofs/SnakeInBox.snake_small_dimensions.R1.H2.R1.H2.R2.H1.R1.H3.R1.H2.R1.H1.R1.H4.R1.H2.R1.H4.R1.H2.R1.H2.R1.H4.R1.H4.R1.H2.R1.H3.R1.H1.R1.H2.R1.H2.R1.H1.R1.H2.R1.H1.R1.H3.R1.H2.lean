import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s36399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 17181425726) (lf 57349)) (node (lf 95119098552453) (lf 7379454313390888255504) (lf 1153049060707205182) (lf 95119098552453)) (node (lf 175926223028272) (lf 7600923344060025405484) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676901) (lf 1153025967338799112) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605864921497911300) (lf 3211631) (lf 9003074047650059616292) (lf 79791760605864921497911300)) (node (lf 1053936882281627786) (lf 711652309108768792) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311039013001) (lf 9371810780636921724982) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080994218402152620) (lf 9002803818478277361676) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 711647915559436422) (lf 89620801241118) (lf 936852087995236394) (lf 711647915559436422)) (node (lf 26941189365801) (lf 1080947481506611224) (lf 26941189365801) (lf 26941189365801)) (node (lf 101553901283135817486237712) (lf 9371954909019137376334) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818464106941382832) (lf 1044938477173276686) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282159239) (lf 1144021519950659638) (lf 1044936280565940274) (lf 12282159239)) (node (lf 105015777091735) (lf 9372026940224896368670) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056415) (lf 140753327874156) (lf 2056415) (lf 2056415)) (node (lf 1157564758318907584) (lf 130852890460196) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1335443) (lf 3293509) (lf 828753601907441700) (lf 1335443)) (node (lf 127005875298439) (lf 819734300642885648) (lf 1153052360450097232) (lf 127005875298439)) (node (lf 9445602264933595545776) (lf 8265069181109560524844) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15503777959) (lf 828743704692031500) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454313395251101828) (lf 3539321) (lf 8560090982201348735014) (lf 7379454313395251101828)) (node (lf 11068532859376786243596) (lf 7084324427007554584600) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928551710733) (lf 1080963974181027894) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735787) (lf 936852085981970444) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44533509398537) (lf 878296496611885096) (lf 9003083058147849257002) (lf 44533509398537)) (node (lf 62126769446953) (lf 7379472335485979164702) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564237461) (lf 122607895674892) (lf 14564237461) (lf 14564237461)) (node (lf 8121147495) (lf 96766955749396) (lf 8121147495) (lf 8121147495))) (node (node (lf 972861642219094152) (lf 1008916280780783688) (lf 114361827262544) (lf 972861642219094152)) (node (lf 106115288719529) (lf 1008898681950552104) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826975) (lf 96766150443016) (lf 1826975) (lf 1826975)) (node (lf 3326221) (lf 12349423658) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3539279) (lf 7674638258362913259556) (lf 11074084997)) (node (lf 57727649128457) (lf 7379562399781945344016) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 1144014369366392878) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 17181016076) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624500363) (lf 711647908310794256) (lf 1153025969352065062) (lf 13624500363)) (node (lf 130304007577741) (lf 1143997876691910680) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 927847084408291392) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856913457) (lf 1153051256375050252) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 792713258540826760) (lf 900814494413422636) (lf 882808892869345328) (lf 792713258540826760)) (node (lf 864788446778294416) (lf 7379517371482252951582) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 581655) (lf 13959323728) (lf 581655) (lf 581655)) (node (lf 139654823035114) (lf 6494019607249497178132) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 12684845205) (lf 123158389522528) (lf 1062977067757174888) (lf 12684845205)) (node (lf 12886450348) (lf 900812292504485928) (lf 12886450348) (lf 12886450348)) (node (lf 1892581) (lf 828753600028393480) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 129754184122416) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 140749837729828) (lf 11208302727)) (node (lf 101716705222793) (lf 1143993478645645328) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527523827993837576) (lf 8053686318) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040943787) (lf 6494019602851450667020) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988677) (lf 774708756306296856) (lf 9002803834970951778346) (lf 11610988677)) (node (lf 26941189316623) (lf 7600959361861928157208) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 8855446071655795523656) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363537) (lf 846766899428884494) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10268876933) (lf 109964249595950) (lf 8707800048277673082928) (lf 10268876933)) (node (lf 7852154901) (lf 8855337962174994251806) (lf 7852154901) (lf 7852154901)) (node (lf 6510288921) (lf 1044957720908464176) (lf 6510288921) (lf 6510288921)) (node (lf 141304358953151) (lf 1153025968144105492) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 999886538786652302) (lf 9371630615761105649680) (lf 1071964476071067716) (lf 999886538786652302)) (node (lf 8523341871) (lf 900814488306303020) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1153018270757289992) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 15839199340) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 129756331606096) (lf 1106053)) (node (lf 8412490009117514285188) (lf 756683910288834576) (lf 1153052359242137662) (lf 8412490009117514285188)) (node (lf 21475369008) (lf 9371810775139363586092) (lf 21475369008) (lf 21475369008)) (node (lf 9003074085041038983332) (lf 9003056017858387312648) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110510650499207) (lf 3408241) (lf 6567806593440074252326) (lf 110510650499207)) (node (lf 26941055131685) (lf 711652312061558808) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 900819989085880374) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131957302001836) (lf 8781451896792614846476) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 927828394321764486) (lf 900809546275553310) (lf 140750106214442) (lf 927828394321764486)) (node (lf 35737416622121) (lf 756691601904173086) (lf 35737416622121) (lf 35737416622121)) (node (lf 132506252353743) (lf 1080987063925211232) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846332147) (lf 8560145012202737745934) (lf 16846332147) (lf 16846332147))) (node (node (lf 1261056275853262868) (lf 107215269232704) (lf 855787295239290930) (lf 1261056275853262868)) (node (lf 105015642841255) (lf 7084324435803647606824) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056347) (lf 828739306377019400) (lf 2056347) (lf 2056347)) (node (lf 3252619) (lf 96768163708966) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3424585) (lf 6494019616045590200356) (lf 872488965)) (node (lf 8486322021408760414342) (lf 1008885487811018768) (lf 9003083092232709718120) (lf 8486322021408760414342)) (node (lf 1153027620096901296) (lf 1008900882584829996) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66527500738633) (lf 93467883945996) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1138699) (lf 3391869) (lf 855785095410728998) (lf 1138699)) (node (lf 130304007577771) (lf 8264916047727113371672) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 7600959383852160712768) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735759) (lf 140750105968652) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10035389090457605750792) (lf 878307491728326696) (lf 8707664940288851722288) (lf 10035389090457605750792)) (node (lf 91882494649641645491159056) (lf 8855211861385427648542) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14497120404) (lf 122607895740436) (lf 14497120404) (lf 14497120404)) (node (lf 16577880247) (lf 107762072190996) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878684850651272) (lf 1144024267454660680) (lf 17181409464) (lf 972878684850651272)) (node (lf 864792845495894168) (lf 8264961092519480180776) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401457348696) (lf 114358336749576) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440913) (lf 127554758180906) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 1153018272636338212) (lf 13221601413)) (node (lf 128104447402149) (lf 8855301925681393827856) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512007) (lf 1008911876090232878) (lf 13490512007) (lf 13490512007)) (node (lf 1080992019110232232) (lf 846766899294666764) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887652990688889487364) (lf 878296495001272336) (lf 8781695105466144456742) (lf 9887652990688889487364)) (node (lf 130304812884109) (lf 8264961083723387158552) (lf 130304812884109) (lf 130304812884109)) (node (lf 113813078204559) (lf 9371954901322555981888) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722499121) (lf 91268994875406) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936845489248256136) (lf 927848737165393964) (lf 1071960077219250224) (lf 936845489248256136)) (node (lf 1080969475564830864) (lf 819742001653530654) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1777863) (lf 1004399484933111844) (lf 1777863) (lf 1777863)) (node (lf 25502253148) (lf 8707655917696434176020) (lf 25502253148) (lf 25502253148))) (node (node (lf 12617728148) (lf 139648916504696) (lf 1071986466035187820) (lf 12617728148)) (node (lf 4362592287) (lf 1080956277062467624) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 6494019600652427411464) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 12349489202) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 1062952877159186468) (lf 13355835527)) (node (lf 6789194545579406164104) (lf 8855446040869469945872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 1080987063388209198) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 7010528436916257636364) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 864780748853870616) (lf 7010564482205951082538) (lf 43432789811215)) (node (lf 61026184060943) (lf 9371846792941266337816) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412305) (lf 9372026963314640552008) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057856721) (lf 846770197963816974) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 131954482479150) (lf 8781695110963702595632) (lf 1237015)) (node (lf 169332575715348) (lf 1008893184392658974) (lf 169332575715348) (lf 169332575715348)) (node (lf 1843417) (lf 140752455090226) (lf 1843417) (lf 1843417)) (node (lf 9445881521099733975230) (lf 1153055654958497812) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140077751713934) (lf 6715326490739862650896) (lf 1071971073140834384) (lf 8191210140077751713934)) (node (lf 69823216607263) (lf 1080958476085477420) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258149) (lf 936849886690279432) (lf 7047258149) (lf 7047258149)) (node (lf 3178801) (lf 12752224318) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 130857453863016) (lf 1597573)) (node (lf 30239724216359) (lf 7084324422609508073488) (lf 9003074065242245660740) (lf 30239724216359)) (node (lf 106115691389105) (lf 8855337969871575646252) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927719) (lf 1153055654153191432) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432581) (lf 3506545) (lf 9002776811174164250662) (lf 84122371432581)) (node (lf 59926403964965) (lf 7084306412609045069848) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 1080963973643862070) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826572574767) (lf 936849886958714892) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26939175854093) (lf 1008913529518686238) (lf 8560172049193664806954) (lf 26939175854093)) (node (lf 62125695688721) (lf 756691603917439006) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085524113) (lf 9127485448) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846315699) (lf 1153035863346249742) (lf 16846315699) (lf 16846315699))) (node (node (lf 84122774184073) (lf 1080971125838446656) (lf 1153025970157371442) (lf 84122774184073)) (node (lf 105015642742935) (lf 8264916056523206393896) (lf 105015642742935) (lf 105015642742935)) (node (lf 761933) (lf 846754804398145544) (lf 761933) (lf 761933)) (node (lf 3547567) (lf 107763280150566) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 7010528450110397169700) (lf 1409392645)) (node (lf 22542605918217) (lf 7084369458605781860368) (lf 1153055660864077932) (lf 22542605918217)) (node (lf 1663171) (lf 1144008871808794668) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 12617613324) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9597722763) (lf 3539325) (lf 1071957877524906022) (lf 9597722763)) (node (lf 103915460059277) (lf 819738698689396760) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 9371846814931498893376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144046262788374734) (lf 1153029266142167052) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114908697059469) (lf 94568939110444) (lf 855785096081817648) (lf 114908697059469)) (node (lf 132503030833321) (lf 864777994169073694) (lf 132503030833321) (lf 132503030833321)) (node (lf 729159) (lf 14966669354) (lf 729159) (lf 729159)) (node (lf 1144050111280365750) (lf 134150351650836) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 253979) (lf 13087211596) (lf 1062957276547874884) (lf 253979)) (node (lf 864792845495894168) (lf 864783492532666408) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1153045214564909264) (lf 17180983304) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375385) (lf 17181261866) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 1153019372147982372) (lf 7231862348606289805445)) (node (lf 101716168335497) (lf 8265042144118633463824) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 109956263641134) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 1153011673955860492) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797121270128132100) (lf 878307490117713936) (lf 9003083055948826001446) (lf 9887797121270128132100)) (node (lf 8707709976289488486540) (lf 7379562404179991855128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297806) (lf 927851479636213832) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488242360368) (lf 12349194254) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013707411) (lf 1080971124496269356) (lf 8707718983484380266544) (lf 12013707411)) (node (lf 63225610002451) (lf 7600923336363444011038) (lf 63225610002451) (lf 63225610002451)) (node (lf 1826967) (lf 140752454975524) (lf 1826967) (lf 1826967)) (node (lf 1720444884563640414) (lf 1153019371074240532) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302559) (lf 6346364587667236257808) (lf 140753864425588) (lf 1302559)) (node (lf 69823350956087) (lf 927833890268758056) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892515) (lf 1153014972222357512) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 129754318340146) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3309929) (lf 8707718976887310499876) (lf 1122313)) (node (lf 8560118009301034123400) (lf 9372026932528314974224) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 1144046255204073518) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194605) (lf 9002776796880513089548) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723237347941498886) (lf 1008913529116033048) (lf 103366442434602) (lf 81605370723237347941498886)) (node (lf 34637770743823) (lf 83570937397272) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388905489) (lf 113257751363660) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057660081) (lf 1153018271159943182) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893331) (lf 878307492667850806) (lf 9003074054247129382960) (lf 10268893331)) (node (lf 11437512784544503578662) (lf 8265069173412979130398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272217) (lf 129757338861676) (lf 15101272217) (lf 15101272217)) (node (lf 141304358904033) (lf 97867541135396) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 417827) (lf 7600770206279531741200) (lf 140753059151976) (lf 417827)) (node (lf 140200551833759) (lf 7379517379178834346028) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564517) (lf 855787292420718600) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 15839232108) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 17181802604) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 8264916043329066860560) (lf 9003056057440805912656) (lf 88859811120682653817520134)) (node (lf 141300197728441) (lf 1008900880974053420) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 846754804666581004) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261177481) (lf 3424633) (lf 846773498109362214) (lf 110512261177481)) (node (lf 59926672416781) (lf 756688308335345688) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 927841586850152502) (lf 13893197963) (lf 13893197963)) (node (lf 110621361578709332567834670) (lf 1098979473544347660) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 44533509398543) (lf 107212987891742) (lf 9003056036550084984874) (lf 44533509398543)) (node (lf 35737416605713) (lf 9371702681051725103134) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322158224) (lf 1044957718224109576) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443654372) (lf 1153055654555844622) (lf 16443654372) (lf 16443654372))) (node (node (lf 119307280490633) (lf 1144019866924638272) (lf 1153049059901898802) (lf 119307280490633)) (node (lf 9076653869361651925142) (lf 819747494782418984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778271) (lf 1153002877594271752) (lf 778271) (lf 778271)) (node (lf 3178765) (lf 134151559610406) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 1153014974101405732) (lf 4630683653)) (node (lf 57727112241161) (lf 8264961079325340647440) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940561512599404548) (lf 927841584031383598) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789404841) (lf 127552744914956) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403045515) (lf 3441023) (lf 936852087726800934) (lf 10403045515)) (node (lf 97318390243469) (lf 927825091356901400) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 105561169952832) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946281) (lf 8781695091172493295628) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97316510998665) (lf 864785690750451747) (lf 1071957878195994672) (lf 97316510998665)) (node (lf 106114751733905) (lf 1080950779504082974) (lf 106114751733905) (lf 106114751733905)) (node (lf 974931) (lf 1827000) (lf 974931) (lf 974931)) (node (lf 1693419988264484952) (lf 828752501322055700) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1269899) (lf 113262784872526) (lf 1044949475108126800) (lf 1269899)) (node (lf 172627486720042) (lf 900812289551695912) (lf 172627486720042) (lf 172627486720042)) (node (lf 1153045214564909264) (lf 846766899026231304) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3490073) (lf 104465416306736) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 1044936279626416164) (lf 2617368583)) (node (lf 128104984289445) (lf 927820693310636048) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 1144024264971190318) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 7231871351402665394188) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988683) (lf 89619862323216) (lf 846773498377797674) (lf 11610988683)) (node (lf 34637904994347) (lf 8855301930079440338968) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523156041) (lf 1144024264971223112) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107217) (lf 127552879132686) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 1144021519279570988) (lf 7674728336952530599984) (lf 1220629)) (node (lf 1089971177395601554) (lf 9371810767442782191646) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568620961942) (lf 140752454991910) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 141304358985975) (lf 1098979474081218580) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10551960982613777367054) (lf 7379382255796850196496) (lf 1098982775300456510) (lf 10551960982613777367054)) (node (lf 4228309039) (lf 9372026945722454507560) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 7231916385199915925512) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 12752191550) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 8781587017975575740452) (lf 40133852274697)) (node (lf 25841543503883) (lf 711652307095502872) (lf 25841543503883) (lf 25841543503883)) (node (lf 128107668906181) (lf 7600923349557583544374) (lf 128107668906181) (lf 128107668906181)) (node (lf 110016382146554406048989228) (lf 846773496364531724) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113809185431687) (lf 1144003925751349272) (lf 1098979475557613610) (lf 113809185431687)) (node (lf 61027123585063) (lf 9371873814539030609944) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192777) (lf 131949449314380) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419117745) (lf 1062950676659535886) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671546515) (lf 1080963977066709046) (lf 1153055656837546032) (lf 10671546515)) (node (lf 101717107957927) (lf 8855446048566051340318) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 140752455188542) (lf 761883) (lf 761883)) (node (lf 141304291786976) (lf 107763145932836) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1466531) (lf 9371657637358869921808) (lf 140753864458356) (lf 1466531)) (node (lf 139650863194270) (lf 819749698234925100) (lf 139650863194270) (lf 139650863194270)) (node (lf 15638241477) (lf 1062952875280138248) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 114361960628286) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 127556503011396) (lf 90117)) (node (lf 125905692598437) (lf 756683907336044560) (lf 8781713133058793504830) (lf 125905692598437)) (node (lf 21475369022) (lf 8265006130714777223212) (lf 21475369022) (lf 21475369022)) (node (lf 16443547845) (lf 1153029265873731592) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605869319544422404) (lf 3244399) (lf 1153051257985663012) (lf 79791760605869319544422404)) (node (lf 1053936882281627786) (lf 7600770210677578252312) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035209) (lf 900819986133090358) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080994218402152620) (lf 1153018271025725452) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7600770206283894702214) (lf 107212987285534) (lf 1044938479052324906) (lf 7600770206283894702214)) (node (lf 35737416622125) (lf 9372026936926361485336) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573321) (lf 1080977168320561230) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818463007429755056) (lf 1062952875682791438) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253401) (lf 900825489529700416) (lf 1062950679075455026) (lf 1253401)) (node (lf 135802505339063) (lf 1144001175227400222) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826971) (lf 140753462091886) (lf 1826971) (lf 1826971)) (node (lf 141303352131776) (lf 134151425392676) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1597587) (lf 3342661) (lf 846768000416923684) (lf 1597587)) (node (lf 819747502366670982) (lf 864770297587679248) (lf 1153055658985029712) (lf 819747502366670982)) (node (lf 1153027620231151800) (lf 8855364991469339918380) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266164902) (lf 8707529812508821061644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 8781451911086266007590) (lf 7379454317793297612932)) (node (lf 97318390292645) (lf 7379472332187444281368) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 9372026953419035902006) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192090831) (lf 1044938477039058956) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10035389073414974177288) (lf 92369915854888) (lf 1153055656434892842) (lf 10035389073414974177288)) (node (lf 62125695639569) (lf 774706002426953758) (lf 62125695639569) (lf 62125695639569)) (node (lf 16443449493) (lf 140752454778892) (lf 16443449493) (lf 16443449493)) (node (lf 8121147447) (lf 97866467393556) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878684850667668) (lf 1080973872671359048) (lf 127555966795880) (lf 972878684850667668)) (node (lf 106115288719513) (lf 1080956277062221864) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 12349145096) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 12617859114) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 8560081973902582349860) (lf 13221568645)) (node (lf 97318121824421) (lf 864770298393133072) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302198343) (lf 900825483422728238) (lf 5302198343) (lf 5302198343)) (node (lf 1080992019110461640) (lf 6272631652368769122316) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7453250302387237781643) (lf 711647910458277904) (lf 8560172046994641551398) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 7084369463003828371480) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967755) (lf 9371873836529263165504) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856716849) (lf 1153055654421626892) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 936828446616682632) (lf 900827139401121836) (lf 936852088397889584) (lf 936828446616682632)) (node (lf 1080969475564863656) (lf 819741998700740638) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 974871) (lf 15839518828) (lf 974871) (lf 974871)) (node (lf 208914994790492) (lf 828755799856988180) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 12684845197) (lf 1144037461594194016) (lf 1071984267011932264) (lf 12684845197)) (node (lf 1564735) (lf 9371846801737359360040) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 846767998537875464) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 130853695766576) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 855787294299766820) (lf 13355786375)) (node (lf 128105521225897) (lf 8265069165716397735952) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485877768) (lf 139646433067054) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 6567806579146423091212) (lf 16846250155) (lf 16846250155))) (node (node (lf 774698310208405636) (lf 878296495538143256) (lf 1153018273038991402) (lf 774698310208405636)) (node (lf 61026184060967) (lf 8265042148516679974936) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434569) (lf 1008916275747618888) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363505) (lf 828753600431046670) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1253525) (lf 13086851118) (lf 8781587024572645507120) (lf 1253525)) (node (lf 7852040213) (lf 900806794946347038) (lf 7852040213) (lf 7852040213)) (node (lf 8120901705) (lf 1062946276331118640) (lf 8120901705) (lf 8120901705)) (node (lf 141304358887615) (lf 1153049057888632852) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999903581552459926) (lf 6198817656675055681552) (lf 140750643232836) (lf 999903581552459926)) (node (lf 8523341855) (lf 94563100639276) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 1153019370268934152) (lf 7315726437) (lf 7315726437)) (node (lf 3326251) (lf 15973417070) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 130855843250256) (lf 1138821)) (node (lf 1026913085091496068) (lf 9371702673355143708688) (lf 1153055657777070142) (lf 1026913085091496068)) (node (lf 106115691421881) (lf 900814488574951468) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892455) (lf 1153049057083326472) (lf 1892455) (lf 1892455))) (node (node (lf 92919001325703) (lf 3441009) (lf 828755801064947750) (lf 92919001325703)) (node (lf 26941055131661) (lf 9371657641756916432920) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560226109437932765320) (lf 9371846809433940754486) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 1153019370537369612) (lf 1957999) (lf 1957999))) (node (node (lf 927828394254614662) (lf 900827138461597726) (lf 8560145027595900534826) (lf 927828394254614662)) (node (lf 26941189333009) (lf 6715371534432717832222) (lf 26941189333009) (lf 26941189333009)) (node (lf 123709085573265) (lf 9372026976508780085344) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 8560226076996030562318) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573011789929414664) (lf 1008911880586788928) (lf 1062952878098710578) (lf 10330573011789929414664)) (node (lf 105015642841239) (lf 7379472340983537303592) (lf 105015642841239) (lf 105015642841239)) (node (lf 137453853294746) (lf 846753704886501384) (lf 137453853294746) (lf 137453853294746)) (node (lf 3350935) (lf 97867675353126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 6567806592340562624548) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1080943082922688528) (lf 1153052362060709992) (lf 1035927981061849222)) (node (lf 565315) (lf 9371954890327439704108) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 96766418878476) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1006739467) (lf 3416479) (lf 882806693175001126) (lf 1006739467)) (node (lf 103915460059301) (lf 8855211858086892765208) (lf 103915460059301) (lf 103915460059301)) (node (lf 59929625468941) (lf 8265042170506912530496) (lf 59929625468941) (lf 59929625468941)) (node (lf 9372026984762366017742) (lf 1153025967607234572) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10035389090457605734408) (lf 92369916100648) (lf 8781451916583824146480) (lf 10035389090457605734408)) (node (lf 91882494649641645356941328) (lf 774706005379743774) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 16376332436) (lf 140752454844436) (lf 16376332436) (lf 16376332436)) (node (lf 17114783975) (lf 114359142055956) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 123156241842252) (lf 140750240546878) (lf 1269787)) (node (lf 105565532897448) (lf 819747499211669544) (lf 105565532897448) (lf 105565532897448)) (node (lf 1585320401457348688) (lf 127552476479496) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457297) (lf 129753781469226) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 828760198977306660) (lf 11074183301)) (node (lf 101716705222823) (lf 864770301345923088) (lf 101716705222823) (lf 101716705222823)) (node (lf 15503843527) (lf 1080969471201902638) (lf 15503843527) (lf 15503843527)) (node (lf 1080992018976014504) (lf 7674584201973245181964) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9887797105876965343236) (lf 107212047761424) (lf 9003056034351061729318) (lf 9887797105876965343236)) (node (lf 6936768500368374268044) (lf 8855256894083166552088) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532717199) (lf 1080969471739166784) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129454063665) (lf 93468018163726) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936845489248239752) (lf 1008900885470511148) (lf 1098981674983522352) (lf 936845489248239752)) (node (lf 8855301943827363070096) (lf 9371765731446508404766) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 2023641) (lf 122607895871524) (lf 2023641) (lf 2023641)) (node (lf 208914994790492) (lf 1153018271562596372) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 12617728140) (lf 139651063988344) (lf 1099008063799459948) (lf 12617728140)) (node (lf 8523358271) (lf 92367030419496) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 846770197561163784) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 12617924658) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 1071960076413943844) (lf 11208417415)) (node (lf 8560118009301034123428) (lf 1008885489422041104) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 110514274869385) (lf 123153356161070) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742797) (lf 7231889365801174908940) (lf 7315742797) (lf 7315742797))) (node (node (lf 43433863553039) (lf 878307490654584856) (lf 8560090984400371990570) (lf 43433863553039)) (node (lf 34637770743847) (lf 927825091357147160) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843434513) (lf 1144024264971583560) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057856689) (lf 8560054940210190172174) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080579607) (lf 10939727918) (lf 9003056039848619868208) (lf 2080579607)) (node (lf 169332575600660) (lf 1080950779504328734) (lf 169332575600660) (lf 169332575600660)) (node (lf 1777865) (lf 122608298688574) (lf 1777865) (lf 1777865)) (node (lf 9445881521099197104318) (lf 91270471270436) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 303139) (lf 7084261372214724771856) (lf 140751448539216) (lf 303139)) (node (lf 106115691372703) (lf 94566053429292) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852630117) (lf 1044936277747367944) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 13154877508) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 17181769832) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 7379472327789397770256) (lf 1153052359644790852) (lf 88858040197222780681601030)) (node (lf 141300197744825) (lf 900814491527741484) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 78074720927756) (lf 16040927463) (lf 16040927463))) (node (node (lf 92918464454789) (lf 3252619) (lf 1153014974235623462) (lf 92918464454789)) (node (lf 59926403964941) (lf 756688305382555672) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 100063611813942) (lf 1663051) (lf 1663051)) (node (lf 62129856700463) (lf 1044936278015803404) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361898509) (lf 1080953531370700830) (lf 1153029268155433002) (lf 44531361898509)) (node (lf 35737416605737) (lf 8264898036627138740254) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178546321) (lf 1004392885984198664) (lf 132505178546321) (lf 132505178546321)) (node (lf 1126035163149394098) (lf 1153049057485979662) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 101715094462613) (lf 105564055994432) (lf 1153035865762168882) (lf 101715094462613)) (node (lf 135802505322663) (lf 8855211866882985787432) (lf 135802505322663) (lf 135802505322663)) (node (lf 794719) (lf 1152999579059339272) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 114360350015526) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 7674611236765148987428) (lf 2483134469)) (node (lf 57727112241189) (lf 7379517363785671557136) (lf 1153055660998295662) (lf 57727112241189)) (node (lf 1613893) (lf 864791188308672558) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 104463000387596) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403029131) (lf 3359103) (lf 140749837746214) (lf 10403029131)) (node (lf 130304812884139) (lf 864774695634190360) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114897932) (lf 927847081589702720) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144046262788341966) (lf 8560226075896518934540) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 97316511015049) (lf 107213926809644) (lf 882806693846089776) (lf 97316511015049)) (node (lf 106114751766673) (lf 900806791724908574) (lf 106114751766673) (lf 106114751766673)) (node (lf 974937) (lf 14966718512) (lf 974937) (lf 974937)) (node (lf 13872496543863466164312) (lf 17181081620) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 221195) (lf 139648916504652) (lf 1071964475802632260) (lf 221195)) (node (lf 105565532782744) (lf 8265006128515753967656) (lf 105565532782744) (lf 105565532782744)) (node (lf 123709958062288) (lf 6125057697579801018376) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408153) (lf 97868346441776) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3490139) (lf 103366442385444) (lf 1105927)) (node (lf 128105521160359) (lf 8855337954478412857360) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 1008916274136809518) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 6567788564747913576460) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797121270329483268) (lf 900827137522073616) (lf 1153055656166457382) (lf 9887797121270329483268)) (node (lf 8707709974640019669132) (lf 864774696439644184) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125265038) (lf 1008916274136842312) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312604388730732592) (lf 12617629710) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013723795) (lf 94568939716652) (lf 8781505959779352690736) (lf 12013723795)) (node (lf 133602945163411) (lf 8265006123018195828766) (lf 133602945163411) (lf 133602945163411)) (node (lf 2023623) (lf 122607895887910) (lf 2023623) (lf 2023623)) (node (lf 1720444884563509310) (lf 103366442254356) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10551960965571011592206) (lf 684626311284719632) (lf 882809993186279486) (lf 10551960965571011592206)) (node (lf 35738356146207) (lf 9371873823335123632168) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990891) (lf 828759097586614280) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 134152364916786) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209159) (lf 3342697) (lf 1153025969217847332) (lf 40133852209159)) (node (lf 8560118009301034107016) (lf 1143993478646005776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119311039013061) (lf 139646433427502) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129722466349) (lf 1153014972490792972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365067) (lf 1080971123154092056) (lf 882806693443436586) (lf 87420906365067)) (node (lf 61027123585067) (lf 1143997876692156440) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192781) (lf 1144027563506122828) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419314385) (lf 8781451897892126474254) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671562903) (lf 900819991971561526) (lf 1153051258790969392) (lf 10671562903)) (node (lf 11437512784544503578646) (lf 8855364983772758523934) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564270233) (lf 134155385372788) (lf 14564270233) (lf 14564270233)) (node (lf 141304358904001) (lf 12349374500) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1351843) (lf 8264852992934283558928) (lf 1071986466303623276) (lf 1351843)) (node (lf 105565935550622) (lf 819749695282135084) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778560549) (lf 882808890184990728) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 15973449838) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 17181818990) (lf 1204363)) (node (lf 100616656707719) (lf 8855211853688846254096) (lf 1153049061915164752) (lf 100616656707719)) (node (lf 141300197728433) (lf 1080958476085723180) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040911047) (lf 1152999579327774732) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261243017) (lf 3449251) (lf 8560081975002093977638) (lf 110512261243017)) (node (lf 59926403915789) (lf 9371702677753190219800) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 8855446061760190873654) (lf 15772246155) (lf 15772246155)) (node (lf 110620845065368920025317422) (lf 140749837533196) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 26939175837705) (lf 1144003926154002462) (lf 1153049059365027882) (lf 26939175837705)) (node (lf 62126769446957) (lf 774706000413687838) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080978823360086160) (lf 140752454746120) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023543) (lf 90169885884436) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007061) (lf 1144021520621748288) (lf 1153052358436831282) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 864783491727212584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843423) (lf 90169080578056) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 17181229094) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 6567833613938326896676) (lf 4630814725)) (node (lf 26940786647049) (lf 8855256889685120040976) (lf 26940786647049) (lf 26940786647049)) (node (lf 15369576645) (lf 1008906378532012078) (lf 15369576645) (lf 15369576645)) (node (lf 128108608430249) (lf 129751768203276) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476787339) (lf 3473791) (lf 1044938478783889446) (lf 11476787339)) (node (lf 130304007577765) (lf 1008889885857529880) (lf 130304007577765) (lf 130304007577765)) (node (lf 100948774286038799349235726) (lf 1144019866924712000) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946257) (lf 9003056020057410568204) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697043081) (lf 864785697394393132) (lf 1098979475960266800) (lf 114908697043081)) (node (lf 132504104607913) (lf 86869472034846) (lf 132504104607913) (lf 132504104607913)) (node (lf 679959) (lf 1540179) (lf 679959) (lf 679959)) (node (lf 1693419988130267224) (lf 846766899831537684) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10671579283) (lf 1080987066810892384) (lf 1062963873617641552) (lf 10671579283)) (node (lf 172627486720026) (lf 7600959370658021179432) (lf 172627486720026) (lf 172627486720026)) (node (lf 876645) (lf 8560027915313891016712) (lf 876645) (lf 876645)) (node (lf 3522841) (lf 107763951239216) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617434119) (lf 3440993) (lf 1062950678135930916) (lf 2617434119)) (node (lf 101716168319113) (lf 1008885487811264528) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 113254932774958) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 8560036924712169029644) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940485) (lf 107212048367632) (lf 7010555475006696325162) (lf 9731940485)) (node (lf 26941189349391) (lf 864774699392434200) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412365) (lf 8265069196502723313736) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107185) (lf 129751902421006) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268876947) (lf 100066497314862) (lf 8560172052492199690288) (lf 10268876947)) (node (lf 133052920774802) (lf 900806791993557022) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777753) (lf 140752455024682) (lf 1777753) (lf 1777753)) (node (lf 141304358985967) (lf 140749837598740) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 86441664369572064459407374) (lf 684626313297985552) (lf 140750240579646) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 1144006672785539112) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 7674638242969750470664) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 13154844740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926016521) (lf 3309933) (lf 1153035864822644772) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 6715326495137909162008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 8265006136212335362102) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873069) (lf 7231916387398939181068) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124972175) (lf 1144021517937393688) (lf 140749837778986) (lf 113810124972175)) (node (lf 61026049777679) (lf 8855446045267516456984) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 1144046255204073548) (lf 53331750363153) (lf 53331750363153)) (node (lf 9445818464107210014928) (lf 140749837549582) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282159251) (lf 1080971125167358006) (lf 103366442500146) (lf 12282159251)) (node (lf 101717107957911) (lf 1008893186003435550) (lf 101717107957911) (lf 101717107957911)) (node (lf 680011) (lf 1062977062656868435) (lf 680011) (lf 680011)) (node (lf 141304291786944) (lf 114360215797796) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 1351717) (lf 6346436645261274316816) (lf 1153035866567475262) (lf 1351717)) (node (lf 1144019871287656606) (lf 9371765739143089799212) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15638241445) (lf 1071960074534895624) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 127556100358206) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 17181474884) (lf 90119)) (node (lf 774711505958748292) (lf 8264898028930557345808) (lf 1153051259730493502) (lf 774711505958748292)) (node (lf 175926223028272) (lf 8855301941074556616748) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547813) (lf 1153035862943596552) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432583) (lf 3342703) (lf 1153052357497307172) (lf 84122371432583)) (node (lf 128654337392778) (lf 8264852997332330070040) (lf 128654337392778) (lf 128654337392778)) (node (lf 128107668906121) (lf 8265042165009354391606) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957302050988) (lf 828760197366693900) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 927820697673220230) (lf 864780749256523806) (lf 1062952877561839658) (lf 927820697673220230)) (node (lf 26941189365777) (lf 1143997876692516888) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178595529) (lf 9372026966613175435342) (lf 132505178595529) (lf 132505178595529)) (node (lf 1990771) (lf 1071960074937548814) (lf 1990771) (lf 1990771))) (node (node (lf 13745439023113) (lf 900827140743299136) (lf 1098979476094484530) (lf 13745439023113)) (node (lf 101717107859607) (lf 774711497971826728) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 140753864745076) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 17181212708) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3375433) (lf 8560036937906308562980) (lf 7158066364012550996100)) (node (lf 1035927981128999074) (lf 900799095143514128) (lf 8781713156148537688168) (lf 1035927981128999074)) (node (lf 1153027620231151792) (lf 927836089292013612) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767399558) (lf 3219847) (lf 1153019372282200102) (lf 7379454317793767399558)) (node (lf 103915728511147) (lf 774702703892070424) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 1144014369366933558) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735783) (lf 1062952875548573708) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 82209907429028706310520840) (lf 819747502097350696) (lf 828760199782613040) (lf 82209907429028706310520840)) (node (lf 62126769446929) (lf 7600833264370896437278) (lf 62126769446929) (lf 62126769446929)) (node (lf 16443285653) (lf 140747018493966) (lf 16443285653) (lf 16443285653)) (node (lf 8523800631) (lf 12349243412) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822186296669536392) (lf 1080973874818842696) (lf 129754990051436) (lf 7969822186296669536392)) (node (lf 101717107875993) (lf 92367030173736) (lf 101717107875993) (lf 101717107875993)) (node (lf 12986944728738600517712) (lf 12617580552) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326223) (lf 104465013653546) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 8707655926492527198244) (lf 10000375941)) (node (lf 101716168335525) (lf 7600923328666862616592) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893181639) (lf 105558217064494) (lf 13893181639) (lf 13893181639)) (node (lf 1080992019110461608) (lf 6493992581253686394892) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1155085) (lf 878288798419763216) (lf 1153029267886997542) (lf 1155085)) (node (lf 130304812884133) (lf 7379517368183718068248) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300559) (lf 8855446067257749012544) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 81373390077966) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7674638247921714299016) (lf 94568939356204) (lf 1044938479454978096) (lf 7674638247921714299016)) (node (lf 1080961228892078224) (lf 8264961087021922041886) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038938879508502) (lf 2097235) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 25502318700) (lf 8707628896098669903892) (lf 25502318700) (lf 25502318700))) (node (node (lf 12684796045) (lf 1144037463741677664) (lf 1099005864776204392) (lf 12684796045)) (node (lf 4362592311) (lf 927833887450169384) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 8560036922513145774088) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 134152230699056) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 936852087592583204) (lf 10134610055)) (node (lf 128104984289417) (lf 8855364976076177129488) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485861384) (lf 113257751363630) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772246187) (lf 828755799320117260) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 107212584632344) (lf 828760199379959850) (lf 1171471)) (node (lf 34637904994319) (lf 8855337958876459368472) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523123217) (lf 9371954905720602493000) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507191877809) (lf 846767998940528654) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268876933) (lf 123158389325870) (lf 1153035865627951152) (lf 10268876933)) (node (lf 169328146415636) (lf 9371846796239801221150) (lf 169328146415636) (lf 169328146415636)) (node (lf 5973286937) (lf 140752455073840) (lf 5973286937) (lf 5973286937)) (node (lf 140204578824383) (lf 1153051256911921172) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 999903581552459918) (lf 6346391609265000529936) (lf 1044949475376562256) (lf 999903581552459918)) (node (lf 69823216672815) (lf 927836086473179180) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852597349) (lf 103366442156040) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 16376070260) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 17181573200) (lf 1204357)) (node (lf 1026915284114751620) (lf 774698303832293392) (lf 1153035866970128452) (lf 1026915284114751620)) (node (lf 106115691421873) (lf 7600959372857044434988) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449944167) (lf 1153051256106614792) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187370119) (lf 3457393) (lf 846770199574429734) (lf 110511187370119)) (node (lf 59926672416811) (lf 6346436649659320827928) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262138234951729288) (lf 927841584031563830) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856929871) (lf 103366442188812) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187857) (lf 107212987531294) (lf 9002866885365735079978) (lf 1187857)) (node (lf 35737416622097) (lf 7084306415907579953182) (lf 35737416622097) (lf 35737416622097)) (node (lf 132505178595473) (lf 1144037459111116896) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846348531) (lf 8707800029585975410702) (lf 16846348531) (lf 16846348531))) (node (node (lf 1261056275853262856) (lf 1008913531800387648) (lf 1098981675117740082) (lf 1261056275853262856)) (node (lf 135802505322675) (lf 774711499985092648) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510321741) (lf 1152998479547695112) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 12349390886) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 828755800930730020) (lf 2483101701)) (node (lf 1384489) (lf 79172890640400) (lf 1153055660595642472) (lf 1384489)) (node (lf 1614019) (lf 1080958476622889004) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 97865930522636) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885787659) (lf 3441021) (lf 936849888703545382) (lf 2885787659)) (node (lf 95119232770189) (lf 774702706844860440) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 8855337980866691924032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144046262788374758) (lf 8560172032700990390284) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 79724190736521) (lf 1008898686447255592) (lf 1153019372953288752) (lf 79724190736521)) (node (lf 106114751766697) (lf 9371720695450234617886) (lf 106114751766697) (lf 106114751766697)) (node (lf 16376168596) (lf 14966620196) (lf 16376168596) (lf 16376168596)) (node (lf 17114783927) (lf 129752305074196) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080595987) (lf 123158389325900) (lf 936856486981271620) (lf 2080595987)) (node (lf 105565532897432) (lf 9371765736944066543656) (lf 105565532897432) (lf 105565532897432)) (node (lf 1585320401457315920) (lf 129751499767816) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490065) (lf 130853293113386) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 846774597486788644) (lf 13221666949)) (node (lf 97318121824393) (lf 9371810759746200797200) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893165191) (lf 105561169854510) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 8707601870102859120652) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 819744752043212816) (lf 1153049059096592422) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 819738703118647320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 9372026958916594040896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510992464) (lf 96766553096206) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422724115) (lf 1008913530458210348) (lf 140750106263600) (lf 3422724115)) (node (lf 1466419) (lf 7379562407478526738462) (lf 1466419) (lf 1466419)) (node (lf 1777815) (lf 1004407181514620964) (lf 1777815) (lf 1777815)) (node (lf 2089087) (lf 828760197903564820) (lf 2089087) (lf 2089087))) (node (node (lf 103364428988556) (lf 5829855753602429288464) (lf 140753327554668) (lf 103364428988556)) (node (lf 35738356211759) (lf 1144006672785178664) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990887) (lf 7010528434717234380808) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 104465550524466) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 1098981674178215972) (lf 13356032135)) (node (lf 8560081976655523119240) (lf 9371954874934276915216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 1144037459110920238) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584194661) (lf 8560054939110678544396) (lf 7584194661) (lf 7584194661))) (node (node (lf 43433863667727) (lf 89620398833688) (lf 8707664936990316838954) (lf 43433863667727)) (node (lf 25841409253391) (lf 1008889885857775640) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 1008919572671742028) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419347153) (lf 828759097989267470) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3691192343) (lf 13087211566) (lf 1153049059767681072) (lf 3691192343)) (node (lf 1499191) (lf 86869472280606) (lf 1499191) (lf 1499191)) (node (lf 1777817) (lf 127555697705043) (lf 1777817) (lf 1777817)) (node (lf 9445881518900173848766) (lf 93469494558756) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 319523) (lf 7379409277394614468624) (lf 1062977068025610344) (lf 319523)) (node (lf 140200686117047) (lf 1144008871808188460) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315693637) (lf 1062950676256882696) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 13960183888) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 130857722298476) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 774698305845559312) (lf 8707908152260916215888) (lf 88859811120685952419553314)) (node (lf 141300197744817) (lf 9371846803936382615596) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577798375) (lf 6567680478356856487948) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001391241) (lf 3375481) (lf 6567833615037838524454) (lf 92919001391241)) (node (lf 26941055082509) (lf 8264898033328603856920) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1144014369366573110) (lf 5302231115) (lf 5302231115)) (node (lf 69826438094895) (lf 1062950676525318156) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175854089) (lf 1080971123556745246) (lf 1153035865225297962) (lf 26939175854089)) (node (lf 26941055115281) (lf 8855193846986918133790) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353681) (lf 1004399483054063624) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 8781713106670514438158) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462601) (lf 107215269593152) (lf 8781695112063214223410) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 774711502937882664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 81372987424776) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 127554489745446) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 8707628904894762926116) (lf 4630618117)) (node (lf 26940786663433) (lf 819734302119346192) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 900819985864507438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 107761535320076) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 3383707) (lf 855787294433984550) (lf 11476770955)) (node (lf 130303739125901) (lf 900803493190025240) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1008911876090331200) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983758) (lf 8707800028486463782924) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114908697059465) (lf 819749701120606252) (lf 1044936280431722544) (lf 114908697059465)) (node (lf 132504104607917) (lf 86866519244830) (lf 132504104607917) (lf 132504104607917)) (node (lf 729111) (lf 14966734898) (lf 729111) (lf 729111)) (node (lf 1693419988264583272) (lf 6272631656766815633428) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302683) (lf 139651063988300) (lf 1098986073566904388) (lf 1302683)) (node (lf 4228276267) (lf 8855301938875533361192) (lf 4228276267) (lf 4228276267)) (node (lf 140752589668568) (lf 6493992579054663139336) (lf 140752589668568) (lf 140752589668568)) (node (lf 3424537) (lf 12349472816) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 855785095276511268) (lf 1006706695)) (node (lf 101716705222821) (lf 900799098364952592) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120437257) (lf 1080973869248479278) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 828753600296828940) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940491) (lf 1008913528579162128) (lf 6567833617236861780010) (lf 9731940491)) (node (lf 8707709976289488437388) (lf 7600923333064909127704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 1080973869248512072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 104463134605326) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013756563) (lf 107213927415852) (lf 9002866888664269963312) (lf 12013756563)) (node (lf 100067571941522) (lf 8855301933377975222302) (lf 100067571941522) (lf 100067571941522)) (node (lf 1630359) (lf 140748629106726) (lf 1630359) (lf 1630359)) (node (lf 1720444884026638398) (lf 882806691967041556) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10551960982613777399830) (lf 6715299469142098378768) (lf 1044939579771912254) (lf 10551960982613777399830)) (node (lf 69823350956079) (lf 1008898683561574440) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925315) (lf 846773496096096264) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 17181327410) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666164741) (lf 3178861) (lf 1153029267752779812) (lf 22541666164741)) (node (lf 1400875) (lf 6198817661073102192664) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 7379562420672666271798) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693645) (lf 6567833600744187363340) (lf 7315693645) (lf 7315693645))) (node (node (lf 113809185431691) (lf 89620399194136) (lf 1044936280029069354) (lf 113809185431691)) (node (lf 61026049810447) (lf 8265069170114444247064) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395921) (lf 1080987063388209228) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419314353) (lf 882806691564388366) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268893319) (lf 1008906383028650038) (lf 9003083061446384140336) (lf 10268893319)) (node (lf 11437512784544503480342) (lf 927828392710619166) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761939) (lf 1044957721847988286) (lf 761939) (lf 761939)) (node (lf 141304358772929) (lf 12617809956) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1368227) (lf 8855148803294062952464) (lf 140753327587436) (lf 1368227)) (node (lf 139650863194294) (lf 7600878308063751618604) (lf 139650863194294) (lf 139650863194294)) (node (lf 15906709733) (lf 936852085713534984) (lf 15906709733) (lf 15906709733)) (node (lf 3506485) (lf 16376103028) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 17181868148) (lf 1335435)) (node (lf 127005875314855) (lf 774698308798349328) (lf 8781713142954398154832) (lf 127005875314855)) (node (lf 141300197695665) (lf 94566053675052) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040911015) (lf 6051198665889813790732) (lf 16040911015) (lf 16040911015))) (node (node (lf 6198790635083801870468) (lf 3473785) (lf 9002803832771928522790) (lf 6198790635083801870468)) (node (lf 11068532859376786292772) (lf 774702701878804504) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1053955576127045770) (lf 1008906380142968886) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110621361578709332567638062) (lf 855787292689154060) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 44531361882121) (lf 1144021518340046878) (lf 9003074050948594499626) (lf 44531361882121)) (node (lf 62125695672337) (lf 6715389548831227346974) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898670224) (lf 14966423564) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147507) (lf 91269397528596) (lf 8121147507) (lf 8121147507))) (node (node (lf 119309428007049) (lf 109964249628744) (lf 1153055656971763762) (lf 119309428007049)) (node (lf 9076653869361651826838) (lf 900812289283047464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 91268592222216) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 96768432144426) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 828759099465662500) (lf 9463472261)) (node (lf 57727649128485) (lf 819734305072136208) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490495621) (lf 1080963973643681838) (lf 13490495621) (lf 13490495621)) (node (lf 132506789388489) (lf 130851279847436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 3506559) (lf 1071960076548161574) (lf 13624270987)) (node (lf 103915728511117) (lf 1080947480969199640) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 8265069192104676802624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946225) (lf 1153049057351761932) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114910844559501) (lf 864785690951942188) (lf 140749837828144) (lf 114910844559501)) (node (lf 132503030800529) (lf 1144001175226794014) (lf 132503030800529) (lf 132503030800529)) (node (lf 778263) (lf 1827004) (lf 778263) (lf 778263)) (node (lf 17114816755) (lf 8707601874500905631764) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579275) (lf 1080987068958376032) (lf 1071971072872398928) (lf 10671579275)) (node (lf 172627486654490) (lf 8265042157312772997160) (lf 172627486654490) (lf 172627486654490)) (node (lf 876647) (lf 1153011673687425032) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 114361021104176) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 1071957877390688292) (lf 9597689991)) (node (lf 128105521160357) (lf 1080943082922934288) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877828) (lf 123151745384494) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846282987) (lf 9002758782482003574796) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743109) (lf 734173610880778264) (lf 8560081977201117233194) (lf 95117487743109)) (node (lf 61026184060971) (lf 9371810764144247308312) (lf 61026184060971) (lf 61026184060971)) (node (lf 62127843434573) (lf 8855365006862502707272) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363561) (lf 130851414065166) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876947) (lf 107214597963822) (lf 1153029268558086192) (lf 10268876947)) (node (lf 3422855189) (lf 7600959365160463040542) (lf 3422855189) (lf 3422855189)) (node (lf 6510288969) (lf 122607895969840) (lf 6510288969) (lf 6510288969)) (node (lf 141304358985919) (lf 1098981673104474132) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 105014032031887) (lf 8264825971336519286800) (lf 936856487249707076) (lf 105014032031887)) (node (lf 8523341879) (lf 819749693805674540) (lf 8523341879) (lf 8523341879)) (node (lf 1597603) (lf 8560081958509419560968) (lf 1597603) (lf 1597603)) (node (lf 3195179) (lf 13960151120) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926082057) (lf 3342701) (lf 8707908128071660404772) (lf 40134926082057)) (node (lf 94569476931722) (lf 7084261376612771282968) (lf 94569476931722) (lf 94569476931722)) (node (lf 128106595131529) (lf 8855301946572114755638) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823917) (lf 8560081960708442816524) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113810124955787) (lf 774708756708950046) (lf 855787294702420010) (lf 113810124955787)) (node (lf 61027123585039) (lf 1008889887468552216) (lf 61027123585039) (lf 61027123585039)) (node (lf 62127843385361) (lf 139646433427532) (lf 62127843385361) (lf 62127843385361)) (node (lf 9445818464107210014896) (lf 882808890587643918) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671546503) (lf 107214598504502) (lf 855785096216035378) (lf 10671546503)) (node (lf 135802102669491) (lf 9371954882630858309662) (lf 135802102669491) (lf 135802102669491)) (node (lf 614427) (lf 1071984262045827155) (lf 614427) (lf 614427)) (node (lf 141304291655872) (lf 127554355527716) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 3020234789) (lf 756683905322778640) (lf 8707908142365311565886) (lf 3020234789)) (node (lf 1581121) (lf 7379562415175108132908) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 140750105935880) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 129755123646526) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 127557308317776) (lf 77978150488493595035746308)) (node (lf 1026915284316102818) (lf 8855193839290336739344) (lf 9003083069142965534782) (lf 1026915284316102818)) (node (lf 175926223028272) (lf 864785694508711980) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 8707908112678497615880) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454791) (lf 3375473) (lf 1153055656032239652) (lf 92918464454791)) (node (lf 1417261) (lf 8855148807692109463576) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 8855337975369133785142) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307833233580) (lf 8560090967907697573900) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 927828394321764490) (lf 878307491057238046) (lf 1071960076816597034) (lf 927828394321764490)) (node (lf 62125695688749) (lf 6346436652957855711262) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858284177) (lf 1144027563506466894) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577896691) (lf 140750105985038) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261021641035644936) (lf 105564055633984) (lf 140749837844530) (lf 1261021641035644936)) (node (lf 135802102669479) (lf 6715389554328785485864) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663131) (lf 76974940848136) (lf 1663131) (lf 1663131)) (node (lf 3227907) (lf 93469628776486) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3408201) (lf 1153012775078117412) (lf 1089541)) (node (lf 1035920284480454790) (lf 927820693310390288) (lf 1153051262549065832) (lf 1035920284480454790)) (node (lf 1153027620231119024) (lf 9371873825534146887724) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66528037642341) (lf 91268860657676) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454317793767399556) (lf 3375485) (lf 103366442401830) (lf 7379454317793767399556)) (node (lf 97318390292621) (lf 7600833261072361553944) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 900825483691229248) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058063) (lf 1071960074803331084) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10035389090457605750796) (lf 864783498371137576) (lf 8560090987698906873904) (lf 10035389090457605750796)) (node (lf 91882494582086001678942224) (lf 8264916051025648255006) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16376332484) (lf 14966489108) (lf 16376332484) (lf 16376332484)) (node (lf 17114783987) (lf 12617678868) (lf 17114783987) (lf 17114783987))) (node (node (lf 972878684850667656) (lf 109964249989192) (lf 134153036562548) (lf 972878684850667656)) (node (lf 106115288604825) (lf 1144006672784932904) (lf 106115288604825) (lf 106115288604825)) (node (lf 12986944728738600517712) (lf 104462731952136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375377) (lf 107763548586026) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3293521) (lf 9002803831672416895012) (lf 11074117765)) (node (lf 92919941079177) (lf 8265006115321614434320) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 927847081589604398) (lf 15503794375) (lf 15503794375)) (node (lf 1049465172316979368) (lf 828752500785184780) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217707533) (lf 774708755769425936) (lf 1153035864956862502) (lf 42334217707533)) (node (lf 130303739076749) (lf 819738700165857304) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 1008911877701107776) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695729) (lf 90169483231246) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936845489248256140) (lf 927836092177694764) (lf 1062952877964492848) (lf 936845489248256140)) (node (lf 1080969475564863632) (lf 8855256897381701435422) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1827033) (lf 2097375) (lf 1827033) (lf 1827033)) (node (lf 25502318684) (lf 828759098391920660) (lf 25502318684) (lf 25502318684))) (node (node (lf 10335977612) (lf 131952335061104) (lf 140753059119208) (lf 10335977612)) (node (lf 4362592303) (lf 1008898681950797864) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 1153012773199069192) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 17181311024) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 1044938478649671716) (lf 11208351879)) (node (lf 128105521160329) (lf 927820696129224720) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614661) (lf 1144027563506122798) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 846770197829599244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603766799) (lf 819744752580083736) (lf 846774597889441834) (lf 25840603766799)) (node (lf 61027123601455) (lf 900803496411463704) (lf 61027123601455) (lf 61027123601455)) (node (lf 62128917192783) (lf 1080973869785677896) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347177) (lf 828755799454334990) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220741) (lf 131952334995502) (lf 8707908134668730171440) (lf 1220741)) (node (lf 169332575715364) (lf 927828389892030494) (lf 169332575715364) (lf 169332575715364)) (node (lf 8120901657) (lf 1044957721042681906) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099734106334) (lf 1153052356423565332) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581552427150) (lf 711647909048991760) (lf 1062963873886077008) (lf 999903581552427150)) (node (lf 69823216672799) (lf 1008900880973807660) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258181) (lf 882806691161735176) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 2097336) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 129757942218856) (lf 1335429)) (node (lf 1368103) (lf 6715389541134645952528) (lf 8707908145663846449220) (lf 1368103)) (node (lf 141300197744829) (lf 8265042159511796252716) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047274535) (lf 1153052355618258952) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261111943) (lf 3482023) (lf 8707628905994274553894) (lf 110512261111943)) (node (lf 24741897609229) (lf 756688303369289752) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 1008906378532192310) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826572574799) (lf 882806691430170636) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9346855575561) (lf 1008895937332641822) (lf 1153025969620500522) (lf 9346855575561)) (node (lf 62126769446959) (lf 7379454321087469649950) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353737) (lf 1144046255204139120) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880243) (lf 8781587005880947834894) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261056275853246472) (lf 1080969474624847936) (lf 140750106279986) (lf 1261056275853246472)) (node (lf 100617327796375) (lf 7600833269868454576168) (lf 100617327796375) (lf 100617327796375)) (node (lf 794717) (lf 78074452492296) (lf 794717) (lf 794717)) (node (lf 3514795) (lf 12617826342) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3539273) (lf 846770199440212004) (lf 4630585349)) (node (lf 26940786663461) (lf 1143993478645399568) (lf 1153052362329145452) (lf 26940786663461)) (node (lf 1630403) (lf 9372026947921477763116) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 12349177868) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885804043) (lf 3506557) (lf 1044936279760633894) (lf 2885804043)) (node (lf 130303739125925) (lf 9371720692151699734552) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 900825486644019264) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080995317913796814) (lf 9002893890470824935436) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97316511015053) (lf 1144006675268616232) (lf 103366442483760) (lf 97316511015053)) (node (lf 97318390276241) (lf 819741997224280094) (lf 97318390276241) (lf 97318390276241)) (node (lf 729171) (lf 14966636582) (lf 729171) (lf 729171)) (node (lf 16577781943) (lf 130851816718356) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595979) (lf 131952334995532) (lf 1044942878038360132) (lf 2080595979)) (node (lf 101717040758936) (lf 7379562412976084877352) (lf 101717040758936) (lf 101717040758936)) (node (lf 141302345441489) (lf 130851011411976) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522833) (lf 134151828045866) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 8707664933691781955620) (lf 13221798021)) (node (lf 128104984289447) (lf 900799095412162576) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486430125394151096454) (lf 1144019866924613678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 9002749775282748817420) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270329483274) (lf 864780748316999696) (lf 1153051258119880742) (lf 9887797121270329483274)) (node (lf 8707655931444491223180) (lf 9371765728147973521432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8191291231262545068174) (lf 1144019866925072448) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510795824) (lf 97866064740366) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134659219) (lf 1080958479508570156) (lf 8560145030894435418160) (lf 10134659219)) (node (lf 450611) (lf 864777994974527518) (lf 450611) (lf 450611)) (node (lf 1827015) (lf 1044957720103157796) (lf 1827015) (lf 1827015)) (node (lf 69826975227967) (lf 846774596413046804) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12617678988) (lf 6198790635077291409424) (lf 140753461772398) (lf 12617678988)) (node (lf 35738356211743) (lf 8265069178910537269288) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892547) (lf 8781415865796572561416) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 114361155321906) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3228009) (lf 140750106165284) (lf 7305658333200028598407)) (node (lf 8560118005452542083208) (lf 1080943083460100112) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 131949449314350) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584194637) (lf 8707628891700623392780) (lf 7584194637) (lf 7584194637))) (node (node (lf 81604190059559036492267526) (lf 107212584878104) (lf 1153019372550635562) (lf 81604190059559036492267526)) (node (lf 61026049810471) (lf 1080947480969445400) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418185) (lf 1080977167783411788) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347121) (lf 846773496498749454) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3691241495) (lf 139651063988270) (lf 8781713125362212110384) (lf 3691241495)) (node (lf 11437260579116744491030) (lf 1144001175227039774) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101272265) (lf 127558315606120) (lf 15101272265) (lf 15101272265)) (node (lf 9408965512754617893054) (lf 96768029491236) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 352291) (lf 711647911062257680) (lf 1071984267280367720) (lf 352291)) (node (lf 140200686117023) (lf 7084369473998944649260) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693605) (lf 140749837500424) (lf 7315693605) (lf 7315693605)) (node (lf 3375413) (lf 15570796648) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 134156257230956) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 7600833256674315042832) (lf 8781695128555888640080) (lf 88859811084653856798556166)) (node (lf 106115557171377) (lf 927836086473424940) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257863) (lf 828740406157099020) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187435657) (lf 3408249) (lf 828759099599880230) (lf 110511187435657)) (node (lf 59926672416805) (lf 8855193843688383250456) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 8265069186607118663734) (lf 15772278987) (lf 15772278987)) (node (lf 110621361578709332567834702) (lf 1071957875780075532) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 44531361898505) (lf 89620801847326) (lf 8781695107665167712298) (lf 44531361898505)) (node (lf 62125695672361) (lf 756691606870229022) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898670280) (lf 122607895642120) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 991349) (lf 9003083042754686468110) (lf 991349) (lf 991349))) (node (node (lf 101715094446217) (lf 1144019866924613667) (lf 9003056040948131495986) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 9371720700947792756776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1040479) (lf 846758102933078024) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 130853024677926) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 9002776810074652622884) (lf 2483200005)) (node (lf 57727649128487) (lf 7600878292670588829712) (lf 57727649128487) (lf 57727649128487)) (node (lf 11953940559313576148996) (lf 100060658843694) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404873) (lf 114358605185036) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624254603) (lf 3408255) (lf 882808892198256678) (lf 13624254603)) (node (lf 103915728511141) (lf 83567984361496) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028331806735) (lf 1080969471202000960) (lf 61028331806735) (lf 61028331806735)) (node (lf 1974385) (lf 8781587004781436207116) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559503) (lf 878301994438541356) (lf 1062950678941237296) (lf 114910844559503)) (node (lf 132503030833297) (lf 1008893184392413214) (lf 132503030833297) (lf 132503030833297)) (node (lf 680007) (lf 1507423) (lf 680007) (lf 680007)) (node (lf 1693419988264583256) (lf 6493992585651732906004) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1269907) (lf 1008919579315667022) (lf 140750643200068) (lf 1269907)) (node (lf 3422904347) (lf 864783495485456424) (lf 3422904347) (lf 3422904347)) (node (lf 140752589668560) (lf 828752500516749320) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473689) (lf 12617908272) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 936849888569327652) (lf 2617319431)) (node (lf 97318121808009) (lf 9371846788543219826704) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 109959216431150) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 846767998806310924) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743115) (lf 1080953530431176720) (lf 828759099868315690) (lf 95117487743115)) (node (lf 26941189349415) (lf 8265006119719660945432) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 109959216463944) (lf 1712209) (lf 1712209)) (node (lf 141303419363565) (lf 114358739402766) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 801725406134829203) (lf 1144008874291871788) (lf 1153025970023153712) (lf 801725406134829203)) (node (lf 133053122240674) (lf 864777997927317534) (lf 133053122240674) (lf 133053122240674)) (node (lf 2023575) (lf 140748629205030) (lf 2023575) (lf 2023575)) (node (lf 14093884494345342271550) (lf 1062950677062189076) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10551960982613777399822) (lf 7084234350616960499728) (lf 1062953978281427006) (lf 10551960982613777399822)) (node (lf 69823350956063) (lf 1080956277599633448) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925283) (lf 7010555456314998652936) (lf 1925283) (lf 1925283)) (node (lf 3227943) (lf 1540280) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666230281) (lf 3195245) (lf 8560226089090658467876) (lf 22541666230281)) (node (lf 3154485291) (lf 6346391613663047041048) (lf 3154485291) (lf 3154485291)) (node (lf 114912455598217) (lf 864791189114060854) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 828759097855049740) (lf 7315497005) (lf 7315497005))) (node (node (lf 87420906365063) (lf 107212585238552) (lf 1062950678538584106) (lf 87420906365063)) (node (lf 34637770711055) (lf 927825094175735832) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 1144037459110920268) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789224625) (lf 1044936278150021134) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282175639) (lf 1008913531129298998) (lf 1153052358302613552) (lf 12282175639)) (node (lf 105015777091763) (lf 9371873817837565493278) (lf 105015777091763) (lf 105015777091763)) (node (lf 761931) (lf 140750239719486) (lf 761931) (lf 761931)) (node (lf 141303419248833) (lf 104464611000356) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1400995) (lf 711647914015047696) (lf 140753461805166) (lf 1400995)) (node (lf 1144019871287656606) (lf 8264961094718503436332) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443580645) (lf 1044938476770623496) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 2097340) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597579) (lf 3227973) (lf 6494001601647080685604) (lf 1597579)) (node (lf 127004935774343) (lf 9371720687753653223440) (lf 1153051260938453072) (lf 127004935774343)) (node (lf 869299194305118384) (lf 1144008871808434220) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781927) (lf 6493920523659648335884) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379382255801213173892) (lf 3506553) (lf 1153018272770555942) (lf 7379382255801213173892)) (node (lf 11068532859376786292748) (lf 6715389545532692463640) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928551710789) (lf 9371954895824997842998) (lf 59928551710789) (lf 59928551710789)) (node (lf 110621361578709332299202606) (lf 882808890453426188) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 44533509398541) (lf 774711505823563816) (lf 1153051258388316202) (lf 44533509398541)) (node (lf 35737416572945) (lf 7084324430306089467934) (lf 35737416572945) (lf 35737416572945)) (node (lf 1080987069898621072) (lf 1004392886252634124) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8523817079) (lf 93468420816916) (lf 8523817079) (lf 8523817079))) (node (node (lf 828746454143238280) (lf 1008916278633300040) (lf 104466222612542) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 92364077383720) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2089183) (lf 93467615510536) (lf 2089183) (lf 2089183)) (node (lf 3293453) (lf 97867943788586) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 846773497975144484) (lf 10000343173)) (node (lf 57727112224777) (lf 9371765723749927010320) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026930679425286276) (lf 100063611633710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 134149814779916) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476885643) (lf 3539327) (lf 140750106181670) (lf 11476885643)) (node (lf 130304812916909) (lf 83570937151512) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929432590) (lf 8855365002464456196160) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913489) (lf 9003074034455920082956) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114910844559497) (lf 878307491996762156) (lf 855787295105073200) (lf 114910844559497)) (node (lf 132504104607889) (lf 7084369466302363254814) (lf 132504104607889) (lf 132504104607889)) (node (lf 974919) (lf 14966833214) (lf 974919) (lf 974919)) (node (lf 17114816747) (lf 1153011674492731412) (lf 17114816747) (lf 17114816747))) (node (node (lf 10403094669) (lf 123156242038880) (lf 140751448506448) (lf 10403094669)) (node (lf 12953559213) (lf 8855337967672552390696) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 6494001586253917896712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 127555160834096) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 1098979475154960420) (lf 10134560903)) (node (lf 128104447385737) (lf 79172890886160) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 131948912148526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 1153012773467504652) (lf 16040943819) (lf 16040943819))) (node (node (lf 11611021453) (lf 878288798956634136) (lf 8707655929791062081578) (lf 11611021453)) (node (lf 34637904994343) (lf 900803493458673688) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523155985) (lf 927851482454802504) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192074417) (lf 17181032462) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220755) (lf 107215269134382) (lf 8560226095687728234544) (lf 1220755)) (node (lf 7852154917) (lf 8265042151815214858270) (lf 7852154917) (lf 7852154917)) (node (lf 8120967257) (lf 1004407182319927344) (lf 8120967257) (lf 8120967257)) (node (lf 141304358953199) (lf 140750106034196) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 105014031999119) (lf 684626316250775568) (lf 1044942878306795588) (lf 105014031999119)) (node (lf 4228243487) (lf 864785690750468140) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 8781442887394336833544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 15570763880) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79790579942186610048679940) (lf 3162479) (lf 1153049058962374692) (lf 79790579942186610048679940)) (node (lf 128654404575394) (lf 7379409281792660979736) (lf 128654404575394) (lf 128654404575394)) (node (lf 128107668971721) (lf 864791192066850870) (lf 128107668971721) (lf 128107668971721)) (node (lf 131957302051044) (lf 8707655913298387664908) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 113810124955783) (lf 878296495940796446) (lf 882808892466692138) (lf 113810124955783)) (node (lf 1450033) (lf 9371954879332323426328) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 8855446074954330406990) (lf 62128917192721) (lf 62128917192721)) (node (lf 8892402629997261095088) (lf 936852086116188174) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282224791) (lf 1144014371850010678) (lf 882806693980307506) (lf 12282224791)) (node (lf 105015777091751) (lf 1080950780041494558) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955020955674) (lf 1099005867393450088) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1157564758318907584) (lf 129753378816036) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 88255274378863047984037892) (lf 7084306408210998558736) (lf 8781695118660283990078) (lf 88255274378863047984037892)) (node (lf 175926223028272) (lf 864785691555921964) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676933) (lf 8781505937789120135176) (lf 15906676933) (lf 15906676933)) (node (lf 3522871) (lf 134153170223166) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p36399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ac4548748a77f100c9dec80d102a22d443087bd10be07542bc85a8a7770f449b8937aa68b4d1445953b9901a10029dbc6a909994ed62cf83ef0ed216240f1538d8b2606c42d38857116a05ac1ef938ca767167c1f79244a71f4e3c3de53b1898e1aba9d7c73f0e7a177a9d6c73d0e254eae3e2938108094ea617a9148a74f3f0c7ce82ef1f114e9640a935103ad4e8e430885ea743058c295539f82a20d5292fd25f03114e760b59360814f11242ac40a5814a0024053539b8afe12ec42888ab10714e6629a85a8a6d34da42035397861e101a9cac1d507be2e129c9c6a10d4a177a9c8c1a7016201740ad53898b2e4e229c7c8b510ad4d662cb9358a71b1ef40ea538b8b420fac0bf81e2a71316a442b88b526b31ef445993588c9705f43255387837a03cc0f047ff90321ffa9c2c4032707217c9c0c86110294dfe42b937d916a22ca9bdc5970e4a0f443a9537982c607229bbc5970e4a0f9c3a953758ac216a29b9c75326e322cc45a880d08054dbe1eb85990b1e1d1c9af88a90a6622ac42c85a8a6db06c42cc816f069e0f6c1dd880311561efc0ea415b82c2056c012536b82fe49129b4c30f17094d9e2cd85b4a6cb49c43a35363915622a29b0c599079206c40ea4369869e0da2413c8ab104d4d7e2cb87470ea64d76454935b915622da9acc1d50a861d4a9abc17303454d563a385a924e349c4454535381d204a29a8c8610f894d3e1a78fc8a69b1cdc9a5c85f10c2227a9a4c403268f1ef49a2c8b510194d0e0bb872d07314d061e78fd8a67f166c344533d837a078a0ffc03b03fd4cee2b58528a673159c0c65337816a4a6a3e9c0810fa6228c3c9461f8c42187c2ac53358e5a1da2979c1f50c424bca987c1f507560e1c2ac8621261d373e2e985d71b9d4cce2eb85cb00c2089a998c89f265f21843dc532d8bea1912995c5f70c894ca62fc84690c8d4c9e2fa8682850707dc05a82b105054c9632d80b5056a0a0a96dd2db0f954c8e2fe8686a64302fc2c5531f8cb609fa98ec5d30d014c6e37585f50c32093c322531988360f0243ec1f910f94c5e32982f5015e09ea98ac619049e4b7a989c0650ab14c4605782ed04f54c3e0368226a61b02ec140530b885612a421c53098fb61f22410c85510414c1e08680c8a60b4b4c3e453038c2a177a980c44900494bfe05680d0886f10ac21b52fd83f200541ac52fb8156044406452f98bee4b1297bc6b70c894bd62b58558a5e701b411452f18e160d5a437c89310dd4bbe32a8680a5db114495c479b914a1e6a975c5fb25794ba645a88948fbf1f7c3c48dfe8f0b1e1400352e78cc6162a194d2cd065148e60f992388f7706343c8c7910f75082e0f985fb04154b9630092e383e6082a970c06d0ab108160f980470586081294cc65103de02b42549298a5bf019c11352dd8f364b6e45287eaa5b3088c11280130b960a1296bc605040f07cc1035299a53209ea96ac035015a12a49578678a52f07cc94b487d82a24a9a3c5c78b10f94b4e45187d28faf07cc027860704151e263c487d690d316fc3c58868a5a319fc967c6570cb2162a966c7d311461fa2965c5df004a08842ef80250e5e4b260c0839ca58f1fa419352c58e161c62961c7d50fbb22943ee52b3848607cc96182090b82170c95952c38012002c11385cb05014b0632d8280a57f1bbc340420d83e6002c10652bd83e6083295dc7db0f314ae6216804f0c0e10fa95bc7630f014ad60f985fb040d1f6e45187daa567089c0098280a56315341ce52af81a24ab643d879f90aa1e7a955c56b0a554aa63ce881f9126207a953c70b06b54a96056829301a14a8e0f98204a54307cc0278607041121e643c87cd91261f3294fc66501820a0a94ec79901a14a6e3308280a53319e443ac7db114621d294bc35506ae00342e2820c8d1315a42d946858d0a170c3444dff83de016417682169bbf22d43de41098bf2190a083c107002604226ebc1f91b9f06dc1ad4dcd80ae183c10b4dc99b9237346eb82f31bbd373616e82d91bfd37266e48dcf05ce373294ac547252706e4060858aa523151c05c80bd0b154a3e05d865b05094a36203928b9132226c408478f866e037c0a3478d913a227c3c6878f10561ee4231854103154a2644e9287911e20aa942c59b0ade14442d9528394fe2a1c3158a888c9703dc93e46498c96170432452818df20d2293fc59b0ad215626ddc237045e36ea93ec1b503c1499e2ce926688d311e42348558a4f719843575251a4a207a4248c1bd0049122e2488549091549e60f98607041949de07392768cbb197c32e858aa4ef29e40758a82a4eb06dc0dc8024a4e706f4061527191562162937c495095d49b624c84d4a4d73de412a8fbaa4d3389412a8e2a8eb3167c2ac87590b1520fe3c7883e8a7b150c29e8752a4cf11142695265888a166c28184cea4c71c441ad46b38cc20a12358c6b30b961ac2930c18d24bf1ef445a87b0a4bb1cb41fc525b8b3206c40eb92598ea6495e3e28861117906a6332858a833f06a42a6819ea4ab02fc1414843903a229442152538c1a194c34d525182f206ec0f4524f8bee190a926c3c524970d3c1b9524981361232923c5670e6d49160da81e2a487164c27f85610b5949062c6859309ea48fe2b085a4816702cc91ec0b70b1548ee2eb85c32473012c106523782a20d6291ac1eb03fd) (ReplayFast.packedGroup 6 0x51362ce84450ab1512e1b19052a8934ba43df53878b424e1aa1cc8af106b218441a5375888649bc22f8827904e20ca3dcc59326ea217c42d88611136227c3da941888c301f42b394390a8614fc0c687b70f72223c430882b113e118439d944788661c5429340f781e603dc01254198ace01f43189418a88b164c2d454438a26025c0d08555091d51062af88a8a87f1c8c39b543d8c621cea9cac16b272950e62b3863128721ce42a0889d113e223c430882b0f721184a1dc1870866056429454398ace01f4318818d26621ce2454c8a90e8d50de44b8732a86b16640b581d4a86705640c35431a78e0632a17c1590a5520a644d8828a85b4f240c3542b8f6a226c4088402a85314cc5465419a8320632a13c173012e06829fbc59727ed509626c8c18a8471ce444a88b3916a165c4598752a8434f1c0c3535b8b2e0f74392875290074d6c4015389a71214d42998b92a83f1a4c5ef541d8abe0f8c9c4541b8e461ce299ac5a107e24cd2412c83710494fc62cc93f0a833150c39c54178886118aa0ac4451801504e2798bfea79f16649e7529b83ee4a6aa08c16b0311503e0628144a81b01dc0c6540b89ea2ffaa04c0e717bd501e0cf81a102ee0eaa9dbc445276d501694387b68f5f20643d75403830e50069e387a8906f22d441b52c186420c7c50d418f83ee4b020c3c18f0a6a061a9ffd37d110d4fee0c493c710214f8e318856300f6110c2728462a787218c9dfc81708112236447888ca74b141493353958e3e2e529b9c599278522a639b8397872e22a29acc599061a039c9d28404a4b3100c9fe8b97a6c6203a5cac3e31727165c92c4b898e2e2c1e2b393be951b165c9b9491f8e2e4d523e2c5930b1e4f8a3decb890f7a166c3e28b970eea16d62b485b48f8b2a345c49395172a1c5c48f93db160e06c42cc87bd0e3e0f8c9ac8753200222d445e877708362254453886117263ee43a287c50d8e075429a8732a72b1ef45c49395172e1dd47fb5395951a2e2448f93db160e0f8c7f44a8d9712247c9ed8b070f7a4e540b4816b151a15c41d1816303454e565c4891f27b62c1c0d88599172a0f0c1f681d5172e1f1438f8861117a1d4a5c8d3310e6d0e5e4558896872b0e542ab83968f7b247c5c48b951722163c2af85930b524f6c58381b110ae22d43de93fb27294ff638b8746a7f72e2448f93bd87464bc292cd25903a94bc60b192f0a72b2a340b59394a5e305dc2b681a297132e249788b07277a2a349a4c16b07924d249b053bda5e22c1c9de8b89172a4fe62b893718792100c4068811116a226c3de889926c214d42a193f8a5e34ef42cd8b89123e05fc92283c307e22e5c2cb937125e14ef65c48b951722164c2af858f0b52215c45a87bd11664ef454692f1273a2c1a978c91f02fe4bc29decb950abe164c2c785a910ae22d4459891f02ee4bc4583856d27794bc62d092f124894ef65c483c9172a157c2c9840310224ef444d854311324fe69fa8736a7ef1c7c1e59372a7e34eac0ea53ef898e041a9a2d34508094bc648f8b9507860fc45cb871f0ea52e1e2cd877727c127ee93a81c6810b02440428024924316840da81e10c9603cc09a815b0341247e5ca891f12422e1c39189fb0e2e0d3c9aa8b9125e22c1c0b783db27d306c49b452f1971e0ebc7f292f11f914d562c9855f0b1e4d529dfc1892662491a9c8c1ab26f14da61b9934187761fe63fc92e99156200a8bec03d01c51fde45a87f69a6f0d3c8be4b8f836a16840b98571248a49f42da840f0826072c9c881c8971b1cdc97487f697174df444a4849916a21242a24b858e4e1cac2ef45b18b36143c2b785b093f72e1c5c48b85160e2e341d893411fce2e3c4fd877107ed27ee5ca8b9313f64a145c586490c563f7a5c7cb87172a2e245c78b8d9a6e2e442cd85710b6a2e1c5c48b85160e16cc5c68b9327ea2e5439193690e6e158c5c58511075627ea9b4c3cf1132226c4089368971b2e3428a850927d134de5c38b89170a2c1c1e7816f0b322e542af93be970b2e1c5c48b8507623f9c69b93f113f61dc49dd8b9693f727ec5c48b9306964e061928fb49a6f2e1c5ca8b89170a2e3e1d88d37151a159c5c8858f0b52217c1e29380902f206440b4b85836a16845c48b87123e24840b9924524fa03949fb85710b6a16cc9f789fb171a2e4c1a5877b064a1d8c3ae8fc3170a162c34984c5171d4fde5ca8b910abe164c2d08173248a0f0c5c4858f270a16a29f7c5a102e649f432580f327dd4fd638a93a0971b135c3b885090a1e2e5c5c78b8d1716165c221849526f612ec9f9c8bb107b223c41e53f1972a2e1c391928517164cfc5ca856309ae14542858b93171e2e3431585950886125439c8895116a20dc25c869317094fbe0ad83ab03454fb603c818ca7d71c5c39b53e993f603a45c753e78e46492a9f2c5930e460f749f1c75326fe16a29f0c5150b6d4f7e08d8fc6a7bb158c3158738a6b30f8c0d89358a7b706d49c545a58aba13e42d253d989f64f5e03c8da8a7ab02cc01253d38a1a134a99ec5a107d64cf402e81e6a67b16841f5938b267a06ec01253d18aba13ec2d35399901a205445a88610f7a217c9cc81d4a79f4dd40b5886303aa1f1e40c87c6a79b0dcc3fdc89b0ff54f2e0c493c990b64f1e44d87b4a78b100c0d8880d116a4d629e1d34903a94e069c08402a783)) (q (ReplayFast.packedGroup 6 0x19bca0f93b789721b3441fc83f11214b6e06d81ce904f117441384ac97bf2f7c5ff505782f200927fccc0317fe16345508c07276e3e4e42c8d41a6c64ff25efcc050d0a1e0c82b4b938e3e1d4a49ec66f0d9d24e62a6927c90932ffc60286850cde36b2314cbff28b63012257c5290a560cae301843e835f1a4c25f4007a67e001a0c2c3db1725001e6018185000e301c230810d045a3f746d4826704b6098404c90071ef63ef45fe8629006e18ac91a92db0655001e6018007030b061458f893b127e3f74795864b02ce057c01283ad02fe4e1a0c2caa10ac205aca218188800f01c45508c030ac211840c28fdd000e2c7c6a08c071806164c2c785a7201a215c3c18837067a12bc7de814917fa039407d8c0117be110c42484bf0e460b9c1718bef1ff20dfc7c941ad81ca074a039c5e92469001e0158aa1030a01c46018561021a1184116893d1272163c2d3900d10ae1e0c6ef86b7067a12bc7de814917fa0cac07280730fda074c0d681af000d51c60bc8156a8831974357541d8bf210fa964c21b2591503ea208732895f0cf442c883310ae20dc2b58641247e123c2458c0117fe11042198495097612bc072940ea7a321549e8941d08661c5429653e5a7ca063293cc04f24f1510e5508c070ace4f969e393e4a88314fc22e541d8c561cea9f2c85b0b594f4e42b85aca7a320a442a862b08ba14fc39c53b78ace16b29ccc49509714e56026843ea71b001c3ce536b899e300299ec03f008614a298fc1812633018c2ac53118cde40220bdc17b00494c2e2ca936aa5b3163ca2052c182fe4cf294cc59327311e362b2878ca4a31684928525b8ae6510a6e6c1b1272936ee0d8941c916b15849c648ab8abe4f92452c2932531228e023927891370f8c92d48998a0a4eda189c3132581224e2ce93d2911f164c9e841ff8be607fa442c1f725b121fe0fb931e90ef07b498848738bda4c2a433c2bf2631218611a8dba903308e46e641d78b32075a109c1ed042516b62c985ac842f07b410b421583da085213dc1ef04f510d62158434887310ac21c44bb8b2a12ea2d5c5930b551d4e2cb875283b716640ed41d38b32074a0ecc59903b11d562cb87548ea3165c3a844c18b2a130225fc595097d12e62ca84b8897b165425e4809903220222bfc8610afd1e1e43087868f5b21843d6482d90c220b2003c893000d2076452881c8f9722943e54865914a21da3f3c88f0fcd1eae44787aa8a8b226c2a24855913622623f9c89b0fe5212e455884a906722ac41947f191561fc23f2c8ab0fc9213645a884c900322d4400480b90162212429c80b10e5208e4058822908f2154423479590aa1e522dfc8a30b7d1e16451878490a3228c43f47a391461e8a2dfc8650b7d213e43385be8aff214c2bf484d909e15fa425c8510afd151642585448f0f21342a240078f0e001a5cac1b1172908660f682188b4b164c2d2546f8bee1c62a36c16f03ab16640ea546b8ac2169e2c985a6a8d3006c1ad54678e16054c1bd8358a8cb06d4a31c17303c51d5e2cb8756a84f1c8c92353e18ae6509a9cfc1f9273d4c5e0f79316a61b07dc98652df83ea4b7a99bc1f7266d192e2d0864aa4fb168493e528f83ee4a3a953c1f9254d49b62ce926ca4c707e493146b383ee1aca92ac1f724a908260f98208845307d4114422b83ea08aa13ec1f704f916de2cd85b68b67166c2d9422783ea089a112c1f50449088e0fa8222893b10c424e443f885a10fa267c59d099d16e62cd85b8889f10bc227428583ee0a1213fc1f704fd0a060fb828089a3167426844cd8b3a1332269c59d09a513562ce84d48edf167c3b747678b3e1d9a3b5c59f0ed50d6e0fc835a86b307e41ac435583f20d521abc1f906ad48de0fc923683cf16840f341e18b4207820f1c5a103c507962d081e48ed3167c3b4476d8b3e1db29d6c72727594c960fb9324a62b07d498a529f83ee4a7a959c2a3256520ae012815b0b5305c40d0446188c216a2344c59b27c1118655087bd180e1184a2f8a1100ee51840528db128be2844a308bfd0c62159c2cd877118121c7c39c889d111e20ac9f18c010a121a22a30c59b0ade143c2d9545f8b361454344446188c216d62cd85b488c3301c3de8c050c5a2a842308a11069601dc191945f014a19246ee545f8ace166c2b785af1132226c44585b317fe135c33786d28b5f1c5c39d44618f7a4a145fe8649180e301431684610b5e401c2778bfe88c34a145fe87bd180a18b42308aa0a8bb05640e341e98b4207a2a04c0e50b3e502458f81b507e205fc0f452458b424912a2dc68528af19bc7f054558b42192c06a812d004a05e493e541589e619bc90f536b83a615f425d523f888a141c24750578cde4062412c82508bd217e2b08593031a4f2491f47bb8f76218a2d4c3b30b511ee65c587368f6b167c1f8936a8b531ef45508c07180616a42b58bfd0b1e1ee22d4caa1180e300ca2a94570f06163c38b87bd0ac2164c2d4885f10b6218444d889f0f6a1cdc39d85430c4a06240c6815900e201dc11f852914222ffc950851320ae123c26d9414a8af515c60354598b1e1c7ca2054578f7a163c2b085930b52217c42d88611136227c3da87170e6e1cec2a18189031a056411f852925424182a2ac7bd1542301c5fe863108c1514e06d8167038d51460e481cb02ce057ca27c0d50049) (q (ReplayFast.packedGroup 6 0x436c14a8e68a51f0b2c94782d4a1d30f6413b90e8aabf1904289848a91531c5c454555d8e2e5162455c58f1155555eaab955f2aba4362aafc289052a399aaaec28f1cf1555e81f9557205d556e1448297220955661489146aaaf0a2c72455558096554e30292bcaaa30f741f083e3165d497e0b5925f2869553e3928accaa9b1fec45c935aaa974dfc2d3447f82de05b4544446d88fe11b42ac46178c2e18542ac554983de0a240ff5547a3f2463c1af906eaa6754cc7fa48b39166169aaa2c601058e4af2aa1c85527d555060b68188aa7f3fa42098ff68f731c5c3dc8752aa7b4e8c2d3553b8e6e4d2e9a585a6959f1c7c3918aceaa73159c42a93c70e72150c0c452378e1e48daa9bc16b169154cea998fcaaa6b14242db553386be3dd2a96d52d115d54c620c93668fff1ffc45f47ef86d24d6c9be87eeaa5f0f749f3552da65e0622a95c56f26cd54a69ad83dd279b05b41a78725279a22e2a93c7dd0fd554967098d8f02363b32a91c4450a0a123aa90c4ff0b55547e21e8167267554763c5867890eb19e443a827a916722cc42b551ba6c61efaa8cc00b013d545e3488756aa2b0c4434886d0aa2702ec01255118c1a16faa87d499097d54361f08752aa1702d414055098862162a210c3a106761082a80c3e92a01541e35484ccaa0b1aa43b655038622039c094548580f218aca42549787c2525aa80c0e703b153fe1ef81d6a71306c41f19388a9fb1804a7dc0472579213e4278821086953e603b94d9113e53de997818ca9eb4aa421a54f38246074c06281ab039953c607481d2a9df0fb49d78768980b06c460254ed8412002411354eb847644f2a74c717284d2ff641187d08c5317fc21f4007800e058c314493b837a03f40f04629800e24ec2b885290a56180c2cd8bfd0c524a1421e80e3180602caa73c44f0ab106160b78184a9cb229c3a1525b81d2504a5efc83511791e1e39185af8b5e1e1c44f4b1f8bee493c508c5cd0e3124fe1dd8809901222c249dc007163e28445ef8007127624fc92d536ba746511292dc09b0c8215b40b1933b0a56022c92d81a10c0610f493a85512816300e384871898034cf45ff4a119422001c58fc56d02c62c7a5ffc1630ada12ba58fc52b0a52180c5fe4a11800e15b40b1852b0e2a14a4601858f127624fc21e8bff1802067c0d194d700e2023423b846b02e6284493a8b1f09ea071c3a3936b0f5e22c2600c0070ada058c5ff8529087a300c49d893f29ca025c046847708d60654508927509ea071c07180b7016207842678b1f180203a476b54e5800e15b4a71c163280d538655081cca9bf154c24754dd82ee069aa6dc4450999022e045817503415366316873aa81f2154414940ea9af025c0cf54d58d521d9aa69c495109953462a585570341533e07481d6a99b110c9cc54cb81f20092a64c6312835531e04a819ea98b05cc9c3864b02b5530e04a81a6a98312fc08a86d0a97f1c943a954bd82e649f29b5ca11018a038c09180b701624daaa5dc83d10b952e60b981a6a6d703a49b554b787b651b60d8946c905705d441554b58d1e12fc25e85410afa074aa59c68f29631d4429f84bea95f0f6c9f3492182e62482a53c06104d5522e1f881e2a81714a40e38049291d302641e88bb0ead301e074889a980b0f8ca1a4bfd8c5214a4550c049087d21262cb816d0e4a1e1c45e875088c3522c45d400788c22124602800714222a84601946117fa13c45ff4aa1800e502c508484989ae001c50884ff09fa300ca538bfc88c32a842308567180d1e3625c93f30ea11186230878d1092300c2b49367180e1dc45ff871718121644a55c71f115151ee9b18746a8134cf413948499542163c603871729611e36230800714222a8403c8bfd28c2300c2c785a710b24d8c9fe8c0688c311842c88bfe88c352bc6028aa108c22ff44248159180e18ac3c685ae97df4f1c9854849800e51ec314c3c1039d1186a59856926ce4cfca5594af180a001c50884611542140c5ff868510923004337848308ee1254807933b02b2301c3bd947f0c52061c5f782610f623f0441b94090d8212f2a59d4ab295e2a846018c072963169c42d88550e6e150c42f54af97be2a840038a1100f22ff42b58c05127624fc2cd936717fe1a14337877b0c520eb439694091db6029ca57816702be49d401280b10782072aa57d33b087a27eca56c0b101c552ae38b8c06a9531414a3c54a78ade16caa52c17f24f9528e4148462a8f751ec42454a18aca1c54296843328fb51f422f549f843a1cbc311549d8e5a0fc43b7418583620612a4dc05d013d524638f9490a93320f43e140a780ca029aa4bc6910ea952560c494938a861cdaa48c68f0ea1523e05980e2a91b193c2f186330cf22194436548b907a12f2a44c71f0ea1521e07383e903b2495c3a95485a8ee4cc4a0d5483807e027aa40c0bb25354c2e3e0883b261551fea3b9331284d51f62a0818ca8f700f40718013013d50be38a942e89971974265849ca8f31114267547782da0632a3ac71f0f89504e22184baa47f17f43404007800e135c99f923e82f706040bd523f800e300c5ff84ed17fa118404c94130c82136c600856b247d504e601800728263012a39d37f2889510e2df8798a83f1fdc9f34ff9897e4fcc3aa4007800e3fe428a8c050a222ff4603862b0a1630042218bff092a) (ReplayFast.packedGroup 6 0x5a4612c967aad1f05dc2ac468385521a0ab46cf2306be3c6ab45c0f50932133a49ec4f71279285eb458be501ce285ab45c0ed01d22832b44c0090026038a689d6731a255a1e5238cb52c5713c46554d6f9ade0f7cb1554ed8c32090c2fd94ecac57167c2d08d6f07b258ac5a5568587be2cb2b40c27d04fe002cb40481983da2062b41c13906813456030809c9a27344c68a55d9808e5762b40c5c3041159f6b3e8d2cacff02d413e567d9a660a24698567b8bf6011c10456799a5a350c14b8d32acef01840a156759aba0a646b843fb86fe0feab39c619044959c630c837f044959be9828212acdb06c4a1a566b8bf6097c020820880ff1f3c3ca807eac2f02043ca87ce9a9f0a2cb0b4d198b3e166c3be4d139a26346411d8d4e9a2708f468956698c323586373932c9a2b352468a823f1ac1599e1ed8b58914b17b4452566580c208a2b31c65104f55986b2783e10b3e16841ef8b589a270904689565f8c3a0892b2ec0670445593e1e3964eacb7311c0748a22acb3193c33c564f8b3e16841e483cb167935be2cf85a12c562cf41ed8c409aa71864b274d179ade352c6ae822d045e08ec6a996531a2d595e0308226acab0184111565380c2594630c8226830b1c940c2564dac9a1f3ab27c2270032177ab26c79f0191592e2cf85a116620f8c627564980ae58b2b23c5c30509591612680612c87187411356418b3e16841fc563f80ae0862b1ec59d0b4258ee0868106ac7316742cf86b0ac6f194c13d56358d8258ce3068632ac63016417d962cac5f2e9c1f18b08ac5b184410b562b8b425542b14c0b10205589e37086b0ac4b02ec3595623842e481e319915590a61f62890c61d25bd35be6b78d5d047a352a886c57126cd0b9e173915521c20bcc8ba4371a0be471411e913a85cf0b9c90382dd22190b9e16c82e722410dbe1b8854306dd588611e823f1ba5032e01a84352552032ab0fc2892c3b00b491a561b8c020abc34356198bde585443cc8790cf1585e056960ea763195430e86d9276158560199234ac274ae421f804304e5584623b92b8ac1f194c16e83272a4e09ea966c05925994b7619392dd01994b3630782e1064e4b3410b560d815a0b5c13d560b81be073ab04c6950ea9581e22184e10975493e2e6924e99bb337466a84e119dd334627984e709f2334266ec4db09da3372b02c6550cfd580e02f81912bc55806353844b099949ce07e9272abff157427085a6abfb15742d655fb8a6215042d3938f03a957e60bf83eb03cd57de2b1862b281d57d645d88bd107a4e8c25c85310b4d57ce2b6809102ca0682af8c1630ada14a4295860328a6071c06a843f012e20ac0d055ef9cf240fc14d9146abdb09fc14280b505a911f602185f908fa10faaf5c65b0c020abc34155e98c5a18ac5de55e7a02a3f0c363901097171c7c5c555e582c614a26dfc88d10b936d622886429b6736d411e8237048236ca6dacdb5047e08cc6df501fabca45326dad01f1b69579683782951d51578e01f80a2a103578c8408e6705223922840c2932101578e7529069051e4412af0c55f09e654eaaefc233046e40faaeec6d52659576e4e0862b134157663008208a1030a6c8175047808e4a8a81bd03721020a348234e4f9c9e420414c90469ed30d7c7b455d7876a3ec2aead2550b154d2e887915705120a341459073240a55147555129a6961ce2876c66104fd407e11c901e9f4b09dc1ef8fa4a09f095c951503b869e2d22815d02b207644a4144904ea0770a34148903aa05743b486a82972055461630092389e9b46147a683632095553e3008206959f1d34567954eaba716342d355d18b1a13cc2d355cf81fe03f401255cd822a3b7aae5c04b009e14a2ae4c22b0e5618743b755c78d521434380542f90aa4f1ca1755238ad6548aae2c567031152162b39484a85f159ca179426ab871644ae1446588661192a17d42f0311570e3378569267e135c24a9491116e20cc9b184ad288e1d0a5efc4950d1e12c45ef8750ab831c2cadfc5fd0e3156f61ab87110e1e1da2addc7190c0614a25c5c73717161d42adcc61f045556de2aa817d099e56d624c8024ab67196424e55b18ad6123aad7c2e11f2d56b63b983ef084956ae02280490a514b6e0b392daab5306d40e540f7ab0203daad3d27528a103de07b8491ab02079c0f2817d092156965c2876cab474914ac081b50a9a05f40f281c70a5202c40248024ab4306e40db959f8126021c0125545808e5512acec0b10209566e93c826cab331584a225597828e0524a2ac0db28a9565604c8148ab27214c3e85591845609b2ac7c44d01f2133aac6c5e9246a4c1410b555f8132557aac5c3552a5f3f2c793835d1ee91ffe9ad87ff2a5d562639188a8ab0f3f2c20c8fd4ab0b1c943e2544f81b6513aac1cbfd086951c60dd94708e971cdc1cb874aab0305e4922557f836a07229a6d34d288955f614a829b1e9155ee319957981021e54438557789b612f624a84bc8ffb52bc3fe94b6aa6f05b4a9b505782fa415a9dac77526ce152c2a693b4aaeb19bc3a455738ace01e4a3b54af82de52baab8c1b72adf12742c5556d869e0f6c8c447fda6a21ff2a87d50f03b555ae0db81c8aad31644454556781be0b52ab2c58f1151558e2bf88aeaac31cfc3b75193a446464c1af907aa1b71f343ce50318cee1d22734c2772062)))) (q (q (ReplayFast.packedGroup 6 0x53a468587ff0a6a1ee2a74cc870e4606d4b728173276651941e193e10abe1c5c39b8895113e4df49d18b932ba613d45384c8782e64ecc9ed94650786326c4bc897b194616342af871f116613b427a8c8714765316a6293e0a69b2e349a68ad9198a5acc656975b18fa157c2c684ed0b4e216c42a94e8aeb732b42c684ed02fe578492256b3971a4d34662855f0b1a5accac48c7cad672e349a68cc50b1a2b64b5981592eb31c5ca2c56b38abe16342d0944510b62154955933b0e2a180c39b871b0e3e33341f88c032d661dbaaf0c55f07860fc4af08cccaeaf1c8cab4575582da1ffaba9c7230abe55a2b9fcf930b4d5b7638f8ca2a69b4d3457d871727b6326cb9f9426a69b1c5c9a6414f836a053c922534d8abe16349a681592dba1c8c39b88972e6b1fc4b9a574581f649f2b9ac15906d1053e0f280b1029d5b769ed8acb28b3157ca22885b10aa4f1ca4a534d8abe4d34a07c7232e7e1cda9a6d3db12f225eca2c95a307de328a5c6d735171a33142af858d16aa5ca49a68c7d02ee5b7465684ed0b4e216caf2856d02c62ffc219933d281e069431883a517695b76b6e8ccd0e3e157c62587c4adbb05dc2cf872d2db94d365c697352e5233149a6855f0b1a32b427685a710b64fd642a943ea69b5cd42b993f50e462e34662855f0b1a4d32b9acb8d15b22e34b9a8cc498970fa46254b8dae8a2e345bc973f2ea64ef45a3573fae7e225aba9c7230abe4faa5c6d3bd171a1ff464d4b8d8abe5d3cb9d88af2746574c27a8b8d02c6157cb9d88af2746574c26b95e50ada4e84b4f86030e32176caf881b70372070c042814b082e067a5c6c71717195d46222968aae9f058c0e795e50ada4e84b4f93790092180c5ff87192d9a176c93a574dad9a49d2ba2d74516f25cd4543574b8c0a1c62b9ac5670b225cd2ba2d7372e8a2bea964c3a125915d162c893fd114e377cba2966cae93134426a84450a3d5d1eb0295610cfd5d161ef8c68ae875cecba0c8a707c64df45c9573fa6c65ceab9ec56b28995cee2c893fcae731c8c9f557378b22157cb9acf9328895cce030822aae634d8cb97c5910cee1d0ab96d2b90a592e365c68a3aae5713b452957298e2a5c9e2b693a0ae4b09dc1de57238b1a5662b90d4112e3f4f24acc571d82c62ffcb8dd33d03415c6638b96fb2e2f0e5c39a4813861e0f1c34984010da222344095715861e0c6c54e57138636101a5cac16b17295c460d8961eae1f0f54b7b4b97880220fe5cb8744897b1a4c25e883f0d9d5c3627b8693097a20fc49e44bd8d2612f2b85cb9708094eae07383d327560762b84c31306321ef2b83c49501d2074cb82d49909755c0e190831b0f795c065cb8408adff06c41e493f0adfb057c0b38024adf71c5c3378744adf30f2cb7bd3452d6d5bd631c863f275d5bce391871f19015bc60dc80d90395462e8eb9105076a462aab8c01b2ae116a62c685a481bb035c06e802482bb15b40ae85a8addf5bbc8b686e922e55bbe37986ed22cd20ae2a6882aaddb113428b56eb9d860d7c745511da36e47342548e9aa06f40dcb75829705124472b75d17105224382b74c5c30b96191ab73c17102ad388e2c481c69c3f06e424c80c29c3b388c70e82971c3d59861e49660adcb15b4b6556e380ba00f405056e18ae606840d1809b07555b76b6e92f4adbf15ccaf2816308ee0682b6ec5732bca058c23581a094c713dc27984dd14c55b6e45b92e907755b669b385b30a1e1dea39ac7350a661ceab6bc71f0b221c5c9af56d58d1e1d5c9f9d3f3097952be0d8884c971b1c8c5c694aeada757949d095f306555b460bb80952d9f0e940d356cd82ea02340d056cbabca058c9d08603038e56ac21f54798a0e51e2b64c66f0c5613bc24a8443276d5b1e2b785030b655b1638b94aaad8715342d956c18a565ae438a84330e764a2422e55958a265652b5fc50b0b6615242a684cf2d7b161c0f0414f82fa053c0125661878a0f2c5a54d5383ea354ab0cc29b2c314b3611b92ccaaeb1644aba540d8ace5032a3fc56728fd592e2b394d8ac3f0f4c9ac46838cb61a0ab06d6612c953376145960c99a3334466e561b8cb6586aaeec23b2c3d55661449558a837159ca0d54778ace51da309c6132bb949ce24c9272a09f010482756bb817609f2a45c17f291522662cf889883ff07ac0ff4873806a21cab5cc5690a515ade1e58b92ab6b134c268844d2b691cae3958727275e4e4c3b556b5888612e2b59c17f036a07a4265c58b017a132ab58c173034e4e1c042569d885a17642e3969cac0f1254b0356af86665aba734c3df1cd15abe1df80df05a15a86216842f0b9e171c2b596a0aacf0cccab356ad8de6052ab55c6ed0cfd5aa645b96a7a6c61d0a5efc4dd17bd5a962b48526abb710c42ea842f0b9e142caed56a3885a10bc2e785c70ade1444b50c48709120264322569f885a17642e3856d2d3b1c64293569b8e82162a90bcf932bf9485690a915f0d7a485aaf0c71f1165576e35684cca0871ab426a502584ae08226e2c58d2bc136ceaed89bc90c336cc8218861204a08ec6e241d587c61d4c2a181d490bf01dc42f5699ad2e43dc14b90d6ad2f0a241489136a49315cc216842f0c824922b47c72d2d1d533e1f194ceabcb15b4af256959cee3a541468e64ad2710c42179506a137144c04e50439b66377482182312135) (q (ReplayFast.packedGroup 6 0x4b8c1d08b0728f150062b384d702b2031406f8b0728f20e84a005759aece5dacaaa976d039606e414095572eb15db62cd81bf0166162c071850b09395dae2e185d30e315c5ebb59716a80305ac5ec8c7114e2039c03b818b2802048abb5c3bf1fad5da6a5595beae2f0ff40e884210b6a1ddc3ba871502b25c5c33b8aab185e2c1e0b5871f160d5d9e38487410b86300ab6ec05d0139562e38b8fe4aaa31c8c38f8bacaa7b1c8cb6e4deda382416c11f8deca49f17341134a97a26e470436091c889670a9ca6540a7814e493c2cd85690b6a4cfc29596b90eea135c38a84330c062a5ca9881cf03920314ad58aa108ce54f433784b2a9e305aca78553dad3a54f42c881d10e325d942ed87070ace49d42ac818128f255443dc54798ffa328a54bc5690a565ae4301933f0b6a1dd4b4e859b2a7a51e4ac581cf039256ac550847708ce11d454b44b38b2212cca1c8742952f073c0dc80e3036e180ca9e8719254e176c38392750ab201aca2b8a97057254babb2d74116052a5e13887d710c22a5c6e68bd8ab1716d43ba953d077e562c33786772eb35d0c617558b8ad214acb5c953d1fc251e630194ab0e310e361c6838b0ab1493e1fe81d115ea19bca3c924f2a7a562c80c573b8e5a1db2a72d4af29c95aa6b548b92ae6f0b04342558ba95657a433f87190cb2195c29592ab0a5a151c95c858b1bae551aa3cd24f28f2104ca9e877907fa074457a866f2b163fc2a3cd53d28f21de2ac5d5e90cfe1cfcac555e98bfa17fc296558ba9561c64b02852b0a961dbaa55c5c50ba619faa3cd24f039e54f41fe81d115ea516c0e481b70cde3f8416082c7083e0fb4ac5524f87fa074457a866f2a7a0efc34290192a7a0efc1fe81d115ea1064a2d40a7aa7a164405385690b6a4cfc29596b9250a1dd426b850b0e2a10cc30192b90e3210fc92792db0086106c20c827328f219bc3a288af115a20d442a95f7095a1254570964b177551e62c8973b115a2154a3c9743160551e62b394ab0e6a33a43188bd8814f54f4b05868507fa074457a866f203254f43bc859f2bd24aac99d856b2a3e10ec2168719180617342ed85d30e0e5cdc20c84130392569c3b78587014e51e435757178d0a3f82af4c3fd03a22bd4337953d2c161a142c89737083257a43fe9716aea7158c3a555e98c9257a48f657178742321438b93fd0c565c5ab9bd53d07fa074457a960b28b554f61fe81d10d6e1084a96c7770b6952be2cc94aea69b57942b693a10c065a7c19f974f0e32176caf881b70372070c04281a1029605040ba850d021510865c6842115ea54b4ba9973714f654f4545871f0b1a4ff4453937d26995cde0ac858d2eb154b654281590b22159c45493fd0a8654b2b96c4db2ba52bd63fe8af4ad67180495e4b898e462e2257ad73715e9532e05a80e29aef43b4b5940f581ea532a57ac599171a5cb4564974315fe1dcc1f6872d0eda06c455d868b0d5216441ef8af51aee1254076884b0f7e20e40ed854109815d8e29a87b8ae5b5cb421057618c0a4b8abafd741193d1ee638f87b8ae5b0564b965757882e3f9ab96c59129e7159c9fe88af265e5042210c91f084253cc54295c78ace5d5aaddc3d9166d53ce3fe8420a9534aacb964c978f824f1ca06457fa55610fc2964421923e2e342108b45150a159c2c8871727fa22a4a5588a70e3614fc5be883707da1dcc3b6868b0d52325c5b88b5f09b24e62210c91f084215fc5644cdb81ce226a2bfc5910b322e34ba18aff07da1dcc396876d0d522aec0d893fd15ea0f7c45384951aee2132210c91f171a159c2c8857f08420cfcb058cdb0e2e52ac0d88c6d07be5d8266dc5910b320fb43b9872d0eda109c35483a1192e1c5c3a388a7115a215439b87350a7206c44268495179e18c466d4d0187da1dcc21244218b22340421083bf29520fb43b9872d0eda43b4a798a19145209dc1ef910ea9e716440b585670e2e1d1c45388af1bbe4cbc0c680792eba314aa54c16b1b9a159c672975f14d91086680842129521c7c2b394f314520fa43dc54f38e3e05ac2b3948718a601e438b8b91031953beadd852aa95305ac2b38ce514da13c403c818d0f621edc6ef87ab29e6039c636442187da1dcc396876d08421aa40528519020e52a451483df23b552a66fe91eb022e3c1a680cdcd192e06c42c8816b0ace16649fe88a9114e14e46ef884d03a6124c24a80e52952340264bc56b25564cec21d969d29dd15fe2c885670b321c5c2bf833f2c162fdc33b94ab0e961d1464f8539114e22b43b988550e6a18940d8884d092a571c64b457f8b2205ac2b38a390afe3214bafc079031a35043d9457f8e2e16442b385992956327c0d893fd11525d7c45785390afd5d862c88c2b077a31b2bafc493092a226464b5365a6ca169a404c80904e5582e1df960aaebb0f7cb365567877e559aa9ec55f0b1a0fb43b9872d0eda1aa438b87472a7a2a0aa77d4ef0e3154f645784db2a795d6e0bd944cae831c5cba08746ad670f7c9a554d58ee65352a77c7290bb617343b994eeabc34d94a2243bda06209dc1de54e983ee0b32a53c67b0bbd4ac62a592b09013529c04f43bd90120ef29a6d50d14f1321e33b80c709612e365c6934d190e33140b1858d28ca05cc0da94e92bc25b84b7254e989da13d465693e11491321e0b18c870e4605cc9d994650786) (ReplayFast.packedGroup 6 0x275c27881b10b2216640e88ab301ce195c56e87712f462b540838495088634949cd46578cae275a335c5bf2f7a4a1456885630cd55ef634497bcafaf1a141a3866f1f815f561a39136afa744bc15390f0afa30dec2ac57cf88064dcc40785791a815f362b4852aa60310bc98057cb8bfe0b3225ec4f7062212f2bb2c77b2ec95f262b495ab2ed95f1e1a38fc0adb315bcb6c57c584c60ecaa23c85510521ceca23845caf8703640bd5701ae025bea2dfd3490b7d5ed63159718af471dc4a9a45378b3214daa72c72d0ecd14de24a80e909be5c1c0e9853710961efa932c3df189d31e6396859b289a1114281818102f616e493a84990b161d6c26646758ee216c22dfc5bf0ce9266621987152d49265e2b380790c56063499887348ceb15a4b4e859102d6159c2cd81b12b124ff445488a7115e1c6c29c8ddf295e4cbca1a81d3092612540c4818d07be03940ac96b90a56180c60187190b16176c33a951f24ca49d4bda8c788ceb288c03c8c428b7f16fc34485670cd74cfc285859129ca19bc65f93fd2f4622a22dfc7172f7a5f0c337866b0cea1c5c2c8816b0ace5d0c9fe88a9132e266452688af115a1c8438e932f10aa16fc0c6940d0e7621ac03c8632af8716440b585670e961d0c29c871f114e22bc5268ddf295e4cbc0d881d3092612540c680e5198601e49328cb0af83142c99f54e5a50a4cfc28587170b221d2c3a28539115a215439d97c1092a5392be0ccbf0c5632a2bdfc28920dd5ef62da97bba67e14543bd46898ee21a22bdcc59120611f4e40c80570fa520fe41f8402af6f4f0440757adaf5a0092bdac18129e50ef62c883bcaf670f4c1e78c3aa7570c349d557b18b224962bd7c7230ace203440887f710aa4f1c1b9942706c20622bd6c17b0436021c07c844d00dd5eae35995310372162abd3c495106e213429b9398acdb0214b3680852f4d5ea62e485db0e315e9e1e497a6acdb1644b3657a787be3122bd2c285059d5e8e24a8539295e229abd0c01504360604953839eacdb1c5c92c8ad72cda546c3a34a118b8228429a6c33726995d6e2b5933b255610ecb4e976b0e32300c2ed87072a3e5d6c0dc92752f3f05eca79575baa3e15ac0e3858b01665d6c24e5799a0a645ec1ae8f52927f24fc3a3534d859e1bb40a540a78b8e176438c4085814e0214886934d2f315e76115844b0c3a1352bccc1632f315e6e30f8228af3315c42d9819f2f3211dcaf25799af264432b4dc5d90baa10c4b4d57978b8e173c32157958c2e190a821c5cf085e17542189042aebf07f482a54d78012038aa6ac4d50dc2133aa05c0b11a5701740804a17873a0e54394835a810b029cba78085014e285ca6a95e50ada4e84301871918061c1ca05840b0ed234aaa05d5e50ada4e84301969f02c6067c0d180430aa205d4a054085814e5d3c05395e502c6285ca6a856d2742180cb4f87191806176c38395f1036e06e404281a1033e20ac205951f0ed25d7aa6ad5e50ada4e8430181632d3e1de4bc9859f2a3e5b349a694d72e9e502e1df87191806176cbca534d88325d3a50bc0a72e9e029c0b181d1269a5e5c69595e50ada4e8430183bf0e325dac60187070d0e1da4a6a840b142d34ae053974f014e15b40b1975f2d9a547cbc895e52742180cb4f83bf2ece1f5c38c85db0e1649d4a058d511a560d746b4575f8b22029c2b6971d02ee1ff4baf579782c615b43b997932a3e5b34ba795e50ada4e8430181632d3e0efc20c97670e32068c2ed85512f2b49d4a05579382c657945ff974f008610640cf579182c657941d3819f0136010c5ff578f8db21d9abc6c0791b615e2e38f83e328455e2602592e2af0f120c3245785836e0d62bc1c0b102015e062e185c50e815dfe0a8835aa9c314b495595e929c15df629692ab039e57a4550577b8ace2e44aa35779aaaa5dde95c96a4aeeb05aca435773ad4a5dc638387190b821cc2bb7c223044a01ac30f576d8ad214ac19596b8aeb311dc99e843ea38b472c89d86c723895aa60df858aaa8f159c0b5818aaa63030414254f388924bd298ec5c5263951e694f858aa8b707cc0fb82caa83b0e841394cdb877e1a1264fc3e307b6327a32bc71f19b515fe2a5854d073510a6af4857e883f10a420f83ed0ef1029e38b80a685cf11d4a0e40a7814e0b9ca3c4421898a162a173d45b08420b9c2b495310cde3fc2173c5b5082610742b495310eea166c33786b70b221a14bb496a50bfe1964b02867f0cb6195c173858b037e373c16587d7074253ccab68c40a8b7551ca2d84210cde4692aa3c4210d6e5da47f246598bfe196433f54f387c65aa2a2dc421077e1adca2d5479814e057c0b384210cde1644a3c975929e65db435b976f0d6e48c4a55835b25ca551abb7d76923e95db635b83bf2ecb1a1480c5759a8f2029c0af84210cde1adc2c887790832104cbac94f3075e1cb435b901729565d1c1ad86012a6553ce0ac94f2aeb3029c21086b728f2106433797691fe153ce1d087fd29e62b22b8bd6af2de20a12a3ccfe5014e108435b866f28f1573632d867ea8f35da47f054018bee28443224b079b6257347e34421960e0ff40e884210ad25004a9887171fe95006583958a942f074408391cd1df619dc50b4b0787fa074421085b52e2e10742b495310eee5da43ba933f02ce1c540ac85912eca5d64a0082d50c0a))) (q (ReplayFast.packedGroup 6 0x107c4458091088206b41d187fd191d107e445841f012306b4ba685a5035a5f9c38b858f074e0e8caf297270ada2bd4ba78bff2f265c7495c8603142216240e1840b082e002404885570c8e08a40a5876910c2135caa8953a8e6721543994af5ae9a5b922d2c1ad0b1e157caf297270ada5d34301832b2da65f9c550809125b605dc1e083ab065e052c26b973e883f110465a41ad883e16940d68aec8b4b107c57a81ad0b49498633883969cd3161c0e548ed80ba051a2d2c58f0abe4ff4ba087172fea22bc4568af3274621541f6872d0b4e135c2d28adf24c21cb41f6859f11de23b4bad951f2fd6004c06a95a7077e39a2930c33f06722bbca6c8a929cd32a94a8f814b028e0264b5d92a31cd22ada2d2c5a52bfe2bbc57587732a09107e5618af5035a107a838c3df0d26543a6bbc6692d2a0a4c14c90d6883f159c3fe8c8f24c2059c9a58cf70b3e0fb43968d7719ea107c199833918ba30643428bc725460f7c33881fd20e1107e67a81590e2e159c20f8c190ce21d1445788ad265e1fcc42a954706d61cd4a6c807103f61894a0e8bc6883f33d40ac89ad13560efcb78841f2fd60e846698bc72f7a01f444f932f2a8d35de39683ed067e34043b983bf0eda30646bb8c5ca6970f8c3dc52618ffa323c38b960b1832498467a86710e8a22b442a87350e6e18ac38f8cd319ee167cbad526198321ff46478717067e49843dc8cf707da1dcc905934b2ed609fa930c3df18b906be22181ae83a705ac93081d295eb06b44458ad3111606b465a8ac38b1e3e4cacc41ad835a59b42af8591111607445618af4ae47157c2c88ac389e6169c42c853ba6c65bea0d6d66d0abe1644445853b035a5624561453bacda157c2c8888b035a06c4ba193fd15ba229c457872d1bbe4e8c2d384f309da136c5c68ad115aa111444c86a9092616143b78893295e0f0c072853b03b506b6b36855f11165c8c42d93c710ae377c42c816b2e4206340ac80713012001c06f81ad038e0ecc0d58fe703a61e0c0728337028160269b197b8835b037c19781c7028206ac0d6531380d24c4a9e7c58f279d601e37a8782ae43163cb9054c98ac65322b84c8ad0e895c0e9568678aa730564a9c4a07902e1012189c3132e125c0c50354cf8362533ac02c3190809600e9979338b00302cc24e57ffae222adabfec6710e895fee04c814a9333019c080443d895a26643a14051887a4cf4ad595cb00a1533626c94ccaff3157cbe757f78c621cd21cbc3970e895fd63fe8ac6afe74a3439a44bf907612fabf8d7f119aa18c45e457f18c5a18ac5dc57efae161d1abf6c25b04095faea8f979f2df95f6e2bb93fcaf9f163ca2256f38b1e54ee2af953aa933162c32e849ca77f4efc450488b8e2e5f6a368c88b0da1524e38b840310222154be793f98a6a524a92dc0df078120ae7e38db104763e1232bc3251441166629a925a8a5f18ac2b18855288e14fc9ee40858cae52642b881632bca16cc29586032eb206840bb871508664fe426b910d010a20acb6581ab0a5e1664b7995f7115a55d2b79c7fd18e916663fe8c7c8a5f16643b885092de616443a388a7115a215439b852f0ac6213424a8ca8905715c40b195e50b6614ac3019759085a547c2b881a102ea166c41557e98ac618acbc555919af616ba9fcd49927f2195a91ec32f2b2120ae60187190bb649d4415923d13f55f9eaf28bff02c6010c0cf57b38c5a18ac5d754cb861a314aa4cc6572e525f6c2204ef19d0637840878ef0a81f0c94634537181d21254a4c47c1855a532a18fc30d063e2e82232c287291d110604293a1010a1f0423286570ae605dc38b85912e821d1c66488a70b3e1cb441b92f5289a11046928cbc88cb1f040428cab0cae1c5c2328bb326e24e863fe8c7a88cb13c42b1807b0c621cec44e95e5250e11929b8c6570ada058c5ff933d03491f0604287c1148e195c9d0857326e14e863e08a510cae503c502863114a2158c2b693a10e2a5ecc39d540f8f8229442b186570ada058c9d08bff0e2a4cf40d2940f14715ece44b94c7a6c65f920d2c177074a0692a1ec57302c6547cb6695e5085a5f9a3e0d43d0cae058c32b974d010a195caf2856d27425b4c5ff96e525721c54508816902ee05d4ad5933d25b606ac0cf97b307820eac197814101ca076c3e088550e6a1894ac8543d810a195c0b1974d0b2232ac2b1871727fa56244568c7b10aa531ca1e8bb2a98f0e94a6357e7a4ea57c2bf2c5910e8d5d36af2856d02c64e84b4f86030e32176ca8f974d2be15f8e0bb97e18ada5c72befd1911ec20d7483957dd81ce03a455c57db83620f24bed853526e5349624a80e91a495f6e1e481b108064dcc92d8810980f1c7c6034657810a195cb3657d9902e100abe5d2b92f9610faa4cc1d929323492bdec62d0e695c3e332849cad4f0c94204539b81d212542c8859903620f240eb85370f7e14ec425525b90aa524a369c30d2e1d19ae315900e8caf164432b83c924b1195e2df865715b219bc33589d70da62b5407484bd15651b4e2df86570da6547c2b7859111d223ac28185b70ef631e456193fd2a3652da369c5bf0cd6275c32b8ad915a218ac33784f70b221c5c55983110da65a9c4444d2589be12ea32bc66b0cad226e278849524b519d6284933e8caf16fc4eb86570cea2b7438f889b01ce2aca32bc5bf15a2) (q (ReplayFast.packedGroup 6 0x157c8944d139a265dbaab2d565162514ee38b853aade71c5cb795871b0e23dcac4dc01f003a004cad35899a5ca0b4495158979fb23e841da8fc8ae3705cc9d94e01a2ae430411b8235045e4804700987d20e505962b681652e3562563858356b1273f0c3b18fc6b1230154014810f0101623e2f1860f08b21b1431958498bce206421a881d0fa9611e40e8436b08b3dd41448fa2b06b4a3c02592e525c60b442e195ef81760a125f0c05d013e002c08246578cae30f22a0d5ef3069118e29a854108c5283635b874d0b6a1decc258a9d141a611458d4a0d8b6a1adc3a698490ef62834c23988f17c1611e99f8503308d623ea4293db17b9623609680b1013a009469581bb2dcd622e3318280a1cf09dc1a790e6b113157c2d654b1906e4df4a5858878eea16d2c42d4652afe102c9ab5883836a56a4a5681e0b1031334268844d020161fe94d8013044d61f6020820ab0f708f4b0a587980b20b8410b587780c2091c0515875a07a416411b90209e733ce41b0905eb0e706d40f255efb0e657bc14a8ea4b0e70a6c14b8e78b06b41a4c1a95eeb0e33ed411e8fdea9cf187ca73586f88320eca448c66304fd15de2c684f50b5514c64438891106e4e8c2d585ad0aee14c425c586d8b2a1634a69551787aa545ac35d5a930d3059c0a758678e5a1dbac32c53f0ea1618639682850cc61d9ab5fc0fb2d7d30262aa81e0898307640eb85410a8615f460484c0b0bb17dc5088646a53b013c7dd842b008e38ac0208da100963c84013800903e20d840a68fb51f8a3edc30298611f3a02b4c2e8207050e0b147e0929d0f0a015c1da8f891f725d961bf9764b0bb011c7158fb51f6e61847ce80ad009e3eec0208da1004e0974c2e8fbf1036618e22b85e7086d618600582ab04f9617e006800b05560a042e9835ab0bb013c7dd842b008236840258f21004e07c40a68fb50f0a091402b8f88a53b12a494e585b8052178c254985988ae10d2157c2af2d655d961228222a6eb0d541ab801517cb17341154b919fce3ed420d8fd6905f0f14201445f97c65d94506871f0ace164499f85b50ad2135c28785090eee2f845f2800700f2222c58d845f086614a4b5281590e2a2e440c3445f888601e49ba845f018a20bc3c881b530af50cc0e357658e9a5d945c38006b0ab2fa45f185910cde4cfc2b484d70a1614445f28be1088612542b1862b104e10cca2396a5115a1c543a3576587fa517c5f18be90cde5d92c29c3fd17c628345f48685068e19bc1928fc0a7870c949e19520b0a30f2cb6b8beaa61b196c986584f8abe5592c26c5a30e2e4d545f34dc597c661345ee87170e46001c33785911b8a2f9c1e2874b172e158c1928be1250a2832c26cbe30cde164435b868507824ff438b91a5115a0e9442a97bd0f79612e5f585a3126624c45f18085171e2c6ac24d33f0a16611e5f195c317c961162d18beb010a2f8ac21c1b10792075ac20c58f0b5560feb888c64adc7163ca9c56cd825a5b8ab27c5732d995836b27960caa631994a9854c189d65302a7cc56729f152562b39494a53b00d494e55a7a5b6569aadbc1792b6d4dd626c9374abc3163caf041d583624df46ef81d4b07b02ec4cc583b879e0f4c61f4a07940e218ac1cc4fb2bf94f2e9e585aca8f751ec4075837a6fa1d52a80c2d125ca0b2a29ed37d1bbe0fa429e9500b06b0a64724583390ae16aa65fc5fb24712f065048079178132b69d197ce995332a465f8cac995313e46545831865e09caa1ad3a326a256642bc9434ae431584b90582f87d25822c16c5612f9d28ee1868a3ab05705649555383a70616b2ba8c5072ea118de31e86368f83011c3e0430b87d22e4a094c30b025118de31b85deb0530f3c203582787a6524ab7fc16b2dfd60962c787488d9b18ac3665823a072420c1498e50af1f1bb4bc758218d521e0aba6d31f014154e63388748a7cb13ec03c93e4a7a3157c315974d09f2216ca9c93d080df154c03753f58abe5f3c9fa885ab03f16b4c0ec85926c66062c0dc3df279d60662c793fca9ff06c4a7f58178e5a0fb43b654ff81ce53fac0ac50d2a0d604e31b848a997f13e465f4ca989ce32a2c08c587038d4f560ba93d48e7318c439c580f8d1e30249cc580d82c6067ac05d3ad2725602606295948e571cac3b44cbf89c232fabfac2911f455fae7c2822f1f35037606e8140af27086c037575b85363f02b8ad715157a0c0c555574fa5321012ba6c4f90b595c7e3798ff6a4bf497ca0885792e3d5d0e40587d8ae8302145e3536ba6d62052a11c71f28455b0602592a290cb2194440566d9b623e141188f9aabff05bc1e781d880a315cc0b28050ab2b05040a580e509ae12eaaa3c08515bd54ee38a97ccaa1f1b0c7ee5505846a5922a6cc33d2b2950760259760a72f0f4c9cb53f58e2e4fd229dd7bd0a76225a838c44309b2117a0d6d287282d02460d6809111164cfc2b484d70a2214542859071196e2b4c6538cb30c56158c22181632d8141c60d685a301092bd62ff85fd0a4d1cee3be8fe68b4b062ca0294168883138c22180ed20e102460d684410a16144426b888b0122169457a85690ace05ac2df8ca7196618ac22196c102b206243c8871711421cea57ac085196d1e1e2b387868b4b06b428a8441a67e06b2048c5a30121107e1ed93ce835b222c0488441035a26aca1e81ad2fce) (ReplayFast.packedGroup 6 0x10ccaf24bb5801e2ffa190c321147717242ed87192e4d195e06f82ce86434cec1908657064a0c3c51d81b528ca522c1e18a210b3228b251dd33b0642195c192830f100a222c4f34805861e0c945164657a67644343b88805036a5194a4583c30cae1664490cc6f061a29ba32bca3b0cad166638b834f0e461662402d33b221a1dc45da830d17ad16661dd857927fa22a44538535283d0eee39183bb26d216644024321b1ea4cec88687750ee215c49dc85a3250a24841904b15ae4e2ffcae58a11163e48f2190c3212da2025458a80df07e6058cb938bff2b96388c6e28b1f04d92c5622f830f185a222c5944321962a0c3c1908b0901222e9258acbd706122c52490c59f036a5194490875d2a1163d699d910d0ee24ee42b8830306360c64c7a896712d2248451558f5a6760c6c181910d0ee22f5e637888b16712c565eb888b162963ce65b8b552f4b02146654bb594de222c4fa43138626001cbd28bb5063a27fabd2c315062e292299dd33b0b3e5d369dc85712bca5a740b197272b5653bcc5185db0e125d34b6f533ba67644343ba87710ae25a740b1972729de022c0e381cf2ed65da42ed81b924ea0f04ae597a4b1e327ac0428a42b1df5344c2ace230edd614605e8104a2a738ac0878da0a2a35dbc4304c878b22321a597c3c9078a0f1c597465d8b3e1d6c059865d0b15453e8a791530d724542a71d2a901a1032e22b80caa67715c4886877529c64ee4c288159180211dc99d568f8b3e5a3a482c1b5120e241493a585386c23eca600c57118016146c288f20b00360042c55851832e3ed2c25d84b1edd40a61499028b0973e741478e2aae9b05d40b889faab93058ca7785db02ee5b7c97881632da605941d2974d03414f5659883db186537162cf95c901165dba5f4cbe724fa0fca5f3c17702e60fca0b8c17127a9197632e84c309392f8e37c8346941b1a4434a8c2288430774210445f97ce371454e8a0d0b6a1dc45f6845f17d528365f5985517d22f8c337868530a640640038775141a2fb26e2cbeb30a22fa4c258dc4b0a315c45f193670eee1dc4003985117d9556e44890ed0ecd5566c77955b2ab24362c77d03f20d20a34817544b81f657e27a9cf532896469ac76d05306be45ea95ac259256963ae1f6872d2686498c3b458e98d46536ac72c19731c94c16016963f260a48d2c64c2553191639e15b904eb1cb00fc13081332db94c3e987976eb1c717bc14d9614b1c30b8c34d44618d2a03ac2308750927b4f1c9f648878d1e13ac49e888730cb20dc9be986527311f162b087c4a7d722549f558df8eee16c2c6ed35d2ae9200e1f0972510065432c6dc8b725d25c92c6cd2712ba5606e0d8981ab1ab0f74b6dc34f2db64d6ac5ed8bd0832103c20d9130abeb1a5424a95f52c1151d62af9474a6d74dac20258d18b1e632e2b09385288961b61e38402b06f60dc406562b8ace4faaad7c06d044d20be2c7856126d620ba49fc34f127d4ee62b885b2a70714cc3a9532987ea519298dc17f24894c568fa906f0522442294ec5612706100a8c6c3d720db60dc9dc4f99ae1655d27c5d33d095d3cbe99e976c90ef136cae9986d10ad213e215884e8fbf1f7c43b4f298a5615ac5504f238ec61ac278ec2d705ba0b6c7c68fe322423b426cac61925bd34be25184550869191e836929d2c56365478e8d2f0c32089411383791ee254bc1b184171fa60ecc2fb964f0c8d34be78e8f8b231a58ac7b58d2f1f3219242fb94670c8a15ac30b4f1d9e463c741bc96729b2b41b4ad7929d2c56632c78d8f1d1b2a4c6c7964d95a62a3b146938619319e17bc11380611b2a00b4c6893291e563ca422a8117094610d440f884531a63cbc36f86450bee0d7c79858d38d76634ac65d06d253a58acc658f830c3217dc32286f531a9635e7638f7705e23db2c6ac35d1f09634e25b8500b1a31bdc2368648b19f15341c292f29f070d741b08f82b19b3fa41da8fa2a61f0e1498758cba53a41b4b15835d1ed5632615b8206ac5717ec9718207008e0adc0e7529da0da3e24b15967306f23ecc2fd929d25c54bce979822900d61562b15cf211ede3e24836962b06f20d747d9562b9e42186411483af2c9e191c2fb83631f8956be83686152b5e0e1c11255afa0da3c747c4918d0c2a19142fd85f71ed63e661b18f98a31b1bd47cd506d84c6094c7c44a27823212dc5134edda0da3f0cad78edca0db41b417482fb1f1141b676682e31d913d76b158a469e9f3edc1178f8e9e773d3c79d906d06c241327a7d18d1e9e0d7c7ae518d86c60d748c658c7822638aac62cfc71dbe044472058c38fb21f8cc60c217000a09eac5fcff7317b40042068fc6b17705fcc3381e98b1207a2b82c56f0b714fb62b293ec891315cc9808025011a1222a9ac7772a695ac602e959c834f05cc0d396b1026a06ee0dd81e0abf73c949cf8fc883af03b41e981d72bf65c12c5cd7272bca180c0b1856d033e5d6499f58b78af251eab69c56d287a5b4ac5ac3d70a7a0c349dc58b382ee058c2b681b526ae51940f08377038e06840b2805d31195b5626e96d4abaf4004aeb8fd4b163102c1d658af86ee0d52c56c2310476427ac55cf3306ba3f52c54d06f1ebe0d748c758a79bfa115c8f158a5803a003c07158a38c062a82c50c49709a9627e00a801b0209627636086c7245d603e26e980ea253))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4c9755047850e411c6a14437807210da96bd8f91eda38a614392788bd763e47b685eb301217acc7c8f6d050e38a495a8fa89c5363e47b682872d8264246cf98f91eda0a1c9508fa71e3e411c714985b10364b4c951800d25ae081c7d785c51f424bae1b08f9f06b20db41bc8f870433015c3078239043117aec7c8f6d0cd20a1c5f08b6f008e4a8c3348be116de3e8c0e298f91eda64246cf8f1f00564ae47d3402b850e63e47b6866917c22dbc0238f9d2aa63ebc2f5802b104221c49758fa0b21717eca7d52eb845a091412e8f871f52183c22b86c70c6500ae015828731f23db43348be116de011caa98faf0bd610dc22b92eb1f516426c7c8f6d3212096c7d05909850e01049515907850e413ac82c417320709841a0590180be065404e56238466183c02c9622b1fb114455058f985220a5c7ce86692fea0a1cc7e98f8b1ff04bc07158fd882e0f02c7dcf7331f30a447d05837850e4b5c30294fb31f22f8412a9836b1f32dbc12a8e2eb1ef207442984350ce618ca6a1cd431c6163be2cd859f0f015fd6bfa8ff0b1830984c59c197076562360e28f1ea04b01048124dd7aefe375c0e3586b808618a2c2cc4a5023a293ac29cfa3051e3dd2c22c417068160de7f082931f41602612a8fa09a873fc41498fa29a630a1c6988d432db25ebc300923929521804bf9d76b0d0d5ebebd78e2905123892bd7c29505163db2bacc28b1f455b666a18d312db23e72ba6c5d30d0d5b66715828f1ede0a1c30086870ba61c64715828f1ede3cb61438601247252a26a1cd31050e350cb3e95e903863cb49678686abd361147db501788a2027a796c1c52bd13c867bd86ed1f09350eaa28d31850e2f845b78f211a62350c7d582891fe23dfc0e280471e5a523c07195530036405c93183611fa134c61438297051a3db46988fa3008e0714071948f0036554c9318f9f1e3e0d847d74f21850e2f845b78f9d1f820a447b78fb7008e038c00d81c51e42011ca7d95530b8a3f141ad985297c32f8414c82931f392f867d5828b1f812dbe7158e3b051a38a2231c46327d926ce0b697ae81370ff44da89b311162dbc0da8be115e615b40b181732dca068404d98b32dc12f860c183fd11162dbcba696d9267e16d466c877b0a2a142437c8a6100f21c5ca3f8c9502fe49f46318be1061a3682ba6d74d19ed513e325944eae9b33f4bfc8863102e61b4631571d8ef64d9aa59c16d285d1f0e3e388bf0f8620f407494b2adbf17cc21b8bfd97fa07fab65c533031957de2b580a4abeb019c0825483a906027c01e81c6aa07522c2c4949c8f4f415c2ac439d87461cb41ce453d8a7a1e9ca81526f88861254c04926e9ff31a547fc55d5861a1012ae4c1630ada6212a50d27d0032007c0825439836a1684b4d543380ba00f4c464ca1906e5332648d4390e9131f627294128cbf50cca50449d8cbe127261ed10d168f0c843bd48b1968e31f464888b1102e61b461e4c9199421c5cbf28c90a8931eb440a543d8e8e229c4578ddf27464d84898c5352f9d328ea249724993706c49e74b47992225e4ae48b46959761acad1497992f250f24bdc58d09b657d24bcc979159632842b393b5194630f41f087b892f325e44bd8c912baa326c8988b8f168d57562d1943da87a3242ae4d1310b4650f61fe8b8d194144c60428ca0a15350f45ff475787c21a543ab5055a0aa42a41179130a85b131c35853e387be0f8458c539797460f845ec536983f207d41ca53578bce616299dc6110ca60bbcc6052898d2260dc9cb4dc5a3ee442417790be976b1c442c54b15a85a5112413d29f0cb65752368c71729290c8658a8321221a1dd49dc85710da24a040b188268da344343b883212e521b444fd8bb516fe2db417f866f16760f1c5cb4bb58da227ec58a8321221a1dd42cf82ff221a4ee42b8928102c662e4ba681c7176a0e940d5816930764fc2600c6510fbd2f5e32880ad01a24aec13d49fb9b8a2f5c368832105fe44343b8859f277215c40b197272e9a53bc4fd8715038e1c1c0da95c91801371644586d098032dac5a18b5b078a18acbf94bd78da20c840b185712bca4ee4b9386032eb206840bb81730e2a0bfc5978401298e203a5dac1a104c2068a413c17326ae09840d046d186424ee426b910d0eea1dc42b885a30da204dc942850b297a4a2441398f68da3167c368816313f7593c2b8969d2e9a547ca7785db13f51b462b8910d0eea4ee43b885a30a362f5c9448bb502c61b42132c64904c609940cf46d18ae244343ba93b909ae4a24b94832105fe167caf2974d2e3a3004219817707e663bc34586d11b8a31d2368c62b2bee1b42944d72919722d5c2c8971d2d9605dc0d58c7f127f0f6c49f523da5124f8a6e2c7fd16990c8691e8b1506424cec9dc910d0eea1dc42d196df283e63dc6e29368b1ef32dc0428b54adbf05ccb6f58f58d7a1d1291ecb1506424cec88687750ee24ee428d8bd7247a507e5258ccb0622313291ecb15221a1dc4190933b0eea15c42d18bb5247a4da65218311188948f62d18571221a1dc43ba8321162a2ed499d8dc5810a27ac1888b3097af167c0da946502e607843ae8420976b32dc0428b55036a5b2a58ad10d0eea1dc42cf9285176a4a142b881632e9a5b4c60081cf02ea05dca038b150781209e0488b51169e2d3424a84430cde16442b1862b104e) (ReplayFast.packedGroup 6 0x285460d8775182e135c7d48c1e9ed73e9c7b54fa981d252443e188bb107a52d27d3c56f0b464a14a309367010a5b1c2d98775186228746168c2509ae1f0c6024f6b8b462a940428aac95473dac5514f1f9e3e2c827b5cc131ed62c849da93db182a5d545f84f6b9826168c78fc08518153c6e25a8a0d0d2630ba784c07124dd3bde1f8973a97df03a4272844302d62fbc9f64eeb9dd60b6c172910a9dd73c2416c8eea9c7b572caa94e35a15e3bdc17690f49c4f07d40f9826a9bff4b84a734d9f817a34aa178c16f05e1303e2e6872f06b60e62451c72706ad206e01793568fb31a8433347d5a15e08f484b47a59ed608f47ca467384763daa323c21107b242d2178c34f27d1081e9a0836e840b0894b2e82230b9e002424841dd836a56a4c4180450391074e03b81b103a503c62539618817302e427094248173303c26d8c0a816f4f24aa0408383ba02e401cd881020d00ae01598fb005600e47148fda805700e40158293051a63e414380831eea3fac7db82552541020e04180b71c6a49a495040b7a9f60814303926a8107081c2f18f6f1c4a3de420b804905e203c47bd80e30386071405b80b11d8e020c40d822d04963dac30782ed10321f64429864708a218cc35b86b91f0a3e0432e877a8c8f0cacbe684af0a3e14642a486e509a903c617880f1320a366a31ac559070e5e6a132c60f04c903c636282f1082e178c22c80f11d8e18d43398f6b0f0a3e0432383468f0b1834319886b25a60bbc40c4673849619ca31ac22d047219cc7b540f180e203940578055022e03c2178c5e3021a04e4097813d1b363b1c7bd80af00aa1b14078c6351f020bd425b925305e203c231acd9b1d8e116431a8f6b0496105c1a186478dc63e1231ac60f0472099631991551bfd081e10386351c4a3df41328f7886971aec30884b701e21a6c178c80b0f4909967b7841704c6194413282f1069509967b7841704c61e147bd8071021a04bc76380af00aa099435b86df1f020bd425b80f10f4a202c34d8611038a191a132c7d504c6105c0e2826508f2501a3eac4172f8918d67138fbb114638aa01cc02b05260a34c7c82871b3e00e431a87d51c4e38acc858fbe9c4f095495a82051c711f567b78f7d082e098c17883428f0b1bdc09e834a8c6b63ec01c8fdf00560a4c3348287068a4ad45b74345850e642a178c6f51f09081e1788f6f1c4a366c20b82612d0500e66cf802b05260a34c7c82870072115c22982070107020c178c2f1040a4a8c0208d8685e3095412d8da081073dbc7128d9b082e020cc8142798ada149a103d8f90056081c01c8d9f08a6115c1498e251ef60a1c1468f6f01064b5c7c242578df21e0a103c03908ae367c015828d1f6a639c6d14083827204f46d440399b3e00ac149828d31f2095c01c8f6f040a38aa01cc2571b3e00ac01c8293050e020c10292a331ce081c0048d870b82089c713813384723c7a041c2790526194414681ef050e08141788e33081a0d041a183451c4e183c1768e130266361c017823901050d161788e33068a384c17a8e3d0c3a1b94b3b8226868b59741bf8e2e85e30bac17982f11c4e38f48908e128073095c6cf802b052663e41438e250c6a3dac3398ec700720bd4c6b8f812cbe0dfcc7d40398c4a0d14113861d00710d16219800900260184071813d1ef6122c2518c50807300e43398ec71f021e142518f7b027a1f541a2481b882e0d2c3eac6f91f091e162f684350c1a1ae4328881b10a21a649298f850e9a12dc20d877b0df23dea339c0b1025e26641a093db2cb918d601582930ca20a340f798f90c1e18d43398d9b04721f5478f8dff04f20bac0414673b1f200ac1498e2504ae367c1438139308a3dca31ad8f900560a4c7128d9f007300e478d42579b3e00ac14998f90ce600bc01c8fa90f0a0a3412b86348f0b0a348238da08ce700ac14698f90ce6183c97586730c1e481cc7c86730c1e50b2339c02b051a63e4339878525d619cc3c2802b05260a1cb1f82431c4e3b240238fa6ac7f63e43398785285b3dac12598fa8ce708b43ea8d9f0bda00ac14698f91bfe0d443394fa99c4a3c6e0e28f1a8ce708b42f682870c6619cc362843510461e5c7d492eb9ede3e241228fb49f5308b47d48055010204349038f851ef64b5e20d8be2a40f09541218f8c9f533ea46ce82431b353ea612682571ed51f562f687d531ee1f623c2c22d1f523c7c0158293051a63e414386350f0a411e7b7825b1f693ea61168d9f0bda00ac1498651051a07bcc7c828704f20bb417782eb010618d47d4863310da207421a84a30f0a5b64715813b1f793ea635b86c5109e095c7128f771ef63e1409c840d17c5213e7668fc31f723ef4c49942c8f0b095c7128ec7007a04e4a5646359b36368412a8da2810717b40418351b08e21b2041c0570bda10ac31a8633311e19cc9ab884f1036208c38e92d30f0a1e5cb1f8083010205b41a8812706e61fec3d44d9f80560a34c7c8669050e3dd46a18fb7008e367c116825704b2090c6d28fef1f1e3c7c1768ed31f4f02c4c7f4f1f8c1e115c01785ed3092206433992069b3f19a4c7c90471ee917ae0238437850e4a8a015cfa31f424b5c7d385eb31f23db43348287306e10dc12d82551b3e2f84015988d16dd10de7d785ed08a24a8c103800d009601042e285fb1e3e367c7d484371036)) (q (ReplayFast.packedGroup 6 0x22dc9b19575156d22ee1e188bb18ce103c2058fe68ff70f0c1f787fb18da0dd463483eb18761c943a988b726c655d462e494982b255023fdc9490ff60fac1f783c30b6a104c61f8fa915722b0462095c718c52ae699f85031572314461b95c318713ea699f856f0b4205cca5c846f08ee5dcc97a4ab9956e570c55c4c51972622e42b794b2987f0dd41f583ef07862a8e4588c712b9222ec55e49498ff625241ba83ef0786315462c8c5131ba2e4a3fdc3ef0ff631ca515d4c1282d25261ba864707d60fbc4a48c41145e31cc63895c9290a2b024a4c3750c8e0fac1e187fb17262a8c45c88b114564f1cae4957315791fee1f58c3f0e4a4d6c45c87fb1292572455f494987d630fc1e189489547158c5514f1f8222361a78dc54d26cd0dd6a968374956b02c4a6b959c915722ac5478079173922ae03b807b15690dd6ae483eb07de3c7c45583751e363102455cab1158222ac55f4f6b9a8222da1bac3eb07863dac1ba8c3e9ed70f0ca3a4f1f87d60fbc61d8c6d18d65d5455d4c67836a0fbc1f58c4103920d3c9cf8fca92cf4e0cbe7464787de191c4b38c6d07d630ec78f8f6a92cf319c2da840f0eee259c4b48c1498cf5afc1f583ef18ce310461c8c3f1f5230da633d6bf1ed60fbc1e1928518ce22ec6394c679ed60f0c2b387b90e463dac2b3816d07de319c62c8595088618ac3c3857511513dae1f795c915820fac55883c326b65b6c45b857926c624ce9fe8abe8c8f57241f783c31266163c7b58ac1069e52fc45b92e926c60ee43a482750cd25abc3238a9c9ed70fbc7b58f1b12653dae4998f1f878622ea499d5c907d62ac42b0895d12b6163c0da864b2b4e514c1df8c3717ba24cc93897b8926725744ad85a72e5a135c4998c389e374fd46394c2583da18444344c239b7208d48114c158c9606d4a2846478e4a1d4c45b93632f7222ec55b4205ab92081432383c307de2fb445d8a9c92675d1407d95b68c8f08143238933182703dc50dc1b528a50dd62b09584840b1ef41ba836d0c8e08141088f8d2b920db41d7437587de0f0c3de82112b92304c557816d143630c41ba85670fee4faa609c3c30f7a08449ad88b90ff60d3c1b74647ab921ef4470816d12a61c8c49882110c8e0f0c1f783752a9a255a323c9310f7a07cc0fa8c130c8e106c60983d90c8e106482a4c1384220f6485990c1081642fa45dd3cd26b520f645d883d29992a8e315942294371c943918c30942b05ac9d54a0da63e4cf404e495180f218ac27e93dd113a227c943932f08c5253e6168085183525260b6924a92830e8ca6e484facda1ef23e1c5710eee4d9a1e8c53526c105864a083d106424a14b6387c3000e213c60f8a1f184e4e6c190928502c22cb2427c3d112821f0c00396c7250a51849dc8321221a168c4278949129e0584594494f800e5b1c942816113ca2c9419288869293001c60d8a15141a305a427d3b909ae252460d8a15109e305a4a4c94914364e6c611494983aa229caba47c3a772135cb639285221a253c4a88c1518262a8c4a487c3299d25264a48c1695470c845518c1e982b05cca32840f03b9304e4a796c706422cb45918b252b862caa4a8c5a31192231c4a88b8f13c9302e4a889e4909f0f5c4274951942a021450e494f8b4651846168c1b129e25440428b8f16512a8e19085a312b2255c6188b8f010a2cb24a4c5a31292251c6128b8f010a2c92509d5632ae905860b981b524fa0f04abf81cb02c252b24a1d46118792506609894112860f442d18a13000e2e3c78f4a1398260f441908c150e3e4ee426b85a31546304428a85091816284c8238c0c95470ff41e886b71879213e34787c301d213021e8c3d1109e30445518b898ee216d2551c3d1182a2a8c00383d127ee304a427c3d118160f4455180070b4619bc4278b8916425afc60684dd08be1a4c18786cf11122fce9b195749713213c1e88aa30122304a427c3d10cde1adc3428aa3000e284c19297c687a32a8c42783d1171128361928a0c97132a9435b8007250a5b1c4e88aa7064a1a143378887155e2ab45ef87b5075a5f521e8c84f15460f42506c45f2c4e0d1c78d8fc287a34a1435b868507a2285400385a3141a0c3c22f4a0d8cde1adcbe343d18ade4a14b6383d1000e0c9435b97d687a3001c19285a3182e0f4460e888b16461ed45f98a0d079a117a506c16d080e50bc40843d1800e0c9460f868f231a2c8c83683c307a249140bf8bf2909f2a8ca30856f0b46306c55592852d8e16cc26b8f6b141a2ca40da884f038e22c40ac816d171230b2506ca0d15553dae55592850ade16cc26b96c71836168c7b5884f165228362df8c2c909f308c50d80070f6a117c1a38c2f07aa2834075830d109d3dae0038aab250a54ac60d856f0b36168c458816d185a0214594951f285e038ca4788b9016261cc9bd875d185d2f7e4458a7695472a8c7b593b527b62f7c60e8bf3154a5d5460f4bdf9ed615bca3092852d8e16cc26b93db276a168c5ef8c2f184630b4a9e8a1b208f1254230845e97bf16449ed93b50cde411c6188a1d17f23094443872517be0f7408896d4a08f16449ed93b5208e2abc5fd85672b11411e2c8871f1f522a9c2b388a89f5319bc2c894911f4f4f0445b4f6b8ade3dac591946126ce5b1c5958b290eea2c94ae18b2c9ed715bc7b5928528c24d9cb6385b3183a) (q (ReplayFast.packedGroup 6 0x17bc91a40af85b602bcb314f3f819a436cc7140cd8066129c08980cc82ab05549534f15852e0a647124dd386ba0d848434dc1a0b60a647234dbb9b76370484b8241215d36ee6dd8235046e37aa6ddcdd3047244d23eac7d51b7661d23eac7d5204136ee1178233226935f62d0858a9a8b3da479f4a6589b62992636c1f70016007c05d8490837b5aec0de493d8a8624f2633c7cd139717bcb0e49bdabce26de4db86bd0d82403a4dbcfc10d723efa0dec1e5037a09f24dac17f142d26061559554829f06d402581f30b42078c2a681cb029e171c21695091806149a4bec97d1f2e0b747c3497d85c60b5c7d6497b9f1e3edc1718ff292e33ff47e883b51f55257e048888b11a1244645c949091e70e9ca614877a96260ca3abc0ed0d263c52230d38f308104a6317941682173f241ae8f728047008c09489b713722704085891927b625f44d8896d07b211844bd89ca8217008c4dc89c103625a7c47b93cf07be25b2011c9b912221d5c2af88f32d3e06c4011810b0b1e36ec47d841f1301042e09487731a8a06c40e889b70baa007c2e78019050a042c1158fb11dbe3e6c176887712c5008e3ab88f32d3e04a44db895f0baa1764011801f1a8a25c41f6828506b6575a4b8c55f036221dc2c78dbb1369257e4af88572ff1257e3b98ddf03aa23ecbae896e91e75a7c3ab81b11372257c4de88f3279e0f7c4b4495f936e31b44dc891192e21d5a481c3a331d51d5e21695e518ce35f44db875711be159c48188c5121a26e4488981d2481240e344891112be24323abcc6711be240c633891d0e3e159c4db87572a8622e2230c46127653d6689c82d721613d3612e97889afb26e44db8c6712222454636c4e7097d319eb4e812918c715349d9943898730c942034a138ad6149a4fdc5732d1d04a66038128933724444b8c08513591e1e0b68786916b165424a8a128b6306d4b4d41d7a1063b04147911e825326e409489a1123e269a094c5b1116a26dc2ae972d10ae20dcb0380e51bbe163424a84e1025225c40eb897d078a266ca368918933752f441788f683af075ca52891883af06c40eb896c92e315744afd81d2e5924a60bf81e6916b26dc45a85b0920b0a2c72048b589c2163cafe885926c64ff44d845b18b6226b2459d449080d16c64db85b102511ebe217856d2d1d16c626c84951382110c042891108c249f492280e5078612ecbec884088c31534b4e4129932a16c44c6855f136e22cc46884e908c224a42c785a710c61ebc45a812911d522d64598c39116916c64ca890513f624142308929116623444758077132a0064008809d116a173c2e385b10f6a264432283b10c5a37aa482d439116b22cc4688461125226544db890701d2257c0e9c56703a522ce23088b3131a22d44828929132a26dc2da877113225a8c631862d130a25c42b184e329922274943941700fa257a45ac995287231b2459c9b7116a319c4cd88b298cf136c4c4499b8b1a2622459c99513361c7c2af88b2916b118445a89b698c717542e786af2a0522d645a8905920e02444ca48b5916a2412603c56b2d3922d6494899509c257f442d8855299222d2230c46112bf5a7c47544bf8abe607a230c46111a226dc25f899112be517c4c6495f93222624216955f130a16342708c66897f175400f828508c223444ca8567180e318c4b887231afa05b44af899512e21c8c35b89b70baa173c00c822b0d5e12fa6bec6b7132a26dcb51898d09ce163c89444bf8d261adc2ca9797130a445c8648d7d0886138c1768545097d318e60386b7136e17542e78c6308a25e5c4af86af0d26404279cd6b92aaa5a92220c1b10881318e4ca856708c223444c28c630f6a31b6048890698c726dc35b96a3131a139c4ca899b0d1e522445e93a32ba62622603c46111a22654216842f0c4a18ac4c2809918c528ae1f898ba88c326e423045318e8e4d8ca1b446188c226444db85310d26257a298c9910a6226da45ac7b512e114c64ca898d09d610b4af288eb248614c442b885b106e20a445a8905ad3a15ac4c248b589d6158c3158443145511864ca89b7116a266c2308c070b36004400c89052d3511864ca899b0e3e2634274899b13121254230895e916722cc1f0895e916b22d44c685b1931226dc3b885b1130a1394221910d11d60434008801f0032164479c8c6d120e4d9c2a6810503c131b60d88c6c9e7306ac29b890498db05acb8348b5936e13a42c788b524922614633d217132922d62c7842d085e23ac45a807100f226143208c638ad6123245ac8eb136e13a44ca946b10b64f1ca3b897111d6257c45a87b5120d07a61f8933502fe07a2094c07712be03ac0944979a7b625e2628c1b129e12ac65588f4d06be3ce261fc11b1a9d30e60b994a0986f07042c5453782d614da55cd299080516661e28598937310b42ec85c70e325a924dbc5d90b8e1c644dc842d2d4a247c4db4ab19e9a3d641ae905e9547097cc3e4a21afea3dd22c0c5810ab122ee7238e6505223a5234fc3c718d91a7634e85bd0d3d217e33e94a68ff7202c3f147c58e5a1e021a5c64f0695191e12d976087d7194466e437586ea0fac1f783c315461fec2c7864707d60fbc1e188bb1882288427f95c91562490c3e2885710b2150c9be936310be1d54b71874917321af45ee832d077e3eda45dc3ef078622ecae48ac1297e) (ReplayFast.packedGroup 6 0x3d6e8e88f5b06c64182a60c5c30b8a51a41404f498c0a53ea7a2c2911e913d06b4b90d69e6b3d147a082971e6952d67c68fdf04663dca9f1c4ff08c149b603c8b0e981f1cf4383876e865b0cb42068baba9823f5a07ec0fd24d92e8e5e6866f17b126d6025977f0b8a4b8a196cc0f29820cb44da8ba507b20f7c5d581e7162d26d61968335066653044da8c0f1746079c9f18775296a0f7c48f8b12a96b247c5d04ba3974e1dd4a5a872307b22e8aa5ac91f1751303ea608fd8936b53041df842283cf56040bf81e7136a303c96f53e3a7c658ba5d1cba117465bcc5d24ba7a96a2e641ee8ba6a983105ca5cc41d1fed52d61f083d9175952ce07e9056a94f16143b284d4a94344d411d9058a92b03ac7fc542da85a509286fc52f115941160b981a09cff0dd4a3149679c86411486f828f1cfd1016202880d102a4df49d18966a91b60ec1e28b48a8f31aec3618fc0a4ab1b1c452524babf63dcc1af8fe497c34954a3c4b6f97c22dba79fc29b1e7d2cbe597924b07b20f7c59f548591760a4c14d902ca8fb44ec81e835f22492ae60d883c9157151b63859206a8d75a949ca97cca8a710647e354518aca20a49e3947ca8931ae4b2c54478bda00d421a54398d725232a1bc0bb020950bea168da91dae04547de542da85a04640908d8ea85b368408b8ecca84b3ef46d4811b1c6d508e36f86e5091d5076263851aa81f17a411f923484f7194c177827a91cb02b4118828f11c91f4e01487d2a81704bcace5407805638ec7d5828f1efd4fe61c0855897472e8c27f89fc9adb1804162923899230a3408a82db015e549c193457d8afa324425845af9ada16ba9f5cf532efe25927e5d8cd1f9508468ed8211231d4e4e39e873f27265692103c34f040d08461da9108840f0f641088206a7d30f6459d534389e66364aba51d5a3aa370a481d74b2eed17e61a78c7a833f067cc0b441f8362107a2d2c5f90bee149a1cec62b0b49067e1d1839d12064d0c21381512c8a067a9f2c00d01414f762b594ee8e935c2c3a451d5a3aa42ea9eac3c716754f3e2b494eea79b0f1c53c53c18ada53ba9d5c04b04154cd684c82fb2291475611f9022a16b42d489f822f046e08d483191d51be2010499a517b869e45ea9c7c3e12d094dfe159887ea6c30b8c9b0537b85d20c9a9bac23726214da69849662908b103c42245bd8b7a33729b0c61104294d5e32993410d8218343f1880b0d314d0616e9636a66b09741054d1584a23452988c60f30f14c0e2f482330c1e18ca975c45101494b5e1719504a5970dfcb2a5281826e4a0294cc6ed0a3d451e1269652908b1d8c3bd4843886a210c280434b822e2112089c113069521162518844a06b1844b18869bae861a6a737d1471cf20a4c86c4d779aee5a5414590f69c9b35dc89b4e439c860a5414c828b2069390e7218e4d051239ba721c28d052e390a944d2b9283a149a938cd2f197549be371877ea4d717042e186aca4bb02c44cc51a789f613fc66a41018032007c0805083942a31ca748c4f109da29aa669ccd309ee13cc5284cd3949e13fc6694e8f88aa6162264c59d0992162a697c09b19f925be05d810092c73a444b18e9492db0fcca7283f892cb63b48d3496389463a3a4b0c611260918a6228862892bb49741f948e58ca60bbcb2492c304f50d2e02c834a908b34bc22a881f108a634a1a5c2fb01560d2a465c7292605223e1c49374911b2234186940e911b28a41878a688f5f3ef47dd8fbf1ede38ac25284531f511b36bd7984a8b630f5c94445a98b52008c447859d0b6116a601185a9111a14144b0896d0d9a25942af84d70b1e169c42d93c71052215421687af2bca239432f93f926711ebe2d48023111a14144b0896d0d9a25942af84d70b1e169c42d88550a1a232c03c88e50f5e5ce44ae488f92da1b344b280230b5222344b1858d0a1a232c2828961086210bc00f801902021354447868b0d52215c4b7937d291125a62c7855f2a965222446c5a9210625bc011842f0862133434586cd12ca25b442ec55f2f9e4dfca4446cd804616a4bd1896f12da10bc2188509099a1a2ca4488b9278e215421696a52d725a7c38a8159292a23922d4c9b924d6173c2e385d512d225940118431085e16a428384cd0d5a258c279900d0ebe1d8cba393108b53258493585c70baa25a40118431085e19fc2d484cd09aa04dcbcb89bc8b531a2c4b4896512c616a442e888d09f219bc366896ca4d725a44b1866f1196259427f858f24d621649b1982512c949ae2d58964a4d302c409884c72be9497e2ab98cea4972cbc9ea4a2785d2289a924d84d08bd40462b293e486230c448084fa980763ea23ecc73f0fb1490e01d96de873b05dc1ce4f2f8ad23cba920c72d2ab534be2f68d2ea42f0a54c3d44398be610e2057c28d015d481e1bb8356a31b04b4a054497892e63a28aac04130ed44a61299670a22f1c1ca375043a086008a885d5db0045191e0208646a1930ae4b4850b1858e5762060c0c12e1d420eb498022a0db0c341828006a0bf158ca234c798ade31e282ad369259516962b285a4a08f1984bd550218b2a5e9a808c0eb2e191ce62b18738a01f158492f44bd81d612f27fec561282110e601d843899470f7c6514fd18362163cba74fad82e657cc07b4fa98be6560c0ff4f97800a000cb3792349f0f0124ad886289ed3)))) (q (q (ReplayFast.packedGroup 6 0x25494285690db62e1c3fc86a70d46442c99f850b0b6a166c20e83af034e47443ab915117451d5e3498bc317a655445d68b190ac618ac221859502de5642349c62d22ce381c11d907c8b5f1c5c5e68bc32aa21644ba945758ce219bc60f4397a38a5dac50897710d564bcc3ea8ba3152d02563179285170e1fe43519887267e142c2b48339072e15d42d788f3012a05d4139827117ca240a2d7caf315d219bc31591c08aeb1c5c2b391c52ed628443558a970cde33cc64a8cd90b2a1c8c0b6862b088616ba1cbc62f267e142c26b98870ad24a141d383970cde33cc64a8cd915e6165431584430a5e1e1c456857527f90e5e3179285170e1fe43519887072e19ac6454397874e18bc942933f0a16621c1cb8af315d22be4b64869315810e5e3178717072e509a317d285267e142c26b98870b6a341c67e866f0eae329431788492572240cb52870b109e0e9c20c8413160a0f64ab68b82909f4cfc2859887170e4a1442489030b9a174c35584d70d461fe46838cfd0cde18bc19c8a9690934a14c43933f09ae2e1c35187f90a16341c67e866f0eae3294317833919d6212413980711e5e02540ac8b050aca05b40c58a970f621a2c65048498672621c9428b870d4616d420c9567313630c413e95588c5f33f424a866f19d6110c3174757b10e4cfc2858d0719fa12549428ceb0886135c3ab862f97b618bc9db869318e51d5e9428b870ff21a9c351988722164cfc28585690eae4ae44818f390ba60efcb8b475787420ce43ab827317064cf496047f98ad22c7c2d2946a8eaf0ce468382730d6231cc09a87568af74a143538b870d46621c885933f0a1616d42b4857b034e1fe466f8cf116ea1644337884919320e8c4a096d12f0e2f4431791c090933e9c9bb47f98ad216d499f8b87310e442c94286a70af6069c26b843d19ae2db422188488af74cfc26b92850af61fe421e8cd715e2110c4278b6d2bf2318407283e11ff1213e0b5844118c12126630883187d203b47fc47f9a67e142c6789575114e4df4a4b8c648af74cfc285928509ae15ec57b9529193115ee347843d1926335c5788725088615943c6857b109110f634785910cde1254c328831114e10f2094c56500fa04a236dd5cb25125d84a5446a78b925ea4a3541a79f5a104c0d346a38ad25da457a946a87b35afc9428b870c9606d49ed83d90396072406f967f273e1a9c3518ca518e6439c61846a792f231c48738c2e8d47008c353862b0d465c6467946a79352569a1ecd3db077e0f642b386a70db61c5c645816124c25ce21eccca518e6343c61883d9060e62f236dc3bf27b61c5c353862b0d461cd49308c268d4f0efc4bc8c710d4e30ba351c4430b2a18ac35146a782da0d3c1ec827727ce1fe41dc46a38e2e1cd444b936327fa5ff42ba878717f5132634996c8895f01a42c584c930a110e65fe843888171f546dd804125c90a4e023820a840b3aa48fa82932211050e20580fb0a1a224c35382050012003ca119125066e1b6c371929b044e12bca11904f008e050a257c4af039e00f4510884e895f011401f8142840b224c35186a9081603ec737850d26d217240f981f70bb65d142a6855502fe3cf42c381e507ea0cfc0a387190f1e149c3438aa12ab253641028934881703ec93e817301f6102c2868e6f162a12bc9b4927d0aaa3cf42c38893224a0ecc06d81c7007e422aa11c149007a051a892ce6f067a567c0a4508b82921b8c7f34963894e258a7a3ce3518123b9c84592cd21ad30266048eed05da425a771cf4722760d848924c0985ae0b6c7714b158d52224a497c561162912be00780fb0a1a224c4978143029249f42a6855528460714257492f9126102c07d850d125e051c19e86e324fa05fc0b983a91fcd22eea4290f711760a3c82d492f9126102c07d97450a9a05fc0b9813903e607d460494d90752512c3ea892f124e4eec492544b83e607e436e97a9065130262e48aa1038a14a2205c0fb1cde143419f8149028e00f42059368912703ec28684d11126161c604536981f60094adb96bd2b1d102e28680fb067e051c0e285db03e61724a25835501f661cc205871915614c468bc9087047638428e8c56d032e3e2a398c7070e610ca619491869e6740741b18f32865341841af91d085c30b841949310a20b015c307957aa183441c1748ee89cdf10c4737504b8516440a79bcf3721820b648494f3785ae0b7c8874c21a9d637ba606d1092f7e4532266c42f0862133401140b98172308460b84ed181939be2178f3d0045399e7378e671e6e0a2c7524f37a20a399e14c828d1ccd3a5674a8f369f575fac7e34f3d8a1a133a78acf3d1e29172e13e827f0026006c2e585d3044e0d6c1ca4f7fa24a412c14b91829e8300ac7f04f159e8240f218bc1fd062e40f2721c02b1e2a390c7e04f1580563eaa721c2891efd38ee7218f151efe0a5471d4e439ede5d6c71549679c86259a7a1cf4321f20d84872420d84fe09f42e1820c9c9b5304c2f92bc9aef35dc72650299c7a149a730c289052a39ca722d4cf2091259e4b38e45053640a2722ce450522398279ed699205a0a3482d4e959e6a0a3479e4d5d815a4da4c714d1facea357468f4d71852e3a526aecd5d052e35c2a6ed88b0b15535e81e8f4706ba4492a67d0e3051e3a0aa64ce5120920a2c81c4dc19b8240f2a61c29920b5) (q (ReplayFast.packedGroup 6 0x3dba71ec56d24f238f413c43e587ca52fa638d53f1fad2ebe2b68c710a55265e4cb89ff00fa29024cbc07900ee2eba26ec9510a86265a21cc4391fb510f626e843ca21748f4bfb4bad81d62eb2873c41d227d437e665866f1971422e0bd973ca0fb279c18789f4a0bf086c1365043845e41ba7e2c4031f8a20442a193c72b8939be01180fb1cde410a827c65300ae18441779035842e5d0c34c501f850e0a241458f7529fa38c27ffc599147128a6a7996ed0ab10c2618f8a29061a0c24502446d88da190a7fcc4a923e93f46946943e8e6f4efc39b4fcd861e545c1ea93449f8b100c94592469f6701e403d8a9a9f5b0f247e842f187b60bc2402c805283d3e9e30898e09eef08c49824f3f899a56d279cc5e328913c7e20b94529abb0a446ae434b805e0d2a784c0ab1e7d033614d80cc9c0308e4c474dff805a503a6c9c4a9288d341603397649a0717a490b46a580920b9a24bc505092d1a8635286a10d52008c2ef4cf3826e4fba3c2c2390f0905c62a88170884316742104cdf845a3802066c0ab01991a7e1e5869e99af17a4b114cd58bfa5fca041c5870105328630694389933437caba4c8d91162732645d52522a6045478f4c73a602123a638c70b2781319625b82fb206931060888d92984f1694bca4c25a4f23ce260bc7350d8e1d12608ca2d0b6227da5fec30d18e52fee3be90008b571a542d54bad892a2eb25f2cb7508862d8a5e9d3891609037619780dc92230c944884bd188d602821cdc18104360e6a5e4cfff1eee0d7c7e64bbf9f663f141af8f6e9777008c28684cc975b1364a094ba3a77622c2202c3d508092c561e397ee8b57136c2d5957682875a2c0a14ae5951a100c2a1853327f520f634a883d2c112b8657a92d08b5752ec2d544cf899e008a3abc66f0ead2b7e2b2874895831c54af04a2f984a1f42503c3d5145916562ca94d2837706ec0a141ad89d206b24a0c3c5078e310249dc29b1c61101618684049243156430f95ae92230c3c51743cd879a28ba481c6a927492016402892091e723cc186831917d523ce5168303143922761e38a2c835f138c0d7484f8e5a0fc442748938ed61cfcaf7484f8f061db2424ceef27524362418d3351ddd1e36166829305a11e1e2e685d30d5d04a627181288eaf13cc3674749a85655023a1c30f0cde1d2239cc93b01fe0092399c69509be4fcca444123a806048a395c8110a8650c236dc4af0ab11aae29f94a28d274d74a4b419f87da067a347c5d10bae1aba335d7490a3918c69c9872a8b5f10547db457b878e57522bac7631fe50e4e1c995208a63046c7da44bb879663420d7c0ed035d117680f83d9a64a30321c9c325140d06b607584ba834f0e441c98dfe812b4a141ec97e707b22e1c04a9887034e33ec2c88d0f0e2e4cfc2858d05250a33a422185630ff2135c2b48b03035a2f6419c845d2eda056429885430aea229c45788ad106e4cbc41a905f0316115c7844575812a2e1cc4381a71a1e1c5cbf28cfa8a6302545c39887034e4a146748d0f19f60e5e2c8839687b30254c438b87034e343c67d92850ff216d42b4859b0b4614c458183d9010a2e020d6c5630c625fdc03e81ad113914c620e83a70746474436d915117b11176ae59408834f2e1c99f850b012a069c681928519ce110c26b845d0e4a25e45bf883118dd117604a8b87250a069c673933f0a16340c2218cf9092a135c3c6869518dd0e5e2b188a8834f4a145c38095034e0e5c2b185672f222b921cbd285170e4cfc2858095072e0f9e2c896c4872f335467785630e2e2e2c34a8c5e834f1c7c04a9285170e4cfc28584d7034e2f2466a8cef2fe2158c2218739113a4a1ca0b845d00fa10ccaf28aee834f0e5c94285690b6a4cfc5c3988722161a9c04a86db0ff21a8c2d183e7010a559c5b08c11034e192c50d80a30cee07f46f6841920d10f9e1cb85910e3e1c5c2b186310a610e5e9428b87310e02545df8563272e1ee204ad28507ce0e5c04a857b170e1fe4351933f0a16135c2da85752fe2470420c91ec8aeb1c5c2b48591087a1d0c45688550a5e5ef45dd43e7872e02542bd871f0e2e4a145c387f90d464cfc28584d7310e15a419c8693074e0f9c2c8843d0e8622b442a852f2c562b821f3c7170aea159c5c586910d1e316a1cbd2850ad24cfc2858b870ff202542bd87170cde1a8c2d7866b06721a9cc43910b072e18ac35c86c71716159c56f83a70d6244e21cbc66f0e2e0e5c39a95cb112a4df4a488b93191a0f0c1f380f716cd19ae19c96d1074215d42b38b8b0d7a18be35c91348aeb1c7c5758adf0ac618ac2ba45af8cde1b6cbf883968aeb1ccc48843978cde19c438b8735112a4df4a489567182d02565c392850d46621c2b4862f012a0e5c337857519b218ac2d786db2acd16be9428b870ff20e841df91a2872f02543178717250a2e1c3fc86a3267e142cc4385b5072e16bc1d086928b5f4a142b485b5267e621c5c386a30ff218bc04a83970e2e1a9c885850b0b361b6c2d78f2f02764cf4960866b0d27471454b976b14221aaa335c15900e20e8c20c95e305aa150498f8aaf165a1c6cbbd45afa50a15a436d85b5310e2e1c35187f90c5e0e5c349866b17850e5e20e841b234902563178717250a2e1c3fc86a3267e142cc4385690b36025436d8757072e04fc19985751bda16ba3abd8870c5e) (ReplayFast.packedGroup 6 0x159c6e69569169d25061f08b30904b25043b88777104a2ff49dc89430a2a142467e8a731a0e4e6ca618b8297fb1dc44a088252a3251846758bfd28be29ca5fecb0500f22ff46d0482592825464a30882527721454284910b298706d4b72510ba2165b94bf095b70372530c645510b93ee0614bf18a3c98fb36847dd84571f7d209641281b528c2250463e95b7038e05641e58ae498fb5184573933f0a122bc457b83cb107a2afa412d4611282546499f84d70a2a142437695b722164d244fb8b6d16c62f945ba8c8b0aca01e424a80e51b5a361c63e84a91049442e4ef8a8915e24e6c57b4941a8c2442c0da96e527ee442c3b8877724e216444a0931b078649624a0c3ad12820fd47ec55b7838a5f22885d4610ee21ddc2d193f72b6e4ee42b885150a1249c40428b6513f22ddc38b910b163216645a581772d9d56de9fb8771111656dca2f89f8ab6f51849fb877111162d94545951900f236841868b3c91731c7c45c8b92ab6b5dd46225347b0524d1caff55b1ad864912ad7cb59010a32ea930d26114f924e649c85b2ab4b1c7c51189eb11720c2aacfcad516a216fc659559b949632bc2788cb8ab27564c03b807b15cd564e52a807d13bd491e92389cc97873ecc5e155198df24cfaa04c5e9281237faa84c4592c2e37fa500c4f51401503ea849518870b0e14a07559194ca29a2748ca551d22297aac7c02f30c5562606f8684ab0b137c27a8cbcab0704b4b585581856a4302abdd545029555de2cf8765208d12460fb83f50921054e0a98354aa3347946fa845723b9133e2178431099d45f60099518a18302d48be481985ae206273cd0c11baa39e408e9142a9d7614c7184f4f9e9e3dd2611d4eb184642625d8c4f5176155ce14d8ea890931c1cba542dbacba597c16d8848a97752ec81f8dd5047e4512a72c18300fd40d681a94e51ba9558e1f08cc8aa87550c6d2555b8c3a61fa140c2870501554617d864f019d01be2ab806eaa9b272c02b9616aa9701e46d254e5a9ca450a069c0d31f6d38064e595931c01551e228851e80ff00b403f89caaa8738c40878ed2aa83017c98c553f80825d82a75cc2329d640faa73c05729cd54f66d28e31023a3fb2a93c2311bf95496b7886b2aa4342e488082ef23d1334e27e8cd2aa3b0d0c06f8348aa37181c02792e306624af2829d05323454abe8358291220d4a2e9578f38915722ac94589d2aa2f019ca055509aa12477c22c8df2aa13114c22a8df6aa0713c427a8bbca9eb54248f651e786ee0fd26fccdb91bf20a446e55053a0a6429a8ebd4f523cd43f687e90630522475a829c23320a54756a8191d48ed722443b55509a0ce0a448815503aa0608cc11c8db8aa0b3b841488ee8aa07419c6fb823121751db62cf973b0eda152cbb754fdad9a1414b5854f5a2020a4483254f189524fbaa75c2311ba9539608b8eee8147004c00580a2a1834304a72427f850e09fa3d3c5a10f4d512e82b927ca183048408d8ea0a06b512c6fa81191b21034e8608ed2819f184481a4003819e000c06954e780520202a72cd8b29c7047c6d454d9a21a54ac05254d38c9e3192a67c7892911530e0328102a98304847f654bf8fb64cea860c1151b490b6e86082dd05b63c1231ac061007a04ec31a54bba97636e41209066a97708f411d8df69847308c11d822f1b85528e25a949188a2146aa44c2e32c5952163068611217551ae25a869690f317bc43c89caa8a7114421f544b8242045477f469b8c221a6cb2454498cc23cd297fd2ff21b65852a23c4590f094bfe01992fe9e6b0a9ca85443590d621b4969881d042e000421a45bb8b763372068c0ad1e6a0342966c11125994efe02e93bea873194416b951d318550c61229120a8570b5c10b5423805a59346ff42e18d960b829b4c4b526d1507e11e82d7282f17a4307930310d621b496987cb042e000491a4dbf9b7e5742a09c6d925dd503e1c38558a8131f4442993fa8c6b6404050846f090218d29d2d3a5234f13d48d34a6594ca2972a01c2d70c1e18cc42998c2a5af4b5cba18fa6a6f704549bd53fb8d7258ca812c601057640929f9c035023e1294a7a80d2a7df00d4a718434a7cf0a1cb5953bf826a02829d2d3a509e65caa9dbc197039d032e2f184a901954ea61438684a74b297427c8a4ea73b17fc5505397845a36529c9c23323e14dde9728a7e917322e442a962aa6d3114428c4f778c1e3dda04cc0992abe1904acd52c7a5a64b1a9a2c5c32f11038e14380e2a66b00f4b6e5305b14e47c27fcd1e31ff23aa2980c6632bdd4bce2778a5aa5cb551c57352c193ae2b4403d8a90a4db49b453f807b14e94a365b293f716c54a2e512807d13f949b603b926ca5134a24b2d80e701da2912944c9eb16a203ac5984d0dae822f5267bccf7010a3432943d7a5196d4986569808515b5491e4ef808513b548f64f689f70c5627d290bcab7010a2afa8e8c08514c1471632d91c1aa624c8414251a59b9e162a7ccc3c91f313336aba951b27392ce61e38b38989719bc5a743d798960f5c1e48ccc98972d541e58b8087af0f5c6254f45aa624b9a79ad2bb26812bb65768a85010a2bf24b8c02b12e11d0633187409d2b3a5479a82891e89454e0158ff0a2a30a547ba493b9fe224ec7ba4347850e0d1a89fc235204d449614a94c29a2f345c49043158b8a5d320fec1fd062a))) (q (ReplayFast.packedGroup 6 0x4240e983ad06da0ecc1e082870b4630bc298862f10ce0adc131824b0ad24cfc26b866d16ae2d3c6258b3104d212f4b638b508cdb168c29888252d8e041c9448edb1d8e363c7648ed90cda3dda412c825010a31846534825a1be20946574c618e2e1372317c5a30a62322c31796c7020d18be99f8c8b0d461fe4a0e89bc83a70c5c08482f102520f0414383210b4630bc29883970c5e219c15282b701ca3f84337866d1896437c0e98e2f1ee64bfc7d04c2f8b46498260ed05724892f6693589bc963f56bc6674b0f9f063f4c1b18f709537170cbc09570928336847df823f1edd18be6d18e2f021e3b422d2ccb901222d3a298d8f114950e5e6d185311c5d07f60fe966719010c761f18940862f04241cb41fd87c62c3a084c2f10b36103c20d84190eea603418b8109036a49144bc969b02fa07f42d2958a83fb343ca948b0082130bc4207841b08321dd418b83bf0b3602546128109063a18bc6178a7103fa2f62317c7171fca5dacbb3923f17c23c5460e8b28863b0bc4207841b08321dd418b8fd91a1e0f8c5bf4317877e26e418b93db248a05f418e85a5b0e606d4bd497672b465bf405e8d7c863b3094be6815924950c5e1df8109184a0254c06859b0b4a18bc18b87171fca5dacbb3923f17c23c5418e8a1e862f2abc18b8a9a8c5f0efcc068095184a04242d2871f163e159c38b962b18c22e2c44b976b14224cac3459363247e2a5cc7a862e98c3159c38f87172c5644ec5c58b9198c2225a58fc3bf301a025461281090b4a166cac5976b2ece48fc5f08f1502c25fa453b45a5963e2e4418e8a728213309499f85690b3604242d2827297232e4418e83e314125d7c50e4b9196560c5c58b4b1f946a3f622d2c5a52d4a5ae438c976b2ece2c7c0e2931d17c211446bb8160946b28d4544431d97220c746d14c61a6c663d260ec3e31fb12f7eba8908a8a5f1894c1897b284d32d3464c8b4e821309cc13484750c32042218ec31d0a5d2c3e1ee8b3e946b0f8c58248c397e620e2460c67106365c4c9f885792f6d20d6578888b150120b60e28b6e902719bc3388b23111630723a2c3c7167914be03c8160887355d41e2970a82530ff41789371025210e43bd81b5291606d41fe83c101be071c61e83ad2d7e008c32592850b3615a450d933f0ff21a9c0af84d72dfa03dc07983c30282037417f82a5056e5dbc200880f10222fcc42a87210a5e1d14bf894b517951d16a0d8e3518c114be649852f19051cde0da80df038e192c0f09387026e36ba21cc3fd05e204a43bd8c3d036a522c1e083ad26e2166c2b48ae109621c7421c94570e432bc42cc8ac6887310e4a2b81ae887305641fe83c1050e0c947f08fb51b4619bc15b807724963dcc29284388e3b547c99f8569137206d40e397cd29de5ae406c97a90e4e119c3d344b1a67e26e40da859b0a3656dc35381c702ce12c492294b330e512c60da875d0b16108424c944a835f297c2cc8a3482530ff41788c3d26e20bc4258928507fa168c094868d01224b945789575114e20dc0d797c115ed06be0d792168d1b2a0454492832e3104a694283fd0782037c9a4933f09ae142c34685910cde04a45b18b5d0e2e159cb7d853b0e9612544538b0f0a7e20dc197959482535ed45f28b752aea125445388af106e20b4aca8129065e2c5a346cdad16b62d9c31588131669189e64689de89630bc49b885a30366491c19284ad15025c0454444ad91163e64578446397be2ab20d9c3fd07820a1c2318d1111161c5c2b388c1118627bcbf285910cde229c45788ad0e9620dc41a88550a7e14e4390871d267e1cd426b8627247a5b1c4f884950b2a12e425684b103661a3401a94430191118e9cd83250812203c9b19575064a1024407949510224f1c414885526c6203441b8dad0e2e159cb2584630e6e5f6c39a874519422d6c29f84b92d8e2d9aa4ad363111655d46d6539b89ae4cfa9b8c3fd05e230f49b883fd05e24e6c3bd53f98b322c029cdc3fd036a522c1d681b5291622c41a795fb1f920564c4a953b1fc94dc617885a326e21d3e3a78b00a6e3168c619930b0b22021459ccb3924b14c2e9a48b6a929f253c594510b87fa2ff27b5ca8711162c026d7cae12dfa07cc0fb865681fb03f43d34dada6922db2688d34913ed30ce9a48b7e97fb0a1c1e0482580f236b21c1c38327f11d3e543808515dd118e315807909fa118a1cbc77b05e320943bb82f1072e2d5ca3081b50e9e5b9456d474f904a0bc43bb8771072e2d5c65c9461195e333c99f8509198254a463f931b189a0f0c41e4397904a1ddc178839715b64ee44a185150a1232bc65c8a4b1982164444d883926c61516b948746872f20943bb877105e2333c2cb816b19724cfc26b850f0a2a14243708caf149633042b2807901d2110c98593711a2236bc3a7854485e320943b887770b460bc41cb8add1286530cad743978b46159cad78cbb28c206d42c88cb128be56dc52681c700f205649fe88a9115e150c997818a85e320943bb83971286530c4a1871f0b465f840b4817705e202143ff8b3e85e32d3c1788c76872f517c38f88250eee2ff4a30839722164cfc26b850927363dac5c9950d26b60f0c98d8c329ed716447b5539b994e32cc622844307c25252885c5672ad2290a1cbd4610e3e2b441cb8ad299fb0f0c45c4bfd8e3e20943bb85a324c2) (q (ReplayFast.packedGroup 6 0x4fc09a93b90a2a2d1a09ad28515a22b4c2d1926115b604d4b5f83c315aa110c0d7877115b2132455941afad7e2b5456e871f301e517c56c418d827e04940e981090b4606343b8832115b249844eb8ad30c5e5b1c56a831115650636195813f024a074c08485a324c220943f8413f824a074c08485a3031a4a140d7877104d2074404892870b4a437c657859109de5f0499f87f90d46330409f95750362229c45a84b1204109a60d78771031a4a1409281d3087215a499f84d705e209a45ab42f183a604240c6933f027e4a14be08f2f035e1dc435183c102b2135c3fc81830ad25a74092843900e2166c09a87b50e6e21141d68169152e437c3378ca7073a32ca0d7c1d30ef6517c0c6c183024a074c08485a3062e0d240e883e70a624a1c0c68591010a264c4ca8569267a06c49b6853718fe33043968c79035d06360b581d1030601c465c8989130e159c38b947f09ba063463b8ca70ad24cf43d987b70f2231e49b187ab1142567c60b82f086930c5c09281d3021201c41f3843906922d5c5a78c4b2df61c5c2b38591115e14bc3a543498ad2042418b8183024a074c038859b036a1ed4317933f15c20eb41e084512d8e1c7423b8483050e0564b5287152ed6284435784410cde46c454b98e70692416c1169242888332e40f28c768873110466543e783a61dec18bc183024a074c08480710b461dc44128b1f062e05ac0ea8b950f625b2a18bcb57169e06ce2b383e6824b06cc0929285062e074c08485a3087230f4256868d106a222c97284ef2f821a8c99f87f917e62bdc09f8839088612544db84b8896335ec3608d62895b074c18b877b187a042409281b308724a140da81350c961ed442283ad0782037c0e395e3065e1a8c3fc8a970cde1c8221ccc3d0ef63dac1b4c7b527f222c20f2c16d0ace062c998943e836707940d98125250a0c5c08483692f821a8c99f87f909ae04fc4db934916ea2f945b688c327310da60e983170ef607940d98125250a0424038859b012215a4be086a3267e3e2c3fc84d7027e05640e089bd136e061c3ad87b10f66162c41b8bf309262d6cb5a8b6683cb04940e9810900e206d409a83c30782100c06f881106d2071a0d9c183024a0c5c0e981090ef606cc3368109062e04940e9877b03664a1403880910e2e15a47c58b6b02b2061ca6387b283674a140da81352d7e06cc3da83c30046271c67388b128aa1594a2e8748836701c40da81350786100c40893c7030e4ce40ac8169038e04b493e4125912a0c840f28125036610262d1924683cb0794092889506420c940d98409095a2a22204c895064204940d981e5064a102440793632df612b454041b3824a079418b81b283cb22541908317024a079438b866c83cb04240388317112a049419085a30e9e19b498585670b225f9425888a8835f1cac04f4125912a0c8408487b50c5e11442b785b308ee24f409281af13be16644ea41af912a0424190862f08a215bc2d98477127a04940e983c10f6a0eb40da831700e2166c0d7866f03ca28f41a7871d15c24e7c8c141e58f6a06bc33785912df61c5c2b388af0e964cbc2a1818b02b21c72092c1d307820a1c19087b5075a16cc26b81b5062e04242cd8325131e1c840928439159904963378325036a01c4b7d87170a7622bc4568b970f5a1fcc1e181e501ca049406281c702b20dac9218ae12361263e192810900e25a9c4088fb5278e0af4c2b493d912a0c843da81090c5e0c5c45893f9062e1ed445881d307820c841d681090ade16cc23b81b500e2166c7ed871d15c25a940e28fe10e2a38bc254947f19f122560e9877b062f0caca2f8771062e074c0848825112a2e0c54589f90ace1c5ca309271251a1644bf288a9127a22b244ac771062e22549a48b04912b1dc418b85a310cf021404d4825a8c218ba3f8c1d30ef519b66198b00862f1d3418b81d32f7515c60bb83a503450c5e195857127ee04241e58317278a2a2218bc3cb00e20c5a2b8c1090c5e074c3a6866c86574ee42b881092e4e579499e847706551cae02f806324fd19b6a30877a8c5f06d43178019290518be0da948322fa002400b805d289514be2a194f6862f50a418b44b18a86600c457436982b2508218bc4030e562a32178c4eb26a5074e04a81d2826b61cc09a95b083a7106c20c87750eee62e41df810919b6166c2b4933f184a074c228847702c214a4b5281c52ed65d9c5f0896683a74cf4052809f1012017c613412995160214579410982520bc408483170642074c1b48ccb15b20244220c56716aa1ed445887232ad232da1b4c1d3250a0c5c190810902520bc42cd85692d3a56dc1b481b50c961ed450d8ae1038e0eb41e086a70ff2057cb7e80f701e61d8c0a080dd054a0adc11184b10a5e1102258cdeb23863a4c87a905911ca42ba220d0df1bda2eda1b4c32106d24cfc26b92852f8215a4220809104d111065ab8caf198205ac2208c4c86d32b6c0488a7c83a70c5c190810902520bc40e987b5096226444c78ccb15b222c4391816d0e2e58ac44a8897069e1fdc3f8837306d20f0c25ec1592b4512c60e983170f6a06d4190810902520bc42cd83ad078215a42588ae10e3a4e7c7f0866f269e31da0e9c10902520bc42d198f302120c5c0e981c3038a166c1e080d90ad25f24be694ef2d8e5dac39e956e83a70c5c19082f10252) (ReplayFast.packedGroup 6 0x24f40d998df0eee53649368dfc83672a145b481b316f924f649e87771fed24f65768af719ed22d61169247116a29ac494d8df0eee5364ac98dfc916b159c494871f0f7222a41f1859113dd081e38e822d075e1f0c45a8c9d16f606c410348b58f8612e43dd8845968a1ffc5be47bb810a33dc0c28c8e8e3b163c1168845074634044438561116a01dc49787bb02b2247c5b695e109ea3fb46d287150e3922d62c7891f13ee4e2453948878b1e247c5e98a88908b08b41d7891f09721dd45a48b83272263523bac58f27124db465244b98ee63fda23fc1632a3e305a21ed7272bca058c204d8a3039d0cce2c7856109710cb6204832d066610f42da4333877e0ccc204832d087a10941f78bf2887b0efc19995a901c206d40e496f10b42104c922814f0a9a15542ab969d15c253a43d34409845a0ccc9ed95c9075d0cce199840908fe0e841df843d162e621c5cc8bda887b0ccc204847f077e025421e8b7f1fee31c43ba83e31a1d10f61d188450b6a10741d183a1087a27dc03b8323110e02946ea443d916a16d420e8413310e15a42cd83a1074629cc1f190b5070e283421e8df12d8e564a422cb0113be0c8cc4385b5146a104c8734333881211fc1d083a306662c5c5ea8a990ac2163cb9087bb2bc2056438a960b25562f02199c40908fe0e841d183bf108a0ccc316c0df0c5a582a422c93d108a29bc5bf89611a112116422832314d615849a18a5e927b2c0449e89de88131024b058333077e037c23f83a10c5b4b6cc4d81cb2a02160c2c4862d0742591cbc4462da38a559a204c4090ace29ec23f83a107460efcc4385b5083a18b45508b190e3e22a42c88b109543168c0428dcd1799261e4f1934b141518b62b3862d130e2a845c0871f115216445b5498780ee15a42cd816b281a1e44450962b1b4a1c6c506462d8ace2b1c4fa89f90e2e18b4bde8b8b1722261a563c5a3010a2b1c3168a5c958f159c2d1978b1251102653d847f07420e8c1df8409139a2a1c53a8b951541102653d85a308fe0e841d183bf010a16d420e8409158e2a845494ac78b461d3a550c62d0646261e38b898694f711fc53d83a1123e2a845bc89f3116a2c4a550c91f010a33d438b808502d60e841df8c7107be296ca7c8ba094f711fc1d1836d077e247c4ee8ba9127a2bea23fc3bf154229ec23f960b012a05649cf8483159a2d24b908c9c89070d3c5db84132ada4fa48c4447f94f62a841df847f159a2d24a9b8483193a621c5cc8ca489072b3451e856120225c84644815915824aaa23fca7b154211fc2419887158e54a45c14ac78b6a104c1df8c052ad910f652f8a73087a299a241d88715120614582447f94f62a8423f8ac726da2dfc5bd89f70ac2163c27f901130822d8c42c885b26c64f1c0c484830e8d2b1e5448b0113be2bf49f194b694f72a845ba8be5310e29ec2b38ac716961c7c454859116852b1e2d180851b9a325253dc5a314f602145634be5877e2a845ba8c250ace1c5caf08be4984b247c5644b75877e30141a79586910f54acb638b6d0eea2dd44438b8295430efcb9395e526f2058cbd480a70c06073c0708aa1182f593c93a4c05a73e55ac1aa4877832e21da5f9c7791fed2fb67f686cb1fdd2f966388be5168a0f7c61d4207840e31aa5f2c3db2b752ede8c7939f1ebd2ea65d483a1074e2b225d4ca9507462ea25ccc3e318e12bde602816b192d1ffe1ee97630ffd261e8a59401228925064a089871b3609047be4add95ee2b74c56913e972b10742da412982522c125a3c71f2ee92bde56e8dbd045e371a56ecde1315a412256ac2250446173497e4a979a1a2c4a4dbcb8d15dd2656b2a8d12931f08dc6ce4987928208f411d8daa92c3163c03b87ba927b0c8c4224929a3a227e23ddc56102d61eecacc48c3a8ee2e620eac1d517051696582841f19490756a22885703aa16945a448bb802a4f922d7c5af235106ee07581ba916b0c8c78f8844912b25f49d348858d72458a43bd83502811c9ea98858a8a1b152c39394ee837713a434a887682874fd44ea40fb8a1a03ec2aa8179028503ee07d938703750b6e44282da908b52e47db48358d7e511a412c13b29f918d61288634901f08cca0b4099867a02623f8c289283d034614580d08fa704247f844cf899e565a3dbc10d19a51ec62f193fa8f5b0604bc945af881e16ba3d5c1090f0504b609693348ed7154492f47438b221d0a0a7c413029d16ae2c685aa8e9708e4882457d8af215f23a4c1091fd11cce0758732895f153c257440b845a102a39bc2390fa51cae16e93568e4308c44b0471d8a5a11dc05246ab8aae2f9c3b4468da8a2216a336c4ed14810dce1b983612b891696a39935a8a774e3c5f6453789d232ca297ce451cc2532218ec3cb063913be739829b207113760fb951324a110e60d8843889930fc4a3244b983164f242d344b189f613d465344ad87e224a2241c715305511067d8841b1f3910e61ef972487cf06c4651975c873b00ac80c434984fa224494a432b875a22ea18bc08515ed07f674181fd22e50c46876876a85e331046c642699c0636342548e0c83fb12a48ae41d38e2a4d7a09ad6a52f9a10cc0ac813520e1049603c85650249042608485b4835f1c7cb15418d9e3204448bc413facc207f209ad405030d049627e96a712a218ac35588108213063408481d3024a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15aca8f83ff10ae4df4b0487530eaa2fd438d868b088a03f21ffd7cf01e5081ea9489368317062c07985610b1e5b120c5c00701e628742028bea82c354a449a4125878224a2079c0f3024a03cc22f8007031630c41038aad02c22cac0da938b2a522fe20b0c3ff01e6117c0038161040e2ab403c952d185a4cfc26b818b0a7a30c21ffc3ff01e6117c00380951439117e07983ff0aea117ca2f8a1c8aeb0ff4079818b08c71dec2da445f88c615d4c5a845e8aeb15d41ff8b2b01e60584231818b0212117c1ea86851cde5afc60a8945107a251a342c0f302c211441ff862f155a0584084954b143915d610380f288c70ffc0c58c3087ff0494079418b81e6062c00383ff024a0c84231934916550ffe1908109036a1ed40b081c902b204945fc83c515be2ab20c5d88701e730a42ba868d0d0a2aa439980f300e205642b3816902fe062c5fb879111425ce2079c68d07fe28644a5894d182a05fc5fb894b129a0ffc50c8179289e1a1455487330c96159c50d96fd01ee03cc1e1814105fe103400387171fa11cce1ff8a19036a252c4a6868d02f2513c0e3468da48a0f0c3428aa9117230ac3da93b317ee1664003468587fe28644a5894d0d1a06d4af845758d0a2c9a1ffc3ff0e66001c1e2881317ed0ffe399800707fe2aa44098bf7080626cc61443ff8e66001c3ff81b50ff2518c3da845f17ee41b41ff834f101a1fdc400836f07720bbc1e085751fed204e3ff87b50ff11ffe5938733000e06c4b0f845e8ff31ccc0038c2b27ee30a2399c94b129a1ccc55487f917ee30a42b387ff18561c5c3fe9739164e225c1f797352b451ffe3fc8bf70e6654a455447f9a7b61a32399c7332b922c9a399cc290ffa4ef45fb46a7836224fa346cb2718521a160428c188a7b14f422f462b8b1e2ae22cad8210ef91306c1792570981158e274856129624f4a284c079307213ec34641258a120494b5f802302c2114408486a7182904962da81250212166c46388c9036a24a40e481cb13a2059ca47986907861d7445c8a1e8a130584228933f024a04242d18c0b0a2a0254342894f0ff2001c315881323d9081e084816302c2073c22897c8824b04244a881252d3e081c47e816308c21652103c125021224a2092c161040e621c1038951000e049453b87b50b322a7a092c007024a001c03c82070ac611444a8810d0b46142459497a316462c942c881350e2a117c8368b148a130424399420788a225440868109040e261c03c8509165a1cce3178da48a13254410385a30ffe2ca450589510ad2168c3bb85b916461424592873308bd1ffe1038569146a5c743ff8978946b168ca968a0b800e1b4c22f498794ee2aac0868569021206d49b3862f267e07240e586f902ce52b406942078b4618ac27e8987040e2aba4c3c0790c561adc2288951021a1a143fc8987183e2cb4337862f1c0d261e27e862b0b46081e38f820708bd25462d18987000e0214c4381612a5a11444a889b78212058c2ca49519836307c552871f12a1261e2d1982708bd23ee17f88fb120925869248bea927b11ac23d85589253058cabf438580da0e12442c88522be459c35d9168910b221436286bf22dd22164429160920b485436186c9244923ee36086cb243922d67249069094e4192443c9051f6121de1af8f72908b3e14c5f82891f611fbe3cd80cc8f871bb4abd47bba4f240a23dbcf8520320a6c72047759786282a3a8c9b716011c7628396a08d231a449d28a5125e629a2368c5ed29e109e62b687d72b965d8413c4691a34e1edc67084f119e918b607097c28b4b4f1c42a86d0877f13d427d8b5a829f0efc0a78fd68b2b5f240e7448382b21c5c3f7446188fe4de2178cef105e2045408d8e1a884b3d1414243af8d8a45121d3c965273e3d4a080c42f0862008c08094d487471584af043359b7654fc3ea432d88c253fa103c6912a2a4ffc3a841d58e0e15620d9cb8d16d5053e1df832d066a06cc0ea81b52b5a1684b4d81c927b63014ad48ff7082661a40a797a92312418c1af91d883ab0efc0d995a9036a0cb419a95ad0b425a6c0e493db180a0f0c2129869029e5ea4a9941b3865a06cc0ea960b066a0efc06f945b0e3a081c0e581ab07424e7c0ac8b8707461dd41d3891f16910e9e9fa848287470e8c2d28cf70f7654a464e43a382b25c842ca8acf31aa613c5664207865a06cc31683ae83ab0cd41d3960b01be0efc43b41b383660cb40ea83a30742081c3e18a75162e2c6438f85672a5a55923e1c32d0366075410383a1066a0efc3e195350eee4d9ca6c855b020e034c4c38a088f8706cc0ea83a1065a081c54b858f2712247c5ed4207866a0efc68041d5865a0cd41df83af074e081c47d81d52a5a1dd64228b7a83ab163c4438561123e0752103c71d075e0e9c19683bf040e54b464f8c70840f247c103471d865a1dcc19a83bf11690ebe0d9832d066a0efc1d787c30e3a23ec54b891f0ee923ee3b988b5884a0f0c638471d962e2c4c9fa8b0a836706cc196822d0e3a18b61df83350c5916562c781b1160a23ec5799819309e229c29c8595295e4b6cad3815f15f2124c22680f51e791c760d9832d045a0ebc19a83bf01be582c11688768b4b2bfc0c28ac8840f163c9c485a483670cb419a83bf0e3a081c1d18d01036622d4a968b7a916b08b44948b9919ed06ce68088b5045a) (ReplayFast.packedGroup 6 0x103c480442f8c560842216d4070d9a1bbc20fcfb11f0a0a3c72044119f063f4a207c40b12b510167c28fd506be40721ffc17302c65b84bf0421187fe0844202840f121e102c4ba8599137d103e1e49493137d102e39681f503f20fc40bf839e880b00744c583ff8212176c0f985c903f21c64a9942d38de203ca108c21105a616d499f86f9003a1dea1dac3c1025e04f449c42d3803a0b4a108c01d04220b4e4c589c3079626acb6b89be859b374c6a2421183ee07cc08480210ad2175c2e485b32d564d9a103c1f703e6516caab800680430b34aac8006803b00742eb8207042210642e4841b029e001c0fb81f30ee61a0478a401d8022175c010820704221064007801d0b92176c20790550836053c0f981f503f20b4c34086e704d6102c5d38d3712490b4e10382110832106c0a7800703ee07cc78a42118422053c2ed85d70b921c643438207029e001c0fb81f303f240ac4b3903706c2071474a4211aeae081e0a7800703ee07e41da85d703e617241ff820705a608448268291257e462a1dac14f000e176c0fb81f303f21014aac83b5082656fc4b24405882a0ed21ffc14f000e175c0fb81f30b921a1caac43b5829e001c0fb81f320de44246068289082216ba169c207076a467c20e91da840f07dc0fc90f1083a08420ecd6f1000d06ae084957e81bf037c003410190224f1c406937d27065042053c80d102a377c9d1913103b1008e00881f72a25007eaa792a3008e04c200cd35b116e4ba41ee814f000e0d3cc6a83b9035609dc73f401180460ffc05384bd085a00442ea85d90bba007c2e380192bca5a744dc856b013e04042d482d3131a23c446a89ad0e2e268427880790da6081ca3f89c512ee1a8477b83f1050a1be46e442d3923e12f2080c023085a579400880192d3a15ac04f83ff014e0b4c4688985020223aa169c42d2bca008c25e801100325a742b5809f07fe222c46f890b118a0406080978c8047301c20283ff17761a2c21780230862605473780a7097a26e41698091121624744b484ed083d10161ff842f004610c4c0a8e6f021a029c25e895f120d0ffe1ff8405014e12f4011842d2bca5a744dc854d2e8a0b4c04888df12164f4448a44058e3a008a1ffc42d2bca26e4053878307fe5a7421680110b9e171c00c855b0ad6027c34886430a3e486c9068e05099a36cc22b868b11a626744d2832508090ffe05387830b8e175433f898d13122644a0a8c070a3d029e05389b90a7a0b4a053c4bd2ff221649b1842d2bca029c0a780070e2e5cbc47740a7897a10b42ba885b014e0ffc2964575aff212f2168c14f000e0b4420d87b68a7b318cb4e44bd885a029c2968159137227042c7969d0ad6269c2a695e511ee008cb90892f123201e4ba288da883f26c4445890c880b36fc3ab418d831a3b0a1e0c1b503110b4e4cd89c085a3053c71d8006840f133470286e30b520c346ed419f8b1e4f0a0c4c109039504c673382d1000d03f60158ff11f46407c7db40f385a6420400340b987921d12003c13101fa001c9de80fd000e04c405c80f3123e0624b8d8c30831303cc48f841f165503f61fe83c101f904c607e83c101e6081c05c80f30ac25f3c42d93c70262247c618895312aa2fe420f816d165606241f784bc82634f6c07985612f9e215c6ef891f080a2caa07ec13101fa24a40cf89e511fa117a0cfc19f000e03f4b9387150a7603ca0cfc0fd02c64ef4602819e8a77163ca1e445fa5b642a2098c131036a4de407e443d878a30e2098c0f308be03cc098891f083f4db45fc419f9c7a54ba098c0fd01e604c427f841f308104c6098843d033e001c445853a833f1dcc0cf453b821a03cc4798fac887b03cc48f8c2c81fb03f40798207923e2ab2098c0b901fa2abc21e80b901fa2abc4ab895908c103f607e8131000e4f6c079820708bf247c5954207840e03cc2b097cf083f215c6ef94ff12c10ffe0ac85a4840f107c098800701fa4f6c4f288ff11fa03cc2b082072f9e216c9e388550e5a0fb42cf83ff16422cacad3941925921ef220fc0f30ac25f3c42b8ddf080b5d744b043ffaa3e4f6c47e88ff13ca626cbcf95a6840f02e407e8131000e4f6c59680f30a76326a098c13131a203ca0b0d3852f9d04c61e483c301fa0f1c98d8b1a81fb03f40b0813083170eb41384161800e20bc07941318262283c07e800701e61584be78863102e15ec5ee413181fa04c449b893502c2305458e4161a692001a098c0f301fa20bc00340fd81fa04c40b08b2b12a625541f78aca82c302e4618413197f2107c07941258ada058c2b840f7b1563e1205cc0b901ee2cac07ec91f01e503de079858f271102e607980fd0c9603dc2b097cf10ae4df405c81252e8a4e1c92280232dfa0f0c4989609128d049605c815901e603dc2b097cf10b64f1c0b48188817303cc07b856101fa1d340da85a30392071caf087150a564aac2a6974524fa491405c8131201a103c3be40f781fa286c07b812527c22ffa092c0fd036a03dc0e380d5143603cc47188e1154a415ca258a9d2e8a03942d58aa681ef03f450d80f302c6238c47080f7078651d455640fd82c2001c07e812501e627442028a9c82c303f407995c927b6274454f8725153a543445e93a30aee2a9207ec18b27b6081c0b080f30ac254a45078bdd07c203f45f8983910ae4df45c98bf881fb)) (q (ReplayFast.packedGroup 6 0xa1c726495f850e4bba18ac287062918b631680068f770a1c3dd495ba51e001a0a7c14f000d256614394ac86930a1c1a44311850e0c424abc2872ab52556143968892a70a1c8604951aa4a001a04cc2870131253e14394128f1b1e3400345cb850e172a4a6c287197d252e1438f48841b0a1c1064947850e2f82413c287104d25161439326927f0a1cb3f4313850e0c4a0c7c287031d217e42f800692730a1c55a4937850e4c3249ac28719a924c6143932283bb0a1c0ee4925850e4ad248ec28729f5246e14392408caf195c0034919850e2f8a448c2871121245e14398a4922b0a1caa94913850e5c52487d7d3000d2436be5800692174d340034907850e4612480c2872ef121fe143887e91ff0a1ca7648fd850e59aa47bc2872cf523d6143968091b70a1c87648d7850e5202422c2872535200e143954e8f1f0a1cb5d474f850e5552343c287247119f614393368cf71e3c00345af850e4a822bec287253d120e143929688270a1c91d42c5858a001a163c2c7000d0aee15d80068403080400343e7850e4af215fc2bf000d0ade15b800685930b2400342c38586001a156c2ad000d0ac6158800685730ae400342bd857a001a160c2c1000d0ad615a800681c3038400342b38566001a155c2ab000d0a8e151800685530aa400342a7854e001a152c2a5000d036606c800684130a1c1044341850e0d021a1c28706850dd633d8006866f0cdc00343318662001a197c2870d0d0b5616a8006859f0b3c00342038406001a182c67d000d0b2e165800684fb0a1c13e41a3865e001a06bc0d7000d025604a84631079025641e8095034629c441e8a6f0e3e235c0a7800702122974042867713ea06ac1e081dd11a203142a683750b66200c26b857c834720f40d1830507ce104c5438b0312f2120c0d54413836644321f3c9c716fe21145804305829e001c1828b7f1a1e33e43fc8978860b02541828b8116d6053c00381af0e2e5cc444b4305829e001c08481ab07820774c52854d11a24d9c1ba8413060a16ba0d1c1d1107a0f9c04288db0e9d05c60b881a28e9f20f43a789af11ed236e41e83e702d6021467d871f290e317a1f3c9c707ce23dc58043e7829e001c1f38c6e907b20f41fe8cf5171a342241ec83d116233142cc8d0881bb0ea406e832f04b6195a41eccc518d2236c41e87b51a1520f666283cb107a2de4a498d08907b23d441e8afa91eb33141e588b91a11236e5bc98271a11223614390d92cfe21fc1068540907b51941e18cc518d220f444696f71a1120f6a3283c302e626ecba288db19fe33d441e8ce0836706cc47a88f9987a1e0a47ac1732766007442287788367244c0d988f716f106ce2d181b311ea0ff4190878291ef0424230d7272bca058c230840891eb0ff461e877e91e7053c003854110fe555a205c14f0815176e2ed902c91e34b4ca5f401fad02007a349cff11eea0a5c7db43e18d260f84a4b857931b51a4e34995388023004460948ef8022513a475c0111829118600884608c5b0044316447f802211fa474c0112b9d137600884dc91cf00445ef4491802212423d3c0110f4d238e008944a81bb004406e473980221ce2470c011301518c6008863091970044465485f8022217a07ac01101e9237e008905682e300440b848dd802250ca46dc0112989122600884888c6f004431b48d580225682469c0112f592346008986891930044b7a48c780225bf20bdc01102f5231600895f0910f0044ad1415b8022056a422c011171d204e0088b848fff00449d745df802249d2277c0110bbd0096008802483af075cc11829109dd1fe69ad935d2f711ef6b3e92ce85370a6c727479182121dfa3abc14f1442001a3a2c31d24ca2d62399cca9195632f42718cc48e3b3c947f283631ee5042e0858f248d1b047c6a746859d320d7c7424681910e3f1a321c41b06525dfc7ad45dd80223072220c41b05fe053c0038e411f0a0a3c22045dba1f20d7c87245d9805a08c4aa645d5829e1b3400345cf8786053c42280068b5341bcab991f485a30d847f2402b85a2053c106814f000e00ac2d445c788ae1cda2d4ccdb0b5240622d5cf5723060d848e545a98832336c7f041bd829e06f22d2c14f085d0b462d282d1082e336c0a78f41000d16960a7800705a2336c72142d18a6a0b422bad57d1c391336b3a8d208537133414d9171052a133229ec583038d0b4666d82d08a6b053cb3f41b383662dfa28fc2951ae1133675f82971d0110c6558947d038a10c225ed47d08633dfc8928e9906be391a217d29f016a070ca6e440f885e103c21884df09d233d2218d591085f298c21784e709d6296a217ca6314b2104627f8cec881f33fc53284f519dd102e1ce80068423004432593872df9007600e840b132600742058a3b11d208440f981f92f52163c38b841128b1102e108891f042210bc205840f0c5612ec46e440f842210bc205862b0b1e246c46e840f3195102e0b1840a885f07442058211085e058c25e88e7097610c4207897e897b163c0bf92450786632c47a442f881608441b683c502c610c2205c211085e102c25e83c3099a247c1ea896a899b246ca3288f90ac2578438b89c8897b08442c798cb02c214cc546840b0bb64f0447c440b885e08442ed840f123e245c20593c10863100c0b0880d0a6a14cc2b087f7249a239a207c3c5078e) (q (ReplayFast.packedGroup 6 0x396c1af90cb215e149486188d5045a62cc43042118ff2020c07a86b7056608bc41f811f11aa239416b83270fda1fa43e687db04212396875835f12d1235608f84a5132607fa41fc22f010603d415982c91d0e39b41af8ebb0a4a3ab4aa487c911e23ae436b8ebc8ff31fe407a82bf0dd21b9c8b290c701ea1b9c36a86e901060acc162822f2326488488a852511e248343e495488ff303d480986ed200d1aae7bc84530bce4fca271c309176511fe08d80c88107020c16481b5038d020e27180f5060a0b140a780832b7e300c383978f11c90e7e1fc839e8107053c162808311c90f5e1eb89e28107138c07a8305180656fc0a782c9003a071c041847f2fc22f9c35586d7181d020e162810b029e0eb41d982c501ee03d40a784e30592071c0dc8587058a0c146018715057e19a400e86e70dae619c1e1837f04da235404198810ff220fc94447f98ff23b1a488c9871ef52396084877d01ed1e46084877d0599138e1628732863b1d1418e83c70c562cf207ac14f058a03d43c880f5058a0b2427181c702aa25aa3c8c7ab01ed1d46b26923483c7519c3858155240e078a39cc37915a91cce587968d1e6118be824917906be44b22ddc5170b760d7c8778e8b1bc6239485245bba2463b0c86988e51c21145e8cd835f2465138e0a787aa87af18ac4ff42118b76585207ac99d05660b1416482bf003a04240a7816302ce057c3c183ad07660f5c108862f01ea167c0af816703820424a5597690e66145cbbf84e3232503d607a87508c5f053c0b1899d075a0f5c1d981090f060b1416482bf0e725da4a55977f003a08440af8167038204244cd873315c2138c2a587910c5e145c07a81408e7307042a6855115c108460bf821087af26740a78163076608b41d6836d02121e0c0af816705660b2415f801d07ae1ed40bf924524fa1ce41bf86b104f73ec47208fc71f36406c0569361258609ea1ebc14f02121e0c4ce83ad058a0afc7e383d70e5a24443b483772ed21012488c73d24c656fc20243d787f240041eb831d12221d124d3c5a10b3e2696b0683f91af1138e00e84d709c603d40a348779fca21dc7e4499d829e26724d0c7072b7d1c3e387977e933b04243c18fe68c5f058c128839f07f20844317499b9ad235441af8d849327436c0014991860a4b12214c355273e0034214498d807e426caf149899b62406c7d88c3f1c81261e795835d1f9d26160b183b292ff392c819904120ee41e44bcc0ad0e551e463c8919292d34444292911887ef1cb41cf42cd859a41444b4919c827f04fc1fb920b20e60d7c8c84977848252824bad20b20e60d8c7b0496b9e663e124b4c3631ea1244e7de8e3702223b5a482c10913ba28e4a948a6c8e6715ac57044e194b21384527466d9eba13d433644f989f2291c27b883c89f313d42798a4889cf0424399862b09f213fc27389f0918b0424589862b17651cce3998cbd09d6291a399c4ff09ce291227cc8c509d61eea271c1090e6618ac271883d16c213845b944e3821213e446284e316bd13e627c84e716b923ee0a589fc91a70afc1648144918b04245b8862b197922160848b690c5632d23fccec506ba3b3a3ddc10913e618ac52342658bc609923d1cd2d1a4e0d7469a479ba1de0d7c89142959a5a34cc14a8d1c8c5718ac3cd41a7834e126461b479b8792524c084879b02124db464e801d02ee5b4c08481b1079229ac9ac8c6a8f374d2457e47519c3e234a366c6cd0db7071438e467b82c64f02325d2cf0bfe0cba267d0d3204e0d7c852449b81be0cdc0a544918a265fea1f7c15700490ef60b388c711c601a43d34369836a1684a98858b260207840bf8490867f037c4fe432b8eba1c9a12fc5e30c1e08e431941df910a23ec363890481df1dbc36b86308023179c22b874a800f007400381c511de51c400893db312a0d5c29685c51e51004692d8007803a00440da88c50c9603ec2d081d1038e0844463854d0aae05fc0ef832b000e0da400e8011036a071c10881df0c96231c0e880fb143623142a6855702fe0cac00380c30b42162c289814f066e124415981410eba1d94af188c90df9001e289801d118e02a40af810d0d6e1614060849b067e053c19b81412bc608b41de80070cae584412f91551e8e0fbc07790d71cee44dc452913281df0c9c3f487eb0f461e6c07743ef9dea3be470b88a51dcd03be077800100b24bec72a43bd829e5e3c1fa433f8f762ff41de833f12cd0cae00e8011036a071c10881df02fe153432588c7118a03ec2d0867b099e1eec19f83690182126c19583bd95ea0cba1b4c58b1122030a0dec1bd029e2b6436d8a87077a0da458141bd8db62a1c1de8b030ea22b641f793db12f24ecc0de8153069e43a455e4751a2161b6c543875115b22af448982770ff20f0449f90d9076a0d1a3fcc7510f063fda36dc6db0ea30ff43a883bd310e2c0a36dcabd15b2609c58040a787a6039c05395d4877b0ef456c809517450ef60a78aef0db625e45438abd07d206c41de46db95de1fe40a740958e9a1b6c04a496583560f040bf927d02be059c058927f00d2009236dc96502ee0074b6997272bca180c2b681632782300c38389690b4206d436d94bc92d34ef4b9387150b460374aae936f16fd2596aae8b0081bb32dc5c68cca800f03740034287850e542a00fc287003d10be143842e92c3) (ReplayFast.packedGroup 6 0xb24b758109029e1df4162808305660b2407a890b057e06440cb86d7034e01443128305003a053c9d6885f07660eb4a4f84910a924e54293421180a208f408681a70bd20acc01996150f9e1e7c06480ad1f3e0d7c7d74191834e01442f482b3058a0b2415f947d0d0a176c11e80332c2a02b43e7879f260e0b140d380f5003a04240a781910c16217c9d681eb8efa0ca20c8c083058a0afc028862503d609cc01f826b059203d40d3947d0d0a17a411e96150fa2214c35b863308a220240c881991fce03d400e8109029e34643be861f275a217a0f5c2bf05920b1407a8051034e51f434282b30bb602b42f4823d2c2a1f243ed93410fa2214c35b801d0212053c27183290dda1b5c3be93ad10be182c31991bd023e13b450141a781ea07ac36b827b04222684041852500a2189418282c5057e04240a78a112b7e300c3be85230b3e303c11280ef04e6069c22892431fb503be2cf8523142203bcc58822b03264b820d3c59f003a0184b9981a7118d07ae10880830a4a01442f481eb05660b2415f837104a61f24adf8705070a438c8ae91770ca610aca88438581ea0afc29286d9070a490c8ae4385a2ba114c8b24371942203d41c2827b0422020c29280510bd218941ba82b3058a0b2415f839f06e2089490986d90a2e444c758920d04a202b408f94231c050e7e8898eb1015a58541ccd30926810e1613d821100a217a40f582b3085607fc3e88853070a1834b1a8457142256fc38288690ca63744b2b825121f50e1610881ff0f9e208413d80f501061494028862506ea0b1416482bf14220dc411292432b1e0e1422986d90a2e094470243859c1e09448e743718b3e167435a8d82844b089c1128523070a122213dc109029e09ec3be859f06e109ee07a95bf0e0a014415f827b0422020c29285e905660b2489e85170db242cc8db90fb239e10ac0ff8653145d0dc6041816301ea1b5c37680830a460b140288625057e09ec13582c905661494108837113421adc1cc83710bd20e7c981844f235a46cc6f3883521e5113e22b84531bd10e7e85690972156235472a439987321144981924321550e66af19603263109ee15f82c90566014404180f50a4a08441b889a10c4a0c1435b82c5003a04240a7852311ca09b40cb8a112b7e300c1d68399263e09ec36b877d181e0e042ac8c37118e12641cf844e84f703d44d08083058a014431282bf11ca09b40cb830518060e645088523042214940a78197075a4c7c15f82c905660dc407a86b7003a30dc46380bd093209ecbc7814722fa0e7e228930324863e4213dc14f075a0db407a837505660b2415f86b504f50e660a783ad0b4215442cf839e86e317a4435886d25a61f2c0ff9615246a094c72c8e6b0002183ca15425383fe585473d42118106014431282c5057e08b411e823304221f54430819730de427a108c23d045a053c1088523261e26541bf960d1abd084611685f12c41014604182c5057e053c108805104a608b41b883990be252846f545f19422595a1ccc3990a464c3a1b8c22d06e20d7c8c08d670be50dc6116916b06e235fc11d930f1c1206641d942538422014407a82530be20d7c3b592190dda48b23b5c21100a20b2412985f106be3aec15f916b0566446407a86b7023e353c91486d7245917c6129821100a203d415982c9057e465c743912721d617c401980ad246a1f243ed9341232a1b5c8cc42538422014404180f505660b2415f852504a644d48d78e9321ea07fc05688d50f9246e43ed86d92682470a244c01d00d6018413985230c3e2484383885e84a70844028808301ea00740a7825307321224036806b043e217c38385230ab112260a7821100a20e64244854b0aae0e1cadc4489842203d418284890ff203be00e837f180603ba244c2110ed612241bf87f9942208aa3b5c0f5060a300a244c14f042201441cc8083003a1224c398c370b9b02f44634489829e0844028831d1ff50e662d0859f07f658346ba425384a62844113425381ea0c1438c806100ce03d429286b705660b2415f86690b9a08941bf82530db21bb4b77922b1d7a446c1788d4e84a70acc16482bf11a6094c7758c8b11f5094e245915f1cfa456c7478ddc80a303d416282bf0dce18640288d65227a18bc129876b30ba445ca79822680a303d400e861910be1b9c3748083060a0dd415f814f00a208b41129657044e4b7c465800900260054036818102ba1494610801d30ba12241d9415da75a1c4c2c0927d07f205741cc405181ea1b9c04182c5029e0144194899b04a617ce987815d83360eca028c14f01ea186437386e901060b2400e85250a2e094cc2e83b32cae089c028815d0026122228bc987237d084604180f505660b1416487f904221b5437385f3107e145c2928969130f46dc46a8e9a92d303d437386d50d6e0acc16488e504ce2622472c14f130a020a28bc15902120ca426785bb0a2e01c40cb826705c62e84547858f125d20fe2f980f50dce020c16282bf029e08bc1168add316642ca2f9c0f50dce020c16282bf029e17cc116913d31662b722f9c0f50dce1b5404182b3058a0afc871909f22ee18bc47885250f9207fc8ae42118ff2020c15982c9057e08448938e7d21ba0d7c8b591350a4a456c2f984a525fe0afc162822d10c2065cc37916c84231fe404182c505920afc0a782112142)))) (q (q (ReplayFast.packedGroup 6 0x64e00e81090a92084418e8bfa832300740aec15d0c621b5c409985482bb042418e877d12e9054e041815300a1028e041805101ea0c141ba82c9003a028c36b815d10261dbc3888dd682a749140bf815282bb028c084814f0ef9028e0a782c501ea01440418305003a18c4051819101df5c9c1d940a3a73e0eac7ad408380a2020c1bb92070e1610a2041c051111e01b416282bf04d6014403682c5057e028c3ea80831fcd028e1c48ad4810703d437680512b820b2415f801d2e4e10a41c480830ad603bcc3580a3014a14b447688c681df15acb9380f505660b14164890b01ea1b5c376806d05660b1416482bf0e3a03bc290897d0f5d020e041805101ea053c21483f10716007418283751026167c16482bf071a14ac293939508d6126ca2682228107053c084877d010503be08489fd17422a3c9ec8b9c810701b41628051029e0fd41bb82bf071209ac07a83f9036a16841c5899101de3d6c3888c3703c202f426595b308421c02036c051029e01b40ae91e702ba03d403686e70daa1ba402886b705660b2415f814f0326069c0cd83ad057e0acc07a86d50dce053c164805100da057437486b70326020c0d3419b86f6066a0d3d15723f64824755868d221d064e116819307520dec1bc8cdf0337491418e4193845a0eac1bc808319bd06460f3831d2355057607a86e71fcd03bebbf83571eb60ecc1bb89750107519418e406d81ea1b9c36a8051060a0dd4162801d102618c43b395c10e225dfc9038f5a80a303d41828375003a0644036881300a21b5437386190ffe1d9a028c06d0e9a0b2416282b300a203bc0cd806d05920b1407a805101de020c182801d0db223842928e251ef61aac7be406d81ea064403681a70c3a1b5436b82c9058a1adc02880ef0db20dd435a84b50106064c194852520fe394483d9075023e114c01a85e7043d01b60a78109057e0b1407a8051032203bc0c98083060a0dd4116806d12ee36dc2f881ea80db08b400e86191aa65944b3992df00da01ac465815d0a46345a0d3c109029e1df416282b3034e014481c41a7858a01440d3819320b9069e02882c5059204240a781a70efa39420d3c0ef00a203d435b82c50d1a3c820c9c19100a20b140a781930b42167c1fd960d1a99064e0c8808301ea0074084814f042a17cc0d3877d275a217c0c9821d0759069e0c8814f010617cc128822d05920b1407a8375060a0144077821504421adc15981a68443007436a86d70db2187447086b51ca2464c843907f023e179411082512cad088625a907f0d6e36f40148459043e41d4a919394843f1294421421580a2020c0ac86690e2a0dac3f99708834f40e47288dbd210a02b408d960e83373db47be8e2512f23e02077c051058a0afc084814f20921df407782bf058a03d40418051207a35240c8801d029e4eb442f8193075a08741d941938326066c30f40ef857e0b1407a808300a2412436b903d03220c14084814f13421df460180ef0edd064607a81910dce08820c8c2c500a23df40c88083029e069c10a83a5130908560a7819100a20b1408482150f6a1df47c2421581ea053c10f81a7058a189415f83b3045a064402886b705660b2410a83f90e9a088437686d712fe3db47128f810d1a3dba112cc37003a021c2e6814684430b140288f84842b04241fb8214843f0b14312814f034e064402880f5060a007408485550aae05fc1c08211042b1df418e9072842318c436b86230ffe1dba0d3c05101ea0acc16282c9057e04240d341918c4a014404180f505660b1416482bf0212053c0c881a7829e40b4830903d1c8e1b5c3be80ad20ba1d34395419187560eb40cb826c80a30b1415f814f00a218940c88215043e09b41d582c5034e03d400e8109029e094c16280510c4a0afc10a821f04da04240a780f510c208440d382b305921cbc110861b089616ec3be87b504470f5c0838c8a8443188c36b8404843f06440d38083058a04240a782250326066c10f82210446590c113838706fe18842c098670455088610f8191010608940cd8193034e03d400e806d04f60e1c11085810e26217a13dc14f0755087e0d380f5058a0074084814f04f6087c129427b844a06441d280830336064c0d382c50212053c13d877d133656e213dc59f2b7108960c881a701ea0b1400e8109029e08941d6821d04a7217c9d6822b8efa1012112c191029e0eca10ac2110322020c01f81971a2a06440418197007e084402880f50d6e0acc1648225047a08ac1af821504a6183c13d8e891cc6194c3f887df08a2526c70a427b8c1e08f42f4814f1a064b343e487d125a6214c1d6863306da11449b0949b1de5094e851908904a6394a10ac0f50dae429407a81a70dae089416482152dd508ae02882250322020c0cb8211034e03d418286b705660b2411586d704f63b0c10ac0510c1e08f40c881a70566053c68187c925a60eb41b6879b05ae085213dc1a7058a133a115c22b212239748688253815a0e64681422b847a065c01f85e9029e08ac0ff96151d5e39c49ca84510fe108ae30787c90fa24b4c42993750c6611441d6949b06da4d8478b4225834e01442f482b305920afc112825306be4384740917504564272129c5e9212a44ac73a90d5045708cc47887c92c2908960d380f5058a0afc36b862e842308440d382c5057e2efa108c211034e) (q (ReplayFast.packedGroup 6 0x534c752431189625a1a185cbb117650c268d28946803300645264307803227e2180c00d1231031e22b886d10e220743ca881b018e539a14fc5e70bca178c908429da91a2d5c1ed8c7e83b70e1c33086550041074e22783c08287050c0ed89d68287050c4f089d3029e074c4ee952d07c206f20e9c9df028627844e99819114e4df41f2830b13aa4f6c4e6414383a6277c0ed89d7276a27749ed814283b7277c4e983c72f62276a0e9c9d3139a074c0a789d7304e277a0e9c9d303a60bfc18183070602275c0de89cf0ee654b44ee89df03b6109c1d0814283b70fb40a141d383a6189c4eb800d139a274c0ed840d06223e920edc6271756275a0e9c9cd0b3e274c13b8439100e20043f388a703a62ff421790d883a7074c0de952d13ba60644ef41d393a609dc33896e3053e0a744ee80c503f6042447941b180ba00920c2d5410bbd04961fe85a300321d343be8ff6803304942cb818500320f8c0d898d50b1e326c4ea8545114e22bc6ef937d27461d4c3aa85430a6614e434581db0b5a213407284b709ae124c2688a368033061400c81252aba28f200cd52926b6635445b857926c600642a289cc80330d3c1ee935b116e4ba41dc81d304ee54a40c289d30e9a006499441d3830a1d340a79329029e54a49dd89d6830b061409281d32aba049425d8a4a83a704942c7891f2712277c4fb856d02fe00740da8163297a071c5d7857111ba06820c2d3db277a04940c283e3193651d44ef4185824a55744fb4125824a04240c289dd17fa54a451c93db13e60f8c45c8a6a830b0424092856d02c62ff4c4289f3030a4ef451c412582121d340a78a470796049451c89050e4a63542bc81d32e4d0496084814f148e0f2c53588b92df227740928308862b06c42c9858f295e215c42597cf0f7e0f42112c2590685082606c80248187030c01241f1815a1b420f7c20910fe053a0f6c1ed03de07c48444209829e08241a48315044a0d240e783158412053c18a81911e590c561a485d5041308241ab8209029e00ac19d8803062a105c3214209829e0f64300820906764ea21ecc349081d0e7e71f8e2506be38b21a4c4230692105c0a793a9264a0bfcaa2839e86930d24992841c86930d240e2954507b2053a1a4d3250691120e1bc96648693053c24195452bd2070c3de83488907108cbbe9545083225aa211d32508461076aa2841c88474c94aa284830845126e0d382708847173c211448386ae551436d441d801a106c07e814e88370ce420c800d029e0d5c3664415aece162a19cc00d1c86053a006c00d0836053c19c841d082a1dccb9b8a20883b14d419c44158672003420d841d082a053a20ec41d0dde1de220ec7770672003420d814f2e6e105649f8756881f53ac0a74339881e053c19c93a8881f053c006841b12750ce6006841b029e1bbc49d400d8836003419d86ef0672053c2f5849c8673053c19d88f4801b106c006849127ce053a006c40f082a053c006848312e1003624d8339081e106c0a7841d003600340718d42883b053c24d8243083a10541ca840f08360d6c2e2891d1a8512766a1814e8937106c0a78491086d103e0a7840f067223d2207c41b029e1f0424d857d11b61e3c335840f1fd9126e0c481b904f9103e26b840f24ce1a42104c2090923012c02381ce89135414781446b807e177a227c8d10355112e33b8a4e85a70b4c165442f8afa2244990827c885353ac413893a87f7196c14043d78036003407142afaa8a241c0e7418f831e002c157439f94423edc3778ff686e71a542b1416d82da101c7e8880d10221fdc9e38372816f158405b982c87330c0c13b888c871f057c474428f851e4bfa1c6c42f05610b8611b82e0871762641654387abda00821c2c6c30d190046017801087031c443a041a783ea069a1b8c96105550da64b382ce86af24d4028434992620142140c281029d0b2eaab82ca85ab0df491b42c9a86a227a09ac56502690b161469438857f08dca0140ed81da1a5426042b38a820b5213dc74d0212166c15981ab078206d40ee96bf01be14541da85b30692094c4778a9b04f50ace1e5874d07fa0fe43a4427b8212166c3439559259e0cba129c5c903e6175c19795588457517c0ee4227ae22315a0eec5b50ee207740d583c1008a51840848569267e1bb437c801d044e038c1de8369121a008442496a4844f042406c80b512020082091c07902450776084814f0eee3c6c0ee42258262241caab4223a4ee5f7453c4221932e4b0208fc9130442384c08f8ecc84430464c63421fa4ce22ec79f421581c2080416a421193f216fc53941eb9f6e454471841e78c72527a0d3c0b100ce00920c8cbfd0322252c20c89350327390480c82991f8d064648a800b129624d46bb976b050105760e0817f03c254c49808c3682a7130c24e40f58f9a3da2051c2eb1ab9020e359986080db01b436186c9245d01b690f86bd2441014602895c10106014407a830506ea0b14164801d029e028c0a9806d03225dfc9cf8711074a057431886d730cd0576084873a80db054c051808300da014407a830506ea0acc16282c9057e00740a7815d03265dfc388939f0e1e08b435b826b04e60e3c01f81a71426149c4048547021a089436c86ed2f1e0c748ab910f2412353c7554193a73e1c3c1bd837904da064c29381a7a72a24f40cdd60d1a7d) (ReplayFast.packedGroup 6 0x16840da832b0786057c3da800702120d8428c88e902c90d8614e801d17fa01442d081b506561d8c00187ab0dfe1d742c5876107861ed4003856b077a02f40b2429d8f56001c0da85a1003a000c084850d038e221c3ae876301662ff402880e1057a238c46f86ff095e108497a851882cb018c08484d70df20d840b2853506d231ec14e8cc70e2e1c8c1dd85670af222a21b4c5610b5a215c3fb880106ce12fc63f834f06de0ee41078c0886cf247c6264165880620549d1836702ca4a74c448abe86cf0c3486b913905ea3bb21b0c10902860f8c94e8403147226cc53543459d6a3acc35c8eb6859303841008368853b04242fc406382121df4164806282cb042463585991875018e08481650efa0a74084862b16f600742cc806316890a760b2829d068a05dc00e96d2868b5ca448f83098b1e18ac4fb8747115e4e8c2bb8b6c853b163cb949355053a51ec20142d180a218ac14e903b0e8e229c45688010fe60ee41b3827503f6195a0d0cbfd00a10596084877d003a0b44031c17702c65794978856d2da65a3c0b283a50342018c5e842d185a20c2219cc08511090c26084830916a64e8466343098b1e5c9c38a833906124fd459f8c77012213d41f1433996ae1a9c63f43098b1e157c9b242d182121df4164c7b507fd0a6e34f956318910a0e7e482d11e4907c626586fe83531b0490140ef8afa0c22068c0031fcd01d60e180d92931000e084807505060a6c02883390006037c06887830de6052c0a38aa3059e03bc558976b2bdd03be19c829b00a2000c06f828302121e0c379814b1546051c211805d003a231a068c1a90536000c06f8339050604241d9878304ce5ab2001c1f10506042414d80030efa167cbb580ef18060ce402880750592034426084c281a30a0c0848075053607c416487830dba1bcc19c805115460aac7f08fb51c5e368c7ee8fe31f42129c01480d085930b0c0e2810a849323a447141f180060a6c08482830efa51bc3c186dd181e0f0c379859f2ed603bc60187150672014403a8625035261bc1d6825d0c8252742608285059e071448881f11d221eec0a1873511420b2440b840313d507c608481f1110a19b4278859124b218ac5b141f1896218ac28f83bf253906a6001856d2bca058c08482830efa51bc3c186dd181e11f45f381a080075c9c0d480750506000c1d9825d0e6607141cf41a9835201d414180032e4e0ecc12e873283530a0c0778003053604243be878300ea4eb40e08051018a0ce47a682cf0b3e0074b9383b30c7223240d484ee800703bc1418075003a04241a293ad0f060d8400184ef0c724eac43b4003838a0a0c084829b0f0607c436e86f30d6e167c3a6833901de0144326873f2dd20e34116824915460aac1cb9395000639546c48e97209e3992001c427000644dc8dd91c9070a43da213d133235a43cc1c291b2800717b42548679255a000a1b0c28302121e0c03a8345275a03bc00e8361087213ba1b0c07505362ac4161842705563d0c19c8ee300a216ac36e86b70c3218e410587d7004e0d8425488a501a23d6221cc29b00ea2ac4155828302121e0c02882c3068a60443ec41f180ea4eb42cf829b00a2007422886370c821cfc21c8ab10b560aac16187d703e110e619c829b27560e360e28051059e199461b41f19e86109c0f88360868b0a0c27140ef8bee17ec03a88770bee0a0c08487830c7e03ba19cc2830212601a14dcbfd050701d40a78419001a1274141829b06d212f468f84390afa17dc6018c3685370a0c24e800d0832053c03a8191129a1292141c14f068a12740068419029e01d4218976b05060ce203ad2f900ea053c20c800d093a15041b8857d0536071428b838c85370a6c276977f0e22133461b44ed89da37022a0c075093a003420c814f1e2a17ec48e8b6e80eb2ff497c972702121e0c36e84e3003a01d41d983ad06ee232425d453582122b6c48f8ad68a3f0424544891f150901d697c84e300a20424c0387830de61b7429a807501be052c551871c80eb1adc028871d15460dc41618fdd072e3ed46d18fe31fc23e847178545028601d428f45358d6e5dfc0e285410b8a0da429a8aa31e9a08b42a2c3971f6a3f8c7d08d4f1c5d15062cf81510382498c39345398282322c76e89e70c56288a29ac1c5136a0da228fc4a701a1145e6b98d4b06c634a2276c3630ae9138e084877c899f373c14244c181661302261c285059d130694982ce89771dbcc3388a286c346d47aa836122fd11fe014847e894b16ac21382991dc510e621c94d6884f109c710449d8dce00aa1a8c5e30d8e00bc22b835104bd10e628f8dc0884f3a641b08e84859b04243bf82cc884702ec0588368860f05ec1fb406d80da45cc8bb86bb22c9006600c862b060d10761e19867165d103e4a189b687db07cc0fb802087d30e042c543e394620f741f183e582120c841d68c0522f50f8e5238a3127ea292a1eec019119e11841ee43e18012059c1ed40ed87d203b21eec1431496293400c88cf07ba06d40e481cb19fa23421eeca4d0286569452543db839e0724ad585de8443540c1e884ed140901f6110827b0eea01f452b807715d10f66023895887a32ef45008bb8842307742d1821080fb1dd47d9807d028508460a1853104f6084469743a7aed60eac1d343a1a0ca1be48374357a55e47ca1a4ce571d4e))) (q (ReplayFast.packedGroup 6 0x5704085403f80061064006814f007e38ec72196790b4900fe0c8828306e23d02003d14f000e1b1c35e91fe800f06a48fe4003865600fc0258063000606441418371000e55147a0400796de02f402093e68007018c01f8335045a0cac001805105860aac0e180071f6a3f947ef8fe11fb217943638e2f1f420b6432880ad114a598c7ed87e30fb61e2c3f48679064e129c1cb96111fb9001e031803f05560b0c19580031f6a38bc7ef8fa1015a001c3a687630e563f8a003c00707f1070e01f82ab0586018c0258369312e012c19a803f05860da41008063000e00744ae83f30736063e2ef81c6817b02f45b74063807e0cd412d832b00c601440c780bda7521f0c698406397fa04243c1803f05560b0c0318335048a012c2718e230591018e03183ad007e0cd4025832b000604243c1877d0dfe1cb43b1801d17fa080416181c729525e842ef404b807e07ec19a832b000e018c084815903860d340a8837124c607149cf87830efa012c122825b06ee0d9416484bb0fea052c35493a3020e322c3dd982d0285012e0e1803f065635b41b88151273e498c08480030efa1e0c05e804b25620b243b186fe8097070c05e8521007e012c2b5815124c6042419a832b1ada4e7c3be859f186e1e0c0e28007003a091c10d8389004a12ec24c92910dc2322c0a38fdd0f763f844b184e0817b00fc0e1815124c6042419a804b065635b41b8939f0efa167c61b87830d6e08b400e81e7048e086c01280bd04d5079e0e1832b007e35b41b8882d02a221f4025852724c6042400183350e1e1df42cf8c370f061adc101822d003a09c4aa08025017a584c7f084511f1a3f7c7d082651da1070e084877d043a070401f81c30e9e167c0f382c31302181438a80631ada05640fd832b000e000c084878318060b240f881470f76050c2b0836b195a1fd210ec03f03861814601803f1ada070c302874f0586079c2cf821d021a26041958007021230dc6cf811f0f060b2626b832b000e018c3708895083a0b2210ec1c1021a0cac00380030212322c3c18107180630dc26281f083cf070c084877d03ce00fc10e8c0f2e95087610e8335007e091c122874f058626046b6822d0656001c3d586e10d52052c083826b9fc2368c7d08fb519223b4210ec1090d6e1e0a0f3c03f1ada0cac001810903ce1adc95b89bc83cf0cd401f8247048a1d3c1618981045a0cac00383f90ec615120e1c03f03862ff415541c3866a00fc0f38247048a35b4116832b000e000c41682030586070c10e826b07f21d8c4de854484d7001c0e1801d02123f6418e93ad0ffe619c350878283cf00fc6b6826b00c604241d6877d007e2ff4155833504060cac0038063003a000c084878311c21bfc26b889505920f0c20e83f70ffe15540f342c982120d9c0848a79166e4a74598426b807e35b419a832b000e000c084827109c6070c1ca857f0ec61e0c37f96110a4d070e59783f31fb101d616b8ec8807f01d4001832b066a070c139803f04d60184084877d0b3e2ff4028801d05920ac4a9881c102be00942c580a90eb6498c43b85251fbe3dcc7178fe11fc63f6c01984a925150b2602881c5059d070e084877d0b3e01d45fe80510656071416781c30eba54c461b41c397fa01441958075038a0b3c0e081090efa018c1d6872d0b3e1e0c0ac8335000e000c0af953102ae162c05d875b24c61bfc26b81c304a2050464587bb028615842d6885b10c64f1c40b8ffd13d661b44f341c3875a042413683f71dba01c40b4836714f20ccc59b4157850a1accab0407597fa018c084815700ea0ac41b7853d1c461df41d68377208e619a03acbfd00a20cac32b83350592055c031800300ea1c74404870b27b901d6084877d0b3e014419582cf0386036432b83350592018c00183ad06f60de41be837704da0e341a9801524c6619c2ca807486a704243be859f0f060cac031801d0006009404f8353127a182435084bb0dfe161423784810eb10e3638597a129de15ac04f415797fa014419a832b000e018c00e80030212042c39987a30efa5dac1d6872d071a0b2416780d9038618b40ab80252f42417c10d805d0ec63b741cf83678c560d9c624439f966e247c59d436f85620dba1c6c0510562388c260828486df042c38e836982aa071a19ac00700c60e3438a8335118a0dbc31583a314e90cd61c683690656000c19a838d06d20cac001987100135d84ba58009249d0e365fe83690656000c1c686db00a20cac16795310e3a070443b8d39176a375a1c6c05105860aac3eb8fb51fbe3f847178fa11fb63c7492a4385a79a29f21b9c561201e05845aa432b86562ff403187ab06620eca1b7ca911736606c586432b97fa0adc15282bd00a2000c084836f0656095c7f18fdd1fc238bc7ef8fa11ee6129c056803325150dbe3d58bfd054a0af402880030d6e1b8c37c8e2f1fc63f647ef8fe11f423f7432785e3094e02b4179887486d3018c1d9432b82121d8c937400780c6001c19583ac86c315849e5432b82121ed43be429d8ca20afa003c00709c50596ac28cb4807703ac1b94007803a1ed414e8167273e001c2ee8c6d312d001e14e8bfd00a21ed49cf81c5036a168400181090ec60cac0038257056e38bc43b8fe11fbe3f8c7d08f731fba129c0568525251600ec7ed40078ec6000c3d5801d053a059c5fe80510dfe) (q (ReplayFast.packedGroup 6 0x67400d97ed007a010400c80031f623e1407b8d4706f20ddc1be95411f3640042ac80a105d61144238844508de404cb14900d1dbe139c66b40ab803602a4bf6804100060e94c4a80f68153000c020801b2fda25aa00dc01b012b000c720402b8032000c297802a8083006c00181c51c81006e00c80c5003601040a78051059e0644c608019018a0104028801b059e06441308095029e00741d9819d29de4cf40e3853d0e0e061204ac019018a0104028801b059e053c0018191318225aa020c003018a006c00c841e80670bd498b84b70ff61a72015c051059d006e019800331ce2a8c06280410056014400d87d725c617847e390192026401432886c725a900ce00c80031f6100ae9f382c88037639c062825b0032000c89e90fb0516014416791cd00822a8c8e386c700364b8c3eb85c1236e229416b96572165006e8e685e30d8e194411682472166183c15f82c508a24ae488e40198152006400e92450a9a155c0bc8c6d077a0caa00cc0d1015618ac00d8019123e2dfa00cc01901a2163c055862b003600ac38b803327aa632a019d729151100ae01582ab00a20ac41528003006648c200cc0d10b1e02fc055862b0152006c001871500321cb43b4873d0e8e19ec45793a3305a06f454497231501006600d80ab017e034438a862b0746006404a8b80803302ac0688715074602a405f858f0056053c00e80dd02ee5b4c9e1801881bb163c315802b00a20a940018a8b0e8e0f2c9af88af22ae481429993a30d92169a068c0ab0c5602a400d802b054a000c084883d166e0c3c1e39156817f02ac31580a90006042405f8b45078a0d3c8c895bd312a034205fc0ab015200ac155814f000602fc1d6829923561c549aa948c81a300ac155814f000625d49cf813e817f02acb9493550b1e00ac152814f05a20c22055c0ab01a202fc00d802b00a2053c00180dd18fe04440ae8cb921be4d0c6c0855b0aba15846578adb2e4e579433d817708ce07520aed0df243d04462798cb881bb247c06840ab803600ac0a7810901b900ce84385ef1d8645e436386bd0d9248b491992232c4a3c640c680ab006608b4bc3931081a300ac0a7810902222b5c66380d119920a6c45c40d18056053c0848cc7017e31ec05480032e7658940f480d0822300ac0a781090152519466380d186722d4a05fc0a90056053c08480bf01a22b5ca328cc70ffa2d4a05fc0bf01a3060c1b6802b0556053c00183ad053262541a79186817f0db4015814f017e4fd456d40bf815200ac155814f28ca058c5d781c28153006c01582ab029e54c4b2080a907ea0fe40da815d0b160ccc0e040a98056053cb209531000655dc05f81b51dee10942c580a901761cf4a5e802b0556014415882a5029e000c1d68299227a3bec8e68e9b0e32180c08880c9236d02feabb80bf0056053c1e1801b00a20a94001810901a205640b1817f107a0dcc0de417f850648ac91386bd22d9034600d81090056053cb2080032aee25b42c483330e7a4c0405f83c30556014415293c129de0a042a4856b107a06f4a538cd1253a037205fc02b029e000c4d3802b05560344a98801b029e05fc13381a906ee02fc1fc81b502ba162c0e0d767059902fe01582ab01a2053c00d8267035244a408482b1054a000cabb884f30c202ec29c401b80560aac02882a5029e007400181910036167c1a684c1017e1d9437e88c902ff0ecc1069726817f006c0c8834d017e02ec054801d000605fc31840c9806a21cc95480c882ff178401582ab0562053c001817f02c60ecc11681c11c823e14019c0330ea1070601582b1054a000cc62417f80560ac40e3401b832200ac0a78003052a0d4c00d817f036e0704194417f800600ac1558353029e064414a801b063a41cca98858b06665d9c8c8835f2415006e0da9465084a0eb4009800b003605fc26e4353800600ac0a78295032254c415583f507f20ddc0da815d0b165d9c3c8434d8b3e54c40158051054a053c00186b3050a1bf4c30866307560eb461b876704ce534219ac0bf099d0ccea9883e9084a162c39e9468865700ac155800312d64a9c07b432980560aac0a7800307f20c744ba92a72fbd083688b83b330ba0eacaf2817708d100ae106857d17fa105c206827d112202fc015833b0b96162c6b78d6a841b4dfc49f820d1c750b2600181928533000c194939f1eb506a600183ad02c615b48228baf03510a060018281050646641ae907e852b16844d24283b13a45cc35c86c722ed0a067b28f670d723d8a13fc02d2a11089611282ba84d717242eb867f07d909962a594de843b0874207425383b2231c1ed421d801a16d2101c6f10dde16da0f8c0032031079e1198f9a8387000c0d4c3f3165e5f7a0c8c0031fcd042e76086c71d7903be0fb825280c7018c36483ae80c747943639142807f3a8c8259144801b018c07780b5001a053c00183fb0d26011c01f828081df00340a7800301f902f671897591f6d018e001814f001a07bc025cff11f6e0a64718403f8b860f9a001c03f00061064006814f038a012c6b6841304fe35da025c04b007e07140e08003029e106c2be8003083200340a7802b03de1dcc2188d1f0829012e01f81c5000600340a7977f0e22106c14a80ee807f000c20c800d029e00fc01586d70d6e012c0c8954510064f9c141822d00820dc42a2404b8e3a) (ReplayFast.packedGroup 6 0xc12941798d520a14a988663314213442a9844d0ece055c379826d04e60dfcbce409f8006008405a89030d52167c01e8953029e0a14a988663314215242a9844d02ae5aa404f857117d1056e0ad96e682bb000c0ae83310042053c0a680b10d524c04a988179231a497401c826d0de625b444941798006057419880212a624c042cf81b50b150576001814d01621aa425a822d0e9a1adc065878f06ae008498a864f0df21bd48eb94f50c1a1a5c441886f0f6211646fc803d01c5053600182b300560cc209fc2e3019d044600183b11d1a429c6f291a3234208e408e84a71405042e539886713f10036006877a8213103c0de40a38bce028a07bc8f70559037600185250811034695c826525e9001617192dd064e0014a6787ec8197000c7f840c980060ff41d691a8817f08841e88a0309f62f1a057c003262a19f42d440ad8006116435f84d7054e0aa472488b520d2047479c8501108e21ea054c0031fdd028e30784350c650286001804707ce170c14380fc812b000c8a94075800657a2028c0030056009c02884b314410146001802b12aa0f5c0208027068208b401886f90dea1b8c17f80510d6e0124022803d09163cec7a9824b127e0d5ca7a91d71bf2116414f860d0c6621ac42898af21fa01d41888095022e12d4a058488812b025462b96f90d3902561ea82f905e61a5c327908e80eb28941e38a4080a316d40ee8041081e168c0158771042201449308b1f012a01d400180a10df21a4a050c003127e475a04ac04119722d3c38f95b480eb01043b885a303ba014420792610422137c27880750b7e3304b63959a80eb51845a640518ee209ec69786770fa50106006803180063fda015c0031275009e00186928037000c6a140199d9a01d4765400989ee13d441e40038032002401380c50036009c0628009029e000c20b802a8007000c05f80410011000e0138009029e000c0ae828b2279009e004814f004e02a404a402b83de0b22013c0090006009c01584171d35009e0508008803711040154009801207140018e4100120344001801b0a4a407200dc003200a000c00481c50032068401881d7004e17b4254801b27de02b47d8401b800600240e280190062058c00d80290056009c22b805122365f1487d405189524a943ce881f10e5006e0018009038a00640d0803103ae009c068801b1ba2346c7088dbd015a14942f78e0304d24fbc14784511bde08b4c2e85231c164c3c0f340318036000c6d8800317fa0adc9ef8bfd004e00240688019000640747d88525015a03248024027834207c2004c01b0032000c5fe805101460adc004810b004e383488f9173219e044416b823500ae1e743cc87890fb616f410b402782160024068819117fa028c05782b70586014400c800301ba1f5cbb0974b0062009c3858109023603dc6ac9093218a083405680cb219903de5fe805101460b0c15b8009021603440c880dd0fae00c40579761004e5d2c38581090032000c07b813f1ab60832084c01903da000c8718f4b03fa457484f912d015a4a942158057029a4e3206ec0af056e0b0c0288019000608b412e8109006200a40bc90e303fa427c06e92a482f30064001811b027e424c86690c5015a032a09fc0510032000c07b911306a2446a07bc02905ae03da018c051003600640018dd11b3237846e3826905ae00c45eb410984ba08040578605056e006c00c8003021237446f08dc71c1619442f186c728a60afa084c2b7000604fc7e340dd8006006487180510f3a1e643c487db01ba04241a7946d225904fe12e8019000605e4866813f223505e608d80af0032000c2f186c702f2424c6aa8d57015a194408887990f421f6c3c596630cf23cdc25084ab2fca51b445390a5076e21320bcc02925da1d2a085c00917fa028c15b82c300a2064400d8019000636347398ec11d06397c328817904ba042c75e85e306a20afc9768eb082f32ff405182c3056e000c741801b1b1a002472f80511d82348c0688191015e1f5c1068eb106a23af2004c0d103222ff405180af048a002207bc0ad2cc62f5c3f081fd0f3e0442057c2b70586014400d80190006448c7088ec322f248c405681110f321f6c05783eb26823c6486994312465028e5fe80a3057a0344001901d06d203da051c0031f0a05e400c800301463ec20bcc0031f8d028e0c88bfd0146014400d80031b6203dc415946d312a40041b6837905b23e6c80c85ef2bba1f243ed8f972cc5028e02880a282bb006400190fa827f194408892bb19b903460c8801b0032000c5fe805101a20b0c15b8db11f6240647208fc7015a04443cc87db2cc602bc1f582d91dbe3e6c6829000822302b423f41099d0645cc8ab80ad05d6598a06ec0570426086416b916c81a32ff402887150147006c00c800312d63e147d88405203207149cf8e4106f20ddc7cd966d01464002054c019000602a205fc0030c0263247f340a1829e0064001839d2a8a02847f340a9aa8a0e7200dc00300363f9a020c0190006102a00dc01b2fda01040a780a1882e0282020c01b008204e4bf680df014300640018fb101a23e12020c0a1015202fc06e83b306fa006c3859207007a01041c640dd8152625405f40d185123f1a05fc01b00065fb402080f6815700f405881b08143006c05497ed0082000c05081e301ed028605583ab032a))))) (q (q (q (ReplayFast.packedGroup 6 0x216ca5e8a2b278e230c54740598006014c3a686b70196041c05782b302f206a4089800100b23fca000c0031e0a3bbc327861101ea0b8c00040af8006083c029874d0d6e032c0b980f120de3c1c0ae91f10dca02bc30791eb1e123aa4a248c01221103c60018173041e014c04f8b890e9a1adc06586e30ee6095c08881910c1e044c0788f0523d23c241a482a71802441a078c0030c9e016477f80f11c320a9c77482ef174227f427d880e8227000c770805920d5041e0838173031a1b8c0018b8902e60634029809f0e9a1adc0658111029e095c0c8823307423b848358033022640bc1538e488323000c78091ef23ca044c0198ea3054e440a0c6c003038505ce0018053013e1d3435b80cb0dea1bdc36f91f71e0e47ac08881130066076a083c10702e61b74001810702e61bcc1598179041e014c3a686b7019604fc0c6903f106245248a185ef0322128c23e9140831b000c1178ee120d6289c83241738006410c8a6413f80060acc01e83ed00a6027c0c6821e820f000caef9145045e419a029c003013e014c09f820f020e0acc0108423038a0682083c00300a604fc0e0820f013e04440a781c700ba075494086f5020e414c079930102e625ba0eac00320de46a411998e523e23d7c1b191f925f262a20e3c003041e475437a952720dd0706001820f0d52070437186df03874e4c83741c18006070209fc00300a6027c09f86a9224242fc37181c18566560c0d0413f8006014c04f813f0566008421181c503423654a5d413f8006014c04f8111027e053c94086f5020e03cc05d93010382000c0a791d520a634ac0b9d49d0755041e00186f502e6071c8ea40538006027c35b80cb006e041c088814f00a604fc94086f5038605cc0e39023217a42e485d8dc308b250220e3c0b12cba4b7c4cc95172c021614a4e41c38006032c079930103620706b2e949d307906c60019023217a42e40e38e56827f000c85f965d00ce3bdcbc1896f01e5044600184b90681014e0018107006e2e243a686b7019604fc02984d70df21bdc1d091f71bfa47c44e587c90fa2214442981b126d2097a029c003027e041c01b809f0e9a1adc06581e30dea075c0e1864f00a6033c1778111074236e4833902f08b20a9c0e041118006193c06782ef0222372c15381d48223000c2f7864f019e0bbc0a7820f13961c8443c87c906da21440d881e722020a9c088953d29c9079e26f84d90bb1078e001906f23ee47ac6fe864f209e03c40edd109054e3aa20e1c003027e041c01b874d0d6e032c0e1959d054e12d40eb81b1110622043c487dd2676440481791031c02372a0ebc00320d647a48f78e011bf5070e001813f020e00dc3a686b7019603cca1b84b5015a070c3e4885103aa06c48f48e0123dd06c632781b083ab000c6fd8df51b16071e32780f08387000c2f798e32c3a362a056c003074236e483580ad20cd04fe0018107006e027c5c480cb027e0e84837906b09ae02fc37a845102e6419c0e0c8b5194104fe001805d020e00dc04f86b7019604fc37c882523ee03cc754864f286e58642828ff900864efa09fc00300ba083c0838037013e1d3435b80cb027e47a48f5864f0c221bd40b980f31d4250dcc7184b50f92214434b413f800601740838037013e2e2409f86f502e603cc05d9437038602fa0b9c59f2b064634b66812d0ae611142438173127a1d84a32413f80061adc06591f70df6193c0788ea92b060a9c8c696cd025a37142b984970c7a05cc49188132899041e0018037013e032c35486e30dbe1b94890906f015e47c48f590bf1c0237f4ac1805d286e03ca01bc00303b6000c010803708460acc0bc809f0e9a1adc06581c5027e07040839783096a014c7f980030c9e184407a86971baa319c44141c18006108c01082852602527404f82b302f2053c1d341b18c221a5a01bc003006e060c15981790042027c06581c103610716ac196cd0387125c14241c180061aa489095832b3a42fc84c90231b86014c370807f024242e201bc0030042027c01b81a90363016cb2e983d2602527202dc0031f1d00de00182b3013e04b45c48179029e008413a874d019604fc2f781a9006e45246ea872106da0ec44874037800617bc35b81b11bf60b8c07a8191174227f4547803700b613d40ac83608363000c35b805701ea3fca0d4c00303b504fe001874d0d6e41bc81f8db900ae03d483586e10ec64194831812105be0cfa07ac64f027d00de0018dfb1b2e193c308803701ea1a620d0c0031845064632786110cf2219434c418d80065c7a000c699000203d607a888282bb000c8fb8f07217e016602c9550813f000c0ae81db013d0536001903f228a50246ea409f8006027c0ae8021029a030405a859f031a06d49738284831b000c04f815d004205340bc80c1042a02d41f686b70196041c1428003029e08b42cf874d0cc610742c585df00a63b4c7f98fe92aa20fcc10d8f8e82f3000c49f802082bb0534198893f00060cc4028833b013e05345c4874d0d6e4c5437182570dea0d5c8eb94f500061834065864f045a24e424484b718ca1a5c441886f0f62114422c8453314637e412690b6813f000c0a68b890d520574481809f06760cc4028891707ae628c49f93150912095c37a8f3f007a000c8eb80cb1bf2503c08b844a813f000c0ae814d004202d404f8178830b) (ReplayFast.packedGroup 6 0x338a1c5c38b0f6a33921c5c99f071629441c8831d16bd0e46020838d9956222c671438b99c601041c58cab2d6e22f49a882fd16be53fc629438b808232ac57183cb07162d7c0da8ae502b207221c5c041269232aa104c0e104110d1e020834686ff0ddc5b1437b8efe00c21bbc0dd06ee0dec5af81618abe05821bbc0dd06ee247c672837f07aa314a1bfc99f172622fc40b831d080e532c528437785fa03741bb87b506fd0e2602083878f0600c21bfcc8515862b121bbc04106da0eb40ea40dd80820374207837714fd03761bf96b901ba5f321bfc37702b21c5c7e2837b878e2cca1bbc3c1035608ac0af933f003a23bc28d4373836a1684a4e84cb09590dbe37386e906dd080610081cf08aa0a1a1b8c28f095207c2114c37925fa08a21b7c295022211540a6420b8656082a1b5c5df07dd0596020816509ea14da1a1c04106850da602083aa86cf01041d44365aaf21ec21b0c04107e508862c481ca80b3016407ac10701ea08821afd0b1012900e605d80388007000ca07435d80062fb2031c00300c50b4e00182d281df000c07740bd800602f2025c003009509ae001826a86af000c1f0435380060d5a01fc003007d0d4600183a0869f000c230434d80060f6a1a4c003085107ae00181ea867f000c9db433b800637e219cc00307310cce00195a88657000c24842af80060aba194c0032609076600181d8803f000c00f43278006117a103c003040d0c7600188ea8623000c734430980064faa17ec00312510be60018c0485eb000c4ad42f380063d3a175c0032a410ba60018e7885cb000c4a842e1800654f2069c00301a50b7e001954285b7000ca6042d98006521216bc0030f190b46001838a8263000c09842cf800625ea166c0031f950ace00182b28597000ca7042c9800655fa162c003070d0b0e001952e857b000c16542b780064de2158c0031cad0aae0018ea28553000c85d42a58006419a14fc0031d390a6e0018e9e8533000c77e42978006474a14ac00323c50a3e0018df28513000c87f428780064502141c0031fd50a0600191de84ff000c85b427580064772134c00323c1099600191e884bf000c6fd4257800647ba129c0031d4d093600191f6848f000c782423b80063fca110c00320dd087e001902e81e7000c079421b80063dd2010c003004108660018f26842f000c7f44215800634ea109c0031a79072e00181ca839b000c0e641c980060722108c00323c9083e0018df6841b000c8a2420580063fd2100c003228507f600190b883e3000c6c541ef800638c20f6c0031be907a60018ee483cf000c6e141e380063eda0edc0031b4907560018fd6839f000c6ea41c780063c020e2c0031c31070e00191068383000c88041b180063ba20ccc0031f4506460019102831b000c8844179800643620b9c0031b9505760018d9082af000c769414f80063aa20a6c00323d504fe00191f0822f000c85f4113800646a2088c0031bf9042e0018f06820f000c8a640fd8006476a07ac297019503c60018204819b000c7f640af800654ca056c00301f9027e3718f2280ff000c0e7405980061172029c11905c100cea968b890b4607741ee827b02160f72000cb890e9a032c04f805300b200c43b980330352000c5c480cb0e9a027c029805900621dcc01982b302f21adc05685ef00fe3c147778d910c9e08ec000961d1dca1f2442880af13fa1a6481a860d0de63c02057c003015e034c4ff8a091116278a057c00314560b6a03fc0031712027c029805900621dcc065874d006602b41598179015e37ec8a480550476045419f807f13fe281417298d0815f000c0658b89013e014c02c80310ee61d3401980ad0bde0acc0bc80210d6e193c06686ff297602bcb0e87c90f9621443f5937b029a4514228860d28d61462057c0031baa0ba405740cd80061dcc3a68033015a1adc3799035019a37546fa82e9144e27f426981a1089a5942066c64f016a01540668879067e01fc4ff8a09140a164417482fd0ace4daa066c00304760684897967322521cb40ab40ad800640fc7708db920d6045417489fd145a288ca5d81a1111659cc51589e68067000c35b98070dc6095c1a080cd07423b848358033096e02b481740cd80060d0406680f11bf636446fa864f0c1a00cc25b8dcb0d2e0a9c44087ef1b1503c60018341047e37fc3e8885301e23c1477f84590f6103c6001823f0682015407a80f123d103d61a08dff0fa2214c3c587c910a208fc17f864f0c1a3ce43d886990d2e164422d82fd01d627fc9b58a04819b000c2f78f0123de4794327803322060a9c75180cd094e5c0a078c11704fd016604f8107000603c402c8053013e2e243a680cb217e408c772877301ea426411e90bb0dba1bcc09f90bd144e42e207ac003217e1adcc0386e304ae0d0485d90bd217218343278033096e423434b82a711021fbc72b40f180060164029809f17121d3435b80cb01e203d4371877304ae04440838ee5217a42e40d88033054e4232083c59f2caa595c3968621020e5a3c50641078ada57da07ac0030b3e42fcb22965500c2595c8a3876d0df61cb4310839106fe0e242ac979903322632078c00317120acc0bc814f00b2014c04f81a901e23b9407a909881e3000c07840f5800601c405782e9217a03c69998386815f2e844fe8b9b174a046444598411612)) (q (ReplayFast.packedGroup 6 0x15bc022438f83560f042cd85690b6a1d743b080b307790c6e18d83f107c50c6e2d183ee84ef0db41f1416bae0a0112080c3ab081600cc10e8143020229cc0b5831b07e209da18dc40b043a050c01988d90756074c13bc9f707aa5bfa0b5ca3d07560f14205803314de28b43a18a5e8203102c0198a6f0756040451e87251f9a28b2080c38f081600cc1d58101294a0d1c3c78277145904061d7810114ce103c4fb4101881a52941d5840b006629bc1c7831b02d608740a1840102b204044fb440d881600cc53788d9075605ac0af816711d230420b5c40b006629bc1d5838f043a050c0d589f702d623021c7c40b11b210344fb838f0e361c944b28a3c871f10344fb840b0782038446c80d911c6039452f81ab03a60f0c0198a6f2daa0e3c533440f81da28b2206c40b075600cc53785b11459102e2068143081627dc53583ab2e5214ea205ca6b081628f420683ab028604942648a72881b29ac2c78a6b07562274c65440b875629ac41783f585fa050a1d7ca0707550c0e1fa83ad074e13fc1d7427784ee0c0c0bc4409a8c20112203c3e5076a2d1c1b1407d843a01f21c2c6ff11ae04c2020c04107090896020822487ff010420e430b80820c2a1eec04107b90f8e02083e287fb0104c7943fb808223e21fcc0410cd90fd602084f88627010418943f380821d121f7c0410a610fb6020926087d70104a8e43e980822cba1f3c04112b90f96020927087c301043e243db808263ba1ebc04131810f56020880487a301045d943bf8082249a1ddc04113150d0602083408773010465d43b7808232ca1dac041169d0ece0208cb88763010463b43af808232da1d6c04119690eae0208a4a8753010451843a78082290a1d2c04113d50e860208cc0873b0104661439b8082311a1ccc04116a10e560208a44872701043c1439180822b4a1c6c04115b50e2e0208ad6870f0104548437f80820eca1bdc0410f010dde02083f886c70104622434980822aca19cc04116a50c860208b54863b0104598430f808229f217cc041199d0b0e0208c7e855f0104663418b8082313a0bac041199101ae0208c7a80bf010402f806b02ea062a113c0410759086671482bc840b01043be419b843238a405781d5040a0abc11381cb0082013416a8151003a5dfc1aa98af0ba61c440cd846511ce6002113c5830b12089a157ce29040a013415785c5087d0abe71482052efe02ba113c1bf06910866714852502ab07240aa82c2840b081410d836304310146bb58050842f085c9d486ef0061085e10b80a1804e02840254217815a0abc0f5d32503d5077629581d9077901f6020807c812f025c022419f80820d041514003800605b62458044824f536c02240fb86521bb400140dd80823132048c131057a180433f404585f203740228091024e0e2c07d858f033e0f1cc65816d15ce1664562419f808a037404881270716247c62b416d81ba1ed404841278d120772048c0fb012229fc17c80dd008a0dfcbd1838b305a218c40b986d166503ee04880dd06420e2c17e8b630abe2b04b934045812201145b080fb05fa06f207dc04501222d844d1831d05f201145298ce70ace03ec4588723078a0e340b640fb81ba024402287b516c1024617c888b05f202441138a5481230104093809105f20f2407d838b19362b9a093c01d064d03ee02085a303a20be4207934926ed037609380fb07160e440228ce901ba33aa093c041024d03ee02080fb024f0be40e883f90792085a07dc39113522d9407d831d14ad03ee1c88b6505f20e4417e8ae90ac25f3c43188170af6316206ec39105f22d940ee80fb01b90116022838b024e0c3c0ea804106420eb2022c2f90672067c02283c50b1e20bc1c982fd13b10ce60cf82f9008a0f141bd89ed06720e2c2c7839286730be40cf837b13da01141e28127064229fc5b189b30879067e0208045024e0c3c0cf83e50715067e1bd8169021a011417c882f072a29fa0b4c01d06390116187837b168201144b9831c808b01141c582f9061e067c5194045861e0dec5a081b512e6049c17c8321078206ac5628c89089e01140ac83c3186a0ce45198c3910224f1cae2816903c20e3c1bb433987820ed419c80de86f70c3c17c837b111632221bdc04103a20be41e7830f07e6085a093c041024e0e441bd838b081e2ba417c8ccd19b1049e1c882f906f60e2c1c389a916ca0f04062844f01be03640708cd90786295c47184f7064a0394459812686f7010435b85a306f50e1e35b86712752032a187c2f9061e0e4462c83c70e863362187c2f9061e222c35b87b5070e0e2c35b86a316b60e5e33780ca870f01042d18386861f0c3c3da8b62861f0be41cb832115ce0c3cb7f439787160be47d6830f861e315a1cac9ed12120c9a1c8c04107220e543a68462872b01041c8874d06f50e46020874d05f209ec3be8030871b0c3462a4109808209ec08442f980820be41c5839119620e340da89830396072446883c328ea32ba1c8c041071a0be41c587b518ea4fd465741ad835a14fcb15438d80822d341c68a4105f20e2c62194ff1bbe215cbfc8cae871b01045a68091195d0be60208ca705f22d342078ad10b7e32ba17cc041195e0be46588041081e2b444c183c119fa113a17cc041081e1ed463a83ad05f24d3a1c5c04107160e345af438b808232ac1c58c850b32) (q (ReplayFast.packedGroup 6 0x23fc3788002817f09641a140a5845a090c12a82590002044a01bc04d00fd00b61a38005814200b401b939d00924ea407780a5000a3e1c373864111ee0162002c02d014200dc9ce8513000902962a784490bbe192a01fc48d008900de050802d007e562401f80a1005a03ec0228513302600dcaaf80031ac2016201fc03f014200b400293a9014100163768004807f00cc06681db0242078a01bc0032abe23da016c04b006e0af401692b9005a011401b80bf007e31f40608457019d00b6052802d0a264ea2052c0a5017f00dc05f93a8819f07c4145817281830a6c1458288817f1b9c34040a58006086401bd3a9014a00b401b80bf0a26011402c92b901f502fe0a288d70e0100de052802d0dda00da052c65b005a24dc0a286e9128900b6019804b191624dc05e4011843a06f2002c033020e044402c811507b2042a000c001000a004437c851301b602fc136401180021bb437086f90022009c10d805b03b60b3c054802d0149004600080110a1e02fe02292b900fb076c05484570505004600086f9000a1bb406586e10d6e1f0403e8451017e016c1678011047501ce1468072817f073c0f3820f02e6178c146829c80fb011495c851902c205bc25a864f05b201f40e7817305c63e9c405828d318501f634d92d705de05e2002c0010dda032c37086f9056601f40028033006b076c01a81e28023193c02b8011019d00d608d81ee80231d3410240058d6e043428992b9008a05840b78011039e07c41478371006a0012008c057017e08340088286817f0b8c963948881330a6c00882aa80fb000437686f9009500de0a289370709000600080370296000c06d826d2572026406f40738bc60afa01bc001000600cca1782e9009202c401b81f32572548c2b5989f18e500de0008033285e0ba499f826d00e600dc10240018dc61bbc13b82d10682032c000845105520b441a08033019601f402d811d017e094c15c81d6817f047405f8125054a0aac0168f69054e1f244788190817f380410f407d86821adc0fe82650422178c3d8878510da07043e5819f13960d4201cc13f022208e408b400185a200042db82da80030b741688bff06821b8c00082a7267e02fc0f682eb11550006371800325720b44101800101961adc07982050cea08ac03e80c10072057216ec00300920b8401942038dde080c16dc0bf02990b46001819b06610aa60f3820f04be07b43d88ca110d6129c47881f1054e05ca10fc2e10bc60ae415381d7106a087a13ec19b065109de19e8337000616bc06d823d8dde00aa0aec1e704be07b4a69815c84671bd401841ff83fe07520a3c2b30bfa0c0a08fc147023e00ca0ffc1ff067e0dfa0ffc14100fe07fc11982f5268a57ba119c01f126e0aca0ffc2d106560af20a0c141191600ca052c0570c1e08ccac6407381b609dc858803303c6086c05280d30552076c16d802d0dda0c4c15a819903fe02a42f480730f921f44969885110a6206402d93b104761b0416e96352946494a0ffc0db04ee078c01980a503b60b6c3768313056a066407082a92162086c173828303fe1f243099669047623c402d40a581b609dc0f18033014a1b9c11e815702325e1c066423d8dce00f41fd96dc814b08f406d827d008a029412b821d253108f606d827d050642c410d827703c608f4228924304ee254c1af427d815200f4858821b04ee078c019939d2b02114423b8199019a0d743f8811900b6055c0fa834f2db9036e13e80df06be036c992802681b7037c06d843686bf0d7c03a434d85120d2c0d8431b90260812154d0b1034259a44a0427d81aa037c1f586ef04fa025213bc341058108f610d823d0151095e066828308a602a207dc36f01f505be12f826908ae095a0b0c1e704fe115c15441438a260112092c125068216bc71c813d0272122c022814302c211548014161824a0d0471c813d200d050e09283411c7204e46d54125857238e2080ced5021e38ca019c27702c2049401983c713d100ce0b083c702020584092882f006627ca080c143020205bc13b812502c2222c4f487232e524b62181c2b32b9a0af20b7c125043a27cc13b8a3902de05841e7972907a9023e047804484ef058408083c502c204041a6816111160494aae89f8806700cc0b08125077a4d244fa4161824a0e940b083ab074e0f7404285a309b60c0c1fc839507c6111444c86a90b0a619c4fd83c31936050a0b0c3a7024a0e940808085020216442af8f932ba504960b082770249058620083f5024a4eec0b08a6d2776163c1e698ca82c306d42d080330ad20e5c538412582c20ea418d8a39081a049451f440d82c210041d4431b82c20ea4466821d03a606ac18d8143078605645728a3e88170dec018416182021ed41ee931b078605841e24401869a04021f7c44500890f161e28033069a00342da43c5911627cc3da820500610d3600e834d123e3ffc44587b513e50d3618d83c48117058c2b6808b06990e5e570839714c10f569b998b708050f1e4458100878b0f1408085a3010a222c1d343c5806627d41de83a486370c6c0e943bd877a15a400e83c50cde27bc01981d326ce0c6c00643c5803a15a401983c5001a4d9a1e2c10100660c6c0e989e720fa0f1c38b8b96877b08749a4814286370c6c080838f077a0f0c080949313ce1d0c4f743bd878600cca4989f4875f) (ReplayFast.packedGroup 6 0x7c0ce819f03420a4c0bb419f845a02040d8801f033e1b9c16b41cf810204c411681b101bd067e0148fab1546007a0cec22d010206c400f86e905ad05de6c38da129c600ca07dc0fb006503de07b8231046a3dba07bc0290ce63e22040c08100520bca040c01f045a03dc0ff4029803e05dc116801f00520204149814082ef1864116965681af00f40bb817b013a035a014c01f0c3208b401480810293595c0304081a72e007a014c01f0052008411686190dd24cb2030d42f029101560408026805300a400f822d03fe3654992802701a6037a014c22d2ca6007e11681d503c6007c4a081d10f4a00a403082132c86073a014c02900a9065e01e806103ea037c10485df013a065cb73819d032a0de4bcd4055803e25040f181d10f4a075402a801f03c607443d2819f0599074611b822f1ef900a601482b503ad00a60f5801f803e07440e981d50052075c15680550599075e11681fe803f08b400f41d183a2078a0e9c22d03fe08b40ea81e3008e4b8c2e081d303b6075c120898e83b717142e0822883af3e5411a8daa83a7078c0ea822d0906074602d82370151073e15986350365067e0ea822d06f2067cb2a8940837b42c40ff41b383be1bfc0084135a8fe1c5409a41ab87de0644a83416b8ee2042c0b54171821e4cfa0aac01d069d048e0b1827902a904760a18010823700740b1856d01160adc007807f06d216240b840a58662004605280110815029608d81d1014a06cc01840a5823606f4008883d05921ed40ac80a48023004408e811b039e06d40d583c126ce16dc0ac80c50a9a0ebc26b81e101ca048a0e7c01d001a046c1c781d2823b05a408dc389023a046a086c10d202d071e0869490838b0434aa3409d821a0272071c10d01c5070e086851c820704340814105821a04120a5c10d25d500ce0a58032829305240194143828600ca044c0890065025e04b803281bf037c01941b78a1600ca0d1c515006504ee09d80328127024c0194181834600ca043c087006503e607c803281af035c01940d581aa00ca0b4c1690065006e00d803280e71b1c039415b836e056a02fc18100bd070611f8e0083630d7c05e419f848a1ce2007c00f06ad026e04d83b8833711443244045891e01120c9c487008906462828044831b11d4022417988ee01120b9c479008905be233804482c31904022415d8c7601120a7c43b008905162428044827f11cc022413d88f60112044c089008902360468044827315ac022413788920112099c447008904beb1c9440824b099cbc3411d823a08749a481bc823b2dfc5b5859116720c8208dc5a307f9045e1938032800308b401881d504b6091412e800081b7036c70241138d6e0e4a087c0450a2200ca085c50f0089018e03180ca820350b40a2803281fb0df4be840fb9b42509408e8e2a8057122c02280fb01fa00ac6ed40fd88a611646ec40fb891601148af8ddd08aa456a078c1011b4d036e90d84572419033e0878344818f140c02240c1a78e50eca2840bf8cea1dc468340b987fe00b205bc3931fcd029605b88b08133252c0c94081a64a0d7a02bc5730089015612892ca80a3402480586bd1f7900be1c980f480370cdc01786ef00a2006c19b833d11ea0cdc028823d005d0146017833d01b500e67038455241d00be0b4802f06ee03f4016c02d07e500be19b833d0072246c017403986d2044a017c005027203c4812841e805b0f2c05c402ba2b2115c8af402983c6076c12080a8800b066c002802900564324001813d068e0014015802903364324001813d014a0d02015c005005200aca24802d0dbe02542fa895e805b0014014802b0336000c09e86e5068d00ae0028029033600b4001813d00564c941a380511e6900b6002802d04660d1a016c005005204bc09e802b005e08b41279325019600b40ae825f0d7607b2016c02b000a00a409e802f1e6a193499280cb049e08b4097819b047600b413a829904fe1aec632402f81b600c2016c0cb025e04f4066834b02ad00ae015802d000a0d1c0169589005100ae10d8029000a032c1a98291031a00ac09e83008057032c1488005033600a419d818d0006070437a834d025e0d1a014c029005e4ea2014c029005500be0148005005a00bc37c87b6805f00a401680050336000c37a87b6805b066c01780048053066c0028029005a00be37886eb000500b60cd8005005a00bc4928002805f135c00282ff03f600a4334803905421f9444481db01820ac402b819b053600bc0868137038a0154155809908ae08e4040879325a658c43674039800a076c0608029007208940cd8005000618041a3810d026e0a640e381e90d06253c2e381b105de091a01cc1db00521804060819b007202fc00180c7129e016c06782fb05da070a067c10f0e6e02a2063c19b00f902fe0148055844a001201cd5eb0053076c060819b017e00140658003007200c403e8055053609fc14083470472015c0148045021a04dc283873706ca0a6417b8269013e0a5a02ac045068e043409b850700aa364c4118797018e071c0f4823929cd031e6c988230f2e6244116834280ab00bc0e282ab0562015411c813306ca0bdc129809f053d00e60cd80bf0006001437286f9019603040ed803904fa0a5409f814f022e093406387b0817f001411980bf0009030600292b3012a0014121819b0686)))) (q (q (ReplayFast.packedGroup 6 0x58409c81f3030a04dc0478044801300541c98008803f19744de4009802a002400880070572037c163817f00c6007c26381c2803f0024008800701be0b1c00f80cb0d8e1b2490d8f132c220454705401f800e0ae408340158c0e013ca2980530c0e1f5c0279453000e0b1c15c8011001204e40f9816f0b6a00340c2805f24fe1d7c4de4009800e181c0279453031a0ae400f80de800f181c0279453000e0aec004818d08fa0142004c009000e0aecb0d81f3009e181c00a94530fae008ca5596050cb200d402b8137011e1eb426a810106b2070c0b483610049015e2ef80c2806b04e4a558185027204dc0478065008a072c6eb8583036a28a41f380258726575a011c00706ea002415d961b0c0e013ca2981390fae07cc0c281cb011e160c0da805b02810026303804f28a605c41e08007057604e43eb81f3030a4cfc04780c72c760502003c607009e514c00481710fae00240c08131013a07cc0278607002a514c09c8035004603e409b806500ce001c0ae8161031a0e4c93d806d0021001e09880bb02d2015c1388143002200940e580070b3e0cd41c183f6806b1f5c04e800903020502012c01106f6025a004c09d03e6013c303801528a604e43eb80352a360a8c12c8243014602ac0048e1f07de00943d6806f0f4e0282004c01103e6070c004804500d236a409b85df025e01d2055c0ab066658ea055c015027216741f788e9008a33cc26281850442199c02d40a3809e181c0f987d728a6027401a8259002a07640514015802a057c0c740a3878204e40128137008a031cb1d87ad01430d841f480f0806b00d404ec607009e514c09c87d703e6023c0c240978d6205fa02dc06726260f9c18d805b2bad0256043803280eb033c03a408b8fae07cc045408d8322004200dc01b002102260858010810302040fb924502fa1534c39878f03090206040924502fa00744689273118d0206199808111a207e41664081a48a05f40b4987301760412030c06102d90026008800909d6104203acf0f1e161ae4786400786c20fa4359800680e719d40084027804e078a01ec3af045605ac13d85b916ee021405f4013807a043400980e280d304cc022406189fa036a01fc011007e13f40e280da80b70054034806506aa03f450b405582fe1bf40084051819a05dc07d81210065012e066801f008e13ec2788c5d061a078a00fc0e100a6014402a801f0096005c02d401f80aa0144029801f019a004400484ff13560eb4030832504ce096c7df8f6f0d7e1b147d48fc31f823eec2ff96048097007402a80e101b20184104804b02c201cc2ef807502a2072203ac8c706d501ce2a6855503250186070805300a2015402d80d900c201cc0b0805707de0412039c0530711016e01880cd002a04dc047806100ae058412e83db002213fc275800901ca007c1d68ced064a23a47b78b6918ba3ea41e993471f763ee464781730705015e09c804480ab014402980e101b2007c066830b00ea01545e384e9178a015c00a805b00c223a4588888b1795016e02980750616017404688e31526016c5884055819a007c029807500a2015402bc18500ae0dfa02ac053003e033427a84df179e002403a830b0006038406c803100e6015402e808d11c62a54589805b942a016a039c0150dba2a5c07f8f3e80a3014402980cd00e60584008800909fe4e041d64075925a13d4495405180a201ce0018fb480ab04dc00a8fbf1a660334030816d1b42069c0328f871f1203447e081c11edd01460708051002a023c24d806080a3389c09c8184809704f40c2404789e213ec1d64027804e02b49928937023d009e01380030096025405a884500a206cc014c1610021009e001802900ea009c32d93a9065e18fc03940298142586c30080bd008e514c12b88fd0009000e001805500ea009c32d832f0006015401380290bea01ce2ff825680ab00a400f81ff01be015427d8081061a0efc039408192460d3c0a593d7151d015602a933f063d015699f83d08053000c00f80530052015418680cd00b72e7c27a8ba080ab000c014801f00a60c2c066402983fe015406f400383fe42c40018fe10006007c0ff802900b6037c47b85af04ad016e02d8fdc80e70d3c1c3814b27ad016e36484f109f613940088bc70cea2f12014c0030052082c7ef4053875e16ca014c1ff216218940d9802900a6037c06a88450361014e0ff90b10c4a06cc00180730362255c46b8319019a016c029815680e70ab47d0402983fe42c431281b3000600647c691210c3a0522001c1ff21620cac001873904161f5c21b82ad019602a402d8257033200663288072800707fc85880cb0416007c0ff90b1065607cc10980a900c603343eb843704ae000c14180df01b20ab40cb84a3023200a47648019014500a6055812d00ba056a00fc01f045a02040d882d7005203dc11681bc80a30144a3c8fc30d924052014c01f010202240108aa3005102260ce801f045a066c0d0819d011200a400f80110646025c09d822d0c260dfc0cf4089845a0684014803d003e17d40ce8081036234cc7da81251f7a073c0a286450c2a185c0449541032a0272044c097011205142e8861701ae0d9a0e7c1a1033a00441168081036213f406f41a1803e00a40408aa30579067ea878fe2805308b401481a1037a36840ce80110646073a0cec22d0052) (q (ReplayFast.packedGroup 6 0x2a540a5837f00f6368a016c2fd0049009e27a80cc804b05540058003004a2a141c5971115750096001802509ea009c187832d0691009e0018025000613d4066802d0aee218c40b9805001e21649b1857b304a08541418a79093e0c52012c3911502029c55b400b804e000c10e802500b6168c00583ed021204a404e84e500a601ccb1d82231e21002e020805f000600f42d18033010a002c84140418b4600cc013803d010a002c17c80ed01b900f6005800300b60f9402f84070765002e0138003006603a4012821d00b601cc04e805309ca01e4702800b1e2100ce012805b007a0ed45b6805f0066026a01ec025004e000c26f80cc804f009402d8073004e0e6402f8b770067014c2db4027804a01cc2d18003004e0e84678805f007a01b4278814c804f009c03985a30006021402083b6804f087402d80730b462a0c18b8aea804b087402d80730b4600cc0288025062e2a0a012c033004e017c044821d00b601cc2cd800300f201d45bb805300fa1cb40888569267a009203ec02700e600cc03a805b00be2ddc029821d019101d601380330b460144042800300e660fa028c033004e087402d807300062bac5b38041942a316a019c05b043a00cc0208a81004e0224001807909ae15a4060881130da2cd2020c033004e087402d804115121644016925880830104044800300f2009c01984d70ad20304408883b175a5334345805f00b6100c1e18b3d00a65cea020c089000601e4013803300be087402d804100a60322020cb83026a2d2a019c0890886009c00180e90066349442087c7308500ce013821d00065ffc0448bef0005009e044821d00b601cc0018027076a0edc5f78390804f01cc01385a300b6028a013c08900b6000c013889b175a0c72013c21d00b6168c42087c7004e0fb46288002804f20ec9e3882910724d8c04484d7043a016c001830f00f2164432f874680370bd4159804f023d000e00d800300ea01fc01380de8007006c001800501be00cc08e80150062014403e4003803602a40018093010e177c055801b006208142cf802701be0884188858a8007010400181e2815704ec0e540958402014463e407f803601d405481ff00fe0624019809508d502860508338815303bc06f820681470e6404283a081430eb404282ae808304ec0ff402d805a0102008c42d0021027e35b81c4807b00f4008409d82d6004204bc6b7038502460d5801081171adc6da403f8d6e00fa000c001002101d60d1801080df1adc0a3406d817e0042017c6b7005d01a635b809080cf1adc1c440658d6e09aa02fc27b0021016e115801080af1adc23640558d6e5da2029c771002101463798010809f1bb4008404d8d520042021c6b70d5d00de35b86ac801b1adc006400b80ba04340058102806b03ac0738398805b0f7c1e48348804b5504086402380ca4c4c30b881311961cc200fc0e90639006679481cc801f003c00a810f018e042c2cd81790032007c16083c12c760b7a00fc5ff25a206d4b1d80d28033003c00a810b002206340038019035226f200cc00f002a042c09f8011018e06340b7800700124d9c0ec859b0d1e1ac43c38153013e0b943af875b01e615642c5862d2f0a0b32004c0a90012032a00ac01d069e005400bc37f03a90056007814f003206340b78179027e001c0118015002e0074113862d003e0cc482f8184803f070c2ce80fd0ab20f8439487190809005e0078179000e06341398331016d0056003800f027e05e40b7818d0032005415980f30662070c00f826f002e072c2ce85870b12411c26a401f801e001c00a82b3066204fc0bc80230032003c0e1859d0022001c00a80f3031a05bc09f822707060ccc11082e501720e4c00f402382c6069408d4015802a00c400781910725005e03381f50309005600781790032070c37886ed031a001c583801705a602ec08280670029005e00c8007001e04fc0bc818d03861bc43768b072c7616841ba86b7056a02c40da82fd020a600400b8067262609b4386885f0e5e0d9c85991c720c243ec3f8913c803f480490486b924090066018800f02860e4a00ac26d03fd003e003800f01be01fc026862901e6076414285c3001e037c00c400f802a003c003801f31fa170c18282c4803f0054007800705660b4c2ff83750dda514c02195ef05e1006601b9452802b003c37c8030801f071400a85ff28a615a4007401580320054292860331fa01fa00cc00701be03cc0ec807f050a01342e19452802b15a4295804d28a6171400a8019038e057c00e8007003e03641048249089a007410e859b06b6008c184822704960e0c183802d1791008e1bf8876803f15a4295804d28a6170c00380f303b20a1200cc6f90b6900562cd80070566008402494530b86180c2b4852b037e16d400a86750ee260041c080ae802b001c15980490ad2514c301852b0b6a06fc3528011003e001c159804928a61a945ec801080131ae411d40078fae013c3039453000e0b1c15682b90012058400a87032c22015406f8b0724d2041c7d89019202600647cd40158c0e013ca298009000e0ae406f80150812008cb0880d280470ae402580de802b002400380df002a08ac33a963a802b1f5c303804f28a600240b0800701b20ae406f8139011607cc00a961102de06440c2806704e2008c102872d044d008e3d3963a802b) (ReplayFast.packedGroup 5 0x5b2000c009000101060318000807f027c000403d812e000201dc061000100de0458000806b00fc000403380de0002017c02f000100b603480008053019c000402780ca0002012c0570001007e02a8000803726f400040198ce2000200bc6c90001005636580008027010c0004011a5ee0002006c1130001002e0068000800700dc000c01100261c541d1800100160eb4009871500220abc2c8800300d6509c6a088968007000400580a1075a164400882af0ace000c9fe88a9115e150c38f932f27da05d409c803c80270004005801307760044001801500e201e403b813907a2149c0148005001e011409b8184802b00040058013002200540ac80170a4e156c15780a10e2e02040f283c300d61ee41f88174802f00540ac80010016004c1d685910022061c3d993632062000400580130142001c29080010016004c1dd81d5015e0b540ee40158002002c0098011000652a4296852b0866028409c81b5008e0b2c0e68019018a170ca2887a902560bfc16240138022000c00980790b1e24bc2848159086614b2009c0110ac2000c000858f288a215c6ef800b002600540b284f5012201342c28017076252741b194ff0769005e0008003002a13d49fa83b2802b005c00987b50002005448f82c2802f000c066808d2c76055c0008003006a007c1cd4015802215842c7944510b64f1c4a494a900220db40c182270e39004e00885610b1e511442d8855002606bc00980030002002c10283b3002a13d4046814c8027005c24980110ac2000c000858f288a216441983b909ea321c00581390026149a00bc01b011a163c0088561288a216c42a8017035e005200bc0010b1e005c00885610006511442d885510ae20dc0c5839d05f212540d6401b8002163c00d83b9002e049c345885d0765006e0138002802f000c00083b9076e06ec1b140158002004400180dd00760e82000c0010022060c00b4001802a076405280030016084c01881e300020c3400d8025036a1094010804f00950096008934900160e7a00ac003063200140ea826103c5004e00a80cc802300b4009801100060e4427a858d071a157cb9f4013804a0bf40088003002615dc431881710b24d8c008858f000615ec4994013956e000c0088af12ff2218c40b857a802300cc008800b005a2bf4012803d00262bfa01ec3f106e6020439e94ee8067002c0168afd159216641c54011802204e2009c00b005a0e2c00186d31575004601281b50392002c016838b004a16840018521006600440098abb061a02540834013804a00b40b3854d036a000c086805d03c1004600180a5000a10bcc838013002100ce005802d0006))) (q (ReplayFast.packedGroup 3 0xc00f8001001a00543238099000e0022001c001003a045cbb58a11003e005c00d8013001a005404c80df0006167c005401380025dac50880128037007c00d4013836e004a005c60504aa300cbb58227005a4a4c04140018052166c00080170016181412a8c032ed64704016400b8002072c0dc801f2ed60a140794001802e00ac2928523003a007c000800d001601041eb803a801700f401f83ef006a191c130808f01ea0612000c02b037e007c2da933f00161974000402b8052166c9e785690a521c2405980430b65005e091837e802b00cc02c80de801300ac004816d002a005c01c4043801e0124071400981b6) (q (ReplayFast.packedGroup 2 0x17dc00f8a11222e004401b825d027200cc01095ab016a000c2cd821d044e05ec012933e8007003400085f7142200dc09c801104ba00ccad58003003e008405a80e304ce5dac0138b07030a58f40114003800217dc00f8a11002200dc12e8171006600bc06f40018002005c0018261000a0602001c003267e) (ReplayFast.packedGroup 1 0xea8031001a000410b8019019500062b480012d4a003c2d94001800217dc001826314220042001c0270002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36399 : (runProg 6 (evenMask 217) (s36399,get4 s36399 0) p36399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h62 h64 h78 h80 h87 h90 h93 h102 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u30 := (R u62 (R u29 (R u26 Z1526 26) 29) 62)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s36399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R (R (R Z7376 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z921,Z4790,(R Z7811 u64 64),Z921⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5466,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6862 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z164,Z3820,Z7484,Z164⟩,⟨(R Z1091 u87 87),(R Z4929 u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1881,Z5671,Z1881,Z1881⟩,⟨(R Z2782 u126 126),Z6980,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4198 u87 87),(R Z7599 u30 30),(R Z347 u87 87)⟩,⟨Z1202,(R Z5051 u124 124),Z1202,Z1202⟩,⟨Z2072,Z5846,Z2072,Z2072⟩,⟨Z2891,(R Z7140 u30 30),Z2891,Z2891⟩⟩,⟨⟨(R u107 Z558 107),Z4512,(R Z7692 u28 28),(R u107 Z558 107)⟩,⟨Z1392,Z5309,Z1392,Z1392⟩,⟨(R u109 Z2320 109),(R Z6700 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3315 u124 124),(R (R Z7304 u16 16) u80 80),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R Z7401 u28 28),(R u65 Z31 65)⟩,⟨Z982,(R Z4814 u87 87),(R Z7841 u64 64),Z982⟩,⟨Z1673,Z5489,Z1673,Z1673⟩,⟨(R u113 Z2617 113),(R Z6907 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z190,Z3864,Z7517,Z190⟩,⟨(R Z1121 u30 30),Z4956,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1953,(R Z5702 u124 124),Z1953,Z1953⟩,⟨Z2815,(R Z7003 u30 30),Z2815,Z2815⟩⟩,⟨⟨Z372,Z4256,Z7630,Z372⟩,⟨Z1219,Z5213,Z1219,Z1219⟩,⟨(R u106 Z2196 106),(R Z6064 u28 28),(R u106 Z2196 106),(R u106 Z2196 106)⟩,⟨(R u43 Z3007 43),(R (R Z7176 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z613 u80 80),Z4604,(R (R Z7735 u28 28) u30 30),(R Z613 u80 80)⟩,⟨Z1444,(R Z5335 u87 87),Z1444,Z1444⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6767 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3380,(R (R (R Z7322 u16 16) u28 28) u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,Z7428,(R u65 Z64 65)⟩,⟨Z1008,Z4859,Z1008,Z1008⟩,⟨Z1784,(R Z5531 u87 87),Z1784,Z1784⟩,⟨Z2673,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z239 65),Z3981,(R Z7545 u64 64),(R u65 Z239 65)⟩,⟨Z1137,(R Z4978 u87 87),Z1137,Z1137⟩,⟨Z2022,(R Z5771 u124 124),Z2022,Z2022⟩,⟨Z2847,(R Z7033 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R Z400 u80 80),Z4334,(R Z7653 u30 30),(R Z400 u80 80)⟩,⟨(R Z1248 u87 87),Z5249,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2223 43),(R (R Z6269 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7215,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4700 u124 124),(R Z7759 u28 28),(R u78 Z703 78)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z5387 u124 124),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u113 Z2506 113),(R Z6796 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,(R (R Z7339 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R (R Z7452 u28 28) u64 64),(R u65 Z117 65)⟩,⟨Z1032,(R Z4882 u102 102),Z1032,Z1032⟩,⟨Z1861,(R (R (R Z5563 u87 87) u102 102) u124 124),Z1861,Z1861⟩,⟨(R u113 Z2720 113),Z6959,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4062,Z7576,(R u78 Z290 78)⟩,⟨Z1154,Z5022,Z1154,Z1154⟩,⟨Z2054,Z5807,Z2054,Z2054⟩,⟨Z2874,(R Z7073 u30 30),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z496 78),(R Z4388 u87 87),Z7674,(R u78 Z496 78)⟩,⟨(R u26 Z1317 26),Z5281,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2249 43),Z6476,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3244,(R Z7271 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R Z772 u80 80),Z4750,(R Z7779 u30 30),(R Z772 u80 80)⟩,⟨(R u29 Z1587 29),(R Z5422 u87 87),(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨Z2522,(R Z6828 u64 64),Z2522,Z2522⟩,⟨Z3524,(R (R (R Z7358 u16 16) u28 28) u80 80),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R (R Z7384 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z932,(R Z4796 u124 124),(R Z7816 u64 64),Z932⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5472,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2574,Z6876,Z2574,Z2574⟩⟩,⟨⟨Z174,Z3827,Z7490,Z174⟩,⟨Z1096,(R Z4934 u124 124),Z1096,Z1096⟩,⟨Z1885,(R Z5677 u124 124),Z1885,Z1885⟩,⟨(R (R Z2786 u102 102) u126 126),Z6989,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z351 u87 87),Z4218,(R (R Z7604 u30 30) u64 64),(R Z351 u87 87)⟩,⟨Z1206,(R Z5194 u87 87),Z1206,Z1206⟩,⟨Z2083,(R Z5863 u124 124),Z2083,Z2083⟩,⟨(R u113 Z2924 113),Z7147,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4560 u102 102),(R Z7697 u30 30),(R (R Z588 u16 16) u28 28)⟩,⟨Z1397,Z5317,Z1397,Z1397⟩,⟨(R u109 Z2327 109),(R Z6721 u28 28),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3322,(R (R Z7308 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,Z7411,(R u1 Z36 1)⟩,⟨Z986,(R Z4821 u87 87),Z7846,Z986⟩,⟨(R Z1677 u80 80),(R Z5500 u124 124),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2642,(R (R Z6919 u16 16) u80 80),Z2642,Z2642⟩⟩,⟨⟨Z194,Z3874,(R Z7523 u28 28),Z194⟩,⟨Z1125,Z4961,Z1125,Z1125⟩,⟨Z1962,Z5754,Z1962,Z1962⟩,⟨Z2821,(R (R Z7008 u30 30) u64 64),Z2821,Z2821⟩⟩,⟨⟨(R Z378 u16 16),Z4276,Z7639,(R Z378 u16 16)⟩,⟨Z1226,Z5218,Z1226,Z1226⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u110 110),(R Z6196 u28 28),(R (R u106 (R Z2203 u105 105) 106) u110 110),(R (R u106 (R Z2203 u105 105) 106) u110 110)⟩,⟨(R u107 Z3041 107),(R (R Z7181 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z617 u80 80),Z4618,(R (R (R Z7740 u28 28) u30 30) u64 64),(R Z617 u80 80)⟩,⟨(R Z1460 u90 90),Z5358,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6773 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3394,(R (R Z7327 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R Z7433 u64 64),(R u65 Z68 65)⟩,⟨Z1019,Z4864,Z1019,Z1019⟩,⟨(R u107 Z1819 107),(R Z5546 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2679 u124 124),(R Z6937 u30 30),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z268 u14 14),Z3992,Z7558,(R Z268 u14 14)⟩,⟨Z1141,Z4997,Z1141,Z1141⟩,⟨Z2035,Z5782,Z2035,Z2035⟩,⟨Z2856,(R (R Z7054 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R Z404 u80 80),Z4344,(R Z7657 u30 30),(R Z404 u80 80)⟩,⟨(R Z1252 u87 87),(R Z5255 u124 124),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2228 107),Z6304,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),Z7234,(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z4726 u124 124),(R Z7763 u28 28),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u29 Z1575 29),(R Z5393 u102 102),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2510 113),Z6806,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,(R (R (R Z7343 u16 16) u28 28) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R Z7457 u30 30),(R u65 Z127 65)⟩,⟨Z1036,Z4894,Z1036,Z1036⟩,⟨Z1866,(R Z5577 u87 87),Z1866,Z1866⟩,⟨Z2734,Z6963,Z2734,Z2734⟩⟩,⟨⟨Z309,Z4082,Z7580,Z309⟩,⟨Z1158,Z5028,Z1158,Z1158⟩,⟨Z2058,Z5813,Z2058,Z2058⟩,⟨Z2878,(R Z7098 u30 30),Z2878,Z2878⟩⟩,⟨⟨Z512,(R Z4408 u87 87),Z7679,Z512⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R Z5287 u102 102),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u107 (R u106 Z2269 106) 107),(R Z6532 u64 64),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨Z3260,(R Z7292 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z776,Z4772,(R Z7784 u30 30),Z776⟩,⟨Z1592,(R Z5427 u87 87),Z1592,Z1592⟩,⟨(R u49 Z2526 49),(R Z6842 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3545,(R (R (R Z7362 u16 16) u30 30) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R (R Z7389 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z941,Z4803,Z7828,Z941⟩,⟨Z1656,Z5477,Z1656,Z1656⟩,⟨(R u49 Z2588 49),(R Z6883 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z178,Z3831,Z7499,Z178⟩,⟨Z1102,Z4942,Z1102,Z1102⟩,⟨Z1889,(R Z5683 u102 102),Z1889,Z1889⟩,⟨Z2796,(R Z6995 u28 28),Z2796,Z2796⟩⟩,⟨⟨Z356,Z4236,Z7613,Z356⟩,⟨Z1211,(R Z5200 u102 102),Z1211,Z1211⟩,⟨Z2093,(R (R Z5965 u16 16) u80 80),Z2093,Z2093⟩,⟨(R u113 Z2937 113),(R Z7162 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z593,Z4576,(R Z7711 u64 64),Z593⟩,⟨Z1403,Z5322,Z1403,Z1403⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6739 u30 30),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3339,(R (R Z7313 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,Z7415,(R u1 Z40 1)⟩,⟨Z992,Z4839,(R Z7851 u64 64),Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5507 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2648,(R (R (R Z6923 u16 16) u30 30) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R Z7528 u28 28),(R u65 Z221 65)⟩,⟨Z1129,(R Z4967 u87 87),Z1129,Z1129⟩,⟨Z1967,Z5760,Z1967,Z1967⟩,⟨(R Z2837 u87 87),(R Z7021 u64 64),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z383,(R Z4314 u87 87),(R Z7644 u28 28),Z383⟩,⟨Z1240,(R Z5225 u87 87),Z1240,Z1240⟩,⟨(R u43 Z2212 43),(R (R Z6244 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3047 u124 124),(R (R Z7186 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4640 u102 102) u124 124),(R Z7750 u28 28),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1464 u124 124),(R Z5374 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2482 u110 110),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3432,(R (R (R Z7331 u16 16) u64 64) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z87,Z3735,(R Z7443 u64 64),Z87⟩,⟨Z1023,Z4871,Z1023,Z1023⟩,⟨Z1837,(R (R Z5551 u87 87) u102 102),Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R Z6945 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z272 u14 14),Z4012,Z7564,(R Z272 u14 14)⟩,⟨Z1145,Z5012,Z1145,Z1145⟩,⟨Z2046,(R Z5789 u102 102),Z2046,Z2046⟩,⟨(R Z2865 u64 64),(R (R (R Z7058 u16 16) u28 28) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4356,Z7663,(R u65 Z440 65)⟩,⟨Z1270,Z5270,Z1270,Z1270⟩,⟨(R u107 Z2237 107),(R Z6348 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7247 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z724,Z4736,(R (R Z7768 u28 28) u64 64),Z724⟩,⟨Z1579,(R Z5400 u124 124),Z1579,Z1579⟩,⟨(R u113 Z2514 113),(R Z6817 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3496,(R (R Z7349 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3799,Z7464,Z141⟩,⟨Z1040,Z4900,Z1040,Z1040⟩,⟨Z1873,(R Z5583 u87 87),Z1873,Z1873⟩,⟨(R u62 Z2749 62),Z6969,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z323,Z4104,(R (R Z7588 u28 28) u30 30),Z323⟩,⟨Z1162,(R (R Z5033 u102 102) u124 124),Z1162,Z1162⟩,⟨Z2062,(R (R Z5820 u102 102) u124 124),Z2062,Z2062⟩,⟨Z2882,(R Z7117 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z542 107),Z4476,Z7683,(R u107 Z542 107)⟩,⟨(R Z1382 u28 28),Z5293,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2275 107),(R Z6556 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3298,(R (R Z7296 u16 16) u80 80),Z3298,Z3298⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4777,(R (R Z7790 u30 30) u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1617,Z5445,Z1617,Z1617⟩,⟨(R u49 Z2531 49),(R Z6848 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3564,(R (R (R Z7366 u16 16) u30 30) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z960,Z4808,Z7835,Z960⟩,⟨Z1664,(R Z5483 u102 102),Z1664,Z1664⟩,⟨(R u113 Z2605 113),(R Z6892 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z186,Z3860,(R Z7503 u30 30),Z186⟩,⟨Z1111,(R Z4949 u124 124),Z1111,Z1111⟩,⟨(R u109 Z1931 109),(R Z5690 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2809,(R Z6999 u28 28),Z2809,Z2809⟩⟩,⟨⟨Z363,(R Z4244 u124 124),Z7625,Z363⟩,⟨Z1215,Z5207,Z1215,Z1215⟩,⟨(R Z2097 u102 102),Z6012,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7172 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z606,Z4587,(R Z7726 u64 64),Z606⟩,⟨Z1409,(R Z5328 u87 87),Z1409,Z1409⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6763 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3372,(R (R Z7318 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R Z7422 u64 64),(R u1 Z44 1)⟩,⟨Z999,Z4844,Z999,Z999⟩,⟨(R Z1756 u42 42),(R Z5525 u87 87),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨Z2661,(R (R Z6927 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z231 65),Z3883,(R Z7533 u30 30),(R u65 Z231 65)⟩,⟨Z1133,(R Z4972 u87 87),Z1133,Z1133⟩,⟨Z2017,(R (R Z5765 u102 102) u124 124),Z2017,Z2017⟩,⟨Z2841,Z7028,Z2841,Z2841⟩⟩,⟨⟨Z391,Z4329,(R Z7649 u28 28),Z391⟩,⟨Z1244,(R Z5231 u87 87),Z1244,Z1244⟩,⟨(R u43 Z2217 43),(R (R (R Z6256 u16 16) u28 28) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7192 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4664 u124 124),(R Z7754 u28 28),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u61 61),(R Z5382 u102 102),(R (R (R u29 Z1488 29) u30 30) u61 61),(R (R (R u29 Z1488 29) u30 30) u61 61)⟩,⟨(R Z2486 u80 80),(R Z6784 u30 30),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3437,(R (R Z7335 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R Z7448 u28 28),(R u1 Z100 1)⟩,⟨Z1028,(R Z4876 u102 102),Z1028,Z1028⟩,⟨Z1856,(R Z5558 u87 87),Z1856,Z1856⟩,⟨(R u113 Z2713 113),Z6952,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4038 u124 124),(R Z7569 u30 30),(R u78 Z281 78)⟩,⟨Z1150,Z5017,Z1150,Z1150⟩,⟨Z2050,(R Z5795 u102 102),Z2050,Z2050⟩,⟨Z2869,(R (R Z7063 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z459,Z4368,Z7667,Z459⟩,⟨(R Z1304 u90 90),Z5276,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z6400 u64 64),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3238,(R Z7255 u28 28),Z3238,Z3238⟩⟩,⟨⟨(R Z749 u16 16),Z4742,(R Z7774 u30 30),(R Z749 u16 16)⟩,⟨(R u29 Z1583 29),Z5414,(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R u113 Z2518 113),Z6822,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,(R (R (R Z7354 u16 16) u28 28) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3813,Z7476,Z159⟩,⟨Z1045,(R Z4923 u87 87),Z1045,Z1045⟩,⟨Z1877,Z5665,Z1877,Z1877⟩,⟨Z2757,(R Z6973 u30 30),Z2757,Z2757⟩⟩,⟨⟨Z333,Z4118,(R Z7595 u28 28),Z333⟩,⟨Z1166,Z5041,Z1166,Z1166⟩,⟨Z2066,(R (R Z5832 u102 102) u124 124),Z2066,Z2066⟩,⟨Z2886,(R Z7133 u28 28),Z2886,Z2886⟩⟩,⟨⟨(R u107 Z551 107),Z4498,(R Z7687 u64 64),(R u107 Z551 107)⟩,⟨Z1388,Z5303,Z1388,Z1388⟩,⟨(R u45 Z2301 45),(R Z6628 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7300 u16 16) u80 80),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4783,(R (R Z7796 u30 30) u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5451 u124 124),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2551 113),(R Z6852 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3574,(R (R Z7371 u16 16) u80 80),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R (R Z7378 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z922,(R Z4791 u102 102),Z7812,Z922⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5468,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2556 113),(R Z6868 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z165,Z3821,(R Z7485 u64 64),Z165⟩,⟨(R Z1093 u93 93),Z4930,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1882,(R Z5672 u102 102),Z1882,Z1882⟩,⟨(R Z2783 u102 102),(R Z6981 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z348,(R Z4200 u87 87),(R Z7600 u30 30),Z348⟩,⟨Z1203,Z5053,Z1203,Z1203⟩,⟨Z2080,(R Z5847 u124 124),Z2080,Z2080⟩,⟨Z2892,(R Z7141 u30 30),Z2892,Z2892⟩⟩,⟨⟨Z565,Z4554,(R Z7693 u28 28),Z565⟩,⟨Z1393,(R Z5311 u124 124),Z1393,Z1393⟩,⟨(R u109 Z2321 109),(R Z6708 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7305 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7402 u30 30),(R u65 Z32 65)⟩,⟨(R Z983 u87 87),(R Z4816 u87 87),(R Z7842 u64 64),(R Z983 u87 87)⟩,⟨(R Z1674 u80 80),Z5490,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2626,Z6913,Z2626,Z2626⟩⟩,⟨⟨Z191,Z3866,Z7519,Z191⟩,⟨Z1122,Z4957,Z1122,Z1122⟩,⟨Z1955,Z5704,Z1955,Z1955⟩,⟨Z2816,(R Z7004 u30 30),Z2816,Z2816⟩⟩,⟨⟨(R Z375 u16 16),(R Z4258 u87 87),(R Z7632 u64 64),(R Z375 u16 16)⟩,⟨Z1220,(R Z5214 u102 102),Z1220,Z1220⟩,⟨(R u106 Z2197 106),(R Z6100 u64 64),(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨(R u43 Z3009 43),(R (R Z7177 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z614 u80 80),Z4606,(R (R Z7736 u28 28) u30 30),(R Z614 u80 80)⟩,⟨Z1445,(R Z5336 u87 87),Z1445,Z1445⟩,⟨Z2435,(R (R (R Z6769 u16 16) u28 28) u80 80),Z2435,Z2435⟩,⟨Z3382,(R (R (R Z7323 u16 16) u30 30) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,Z7429,(R u65 Z65 65)⟩,⟨Z1016,(R Z4860 u102 102),Z1016,Z1016⟩,⟨(R u43 Z1789 43),(R Z5542 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2675 u124 124),Z6933,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z244,Z3983,Z7547,Z244⟩,⟨Z1138,Z4992,Z1138,Z1138⟩,⟨Z2025,Z5773,Z2025,Z2025⟩,⟨Z2850,(R Z7036 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z401 u80 80),Z4336,(R Z7654 u30 30),(R Z401 u80 80)⟩,⟨(R Z1249 u87 87),(R Z5250 u102 102),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2224 43),(R (R Z6280 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7217 u28 28),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z705 78),Z4706,(R Z7760 u28 28),(R u78 Z705 78)⟩,⟨Z1572,Z5389,Z1572,Z1572⟩,⟨(R u113 Z2507 113),(R Z6797 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,(R (R Z7340 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R Z7453 u30 30),(R u65 Z118 65)⟩,⟨Z1033,Z4884,Z1033,Z1033⟩,⟨Z1862,(R (R Z5565 u87 87) u102 102),Z1862,Z1862⟩,⟨(R u113 Z2725 113),Z6960,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4064,(R Z7577 u64 64),(R Z296 u102 102)⟩,⟨Z1155,Z5024,Z1155,Z1155⟩,⟨Z2055,(R Z5808 u124 124),Z2055,Z2055⟩,⟨Z2875,(R Z7085 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R (R Z4392 u87 87) u102 102),Z7675,(R u106 (R u78 Z498 78) 106)⟩,⟨(R u26 Z1327 26),(R Z5282 u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2250 43),Z6477,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3246,(R Z7286 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z773 u80 80),Z4768,(R (R Z7781 u30 30) u64 64),(R Z773 u80 80)⟩,⟨(R u29 Z1588 29),(R (R Z5423 u87 87) u102 102),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2523 49),(R Z6838 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3525,(R (R (R Z7359 u16 16) u28 28) u80 80),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R Z7385 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z933 u90 90),Z4798,(R Z7817 u64 64),(R Z933 u90 90)⟩,⟨Z1652,(R Z5473 u102 102),Z1652,Z1652⟩,⟨Z2575,(R Z6877 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z175,Z3828,(R Z7491 u28 28),Z175⟩,⟨Z1098,Z4936,Z1098,Z1098⟩,⟨Z1886,Z5679,Z1886,Z1886⟩,⟨Z2787,(R Z6991 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z352 u87 87),Z4220,Z7607,(R Z352 u87 87)⟩,⟨Z1207,Z5196,Z1207,Z1207⟩,⟨Z2084,Z5865,Z2084,Z2084⟩,⟨(R u113 Z2928 113),Z7158,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z589 u28 28),Z4570,(R Z7701 u30 30),(R Z589 u28 28)⟩,⟨Z1398,Z5318,Z1398,Z1398⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u110 110),(R Z6722 u30 30),(R (R u109 (R Z2328 u105 105) 109) u110 110),(R (R u109 (R Z2328 u105 105) 109) u110 110)⟩,⟨Z3328,(R (R Z7309 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,Z7412,(R u1 Z37 1)⟩,⟨(R Z988 u87 87),(R Z4822 u87 87),(R Z7847 u64 64),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5502,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2645,(R (R Z6920 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R Z7524 u28 28),(R u1 Z195 1)⟩,⟨Z1126,Z4962,Z1126,Z1126⟩,⟨Z1963,Z5756,Z1963,Z1963⟩,⟨Z2834,(R Z7015 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R Z379 u16 16),(R Z4282 u102 102),Z7640,(R Z379 u16 16)⟩,⟨Z1227,(R Z5219 u124 124),Z1227,Z1227⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u110 110),(R Z6232 u64 64),(R (R u106 (R Z2204 u105 105) 106) u110 110),(R (R u106 (R Z2204 u105 105) 106) u110 110)⟩,⟨(R u107 Z3042 107),(R (R Z7182 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z618,(R Z4630 u102 102),(R (R Z7747 u28 28) u64 64),Z618⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5360 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6774 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3395,(R (R Z7328 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R Z7434 u28 28),(R u65 Z69 65)⟩,⟨Z1020,(R Z4865 u124 124),Z1020,Z1020⟩,⟨(R u107 Z1827 107),(R Z5547 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2680 u124 124),Z6940,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z269 u14 14),(R Z3996 u87 87),Z7559,(R Z269 u14 14)⟩,⟨Z1142,Z4998,Z1142,Z1142⟩,⟨Z2038,(R Z5783 u124 124),Z2038,Z2038⟩,⟨Z2859,(R (R Z7055 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R Z405 u80 80),Z4350,(R Z7658 u30 30),(R Z405 u80 80)⟩,⟨Z1253,Z5257,Z1253,Z1253⟩,⟨(R u107 Z2229 107),(R Z6312 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z7237 u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R Z4728 u124 124),(R Z7764 u28 28),(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨(R u29 Z1576 29),(R (R Z5394 u102 102) u124 124),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2511 113),(R Z6809 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,(R (R (R Z7344 u16 16) u30 30) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R Z7458 u30 30),(R u65 Z128 65)⟩,⟨Z1037,(R Z4895 u124 124),Z1037,Z1037⟩,⟨Z1867,(R (R Z5578 u87 87) u124 124),Z1867,Z1867⟩,⟨(R u62 Z2742 62),Z6964,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z310,Z4084,Z7583,Z310⟩,⟨Z1159,(R Z5029 u102 102),Z1159,Z1159⟩,⟨Z2059,(R Z5815 u124 124),Z2059,Z2059⟩,⟨Z2879,Z7102,Z2879,Z2879⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4410 u87 87) u124 124),Z7680,(R u43 Z519 43)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R Z5288 u102 102),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u107 (R u106 Z2270 106) 107),(R Z6540 u28 28),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨Z3261,(R (R Z7293 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4774,(R (R Z7786 u30 30) u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,(R (R Z5428 u87 87) u124 124),Z1604,Z1604⟩,⟨(R u49 Z2527 49),(R Z6843 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3546,(R (R (R Z7363 u16 16) u30 30) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z957,Z4804,(R Z7831 u64 64),Z957⟩,⟨Z1658,(R Z5478 u124 124),Z1658,Z1658⟩,⟨(R u113 Z2602 113),(R (R Z6885 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z179,Z3854,(R Z7500 u64 64),Z179⟩,⟨Z1105,(R Z4944 u102 102),Z1105,Z1105⟩,⟨Z1890,(R (R Z5684 u102 102) u124 124),Z1890,Z1890⟩,⟨Z2797,(R Z6996 u28 28),Z2797,Z2797⟩⟩,⟨⟨Z357,Z4238,(R Z7617 u64 64),Z357⟩,⟨Z1212,Z5203,Z1212,Z1212⟩,⟨Z2094,Z5972,Z2094,Z2094⟩,⟨(R Z2942 u105 105),(R Z7166 u64 64),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z594,(R Z4578 u124 124),(R Z7722 u64 64),Z594⟩,⟨Z1404,Z5323,Z1404,Z1404⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6747 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3351,(R (R Z7314 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,Z7417,(R u1 Z41 1)⟩,⟨Z993,Z4840,(R Z7852 u64 64),Z993⟩,⟨Z1731,(R Z5522 u87 87),Z1731,Z1731⟩,⟨Z2651,(R (R Z6924 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z225 65),Z3880,(R (R Z7530 u28 28) u64 64),(R u65 Z225 65)⟩,⟨Z1130,(R Z4969 u87 87),Z1130,Z1130⟩,⟨Z1969,(R Z5761 u102 102),Z1969,Z1969⟩,⟨(R Z2838 u87 87),Z7022,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z385,(R Z4316 u87 87),(R Z7645 u28 28),Z385⟩,⟨Z1241,(R Z5226 u87 87),Z1241,Z1241⟩,⟨(R u43 Z2213 43),(R (R Z6248 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3073 u64 64),(R (R (R Z7187 u16 16) u64 64) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4646 u102 102),(R Z7751 u28 28),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5377,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6779,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3433,(R (R Z7332 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R (R Z7444 u28 28) u30 30),Z88⟩,⟨Z1024,Z4872,Z1024,Z1024⟩,⟨Z1849,(R Z5554 u87 87),Z1849,Z1849⟩,⟨(R u49 Z2694 49),Z6948,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z273 u14 14),Z4016,(R Z7566 u64 64),(R Z273 u14 14)⟩,⟨Z1146,(R Z5013 u102 102),Z1146,Z1146⟩,⟨Z2047,(R Z5791 u102 102),Z2047,Z2047⟩,⟨(R Z2866 u64 64),(R (R (R Z7059 u16 16) u30 30) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4358 u124 124),Z7664,(R u65 Z446 65)⟩,⟨Z1296,Z5272,Z1296,Z1296⟩,⟨(R u107 Z2238 107),(R Z6364 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7248 u28 28) u30 30),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4737 u87 87),(R Z7769 u30 30),(R Z746 u16 16)⟩,⟨Z1580,Z5402,Z1580,Z1580⟩,⟨(R u113 Z2515 113),(R Z6819 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3498,(R (R Z7351 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z150,Z3800,(R Z7467 u64 64),Z150⟩,⟨Z1041,(R Z4902 u124 124),Z1041,Z1041⟩,⟨Z1874,(R (R Z5585 u87 87) u124 124),Z1874,Z1874⟩,⟨Z2750,(R Z6970 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z328,Z4108,(R Z7590 u28 28),Z328⟩,⟨Z1163,(R Z5035 u102 102),Z1163,Z1163⟩,⟨Z2063,(R Z5822 u102 102),Z2063,Z2063⟩,⟨Z2883,Z7125,Z2883,Z2883⟩⟩,⟨⟨(R u107 Z545 107),Z4478,(R Z7684 u64 64),(R u107 Z545 107)⟩,⟨(R Z1383 u28 28),Z5294,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2277 107),(R Z6564 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3299,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3299,Z3299⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4779,(R Z7791 u30 30),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5446 u102 102),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2532 49),(R Z6849 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3566,(R (R (R Z7367 u16 16) u30 30) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z970,Z4809,(R Z7836 u64 64),Z970⟩,⟨Z1666,(R Z5484 u102 102),Z1666,Z1666⟩,⟨(R u113 Z2613 113),(R Z6900 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z187,Z3861,Z7507,Z187⟩,⟨Z1114,Z4951,Z1114,Z1114⟩,⟨(R u109 Z1936 109),Z5698,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2810,(R (R Z7000 u28 28) u64 64),Z2810,Z2810⟩⟩,⟨⟨Z365,Z4250,(R Z7626 u64 64),Z365⟩,⟨Z1216,(R Z5208 u87 87),Z1216,Z1216⟩,⟨(R Z2098 u102 102),(R Z6028 u64 64),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2999,(R (R Z7173 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z607,Z4588,(R Z7731 u64 64),Z607⟩,⟨Z1410,(R Z5330 u87 87),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3373,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,Z7423,(R u1 Z45 1)⟩,⟨Z1001,Z4845,Z1001,Z1001⟩,⟨(R u106 Z1771 106),(R Z5527 u87 87),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨Z2664,(R (R Z6928 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R Z7534 u30 30),(R u65 Z232 65)⟩,⟨Z1134,(R Z4974 u87 87),Z1134,Z1134⟩,⟨Z2018,(R Z5767 u102 102),Z2018,Z2018⟩,⟨Z2843,Z7029,Z2843,Z2843⟩⟩,⟨⟨Z392,Z4330,(R Z7650 u28 28),Z392⟩,⟨Z1245,(R (R Z5232 u87 87) u124 124),Z1245,Z1245⟩,⟨(R u43 Z2218 43),(R (R (R Z6257 u16 16) u30 30) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7193 u30 30),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4694,(R Z7755 u28 28),(R u109 Z657 109)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u61 61),Z5383,(R (R (R u29 Z1489 29) u30 30) u61 61),(R (R (R u29 Z1489 29) u30 30) u61 61)⟩,⟨(R u49 Z2491 49),Z6788,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3439,(R (R Z7336 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R Z7449 u28 28),(R u1 Z102 1)⟩,⟨Z1029,(R Z4878 u102 102),Z1029,Z1029⟩,⟨Z1857,(R (R Z5559 u87 87) u102 102),Z1857,Z1857⟩,⟨(R u113 Z2714 113),Z6954,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4040 u124 124),Z7570,(R u78 Z284 78)⟩,⟨Z1151,(R Z5018 u124 124),Z1151,Z1151⟩,⟨Z2051,Z5797,Z2051,Z2051⟩,⟨Z2870,(R (R Z7064 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z486 78),(R Z4374 u87 87),Z7668,(R u78 Z486 78)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5277 u102 102),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2242,(R Z6448 u64 64),Z2242,Z2242⟩,⟨Z3239,(R (R Z7256 u28 28) u64 64),Z3239,Z3239⟩⟩,⟨⟨Z750,(R Z4743 u102 102),(R (R Z7775 u30 30) u64 64),Z750⟩,⟨(R u29 Z1584 29),(R Z5416 u124 124),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2519 113),Z6823,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3517,(R (R (R Z7355 u16 16) u28 28) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z160,Z3816,(R Z7478 u64 64),Z160⟩,⟨Z1065,Z4925,Z1065,Z1065⟩,⟨Z1878,Z5667,Z1878,Z1878⟩,⟨Z2764,Z6975,Z2764,Z2764⟩⟩,⟨⟨Z335,Z4120,(R (R Z7596 u28 28) u64 64),Z335⟩,⟨Z1167,Z5047,Z1167,Z1167⟩,⟨Z2067,(R Z5834 u102 102),Z2067,Z2067⟩,⟨Z2887,(R (R Z7136 u28 28) u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u107 Z554 107),Z4500,(R (R Z7688 u28 28) u30 30),(R u107 Z554 107)⟩,⟨Z1389,(R Z5304 u124 124),Z1389,Z1389⟩,⟨(R u45 Z2306 45),Z6673,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7301 u16 16) u80 80),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z883,Z4784,(R Z7807 u64 64),Z883⟩,⟨(R Z1623 u87 87),Z5453,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2552 113),(R Z6853 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,(R (R Z7372 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R (R (R Z7382 u16 16) u64 64) u80 80),(R u1 Z8 1)⟩,⟨(R Z930 u90 90),Z4794,(R Z7814 u64 64),(R Z930 u90 90)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5469,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),(R Z6873 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z172,Z3825,(R Z7487 u64 64),Z172⟩,⟨(R (R Z1094 u87 87) u93 93),Z4932,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1883,Z5675,Z1883,Z1883⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6982 u28 28),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R Z349 u87 87),Z4214,(R Z7601 u30 30),(R Z349 u87 87)⟩,⟨Z1204,(R Z5055 u124 124),Z1204,Z1204⟩,⟨Z2081,Z5849,Z2081,Z2081⟩,⟨Z2893,(R Z7142 u30 30),Z2893,Z2893⟩⟩,⟨⟨Z567,Z4556,(R Z7695 u28 28),Z567⟩,⟨Z1394,(R Z5313 u87 87),Z1394,Z1394⟩,⟨(R u109 Z2325 109),(R Z6712 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3652,Z7406,(R u65 Z34 65)⟩,⟨(R Z984 u87 87),(R Z4817 u87 87),Z7843,(R Z984 u87 87)⟩,⟨(R Z1675 u80 80),(R Z5491 u124 124),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2628,(R (R Z6917 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z192,Z3868,(R Z7521 u64 64),Z192⟩,⟨Z1123,(R Z4958 u102 102),Z1123,Z1123⟩,⟨Z1956,(R Z5706 u124 124),Z1956,Z1956⟩,⟨Z2818,(R Z7005 u30 30),Z2818,Z2818⟩⟩,⟨⟨Z376,Z4266,(R Z7633 u28 28),Z376⟩,⟨Z1221,Z5215,Z1221,Z1221⟩,⟨(R u106 Z2201 106),(R Z6165 u64 64),(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R u43 Z3018 43),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z615,Z4608,(R (R Z7737 u28 28) u30 30),Z615⟩,⟨Z1447,(R (R Z5337 u87 87) u124 124),Z1447,Z1447⟩,⟨(R Z2456 u64 64),(R (R (R Z6770 u16 16) u30 30) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3390,(R (R Z7324 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,Z7430,(R u65 Z66 65)⟩,⟨Z1017,Z4861,Z1017,Z1017⟩,⟨(R u107 Z1815 107),(R (R Z5543 u87 87) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2676 u124 124),Z6934,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z247,Z3984,(R Z7551 u64 64),Z247⟩,⟨Z1139,Z4993,Z1139,Z1139⟩,⟨Z2026,Z5779,Z2026,Z2026⟩,⟨Z2852,(R (R Z7037 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z402,(R Z4338 u102 102),(R Z7655 u30 30),Z402⟩,⟨(R Z1250 u87 87),Z5253,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2225 43),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z7223,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z714 78),Z4708,(R Z7761 u28 28),(R u78 Z714 78)⟩,⟨(R u29 Z1573 29),(R Z5390 u102 102),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2508 113),Z6801,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,(R (R Z7341 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R Z7455 u30 30),(R u65 Z125 65)⟩,⟨Z1034,Z4885,Z1034,Z1034⟩,⟨Z1863,(R (R Z5569 u87 87) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2726 113),(R Z6961 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,(R Z4068 u87 87),(R Z7578 u28 28),Z300⟩,⟨Z1156,Z5025,Z1156,Z1156⟩,⟨Z2056,Z5810,Z2056,Z2056⟩,⟨Z2876,(R Z7086 u30 30),Z2876,Z2876⟩⟩,⟨⟨(R u106 Z500 106),(R Z4404 u87 87),(R Z7677 u64 64),(R u106 Z500 106)⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),Z5284,(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨(R u43 Z2251 43),(R Z6492 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3252,(R Z7289 u64 64),Z3252,Z3252⟩⟩,⟨⟨(R Z774 u80 80),Z4769,(R Z7782 u30 30),(R Z774 u80 80)⟩,⟨Z1590,(R Z5424 u87 87),Z1590,Z1590⟩,⟨(R u49 Z2524 49),(R (R Z6839 u28 28) u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,(R (R (R Z7360 u16 16) u28 28) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R Z934 u90 90),(R Z4799 u87 87),(R Z7822 u64 64),(R Z934 u90 90)⟩,⟨Z1653,Z5474,Z1653,Z1653⟩,⟨(R u49 Z2576 49),(R Z6880 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z176,Z3829,(R Z7492 u30 30),Z176⟩,⟨Z1099,Z4937,Z1099,Z1099⟩,⟨Z1887,(R Z5680 u102 102),Z1887,Z1887⟩,⟨Z2790,(R (R Z6992 u28 28) u30 30),Z2790,Z2790⟩⟩,⟨⟨Z353,(R Z4224 u102 102),Z7610,Z353⟩,⟨Z1209,Z5198,Z1209,Z1209⟩,⟨Z2085,(R Z5867 u124 124),Z2085,Z2085⟩,⟨(R u113 Z2930 113),Z7159,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4572,(R Z7703 u30 30),(R (R Z590 u16 16) u28 28)⟩,⟨Z1399,(R Z5319 u102 102),Z1399,Z1399⟩,⟨(R u45 Z2331 45),(R Z6730 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,(R (R (R Z7310 u16 16) u28 28) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,(R Z7413 u28 28),(R u1 Z38 1)⟩,⟨Z989,(R (R Z4823 u87 87) u124 124),(R Z7848 u64 64),Z989⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5503 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2646,(R (R Z6921 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z200 1),Z3876,(R Z7525 u28 28),(R u1 Z200 1)⟩,⟨Z1127,(R Z4963 u124 124),Z1127,Z1127⟩,⟨Z1964,Z5757,Z1964,Z1964⟩,⟨(R Z2835 u87 87),Z7017,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z380,Z4294,(R Z7642 u64 64),Z380⟩,⟨Z1238,Z5221,Z1238,Z1238⟩,⟨(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R Z6236 u16 16) u80 80),(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R u106 (R Z2206 u105 105) 106) u110 110)⟩,⟨(R u107 Z3044 107),(R (R Z7184 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4632 u102 102),(R Z7748 u28 28),(R u45 Z631 45)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5362,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6775 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3397,(R (R Z7329 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R Z7435 u30 30),(R u65 Z70 65)⟩,⟨Z1021,Z4867,Z1021,Z1021⟩,⟨(R u107 Z1828 107),(R (R Z5548 u87 87) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2681,Z6942,Z2681,Z2681⟩⟩,⟨⟨Z270,Z4002,(R Z7560 u64 64),Z270⟩,⟨Z1143,(R Z4999 u124 124),Z1143,Z1143⟩,⟨Z2043,Z5785,Z2043,Z2043⟩,⟨(R Z2861 u64 64),(R (R Z7056 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4352,(R (R Z7659 u30 30) u64 64),(R u1 Z414 1)⟩,⟨Z1254,Z5268,Z1254,Z1254⟩,⟨(R u107 Z2230 107),Z6320,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3211,(R Z7238 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4734,(R (R Z7765 u28 28) u64 64),(R (R u78 Z722 78) u110 110)⟩,⟨Z1577,(R Z5396 u102 102),Z1577,Z1577⟩,⟨(R u113 Z2512 113),Z6810,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,(R (R Z7345 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R Z7459 u30 30),(R u65 Z130 65)⟩,⟨Z1038,Z4897,Z1038,Z1038⟩,⟨Z1869,(R Z5580 u87 87),Z1869,Z1869⟩,⟨(R u62 Z2745 62),Z6966,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z320,(R Z4090 u102 102),Z7584,Z320⟩,⟨Z1160,(R Z5031 u102 102),Z1160,Z1160⟩,⟨Z2060,(R Z5818 u102 102),Z2060,Z2060⟩,⟨Z2880,(R Z7108 u28 28),Z2880,Z2880⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4412 u87 87) u124 124),(R Z7681 u64 64),(R u43 Z522 43)⟩,⟨Z1360,(R (R Z5289 u102 102) u124 124),Z1360,Z1360⟩,⟨(R u107 (R u106 Z2272 106) 107),(R Z6549 u28 28),(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨Z3262,(R (R Z7294 u16 16) u80 80),Z3262,Z3262⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4775,(R Z7787 u30 30),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1605,(R Z5430 u87 87),Z1605,Z1605⟩,⟨(R u49 Z2528 49),(R Z6844 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3547,(R (R (R Z7364 u16 16) u30 30) u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R (R Z7392 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z958,(R Z4805 u102 102),Z7833,Z958⟩,⟨Z1660,Z5480,Z1660,Z1660⟩,⟨(R u113 Z2603 113),Z6890,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z184,Z3858,Z7501,Z184⟩,⟨Z1107,Z4947,Z1107,Z1107⟩,⟨(R u45 Z1892 45),(R Z5686 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2807,(R Z6997 u28 28),Z2807,Z2807⟩⟩,⟨⟨Z359,Z4240,(R Z7622 u64 64),Z359⟩,⟨Z1213,Z5204,Z1213,Z1213⟩,⟨Z2095,Z5984,Z2095,Z2095⟩,⟨Z2946,Z7167,Z2946,Z2946⟩⟩,⟨⟨Z599,(R Z4580 u124 124),Z7724,Z599⟩,⟨Z1407,(R Z5324 u124 124),Z1407,Z1407⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6748 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3357,(R (R Z7315 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,Z7419,(R u1 Z42 1)⟩,⟨Z995,(R Z4841 u102 102),Z995,Z995⟩,⟨Z1754,(R Z5523 u87 87),Z1754,Z1754⟩,⟨Z2652,(R (R Z6925 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R Z7531 u30 30),(R u65 Z226 65)⟩,⟨Z1131,(R Z4970 u87 87),Z1131,Z1131⟩,⟨Z1996,(R Z5763 u102 102),Z1996,Z1996⟩,⟨(R Z2839 u87 87),Z7023,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z386,Z4322,(R Z7647 u28 28),Z386⟩,⟨Z1242,(R (R Z5227 u87 87) u102 102),Z1242,Z1242⟩,⟨(R u43 Z2214 43),(R (R Z6252 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7189,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4648 u102 102),(R Z7752 u28 28),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u29 Z1477 29),Z5378,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6781,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3434,(R (R (R Z7333 u16 16) u28 28) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R Z7445 u28 28),(R u1 Z89 1)⟩,⟨Z1026,(R Z4873 u124 124),Z1026,Z1026⟩,⟨Z1850,(R Z5555 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R Z6949 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z275 78),Z4032,Z7567,(R u78 Z275 78)⟩,⟨Z1147,Z5014,Z1147,Z1147⟩,⟨Z2048,(R Z5792 u102 102),Z2048,Z2048⟩,⟨Z2867,(R (R Z7060 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z449 65),(R Z4360 u124 124),Z7665,(R u65 Z449 65)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5273,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2239 107),(R Z6397 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7250 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4739,(R Z7771 u30 30),(R Z747 u16 16)⟩,⟨Z1581,(R Z5409 u124 124),Z1581,Z1581⟩,⟨(R u113 Z2516 113),(R Z6820 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3500,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z155,Z3810,(R Z7473 u64 64),Z155⟩,⟨Z1042,Z4921,Z1042,Z1042⟩,⟨Z1875,Z5663,Z1875,Z1875⟩,⟨(R u62 Z2751 62),Z6971,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z330,(R Z4110 u124 124),(R Z7592 u28 28),Z330⟩,⟨Z1164,Z5037,Z1164,Z1164⟩,⟨Z2064,(R Z5828 u102 102),Z2064,Z2064⟩,⟨Z2884,(R Z7130 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z547 107),Z4494,Z7685,(R u107 Z547 107)⟩,⟨(R Z1385 u28 28),(R Z5295 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2298 45),Z6612,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3300,(R (R (R Z7298 u16 16) u30 30) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4780,(R (R Z7793 u30 30) u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5447,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2549 113),(R Z6850 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3569,(R (R (R Z7368 u16 16) u30 30) u80 80),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z971,(R Z4810 u124 124),Z7837,Z971⟩,⟨Z1669,(R (R Z5485 u102 102) u124 124),Z1669,Z1669⟩,⟨(R u113 Z2614 113),Z6902,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z188,Z3862,Z7510,Z188⟩,⟨(R Z1117 u30 30),(R Z4952 u87 87),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R Z1939 u102 102),(R Z5699 u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2811,(R Z7001 u30 30),Z2811,Z2811⟩⟩,⟨⟨Z366,Z4252,Z7628,Z366⟩,⟨Z1217,Z5210,Z1217,Z1217⟩,⟨(R Z2099 u102 102),(R (R Z6040 u16 16) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u43 Z3002 43),(R (R Z7174 u16 16) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z611,(R Z4592 u102 102),(R Z7732 u64 64),Z611⟩,⟨Z1411,(R Z5331 u87 87),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6765 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3375,(R (R Z7320 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R Z7424 u28 28),(R u65 Z62 65)⟩,⟨Z1002,(R Z4846 u124 124),Z1002,Z1002⟩,⟨(R u106 Z1772 106),(R Z5528 u87 87),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2666,(R (R Z6929 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R Z7536 u30 30),(R u65 Z233 65)⟩,⟨Z1135,(R Z4975 u87 87),Z1135,Z1135⟩,⟨Z2020,Z5769,Z2020,Z2020⟩,⟨Z2844,(R Z7030 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z395,Z4331,(R (R Z7651 u28 28) u64 64),Z395⟩,⟨Z1246,(R Z5234 u87 87),Z1246,Z1246⟩,⟨(R u43 Z2221 43),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u109 Z3143 109),Z7198,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4696,(R Z7756 u28 28),(R u109 Z659 109)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u61 61),Z5385,(R (R (R u29 Z1490 29) u30 30) u61 61),(R (R (R u29 Z1490 29) u30 30) u61 61)⟩,⟨(R u49 Z2495 49),(R Z6792 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,(R (R Z7337 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R Z7450 u28 28),(R u65 Z115 65)⟩,⟨Z1030,(R Z4879 u102 102),Z1030,Z1030⟩,⟨Z1858,(R (R Z5561 u87 87) u102 102),Z1858,Z1858⟩,⟨(R u113 Z2718 113),Z6957,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z285,Z4054,Z7573,Z285⟩,⟨Z1152,Z5020,Z1152,Z1152⟩,⟨Z2052,Z5798,Z2052,Z2052⟩,⟨Z2871,(R (R Z7065 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u106 Z489 106),(R Z4376 u87 87),(R Z7672 u64 64),(R u106 Z489 106)⟩,⟨(R u26 Z1315 26),Z5278,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2247 43),(R Z6456 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3241,(R Z7263 u30 30),Z3241,Z3241⟩⟩,⟨⟨Z764,Z4746,(R Z7776 u30 30),Z764⟩,⟨(R u29 Z1585 29),(R Z5419 u87 87),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2520 113),Z6824,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3519,(R (R (R Z7356 u16 16) u28 28) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z161,Z3817,Z7479,Z161⟩,⟨(R (R Z1089 u87 87) u93 93),Z4927,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1879,Z5668,Z1879,Z1879⟩,⟨Z2773,Z6977,Z2773,Z2773⟩⟩,⟨⟨Z341,Z4194,(R Z7597 u30 30),Z341⟩,⟨Z1168,(R Z5048 u124 124),Z1168,Z1168⟩,⟨Z2068,(R (R Z5836 u102 102) u124 124),Z2068,Z2068⟩,⟨Z2888,(R Z7138 u30 30),Z2888,Z2888⟩⟩,⟨⟨(R u107 Z556 107),(R Z4504 u124 124),(R Z7689 u28 28),(R u107 Z556 107)⟩,⟨Z1390,Z5306,Z1390,Z1390⟩,⟨(R u45 Z2310 45),Z6677,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7302 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4785 u87 87),Z7808,(R u26 Z894 26)⟩,⟨Z1625,Z5464,Z1625,Z1625⟩,⟨(R u113 Z2553 113),(R (R Z6855 u30 30) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3578,(R (R Z7373 u16 16) u80 80),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R (R Z7383 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z931 u90 90),Z4795,Z7815,(R Z931 u90 90)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5470 u124 124),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2558 113),Z6874,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z173,Z3826,(R Z7488 u64 64),Z173⟩,⟨Z1095,Z4933,Z1095,Z1095⟩,⟨Z1884,Z5676,Z1884,Z1884⟩,⟨(R (R Z2785 u102 102) u126 126),Z6987,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z350 u87 87),Z4216,(R Z7602 u30 30),(R Z350 u87 87)⟩,⟨Z1205,Z5193,Z1205,Z1205⟩,⟨Z2082,(R Z5851 u124 124),Z2082,Z2082⟩,⟨(R u113 Z2921 113),(R (R Z7144 u30 30) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4558 u102 102),(R (R Z7696 u28 28) u64 64),(R (R Z586 u16 16) u28 28)⟩,⟨Z1395,Z5315,Z1395,Z1395⟩,⟨(R u109 Z2326 109),(R (R Z6715 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3321,(R (R Z7307 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3653,(R Z7410 u64 64),Z35⟩,⟨(R Z985 u87 87),(R Z4819 u87 87),(R Z7845 u64 64),(R Z985 u87 87)⟩,⟨(R Z1676 u80 80),Z5493,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2639,(R (R Z6918 u16 16) u80 80),Z2639,Z2639⟩⟩,⟨⟨Z193,Z3873,(R (R Z7522 u28 28) u30 30),Z193⟩,⟨Z1124,Z4959,Z1124,Z1124⟩,⟨Z1959,(R Z5753 u102 102),Z1959,Z1959⟩,⟨Z2819,(R Z7006 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R Z377 u16 16),Z4274,Z7638,(R Z377 u16 16)⟩,⟨Z1224,Z5217,Z1224,Z1224⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u110 110),(R (R Z6172 u16 16) u80 80),(R (R u106 (R Z2202 u105 105) 106) u110 110),(R (R u106 (R Z2202 u105 105) 106) u110 110)⟩,⟨(R u107 Z3037 107),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4612 u124 124),(R (R Z7739 u28 28) u30 30),(R Z616 u80 80)⟩,⟨Z1456,(R Z5339 u87 87),Z1456,Z1456⟩,⟨(R Z2457 u16 16),(R (R Z6771 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3392,(R (R Z7325 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,Z7432,(R u65 Z67 65)⟩,⟨Z1018,Z4863,Z1018,Z1018⟩,⟨(R u107 Z1818 107),(R Z5544 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2678 u124 124),(R Z6936 u28 28),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z263,Z3990,(R Z7556 u64 64),Z263⟩,⟨Z1140,(R Z4994 u102 102),Z1140,Z1140⟩,⟨Z2032,(R Z5780 u124 124),Z2032,Z2032⟩,⟨Z2853,(R (R Z7053 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R Z403 u80 80),Z4342,(R Z7656 u30 30),(R Z403 u80 80)⟩,⟨(R Z1251 u87 87),Z5254,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2227 107),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R Z7228 u28 28),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R Z4710 u124 124),(R (R Z7762 u28 28) u64 64),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R u29 Z1574 29),(R Z5392 u102 102),(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u113 Z2509 113),(R Z6805 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,(R (R (R Z7342 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R Z7456 u30 30),(R u65 Z126 65)⟩,⟨Z1035,(R Z4886 u124 124),Z1035,Z1035⟩,⟨Z1864,(R Z5571 u87 87),Z1864,Z1864⟩,⟨Z2731,(R Z6962 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z308,Z4074,(R Z7579 u30 30),Z308⟩,⟨Z1157,(R Z5026 u124 124),Z1157,Z1157⟩,⟨Z2057,(R Z5811 u124 124),Z2057,Z2057⟩,⟨Z2877,(R Z7097 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4406 u87 87),Z7678,(R u106 (R u78 Z503 78) 106)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u30 30),(R Z5285 u102 102),(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨(R u43 Z2252 43),Z6516,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3258,(R Z7291 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z775 u80 80),(R Z4770 u87 87),(R Z7783 u30 30),(R Z775 u80 80)⟩,⟨Z1591,(R Z5426 u87 87),Z1591,Z1591⟩,⟨(R u49 Z2525 49),(R Z6841 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3531,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R (R Z7388 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z936,Z4801,Z7823,Z936⟩,⟨Z1655,Z5476,Z1655,Z1655⟩,⟨(R u49 Z2579 49),(R Z6882 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z177,Z3830,Z7497,Z177⟩,⟨Z1101,(R Z4938 u87 87),Z1101,Z1101⟩,⟨Z1888,(R Z5682 u102 102),Z1888,Z1888⟩,⟨Z2795,(R Z6994 u28 28),Z2795,Z2795⟩⟩,⟨⟨Z354,Z4234,(R Z7611 u64 64),Z354⟩,⟨Z1210,Z5199,Z1210,Z1210⟩,⟨Z2092,(R Z5870 u124 124),Z2092,Z2092⟩,⟨(R u113 Z2934 113),Z7160,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4574,(R (R Z7704 u30 30) u64 64),(R (R Z591 u16 16) u28 28)⟩,⟨Z1400,Z5320,Z1400,Z1400⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6732 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3337,(R (R (R Z7311 u16 16) u30 30) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3660,(R Z7414 u30 30),(R u1 Z39 1)⟩,⟨Z990,(R Z4825 u87 87),(R Z7850 u64 64),Z990⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5505,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2647,(R (R (R Z6922 u16 16) u28 28) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3878,(R Z7526 u28 28),(R u1 Z206 1)⟩,⟨Z1128,Z4965,Z1128,Z1128⟩,⟨Z1965,(R Z5758 u124 124),Z1965,Z1965⟩,⟨(R Z2836 u87 87),Z7020,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z382,Z4310,(R (R Z7643 u28 28) u30 30),Z382⟩,⟨Z1239,(R Z5223 u87 87),Z1239,Z1239⟩,⟨(R u43 Z2210 43),(R (R Z6240 u16 16) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3045 107),(R (R Z7185 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4634 u102 102),(R Z7749 u28 28),(R u45 Z633 45)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5373,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2478,(R (R Z6776 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3399,(R (R Z7330 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z7440,(R u65 Z71 65)⟩,⟨Z1022,(R Z4868 u102 102),Z1022,Z1022⟩,⟨Z1833,(R Z5550 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2682 49),Z6944,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z271 u14 14),Z4010,(R Z7563 u64 64),(R Z271 u14 14)⟩,⟨Z1144,Z5001,Z1144,Z1144⟩,⟨Z2044,(R Z5787 u124 124),Z2044,Z2044⟩,⟨(R Z2864 u64 64),(R (R Z7057 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4354,Z7662,(R u65 Z434 65)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z5269 u102 102),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u107 Z2235 107),Z6332,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3229,(R Z7239 u30 30),Z3229,Z3229⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z4735,(R (R Z7767 u28 28) u64 64),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨Z1578,Z5398,Z1578,Z1578⟩,⟨(R u113 Z2513 113),Z6815,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,(R (R Z7347 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3795,(R (R Z7460 u30 30) u64 64),Z139⟩,⟨Z1039,(R Z4898 u124 124),Z1039,Z1039⟩,⟨Z1870,(R (R Z5581 u87 87) u124 124),Z1870,Z1870⟩,⟨(R u62 Z2748 62),Z6967,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z321,(R Z4092 u102 102),(R Z7587 u64 64),Z321⟩,⟨Z1161,(R Z5032 u102 102),Z1161,Z1161⟩,⟨Z2061,(R Z5819 u102 102),Z2061,Z2061⟩,⟨Z2881,(R Z7109 u30 30),Z2881,Z2881⟩⟩,⟨⟨(R u43 Z531 43),(R Z4420 u87 87),Z7682,(R u43 Z531 43)⟩,⟨(R Z1381 u28 28),(R Z5291 u102 102),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2273 107),(R Z6552 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3263,(R (R Z7295 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4776 u102 102),(R Z7788 u30 30),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1608,Z5444,Z1608,Z1608⟩,⟨(R u49 Z2529 49),(R (R Z6847 u28 28) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3563,(R (R (R Z7365 u16 16) u30 30) u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R (R Z7393 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z959,Z4806,Z7834,Z959⟩,⟨Z1662,(R Z5481 u102 102),Z1662,Z1662⟩,⟨(R u113 Z2604 113),(R Z6891 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z185,Z3859,(R Z7502 u28 28),Z185⟩,⟨Z1108,Z4948,Z1108,Z1108⟩,⟨(R u109 Z1930 109),Z5688,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2808,(R Z6998 u28 28),Z2808,Z2808⟩⟩,⟨⟨Z360,(R Z4242 u124 124),Z7624,Z360⟩,⟨Z1214,(R Z5205 u124 124),Z1214,Z1214⟩,⟨(R Z2096 u102 102),(R Z5992 u28 28),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u62 (R u26 Z2959 26) 62),Z7170,(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨Z605,Z4585,Z7725,Z605⟩,⟨Z1408,Z5326,Z1408,Z1408⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6755 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3359,(R (R Z7317 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,Z7421,(R u1 Z43 1)⟩,⟨Z996,Z4842,Z996,Z996⟩,⟨(R Z1755 u42 42),(R (R Z5524 u87 87) u102 102),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2660,(R (R Z6926 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z227 65),Z3882,(R Z7532 u30 30),(R u65 Z227 65)⟩,⟨Z1132,(R (R Z4971 u87 87) u102 102),Z1132,Z1132⟩,⟨Z2006,(R Z5764 u102 102),Z2006,Z2006⟩,⟨Z2840,Z7024,Z2840,Z2840⟩⟩,⟨⟨Z389,Z4324,(R Z7648 u28 28),Z389⟩,⟨Z1243,(R Z5230 u87 87),Z1243,Z1243⟩,⟨(R u43 Z2216 43),(R (R (R Z6255 u16 16) u28 28) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7190,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4656,(R (R Z7753 u28 28) u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u29 Z1483 29),(R Z5379 u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6783 u28 28),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3436,(R (R (R Z7334 u16 16) u30 30) u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R Z7447 u28 28),(R u1 Z91 1)⟩,⟨Z1027,Z4875,Z1027,Z1027⟩,⟨Z1853,(R (R Z5556 u87 87) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2712 113),(R Z6950 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z276,Z4034,(R Z7568 u28 28),Z276⟩,⟨Z1149,Z5016,Z1149,Z1149⟩,⟨Z2049,(R (R Z5793 u102 102) u124 124),Z2049,Z2049⟩,⟨Z2868,(R (R Z7062 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z455 u105 105),Z4366,(R Z7666 u64 64),(R Z455 u105 105)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5274 u124 124),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2240 107),(R Z6399 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3236 u64 64),(R Z7253 u28 28),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4741,(R Z7772 u30 30),(R Z748 u16 16)⟩,⟨Z1582,(R Z5412 u124 124),Z1582,Z1582⟩,⟨(R u113 Z2517 113),Z6821,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3501,(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z158,Z3811,Z7474,Z158⟩,⟨(R u29 Z1044 29),Z4922,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1876,(R Z5664 u102 102),Z1876,Z1876⟩,⟨(R u62 Z2754 62),(R Z6972 u28 28),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z331,(R Z4112 u124 124),(R Z7593 u28 28),Z331⟩,⟨Z1165,(R Z5039 u124 124),Z1165,Z1165⟩,⟨Z2065,(R Z5831 u102 102),Z2065,Z2065⟩,⟨Z2885,(R Z7132 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z548 107),Z4496,(R Z7686 u64 64),(R u107 Z548 107)⟩,⟨Z1387,Z5297,Z1387,Z1387⟩,⟨(R u45 Z2299 45),(R Z6625 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3310,(R (R Z7299 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4781 u124 124),(R (R Z7795 u30 30) u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1621 u93 93),Z5449,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2550 113),(R Z6851 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3635,Z7399,(R u65 Z30 65)⟩,⟨Z972,Z4812,(R Z7839 u64 64),Z972⟩,⟨(R Z1672 u80 80),(R Z5487 u102 102),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2616 113),Z6905,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z189,Z3863,(R Z7511 u64 64),Z189⟩,⟨(R Z1119 u30 30),Z4954,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1949,Z5701,Z1949,Z1949⟩,⟨Z2812,(R Z7002 u30 30),Z2812,Z2812⟩⟩,⟨⟨Z369,Z4254,(R Z7629 u64 64),Z369⟩,⟨Z1218,Z5212,Z1218,Z1218⟩,⟨(R Z2101 u102 102),Z6044,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u43 Z3005 43),(R (R Z7175 u16 16) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z612 u80 80),Z4602,(R (R Z7733 u28 28) u30 30),(R Z612 u80 80)⟩,⟨Z1412,(R (R Z5332 u87 87) u102 102),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6766 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3378,(R (R Z7321 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R Z7425 u30 30),(R u65 Z63 65)⟩,⟨Z1005,Z4848,Z1005,Z1005⟩,⟨(R Z1780 u102 102),(R (R Z5529 u87 87) u124 124),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2667,(R (R Z6930 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R (R Z7538 u30 30) u64 64),(R u65 Z237 65)⟩,⟨Z1136,(R (R Z4976 u87 87) u124 124),Z1136,Z1136⟩,⟨Z2021,Z5770,Z2021,Z2021⟩,⟨Z2846,Z7032,Z2846,Z2846⟩⟩,⟨⟨Z398,Z4332,(R Z7652 u30 30),Z398⟩,⟨Z1247,Z5248,Z1247,Z1247⟩,⟨(R u43 Z2222 43),(R (R Z6264 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3145 109),(R Z7201 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4698 u124 124),(R (R Z7758 u28 28) u64 64),(R u78 Z702 78)⟩,⟨(R u78 Z1559 78),Z5386,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2505 49),Z6794,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,(R (R Z7338 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R Z7451 u28 28),(R u65 Z116 65)⟩,⟨Z1031,(R (R Z4880 u102 102) u124 124),Z1031,Z1031⟩,⟨Z1859,(R (R Z5562 u87 87) u102 102),Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z6958 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z287 78),Z4056,Z7574,(R u78 Z287 78)⟩,⟨Z1153,(R Z5021 u102 102),Z1153,Z1153⟩,⟨Z2053,(R Z5799 u124 124),Z2053,Z2053⟩,⟨Z2873,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4384 u87 87),Z7673,(R u106 (R u78 Z492 78) 106)⟩,⟨(R u26 Z1316 26),Z5280,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2248 43),Z6464,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3242,(R (R Z7264 u30 30) u64 64),Z3242,Z3242⟩⟩,⟨⟨Z767,(R Z4748 u124 124),(R Z7777 u30 30),Z767⟩,⟨(R u29 Z1586 29),(R Z5421 u87 87),(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u113 Z2521 113),Z6826,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3521,(R (R (R Z7357 u16 16) u28 28) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z162,Z3818,(R Z7482 u64 64),Z162⟩,⟨(R (R Z1090 u87 87) u93 93),Z4928,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1880,(R Z5669 u124 124),Z1880,Z1880⟩,⟨(R (R Z2781 u102 102) u126 126),Z6978,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z344,Z4196,(R Z7598 u30 30),Z344⟩,⟨Z1201,Z5050,Z1201,Z1201⟩,⟨Z2069,Z5843,Z2069,Z2069⟩,⟨Z2889,(R Z7139 u30 30),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z557 107),Z4510,(R Z7690 u28 28),(R u107 Z557 107)⟩,⟨Z1391,(R Z5307 u124 124),Z1391,Z1391⟩,⟨(R (R u45 Z2312 45) u61 61),Z6684,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3314 u126 126),(R (R Z7303 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z906,Z4789,Z7809,Z906⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5465 u102 102),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2554 113),Z6860,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3579,(R (R Z7375 u16 16) u80 80),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36399 ok36399)
