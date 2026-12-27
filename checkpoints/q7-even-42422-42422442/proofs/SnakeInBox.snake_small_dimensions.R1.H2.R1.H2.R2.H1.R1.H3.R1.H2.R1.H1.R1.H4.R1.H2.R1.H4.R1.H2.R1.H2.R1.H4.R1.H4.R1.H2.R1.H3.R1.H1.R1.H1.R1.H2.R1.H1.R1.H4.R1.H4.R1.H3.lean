import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s19697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372080975723843518480) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 720652915320127496) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 123709085524113) (lf 17114816755)) (node (node (lf 84122371432581) (lf 105565598990364) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686289) (lf 9002812825677532119052) (lf 11879686289) (lf 11879686289)) (lf 614427) (lf 3326247)) (node (node (lf 44533509398543) (lf 12886425658) (lf 44533509398543) (lf 44533509398543)) (node (lf 140200551866551) (lf 1044931881311469616) (lf 140200551866551) (lf 140200551866551)) (lf 7315726437) (lf 3506557)) (node (node (lf 2080612379) (lf 950352989259120652) (lf 2080612379) (lf 2080612379)) (node (lf 8634004080183119200394) (lf 9003056057440805912656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906480301) (lf 105565599850554))) (node (node (node (lf 7158066364012550996100) (lf 1491096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520700901422022666) (lf 1098966279136378888) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 134704738771093) (lf 2072813)) (node (node (lf 11476770955) (lf 11275583518) (lf 11476770955) (lf 11476770955)) (node (lf 958515) (lf 801728704534691860) (lf 958515) (lf 958515)) (lf 1810525) (lf 3408201)) (node (node (lf 97317584773261) (lf 139653010145376) (lf 97317584773261) (lf 97317584773261)) (node (lf 46734412161093) (lf 6494019616045590200356) (lf 46734412161093) (lf 46734412161093)) (lf 16443547845) (lf 1008913528579162128)) (node (node (lf 10551960965571011592206) (lf 116009483894820) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 130306960629957) (lf 16040927441) (lf 1135019269370642508))) (node (node (node (lf 11074117765) (lf 116561118691412) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 6051198665889813790732) (lf 24741897609229) (lf 24741897609229)) (lf 1777875) (lf 2072801)) (node (node (lf 112709673787531) (lf 8265042151815214858270) (lf 112709673787531) (lf 112709673787531)) (node (lf 1107989974220062870) (lf 8707655917696434176020) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1135030266232471756) (lf 3391835)) (node (node (lf 1220629) (lf 1144052856032051324) (lf 1220629) (lf 1220629)) (node (lf 13893181639) (lf 9002812838871671652388) (lf 13893181639) (lf 13893181639)) (lf 15638257833) (lf 12886237212)) (node (node (lf 106113677861009) (lf 1004396186398179364) (lf 106113677861009) (lf 106113677861009)) (lf 100949364644899552838074382) (lf 16846315699) (lf 1008885487810871312))) (node (node (node (lf 11208351879) (lf 12886278172) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 1098966279404814348) (lf 97318390243469) (lf 97318390243469)) (lf 6510288981) (lf 3522833)) (node (node (lf 113809185431691) (lf 116561118822484) (lf 113809185431691) (lf 113809185431691)) (node (lf 16980123835) (lf 1071946882005975076) (lf 16980123835) (lf 16980123835)) (lf 106994141370981130044981282) (lf 3244397)) (node (node (lf 10671546503) (lf 954876383585796174) (lf 10671546503) (lf 10671546503)) (node (lf 128107668906181) (lf 8560090987698906873904) (lf 128107668906181) (lf 128107668906181)) (lf 16846250155) (lf 1597622)) (node (node (lf 10773348923200854310916) (lf 1044951123436044330) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 53331750395977) (lf 17114783987) (lf 105565331259408)))) (node (node (node (node (lf 1204357) (lf 139648178307100) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 6493893499862860808200) (lf 97318121824393) (lf 97318121824393)) (lf 696403) (lf 16846250171)) (node (node (lf 110511187370117) (lf 116561118134300) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953460881) (lf 747685508603494414) (lf 12953460881) (lf 12953460881)) (lf 1810643) (lf 3309867)) (node (node (lf 44533509398537) (lf 13825998926) (lf 44533509398537) (lf 44533509398537)) (node (lf 1144019871287689398) (lf 936846589766008882) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 7315693637) (lf 3408255)) (node (node (lf 10671579275) (lf 1062965519932293132) (lf 10671579275) (lf 10671579275)) (lf 59928820162573) (lf 1648386740300103782) (lf 1008913531397734458))) (node (node (node (lf 2483101701) (lf 13825671246) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 7674638242969750470664) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 9003002018649834406084) (lf 2089087)) (node (node (lf 13624270987) (lf 1008898686111711262) (lf 13624270987) (lf 13624270987)) (node (lf 303125) (lf 1098966279941685268) (lf 303125) (lf 303125)) (lf 6510321693) (lf 3490125)) (node (node (lf 6493974569610265067656) (lf 1008908583326974010) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 97926681115943859833552900) (lf 6567833613938326896676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449944167) (lf 1335448)) (node (node (lf 105014166282383) (lf 122606956314666) (lf 105014166282383) (lf 105014166282383)) (lf 8707854109071898132676) (lf 1941737) (lf 1135030264486920288))) (node (node (node (lf 13221798021) (lf 1144026465739718732) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 7674512144379207122956) (lf 59926672416805) (lf 59926672416805)) (lf 1777815) (lf 3187075)) (node (node (lf 112711552868493) (lf 1573032) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819325107) (lf 9002812830075578630164) (lf 12819325107) (lf 12819325107)) (lf 778271) (lf 3408225)) (node (node (lf 83572884127876) (lf 1144019870951653434) (lf 83572884127876) (lf 83572884127876)) (node (lf 8486430125394151096454) (lf 9003074047650059616292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1049465172316979368) (lf 116561319460892)) (node (node (lf 1008911880453079192) (lf 1004400584444756004) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 8781650092566125297862) (lf 1024117) (lf 6862900443329807499280))) (node (node (node (lf 1122313) (lf 138549740404764) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 8707601870102859120652) (lf 15906218149) (lf 15906218149)) (lf 794713) (lf 3490077)) (node (node (lf 711647915559436422) (lf 1135030262674980960) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16913006778) (lf 1062940782262845478) (lf 16913006778) (lf 16913006778)) (lf 1876163) (lf 3211631)) (node (node (lf 88520954929289) (lf 1144030866470584404) (lf 88520954929289) (lf 88520954929289)) (node (lf 8560226109437932765320) (lf 9003074054247129382960) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68726792233005) (lf 13423370312)) (node (node (lf 1026915284316102818) (lf 950367285460631602) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 12396576851988690042896) (lf 16577781943) (lf 9371783738148436525072)))) (node (node (node (node (lf 1204359) (lf 1144001176972279838) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 9002677715489687502856) (lf 128104447385737) (lf 128104447385737)) (lf 1728659) (lf 1711436586065756252)) (node (node (lf 110512261243017) (lf 1135017065582231580) (lf 110512261243017) (lf 110512261243017)) (node (lf 133602945163411) (lf 1098966279539032078) (lf 133602945163411) (lf 133602945163411)) (lf 1827019) (lf 3326257)) (node (node (lf 97316511015053) (lf 17047224446) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460897) (lf 936856485370658884) (lf 12953460897) (lf 12953460897)) (lf 6778560549) (lf 107212047613968)) (node (node (lf 837756402512576650) (lf 950349691261059092) (lf 837756402512576650) (lf 837756402512576650)) (lf 100344827939109294114947084) (lf 17114718439) (lf 112163273834572))) (node (node (node (lf 4630618117) (lf 109963377836104) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578930204834) (lf 8560226073697495678984) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9003002017000365523092) (lf 17114783935)) (node (node (lf 1155085) (lf 138549069316126) (lf 1155085) (lf 1155085)) (node (lf 105015642841255) (lf 7674584206371291693076) (lf 105015642841255) (lf 105015642841255)) (lf 8389369933) (lf 3244369)) (node (node (lf 7674638256168252850312) (lf 112163072426060) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 117111478853765) (lf 8707655926492527198244) (lf 117111478853765) (lf 117111478853765)) (lf 15638257863) (lf 13087801496)) (node (node (lf 8191210140627843072142) (lf 107762877620292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8707854107422429315212) (lf 1908913) (lf 10201726992))) (node (node (node (lf 1543577607) (lf 1144052854018785404) (lf 1543577607) (lf 1543577607)) (node (lf 11879686315) (lf 747685508469276684) (lf 11879686315) (lf 11879686315)) (lf 1827015) (lf 3178761)) (node (node (lf 7527046280383705464964) (lf 12886393000) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824091) (lf 747687708834709540) (lf 12550824091) (lf 12550824091)) (lf 1826975) (lf 3539297)) (node (node (lf 116558434312324) (lf 9298167921729048674362) (lf 116558434312324) (lf 116558434312324)) (node (lf 57729259970569) (lf 8707655929791062081578) (lf 57729259970569) (lf 57729259970569)) (lf 7449960491) (lf 13087522846)) (node (node (lf 319523) (lf 1062972118612672548) (lf 319523) (lf 319523)) (lf 8781650092016033906830) (lf 139104664461525) (lf 918826692624613392))) (node (node (node (lf 1188989885118226438) (lf 12482723868) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1450033) (lf 8707628891700623392780) (lf 1450033) (lf 1450033)) (lf 14564368537) (lf 3490079)) (node (node (lf 927828394321764486) (lf 123156845821996) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1564735) (lf 882798996190953514) (lf 1564735) (lf 1564735)) (lf 1892547) (lf 3424633)) (node (node (lf 119307817394313) (lf 950340894362599432) (lf 119307817394313) (lf 119307817394313)) (node (lf 1663051) (lf 8560226096787239862322) (lf 1663051) (lf 1663051)) (lf 110016824868412175078228012) (lf 15033983072)) (node (node (lf 161635054706722) (lf 1099000917376532542) (lf 161635054706722) (lf 161635054706722)) (lf 14027448465) (lf 2056315) (lf 1008911879311720464)))) (node (node (node (node (lf 1335435) (lf 116559508078676) (lf 1335435) (lf 1335435)) (node (lf 8560081976655523119240) (lf 792721504474628104) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 102762974726248130400632900) (lf 16980599029)) (node (node (lf 2885787659) (lf 1144026463994478620) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 7674728318260832927758) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1728667) (lf 3178821)) (node (node (lf 114909770817679) (lf 123159530176596) (lf 114909770817679) (lf 114909770817679)) (node (lf 1614019) (lf 1098992669026058320) (lf 1614019) (lf 1614019)) (lf 15638241445) (lf 878304191582781456)) (node (node (lf 1279072873654468620) (lf 950367283447365652) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 130305886871693) (lf 1958125) (lf 918844288233209928))) (node (node (node (lf 10000343173) (lf 139650191786110) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 720654015100207116) (lf 1417261) (lf 1417261)) (lf 974919) (lf 17114833089)) (node (node (lf 42334217805837) (lf 8264979101420431556638) (lf 42334217805837) (lf 42334217805837)) (node (lf 855784546461073558) (lf 6567806583544469602324) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101305037) (lf 3490133)) (node (node (lf 12013707411) (lf 139650863120510) (lf 12013707411) (lf 12013707411)) (node (lf 8412670170696942895236) (lf 7674647265562168016932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 139648916717694)) (node (node (lf 123705863954585) (lf 134151156957267) (lf 123705863954585) (lf 123705863954585)) (lf 100949364644900102929465414) (lf 16577896691) (lf 9663905808))) (node (node (node (lf 9597689991) (lf 1134993975837704220) (lf 9597689991) (lf 9597689991)) (node (lf 11611234445) (lf 882793497290637324) (lf 11611234445) (lf 11611234445)) (lf 1630359) (lf 3178765)) (node (node (lf 1171471) (lf 1008908582387449914) (lf 1171471) (lf 1171471)) (node (lf 102816351084699) (lf 882795697656070180) (lf 102816351084699) (lf 102816351084699)) (lf 1585320401457348688) (lf 3309929)) (node (node (lf 10268893319) (lf 1008916280579457096) (lf 10268893319) (lf 10268893319)) (node (lf 128106595147973) (lf 9002812842170206535722) (lf 128106595147973) (lf 128106595147973)) (lf 15906726059) (lf 1008913529518686238)) (node (node (lf 1368227) (lf 950352991003951142) (lf 1368227) (lf 1368227)) (lf 44535523155985) (lf 1135041812513980628) (lf 12886081552))) (node (node (node (lf 110510650499207) (lf 13825064988) (lf 110510650499207) (lf 110510650499207)) (node (lf 167129056116752) (lf 8707655913298387664908) (lf 167129056116752) (lf 167129056116752)) (lf 761931) (lf 3326245)) (node (node (lf 26939175854093) (lf 1573046) (lf 26939175854093) (lf 26939175854093)) (node (lf 106115691372703) (lf 1098971778305130538) (lf 106115691372703) (lf 106115691372703)) (lf 1990851) (lf 3375485)) (node (node (lf 972861642219094152) (lf 116009215295500) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13758980235) (lf 9003056040948131495986) (lf 13758980235) (lf 13758980235)) (lf 15906676941) (lf 12886392995)) (node (node (lf 127005875314855) (lf 1062965524495695952) (lf 127005875314855) (lf 127005875314855)) (lf 15101206733) (lf 17114833147) (lf 9298059812248247402512))))) (node (node (node (node (node (lf 90117) (lf 1245212) (lf 90117) (lf 90117)) (node (lf 97318121824421) (lf 6493884492663606050824) (lf 97318121824421) (lf 97318121824421)) (lf 14027399313) (lf 17114816747)) (node (node (lf 92918464454789) (lf 109964048269340) (lf 92918464454789) (lf 92918464454789)) (node (lf 106114751733905) (lf 9003056020057410568204) (lf 106114751733905) (lf 106114751733905)) (lf 1007643) (lf 3162411)) (node (node (lf 26939175837705) (lf 138550948364346) (lf 26939175837705) (lf 26939175837705)) (node (lf 140200551866527) (lf 1062946279820984368) (lf 140200551866527) (lf 140200551866527)) (lf 7047258181) (lf 3539325)) (node (node (lf 3959660571) (lf 950357387305697292) (lf 3959660571) (lf 3959660571)) (node (lf 1679437) (lf 9003083079038570184784) (lf 1679437) (lf 1679437)) (lf 9298226494919463764140) (lf 900827140340645946))) (node (node (node (lf 1089541) (lf 12483493946) (lf 1089541) (lf 1089541)) (node (lf 10994736881380184383522) (lf 6567779555349635563528) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 121510330671253) (lf 2072797)) (node (node (lf 13624254603) (lf 100066833711134) (lf 13624254603) (lf 13624254603)) (node (lf 3422855189) (lf 1044923084413141012) (lf 3422855189) (lf 3422855189)) (lf 6510321749) (lf 3424585)) (node (node (lf 114909770817677) (lf 139654889193596) (lf 114909770817677) (lf 114909770817677)) (node (lf 97926681115943860034904130) (lf 6567806592340562624548) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16443547813) (lf 1135014318145765392)) (node (node (lf 10551960982613777399830) (lf 90170691674148) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 121509793800333) (lf 16040927409) (lf 1008922877850550356))) (node (node (node (lf 13221601413) (lf 123158188458080) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 6272559594774731063308) (lf 59926403964965) (lf 59926403964965)) (lf 1827033) (lf 2072769)) (node (node (lf 112711552835723) (lf 8265060166213724373022) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653868811560468630) (lf 9002803822876323872788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 794719) (lf 3539291)) (node (node (lf 5704491029) (lf 900825491073204282) (lf 5704491029) (lf 5704491029)) (node (lf 13490512007) (lf 7674701308757696561188) (lf 13490512007) (lf 13490512007)) (lf 15638241481) (lf 13087801372)) (node (node (lf 123705863905425) (lf 950356289404665892) (lf 123705863905425) (lf 123705863905425)) (lf 114912858300559) (lf 9224480056519836713138) (lf 1134986279256293392))) (node (node (node (lf 13355835527) (lf 109962437656604) (lf 13355835527) (lf 13355835527)) (node (lf 11879686285) (lf 6272631652368769122316) (lf 11879686285) (lf 11879686285)) (lf 5973385289) (lf 3375389)) (node (node (lf 87420906365063) (lf 123158188589152) (lf 87420906365063) (lf 87420906365063)) (node (lf 16980074669) (lf 1098968479770247204) (lf 16980074669) (lf 16980074669)) (lf 1892581) (lf 3309933)) (node (node (lf 12282224791) (lf 1008919579114340430) (lf 12282224791) (lf 12282224791)) (node (lf 128106595131529) (lf 8707664940288851722288) (lf 128106595131529) (lf 128106595131529)) (lf 15772246187) (lf 13087752250)) (node (node (lf 95119098552453) (lf 1062965521945559082) (lf 95119098552453) (lf 95119098552453)) (lf 44535388905489) (lf 16577880247) (lf 1008906381753581584)))) (node (node (node (node (lf 1335429) (lf 10604445726) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 6272559592575707807752) (lf 128104984289447) (lf 128104984289447)) (lf 1745107) (lf 9372081034555501134010)) (node (node (lf 92919001391241) (lf 123158187999260) (lf 92919001391241) (lf 92919001391241)) (node (lf 864788446778294416) (lf 765699907113009166) (lf 864788446778294416) (lf 864788446778294416)) (lf 1810635) (lf 3326251)) (node (node (lf 10035389090457605750796) (lf 14228652116) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9371810785588751548574) (lf 1044932980823097394) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7315693605) (lf 3441023)) (node (node (lf 12550660251) (lf 1098994316951322636) (lf 12550660251) (lf 12550660251)) (lf 51132458639373) (lf 1648378493627318350) (lf 1135014320964337722))) (node (node (node (lf 4630585349) (lf 15033630816) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 7674647250169005228040) (lf 129205167038635) (lf 129205167038635)) (lf 8117540287063797563540) (lf 14093884496544902529118)) (node (node (lf 11476885643) (lf 102265185058846) (lf 11476885643) (lf 11476885643)) (node (lf 958501) (lf 6272631656766815633428) (lf 958501) (lf 958501)) (lf 6241820749) (lf 3359055)) (node (node (lf 7674566190327676371080) (lf 1135009372893577274) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 117111747322053) (lf 7231916400593078714404) (lf 117111747322053) (lf 117111747322053)) (lf 7047274535) (lf 1597592)) (node (node (lf 8191075032088930599054) (lf 116010289201200) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8117504253868195217548) (lf 1941713) (lf 1144037463741677664))) (node (node (node (lf 7231862348606289805445) (lf 1144027565251346510) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 8707529812508821061644) (lf 59926672416781) (lf 59926672416781)) (lf 1728711) (lf 3252619)) (node (node (lf 112711552835717) (lf 15033761888) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819325099) (lf 9002893894868871446548) (lf 12819325099) (lf 12819325099)) (lf 1843423) (lf 3440993)) (node (node (lf 116558434312338) (lf 8265060181606887161914) (lf 116558434312338) (lf 116558434312338)) (node (lf 1646665) (lf 9003083054849314373668) (lf 1646665) (lf 1646665)) (lf 1925227) (lf 123158389325852)) (node (node (lf 1008911880453079184) (lf 1004407181514620964) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 8191291231262545068174) (lf 958549) (lf 864777999537651728))) (node (node (node (lf 1188959098322862084) (lf 139649252048924) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130303739076749) (lf 9002749775282748817420) (lf 130303739076749) (lf 130303739076749)) (lf 729161) (lf 3522845)) (node (node (lf 7600770206283894702214) (lf 12215222316) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 138551351525548) (lf 1098969579281874982) (lf 138551351525548) (lf 138551351525548)) (lf 1876131) (lf 3482023)) (node (node (lf 88520954912905) (lf 9298086866831360507980) (lf 88520954912905) (lf 88520954912905)) (node (lf 8560262138234951729288) (lf 7674701316454277955634) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13429788191944845590572) (lf 13691805772)) (node (node (lf 8412490009117514285188) (lf 1062965522482430002) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14027448525) (lf 1144050111280365750) (lf 900825488254631952)))) (node (node (node (node (lf 1335431) (lf 12215189656) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 738678308946083848) (lf 128104984289417) (lf 128104984289417)) (lf 1744981) (lf 1711436586065690716)) (node (node (lf 6198790635083801870468) (lf 1144024264971190300) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 133603213598867) (lf 6567779558648170446862) (lf 133603213598867) (lf 133603213598867)) (lf 1826971) (lf 3391803)) (node (node (lf 88520417992841) (lf 112163608428616) (lf 88520417992841) (lf 88520417992841)) (node (lf 1581233) (lf 1044942876427747396) (lf 1581233) (lf 1581233)) (lf 15906709733) (lf 878288798419763216)) (node (node (lf 1279038238836817932) (lf 1004392886789505044) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 114912724082829) (lf 16040911055) (lf 113262583898190))) (node (node (node (lf 4630683653) (lf 112162401091660) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 8707800026287440527368) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 729159) (lf 17114718399)) (node (node (lf 24740957921293) (lf 837769596852715550) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802505322675) (lf 8707601874500905631764) (lf 135802505322675) (lf 135802505322675)) (lf 6241755165) (lf 3391829)) (node (node (lf 7674638256168252833928) (lf 113262584053838) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 125908377247941) (lf 8781442902787499622436) (lf 125908377247941) (lf 125908377247941)) (lf 15638257831) (lf 112163273506892)) (node (node (lf 8191210140077751713934) (lf 116011631378500) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8707854109071898083468) (lf 15638077617) (lf 100065759854608))) (node (node (node (lf 2617319431) (lf 10603446300) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292621) (lf 765699906978791436) (lf 97318390292621) (lf 97318390292621)) (lf 2023647) (lf 3227913)) (node (node (lf 918828891648401546) (lf 123157517500512) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16845856947) (lf 765702107344224292) (lf 16845856947) (lf 16845856947)) (lf 1843297) (lf 3162467)) (node (node (lf 1237015) (lf 918844288031883336) (lf 1237015) (lf 1237015)) (node (lf 57729796874249) (lf 9002803834970951778346) (lf 57729796874249) (lf 57729796874249)) (lf 16040960235) (lf 900827138461597726)) (node (node (lf 352291) (lf 1071979317867429924) (lf 352291) (lf 352291)) (lf 1712209) (lf 1135041812513980628) (lf 1144006673993547792))) (node (node (node (lf 1188989885118226436) (lf 1572892) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 167129056116752) (lf 9002776796880513089548) (lf 167129056116752) (lf 167129056116752)) (lf 15101272265) (lf 3178789)) (node (node (lf 927828394254614662) (lf 138550008840236) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 69823216705567) (lf 936842191719497770) (lf 69823216705567) (lf 69823216705567)) (lf 1990891) (lf 3449251)) (node (node (lf 720660063086346376) (lf 950352988990685192) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5302231115) (lf 8781587025672157134898) (lf 5302231115) (lf 5302231115)) (lf 13429788191944442740780) (lf 16912769148)) (node (node (lf 1324114368157466630) (lf 950373883738456132) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 123709085556937) (lf 8523849851) (lf 1135012668878323728)))) (node (node (node (node (lf 1597579) (lf 138549740634236) (lf 1597579) (lf 1597579)) (node (lf 1044928033423917192) (lf 936836692550746120) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 102762089264516544363790356) (lf 16980599021)) (node (node (lf 2885804043) (lf 1144027563506122780) (lf 2885804043) (lf 2885804043)) (node (lf 1089973376418857106) (lf 738678309751390228) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 2056395) (lf 3195205)) (node (node (lf 88520417976457) (lf 138552693194836) (lf 88520417976457) (lf 88520417976457)) (node (lf 1630403) (lf 1062977066146562152) (lf 1630403) (lf 1630403)) (lf 16443613413) (lf 105564056190992)) (node (node (lf 10478164980977407000588) (lf 1044951121959649300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 114912724033677) (lf 16040960209) (lf 927851487487967304))) (node (node (node (lf 11074084997) (lf 105565599760442) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 6493893502061884063756) (lf 26941055131685) (lf 26941055131685)) (lf 581655) (lf 2089185)) (node (node (lf 81000834017446539126980612) (lf 954868684722700318) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107989974220161190) (lf 8707628896098669903892) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 14832804045) (lf 3539285)) (node (node (lf 12013723795) (lf 918844287360794696) (lf 12013723795) (lf 12013723795)) (node (lf 8412670172895966150788) (lf 8560090981101837107236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908841) (lf 107212987154460)) (node (node (lf 106113677910161) (lf 134154579869812) (lf 106113677910161) (lf 106113677910161)) (lf 100948774286038799349235726) (lf 16846332147) (lf 100065222033424))) (node (node (node (lf 10134560903) (lf 1144001175226662940) (lf 10134560903) (lf 10134560903)) (node (lf 15906218155) (lf 936836692819181580) (lf 15906218155) (lf 15906218155)) (lf 2023575) (lf 3293453)) (node (node (lf 43432789811215) (lf 109964049055816) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001260109995) (lf 936838893184614436) (lf 138001260109995) (lf 138001260109995)) (lf 1585320401457315920) (lf 3342697)) (node (node (lf 12282175639) (lf 954875284074168396) (lf 12282175639) (lf 12282175639)) (node (lf 128106595147913) (lf 8707908131370195288106) (lf 128106595147913) (lf 128106595147913)) (lf 16846282987) (lf 1135014319085289502)) (node (node (lf 1400995) (lf 950356289807319082) (lf 1400995) (lf 1400995)) (lf 53331750412361) (lf 138554908639444) (lf 116557896908816))) (node (node (node (lf 92919001325703) (lf 15033171996) (lf 92919001325703) (lf 92919001325703)) (node (lf 167129056116752) (lf 9002803818478277361676) (lf 167129056116752) (lf 167129056116752)) (lf 1007709) (lf 3162407)) (node (node (lf 44531361898509) (lf 15033876576) (lf 44531361898509) (lf 44531361898509)) (node (lf 140200686117047) (lf 801737501433020464) (lf 140200686117047) (lf 140200686117047)) (lf 1990819) (lf 3391869)) (node (node (lf 972865490711134344) (lf 122606285062156) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15772278987) (lf 9003074055346641010738) (lf 15772278987) (lf 15772278987)) (lf 15906676909) (lf 109963377926216)) (node (node (lf 127005875298439) (lf 1099008065611399276) (lf 127005875298439) (lf 127005875298439)) (lf 123709085556881) (lf 16980599027) (lf 8265060158517142978576))))) (node (node (node (node (node (lf 1106053) (lf 12886147100) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 7674476113383164837896) (lf 92919941079177) (lf 92919941079177)) (lf 15101206673) (lf 17114816699)) (node (node (lf 110510650499205) (lf 112163071557660) (lf 110510650499205) (lf 110510650499205)) (node (lf 12953460905) (lf 9003074034455920082956) (lf 12953460905) (lf 12953460905)) (lf 104576584825608356753915930) (lf 3195179)) (node (node (lf 44531361882121) (lf 13423345736) (lf 44531361882121) (lf 44531361882121)) (node (lf 140200551833759) (lf 1071953479075741744) (lf 140200551833759) (lf 140200551833759)) (lf 7047258149) (lf 3359103)) (node (node (lf 3959676955) (lf 950367282910494732) (lf 3959676955) (lf 3959676955)) (node (lf 59928820162629) (lf 9003083092232709718120) (lf 59928820162629) (lf 59928820162629)) (lf 1957999) (lf 918841538850160698))) (node (node (node (lf 872488965) (lf 1573016) (lf 872488965) (lf 872488965)) (node (lf 10994736873683535806474) (lf 7674593206973476683784) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 134705007206549) (lf 16980549869)) (node (node (lf 10403045515) (lf 837761900271321118) (lf 10403045515) (lf 10403045515)) (node (lf 7852154917) (lf 1062937482922655764) (lf 7852154917) (lf 7852154917)) (lf 6510321741) (lf 3391821)) (node (node (lf 114910844559501) (lf 105565600006202) (lf 114910844559501) (lf 114910844559501)) (node (lf 97926681079912863791333380) (lf 8707628904894762926116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369543845) (lf 1144021517400522768)) (node (node (lf 88521357615247) (lf 122606553661476) (lf 88521357615247) (lf 88521357615247)) (lf 130305886822541) (lf 1958097) (lf 1135023667417153620))) (node (node (node (lf 11074183301) (lf 139650862874750) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 6493920523659648335884) (lf 59926403964941) (lf 59926403964941)) (lf 1777863) (lf 1843393)) (node (node (lf 95117487743109) (lf 9298167906335885885470) (lf 95117487743109) (lf 95117487743109)) (node (lf 1531963) (lf 7674647256766074994708) (lf 1531963) (lf 1531963)) (lf 778319) (lf 3318163)) (node (node (lf 117108257235091) (lf 918839889582719034) (lf 117108257235091) (lf 117108257235091)) (node (lf 15503843527) (lf 9002866882067200196644) (lf 15503843527) (lf 15503843527)) (lf 15638241449) (lf 109964249595932)) (node (node (lf 123708011454617) (lf 1004399484933111844) (lf 123708011454617) (lf 123708011454617)) (lf 131405666967695) (lf 2007157) (lf 1143993478645252112))) (node (node (node (lf 11208417415) (lf 112161460944924) (lf 11208417415) (lf 11208417415)) (node (lf 15906250925) (lf 6493992581253686394892) (lf 15906250925) (lf 15906250925)) (lf 729173) (lf 3391773)) (node (node (lf 113809185431687) (lf 139650863005822) (lf 113809185431687) (lf 113809185431687)) (node (lf 16980123821) (lf 765703206855852070) (lf 16980123821) (lf 16980123821)) (lf 1925349) (lf 3342701)) (node (node (lf 12282159239) (lf 1008922877649223764) (lf 12282159239) (lf 12282159239)) (node (lf 8560262142083443769540) (lf 9002812845468741419056) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9224444023324234301610) (lf 1573027)) (node (node (lf 125905692598437) (lf 1098994318964588586) (lf 125905692598437) (lf 125905692598437)) (lf 53331750395921) (lf 17114783975) (lf 1135007171320184848)))) (node (node (node (node (lf 1597573) (lf 105563720712222) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 6567707497755597504520) (lf 97318121808009) (lf 97318121808009)) (lf 1728707) (lf 2072701)) (node (node (lf 110511187435657) (lf 139650862661660) (lf 110511187435657) (lf 110511187435657)) (node (lf 102816619585683) (lf 792721504877281294) (lf 102816619585683) (lf 102816619585683)) (lf 2056413) (lf 3178801)) (node (node (lf 79724190736521) (lf 15033958496) (lf 79724190736521) (lf 79724190736521)) (node (lf 1144019871287689374) (lf 1062947379332612146) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 7852564549) (lf 3473791)) (node (node (lf 12550627475) (lf 116009215361044) (lf 12550627475) (lf 12550627475)) (lf 59928551661581) (lf 17114718443) (lf 1144021520219095098))) (node (node (node (lf 1409392645) (lf 16912679036) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498123) (lf 9002812823478508863496) (lf 129204227498123) (lf 129204227498123)) (lf 9003002018649834406036) (lf 14093884496544902398014)) (node (node (lf 13624500363) (lf 12886196254) (lf 13624500363) (lf 13624500363)) (node (lf 958485) (lf 6493992585651732906004) (lf 958485) (lf 958485)) (lf 8389369941) (lf 3457359)) (node (node (lf 7674638247921714299016) (lf 1144016572148334650) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 112713432342661) (lf 7674638258362913259556) (lf 112713432342661) (lf 112713432342661)) (lf 7449927719) (lf 12215148696)) (node (node (lf 8191210140627843104918) (lf 122607358967856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8707800064226900869260) (lf 1941681) (lf 1144052856904466556))) (node (node (node (lf 1105927) (lf 1135030261601239136) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 9002677717688710758412) (lf 59926403915789) (lf 59926403915789)) (lf 2023635) (lf 3318163)) (node (node (lf 774698310208405636) (lf 16912810108) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819325083) (lf 9002947938064399990804) (lf 12819325083) (lf 12819325083)) (lf 1827023) (lf 3490145)) (node (node (lf 954846693886673028) (lf 9371864826031473524794) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 57729796874309) (lf 9002812839971183280166) (lf 57729796874309) (lf 57729796874309)) (lf 7449976939) (lf 138551552344092)) (node (node (lf 1008911880453030032) (lf 1004417077119418404) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 8781650092566125297806) (lf 8389566549) (lf 8264852992934283558928))) (node (node (node (lf 9740205138888510980100) (lf 11543085084) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15906218125) (lf 6494019602851450667020) (lf 15906218125) (lf 15906218125)) (lf 15101272277) (lf 3359007)) (node (node (lf 927820697673220230) (lf 12886310956) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16912957612) (lf 792727003643379754) (lf 16912957612) (lf 16912957612)) (lf 1925351) (lf 3252619)) (node (node (lf 119307817394325) (lf 9298167931624653324364) (lf 119307817394325) (lf 119307817394325)) (node (lf 8560262142083443769480) (lf 8560172053591711318066) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13429720636300764741676) (lf 13826023502)) (node (node (lf 1026913085091496068) (lf 1098994319501459506) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 14027448521) (lf 958569) (lf 918839886764146704)))) (node (node (node (node (lf 1597575) (lf 12886278296) (lf 1597575) (lf 1597575)) (node (lf 792726454291169416) (lf 747685508200841224) (lf 792726454291169416) (lf 792726454291169416)) (lf 48933972254741) (lf 1711436585663037532)) (node (node (lf 7379382255801213173892) (lf 954875276826345500) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837769598262853778) (lf 7674638246268285353998) (lf 837769598262853778) (lf 837769598262853778)) (lf 1728715) (lf 3350935)) (node (node (lf 114908697059465) (lf 116561923440716) (lf 114908697059465) (lf 114908697059465)) (node (lf 1581217) (lf 1062957274937262148) (lf 1581217) (lf 1581217)) (lf 16443580645) (lf 13087408144)) (node (node (lf 10478164980977407000588) (lf 950352989795991572) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 130305886871749) (lf 17114718415) (lf 116561320345684))) (node (node (node (lf 4630814725) (lf 123157517369440) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 8781587002582412951560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 974937) (lf 9408965512754617893054)) (node (node (lf 42333143965709) (lf 105565331374110) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015642742935) (lf 9002749779680795328532) (lf 105015642742935) (lf 105015642742935)) (lf 8389369885) (lf 3424597)) (node (node (lf 10134659219) (lf 123158188703840) (lf 10134659219) (lf 10134659219)) (node (lf 117111747289221) (lf 9002803831672416895012) (lf 117111747289221) (lf 117111747289221)) (lf 16040911015) (lf 116561320018004)) (node (node (lf 88521357598865) (lf 129756533358700) (lf 88521357598865) (lf 88521357598865)) (lf 1695823) (lf 1712305) (lf 105563317993488))) (node (node (node (lf 4764803079) (lf 105563719712796) (lf 4764803079) (lf 4764803079)) (node (lf 11611234469) (lf 792721504743063564) (lf 11611234469) (lf 11611234469)) (lf 1826967) (lf 3293449)) (node (node (lf 918828891447050372) (lf 138550680289404) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550758555) (lf 792723705108496420) (lf 12550758555) (lf 12550758555)) (lf 12986944728738600517712) (lf 3178857)) (node (node (lf 10268893331) (lf 927851487286640712) (lf 10268893331) (lf 10268893331)) (node (lf 99135754527527676485877828) (lf 8560090984400371990570) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846266603) (lf 918841536971112478)) (node (node (lf 417827) (lf 1098994318561935396) (lf 417827) (lf 417827)) (lf 44535523156041) (lf 138554908754148) (lf 9371720687753653223440))) (node (node (node (lf 84122371432583) (lf 13422362652) (lf 84122371432583) (lf 84122371432583)) (node (lf 20401496108) (lf 6567833600744187363340) (lf 20401496108) (lf 20401496108)) (lf 15101272217) (lf 3195173)) (node (node (lf 1187857) (lf 9371783753541599313964) (lf 1187857) (lf 1187857)) (node (lf 106115691405495) (lf 1044928582776586282) (lf 106115691405495) (lf 106115691405495)) (lf 1925315) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 950340894631034892) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13893214411) (lf 9002947954557074407474) (lf 13893214411) (lf 13893214411)) (lf 15906726093) (lf 16913031292)) (node (node (lf 1324114368157466630) (lf 1062965523690389572) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 14027432137) (lf 8389615675) (lf 1144019868133081104)))) (node (node (node (node (lf 1335443) (lf 139649252262014) (lf 1335443) (lf 1335443)) (node (lf 1044931881915957384) (lf 1044923083607834632) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 102762974726248130400632852) (lf 16980549853)) (node (node (lf 9597722763) (lf 1135030259721961500) (lf 9597722763) (lf 9597722763)) (node (lf 417829) (lf 765699907515662356) (lf 417829) (lf 417829)) (lf 1663131) (lf 3227973)) (node (node (lf 97316510998665) (lf 139652204838996) (lf 97316510998665) (lf 97316510998665)) (node (lf 1663171) (lf 1099005863165591656) (lf 1663171) (lf 1663171)) (lf 15906676933) (lf 107215269789712)) (node (node (lf 1279072873654419468) (lf 1062965520469164052) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 121510062301325) (lf 16040960177) (lf 927853686511222860))) (node (node (node (lf 13221568645) (lf 1008908581313708090) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 7674485122781442850828) (lf 26941055131661) (lf 26941055131661)) (lf 974871) (lf 2089153)) (node (node (lf 81000834017453136196747268) (lf 1008911880251244574) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1107989974220161174) (lf 9002776801278559600660) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16980353237) (lf 3359063)) (node (node (lf 12013756563) (lf 1135030263614505056) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 8707664933691781955620) (lf 1630279) (lf 1630279)) (lf 1621353597059760200) (lf 1597468)) (node (node (lf 123705863954577) (lf 134155385176180) (lf 123705863954577) (lf 123705863954577)) (lf 100949364644900102929465358) (lf 16443662515) (lf 105562780172304))) (node (node (node (lf 11208302727) (lf 1376284) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 1044923083876270092) (lf 130303739125901) (lf 130303739125901)) (lf 9076798002143725928598) (lf 3293455)) (node (node (lf 9961593089371192508422) (lf 112163072311372) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9224227823600260169882) (lf 1044925284241702948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8302034753247350751392) (lf 3178861)) (node (node (lf 10671546515) (lf 1008918479602712652) (lf 10671546515) (lf 10671546515)) (node (lf 128107132035269) (lf 9003056036550084984874) (lf 128107132035269) (lf 128107132035269)) (lf 16040943819) (lf 12215189667)) (node (node (lf 1466531) (lf 950357389318963242) (lf 1466531) (lf 1466531)) (lf 44535523123217) (lf 1040503) (lf 123154966773776))) (node (node (node (lf 110511187370119) (lf 16912449564) (lf 110511187370119) (lf 110511187370119)) (node (lf 106114751766697) (lf 8560090967907697573900) (lf 106114751766697) (lf 106114751766697)) (lf 761883) (lf 3211559)) (node (node (lf 26939175854089) (lf 16912924796) (lf 26939175854089) (lf 26939175854089)) (node (lf 140200686117023) (lf 882802294725836848) (lf 140200686117023) (lf 140200686117023)) (lf 8929278100447367282850) (lf 3416479)) (node (node (lf 972865490711117960) (lf 950349690724188172) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13893197963) (lf 9003083062545895768114) (lf 13893197963) (lf 13893197963)) (lf 16980484301) (lf 116560447692884)) (node (node (lf 1035927981128999074) (lf 5239505895649074839560) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 14027432081) (lf 16980599019) (lf 9298077826646756917264))))) (node (node (node (node (node (lf 1138821) (lf 109961363914780) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 720654014831771656) (lf 128104447402149) (lf 128104447402149)) (lf 8265082710607389065360) (lf 16846315707)) (node (node (lf 92919001325701) (lf 113262583201820) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879653521) (lf 738678309348737038) (lf 11879653521) (lf 11879653521)) (lf 1827037) (lf 3244331)) (node (node (lf 44533509398541) (lf 13691781196) (lf 44533509398541) (lf 44533509398541)) (node (lf 864796144299327646) (lf 1098975076840013872) (lf 864796144299327646) (lf 864796144299327646)) (lf 7852630117) (lf 3383707)) (node (node (lf 10671579283) (lf 950373879980359692) (lf 10671579283) (lf 10671579283)) (lf 44535388872717) (lf 13503584176538450182222) (lf 954870335869190202))) (node (node (node (lf 1409359877) (lf 13423018056) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 7674611221371986198536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 134704470204565) (lf 16980484317)) (node (node (lf 11476787339) (lf 105564391850014) (lf 11476787339) (lf 11476787339)) (node (lf 7852154901) (lf 1071944682177413140) (lf 7852154901) (lf 7852154901)) (lf 8389402717) (lf 3457357)) (node (node (lf 97317584773257) (lf 918836590779400250) (lf 97317584773257) (lf 97317584773257)) (node (lf 97926681115941660810297348) (lf 9002776810074652622884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892455) (lf 13087473692)) (node (node (lf 105014166282395) (lf 116009886548010) (lf 105014166282395) (lf 105014166282395)) (lf 130306960629901) (lf 1958065) (lf 1144030866671910996))) (node (node (node (lf 13221666949) (lf 1144024266716463176) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 6567707499954620760076) (lf 26941055082509) (lf 26941055082509)) (lf 2023641) (lf 139654889996480)) (node (node (lf 112709673787525) (lf 11544100908) (lf 112709673787525) (lf 112709673787525)) (node (lf 11585104751532957909018) (lf 8707664924895688933396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1040479) (lf 3375457)) (node (node (lf 117108257235077) (lf 954868686601748538) (lf 117108257235077) (lf 117108257235077)) (node (lf 13893165191) (lf 9002947946860493013028) (lf 13893165191) (lf 13893165191)) (lf 15638012073) (lf 116559171977244)) (node (node (lf 1008894837821472912) (lf 950357388916310052) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 113813078204559) (lf 8389566549) (lf 819742003263946768))) (node (node (node (lf 13356032135) (lf 123156577386524) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 6567779557548658819084) (lf 11611185293) (lf 11611185293)) (lf 6510288969) (lf 3440925)) (node (node (lf 113810124972175) (lf 1008918477992099916) (lf 113810124972175) (lf 113810124972175)) (node (lf 12886425772) (lf 792724804620124198) (lf 12886425772) (lf 12886425772)) (lf 1990885) (lf 3162479)) (node (node (lf 84122774184073) (lf 1135023667215827028) (lf 84122774184073) (lf 84122774184073)) (node (lf 7969930299079227113608) (lf 9003056039848619868208) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1941613) (lf 1597632)) (node (node (lf 774711505958748292) (lf 1098994319367241776) (lf 774711505958748292) (lf 774711505958748292)) (lf 53331750363153) (lf 17114783927) (lf 8264979093723850162192)))) (node (node (node (node (lf 1138823) (lf 1134993977717522462) (lf 1138823) (lf 1138823)) (node (lf 128104984289445) (lf 7674512142180183867400) (lf 128104984289445) (lf 128104984289445)) (lf 1990867) (lf 1711436586065756268)) (node (node (lf 110512261177481) (lf 1008916274136809500) (lf 110512261177481) (lf 110512261177481)) (node (lf 133603213631667) (lf 936836692953399310) (lf 133603213631667) (lf 133603213631667)) (lf 1810587) (lf 3211569)) (node (node (lf 88520417992845) (lf 16913006716) (lf 88520417992845) (lf 88520417992845)) (node (lf 1581247) (lf 1098976176351641650) (lf 1581247) (lf 1581247)) (lf 7852564517) (lf 3506559)) (node (node (lf 12550627467) (lf 122606285127700) (lf 12550627467) (lf 12550627467)) (lf 100344237589254090412032012) (lf 16040943823) (lf 112163072270412))) (node (node (node (lf 2483134469) (lf 12886392984) (lf 2483134469) (lf 2483134469)) (node (lf 837764100167843978) (lf 7674728314962298044424) (lf 837764100167843978) (lf 837764100167843978)) (lf 9002984002601856041108) (lf 14093884494345342271550)) (node (node (lf 7453250302387237781643) (lf 123155906297886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852040213) (lf 6567779561946705330196) (lf 7852040213) (lf 7852040213)) (lf 6241820701) (lf 3211601)) (node (node (lf 7674638256168252850316) (lf 109964049170504) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 125908377215173) (lf 8560081973902582349860) (lf 125908377215173) (lf 125908377215173)) (lf 16577798375) (lf 13087719576)) (node (node (lf 8191210140627843104910) (lf 122607493185586) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8707854109071898132620) (lf 1908945) (lf 83572547616784))) (node (node (node (lf 1006706695) (lf 1144037460855996512) (lf 1006706695) (lf 1006706695)) (node (lf 97318390292645) (lf 738678309214519308) (lf 97318390292645) (lf 97318390292645)) (lf 1728663) (lf 3350935)) (node (node (lf 918813498284261508) (lf 102266796572730) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824107) (lf 9003074038853966594068) (lf 12550824107) (lf 12550824107)) (lf 2089183) (lf 3514795)) (node (node (lf 116558232961156) (lf 9371873833230728282170) (lf 116558232961156) (lf 116558232961156)) (node (lf 44535120437257) (lf 6567833617236861780010) (lf 44535120437257) (lf 44535120437257)) (lf 7315742763) (lf 139651063988252)) (node (node (lf 303139) (lf 1062965521542905892) (lf 303139) (lf 303139)) (lf 8781650092566125265038) (lf 139104664576213) (lf 9371657637358869921808))) (node (node (node (lf 1188989884648439812) (lf 837764092583575580) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707655931444491223180) (lf 6567806579146423091212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14564368585) (lf 3473695)) (node (node (lf 927828394321764490) (lf 112161729380396) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16913006764) (lf 801734202898137130) (lf 16913006764) (lf 16913006764)) (lf 1990887) (lf 3408249)) (node (node (lf 119307280490633) (lf 9298167936022699835476) (lf 119307280490633) (lf 119307280490633)) (node (lf 8560262142083443753096) (lf 9002893911361545863218) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13429788191944845393964) (lf 14228676692)) (node (node (lf 1026915284114751620) (lf 1099000916571226162) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 123709085573265) (lf 1693418338862825560) (lf 927847086018904080)))) (node (node (node (node (lf 1204363) (lf 112161461567564) (lf 1204363) (lf 1204363)) (node (lf 1044931881915957412) (lf 765699906710355976) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 64327135043605) (lf 2072827)) (node (node (lf 7379454313395251101828) (lf 1135019264605519900) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1089973376620322978) (lf 9002812826777043746830) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 2056403) (lf 3547567)) (node (node (lf 97317584773263) (lf 123158993305676) (lf 97317584773263) (lf 97317584773263)) (node (lf 565315) (lf 1098986071956291652) (lf 565315) (lf 565315)) (lf 15638241477) (lf 107214598701072)) (node (node (lf 1279072873654468628) (lf 950356288330924052) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 112713566560397) (lf 1144045712696983758) (lf 139650862964862))) (node (node (node (lf 9463472261) (lf 138550680158332) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 9002947931467330224136) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 729111) (lf 2089213)) (node (node (lf 42334217707533) (lf 864793393640194078) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802505322663) (lf 6494019607249497178132) (lf 135802505322663) (lf 135802505322663)) (lf 15101305045) (lf 3473749)) (node (node (lf 10403094675) (lf 138551351492732) (lf 10403094675) (lf 10403094675)) (node (lf 8412634141899923931268) (lf 7231925407792333471780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781927) (lf 138551552573564)) (node (node (lf 106113677910169) (lf 129757338665068) (lf 106113677910169) (lf 106113677910169)) (lf 61028331806735) (lf 1071986469257216176) (lf 1143997877900525584))) (node (node (node (lf 2617368583) (lf 1008893184392282140) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 801728703997820940) (lf 95119232770189) (lf 95119232770189)) (lf 2023623) (lf 3326217)) (node (node (lf 918828891648401540) (lf 139650191917182) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16845856939) (lf 801730904363253796) (lf 16845856939) (lf 16845856939)) (lf 1585320401457348696) (lf 3211625)) (node (node (lf 10671562903) (lf 954873085050912840) (lf 10671562903) (lf 10671562903)) (node (lf 99135164195684672269221896) (lf 8707664936990316838954) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906726091) (lf 954870333990141982)) (node (node (lf 1351843) (lf 1099000915631702052) (lf 1351843) (lf 1351843)) (lf 53331750412365) (lf 138554908754132) (lf 102264245534736))) (node (node (node (lf 92918464454791) (lf 13690830876) (lf 92918464454791) (lf 92918464454791)) (node (lf 167129056116752) (lf 7674638245168773726220) (lf 167129056116752) (lf 167129056116752)) (lf 14564270233) (lf 3227941)) (node (node (lf 9346855575561) (lf 9371864818334892130348) (lf 9346855575561) (lf 9346855575561)) (node (lf 106115691405471) (lf 1062942981286101034) (lf 106115691405471) (lf 106115691405471)) (lf 1925283) (lf 3219847)) (node (node (lf 972865490711134356) (lf 87970326142988) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15772262603) (lf 8781695112063214223410) (lf 15772262603) (lf 15772262603)) (lf 15906726061) (lf 17047249022)) (node (node (lf 100616656707719) (lf 1098994320709419076) (lf 100616656707719) (lf 100616656707719)) (lf 114912724066449) (lf 8523833403) (lf 7527172381168909221904)))) (node (node (node (node (lf 1597587) (lf 11543969836) (lf 1597587) (lf 1597587)) (node (lf 1044931881915941000) (lf 1062937482117349384) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 119311307415701) (lf 2072821)) (node (node (lf 10403029131) (lf 1144037459110920220) (lf 10403029131) (lf 10403029131)) (node (lf 417813) (lf 792721505279934484) (lf 417813) (lf 417813)) (lf 9224371956932425629850) (lf 3342661)) (node (node (lf 114908697043081) (lf 138553498501216) (lf 114908697043081) (lf 114908697043081)) (node (lf 1613893) (lf 1099008062188847212) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 900827137522073616)) (node (node (lf 1302559) (lf 90170691575844) (lf 1302559) (lf 1302559)) (lf 130306155323533) (lf 1958121) (lf 1008918479804039244))) (node (node (node (lf 10000375941) (lf 1144016570135068730) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 720657313635139596) (lf 59926672416811) (lf 59926672416811)) (lf 103367511432038938879508502) (lf 17114603713)) (node (node (lf 95117487743115) (lf 1135012669817847838) (lf 95117487743115) (lf 95117487743115)) (node (lf 1107986125593821334) (lf 6567833605142233874452) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16980353229) (lf 3359067)) (node (node (lf 7748434236364146507923) (lf 1144037462869262432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5302198343) (lf 8781451909986754379812) (lf 5302198343) (lf 5302198343)) (lf 15638257865) (lf 107214866432028)) (node (node (lf 123708011454623) (lf 950352990869733412) (lf 123708011454623) (lf 123708011454623)) (lf 100949364644900102929432590) (lf 16577880243) (lf 918813493921284112))) (node (node (node (lf 10134610055) (lf 12215189532) (lf 10134610055) (lf 10134610055)) (node (lf 11879686309) (lf 1062937482385784844) (lf 11879686309) (lf 11879686309)) (lf 1777753) (lf 3375377)) (node (node (lf 87420906365067) (lf 113262583939150) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953542829) (lf 1062939682751217700) (lf 12953542829) (lf 12953542829)) (lf 876645) (lf 3195245)) (node (node (lf 12282159251) (lf 1135019269169315916) (lf 12282159251) (lf 12282159251)) (node (lf 114912455598217) (lf 9003074050948594499626) (lf 114912455598217) (lf 114912455598217)) (lf 16040943787) (lf 12886278307)) (node (node (lf 1351717) (lf 950367284923760682) (lf 1351717) (lf 1351717)) (lf 53331750412305) (lf 8523800691) (lf 837769595913191440))) (node (node (node (lf 110512261111943) (lf 12886392860) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390276241) (lf 8707664920497642422284) (lf 97318390276241) (lf 97318390276241)) (lf 1007691) (lf 3227943)) (node (node (lf 44531361898505) (lf 17047142526) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015911309471) (lf 936845490254381104) (lf 105015911309471) (lf 105015911309471)) (lf 1876069) (lf 3441021)) (node (node (lf 1269787) (lf 1004392886252634124) (lf 1269787) (lf 1269787)) (node (lf 15772246155) (lf 9002947961154144174142) (lf 15772246155) (lf 15772246155)) (lf 16980484269) (lf 123157517459552)) (node (node (lf 1035920284480454790) (lf 5460866824533992112136) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 15101206729) (lf 16980598971) (lf 9298167898639304491024))))))
set_option maxRecDepth 524288 in
private def p19697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10b2612c32b0851308e0588198984302c40944c1f881610a2366c6cf0d99307609c82949837060c0cb46678812199a60cc5f50c2130462638c10982f1c1c363443d898e10f260ac4d105f2304e0b181ac9823135c3638707087b19b4382843c981f1b3c33481968313062406f81aa981b1b1c605c7070e0930060a18c0098130bfc0b18b94980f2ea430846fb8dfa1bea602c6ff0d6a1072601c6c917251ace35c86cf0e021842350c6b30dfa1a8235ac6f30d6930062578bff8812118420e8bb517252ff626385f317f218b437d86fd0e1110f60d1843d0c59199e20e86b50de6199c0cb4bfb8c22135c5d4cba90df5199637e866497f317cc3084bf78cda2fd6383866283e7132c0f94bf3831206b20f0c03503c114e625d832b085514de29c853708b92fc627984f7027a0a6a5f7c03f01a90d6628b83590a912fb60ed80a104b208d233ac1110199196e136865a84e71564050825d0469075613981d50ce91b7e29986de81af189428d858281a7034c00380d697d7187c17742b38a5e16fc15986310bd52fa629085d4841714cc105859c979f029c119465b807e035432d82ee979b127c051839701a92ef60ee85bd05312e661cc83a7093d2e3609c8a37807e0522519c397093d28be2a78570945714bc27e4a2986860082513c317082e0c9a110c09b039e08ec1104a258a162e22507c46f08b928160238427029d23be2bb84fc8ad718342a7850b0ad51b960238bbc8dc7063c0c680208dbf018410046838dda1b8233dc04103df075c0f7465b8c4e186c05143a183ae2e321cac3a1072a127a327c06308b90cee18c833a8c97019c22e464983aa1b7a0f3c1d70082099c0f3459d80c207fa0eac6f70d1d02f60ea80bd058a075c2ce86491456193c51b82ad0c95193e0eb8bce8c97283c022813903de139c14d459d8b3a09a4519459d84aa289c11c81d50a9e099c502809917d2089227fc64f0dc907c637a867a83ab074c513825503aa28ac0e98bcd144d02f60f88a2903ae13fc05e823903d2079c28f80411466092c50240bd89fe075c05e851f04d207a205ec4ff017a28dc3258255144e167451985070c9a28bc32d82671409196e04c838d08da089a326c1d7009214940f643298a0e0c5c018838d065217342b8464b9466075c5e981e7145e01044778a048b3b28cc0eb854b0a9e289c12a8b9903cd02f651981d70a4607a40f68023008201240228a05145e283c05e854f0b3902f65198509071a0c5c2b686e10dc6192c326869d0cb60ca40a180bd0132167612a8a2689ff07c4514859d14561a0c3248a27047213fc51248ef875a0e34477467f8c9619fa324c1d7053e0a845078649146d1a0e0eb829f0542283c51b82550c93011429181ee8b3b07c451481d70b3a283c022813917d607bc273851f053628cc324823f17d9192613a868d0c921a0c1118bed859e289a111c54f0445155e2aa8557093d289611c81f1144a28a25f5c255144e08e41338269140a28cc04c854f044e2fa634186490d1a07c413a8a2883f713f401081fb09fa00842f48165058116762ce8a2717bf09545e6c1d7179a139427382cf0536005c11a4bcd83ae07bc0038009059e0a6c27982348b3b2f342ce4a25944a088c502854f04d628ca5e6c1e5055a28dc2de8a318c3e17522cec2ad0b3a28da512c099047a08822cec1f11452075c29181ef0082281404c823d044213fe34186490d1a09d20f8c1d704be2f7c507829f179a0ab427f8a2b144e28dc101820f03a6148c5128a3103de14ac004804117ae281416281f10b3a19f4342c6f70d092f8610181d717d207ac27184e517c12fa6002800703fe13b411944ff84be2f4c51781d703d213fc0f34a358ab208ca2cec099045215442a78a350b3a28ca5f3c3190092149419b4be586320124292833897c71bd43414be183fe003c1194bdf808a097c0eb81ef0a32148c51885ed146d0ece22482c0875b0ecc24583ac97bb0de41d74bdb8d8a196a5ecc6ed0d392f5e2de829a89ff01145078041140a008c003831703ae139427f851f0a4628cc51b838d082e0ca434c869d0c92192c34186e10466289c0e9854f013209141138571058a18341764bd583ae079a5e9c1d7009214940f546778dda19da5e8c563015a08d25e6cbcd141e0a7c1568a2b146e0b3c5e7c5230b7a0a6c00481ee979b01140f784e70a4628dc1508a2b059e04e414d46598cb21a6405e814306512f2e2af823288db15b434186f50db907ce25b846d09b9015e0e9805703e52f26383866c81e312741d540ef81de003c0784bc780a614ac0f94bc5815a127a5e1c0a9093d0d8629a85530b2d0d661b0835908b915862b082329783182430384fc977f2e5c0d9836f831200821b4c36f088a0da25dec319084e148419d4bbb8b72190c2ea4bb988ee05e25dbc47702f52ed63648bb38dfa1aca5d8c195175f1ad43798666975b12a40ca84d5175719945d4c6fd0d912e9e1b9838e974b151c1b64ba386ea0ea25d0c55f046d2e7e2f3830c8ce318b433886cf0e1d05f62b1849e82e705f42248172973b0b5405582348d5f1a6c37b86ae9737153c2b54b99800e08ca2c5c5290aa2162a5cbc15d030e06ca5cac18b03592e4e26184610946135a5c8c4a507ca0e3a051c09f0146127a5c7c4f709ca2e3602281ee971704e414c4b89839e07825c3c03f019d) (ReplayFast.packedGroup 6 0x6040d14ce386921172353c4ab174e1a9c20c4c478832311c2f74ce18cc62f243558cb39966068266fc4ef0ba933766648cdb9756135a66cc5bb0ba9335e06d8a8e99ab02740664cd38c0a18d2668c15b02f5333e1a083c8999b06243784c598cca1bec62c4ccb88fe0e42664c181032d331e1b986be998b116c0bb4cc3893a0eba20dc4a308c20f84190841a8d6f1adc20e4cc180c208025d1c3eb174519b633684d4997f022c0b94cbd811605ea65dc28f0b8532e6222845902f132de292833a996b116c0bd4cb388760eea1dcc3d7077132c624081a0995f017410b4c9d88de12f42be83f50a720cac64e4cad80860cda655c69706ad32a60b185e7060a0af2653c5e7060a18d2652c095194700440a44ca18bf6127a214c09d0851327e25986650d4a0654240838e993b0ea41d68379193700fc0664c9989fa325e1bd858f079118ae2f985dd0c5532560c581b2992700e404a4c91802e0522350c6a10831323e0538bca991b17dc263c5dd098d322e1908c8499130cfc1dd4c8786ee127a379c1650de5321625185c71726320e5da84188c37186c24f46b797661b2426b46a78d4e1ada61bc4a30b9630da640c0d90779106e20d8bb318ef1b2426a4c6d82ba008262ccc5f0c2130f629083368bb70dd41e445d78bb6139c2eb41d583aa2e2261bc4d5176a107261ac517066d1bae25a8c188227044c04186ea9867028406a4bff80922efe29281ee87730dcc1dc4bad983e1c1e02383368dfb050461446f7807200f421546f5828210ba379c15f0041196618b86588de311c463b4667895e199a376c163186910f625a843c8dd713445df44c389862eb2373c18518d91b6e2518bfe8da7133461b46cf898630ca0f0c51103c118b625a8bf889b7130c61e422383a6088a26cc4c309b508960e98224844f074c113422983a608a2192c31706490c9e18b832686470c5c19143bb898a0eea20ec4090839106620484188993130c26c44c7898e18b20d0c4c9034118ae263862a878313141e043bf898a0efa1dcc4c507710ef626283bc8cd31b3c33446538dda194a34dc6f70d351a9e37586a68d8b1bcc37846c18dfa1b02352c6fd0d491afe38386be8d2b1a5436d469f8d2a1a7a32ec6c50cb91956362865489c31bd427046c38dea1b9a270c6d309c1121636184848d7f1afc24246c18d8212120fac1d103e928c628a8a30834713240d144d589861352612c46f09763092317c4c70c5d0cbe25e832e87f7132c1fd470588ee1c125f9c4d117e530760ee8c1c8dbf076436f4bcf83b62f3a2cec1d90b392f5e0ee8bd68ac3076c2b04ba183b62e820f6c1d703d90ce618c83388b87103c2e14b9d83b62e7209fc411027d07a60eb81e883d7075c0f5420183b20802117c1db045d137626584dc83ff07640ff41fd83b207f2218c40b086110ae205842a885f102c2174381863a0e0219bc319066d0f2e26683ca86930c6c1a4423783b608da118c1db046108d60ed82348467076c11943cd899a0f321e4c4cd07910f3e26683ce87a313341e84635899e18d214dc1dd05350a660ee8298852b077414a429783ba0a5a5c5c1dd171506c626881b0835713440d541ad89a206b20d7c4d1035d0fce23983f2985b0bfc62c4be18bc230b2139c1db04e5082e0ec820a97a3076c5e8424f849e2f825cbc4d1172d31fe0aa8174836713440d94c7d86ea0eba197c40b0ba20cba63dc52f0a9131e6266834108b931de0bb817b028a31120c4c4d1031130162b383ac8d3b173460243f3899612e41f984dc8d071a0c34e4c75896a306a608c5cd18211aa638086cf0d51301620484b5180931ce35c8700980b18440a18c0498e3037c0718020982312d43334b9582ae2e5226bc4c309ad2fd62fa86bc8d4706e460445fd83ae2fd22fdc5fd0bf613f234bc6f30d4519ae34b866a8e0b055c0da808d02e919c638384c70e0a18b221ac4a90bee060c1798c11086e10d43384c6f816a296a636c4690bee0bcc6084c6b818e008220dc409083531a605a81988ccf050c3334c678286065a5e5c1db179510b620584bd085931960a0819698c711dc04681330262027406a8043007e0d9c22c81748d731b3c35c46618d2e1982355c7070d55318601b80cc946b076c51a4c5f890611ec0cb4c5d881211940a185cb095e1072612c40b184914e620585388853010c066432f865e10a2338c4c70ce1316e2f98c5698b313440b1818b0365315e2e486bc98ab116422b82bc98a70dd424f42bb828612bc2e5866685730ae422d82ba98a319a43678700989f17d42e486108ce319c40d14c4d82b611c40bb4c4b8812171c20e4c0989a23022610c0d91841304e2478487182531260468bb6988f2ecc3774c45810201d40104c4382f605dc01c8c3497f717745fe46bd898611a42538bfa8d271bf4349443f8e0e1af421f4c418bc2179427e442d88e210b2356c6eb0d5930fe2be83fd075d30f623484a909ad2e562688303172930ee207849e9873028c0104c3787e20f3a588c32116212fd628c81e8887b06042f982f3032e2fd421e4c1789a2305a61ac4d105f230d402c81b0986b134417c8c1517e6061c0104c3388ce0f9c26a4c1785ee2e521fdc4b907f61372336cc170cd930c6301860109f930be01f8149002e0352616c40f0c02170a615c4cf0c0a0c0c31a4c29881612ec2164c278816)) (q (ReplayFast.packedGroup 6 0x283a700cbd1093d37fe03b81f7042924a649482f3127d37f62238449057d30d61ae8c349bf7111c22482bc9bf3139427985d49bef13cc11b409380b2024a6fac2b90582057c14d4de78b7a379a6f9c3d71aa137c628f81ee9bdf148c0f64095812a087a6f6c469094a172c6414caf975230621d9c447076502566578094991b0bcc6464deb89c60802685c51d1a1537a602e809699070f841908c8309a9379e29185d49bcb01741004d2385e6348a6f1c6f702e9332e23d8cca9bc3177449c49678b92172c4b34ddf8bda2d7a6eec23509ca07ba6edc31b081a1172062c0bf018a008263fc471028a31fa6b4cd691bb6092411d8b5e9bb72da41218b52827f055409f4cc5888e33123a3c5a91a12087a360c1dd03b20afa350c36d06ce145c19d4355881212ac36040738e8e1d2401040718d420d52000c071000201ca5fec5c917f937660ad8cbc9b3f179c2f082989a4b100c692444587de13742228449079635ce24e81aa991707646cf4c69896631a2642c467191530de2348c368c2b118464245218a4218526b0c1571ae5078601d8d60839f073c0f04dd782ae375a197c46f065d360e0ad8d829a5f119460846b382861aca1a3c3cf079a0d1c6974dd7836e305a507c40b141d304660884830d3937560c584d10bfe12fc24f4dd3831606aa6e8c1b502ae05ec0c48c448d67128c2308cdc8b9b17343594dcf863213e427484710baa307a305c60b093d37360b3845c956b2abc14e8ab49b8f100c6e34dcb899e103418d8dc58bce37126e4c5ff093d1e761f581508f371e741eb83e10f351e763ce83db0f31054618c831d02a1371e18c831b011a11dc1b34ce9863a0c6c6744dad841e36b26e2c15b08b90df655082a515350386070837d0795185621383388c1f183c23d86149b870f8c4ac4dc1800a001c07947738ee61dd427e4bc78aca13f20e8c1d1178d36fe00580d48da301043684dbb9b7626926dec0a1045d36ee4d6823b135136b628c804103d5132e265845509a2110c6d681769b730ea406a4db7934a26dc12489ac9b6b133c26586210c8d07f629981fc974f11ac5d34db38a3208446d8c03b03d536be04581c89b1708f46c54dad8396046c0bc4dab85e624926d4c54f044933ee2a88cfa9b4f00e404b4d9f8a66367a6d2c04f00d9368e23389569b43132c26881ca9b3f07fc00a84fc9b3b240445682f31221366e18682bc8a5b014c2964d99813608920fac05303e9365e2a882249b2b133c26586468a5b14b40fa4ba1814e2e820cac1810952065226cc46909b1364e47188df07ae2372340c53d0d2a1a026c8c0a700c203ca6c7c0291711362e04c8d8a9b1b00bc5c44d8b8aa2362613b868f0449361e0368d858d3e195a1fdc47503860fea1ddc33f07b60eea6c1c475038a05da6a6c037021a35326c0c2a9053e2ca26bfcd7f158a0aa459c4d7f853a0a7c55845938b260d141e44d7d89760dd41f5857906660ea2650c4bf194135ee1b18517007a0ce26bcc46707b61352052c137014a00826a1c4671a8535de0b182f9037606c26bac4710102051c0ba4ba787c22e9a660c51f198207aa368c51f03d5198633086d09ae706dc0d64d718a4607a26b7c04117a935b60518c9a9ad72eac0cc4c778cca31da6b4cb27169208fc59a4d6794d62d241258b349acb31c40994087810e01ec0104d6384862a926b0c20d17a9357e6af8d610486090453f4d61967a09145334d5f96ae2c8c1268a6e9ab7356c6af8b6304762cf26afc23f04862ca26aec017029d356e5ab8b4f04922c8a564c0a318e20332557cac916820ab45574ac985560aa45644d599ab2299c11d8a748577119415d4d59848208f45944d5794de2d3c1238b229aab147c0f44d53807e053a660c00b001a310223ec4b30172066a0cec5351981064e0c9847d03390ef61de847909a9354625284d49a9f0bf41b74d4d813a033a6a5c1d903ae08626a4c0450861351e02280490855351632b86950a79350e25384d49a8316f469fc51b0ba934de60f8d37184d34f625d84309a771754290842a9a73309c60f81391a6f011c0a44ba588062e9269ac5fb19b134ce29b82009a6311640b083cb1a5f0df40104d2d879e0f3422c849d036514e6237853898e300fc021842a86df34746388d1d036206bc0b0836e9a57020c03b80209a1301046844d29813a03b2693c4e7052d34960478130974f0c842518ba70d4a31da691c5f70ce134860c581ae9a3f0fdc1b440e5868e03941e54d1d830e05740d64ce799ce0c9268dc403026534660ae8c169a2f061c24f4d15806e033a636c373077911ce0b08c6c880311cc200836c9a2717245fa46b38d661072688c5690c25343e0228d0d8a4607ba685c047067518be3178c0d09a914be298852f08b919c633884d49a13147c13581ee98e731cc5fc4d07800e08ca353c3210d4d1a3e342868e9a0b060c25a819886830d041f6836c898711a42614d03895234062348cda999312a46644cff8952136c5d58cc899fb02440ad8bb699f72f8c1124ba38afa2e8a338c6710d8d2ed65da8c5c980719946014151897e15f41d4414b82a200240a54cf98a66080267bc5c70c2133d6003809499e701040664cf1814e0082677c5f30d3933b6050823299d70c7424f4ce98b2a0f22056c563015a08ca658c0db19620ef2673c69f0cf10cde28e833699cb) (ReplayFast.packedGroup 6 0x12c0ce84bf065a11ac2fd86ef01160654238808102ee30a421581551bde2ef418c83fd0d6e0dd41bc8792832b0e5c0a0816703290e5e040808b01922f54086811f018211c40bb8c29085611640aa8bbd06320e5c1e58793988a1e4c1ed8d7e8ddf20942fd808b065a11ac0ce804b02b61bbc0a081950e8f0ff435b815106f21d7c3784195816203040ca87430e821bc2377cc4d10491ade25f8c3e8d430f6c6558d788bf7209402583fb121a0cb4235804b104a0ff42fd8e4101621a840c084a91ad6135a350c19f033a209402585fb10fe0ff472080c701820324143813102a212fc0ad8dd9197e18dc2208443088e11c471f86c1029e029409c80f3057a0dd46e4830c8bf70674025857d07fa0cb423584bf10c212a426b86c70d5617ec09583af01b20dc41ba83bb11bd17ee43084a9065a11ac26b86c90cca060461145ef88d610062548cdc832b12a466d8194865b1004025882507fa241423b808d02e6312422c815506ce0cb40a74401904a11c402583fd08020234195836708b23122200c92f104a11c40ad8dd91892236a025c04b033a0d16320890c8683113c0ac8c38858f0d1422e404b858e012c4ad8885065f2ed45c9404b89a6012c1638ded12150b1e47c882508e2376446e84a508d22094269804b02b611c46ec83e109aa1b2433281771c9a2182025c90d0bde1adc412804b011a100c23b817302f61164350804706cd012e1a08931068220940ce84bd0096023463f82c7050e1d1a163c8251b8e100c0ce84bd0096023463f840b08ee05ec22a845902b20db429f82c7124a17fc3af86ee858f20946e38403033a12f4025832f011a31fc2058477111a1d0416385fb0dde22021a0c82508ee11a40ad8341110a12a426b86c90cca10021a0c4a5104a023423b815b02ea0504234887309ae1b243328195016202e44b742c78bba12942348d2306820b1a35bc9570d6e24ba4abc8250116236a35bc9531a36255c2e584a508d220940b981410d6d346e412815b12a61294234847102ea220c0a08cdc996b111c65a4925927210d449243418a760f5c1a08886990b002c00e814898cb028c06a45a5811e09fc2d24c4b827230f6022814e8a43011c2904c21849a2c0a519c15b061525860a08c1a91cb10ac61e8c26908701145ea4747811a151c6a58477011a183c1438d1b174a027451446ef80421b8c051849f015204aa025c477028e012a349c4bd081617fc30f82d11466307a30ac66518bd183e1438d248bdf18dc0ce45a587ee38b20cec19d121d10062548181011a31940ba419d833a100443985a50bde0fec48645a587fa06042e384ad0b4a2e4a2f7c40108ca067440285ef0c7633bc42245ef83020ff423285c7095a210c71185a58c2a1b2418f86650df6183a200c825080206741fd8965111211a471186c90cca332472888e0880306741fd8401126a10046108872880306741fd890d033a0ff40ad8d75080217bc23585a51c461b243328e4e8803309468f84010a2a383a2f7c4711bb2236a2d2c4711c91100623884bb081614e4195808d1c4e05141b384511452028c1bc8e3a833b241c2d2882509622584202863b11ca378448585c7080224bc19086930a7623440458287043a04c4099819d0e8e16da200c4650b8e378443f84010dde2ecc62e4401811a17bc29d8c4908b21002472c5a5104a11d431d896102b6376462488db08d621844708cef11c9258670885a5921a392c2d2846910fe304448545a5904a11a472585a5110a30444ad45a582b6129c23485d712ce388c4dd8bf50d92191c5d985e70b4a100c0468477163205d463c83d70282312c4b045a5990a16947108e43163139460a08cbe990b251c64289429c97392c7288935184306042348e230d8e1b245e48665105e2344238808b050e32fc0bd814102a6065461081a09ca3394442184711bb2238a728ce4b08d2388c3648665104a393e6268e4d82823322725c80508e221fc724cdd910c1391e2e2842e9c83022c720496f92de23b2722c5591739390e1f089569c830a1c0994e3f9bfe07dc0f785450439173625685cc9c7b171c5fa4e3b87ee0cac1d54e3987fa04ca71bc4b30172066271ac3fd075938ce1998430980b0ff4097460f8332183c0588c0498e302cc0cc433198e2033a025c3310dee31c46a3804a9c6308cc16e4e2f88d2388a1fcc4b907f1347e195808d1a3d0fe61fc84dc9c5b03240994e2b8dc6127a655ccab0d9538a604e81329c4b175c24d848d19b20ccc7124e2789361234612832b19b2389628d83a89c47129c26b4be988562fa46134ce181b60dcc67081988ccf11942e581810ccd388626985a509a6171c30a8b19070a191c58f85e70602387e2cc8cd29c3b165470c4e1b864211942558418868705641a145a58c8e169470cc5e70602334a623c15b02f125be1408d1a8e17056c0488bb88e1312c468846c58b92172c4b7469388ca311a163c5dd030a0bcc2fb84c70e121c2c34986c50bde0a841634e179782127a514c31b1451385628e851306c9384e2a385b69c2310140f94e0f89f6175266fc4e319bd383627484f90ba9382e29a821c9c1313c427c85eb1bb5182e27c84f5063a182a36fc2150dbe087a1e8c3d10b4a0f2a703c15b0581381616082b90bc60a6a68dc08d1a3532de0248cb69c0704e414d4a0f83fe019415e43438686))) (q (q (ReplayFast.packedGroup 6 0x186433f4213848609345298029142e00dc11c824915da04742b380cd01a612ec1bc83a91cd2109c7198d1104261942014c243049a294c1248aed0a16159c0ef823900d200a4290850105522a7401f8a8b15e60d3c51380d3019a005c1bc82ab029e0ea42128af8951700fc09280d3019a0e7400b814f029211c40bd8c1f02b62ef414e8aee944f03d4088812515162bcc0278a1f9b0e39323e1c23917d51486121824d14a601a42b382a9153a14841558d108a43010c2138521029e052c0aa8bb68ceb027433a46518bda289a280cb1515b107d611c8d710a46343433d8023009200ec6a2870d143e396410185010f862c6c574852b00a607c6037865103e207d2280c24515e22bd457283510a02014c6b1c69f0cae01ba6a2c2390d5a297c52c8a011cb2080c2848a5d14a20d4429580531a8a01ba688caf904862c7a4d3c9a7048626d258acb1504862bc2582cd631539289e57a82431635287e50f8245142d00f601e83368f872c6c1a88b148cff0c4c1774627963e17b458d454b847234446a480b70aa6147c2a583a1009200ec33f823d153a2bc450b8103144e2be420b87db098e189c3e180b90b921ff23e1c5c90f85289e28f85d48cff352405b85531a22147c11c867f0baa298233fcd49016e154c11c8d110a3e0e841568a3e8aa7154c529823b149d154e123823d15a5152e11c8df11a2114b62f68af4816f3524688823915da29541208ad5016e14b40248df08a5b08e41208ad50a3e189c2c18df90aa62c142a58b0715fa090456a82390a3e0e8454f8627005a02646f8803b1432143428f83a1153e355417682c504521a1c33f8bd90a5a289c5738351040e2c0205bca5504822b5428f8239016e175631285d5112b13cc2c140b78472147c1d08a9f1be22c1c263804915fa105c3ed80b3016e22526a4c23901a5344611c870d01a61ab22e0c2d30b820a6a386c70d04960914576470d95ee08f458146ad94aa297c11f8a528097070c025467197a610ba263c0491a9111ee0e681cb02ae325223cc46907b611e41dd86ab0d5a1b1c38684d508f6131a23cc4690bba11fc23c8670991312d468846a98d52184a384ce3709061c221eec3dd191139c625e849e98a331443164e6f8316055c0da81ac9cdb055c0da8dd2833731440cd46a788d6171c3534ce1830202d41ec8ce09cd707740ec82b89977140c65d4e6989760cac1d44bfb895a171c5fd409f813e033a733c29d16f539961bc80ec9cc7103c14d4e6182b60b040bd81771b4f01746d34dc5899e371272fce5f15a92c861228b209cbf2bb41208a549cbb172c3ed434182aa0d02478c8f10c8a23b26ecc4750386376272dc121022206aa6bbc0e71aed396610785fc999f163c6674c67895e319a5cac1b51729395e12f81e09cab0b3c14d4e538a1609346c64e51829e05e2643cc8709f9239603381fe8def15e427e46a188ce0cfc35040cb8dee2392061c0c301960082663c3d71aa2331c3634bc7881a103c24a8497178d36662a78d989c9b0e141a7832484472f8c1114e4b876e0fa2724c12501a5390e15182a715c538fe2a782269c5b16041d6436386c638b26e1cdc30fe138ee4ac83dd12c538ce0078007012d197607d8a5481bb037432e86889c5b145c2a44a2988ee28a4010807d06cd31de07383f118ed11160c381aa87df0fbc2224a2f848628ba02ac05500dd389e28a85d49c43004400b80ec9c2f04dc0c84e0f83ae076410a4def896612d44b64de38cca1b242644de18c9a07b428c836a8cc30f9405b8d1f0cc2042a6c2c50306a200046c283249b932eac63a405982f605dc02c8039014935fe01d8d7d8a3207b26a5c4110816053a30dc6270c35331627c800d0536053c66282bc9a7711c40a38de298ef055c0c481ab0262061c62244b1896202d463b8d049a63013c01280f700d9349605382368d7731740a186bb0cd6064a614c471097634ec6144d2397521baa5e5cbcb001e07fa5e4c53719c50cb63558bc90659347e25283e50991331e26284a5198d346e09b814899d7102c20785d899bb179c31a444581ce11140de848b091e0f2c66dc459035508d60048007059e095411a84f305351966284838d0cb114060128501071a32ee1a88324996715645e74a0f83823762479c64311e519be25484d688770ae427785e3141d10ce3558bc90875065633781950d5a10cc1df4445837a11123c9c18d0f25106623084189963178c65d4ac988162b2232cc0310cb132be0ae8d3099570ddc2b24c7f894e32bc7114c538b5e16a41d6414d803e00340a64c3f8a320e8261dc2c9058130e66868e3303dd308e2f98612952b28f40818a9492df104420782988a87150c29f84fc92d71034675495b8fd6255e1ef8954924b0f9c1ed87ee91c30c3416048db894e2fe23c9c28d027d128e5d486128833128c20c474786ea0fac1d7459380d205e21fdc40b099a0dd41f5859307f51bbe2668c528d6f0f7c06d86ab1792120c23f8cb2866b0cd421545fb8a7a0c9434d86d68877036c658843b077d0e5e1ef84a509aa1b1c5e486ab072d0fee6be8e16877b13f45e08c3a872f0dcc196c0db196506763fe83df12d506563378bc90d5a1b1c1de404b904a012c1fd85fb0116238c41285fb01160654470832f10c1065641285fb01160cb4235819d009612fc3778195072e059c3a34397904a) (ReplayFast.packedGroup 6 0x1db423284090c8618f432f83230e221c840c18cc68647197c2098383098212ac232840906e60b14262840d07b20c8c268860b02fe1214663866b0e961ea405a8d0489670e0c4cf84070ece1db4006801b0e9211c44d486430c7a373c32f8487091e244c33e873b09661c4a4d4c76d003600540cf80eb134e1c4439084a90dce1c9436a8716934f0f6466b4749801a006c1c180cf0f461d243ed83d718dd130e4cf876d063211c425e842b0282268c38983d90985268e3b384d102ae18e470482f90cfd130e33e873b0eb202d4261499f8c8a1d9a489cc1512250c8e39d87130ea60c8c3ad479f86e61e7a4bbc1b502ae31224b5c4b518ea19ac3818c189227055c70448ef87fa032471646d98976373a36bc18318d11b56206831b08e23712361c3f50b0239a20f9c405037a07ca34dc0ed03651a660598d6a8d031184641458b8b160a84557467f803600540db815701da06c2336c66d19c919f60c281830e7512ce07a84c507060dcc2598c69016a033c33189770d7d197e2fb85f50f5919562ff865189a2062c4b5464b896e373a2efcd01032d162e557829f1569161e1088d7e8a5b031c04281328a43097c6b84501897a307a270c57b11dd118e12a82cf1bb910fe69381ec87b71da41ed876c882b085467c821e87f712741d443c5800e07ba1dbc5e3051e0af21d1c2091a3d0d4e05a8d1f1756064a193c04718690c8e05a86a6862f351c68640ef835203ba114c64b179101c6231832107aa0cfc03841a3830233245fb81a28417104468b4209975631a20bec17d05b907d625f8ba2816f12b405b41e9891a15920e9c4ef0bd20a6c15e41d18072329204ec09d170d06fe0e08cbc834316342b2410b8116072a05bc4630839026e0d086c7086e135202bc4bb07f501562778548808706fc60440299ae2131c5ea402389663382000c0290a5a015c11f8ad5062600a4296824500ae293c0118ad9047e2b5411c8043134a26842a7867500aa0b9c07a811d024a284c0008ada80df010c5e64001950e0b1402780b715c2026c11486870ca601bc00040dd8a2e32b205bc09b076e0374114406f86a6168c56e4057804614b4122823f0472186457e8a590082343458b8dad0bda2c4a02ac04301a60b9c17780cd074617fc051402380aa008c296823f0052015c56a8add016e2b44105806e816f08fc56a802b0a12014c2d98adb069e358c726406f950e16cc027802b0a122b6c1a780ff143d015e02a8069004614b4122823f0472015c5808a5d0082343458e806f0742139c0f38203016e0a8458540d18066053a05bc1391716380c0a482c9196a381a037c2390082343458e82ad1545015e29682450ace08e402b8e590d59015e11c852080ab008c2968245047e08e402a8057143228046d68a1c80af08e46d98e5716010156011802915ba14b411f85b115a901460a78149006711c460f4023805214b40198023069a2b6c11f85b515a900ce01183510a5a08fc2b381f50bda2c1c72b8a20804714b4122823f0052008c0198ad503ce2952019c0230a5a00cc122823903ce2f5472b81e9000a280427181ff03a22942019c0230a5a09140148239149e00cc56880510a76015c0ff853500a9015e18f8005001e0174068812515b60da41c2891280ab02dc02a8a8715c201bc1c2805680df14240378324816f00ac509811d01a501be34c86c30b160edc02bc5b515b501461c1852d005208e40118245149e0154543805101ea0474509802b009e361c65d40518472008c028405582220146189828a806700a401981d1142500ce014852d048a293c08e8245149e00dc29582390cfe015c66a8a86804714242968245005208e40288023005600cc02a82090a5601bc5278a131536047406980cd19aa0e0c00b8a8700ae19f434d83230826053a037c0550472083468685ed1441015611f8239134e2b52028c52d048a08fc014823913520144295852d048a08e434080290a5a08fc122805100aa14ac104804f0a1208e45278d63064a39341c18e4915b50156294805500de169c570406f8a5608e41018a510ca22a2202ac239135101462968245047e00a411c89a9016e1404296824504721a0401480b70a020824284852d048a153c11f81d3149e2a1c568811100c234a42fd83b5149e2a1c04e899f1346142418b823907060e145f78adb0a7a2a6c1e286d50dae1b6457086c309c21a6c32a800100aa161c193806f0216177c20a8051087e197a05bc67f0a1214b412280290472015c50a86d70db21a6c32a8325070602dc104804f00da03d450b820301a6293a50bc0d314a102de296823f00522b5457380b7040a03d46d28a18942b142429e49a995aa295402089a79a1a17b45834681840629442f680411a1a2baa104c209142a080c509420984120834568467f8a121a02280c1d10a5a091411f8029047219fc280820d149e2a1c01b811d19a9140611c8ad514aa2a3401d85008cff08e45098a191402281c328c0410ce9074629583510a121a040e8452d80522b4c2b382390ca207d472c852d15f119460148ad30ace08e438686ad0082343457c867b0a3214b230cc04904722efa290c5190cf514060868cd4842700ec5ea40298ace00a41548b04805309241218aed049a294c0148a17023a00dc4d48567134e08e406980cd002e053c0a484bb08e2028c109839b183e)) (q (ReplayFast.packedGroup 6 0x4840e6404f809e03f403646518bda278201ac2a9055626544f2865f13021044502865113be00d44b9465f807e352a01ac4d713c619544f08351049a00d226bc62509ad19562078a308ca3102c2088039029d0fa619286af07d10d5607f838506a918e61a783870fa2151c3fb462b847208fc1d08a428c07180c123824b047a2c92301c55314d208ec5384553847e0924531452d848e092c4e744f58c8213c611c82ee89d30aac73344d9871a27ca26bc51b19d510361c489f487a30b242c543c7899a112c1e3849e860f2e7c1834035871a00d21aac639069e2f643588e4a82a3178c51540238aa6397a00dc99f00460d54323800d133e1dc4011877502a211a41f8871507d61dac00d873d081a1d8c6eb872a86ab00340a883ed0ed2008c3ba83eb0ed6267c3b8846907a6129c26a86c9176614b43b7872b0daa1d8200dc00d02a20fc418e831b002b006c00a80e907a105463b384d70eee003418d831d079216144cf877109b2180c4cf877109ea13e427884e90c561dcc0a8876b07c20d52315c99f0ee2135c3bb800d063a0c6c1e4858508d218ac38786cd0cde1cf2301c4d70eee003418d831d079216144cf87710e2a11a430183e50ed613143ba8e23181a18aa301c99f0ee2135c3bb800d06360c741e4858509b3136432186c70eea302c315452d8b8e386a258c1bb1a9d12ae0158d84881b0f942584035806a10321fbc3f70a5901c625580708343180c0d046398a12393230ec50b145d1296252868088c708fc6cc4235846a118a305c37b199d181e2dc8e268beb12a46f745d384b6391226ec26b0da1135e674800c898b1e7400641fb9cd607ea261c4bb187113060478ba4896701140a444a1895219b2242c18118e111ee01b8cd48867181c65844139ae219c2206c51119ce073a202c2490496293a19ac4bb0669035e2ac80d687ff2dd414f8acc87b3284414f8a2c82eb29341508a46811311dc0448174872f058c702438b89f20a6a18cc4610d3906560a7802102b21bc2006c767001a1cf4011876d0c8a1cac31e831903290cfe0ad8471037d0c6627a84f909e213a43b9818103820e2c70684db0d92199418c832f18ae17cc62f833f0f4d0e2e70684c50f521eac25a85f31a5e17243d18bf913721b6437c879f0d7d0656011863d0e56191439e800d033e1db400d801501d60e2c3d4872101b606521c5c4db0d8e0e2c1cb8c5b0e450e5e0c084db0d8e11a41cb86b7065e315c3d086d90f490e2e3d687250d6e315a19fc4710de906562e48e0d062a2a42011c6430ecd003600680230c8a1cc2011c75109a2055c0118195001a11d43518e08801b00343b841958ea20f64011c751001a008c3c4863b0046055c26884751bb606e43b684f909e21e342f5864107f21e2c32587850f0e065426e83d3080a0ffc38c878307161a9a0cacc1305e22fea006c751032a008c0068dd70ec500360118763067e102400681bb05ee006c00a80ed192a1124203414d829210c2006cc09001a13e400f84e9081a104c14c814d05be07bc2c5441389f213a42e9861d0ca9103660b84490812101e18c800d003e0524706842e867f0c74206833f1baa1cdc393873507b711a4608433f8e4e1cd4234876d080e1cca0cac751032a134c19f83db0c8e102625e865487b70f6c3b684690f221d0c3ca8407976a37ca1edc33f09a60c742068dd50c8d0efe23d8d20867f181432884a108d2135c36386ab0c6e134c26883bf02c630b465385e707b603642c28ddb098211bc19f43bf8606062c00d8015077e1cba1edc3190036005461682ef11de03b21ecc3030316006c00a83bf82ae2e5434d433f8eda1e6c63683bf067e1e621c5c73f016a1e121aac72b1b8e1da2196c08d17710c8e03486a0832b008c3b1409b895206041ef80db032a10cc04d42fd85320b72104c14106a501ce18a8b188047267c3b880230ece1db439e86430e6e12a40c18469063238f45fa8e2f0e6a1714364866500e6065c39981411a7901ce37d86650952060c2fa8d05198e184c1c683151361008e39e80730ece18f40118777086a1d42011c767004601cc0e08dc709ea13e427884e90ec20be460986431b9e0f6c3b4876f0ee6350c2e38d2280e7267c3b84023933e1dc4011876700e61cf431e82090c861d543ad86d91c7a1d5a104c4a90dce1dda039c073061e1d9a039c67f0ecd008e4cf876d064611dc0398185004611a425286e7072e1c946e5871680471d2c011872080e70c8c23b899f0ece1db403987110e261c840c184d1036e268c23482fd0e46123c2fa8dcf198e10243ed407384120c8c23b800d00360e0c067899f0ece13e427480730e961d6405a84d105fa123c4d18dcf0ba61ea43d185c714c101ce104832308ee003400d876d06e61d9c262801f002a11a46f986c90cca1b5c39d84d1065a0bf4247817f06aa01cc2618dce85fb244c17e8d60865b17dc2fa874f0c721d32104c76d133e1d9c0db867d0e761d6423482091be50c8e1c1899f0ece1db400d8015080e0c8c0db867d01d60cb439d87130ea61d6405a83d908d612c45d3875b09861d5a196c00d00360e0c06783730632104c1ec80db065a28f454c86c7071602d43a286cf0e95104e388872109521b9c31e872486470e0c4cf84070eda0c6400d801509660c8c0cf80eb134e1c8438f83d716210c8e259899f0ece) (q (ReplayFast.packedGroup 6 0x440aa8ce28edb301c711475f8b0216da3a0c303077d1cb61bd85648e1305640bd46f79c5204c21b7c01b06dd1bb618a8c088da71bec33287088d83191436041b985f239ac0dc46c1856a246234bc58102ae0ff447780c9036a0a0462486c10d2d1b2e21a89688d8304cc0978d7b174216da34bcbe504dd18be0c18c708c1f06d460445a78aea1bda15ac90b056a190c62d891a88eb0fd470944398d9219ba0bfc315032e05fc60a43ef818231aa15ac63d123908a60598192837306e423a8cd10dda00e46c141d385f20dba0d7c2b5056e08a2095c2290a6e17aa072cc0903a501a6073872d035e0fc43c1812b00d203941f785a70da50fbe0988037025d0d5e3c182871a5604c20d7c72d036a2092095c0e707e2165469683030c6e0ba2034c72d00d204ac0d780e7185a1de20d7c1db03ae0b9c17482810afe09ba095c1d703b2048408d82150ebd01a6005872d01ce0fc42688069025604c413181af089e11643b6848b09360dd463240698da6039c1f880690b4e04ba0d7cdd305cd01a6369872d01ce0fbc360844908b2058c0ab876d091612741ba81af06121ddc3bf80690c1e1d7a034c5850f2e13ac65682f100d21d042fa8c8508561e3c3bd846707c2354431786cb08721a5c1ab83210ef91dde17187768d83039c0d58dd303621274184876d08ae1b02396c0e70f060fc414481bb026204bc01b872d01c91b4e07383f1079a1b4c24e8cda81cb039c0108caf1ae60392396c0e703761cb40ab830f03611cb66bb872c8f372be4571823b160d1e663cc878b049213a23ccc29d0542359a3cac2af16c91e464c889c7054e27523c6c9c913260a9c4eb478b94ce2ca41258b3c80ab139c02a4789838232fa3c3cd591aad1d0e390829d05421d0a3c1c31d0f050f2618d831d079200323c2c31b063a00341f883c9191e02b41e5478386361db40064777803236fa250c3e1094104a668481291be11dd600b800901a91cfe39f8aac8ee70ab45714771881639c23b7c4fb0bc6008414885c2825300ec094476d87e20f2a201c40318c51dae0a18c5d175e11f2158c2b70562170c645476982de352c6e64767802200140a747638eae02842024761828612bc5d88c5c845f0c4c310861f062a0b841728761045e1ab23b0cdbd00021d5c33d85190c4d1d6e01f80410b151d5623887548eaf00043ac875716051d660008af68eaf08ec56f422f845e36f4202c757080a2b7c1238a5e8eaf2b546108a548ae3180c2b84755897a2ffc18b8500886312f42184753807608145ea475184962d3a3a7c74f157a0a7c5ac474f855a0a8455c474b85420f165a98a7304962d7a118c231047a09145604231948a08fc525422f846208bc27283c48e930c5c60f45718ae21d163a2824d16411d16532824314d91d0e535823d164d1cfe38b823f156500d604c80351ca514be29785488e7b1cf4154829d157d1cf66c08aac8e77005c00480cc8e6f001c6ae473581422fba399c2a1138d1cc60b5872f80720522395c5230cf51c9e1218ac08e2f2aec55b8249155503f6138810901fa2a52300c6010b7218d237ccadb053a2c220e9cd1d02c606c41cb81d30b3902060e0808102e518fe450860d033e18fc38b88d28c7f2354467885f114612d462786f91816323446b863f11a11c5e46a84690b9231fc4674683851238e2042c46f010a100c6b24087810e05ca2b8c60316622d441208a788a13142438b86830ae11c9611980ad0462063c24f470d973a3802356c70d0d591c8e09b814e8e431c845b2829d16691c8615582a116511c7e53a82a114f51c6625a8c588e2f1424018832481db029c07647158e2a04040848a068e2b286407f8a8c8e272bfc50d810314b51c462d386348e1f044469446f58002297c57b824115bd1bae25d86ee8dcf12ec63e46d78a3e09a41d046d5847e03f4231868f8d1e09da354c4a91bc6064a1c8c48109061aa41c846d19a6e052a367c1ff000a328a2fcc63d0bf11afe2c080c9075d1ac63348c688d5f07e416046a7800e324234ec15b04520b0a34dc5170a2a307a04bc009012d1a060e0815b189117e62fc860505d119fe2388be8833712d40c1819b0dd513662088e62881b103426c89f8823306a408c81ca8cfb26744fd841713e919c6284854d071a15b2328c4950816122465b8be506ba0eba206c387081900d601a86728bb316a413744ab83520c3201acbe31b51009e01a89bf004e161c01a89bf095614ae207840b0a46187c2ec44ab8ca22792013c035137e07844ca8027130201041338d0d055a2792013c52b006a26fc220840b0896009c65b8be506db0fd41b64027804e276c4b981030a56278401a89bf03c226544ef84ab071a278c15684d713c914ae01a89bf03c22654220844f02f214ac3388207130200d44df8495091217f4326826913be0ec44f1838d102d19c6338829f13b919c62078411089a113c14d8c3b053114ae01a89bf0a32010413381ee83e3102c208844f088239420f0c40b082230f2013c035137e097c01a89bf0ce235c40f08973006a26fc3388d0f132a009c101820f13b22784029852b0cfa277c1a881f08cfb00d45ff89be8ce300d44df89e50ce219f401a8843137d19c60f08995006a26fc227844102f219c433ec20f0ca119c601a89bf08162f4c4ef84171031078601a89bf03c200d412f89be8cdb) (ReplayFast.packedGroup 6 0x1a6e5cb81c88cff3424099429582760a52066c037019a19ac3538538888b0574222466b801e33d2334c00905290f564ac83d512c5199e22781788ae714d45e5456f847208ca26fc56f09be15ca327c11b1a29130e020873b0985095e050825719e5128623384a08c970984679462d84720332308c48f07f517d62478cc282e30184387416982e205a422e45e397ce1b9c5f245dd89761a6a2b4c4730365157e37982be81b7036c42944af8c7e21a2075c0a701d612bc327406d804a01b2038c8851106221c038860a895f017c07542538abe094c676435d86ba2f9a242c51d195911f643b887907aa21d2049c037012511ae44c889307aa226a06dc7b901b621e2232c8990642224a21ecbf1093d10e61258a9e817302cc05c87fc87c72be4583823d14c10aee39f871704761c9a109c001154906fe01f80390d0502961098bd5008a05ca025c6110096010c11c822f05d9012e30886430c22029415d827d087a012c021862d07c6060421c85f5037e1b040a184650ed625b20dfc15b038211c462681bf0282239c23e866b0e0625ac4744439809610f430880a5057609f431683e30302070421c86c107fa1d8423580b11c8111ae0a184af08ca23a221cc15b08e206fc46543e38d022314460846b19de1b0419f88a884fb06ec604419b89ce22520aac1550de1029630886430c5a184421e804b008602940cd87a504fa0f8c35d893d08721b021f1c5f3030212143fd8c890ed61c043f186c10cd231340a0847c84fb10f4021862d0c2209f41f188c484fb012c2f9843d033617d402187a5014a18b430882bb07c609f43e643e384720e466eb82ec84fb230c2b48c890e0219a435c88a918ba33f436088c1189a0f8c0a0839108f9066e21e87dd087a247c02180a50c5a012c24284b50086184421e804b0576066c2f186c0833702cc23886d9189a05044c985dd0b920bc40cd8e6b04fa22e215dc43d11f5029621e80a50bea010c02586110c5a192c0c087a5033219ac38182bb12d61ffa15dc43d0096010c242891e814b012c21e86110c5a192c0c086670ffe1f8c15d86c109760292333c0430c2202cc33386bb0d81199e025843d0c2218b43258667087224f218bc47117fe0c5c019466780861214025464b836e22ba316c43d10551846486843d8c8a10f22f1c14308c9176653482a514fd13d65278a610dea0a941678a56896f04e46a944858b923144242443d89ea010a1a2c0b301721fb2179c0c10de205540ac83ee85cb10dc46b404b8096248213ec1b702ae310a025c6451221010e478827d0086012c33386c0809709f40258043096e176417289210bc611c417981c1141e31340a088d9087a23a2179c1810c220bcc1a246118fce254425a85f30b9218440528701097619a4634894a8bc70b94494893f0bba24f22ecc84f107a0bcc2ee82e5109912de16f827c8873060448f87dd0b92029431684bb0e021ac448b43458bba247a13ec04b1219070e14080c91809012e32080430c8a23e44888825121e09f40e189670c5a1c0435c8c5d00961f6a0e1c1c30fb109f60c0834504fa259c31687010cd231a4633891484fb12dc13e434583020d144b3862d0e0219a4633890a868b12e413ec181014906e616682d10579029625a85dd0b920bc431680590e02050460740438086190c1a28043808623c202cc47102b619fc61385e30b7a0af2021c991008606e4415890d115e056c0db82f9182a39ac6098d1d17e603940d88e0504fa07dc0e2891b010e01640528d5302de37ec0228bf1043e08dc2ec41c588e2373c02c41b99056264c486404380861a8c17481b91162360c0a085c9087106e60e2815b05f206e4325891a8d471914412404380860b7c35188ac80872094021880a9323264447d49939bae22ba4c8c64511f11abe2f486ae898712cc261498180f605ca4b9cd250259042e238810b18991e0e00680e70f0525ae2e4862c92d308e417347a581661e9248ec0d309762b22467c3fd0afa16da419c281019238e2418c831064220ca232c4650b8e10721a3c3c9068d222606088ce806b090c01a47458aa61d121aac02b06a9154e12585528ef3043c66a44139086104a302c6050ef11cd612c873488f7043423d40d784b6035a305c6c1111110de238843687db0fb4305458d8b2216342ca800d09f9246e00f8cc4868311541a0465b8cbe196a2eac51b0ba9121625a84849233034c20243798bd20de22eec5dd096a2ff21bcc4570bc632620c7c18f06f20ef20e1c1c31c211e4e0a28792922702c43a348e58afa235e1fa88a31cd1233e1fe8bdc8b1f163c115872c858f13342f482c691470de429c832b07ea051451443c1867a16141e048a185422bea37ec2c9183917162e286fc903300341f883c8902f1594655848b175a309a35fc3fd0d7d1fde656842e887325ac4554437828e0cd20d1ccc90346199421b84388c2b185436447ad9c422e5a1a9cd1f06a60e8c24086c90282120c18f86fb1c8e1842240c0b51a3e0e8c36484810d4a2e42070cbc1190d01a60708068827f051409f47ab888a01a2085c10b188d1ea616582cf05791e9e0458c468f4b02e43fd47a3803600823d0c0e71cd91e7e0ac807502f51e7622e853711c91076639841c8eff06d465f47118bce181418087108efb2e5c14c477b98560c0c22d8c948ef30c0c0c582dc8eef))))) (q (q (q (ReplayFast.packedGroup 6 0x74c31e894083a707044b08c4c80b312ec40087e505f6258402c41b780d222c4065818908e211a40cb41898312208a0d8cc5b107d065e63f85c50e7d025e008809682ff1b0435986c107b602d2072c4350eed032e19786c0816b01a4458408785562a6a034c08701ca18dc034890e810b13842c7827c80d30394065817f010a17e40c58e1d010e065c0e98069016a06c4238822883631e841918e1d0fc105fe0658087095205fc0728637036e0f7c26486c70d5608242568937010a065c2688471095205fc0db83df09921b1c35580870196134c07a80e50e820364104806903ba06c417c84ad04530b9c4984209836e032c0cb80e50c6e17e40c5840b010e134423f837106e6127c25d8c5712bd06c625683bb125d05fe00680cb010a065c238840b016a021c269817f0c6e2e543a087f30fde03647178c570d8e1f8423f86ab1c320f046e2417f8f2e0caa072c17f016b021426884a90196062c0728477032e08a41e185ff097a1dc41b881b11a3e0f9405a86c90d4a0e3c18f8209085506c606580e5032e08a407a83c303620b8c64e4229832e02140658629010e0e2c204876506a506c60438906832f021c197890a81cb18a406583a301ca065c0d880870d3212a426486c9010a11c4205818b02ae021c26887650036241c1c580b507aa17fc2e885cf0ee20dec27e82c711f106c6205862906ea37541c54197832e06c4043890b120e050c20d419781960e8c07283c30bfe03d40c584bf06ea1bbc22581f50afa0fac171874708520f2a072c0cb0746021c07a81970786039425e808509521324364866502ae06dc4828319028208a417188ec81cb021c48583a3010e03d407243c38c520e2a1d1c0cb0c52021404383dd0f421c741c583a3078630b43f043c38952021c04287a10fd6119c0c5871b00ae1fb41f084d50d9217fc2688771097a11c42058157078e0f0c22e83f70ba20de43f043f787aa0b8c38143dd810e1d940068087010a0d4c1d143d588e210b42808141063e327a18cc47108560c7c18c43a3810a032c1ea87a107450f563ed8e5d18010e8e0428977010e0e8c3ed80e5832e03921d1c087010a39b4737860f01b20bc44998479125d0e2e26980870c8d0cae19587f486a71f64195c157036a3332191c9490f421fd2173c4a906a506de043890882ff021c48840cb810e2404034c183010e12a403480cb02fe0b9c38d84db07461b240db878e85cf05fc0658069010e021426882f905ce0c8c0c183a312610c8e0bf80cb010e1344042806905f20b9c26d86c90cca060c25483a31836050438588dc85f311dc26283f509760cac612860907563894361891c819702140bf8471010e0be425484db0d92199431788ed0196060c0ab892f1a26306c1d18199126e050449880b1097a15fc2158747063e24cc18cc5930d410be60658069010e1f82065c08705ce12a426d86c90cca18bc476808502fe11c40c181b11a26306c0cc81410162243c25e857f08560c7c17c87470196311a17cc14112120c8c62342e7810e01a43ec4197924a256a034c0870eca02140da8069001a065c0e2c1571999065e0428977038a021c4858085036a01a4043890708d212a426983d5032d071604282c5010e1a5c17341b78cca258429c41b1810e24120cbcbb509a905fe0c1817f02860ad20bfc4a9032e300c15a40878c7a021a072c143186d021e04380851bae0394496864302fd039604388ff0c8603920bfcc5b125503962fb8c5711f9001600280110329021e04281b7182a055c17c81b1182639ac2548643038a1b045c986c90cca03940db815705f22fcc68e8e6b1bae05fc0a08177010e0e2c6fd4085810a209213ec1e509f9089e2a7846d044d074e20586ea810b18f4321808504fa20e2042c1d30316021461680d904fa1edc42883db09b6315c2e486c10d8e1b24241847f0be21c6420586ab0746050442484bb0a721bbc42383dd109509f662d882c83a7208c32181899a2620b2042c8250c7a2094042882080d30fc40c4845902ba01a20c4c0e703121eaa042c783051206ec32184a904fa35dc0428851107e1ce442581d308d2313c5d483f6810b190c13e8d77105206ec17c8c13051212a4394882d1046074c2f98319189e1b0438080850d9a35e4413471d8f061c723bbc63d124519c63648e2e8947129c2514609863a1df2262c4c50eed154e12585528b1f18242c74485849619c2086c6c11175024e086809285630e942424195832a0522138c4e5102d063e00c818e83fb0ac40fe411384e21e6203bc077022518e608286388efb10dc4514777886e23923b4c4110eed18ae01c876882fb18240be45538c56154a3b7c1b518ed13e627c876e8a130e34284476d87c21faa2fac58101920ff42fa476b8086191a3b0c31300450bae11c82ea87ef37cc6bc884907ee211a0e9c1bb03a51cfe6e48e228e4f11846d141dd83ba076c30287808e2f129c3b6470f803630c234cc3e707ca254a25ac4b50d3238ba251c4a31c5d1c0e1a288ec8de330b43be4185830a2202373c3ef07591aee0c088b68d73390c58782af15ad1ac649c8dab11691906056849e895b3864616858519010a4e14982dc883b12b420e463b8202041c4fe42ef820a28ea021c63b0c8a1904269804305dd1a8e2568cf6808708e4021887287af138c276858287ab0f541f083d712a9) (ReplayFast.packedGroup 6 0x1ce039860d032e0bb2039c0730d02070401486c10c1a05fc17a85c701ca0c641fe886b141e1e2472084b71bf5039603981c10c1a00a40bf86c10b8e118420e8141197e2172039c63d0c1a01cc05a80290d82036e0bf8b930d921bec40485c711b502d60cb839080e700a4306817f100602d431e80290d8218340bf85d70b8e1b6c0a0870b17261b245d984190df61b1c23088db0e2e1f1442d889308ca1adc1f3889b07d601ca05ac63d00521b04306817f17261b2437d85c711b621aa014c60d032e00a405a80591a2621ba05ac0db0052065c05a833f103d02d6014819710da18f401482f5032e02d440f40db8052065c46340b582b60edc238860d01b602d461440db98b60b9a05ac141016a0dd201ec4c301a500a6014860d033900a63768315032e00f45ff8029050a0bd430680db063a0dcc22384491bf60ecc1468de70ea6081c0a684bb0a960e8c2d5867e81b70bd40cb8471141e0c5c0b28cd0807b0c5401e80e500520a1417a863d0c1a065c06680db1bfe39ac6db84050eae1d8c16b82cf0f0a31546fd80ad0466130417c84e51bf21cd43fb40db9bfe39ac2d585990b52206410b821f03f2020c04786e30636064c2b384a70372388c058847b0eea1b241a386a50df6308c309889908d6332a066c0cd1b6e10143ab82d7059e37ec48e40cd8b5616642d483c9042e087c0fc80cc807b0c5417a802902b60edc2388a0f01ca39ac1428197007a24640ad847102ee051c00a87930c1a1b643b18020807b11c46688cfd02b61abc735860d0b56166469f83c90b4e00f4019848b01a61ee42a58cb3079a036c5468a39020e2a3a072c31501c90be620584bb018e38aa072c0e500520a1417a863d0c1a065c17c80f1863a065c14280f100021ab4395867b0a8a189a18ecbff05aa0b5c16783711bf610bc3538b8f046503c60cb8bff05ea0a142d58df11a1216642d483c9000e00ec10e813303f228d42a584bb01e2064a17cc40b0c1a0be46db84050eae0b5416b82cf014231546fd8233123a13946fc817d098212ec61787f685f339ac253860d0ace16ac2cc85a90792085c10f81f703f20334041808f0dc6064c2ea8337037230bc217845f1c461b2437d86d3184621220dcc023196604ba0c9ce6b081612ec2bc85750b4e2f041c540cd819a152c1678559146a31546fd85831c2a19aa066ce6b081612ec2bc8575019a169c5e0802306f60eda072c31505ea00a40ad8471141e0a140cb817719a2039418b81658ea612ec15c82cf0a9503960a080e502bf101418e875681cb159c7178615094500a642e8315005218f4191402981ca00a40cb815b08e202940bb81410c1a057c0588d030325057e17a8289032e10143b083d70b560b3c097859d057100a617a82890c1a065c25d83bb00520bd4144840b02be110c22384491bf606e43d4838f05a60c7a0afc4bb07fa0bd4735840b032e101c195845508b605940af82f907de37e471287250ec10cae20384bb07fa0a2417a8e6b0816065c1db8be9037e052468d8139057a114c2f480e10b4e17743ab832b0b6d0eee1fe8e6b0c1a056c2388d750f261e7c05286d900420fbc09780a70045039631e80e50647316c40e40e581ca0c540cb84710826034c30682db862633440ad817705ea065c2a58405059e15642d58c550572160c70a8da681cb0c5425d82f50c1a065c16c82db0892116c20982f91bf203945f48d3f0d4e326c11986f485b7183418982f5076e0b6425d840b001a0b6c6fd82b9057a2fa42f486ce85b70bd41db8e6b059e0b4c16d875703ce1ab216dc1971aaa169c6dd85e906450b6625d82f51cd6102c0cb815b08e2029469d86d9076e0b641728d3f18490b6617a815b076e33440bb8e6b032e39846f48e3308a617a415c8c9b0b4e1bd416d82d90c810e8e18a87a90002189a1c7c3150f521d5a1c5c28f076e0b741bdc4550e490dd662f8c56829b131c0a6437397fe0d4c246848f06e210bc35384b3171e04e471843719bf2379c6868d0705b90d4e5ff874886570b3c2b982b88647065c17683130f5206e43ab854b063f2e64011431d8142326a18dc467100d0b9e47b82e70fa90c6644984a511310bee1fe875e85f334dc69c815f05790b7e25d8032803f002400f81390abd0b1e3dd80690fc5074e02587c0832f190c3228196802b01ec384400d86360c7400a800c832f065c31e82df03a5065e0cb887a84fb012c433422991a601642574209918a032c42c41dd8cd210fa0e9c0590095065e16f8196836301a4025419d80b2065e4388d1310f9062643388651bda218a0c0c19d07ca0f843fc40e5851e10ea05ac6650ce1016602c80b50302016407241819206016668980691156344c065818908e2016403481811c5e249c3648665199205040cb82e70fbd065e3c4863e8303032c0c4847100b218f471786c90cca316c664894d030205040e08c4c831318f40d8418185ce1fa202cc63d032e240c0cb818900b2032c25d8c5b030212a426d8c57096a1b1c36486b711ea19944a78581122606620cbc63d1a26065c0c441b7853e2b5a0cbc4351245062603488ab00d2344c458405980b2240c0cb805903121f5c234866f0d9219940db8c5b0c7a24b20dbc1c11c9e032a0cbc0590196062423880690f9222cc50788a480b3032c0c4847108d212a40db84350cde065c364866500b2)) (q (ReplayFast.packedGroup 6 0x8e41a0419b8472066a119c23904650bee11c8d6e829b0bec0a64085810a0532061c0c30299129635f814c832f065c0a644a38bea053201ec2390079121e11c8db0874308e41d0447f84721d5223dc2391935070e0e1814c88e720cc0a6446d84723192094c239025111ae11c8d6c88cf08e461f446584721caa22fc23919e5116611c872488ab08e423d445384721cea21fc2390e1910f611c8dbc887708e43bc428385060532217c239108510ae11c85fc885308e4659442791de053220ec2390ba9106e11c867480df08e403744198472396220ac2391ae1104e11c867a815b08e4056440984723432203c5a50299100e11c8df0818b03140a643f7847236ca1f7c239191d0fae11c8cc087bf08e46aa43dd8472343a1edc239185d0f5e11c8bce87ab08e45f743cd84722f4a1e5c23917a10f2611c8560878f08e45c7426984d20532135c26b0299078e0f1814c83df08e40f7426584ca053212fc25f029909b6136814c84cf099c0a6425984b20532130c2610299098e131814c84b7096c0a6425584aa0532115c22b02990946128814c845b08b40a641eb847207aa145c23905150f0e2bb814c85030a040a643bd8b0205321bcc2390b0509be137814c83cb07940a643718af60532176c23905d909fe13f814c817f02fc0a640c9819205321a4cc9b0cbe1cdc25d80a286830474630415f832e057c0a642db86e22c8c1508b26845f0a8457141c5862a1d5a053c2db045d01d603a80a68037006c0e2408580360212061c01b01850cfe00d856885cb006c17240e18036038219bc01b06f1063e00d818e85e7006c1f74077803601da0a8c01b02a10a0e00d84e084fb006c3b74229803611ca0fcc01b0681071e00d84b08383006c2a1419580360ef202bc01b00ad031600d80c48313006c3794165803632820aac01b1a69035600d8c448197006c62040b7803613f2053c645014b012c43d407580ea002c006808198b620da03ac6451242002c00688388017002c03a8dd903b60cfc360800d0d8a1a043c481410c7a012c447889d113e059405b407580160a0c0e340299ad20a846ad400b8c7a191400580d504fa00a4065885e8017002c00d81c101020bcc0e080810d0601d41fe8289025e10dc0cb814d014a008c00d80a702aa07e206ac6450c8623a400688d48103020432282890382065c20186c10c7a06e40c440818512065404080a58382065c05240818382065c0a68763080a03545f78080832b07041448197080611c4321819501020cdc2178197033634fa0cac1970c86066c1e1822917160652114c63d001a012a0cac01b08e200640a28dd10c861914114830f003611c40e0879f0032051c371863d0512065c2018337028a0654321819b07ae17542f585ab0b3200cc37b84870916123431582dd069207e41e640d5832e05343b180d508090f0e3228867001a217a1e0c441089e05ea1bac01b0dcd017e0cb8374808f05240a580470a01008600d8455089e017c3718bc300410eee10b88c8876f072c043c08705521dca0dbc3b7055206da1dbcaa1053a2a6a043c08715510e46021839111c50e8e0838d8a87230ad435988a6871f0e3c39989d4871f0a7415589ec87170c540cb876102990dee14e82ab15010dd6011814c86a71e1c39e829d053e0d4a1b9c4d908790dc6155829d16b10d4e555823d14810d1e195823f048a1c7a190c32106560a7c2a98ab686571d445374321846208fc122829f14e90c7e190829f063d0c7618e82ad053e2dea191c32105422da4542823d16bd0c865b18a7f047a2d5a18fc23115750c7656782a1158d0c6e025885686330ab46b44317862e2aaa17cc2f9164d0c5e559824514810be65a4824514d50b9e4e089d1047e27120edc19703b50b8e4e1852d12f90b6e123824d16d20a945b1422f845e1764152824914e908be542824914f5044e089872083f72ce41508b4683b708bc0a641d98e861e1a00ec57f029900663b2800b862a0c4c0cb814d03b6075c3ab801b09ee0074005801909d613ec18781fb0626075c0ec85a9042e1d7216cc42707550976171814c8467342424e848f17fe36e20fcc01b03b633c2009c01300ea00140b941c78116383c0e0819705061e240458005038e10546f583a0800b006c0078004838f087461f8214837f0c4c0cb814d062a10120dcc0cb009506765948b35054e2ab20c9c25d186506064a38943064225120bfc3770aae0ea20b2c6b50dfe17cc351414d91d623b400688f081e3165432340e58bce056c15e40db8bd213bc16082bf0592380a069c25919d9033606681f91192065c11788c6819b17a40ad82c109de0afc1648e0300e502e60a380738c3e10b202cc28704290036321800d00b201ca006c643005220b400682f5005207043408e6b01720cfc507878902fe1b046fd87370e9a224414681951bda06fc44b40b980522332006c643001a01ce014887c801b00a40cb88f30c8600340148073050a2332039c06909a6071c06582f5032e01cc07880cc80e700a440d400d8052065c479864300e60c5414280cb08e20bd40cb8cd1001a05941a9400d819631340a38141050a0bd4238801519fa056c357802900d20edc7358793032e003401087630b5616642d380b90a9632cc3548347030101ce065831508e2065c20982d901a60b6a014c63d00e600a4360860d01b5) (ReplayFast.packedGroup 6 0x166415484d700ba337c1618200855309b4134825b00ca05bc2cc862900320b6c5f082a90a4e0a0a154c2a90aa2162437486851b2e026415aca67054229aa154cb3f05422d2a10bc16b039907fe26784cd12fe27041b089d3074616ac4e64187870e0fa2018c26504d20ef4073806504da29942d58b2d0b522cbc2cc8b330e421b945958031070e0d3204ac09500ca09a40c385a915b9061e0cb826504d2039c0c3816b042a23220c3c01d032e0ba402181c904b618140b7c01d0086061a04ac53b056901960ff80650a0a09a413682650e420dec017809502cf03d40ea409583fe007400c8043032e0254293828317c2191a04ac0e704d20994032853b0552087c01c821704da07fc1bd85051b1a19e434a853d069602540b3816f04d20e3c00e80190086065c6da86470a6e2f8414142a984ca09b4134806503fe1c841bd825b05b602642828d8d0ce62f8c6cb86790d2a0ef400e80190086065c47185ab0b32191c5f082830a4e14f41548b8305422dca154c10707c21f420ffc5990552039c26b80650a76007413482650086065c66f8647099e07fc10f82c31bc907fe02e81fe855309a4032853b05510bbe32382c39c320ba20e7c19705d101962d48065039e0a9416185ab17010b0e2d4826d00ca073c1528a8304ca2d9c12d8b5d020e362c2cc8b84839f01942d4825b04da2de453e8b550a1e00bc04c8b890ce62f8c6cb859916ed01962d480e7077a096c13682650dca0a7453e8b6d16aa019404c81cf0b3619cc67d8b7680cb2dc453e8b6d05862d8202ec01d0032019402e821f05de14dc3ce85b905050bbe21085d68587041c017851103a90ad613482a984ca065c1dd4281832e007417440e781ce007412d819700860ba4302864681ff019c69940e78b5600740cb80e705d103ee08080fb1405038e07f80e282172a5408482ee81cf09a4021819701ce07240db40e7850200740cb80e702b6135c0218d3f0bae16e408584711b2a1e7416183010c8d039e073826904da0994021819705260d2404586de8527010c0e581b6850309a42c5419d833a0a0455f82a515850a06151879484af0e4443042298d720df4554421389b20e3a108c5bf1c0507d60cb8417056a25920f9cb1905562b6a0f5c1eb15620ab45a341eb85520aac56640f995fe296c07c8a8e838f2dfc5a182a516d5070e24b896f05b906f66e183e50ed906ee35982b4835b010c4ae4165882613940694161850e098c000825704c600040db82cf087905361568212826330ec15f41118aae14741bc40f7828a1e8a073c1971191038e07e8a9501ee29da06fc17d08b1016e1e28b69048a29ea024c4ed06ee0592007c1d707fa012402d819705020ef425181c30192071c0de812d01be038c0078211067e0534319864681c7016c08840df80b618dc0d8819710e5016e30c83fd00b615f402480df038e12fc0fa83a906ee18dc0f784e30a32165c46740df8afa0ff414383cd03ce0eb202dc3fd00b60a1c1e680df01c6396c26e861081c7016c14383cd0b5a38d206fc05b050e0f341fe81d702c205742d6837480b701241fe81d701be06ec222812f0262016c07340df835a07ac06f400f87fa075c0078017018222241ba812d0976038a0f5c1bd07f211240f540e787fa01240e381d701ce06ac1e683990c2107ae02483fd037a07cc1f984b9035616645f283fa80b7016c17941ad8092075c1fe81c7035a039c0dd81bd01bf037c32340e787fa04bc06080e6838f010401d812c835b0e640f585190b6d039e222835681bf037c0eb80c7038e13c2071c08f17c9037e1fe8049096a04ba024c0e7097e01241de84b500920ef407383a70a3e0ff406f8287096204ca06fc0e700920e9c1de851f07fa121c2d681328093039c25f80e307fa01240eb84f105da18640dd8d1906e9012607384bb097e12e4247848d01be038c0eb81970502109c024852517ca1e8c0888475080e06a432381d7052616320c3c1970c8d039e0d680e70223193421340e7835a08a40048399030e104407383fd03ae13441e681eb075a05fc2718519021e04442db84bd06dd0e6628f81eb077908a606f80e307fa075c3d182f300920eb42d683fd035a075c07182f301be1e8c024803b084e0eb42be8599095a0ddc2578133037a06ec0d4864707d618d20d6c0df01c60ff40eb8399035a1e8c0248374835b075c1cc828707fa06b42db85410a3212941bb80b7093a126c108847501be038c00481ef084e11cc5f281b503520a4c0cb849b0b9e13e4417420b8a82382a0d6c3fd04160e6414380df01c6075c252849d035a078c11487a30982150429a859108f2347403b821c88f3065c07380d905e206a402184070362222c441888708f22232260c39907fa082c252849d035a07940f1849b03ae0ff410580b701ce165c06f80e30f4618dc3198293832e0ba412a8292835b039c07183fd03ae18641d683750826043c0ae84e3035a12f63198596894b0ff425286190751082e06f80e30aba156c1054399877a147c1cc84b1807607ba1ccc0e30962037c1de83fd050e15f4260820b073212f2260c3bd07fa0a1c2be83a7097b04cc25ac1bb09e1082e268820b095b075c3d182f3095912c61de851f07fa07bc257c49b091a0104256c04907550d36281834d0a5217ea1a4c12f1b5e04b2031c0630f4508e611c83488683))) (q (q (ReplayFast.packedGroup 6 0x17e18980c7014a017a063c0a5032e0f7c20182850076031c2a5813302520fc46e040c78c86065c20180090a3e066c1bc82ed0aaa0bdc0c58c0905f902966848643003a0bb46a4800b07b6029416780d70b1502966848022807f146c69f8cd91732066a011c197062a1d84052800b00460c5418981971b761e6c043803f029204e41508002814b008c0528315032e0e2c6a48453074e0e94043847b1aa600cc3534023832e076c17680a50b560c5418783130a36350426b85d719be00d406f80e305ba12740c68023018e0b641a940c7892611ac0db4023832e002c01181b7018e0522052c313038a065a041c043014900de01b803f02e501de041807706dd01262728048803f005c00f40e5841222fa00dc1b50035038e00c815481c315c413740df883a0072060c20b0b2d02f6051845e816303e40588a39020e2a32058c1010cb9013605880bd009a03ec50440b181c6042a056c283016e15142db409f941608f44ff404d809a03f405e408193d60a7c4ce406d80da119420483dd0c3e379c2eb8df909e20bb404f841d086e0cd431e808105ea37ea040c0430101027e003856f063d020641c8081106901b63e1806d0a46159c1ee84650642076c6f3406d8c3e10240038df90add013e2208666809b03f431d40358c4a107425d85d68063062c4b4402f84723522015c93500d221fa002c7f100d21ef2001c0030b1600bc002802b006200d408d8ad68063013c018802b000a00bc00180430b160e3c0ec878b009a0b2c56b84290d361cc2026c5d3009a0baa018c003000a00c42c5404d8796186a018c16b15ad00ae001803100060014015812715ad00ae00280030b162b5c0218216800b000c0158031009a00ac001800503f6288c017858b09e225a42ff806d097e038411c8d5f015a0eba036cd4901ca04141a287bf071216b459e404d80560384015800315ae0484144802f09e2357c311802f12d213c42ff838f013d00ae001800503f6288c0178b410b160e3c390804d00da1d6c0158d5b0e6a013c2788969097e17fc04fc2cb013b0b5406f404f80060c5456b402b805602741ed402b87060e9459b850d00560d3c192869f0cae013c549843b15ad026e0cc873480db07643c5842902590136001800503f6288c3908109005e2d042c5838f006a03940ec878b0ba601340368b371a16108c310811080db0e1c31c821f0fa101362e9802502120e0c2be82ed05ae0e5459b850d069e0c940c3869f076a195c0368d31009a03b4549403588f6352439b86a70142309416f82b11ab50016001838f0b1600bc00285b50b561e2a002c019006a0494091800501361cd41ed8d5b013b002c32d409b824a03041ce8393073e0bcc6ad81370792127a01ac47b1a921cdc353839b05bd00c61888ad6805f00bc072800304b20b6c1318721168200c459e85070b1600d427f869104e900d60188b3d032e2e6c01a860d01ea0ba413b82c504461a3201ac031167a153c0cb80430ada0e0c04e8a930daa03c2017c003168200bc0018031167a00d416d80990a9e02c4137809b1b2e168c59f409b9682141c2c586870d162f6427f856d0652026a01ac00300622cf40cb8b410086162c1288721006a2cfc2f68b3b013e13fc348827901ea040c078cad7042e288a04fc54d1682141c2c5856d090a026e1c18389166e0c9c0fd403580062d042cf802f8bda2cea001c00301ca035401884e9053a0aac2c5802f16ca094416d8031006a13a2017c02f0a16065c04d81d50086040c58782171459026e285802f02cd000e06a803109d2065c14e82ab0086162c13182590eb61c8416d800301360ba4162809f01ea03c454b810f161d03c63478220813f02745c3809f01e22a5c35381570daa06ac0b58a2c81370aac14e80d5006213a4131872104b20b6c001856b0a161b743708be30cee118c6c78a971a9a28b2001c0d5006213a412c82db0a9e142c0cb838300060ba4306809b0c39000e1c1803109d2096416d854f0a160b142b682270dc2000c33b8a2481e3072c58740d5853a0aac1c780d50eb603c4390824904762dec5ac81930333174c13982d7173103c614e82ab01e20c4458740f185560a742c580d50eb6106c54b838f09e225a42ff80e109d2090c5ac862301420b5439a825300de0d0424f839316fa2dbc516835516e9035614e82ab01ca03541268b6501c22dea073c0e705560a744f740e793ae0a844e440e586f60ad2070c621003a13c418880e105560a7458740e1862203841508ad681c30c4457140d5848e0dea04dc6dd0dc22f8c33b8b8900060892033c043032e1834323819710e6172435e84830c1a065c04d84a71a5e019c412409b832e23e2033c19705d2010c70c80f1121638642c28069032e019c48488ad01361f62033c30101ca102c2388dc50f2638642c887110b3e16142f384cf01c2019c38885e706023864267801d00320a3c16780e70b19019e19e8019032e02c413380bf018a066406a80670cc6086435588df07722372073c4710816056c13781e50f3a0b02070c4710816007400c84a305ca109c25d83330d3a0a3c070405d934a0a744d7401d832e0074140801907860dc402e80e70ed505be0d8887281cf032c70f409588e200cc3838c2680cb058c14a405d80620b2414040318b5205bc0cb826504da09a412d801d00ca025401881ff01ce) (ReplayFast.packedGroup 6 0x56c15c8dfd057e0bc419b815104e232ac029806b8c16172c0384053809606c40d180d8805b060c01688bb17262eac633402d8d661b2a012c105004a03b430f801d063a099c07e860d04be16bc085810f020e0e2413d864909bd00960828255014a010c162825d004a28c432a85bb0c8e16bc2cf84cf0c0a180409382f1059a0b14012825d0bae181c12f82670b0e0064021882f11a205cc65c8471027e078c2a381cb08ba0d240a98021097621fc0218931116a24d4250892e804b099c00e825501fa0c743a780991c7e1a1c3448be30ca62f6c016801d063a09543a7854f04ce03f404c825f0b0e042c01282a1141a040c6c4402587b2009408180bb07060e241c683ff06ba2b2a016c2550e9e099c07e8099003a0c7412f85870cb200b408582ad053e28b45b781030c9a01ac1038053169904160528113083213c423381ef082601b4310800701f208d408c40a58226065c0ed831301da16a405282cf0262119c20980f980da03e4082413183b603b4167802281a70c6415d40a58b520c4c0cb80a5146201b4279813101a6008a098c19700da06fa052c5a90626065c08980a508ce104c08cc31d01fa092c08540fd81fa05d2089c5190a2614542d881190262065c0ed830f01da008c167858b022637ec39a875b01421774316800b029505260e481548263046409888730a2e14540a4859f024e18dc218804b037603620a4c11910e606c418285f90b3e3372098c873023216c428a85130a32139c021814902620724094815581aa2b8c14e80e7000504c60b181b11952179c0984149828221cc08c85170a2a139c27280190b3e07042a281270c4618dc019804b03621c9c20088a6826f010c0e480868263380c5c687a901c104a670182cf171a0382093c04305dd02960cb831501490496417808b0066085408ec767040104662d885190a2a139c08c8b8b0a2e144c272854511a2065c089811d146e354c08fc00b05be352208ec197002e15bc01141198a2a1464273858b052e0b3c2a2802311a1045602181cb0df104461788043121a21cc0d188ac821f0ffc15682a1158904360bc8c470529035615582a101a9042e08582ad053e2d92085cac305422afa082c05b055a08c455b410186461c7c11f874b065503f6156829f150103e603680f901fa08c411f82ad150903f603680f9078a0ab452140f9847a092c07c40d9808622f442a832f0219035e07e80e103ee30b438880e10c060c4427881170fb2036402185b50c46035c3a38e65075d03f6070831112d103e65af82ad1576119c6ef8b5a81e329cc1218a84815702ac5e2407380e61f1204ec2cb059e0272076c2ed039d038e223845706ce31ea002c0c70009037e24581e881af06c444586611109015e00c8043037a031c02b86990359031e71d83e712ad02be1b9843e812301cc3fa408f80e61f3a040c0730fa501fe02687d880e701fc0398081001a1ed2040c7b300e701fc040808f012201cc05782e10fc902be03f808f01221f84039c069001a1f2c3f986b30fb6136c364866519920504039409198b601fa047c07f0f7a00343dd40818102010c04782c70f8d023e047808100fe10d43dd408f8fbe02063ec800d00ff010c31481d280f3102c03f86c100f20204047820d023a38cc325408f810201040478121008607c40e6408f80fe0f0420580c6810316b403f840b00f22f94205849509120ec448a85b5081a26144c48385130d01fe2d6840b082230f40478081081601e45f2840f08221134227825f00fe39540858299004e0b041228203130a25d420a84171315023e040840b00f22f942078411089a113c0f0867d17ae0a6409882030a41020604789eb04be020415083dd13f5023e04780910406093c013825f085e148412280f88123102c2088c3d1cae1254244840b00f22f9404783b104be013c226844f057e1064205807917ca0244057829f106227a2057c40b00f22f944cc899b12e20e341a8893a8123102c03c8be510622612047c65f04c20104205807917ca01fc204867c80ff010c0f38e5702c2013c188866c80f301e43268079081632dc225844100fe083c106836c80ff023c2058079196e075c30c8267003a01fc328821c80ff1254208848906be01fc06183ae811f102c03c8cb708961104103820506d901e606b80e303c203b401d80790812100c03ec10101fa25d4156898a80f3075c06b80ed0076112c220858706ca095403c80270a56010c0cb81e10696126424b8495081e1044226844f01e2023c0f684e3012201f43d180af01be046416e82990b3a04c206fc04301bd01e624c8495082201e408a80af0f4502460cb8104811f065c048808f020b073406f40ed8882112c1b5851906ce075c082801d04aa03b2078c01d032e103c20882e90536183407880f501f2153c284410b85921362082c547085504064ce82ad13f503f612580fb932e0ab44f340f992ea262c153898281eb26744fd82a713d503c64fb8999054e27a2076c5a10a7e2f1a071c44b0882395c1b585b306cd035e020844b0882035c1b585471bc1035e06b844b0882161c1b2811f1a92099a06fc40b136626ec0fa898c81af0fd424a844b091211041d483ab06ce0d941fb826a818f1b04420405f862a065c02f85590c860de428f851b018d03564e48002818f065c17682cf014b017406a822f0005)) (q (ReplayFast.packedGroup 6 0x18840018007014a044c02185af0b3e16c401c8139052202240f580490a9231ec04b85310a6605cc6fa81cb03520f3c0024049814a001c00186210c4616c401c8139011204ec10980190086070402b83ed02ee01640e582b30f5900e61098969053613bc27985bf00aa015c026804900b200e45db8da106b200cc39b84b700cb08dc137403980720d8c0684059977205dc1ad8da102d10126024808880af03cc23b8088809303cc368401f815609ba009c6230c42000c00380a50226006429d80130c6e151c2d785b10a8237fc02b89690426007c032808b085a1dfc3d38cb9088636740298059053602dc09e8049192e01aa02ccdff09e60a44062805880cb20140d88136803f37fc00c81391c06007c06284f3011601664b9826e80af006412e82cf08660a3406980e1025212dc1798094803f09fc5c68e030d4e37dc1374013814a205431b86170c4618840018007014a044c00c85af0b3e16c4009825d059e0b4421980d301c2197c25b8033019a01bc05b84910ac9004e00c853b12d2004c02a854918f60a6c29980cd001237d419c8427061a06c413e806a8027084c4b4815b065a03cc6248977011a084463c801304de04b42558d910581004e0ad832d042204e44bb8969003212dc06280650685000e00380a50226006402180130c42187c3118617071e039c00f80570b6203843ad80a30b5e167c02c80730192234403f872d01aa000c14e8d93168d01ce070858b170e32ac039407f82a2062415f85c30a6602da039c01911a220540a8815b057e07f415e4059802618dc2cf85af0c2e001c30f838f01ce188c00f86210b620384051858b014a044c00c80430a8e150402c8b87195602dc2e184570bb60354001829d0122031c5a340598a82151c00986370b3e16bc30f801f000e18842d880e100ae09742c586170c46029408980190192037402c80b70b860544092405981c213cc396815501920e3c07380a30c9e085402c80ff0362201202cc0e7071e162c03f809502da06d4042812b056e36740e3805308f9015e009861f000e007c31085b10051007e00380130c3e039c1c786170c46029400f8025813a25a200fc0070026187c30b8623014a044c00c825d00ae01cc2e1801f004a016405b40258a8214cc15c88d0803f01cc2e1825d0b16006418480ad016e14cc06d801f1bfa009401080ba815b039c1c78563015a0c32039c25d01ce0e3c00c8073061205442b18307015b127c0d3815480e70974073801900b2054443f81b100e50166073838f0b16158c116849f02de385a02bc63700270294089801900860ba427886470b3e17e4009822b0596032c31a4013814a0ba402186470b3e38642fc85af09e200742d880070226006430280e101de334c16680d91462195441785d70bf2133c278801908e204fc02b80bf01920314009864f02b20d0c056805900a9015e2eb847105d200641498115084a1f6424f80a30662182402b40138032004c06240ff80860522079c47708de052a077c63101960b7424e81a081b3162c0a082e90c0a044466940bb808e04da026c13b009a0a540ad8046815b03fc22e408980860734043408581ce366c185807280ff00643ad81f880e71ac406a8003053a2d12038c043039626f415589a480cb0c346ce89cb055627c2026c58b052a01940ad8136804b055c519402182ba055c368401b85322e2c09d832d026d001e00d864d004204142c380a50226010c2d7859f01c6001c12e82c919a6191a003c5870036044c3268105004216bc071826718a600946be80090b820114003825f01da077426c829b0c4618dc0ad84f300aa022423b8c7906ce0e04228849f03221c140d281b10099009600d80a51029006e02180a5004a151c038810503c6081c010825f04ce00742c386470c3e188c12e85af00fe06c400d8805188e05cc3bf83b30352013602680728037058c00c81390966053c1cb801b006611c403985e302f603bc026407f8086029401281050c8e09740388207004201fc09c82110966056c470407f8086029401281050c8e0974311861f00e2081c042807f184d0216082825f04ce010c05280250b5e161c04281c90266191c12e854717ca314c056804b005a25140488181090102b602181c902661ebc38980a9837a2212042c043014a161c01281050c8e09740388207188e01fe18683b280e3008401281050b0e0294021864704ba3074417810d08e2018c358887f00a7012c0298143005a251a031c1b110fd00962cf80210b0e029431b82e9024e0b24669844708b617845c58179105d0086082825f04ce09542c380a5022600640218025008a35f46a5807105d2365432385af0b3e151c2a0870f0c0a049c41780851462181c2eb8df90c0211c42128145059a065403f80210152018c22e407f869201fa042c2550c0a0064387804504be099c00e8be1015a02140d08cab01be12741bf809505ba053c3188769012a05b43b3813301e601fa04cc043115a24142f7890c80e3041430b861f004a01146be82070226007412a80a5003201c4259814b026a167c2a3882f1bfa0afc138815080e3041430b861f004a01146be82070226050400e8255014a16bc2cf86370a8e01c404c804b036211a420088b48133044c052810504aa007401280451afa081c30f86170b5e167c31b854710fe01c60a080190a76) (q (ReplayFast.packedGroup 6 0x2a9c04f80111b15004e0438d41036d000600483150626065c0008131036d0006036802117be0004009402180422aa414f8b0e80430a841568aa0803f006c00e824b14ae0a84530401d961a0a8458f401b91422c1a008c10902062922007c00501d90026002890f0086243400284f100cd001600281db10e5001600d800504ba076c00486370096004442240098c6e001412e81db0c3e003c02584a9000a09740ed80090bbd003e0a08143085a003a00dc6370361004641d84351019003e021860b128e2594034802c800b0084002801103b6188430b86230c3e006c0078d6901c2034c0148037003a0aac173806e801f008400286210c3e009c007801f096604e400b401f88fe312c00bc0250645003e01383a109c6187c311861903b625a40228017003e10bc001862100220014010801b0c2e010c23d83d5003a048c08d86ef07520b7400783690922072410e847f02da06bc08e40278c3e188c31081db00220014010801b0c2e010c07c82fb08260104272800f03960724091811b0996028c23682330dde18dc0028621000603042db400f80821344051846d001e117a00dc0270056077c00d81e1081e11044b4804305f6010421d802f047e03d4164896f0de2072c3d381c8805f078407d402b804e03846b4865f05760abc4e7823f1385008600281db0c42187c0108969059e00ac32f81e1014e0b8a015c1db0042185c311861f009201344b440218042187c310800517be04640b28021800a076c31086170c46187c4b482cf033a00cc12487910f1a0272002c01103b625a401c8005022e06d4616882e800b000c30f862103b6004401c80210c46185c01780051cae00c44b48043039a0a2c23f820300560c0c17f80628057055c02182dd189605e41d9802a800b00c44b48043000a0aac06a82ad05920c5c09c8731008e0a2c027821b01ae070a023c117036a06cc2248046809f13440e6828b077e055c0b6821b00c2035c699402f806213444b48043024235240e6828b005e01441e883bf08aa086c02786ef02e1014603c80bc8043076c01c803109a225a430b86230c3e008403c809c80430b2c16784d1071e162c0be83d703661124010403980a200e40ed825680a3187c0ed80430022072421681410c6e21cc0418cff1159013616780e7013900e600881db00860a1c0e54025868e0404150824b00b500460ed896900a200e4310861f0022006c03c89a080370b8c0f0807c8023014400d862100220004012840500930f1c0244025809a0b3c30b86230c3e0092008c04d059e185c311861f00220096012809c8023013400880390c2e188c04e89a5050e10ba028c1db12d2188c30b801b0072000402889a1134a0272028c01b02ca0002012c9af131e0a9c4de40118036187c00880250002028423d845f0451009600880390036185c311800117be0b3c5f689a507960dca008c01b03b6187c00880251cae00045ef805101fa05cc3ec80b3100901461e380010093005c2b7402583b600e400d86170c4600044d089a50049004631084050092187c31186170c42006c01c8011078e01344bc897b08b10136000801a8093187c31186170c42006c01c8011009200041e3824b135a26ac22c40498c421012008c011080a092c0008bdf08722c1c1538afa802300440008bdf14c2295c1538a3e802329ac4bf82e30e8a2904153801114cd00e600d824303b618844b480490036090c31087590072076c4b486170c46187c0ef82290cbe02744de82a5135d012616787588073076c4b4801b049a077c310861f09e900de1688968806700cc01b8b7b05462b3a01bc2af054a2b1a019cb4915660a9c59e401f9a3600cc391401b8036076c31086170c46187c58f89b7136a2b7c15782a5154a2c3400f86f5014612dc00e83d512d2107c349401f83b60b3c4b4401d896e00cc5c6401b8c42188c30f8b1f0c320ab41508aa5161a011409c8050802f1a9c23f87368027053458f4011859e0f2c05740098012060c35d4009830a2152003c14701ed001617c80f1048209345af4003800600142de8a30800b000c00380a502260064021800505d216c4278864705a60b3c164801d0b5e167c267826f1c3218d44b7844708b617842f280cb1b3e2e2c0d080df06ee0dfc008800917d20cec0678201002614bc071801b065a024c3bd4013803208540458077026d001600180a5000a004c00b81410dfa3074468882f10fe151c7378098802f18840018007002e097416785b101a5005e0028007014a18dc43f81b10d6204dc21680528027000c0028007014a004c60e863700c6010c1db4013814a001c01c86170c42005c00140058c2e18840018007014a004c01c8005002f097416785b101a600bc0704005800a151c0028007042602944b480130072185c311862100060064021801709e60a442d785b10c6e012400f87a3006e07340e580b9036208dc13780c3096e02a40f5401f8146007a01cc4d100e100de0248019006e1e8c05c80390112324c0d881f3012203a438a404983ee085403d81d1011100e605c8804806f25a401c80370296022201bc03700c900e600c814f0f4626040444017800a001c10980a512d2004c00181131c060a6c044842d002e002409e8339010e185c3118621000e029408980191b42127c2d78541016e16c40bf8563019e09ba002c0130c46) (ReplayFast.packedGroup 4 0x483150626065c002863d0006186403680010dae001c03a847b1a921a9c16f8736800f01b43568bdf003d000e00180090c7a0c541898005000201d40af40038012000c0cf8023000a0c4c18a863d00be16ac2ba85d3001a03b416b82cf001615e40cb80190002055402e84d70bae10942108cdf177600fc377818f01d6001c0588080801b00242d58023062a0c4c002800101da0b3c0a5840b001a017404d400d832e10a409780b10f61000e004830f062a0c4c00280030002003c00680111a3a02d4604872f043e204a008c0090c7a010c18d8011000a203c62d88108023002400280010282003c00a804306260c5418d80130816002c006802305ae0b3c0cb815500ba057c01a8df908b100360048001061e0c540cb800500860e84273801700222e2c006863d0635005e68e80b5096500460048313032e01b430c8001028200140218011002a0c6c009811f032e01d401e40158c7a0022009c0430d8203940dc84610b9a17cc42d4011800600240cb831300da000436b8017062a18f400885b707de04bc058808e8023002418983150c7a00041e98010800f001c23880148023010c18d819700da1b5c0a0801d0036092c35488528003002418a8313032e001400085ab0b32004c0368d090806008401d8bdf07c60ab454f8a3f153a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19697 : (runProg 6 (evenMask 217) (s19697,get4 s19697 0) p19697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h26 h28 h30 h60 h64 h78 h87 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u90 := (R u26 Z1307 26)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u26 Z1417 26) 28) 60)
  have u32 := (R u60 (R u28 (R u26 Z1426 26) 28) 60)
  have u20 := (R u60 (R u28 (R u26 Z1428 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1429 26) 28) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s19697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4903,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z988 u87 87),(R Z6715 u16 16),(R Z988 u87 87),(R Z988 u87 87)⟩,Z2093,(R u109 Z3143 109)⟩,⟨⟨Z178,(R (R Z5138 u32 32) u78 78),Z178,Z178⟩,⟨(R u120 Z1243 120),Z6990,(R u120 Z1243 120),(R u120 Z1243 120)⟩,(R u45 Z2310 45),Z3506⟩,⟨⟨Z363,(R (R (R Z5532 u23 23) u32 32) u87 87),Z363,Z363⟩,⟨Z1611,(R Z7338 u16 16),Z1611,Z1611⟩,(R u49 Z2523 49),Z3878⟩,⟨⟨(R u45 Z622 45),Z6050,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1939,Z7835,Z1939,Z1939⟩,(R u120 Z2776 120),(R Z4514 u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4967 u12 12) u23 23) u27 27) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1063 u23 23),(R Z6777 u16 16),(R Z1063 u23 23),(R Z1063 u23 23)⟩,Z2197,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5194 u20 20) u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z7177 u16 16),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,Z2329,Z3653⟩,⟨⟨Z393,(R (R Z5580 u23 23) u87 87),Z393,Z393⟩,⟨Z1742,Z7411,Z1742,Z1742⟩,(R u113 Z2556 113),Z4032⟩,⟨⟨(R Z746 u16 16),(R Z6234 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1986,(R u120 Z2872 120),Z4644⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5015 u12 12) u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,Z6902,Z1101,Z1101⟩,(R u107 Z2226 107),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z277,Z5280,Z277,Z277⟩,⟨(R Z1411 u92 92),Z7234,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R Z2381 u78 78),Z3735⟩,⟨⟨Z459,(R Z5707 u27 27),Z459,Z459⟩,⟨(R u107 Z1815 107),Z7442,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u120 Z2661 120),(R (R Z4150 u32 32) u78 78)⟩,⟨⟨Z820,Z6300,Z820,Z820⟩,Z2022,(R u113 Z2937 113),(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5078 u20 20) u32 32) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,(R Z6930 u16 16),Z1133,Z1133⟩,(R u43 Z2243 43),Z3399⟩,⟨⟨Z330,(R (R Z5376 u20 20) u32 32),Z330,Z330⟩,⟨(R u94 Z1549 94),(R Z7304 u16 16),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u49 Z2505 49),Z3813⟩,⟨⟨(R u107 Z556 107),(R Z5768 u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1877,Z7638,Z1877,Z1877⟩,(R u113 Z2725 113),(R (R (R Z4376 u23 23) u27 27) u87 87)⟩,⟨⟨(R Z906 u20 20),Z6430,(R Z906 u20 20),(R Z906 u20 20)⟩,Z2060,(R u107 Z3037 107),(R (R Z4839 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4920 u12 12) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1021,Z6736,Z1021,Z1021⟩,(R u45 (R u43 Z2103 43) 45),(R u109 Z3151 109)⟩,⟨⟨Z182,(R (R Z5151 u32 32) u78 78),Z182,Z182⟩,⟨(R u120 Z1247 120),(R Z7054 u16 16),(R u120 Z1247 120),(R u120 Z1247 120)⟩,(R u109 Z2314 109),Z3524⟩,⟨⟨Z372,(R (R (R Z5544 u23 23) u32 32) u87 87),Z372,Z372⟩,⟨(R Z1620 u87 87),(R Z7347 u16 16),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u49 Z2528 49),Z3882⟩,⟨⟨(R u109 Z659 109),Z6086,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1959,(R (R Z2809 u23 23) u56 56),Z4536⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4972 u12 12) u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1068 u23 23),Z6823,(R Z1068 u23 23),(R Z1068 u23 23)⟩,Z2202,Z3211⟩,⟨⟨(R u65 Z233 65),(R Z5203 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z7186 u16 16),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,(R u45 Z2333 45),Z3677⟩,⟨⟨Z400,(R Z5658 u27 27),Z400,Z400⟩,⟨Z1756,Z7423,Z1756,Z1756⟩,(R u49 Z2576 49),(R (R (R Z4066 u12 12) u23 23) u87 87)⟩,⟨⟨Z758,(R Z6244 u16 16),Z758,Z758⟩,Z1990,(R u128 (R u120 Z2877 120) 128),Z4704⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5035 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z6911,Z1108,Z1108⟩,(R u107 Z2230 107),Z3318⟩,⟨⟨Z289,(R (R (R (R Z5330 u20 20) u23 23) u32 32) u87 87),Z289,Z289⟩,⟨(R u94 Z1493 94),Z7246,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u45 (R u43 Z2395 43) 45),Z3759⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5716 u32 32),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1833,Z7484,Z1833,Z1833⟩,(R Z2678 u124 124),(R Z4168 u78 78)⟩,⟨⟨(R Z826 u78 78),Z6308,(R Z826 u78 78),(R Z826 u78 78)⟩,Z2043,(R u60 (R u26 Z2959 26) 60),Z4773⟩⟩,⟨⟨⟨Z141,(R (R Z5086 u20 20) u78 78),Z141,Z141⟩,⟨(R u94 Z1139 94),Z6942,(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u60 (R u43 Z2248 43) 60),Z3456⟩,⟨⟨(R Z347 u87 87),(R Z5410 u20 20),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),(R Z7316 u16 16),(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,(R u113 Z2509 113),Z3820⟩,⟨⟨Z596,(R Z5778 u32 32),Z596,Z596⟩,⟨Z1886,Z7683,Z1886,Z1886⟩,Z2754,(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R Z931 u90 90),Z6506,(R Z931 u90 90),(R Z931 u90 90)⟩,(R Z2072 u56 56),(R u107 Z3045 107),Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4936 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z6762,Z1031,Z1031⟩,(R u109 (R u107 Z2141 107) 109),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z187,(R Z5163 u78 78),Z187,Z187⟩,⟨Z1296,(R Z7066 u16 16),Z1296,Z1296⟩,(R u109 Z2319 109),Z3551⟩,⟨⟨Z382,(R (R (R Z5550 u23 23) u32 32) u87 87),Z382,Z382⟩,⟨(R u94 Z1665 94),(R Z7377 u16 16),(R u94 Z1665 94),(R u94 Z1665 94)⟩,(R u49 Z2532 49),(R Z3980 u78 78)⟩,⟨⟨(R Z665 u78 78),Z6174,(R Z665 u78 78),(R Z665 u78 78)⟩,Z1967,(R u120 Z2818 120),(R Z4560 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4993 u12 12) u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1090 u87 87),Z6869,(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z2206,(R u128 Z3244 128)⟩,⟨⟨Z247,(R (R Z5233 u23 23) u87 87),Z247,Z247⟩,⟨Z1397,Z7196,Z1397,Z1397⟩,(R u45 Z2337 45),Z3691⟩,⟨⟨Z404,(R (R Z5664 u27 27) u32 32),Z404,Z404⟩,⟨Z1772,Z7430,Z1772,Z1772⟩,(R u113 Z2604 113),(R (R Z4084 u12 12) u32 32)⟩,⟨⟨Z775,(R Z6265 u16 16),Z775,Z775⟩,Z1994,(R u128 (R u120 Z2884 120) 128),(R (R (R Z4737 u12 12) u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5056 u12 12),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 Z1123 94),(R Z6918 u16 16),(R u94 Z1123 94),(R u94 Z1123 94)⟩,(R u107 Z2235 107),Z3351⟩,⟨⟨Z296,(R (R (R Z5353 u20 20) u27 27) u32 32),Z296,Z296⟩,⟨(R u94 Z1498 94),(R Z7293 u16 16),(R u94 Z1498 94),(R u94 Z1498 94)⟩,(R u109 (R u107 Z2421 107) 109),Z3764⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z5745,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1853,Z7574,Z1853,Z1853⟩,(R u49 Z2694 49),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6336,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2048,Z2989,(R Z4791 u20 20)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z5104 u23 23) u78 78) u87 87),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1201,Z6967,Z1201,Z1201⟩,(R u107 Z2272 107),Z3465⟩,⟨⟨(R Z351 u87 87),(R (R Z5426 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1572,(R Z7325 u16 16),Z1572,Z1572⟩,(R u113 Z2513 113),Z3860⟩,⟨⟨Z609,Z5962,Z609,Z609⟩,⟨Z1890,Z7718,Z1890,Z1890⟩,Z2759,(R (R Z4404 u23 23) u87 87)⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z6624,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,(R u120 Z2085 120),Z3105,(R Z4863 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4946 u12 12) u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,(R Z6767 u16 16),Z1038,Z1038⟩,Z2176,(R u94 Z3191 94)⟩,⟨⟨(R u1 Z200 1),(R Z5171 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1304 u90 90),Z7152,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u109 Z2324 109),Z3632⟩,⟨⟨Z388,(R (R Z5572 u23 23) u87 87),Z388,Z388⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7386 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2552 113),Z4008⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z6206,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1979,(R u128 (R u120 Z2868 120) 128),Z4592⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5001 u12 12) u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R Z6885 u16 16),Z1095,Z1095⟩,(R u43 Z2222 43),(R u128 Z3294 128)⟩,⟨⟨Z267,Z5263,Z267,Z267⟩,⟨(R Z1407 u92 92),Z7216,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2357 109),Z3713⟩,⟨⟨(R u65 Z440 65),(R (R Z5671 u27 27) u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1781,Z7438,Z1781,Z1781⟩,(R u113 Z2617 113),(R Z4118 u12 12)⟩,⟨⟨Z810,(R Z6285 u16 16),Z810,Z810⟩,Z2017,(R u113 Z2921 113),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5071 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1129 94),(R Z6925 u16 16),(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R u107 Z2239 107),Z3372⟩,⟨⟨Z300,(R Z5368 u20 20),Z300,Z300⟩,⟨Z1509,(R Z7300 u16 16),Z1509,Z1509⟩,(R (R Z2459 u16 16) u64 64),Z3799⟩,⟨⟨(R u107 Z547 107),(R Z5756 u32 32),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1866,Z7586,Z1866,Z1866⟩,(R u113 Z2714 113),Z4236⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6350,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2053,(R Z2997 u90 90),(R (R (R Z4816 u23 23) u32 32) u87 87)⟩⟩,⟨⟨⟨Z174,(R (R (R Z5108 u23 23) u78 78) u87 87),Z174,Z174⟩,⟨(R (R (R Z1225 u23 23) u32 32) u56 56),Z6978,(R (R (R Z1225 u23 23) u32 32) u56 56),(R (R (R Z1225 u23 23) u32 32) u56 56)⟩,(R u45 Z2299 45),Z3496⟩,⟨⟨Z356,(R (R (R (R Z5522 u23 23) u27 27) u32 32) u87 87),Z356,Z356⟩,⟨Z1604,(R Z7330 u16 16),Z1604,Z1604⟩,(R u113 Z2518 113),Z3873⟩,⟨⟨(R Z615 u92 92),(R Z6038 u16 16),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u109 Z1925 109),Z7725,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2772 120),(R (R Z4474 u27 27) u32 32)⟩,⟨⟨Z971,Z6658,Z971,Z971⟩,(R u120 Z2089 120),(R u109 Z3134 109),Z4874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4907 u12 12) u23 23) u78 78) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1016,Z6719,Z1016,Z1016⟩,(R u120 Z2094 120),(R u109 Z3145 109)⟩,⟨⟨Z179,(R (R Z5148 u32 32) u78 78),Z179,Z179⟩,⟨Z1244,Z7029,Z1244,Z1244⟩,(R u45 Z2311 45),Z3517⟩,⟨⟨Z365,(R (R Z5540 u23 23) u87 87),Z365,Z365⟩,⟨Z1614,(R Z7339 u16 16),Z1614,Z1614⟩,(R u49 Z2525 49),Z3879⟩,⟨⟨(R u45 Z628 45),Z6058,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1943,Z7840,Z1943,Z1943⟩,Z2785,Z4520⟩⟩,⟨⟨⟨Z35,(R (R (R Z4968 u12 12) u23 23) u87 87),Z35,Z35⟩,⟨(R Z1064 u23 23),Z6782,(R Z1064 u23 23),(R Z1064 u23 23)⟩,Z2199,(R u128 (R u94 Z3200 94) 128)⟩,⟨⟨(R u65 Z227 65),(R (R Z5196 u20 20) u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1315 26),(R Z7183 u16 16),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u45 Z2330 45),Z3654⟩,⟨⟨Z394,(R (R Z5586 u23 23) u87 87),Z394,Z394⟩,⟨Z1752,Z7412,Z1752,Z1752⟩,(R u113 Z2557 113),Z4044⟩,⟨⟨(R Z747 u16 16),(R Z6235 u16 16),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1987,(R u120 Z2873 120),Z4676⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5016 u12 12) u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1102,Z6904,Z1102,Z1102⟩,(R u107 Z2227 107),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z283,Z5287,Z283,Z283⟩,⟨Z1412,Z7236,Z1412,Z1412⟩,(R u45 (R u43 Z2383 43) 45),Z3741⟩,⟨⟨(R u26 Z478 26),(R Z5708 u32 32),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u107 Z1819 107),Z7462,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u120 Z2666 120),(R (R Z4152 u32 32) u78 78)⟩,⟨⟨Z821,Z6302,Z821,Z821⟩,Z2026,Z2942,(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5079 u20 20) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1135 94),Z6933,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u43 Z2244 43),Z3451⟩,⟨⟨Z331,(R (R Z5377 u20 20) u32 32),Z331,Z331⟩,⟨(R u94 Z1554 94),(R Z7305 u16 16),(R u94 Z1554 94),(R u94 Z1554 94)⟩,(R u113 Z2506 113),Z3816⟩,⟨⟨(R u107 Z557 107),(R Z5769 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1879,Z7639,Z1879,Z1879⟩,(R u113 Z2726 113),(R (R Z4380 u23 23) u87 87)⟩,⟨⟨Z921,Z6434,Z921,Z921⟩,Z2062,(R u107 Z3041 107),(R Z4844 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4923 u12 12) u23 23) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,Z6751,Z1022,Z1022⟩,(R u109 (R u107 Z2129 107) 109),Z3153⟩,⟨⟨Z184,(R (R Z5152 u32 32) u78 78),Z184,Z184⟩,⟨(R Z1248 u87 87),(R Z7055 u16 16),(R Z1248 u87 87),(R Z1248 u87 87)⟩,(R u109 Z2315 109),Z3525⟩,⟨⟨(R Z377 u16 16),(R (R (R Z5545 u23 23) u32 32) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1621,(R Z7348 u16 16),Z1621,Z1621⟩,(R u49 Z2529 49),Z3883⟩,⟨⟨(R u109 Z660 109),Z6094,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1961,(R (R Z2810 u23 23) u56 56),Z4548⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4974 u12 12) u23 23) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z6833,Z1077,Z1077⟩,Z2203,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z237 65),(R (R Z5224 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z7189,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,(R u45 Z2334 45),Z3680⟩,⟨⟨Z401,(R Z5661 u27 27),Z401,Z401⟩,⟨Z1768,Z7427,Z1768,Z1768⟩,(R u49 Z2579 49),(R (R (R Z4068 u12 12) u23 23) u87 87)⟩,⟨⟨Z772,(R Z6246 u16 16),Z772,Z772⟩,Z1991,(R u128 (R u120 Z2880 120) 128),Z4708⟩⟩,⟨⟨⟨Z87,(R Z5041 u12 12),Z87,Z87⟩,⟨Z1111,Z6913,Z1111,Z1111⟩,(R u107 Z2232 107),Z3322⟩,⟨⟨Z292,(R (R (R Z5335 u20 20) u23 23) u87 87),Z292,Z292⟩,⟨(R u94 Z1494 94),Z7276,(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u109 (R u107 Z2409 107) 109),Z3760⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z5727,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1837,Z7486,Z1837,Z1837⟩,Z2681,(R Z4172 u78 78)⟩,⟨⟨(R Z827 u78 78),Z6320,(R Z827 u78 78),(R Z827 u78 78)⟩,Z2044,(R u60 (R u26 Z2962 26) 60),(R Z4774 u32 32)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5087 u20 20) u78 78),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1140,Z6944,Z1140,Z1140⟩,(R u60 (R u43 Z2250 43) 60),Z3458⟩,⟨⟨Z348,(R (R (R Z5419 u23 23) u27 27) u87 87),Z348,Z348⟩,⟨(R u94 (R Z1569 u78 78) 94),(R Z7318 u16 16),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,(R u113 Z2510 113),Z3830⟩,⟨⟨Z602,Z5821,Z602,Z602⟩,⟨Z1887,Z7706,Z1887,Z1887⟩,(R Z2756 u56 56),(R (R Z4392 u23 23) u87 87)⟩,⟨⟨Z932,Z6518,Z932,Z932⟩,(R u120 Z2078 120),(R Z3047 u124 124),(R Z4859 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4940 u12 12) u20 20) u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,(R Z6764 u16 16),Z1034,Z1034⟩,Z2155,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z188,(R Z5164 u78 78),Z188,Z188⟩,⟨Z1299,Z7071,Z1299,Z1299⟩,(R u109 Z2321 109),Z3591⟩,⟨⟨Z384,(R (R Z5551 u23 23) u87 87),Z384,Z384⟩,⟨(R u128 (R u94 Z1666 94) 128),(R Z7378 u16 16),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,(R u113 Z2549 113),Z3984⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z6176,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1973,(R u120 Z2819 120),(R Z4562 u32 32)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4994 u12 12) u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1091 u87 87),Z6870,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u43 Z2212 43),(R u128 Z3246 128)⟩,⟨⟨Z261,(R Z5247 u27 27),Z261,Z261⟩,⟨Z1399,Z7198,Z1399,Z1399⟩,(R u45 Z2338 45),Z3708⟩,⟨⟨Z405,(R (R Z5665 u27 27) u32 32),Z405,Z405⟩,⟨Z1774,Z7431,Z1774,Z1774⟩,(R u113 Z2605 113),(R Z4092 u12 12)⟩,⟨⟨Z776,(R Z6266 u16 16),Z776,Z776⟩,Z1995,(R u120 Z2885 120),(R (R Z4739 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1124,(R Z6919 u16 16),Z1124,Z1124⟩,(R u107 Z2236 107),Z3353⟩,⟨⟨(R Z297 u78 78),(R (R Z5358 u20 20) u27 27),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u94 Z1499 94),(R Z7294 u16 16),(R u94 Z1499 94),(R u94 Z1499 94)⟩,Z2435,Z3765⟩,⟨⟨Z512,(R Z5753 u32 32),Z512,Z512⟩,⟨Z1856,Z7576,Z1856,Z1856⟩,(R u113 Z2708 113),Z4220⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6340,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2049,(R Z2993 u124 124),(R Z4798 u20 20)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R (R (R Z5105 u23 23) u32 32) u78 78) u87 87),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R (R (R Z1222 u20 20) u23 23) u32 32),Z6969,(R (R (R Z1222 u20 20) u23 23) u32 32),(R (R (R Z1222 u20 20) u23 23) u32 32)⟩,(R u107 Z2273 107),Z3488⟩,⟨⟨(R Z352 u87 87),(R (R Z5429 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1588,(R Z7326 u16 16),Z1588,Z1588⟩,(R u113 Z2515 113),Z3861⟩,⟨⟨(R Z612 u92 92),Z5978,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u45 Z1892 45),Z7720,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2760 u56 56),(R (R Z4414 u23 23) u87 87)⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z6630,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,Z2086,(R u45 Z3108 45),(R Z4866 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4950 u12 12) u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1039 u92 92),(R Z6773 u16 16),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z2177,(R u94 Z3193 94)⟩,⟨⟨(R u1 Z206 1),(R Z5177 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1305 u90 90),(R Z7173 u16 16),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u109 Z2325 109),Z3633⟩,⟨⟨Z390,(R (R Z5575 u23 23) u87 87),Z390,Z390⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7388 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2553 113),(R Z4010 u32 32)⟩,⟨⟨(R Z696 u30 30),Z6214,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1982,(R u120 Z2869 120),Z4596⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5002 u12 12) u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1096,Z6889,Z1096,Z1096⟩,(R u43 Z2223 43),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z270,(R Z5271 u32 32),Z270,Z270⟩,⟨(R Z1408 u92 92),Z7223,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2360 109),Z3715⟩,⟨⟨(R u65 Z446 65),(R Z5672 u27 27),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1782,Z7439,Z1782,Z1782⟩,Z2628,(R Z4124 u78 78)⟩,⟨⟨Z811,(R Z6286 u16 16),Z811,Z811⟩,Z2018,(R u113 Z2924 113),(R (R Z4756 u27 27) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5072 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 Z1130 94),(R Z6926 u16 16),(R u94 Z1130 94),(R u94 Z1130 94)⟩,(R u107 Z2240 107),Z3378⟩,⟨⟨Z309,(R (R Z5373 u20 20) u32 32),Z309,Z309⟩,⟨Z1510,(R Z7301 u16 16),Z1510,Z1510⟩,(R (R Z2460 u16 16) u64 64),Z3800⟩,⟨⟨(R u107 Z548 107),(R Z5762 u32 32),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1873,Z7623,Z1873,Z1873⟩,(R u113 Z2718 113),Z4248⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6402,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2054,(R (R Z2998 u90 90) u124 124),(R (R Z4820 u23 23) u87 87)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5110 u23 23) u78 78) u87 87),Z175,Z175⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),Z6980,(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,(R u45 Z2300 45),Z3498⟩,⟨⟨Z357,(R (R (R Z5527 u23 23) u27 27) u87 87),Z357,Z357⟩,⟨Z1605,(R Z7332 u16 16),Z1605,Z1605⟩,(R u113 Z2519 113),Z3874⟩,⟨⟨(R Z616 u92 92),(R Z6040 u16 16),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u109 Z1930 109),Z7728,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2773 120),(R Z4478 u27 27)⟩,⟨⟨Z982,Z6694,Z982,Z982⟩,Z2090,(R u109 Z3137 109),Z4878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4911 u12 12) u32 32) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,Z6725,Z1018,Z1018⟩,(R u120 Z2095 120),(R u109 Z3147 109)⟩,⟨⟨Z180,(R (R Z5149 u32 32) u78 78),Z180,Z180⟩,⟨(R u120 Z1245 120),Z7032,(R u120 Z1245 120),(R u120 Z1245 120)⟩,(R u45 Z2312 45),Z3519⟩,⟨⟨Z366,(R (R (R Z5542 u23 23) u32 32) u87 87),Z366,Z366⟩,⟨Z1617,(R Z7340 u16 16),Z1617,Z1617⟩,(R u49 Z2526 49),Z3880⟩,⟨⟨(R u45 Z634 45),Z6074,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1955,Z7846,Z1955,Z1955⟩,Z2787,Z4524⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4969 u12 12) u23 23) u32 32) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1065 u23 23),Z6800,(R Z1065 u23 23),(R Z1065 u23 23)⟩,Z2200,(R u94 Z3202 94)⟩,⟨⟨(R u65 Z231 65),(R Z5197 u20 20),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1316 26),(R Z7184 u16 16),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u45 Z2331 45),Z3672⟩,⟨⟨Z395,(R (R Z5653 u27 27) u32 32),Z395,Z395⟩,⟨Z1754,Z7419,Z1754,Z1754⟩,(R u113 Z2558 113),Z4048⟩,⟨⟨Z752,(R Z6236 u16 16),Z752,Z752⟩,Z1988,(R u128 (R u120 Z2874 120) 128),Z4688⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5020 u12 12) u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z6905,Z1105,Z1105⟩,(R u107 Z2228 107),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z285,Z5305,Z285,Z285⟩,⟨Z1466,Z7242,Z1466,Z1466⟩,(R u45 (R u43 Z2393 43) 45),Z3756⟩,⟨⟨Z489,(R Z5709 u32 32),Z489,Z489⟩,⟨(R u107 Z1827 107),Z7466,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u120 Z2667 120),(R Z4156 u78 78)⟩,⟨⟨Z822,Z6304,Z822,Z822⟩,Z2032,Z2946,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5080 u20 20) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1136 94),Z6934,(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u60 (R u43 Z2245 43) 60),Z3452⟩,⟨⟨Z333,(R (R Z5381 u20 20) u32 32),Z333,Z333⟩,⟨(R u94 Z1560 94),(R Z7307 u16 16),(R u94 Z1560 94),(R u94 Z1560 94)⟩,(R u113 Z2507 113),Z3817⟩,⟨⟨(R u107 Z558 107),(R Z5774 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1884,Z7641,Z1884,Z1884⟩,Z2731,(R (R (R Z4382 u23 23) u32 32) u87 87)⟩,⟨⟨Z922,Z6442,Z922,Z922⟩,Z2064,(R u107 Z3042 107),(R Z4847 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4927 u12 12) u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,Z6753,Z1027,Z1027⟩,(R u109 (R u107 Z2139 107) 109),Z3158⟩,⟨⟨Z185,(R (R Z5156 u32 32) u78 78),Z185,Z185⟩,⟨Z1292,(R Z7056 u16 16),Z1292,Z1292⟩,(R u109 Z2316 109),Z3545⟩,⟨⟨Z380,(R (R (R Z5546 u23 23) u32 32) u87 87),Z380,Z380⟩,⟨(R Z1622 u87 87),(R Z7349 u16 16),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u49 Z2530 49),Z3884⟩,⟨⟨(R u109 Z663 109),(R Z6170 u16 16),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1962,(R u120 Z2815 120),Z4552⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4977 u12 12) u23 23) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1078,Z6837,Z1078,Z1078⟩,Z2204,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5225 u23 23) u32 32) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z7190,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,(R u45 Z2335 45),Z3684⟩,⟨⟨Z402,(R Z5662 u27 27),Z402,Z402⟩,⟨Z1770,Z7428,Z1770,Z1770⟩,(R u49 Z2588 49),(R (R Z4074 u12 12) u27 27)⟩,⟨⟨Z773,(R Z6248 u16 16),Z773,Z773⟩,Z1992,(R u128 (R u120 Z2881 120) 128),Z4732⟩⟩,⟨⟨⟨Z88,(R Z5049 u12 12),Z88,Z88⟩,⟨Z1114,Z6915,Z1114,Z1114⟩,(R u107 Z2233 107),Z3326⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5338 u20 20) u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1495 94),Z7281,(R u94 Z1495 94),(R u94 Z1495 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3762⟩,⟨⟨(R Z509 u90 90),Z5731,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1849,Z7520,Z1849,Z1849⟩,(R u49 Z2682 49),(R Z4184 u78 78)⟩,⟨⟨(R Z829 u78 78),Z6328,(R Z829 u78 78),(R Z829 u78 78)⟩,Z2046,(R u26 Z2965 26),Z4779⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u94 Z1141 94),Z6959,(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u107 Z2269 107),Z3460⟩,⟨⟨(R Z349 u87 87),(R (R (R Z5421 u23 23) u32 32) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),(R Z7320 u16 16),(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,(R u113 Z2511 113),Z3854⟩,⟨⟨Z604,Z5830,Z604,Z604⟩,⟨Z1888,Z7713,Z1888,Z1888⟩,(R Z2757 u56 56),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨(R Z933 u90 90),Z6526,(R Z933 u90 90),(R Z933 u90 90)⟩,(R u120 Z2081 120),(R u60 (R u28 Z3067 28) 60),(R Z4860 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4942 u12 12) u20 20) u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1036 u92 92),(R Z6765 u16 16),(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z2170,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z189,(R Z5166 u78 78),Z189,Z189⟩,⟨(R Z1301 u90 90),Z7112,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u109 Z2322 109),Z3613⟩,⟨⟨Z386,(R (R Z5560 u23 23) u87 87),Z386,Z386⟩,⟨(R u128 (R u94 Z1667 94) 128),(R Z7379 u16 16),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,(R u113 Z2550 113),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨(R Z693 u16 16),Z6182,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1975,(R u120 Z2821 120),(R Z4568 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4997 u12 12) u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,Z6871,Z1093,Z1093⟩,(R u43 Z2213 43),Z3263⟩,⟨⟨Z262,(R (R Z5248 u27 27) u32 32),Z262,Z262⟩,⟨Z1403,Z7200,Z1403,Z1403⟩,(R u45 Z2339 45),Z3710⟩,⟨⟨(R u65 Z434 65),(R (R Z5667 u27 27) u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1775,Z7432,Z1775,Z1775⟩,(R u113 Z2614 113),(R Z4100 u12 12)⟩,⟨⟨Z808,(R Z6278 u16 16),Z808,Z808⟩,Z1996,(R u128 (R u120 Z2886 120) 128),(R (R Z4741 u12 12) u32 32)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5063 u32 32) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1126 94),(R Z6920 u16 16),(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R u107 Z2237 107),Z3357⟩,⟨⟨(R Z298 u78 78),(R (R Z5361 u20 20) u27 27),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u94 Z1500 94),(R Z7295 u16 16),(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R Z2457 u16 16),Z3793⟩,⟨⟨(R u107 Z542 107),(R Z5754 u32 32),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1858,Z7583,Z1858,Z1858⟩,(R u113 Z2712 113),Z4224⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6342,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2050,(R (R Z2994 u90 90) u124 124),Z4812⟩⟩,⟨⟨⟨Z172,(R (R (R Z5106 u23 23) u78 78) u87 87),Z172,Z172⟩,⟨(R (R (R (R Z1223 u20 20) u23 23) u32 32) u56 56),Z6971,(R (R (R (R Z1223 u20 20) u23 23) u32 32) u56 56),(R (R (R (R Z1223 u20 20) u23 23) u32 32) u56 56)⟩,(R u107 Z2275 107),Z3489⟩,⟨⟨Z353,Z5463,Z353,Z353⟩,⟨Z1599,(R Z7327 u16 16),Z1599,Z1599⟩,(R u113 Z2516 113),Z3866⟩,⟨⟨Z613,Z6034,Z613,Z613⟩,⟨(R u109 Z1918 109),Z7721,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2763 120),(R (R Z4416 u23 23) u87 87)⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z6638,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,(R u120 Z2087 120),(R u45 Z3115 45),(R Z4867 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4951 u12 12) u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u92 92),(R Z6774 u16 16),(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z2178,(R u128 Z3196 128)⟩,⟨⟨(R u65 Z221 65),(R Z5185 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z7175 u16 16),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,(R u109 Z2326 109),Z3635⟩,⟨⟨Z391,(R (R Z5576 u23 23) u87 87),Z391,Z391⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7390 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2554 113),(R Z4012 u32 32)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z6218,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1984,(R u120 Z2870 120),Z4624⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5007 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,Z6895,Z1098,Z1098⟩,(R u43 Z2224 43),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z272,(R Z5272 u32 32),Z272,Z272⟩,⟨(R Z1409 u92 92),Z7225,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2361 109),Z3716⟩,⟨⟨(R u65 Z449 65),(R Z5700 u27 27),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1784,Z7440,Z1784,Z1784⟩,(R (R Z2651 u20 20) u56 56),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z812,(R Z6288 u16 16),Z812,Z812⟩,Z2020,(R u113 Z2928 113),(R (R Z4758 u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5074 u20 20) u23 23) u78 78) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,(R Z6927 u16 16),Z1131,Z1131⟩,(R u107 Z2241 107),Z3388⟩,⟨⟨(R Z323 u23 23),(R (R Z5374 u20 20) u32 32),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1518,(R Z7302 u16 16),Z1518,Z1518⟩,Z2483,Z3810⟩,⟨⟨(R u107 Z551 107),(R Z5763 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1875,Z7625,Z1875,Z1875⟩,(R u113 Z2719 113),(R (R Z4266 u20 20) u27 27)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6406,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2056,(R u60 (R u43 Z3005 43) 60),(R (R Z4821 u23 23) u87 87)⟩⟩,⟨⟨⟨Z176,(R (R (R Z5113 u23 23) u78 78) u87 87),Z176,Z176⟩,⟨Z1238,Z6987,Z1238,Z1238⟩,(R u45 Z2301 45),Z3500⟩,⟨⟨Z359,(R (R (R Z5530 u23 23) u27 27) u87 87),Z359,Z359⟩,⟨Z1608,(R Z7336 u16 16),Z1608,Z1608⟩,(R u113 Z2521 113),Z3875⟩,⟨⟨(R Z617 u92 92),Z6042,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u109 Z1931 109),Z7730,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2774 120),(R Z4490 u27 27)⟩,⟨⟨(R Z984 u87 87),Z6713,(R Z984 u87 87),(R Z984 u87 87)⟩,(R u120 Z2091 120),(R u109 Z3139 109),Z4881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4912 u12 12) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,(R Z6732 u16 16),Z1019,Z1019⟩,Z2097,(R u109 Z3150 109)⟩,⟨⟨Z181,(R (R Z5150 u32 32) u78 78),Z181,Z181⟩,⟨(R u120 Z1246 120),(R Z7053 u16 16),(R u120 Z1246 120),(R u120 Z1246 120)⟩,(R u109 Z2313 109),Z3521⟩,⟨⟨Z369,(R (R (R Z5543 u23 23) u32 32) u87 87),Z369,Z369⟩,⟨(R Z1619 u87 87),(R Z7341 u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 Z2527 49),Z3881⟩,⟨⟨(R u109 Z657 109),Z6078,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1956,(R Z2808 u56 56),Z4532⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4970 u12 12) u23 23) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,Z6812,Z1067,Z1067⟩,Z2201,(R u94 Z3204 94)⟩,⟨⟨(R u65 Z232 65),(R (R Z5198 u20 20) u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1317 26),(R Z7185 u16 16),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u45 Z2332 45),Z3675⟩,⟨⟨Z396,(R Z5655 u27 27),Z396,Z396⟩,⟨Z1755,Z7421,Z1755,Z1755⟩,Z2575,(R (R Z4052 u12 12) u78 78)⟩,⟨⟨Z753,(R Z6242 u16 16),Z753,Z753⟩,Z1989,(R u128 (R u120 Z2875 120) 128),Z4692⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5028 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,Z6906,Z1107,Z1107⟩,(R u107 Z2229 107),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z286,(R (R (R Z5313 u20 20) u23 23) u87 87),Z286,Z286⟩,⟨(R Z1489 u30 30),Z7244,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u45 (R u43 Z2394 43) 45),Z3758⟩,⟨⟨Z500,(R Z5711 u32 32),Z500,Z500⟩,⟨(R u107 Z1828 107),Z7477,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u120 Z2673 120),(R Z4166 u78 78)⟩,⟨⟨(R Z825 u78 78),Z6306,(R Z825 u78 78),(R Z825 u78 78)⟩,Z2035,(R u60 Z2958 60),(R Z4772 u27 27)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5083 u20 20) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1138 94),Z6935,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u43 Z2247 43),Z3454⟩,⟨⟨Z335,(R Z5392 u20 20),Z335,Z335⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),(R Z7308 u16 16),(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,(R u113 Z2508 113),Z3818⟩,⟨⟨Z593,(R Z5777 u32 32),Z593,Z593⟩,⟨Z1885,Z7680,Z1885,Z1885⟩,Z2734,(R (R (R Z4384 u23 23) u32 32) u87 87)⟩,⟨⟨(R Z930 u90 90),Z6486,(R Z930 u90 90),(R Z930 u90 90)⟩,Z2067,(R u107 Z3044 107),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4935 u12 12),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,Z6758,Z1028,Z1028⟩,(R u109 (R u107 Z2140 107) 109),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z186,(R Z5160 u78 78),Z186,Z186⟩,⟨Z1293,(R Z7062 u16 16),Z1293,Z1293⟩,(R u109 Z2317 109),Z3546⟩,⟨⟨Z381,(R (R (R Z5549 u23 23) u32 32) u87 87),Z381,Z381⟩,⟨(R u128 (R u94 Z1655 94) 128),(R Z7351 u16 16),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,(R u49 Z2531 49),Z3885⟩,⟨⟨(R u109 Z664 109),(R Z6172 u16 16),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1965,(R u120 Z2816 120),(R Z4558 u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4992 u12 12) u27 27) u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1089 u87 87),Z6863,(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z2205,(R Z3236 u64 64)⟩,⟨⟨Z244,(R (R Z5230 u23 23) u87 87),Z244,Z244⟩,⟨(R u26 Z1327 26),Z7191,(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u45 Z2336 45),Z3690⟩,⟨⟨Z403,(R (R Z5663 u27 27) u32 32),Z403,Z403⟩,⟨Z1771,Z7429,Z1771,Z1771⟩,(R u113 Z2603 113),(R (R Z4076 u12 12) u27 27)⟩,⟨⟨Z774,(R Z6252 u16 16),Z774,Z774⟩,Z1993,(R u128 (R u120 Z2883 120) 128),(R (R Z4733 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5050 u12 12),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1122,(R Z6917 u16 16),Z1122,Z1122⟩,(R u107 Z2234 107),Z3328⟩,⟨⟨(R Z295 u78 78),(R (R Z5352 u20 20) u27 27),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 Z1497 94),Z7288,(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u109 (R u107 Z2420 107) 109),Z3763⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5737,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1850,Z7567,Z1850,Z1850⟩,(R u49 Z2688 49),(R Z4188 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6334,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2047,Z2978,Z4783⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5091 u78 78),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1144,Z6960,Z1144,Z1144⟩,(R u107 Z2270 107),Z3464⟩,⟨⟨(R Z350 u87 87),(R (R Z5423 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),(R Z7321 u16 16),(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,(R u113 Z2512 113),Z3859⟩,⟨⟨Z606,Z5855,Z606,Z606⟩,⟨Z1889,Z7716,Z1889,Z1889⟩,(R Z2758 u56 56),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨(R Z934 u90 90),Z6528,(R Z934 u90 90),(R Z934 u90 90)⟩,Z2084,(R (R u60 Z3073 60) u64 64),(R Z4861 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4944 u12 12) u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1037 u92 92),(R Z6766 u16 16),(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z2175,(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨Z190,(R Z5170 u78 78),Z190,Z190⟩,⟨(R Z1302 u90 90),Z7126,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u109 Z2323 109),Z3620⟩,⟨⟨Z387,(R (R Z5561 u23 23) u87 87),Z387,Z387⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7381 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2551 113),(R Z4004 u27 27)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z6186,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1976,(R Z2839 u87 87),(R Z4586 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5000 u12 12) u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1094 u87 87),Z6872,(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u43 Z2214 43),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z263,(R Z5258 u32 32),Z263,Z263⟩,⟨Z1404,Z7215,Z1404,Z1404⟩,(R u109 Z2356 109),Z3712⟩,⟨⟨(R u65 Z437 65),(R (R Z5670 u27 27) u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1780,Z7437,Z1780,Z1780⟩,(R u113 Z2616 113),(R Z4116 u12 12)⟩,⟨⟨Z809,(R Z6280 u16 16),Z809,Z809⟩,Z2006,(R u120 Z2889 120),(R Z4750 u12 12)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5068 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,(R Z6921 u16 16),Z1127,Z1127⟩,(R u107 Z2238 107),Z3359⟩,⟨⟨(R Z299 u78 78),(R (R Z5362 u20 20) u27 27),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u94 Z1501 94),(R Z7296 u16 16),(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R (R Z2458 u16 16) u64 64),Z3794⟩,⟨⟨(R u107 Z545 107),(R Z5755 u32 32),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1859,Z7584,Z1859,Z1859⟩,(R u113 Z2713 113),Z4232⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6344,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2051,(R (R Z2995 u90 90) u124 124),(R (R Z4815 u23 23) u87 87)⟩⟩,⟨⟨⟨Z173,(R (R (R Z5107 u23 23) u78 78) u87 87),Z173,Z173⟩,⟨(R (R (R Z1224 u20 20) u23 23) u56 56),Z6976,(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R (R Z1224 u20 20) u23 23) u56 56)⟩,(R u107 Z2277 107),Z3491⟩,⟨⟨Z354,Z5487,Z354,Z354⟩,⟨Z1601,(R Z7328 u16 16),Z1601,Z1601⟩,(R u113 Z2517 113),Z3868⟩,⟨⟨(R Z614 u92 92),(R Z6037 u16 16),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u109 Z1924 109),Z7724,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2764 120),(R (R Z4420 u23 23) u87 87)⟩,⟨⟨Z970,Z6646,Z970,Z970⟩,Z2088,(R u45 Z3121 45),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4952 u12 12) u23 23) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1041 u92 92),(R Z6775 u16 16),(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z2196,(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨(R u65 Z225 65),(R Z5186 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z7176 u16 16),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,(R u109 Z2328 109),Z3641⟩,⟨⟨Z392,(R (R Z5579 u23 23) u87 87),Z392,Z392⟩,⟨Z1731,(R Z7393 u16 16),Z1731,Z1731⟩,(R u113 Z2555 113),Z4016⟩,⟨⟨Z724,(R Z6233 u16 16),Z724,Z724⟩,Z1985,(R u128 (R u120 Z2871 120) 128),Z4632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5011 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1099,(R Z6901 u16 16),Z1099,Z1099⟩,(R u43 Z2225 43),(R u128 Z3300 128)⟩,⟨⟨Z276,(R Z5275 u32 32),Z276,Z276⟩,⟨(R Z1410 u92 92),Z7227,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2363 109),Z3733⟩,⟨⟨Z455,(R Z5701 u27 27),Z455,Z455⟩,⟨(R u43 Z1789 43),Z7441,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 Z2660 120),(R Z4148 u78 78)⟩,⟨⟨Z813,Z6298,Z813,Z813⟩,Z2021,(R u113 Z2934 113),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5076 u20 20) u27 27) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u94 Z1132 94),(R Z6928 u16 16),(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z2242,Z3392⟩,⟨⟨Z328,(R (R Z5375 u20 20) u32 32),Z328,Z328⟩,⟨(R u94 Z1547 94),(R Z7303 u16 16),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u49 Z2491 49),Z3811⟩,⟨⟨(R u107 Z554 107),(R Z5766 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1876,Z7628,Z1876,Z1876⟩,(R u113 Z2720 113),(R (R Z4274 u20 20) u32 32)⟩,⟨⟨Z883,Z6422,Z883,Z883⟩,Z2058,(R u43 Z3011 43),(R Z4838 u27 27)⟩⟩,⟨⟨⟨Z177,(R (R (R Z5128 u27 27) u32 32) u78 78),Z177,Z177⟩,⟨Z1239,Z6988,Z1239,Z1239⟩,(R u45 Z2309 45),Z3501⟩,⟨⟨Z360,(R (R (R Z5531 u23 23) u27 27) u87 87),Z360,Z360⟩,⟨Z1610,(R Z7337 u16 16),Z1610,Z1610⟩,Z2522,Z3876⟩,⟨⟨Z618,Z6044,Z618,Z618⟩,⟨(R u109 Z1936 109),Z7806,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u120 Z2775 120),(R Z4494 u27 27)⟩,⟨⟨(R Z985 u87 87),Z6714,(R Z985 u87 87),(R Z985 u87 87)⟩,(R u120 Z2092 120),(R u109 Z3141 109),Z4896⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19697 ok19697)
