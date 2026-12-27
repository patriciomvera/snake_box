import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s40375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577896633) (lf 8707800032884510294036) (lf 57349)) (node (lf 7969822190145161560200) (lf 864770297587630096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 135802102669491) (lf 123157516910646) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556881) (lf 1071972722542493758) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 40134926016521) (lf 3359007) (lf 936856485370658884) (lf 40134926016521)) (node (lf 1026919682631049378) (lf 100065759117336) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 532533) (lf 1004384090159480844) (lf 532533) (lf 532533)) (node (lf 1777865) (lf 6789140484234552836104) (lf 1777865) (lf 1777865))) (node (node (lf 43432789811215) (lf 3359063) (lf 6567833615037838524454) (lf 43432789811215)) (node (lf 7315234853) (lf 927847081589604380) (lf 7315234853) (lf 7315234853)) (node (lf 8412634141899923931268) (lf 950373880517230612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 738678309214519308) (lf 1876163) (lf 1876163))) (node (node (lf 7748434236364146507923) (lf 1335324) (lf 8560145030894435418160) (lf 7748434236364146507923)) (node (lf 32439284441139) (lf 900825483422728232) (lf 32439284441139) (lf 32439284441139)) (node (lf 100344827939109294114897932) (lf 1044951123167608870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 747685508603494414) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1204363) (lf 138004951548090) (lf 765703206855852070) (lf 1204363)) (node (lf 10478164980977407000588) (lf 7527136352371890192400) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1515577) (lf 112163071557696) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 1071972723750453328) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 900803498022609030) (lf 3162411) (lf 7674593222366639472676) (lf 900803498022609030)) (node (lf 57727112241189) (lf 112160387203096) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405495) (lf 1004407179904008204) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056415) (lf 7674611221371986198536) (lf 2056415) (lf 2056415))) (node (node (lf 1187857) (lf 3260771) (lf 8560145025396877279270) (lf 1187857)) (node (lf 1062946280693907596) (lf 15033171996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 57729796874249) (lf 122607895838776) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 7231862344203410636812) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108257235077) (lf 918841538447507508) (lf 8781713125362212110384) (lf 117108257235077)) (node (lf 8929061901273753084066) (lf 15033172008) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130306960629901) (lf 1044951123436044330) (lf 130306960629901) (lf 130306960629901)) (node (lf 909415) (lf 7674611224670521081870) (lf 909415) (lf 909415)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 1044928582776586282) (lf 4630814725)) (node (lf 88521357598865) (lf 864774695634042904) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953526455) (lf 123159127523406) (lf 12953526455) (lf 12953526455)) (node (lf 729111) (lf 6493884492663606050824) (lf 729111) (lf 729111))) (node (node (lf 11476885643) (lf 3195197) (lf 8707655926492527198244) (lf 11476885643)) (node (lf 57728185999369) (lf 105557411561500) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691389105) (lf 950349690858405902) (lf 106115691389105) (lf 106115691389105)) (node (lf 761933) (lf 8707691939896383438856) (lf 761933) (lf 761933))) (node (node (lf 88520417992845) (lf 3187075) (lf 7010555475006696325162) (lf 88520417992845)) (node (lf 4228210703) (lf 100066161770526) (lf 4228210703) (lf 4228210703)) (node (lf 128106595131529) (lf 1004393987374891044) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 8707628891700623392780) (lf 1892455) (lf 1892455))) (node (node (lf 10268893331) (lf 13087752250) (lf 8560226103384309628990) (lf 10268893331)) (node (lf 64325255864357) (lf 116559775957036) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191291231262545068174) (lf 1004417077924724784) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315529777) (lf 8781587005880947834894) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 1543626759) (lf 3490065) (lf 1044932980823097394) (lf 1543626759)) (node (lf 319523) (lf 1008889885857480728) (lf 319523) (lf 319523)) (node (lf 102816351084699) (lf 950356287525617672) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 8707529810309797806088) (lf 1630359) (lf 1630359))) (node (node (lf 81000834017453136196747268) (lf 3408201) (lf 8560172045895129923620) (lf 81000834017453136196747268)) (node (lf 3288703019) (lf 927840484519739420) (lf 3288703019) (lf 3288703019)) (node (lf 55530505183301) (lf 1044957718626762766) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348696) (lf 8781713103371979554824) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 114909770817673) (lf 94568939094044) (lf 9003056036550084984874) (lf 114909770817673)) (node (lf 532529) (lf 819754091852234792) (lf 532529) (lf 532529)) (node (lf 15772278987) (lf 1062965521542905892) (lf 15772278987) (lf 15772278987)) (node (lf 7047028777) (lf 7674701295563557027852) (lf 7047028777) (lf 7047028777))) (node (node (lf 10330573028832560971784) (lf 7084234350616960499728) (lf 9003074071839315427408) (lf 10330573028832560971784)) (node (lf 1098979476296319140) (lf 8265096207105371308084) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 44535388905489) (lf 1099000916571226162) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852433461) (lf 1098966279941685268) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 155655) (lf 2007273) (lf 8781713109969049321492) (lf 155655)) (node (lf 3959660571) (lf 954842291477217296) (lf 3959660571) (lf 3959660571)) (node (lf 105015642841255) (lf 7822284280641524072506) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229322190992) (lf 950373883738456132) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 79791760605869319544422404) (lf 3490079) (lf 1062963872007028816) (lf 79791760605869319544422404)) (node (lf 1368103) (lf 7822257240352062128152) (lf 1368103) (lf 1368103)) (node (lf 434205) (lf 1004392886252634124) (lf 434205) (lf 434205)) (node (lf 1007709) (lf 8707601867903835865096) (lf 1007709) (lf 1007709))) (node (node (lf 113809185431691) (lf 3440987) (lf 7674638259462424887334) (lf 113809185431691)) (node (lf 97318390292621) (lf 927851479636181020) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302198343) (lf 1098994317488193556) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 828750301762093068) (lf 1892547) (lf 1892547))) (node (node (lf 46731190542357) (lf 13087522846) (lf 7674728336952530599984) (lf 46731190542357)) (node (lf 92487031319405306755432466) (lf 1008911876090232872) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130305886871749) (lf 1071979318001647654) (lf 130305886871749) (lf 130305886871749)) (node (lf 893005) (lf 828750301896310798) (lf 893005) (lf 893005)))) (node (node (node (lf 1597587) (lf 893021) (lf 855775199403425830) (lf 1597587)) (node (lf 10551960982613777367054) (lf 7527172381168909221904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35737953558553) (lf 116561118134336) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704738771141) (lf 1071984268823871592) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 1812045835) (lf 3457327) (lf 9002758795676143108132) (lf 1812045835)) (node (lf 31338833174537) (lf 86864103194652) (lf 31338833174537) (lf 31338833174537)) (node (lf 864796144299327646) (lf 1004417075508805644) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1728667) (lf 6789194527430081380360) (lf 1728667) (lf 1728667))) (node (node (lf 26939175854089) (lf 3285391) (lf 8707745999584586399782) (lf 26939175854089)) (node (lf 4228259883) (lf 864777994169024542) (lf 4228259883) (lf 4228259883)) (node (lf 99135754527527676485877768) (lf 122608298491966) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 8781388846397831544844) (lf 6778560549) (lf 6778560549))) (node (node (lf 954846693886673028) (lf 900827140072210486) (lf 8781478939281100046386) (lf 954846693886673028)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 1071972721200316458) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877774) (lf 7010555459613533536270) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 801737501433020464) (lf 13221568645)) (node (lf 123705863954577) (lf 954846689523630104) (lf 123705863954577) (lf 123705863954577)) (node (lf 12416622745) (lf 950336496316022792) (lf 12416622745) (lf 12416622745)) (node (lf 1777875) (lf 8559919828922833928200) (lf 1777875) (lf 1777875))) (node (node (lf 15944059559947) (lf 3350935) (lf 8781451909986754379812) (lf 15944059559947)) (node (lf 90068884532266470469812234) (lf 123151745089564) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12953575585) (lf 950352989393338382) (lf 12953575585) (lf 12953575585)) (node (lf 15101305037) (lf 8560145008904202862600) (lf 15101305037) (lf 15101305037))) (node (node (lf 97316511015049) (lf 3383707) (lf 8707655929791062081578) (lf 97316511015049)) (node (lf 7449600039) (lf 7527136360068471586846) (lf 7449600039) (lf 7449600039)) (node (lf 128107668906121) (lf 1004399484933111844) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 7010555458514021908492) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671546515) (lf 954870336271843392) (lf 9003083069142965534782) (lf 10671546515)) (node (lf 64324987297813) (lf 7084387492795500675124) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 1062972119417978928) (lf 1712209) (lf 1712209)) (node (lf 1657385142991847472) (lf 8781713106670514438158) (lf 1657385142991847472) (lf 1657385142991847472)))) (node (node (node (lf 10134560903) (lf 3277077) (lf 855785095008075832) (lf 10134560903)) (node (lf 1368227) (lf 7600833261072361553944) (lf 1368227) (lf 1368227)) (node (lf 1126004372998078618) (lf 1004403881100640264) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385289) (lf 792721504474628104) (lf 5973385289) (lf 5973385289))) (node (node (lf 112711552835723) (lf 3391821) (lf 8781587017975575740452) (lf 112711552835723)) (node (lf 24741897609229) (lf 864791188308672540) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115943859833552900) (lf 1071979316391034894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101272225) (lf 6272532573176966791180) (lf 15101272225) (lf 15101272225))) (node (node (lf 7674566190327676371080) (lf 100066497314844) (lf 8560090987698906873904) (lf 7674566190327676371080)) (node (lf 35737416572945) (lf 12080021544) (lf 35737416572945) (lf 35737416572945)) (node (lf 1679437) (lf 1099000915631702052) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 8560172032700990390284) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 88520954929289) (lf 774698303697944592) (lf 9003083092232709718120) (lf 88520954929289)) (node (lf 1499191) (lf 7379535399074901999670) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 950373882933149752) (lf 6510223433) (lf 6510223433)) (node (lf 134706483601589) (lf 8560027921910960783380) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1138821) (lf 1908921) (lf 801730904363253796) (lf 1138821)) (node (lf 12550660251) (lf 8264952072126085890064) (lf 12550660251) (lf 12550660251)) (node (lf 105015642742935) (lf 7600977394952135344186) (lf 105015642742935) (lf 105015642742935)) (node (lf 696403) (lf 1071979320014913604) (lf 696403) (lf 696403))) (node (node (lf 84122371432581) (lf 3227941) (lf 1071984265401319528) (lf 84122371432581)) (node (lf 100066766635142) (lf 7527136356769936703512) (lf 100066766635142) (lf 100066766635142)) (node (lf 4362592315) (lf 1004396184787566604) (lf 4362592315) (lf 4362592315)) (node (lf 1007643) (lf 6789149491433807593480) (lf 1007643) (lf 1007643))) (node (node (lf 113810124955787) (lf 3408225) (lf 9002803832771928522790) (lf 113810124955787)) (node (lf 130303739125901) (lf 927853678659469340) (lf 130303739125901) (lf 130303739125901)) (node (lf 15503843527) (lf 122606687879206) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 1044923083876270092) (lf 1925283) (lf 1925283))) (node (node (lf 83417800140907063963435012) (lf 107215269134376) (lf 9002893910262034235440) (lf 83417800140907063963435012)) (node (lf 102816485367955) (lf 1008916274136809512) (lf 102816485367955) (lf 102816485367955)) (node (lf 130306155323589) (lf 950357389318963242) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 1062937482520002574) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 1071947981517602854) (lf 1409359877)) (node (lf 88521357582479) (lf 8265069165716397735952) (lf 88521357582479) (lf 88521357582479)) (node (lf 94298575369917379513745432) (lf 8265060189303468556360) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 134704470204565) (lf 1071986468652433516) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 5033517067) (lf 3309875) (lf 8560054952304818077732) (lf 5033517067)) (node (lf 26940786647049) (lf 918821190502694940) (lf 26940786647049) (lf 26940786647049)) (node (lf 105565935550622) (lf 1062972117002059788) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224371956932425629850) (lf 8707655911099364409352) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 44531361882121) (lf 3457393) (lf 9002947947960004640806) (lf 44531361882121)) (node (lf 3288653839) (lf 6862963501421172195358) (lf 3288653839) (lf 3288653839)) (node (lf 110514274869385) (lf 127557510103144) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 8707610877302113878028) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087250813060) (lf 13087719478) (lf 8781505964177399201848) (lf 954862087250813060)) (node (lf 3557187621) (lf 102266124582956) (lf 3557187621) (lf 3557187621)) (node (lf 100949364644900102929465414) (lf 950357389721616432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976937) (lf 8707655914397899292686) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 936845490254381104) (lf 11074183301)) (node (lf 123708011454617) (lf 6346391613663047041048) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341811) (lf 950340894362599432) (lf 4228341811) (lf 4228341811)) (node (lf 1777815) (lf 6789041405042750504968) (lf 1777815) (lf 1777815))) (node (node (lf 15944059559941) (lf 3522881) (lf 8560118002699601379364) (lf 15944059559941)) (node (lf 129205167022219) (lf 918828887084204060) (lf 129205167022219) (lf 129205167022219)) (node (lf 12953460897) (lf 950357387439915022) (lf 12953460897) (lf 12953460897)) (node (lf 778319) (lf 9002893888271801679880) (lf 778319) (lf 778319))) (node (node (lf 114910844559503) (lf 878307490117713936) (lf 8781505956480817807402) (lf 114910844559503)) (node (lf 11142328850567661928462) (lf 8265042151815214858270) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8560262138234951729288) (lf 1004403882979688484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 8707655913298387664908) (lf 16040911047) (lf 16040911047))) (node (node (lf 12282159239) (lf 954873085252239432) (lf 8781695121958818873412) (lf 12282159239)) (node (lf 99517816152213) (lf 7527136372163099492404) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523155985) (lf 1099000916437008432) (lf 44535523155985) (lf 44535523155985)) (node (lf 8255332403) (lf 765699907515662356) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 11208351879) (lf 3408153) (lf 1062950677867495480) (lf 11208351879)) (node (lf 88253503491431971867082756) (lf 7084360455804573614104) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362559517) (lf 1004417075240370184) (lf 4362559517) (lf 4362559517)) (node (lf 5973286937) (lf 936836692550746120) (lf 5973286937) (lf 5973286937))) (node (node (lf 112711552835717) (lf 3440975) (lf 9003056033251550101540) (lf 112711552835717)) (node (lf 59926403964941) (lf 12214255644) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377215173) (lf 950350790772703252) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 7674485122781442850828) (lf 876645) (lf 876645))) (node (node (lf 7674638256168252833928) (lf 107214866432028) (lf 7010591507102250238000) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 954863182198259752) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388872717) (lf 1004399485067329574) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 8781587004781436207116) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715631349897) (lf 900799095143366672) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638441930791) (lf 102266795671606) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858317001) (lf 1071972722139840568) (lf 114912858317001) (lf 114912858317001)) (node (lf 134705544077493) (lf 8707628896098669903892) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1138823) (lf 2056315) (lf 1044925284241702948) (lf 1138823)) (node (lf 1946378261) (lf 7527109330774125920272) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651925142) (lf 123157785346106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 1044949469739343952) (lf 1728659) (lf 1728659))) (node (node (lf 684626317392527492) (lf 3162407) (lf 6272640672762163413028) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 7822320290746845429784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228341815) (lf 1004400582834143244) (lf 4228341815) (lf 4228341815)) (node (lf 1810635) (lf 8707610875103090622472) (lf 1810635) (lf 1810635))) (node (node (lf 927820697673220230) (lf 3514795) (lf 7674674288259443916838) (lf 927820697673220230)) (node (lf 130303739076749) (lf 954876376337989660) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 122607358967856) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 6125057699778824273932) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190675) (lf 819754099167117364) (lf 9002947953457562779696) (lf 99516071190675)) (node (lf 133603213631667) (lf 13690830888) (lf 133603213631667) (lf 133603213631667)) (node (lf 130306155323533) (lf 1004407181917274154) (lf 130306155323533) (lf 130306155323533)) (node (lf 1067481769849749676) (lf 8707601871202370748430) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 828755800662409258) (lf 2483134469)) (node (lf 8191210140627843104918) (lf 774702701744455704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719541) (lf 8265069198701746569292) (lf 106115288719541) (lf 106115288719541)) (node (lf 9002984002601856041108) (lf 5239505895649074839560) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 13624254603) (lf 3178809) (lf 7010555471708161441828) (lf 13624254603)) (node (lf 57727112224777) (lf 10603446300) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592305) (lf 1099000914021089292) (lf 4362592305) (lf 4362592305)) (node (lf 6510321693) (lf 7674647250169005228040) (lf 6510321693) (lf 6510321693))) (node (node (lf 10035389090457605750796) (lf 3178869) (lf 8781713119864653971494) (lf 10035389090457605750796)) (node (lf 7449485327) (lf 7822230222052832739358) (lf 7449485327) (lf 7449485327)) (node (lf 128107132035269) (lf 130856044986478) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 6789167508031340363788) (lf 16443547845) (lf 16443547845))) (node (node (lf 3691192343) (lf 954870335869190202) (lf 8707800052675719594040) (lf 3691192343)) (node (lf 3825639461) (lf 7822338316140471222316) (lf 3825639461) (lf 3825639461)) (node (lf 131405666967695) (lf 950363986791481392) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449944113) (lf 8707718964792682594318) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 1105927) (lf 3375377) (lf 1098975076840013872) (lf 1105927)) (node (lf 1008911880453079192) (lf 864774695634141208) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105015911276699) (lf 1004392885984198664) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827015) (lf 6493920521460625080328) (lf 1827015) (lf 1827015))) (node (node (lf 80999653353768227677749252) (lf 3227973) (lf 7674701308757696561188) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 837768490630152220) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1630403) (lf 1004407180038225934) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 9002947931467330224136) (lf 1826975) (lf 1826975))) (node (node (lf 97317584773261) (lf 878304192119652376) (lf 8707800044979138199594) (lf 97317584773261)) (node (lf 4362477609) (lf 116558836432926) (lf 4362477609) (lf 4362477609)) (node (lf 5302231115) (lf 950373881590972452) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 7231952416195958210572) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10330428896601853558792) (lf 14228414548) (lf 8707908152260916215888) (lf 10330428896601853558792)) (node (lf 134702591025317) (lf 105565196386356) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223439) (lf 1044951123972915250) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 855771900063236116) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 7305658333200028598407) (lf 3522841) (lf 1044939577892864062) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 7084369463003828371480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 3959791645) (lf 1071972718918615048) (lf 3959791645) (lf 3959791645)) (node (lf 14564368537) (lf 1098966279136378888) (lf 14564368537) (lf 14564368537))) (node (node (lf 918828891447050372) (lf 3391829) (lf 6789167522324991524902) (lf 918828891447050372)) (node (lf 3288702989) (lf 954865381221548060) (lf 3288702989) (lf 3288702989)) (node (lf 125907840311429) (lf 950360686377500692) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 6272559594774731063308) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403094675) (lf 107215269134364) (lf 8707691961886615994416) (lf 10403094675)) (node (lf 105564995944592) (lf 918836583665713192) (lf 105564995944592) (lf 105564995944592)) (node (lf 100344237589254090412032012) (lf 950363986120392742) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 8781713105571002810380) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969714099905612644488) (lf 7084261372214724771856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 93696104730989123407757334) (lf 109963377180726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912858284177) (lf 1044951124778221630) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023607) (lf 8781442893991406600212) (lf 2023607) (lf 2023607)))))) (node (node (node (node (node (lf 90117) (lf 2023657) (lf 8781587009179482718228) (lf 90117)) (node (lf 1269787) (lf 900799095143464976) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 7379562422871689527354) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085524113) (lf 1071979319612260414) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 40134926082057) (lf 3408159) (lf 1044942876427747396) (lf 40134926082057)) (node (lf 1026915284114751620) (lf 7084387477402337886232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 532525) (lf 116009215295500) (lf 532525) (lf 532525)) (node (lf 14564270233) (lf 7010501413119470108680) (lf 14564270233) (lf 14564270233))) (node (node (lf 5301739535) (lf 3424599) (lf 6789194543922755797030) (lf 5301739535)) (node (lf 59926403915789) (lf 954868679756480540) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670170696942895236) (lf 1044951121959649300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 747685508469276684) (lf 1876131) (lf 1876131))) (node (node (lf 1220629) (lf 1597468) (lf 8707718983484380266544) (lf 1220629)) (node (lf 92484965266054652776169490) (lf 918839882200645672) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912724082885) (lf 1044957720237375526) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 765699907113009166) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 1335435) (lf 1007733) (lf 792724804620124198) (lf 1335435)) (node (lf 10551960965571011592206) (lf 7600923328666862616592) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 31339772813353) (lf 8265069192104676802624) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632900) (lf 1098994321514725456) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 900803498022609028) (lf 3244331) (lf 8560036937906308562980) (lf 900803498022609028)) (node (lf 31339370061863) (lf 113259898847256) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405471) (lf 950367282910494732) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826971) (lf 8560054936911655288840) (lf 1826971) (lf 1826971))) (node (node (lf 9346855575561) (lf 3342691) (lf 8707718977986822127654) (lf 9346855575561)) (node (lf 1062944631225090188) (lf 810734797835272222) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99135754527527676485877828) (lf 104464342736958) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 7674584201973245181964) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136316053) (lf 12080930868) (lf 9003074054247129382960) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 7527082324569524437036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 1044957720505810986) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909391) (lf 8560054940210190172174) (lf 909391) (lf 909391)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 1062942981286101034) (lf 9463472261)) (node (lf 106113677910169) (lf 900803493189877784) (lf 106113677910169) (lf 106113677910169)) (node (lf 12416639129) (lf 123159530176596) (lf 12416639129) (lf 12416639129)) (node (lf 581655) (lf 6789032397843495747592) (lf 581655) (lf 581655))) (node (node (lf 13624500363) (lf 3244349) (lf 8781442902787499622436) (lf 13624500363)) (node (lf 89464347826477860678582280) (lf 109955994943516) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12953575609) (lf 1004392886386851854) (lf 12953575609) (lf 12953575609)) (node (lf 6241755165) (lf 8781478916191355863048) (lf 6241755165) (lf 6241755165))) (node (node (lf 97316511015053) (lf 3219847) (lf 7231916403891613597738) (lf 97316511015053)) (node (lf 7449600043) (lf 7084387480700872769566) (lf 7449600043) (lf 7449600043)) (node (lf 128107668971721) (lf 950352990869733412) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 8781415867995595816972) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671562903) (lf 900827140743299136) (lf 8781587032269226901566) (lf 10671562903)) (node (lf 3557072917) (lf 123156845821996) (lf 3557072917) (lf 3557072917)) (node (lf 8781650092566125297806) (lf 1044951123838697520) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7047094321) (lf 9002947934765865107470) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 2617368583) (lf 3522833) (lf 1062947379332612146) (lf 2617368583)) (node (lf 352291) (lf 10200875032) (lf 352291) (lf 352291)) (node (lf 138001260109995) (lf 1004399483054063624) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 738678308946083848) (lf 2023575) (lf 2023575))) (node (node (lf 81000834017453136398098436) (lf 3424585) (lf 8707745998485074772004) (lf 81000834017453136398098436)) (node (lf 26941055131661) (lf 1008905279020367900) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734143692805) (lf 1062965520066510862) (lf 46734143692805) (lf 46734143692805)) (node (lf 1585320401457348688) (lf 9003074032256896827400) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 114910844559497) (lf 94562496643100) (lf 9003074050948594499626) (lf 114910844559497)) (node (lf 401425) (lf 900818886352863272) (lf 401425) (lf 401425)) (node (lf 13893197963) (lf 1062972118612672548) (lf 13893197963) (lf 13893197963)) (node (lf 13282128667113555558440) (lf 8560145011103226118156) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 88520954929301) (lf 7822104113566684741648) (lf 9003083079038570184784) (lf 88520954929301)) (node (lf 1098979476296319124) (lf 116560312827956) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510223437) (lf 950363987328352312) (lf 6510223437) (lf 6510223437)) (node (lf 13724904574675183108148) (lf 6493992585651732906004) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 155659) (lf 2007225) (lf 747687708834709540) (lf 155659)) (node (lf 3959676955) (lf 1008885487810969616) (lf 3959676955) (lf 3959676955)) (node (lf 105015642841239) (lf 105565599039546) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322158224) (lf 1044951125180874820) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 84122371432583) (lf 3522847) (lf 1071971071261786192) (lf 84122371432583)) (node (lf 3691323431) (lf 8264979098121896673304) (lf 3691323431) (lf 3691323431)) (node (lf 368669) (lf 950350790235832332) (lf 368669) (lf 368669)) (node (lf 761883) (lf 8781388844198808289288) (lf 761883) (lf 761883))) (node (node (lf 87420906365063) (lf 3473755) (lf 8560081975002093977638) (lf 87420906365063)) (node (lf 130304007577771) (lf 954873077803057180) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893181639) (lf 116009483894820) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 855771899526365196) (lf 1892515) (lf 1892515))) (node (node (lf 46732801155093) (lf 107214463729704) (lf 8560172052492199690288) (lf 46732801155093)) (node (lf 102816619602099) (lf 12885426216) (lf 102816619602099) (lf 102816619602099)) (node (lf 112713566560397) (lf 1098994318696153126) (lf 112713566560397) (lf 112713566560397)) (node (lf 892973) (lf 855771899660582926) (lf 892973) (lf 892973)))) (node (node (node (lf 7158066364012550996100) (lf 1711434936395595868) (lf 936839992696242214) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 7822320286348798918672) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772715033) (lf 123158187999296) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311307415701) (lf 1071984269629177960) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 2885787659) (lf 3162419) (lf 6494019616045590200356) (lf 2885787659)) (node (lf 57728185999399) (lf 810734797835190300) (lf 57728185999399) (lf 57728185999399)) (node (lf 105565935583414) (lf 1044951121422778380) (lf 105565935583414) (lf 105565935583414)) (node (lf 2056395) (lf 7231916385199915925512) (lf 2056395) (lf 2056395))) (node (node (lf 44531361898505) (lf 3375473) (lf 8560226090190170095654) (lf 44531361898505)) (node (lf 3288686607) (lf 900806791724859422) (lf 3288686607) (lf 3288686607)) (node (lf 99135754527527676485861384) (lf 116011631378500) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 6494001588452941152268) (lf 15906709733) (lf 15906709733))) (node (node (lf 954862087250813074) (lf 954870335600754742) (lf 9002839868166017318962) (lf 954862087250813074)) (node (lf 3825639475) (lf 7379535393577343860780) (lf 3825639475) (lf 3825639475)) (node (lf 8707854107422429315212) (lf 1071979318270083114) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040935630) (lf 7231916388498450808846) (lf 16040935630) (lf 16040935630)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 828759099197292592) (lf 10000375941)) (node (lf 123708011454623) (lf 1008889885857382424) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953526425) (lf 1004379691844468744) (lf 12953526425) (lf 12953526425)) (node (lf 1827033) (lf 8707493781512778776584) (lf 1827033) (lf 1827033))) (node (node (lf 24740957888523) (lf 3375425) (lf 9002812838871671652388) (lf 24740957888523)) (node (lf 102815948431499) (lf 327708) (lf 102815948431499) (lf 102815948431499)) (node (lf 106115288670369) (lf 1004396184921784334) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 8707718961494147710984) (lf 14832804045) (lf 14832804045))) (node (node (lf 114908697059465) (lf 79169333723152) (lf 8781442906086034505770) (lf 114908697059465)) (node (lf 7449403407) (lf 7600923336363444011038) (lf 7449403407) (lf 7449403407)) (node (lf 8560262142083443769540) (lf 950357388916310052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 7231916387398939181068) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282159251) (lf 1008913531800387648) (lf 8560226106682844512324) (lf 12282159251)) (node (lf 101716973740197) (lf 7527109350565335220276) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523156041) (lf 1071972721602969648) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657384043480219696) (lf 9003074035555431710734) (lf 1657384043480219696) (lf 1657384043480219696)))) (node (node (node (lf 11208302727) (lf 3293461) (lf 882806692772347960) (lf 11208302727)) (node (lf 1400995) (lf 7822194189957278826520) (lf 1400995) (lf 1400995)) (node (lf 1126004372998013082) (lf 950363984107126792) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385241) (lf 801728703729385480) (lf 5973385241) (lf 5973385241))) (node (node (lf 95117487743109) (lf 3457357) (lf 9002947946860493013028) (lf 95117487743109)) (node (lf 59926403964965) (lf 900819985864507420) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747322053) (lf 1098994317085540366) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101206689) (lf 6493893502061884063756) (lf 15101206689) (lf 15101206689))) (node (node (lf 7674638247921714299016) (lf 100060054863900) (lf 8707664940288851722288) (lf 7674638247921714299016)) (node (lf 4362477609) (lf 837769590141796392) (lf 4362477609) (lf 4362477609)) (node (lf 59928551710789) (lf 950352991003951142) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 8707745985290935238668) (lf 1925227) (lf 1925227))) (node (node (lf 88520954912905) (lf 810727101253779472) (lf 9003083094431732973676) (lf 88520954912905)) (node (lf 34638441930803) (lf 7527109351664846848054) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750363153) (lf 1044951124375568440) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443547861) (lf 9002749779680795328532) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1204357) (lf 1777849) (lf 828752502127525924) (lf 1204357)) (node (lf 12550627475) (lf 98965710602256) (lf 12550627475) (lf 12550627475)) (node (lf 135802505322663) (lf 112162668904506) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745107) (lf 1098994320709419076) (lf 1745107) (lf 1745107))) (node (node (lf 110510650499205) (lf 3260709) (lf 1099005863165591656) (lf 110510650499205)) (node (lf 126456052375714) (lf 7600923333064909127704) (lf 126456052375714) (lf 126456052375714)) (node (lf 4362592311) (lf 950356287794053132) (lf 4362592311) (lf 4362592311)) (node (lf 104576584825608356753915930) (lf 7010510420318724866056) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 113810124955783) (lf 3440993) (lf 7010564480006927826982) (lf 113810124955783)) (node (lf 97318390243469) (lf 954875276826345500) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893165191) (lf 116009886548010) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 1062937482385784844) (lf 1990851) (lf 1990851))) (node (node (lf 83418980840614172431630340) (lf 1597480) (lf 8560226095687728234544) (lf 83418980840614172431630340)) (node (lf 133603213615283) (lf 13422362664) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912724033677) (lf 950360687853895722) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 1071944681774759950) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 1098969579281874982) (lf 2483101701)) (node (lf 105014166282383) (lf 116557896908816) (lf 105014166282383) (lf 105014166282383)) (node (lf 11511056563710617616424) (lf 8265069196502723313736) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9003002018649834406084) (lf 1099008065611399276) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 9597722763) (lf 3359031) (lf 8707628904894762926116) (lf 9597722763)) (node (lf 57727649128485) (lf 927828389891653660) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015844192414) (lf 1071972719187050508) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510321749) (lf 8781442887394336833544) (lf 6510321749) (lf 6510321749))) (node (node (lf 44533509398541) (lf 3482023) (lf 8707908129171172032550) (lf 44533509398541)) (node (lf 7449485351) (lf 8264916051025648255006) (lf 7449485351) (lf 7449485351)) (node (lf 128107132035271) (lf 127558315409512) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 8781397853597086302220) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237015) (lf 864793393975787578) (lf 7674728341350577111096) (lf 1237015)) (node (lf 3557187605) (lf 105564659515436) (lf 3557187605) (lf 3557187605)) (node (lf 100949364644900102929465358) (lf 1004400585250062384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976913) (lf 8781442890692871716878) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 13221666949) (lf 3260685) (lf 1044931881311469616) (lf 13221666949)) (node (lf 123708011454609) (lf 86871619387416) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228341803) (lf 116009215262728) (lf 4228341803) (lf 4228341803)) (node (lf 1728711) (lf 7010402333927667777544) (lf 1728711) (lf 1728711))) (node (node (lf 42333143965709) (lf 3547567) (lf 8707691955289546227748) (lf 42333143965709)) (node (lf 837764100167843978) (lf 954857684640038940) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 869299194036617376) (lf 950360685974847502) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 778271) (lf 8560226073697495678984) (lf 778271) (lf 778271))) (node (node (lf 88520417976457) (lf 13087408144) (lf 9002866885365735079978) (lf 88520417976457)) (node (lf 1450033) (lf 109961766567966) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443769480) (lf 950363985986175012) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 8781442889593360089100) (lf 16040911015) (lf 16040911015))) (node (node (lf 6715326495144419672198) (lf 13423370312) (lf 9003056050843736145988) (lf 6715326495144419672198)) (node (lf 134702322573477) (lf 7600923348458071916596) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412361) (lf 950360688390766642) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 792721505279934484) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13355835527) (lf 3424537) (lf 1071957877122252856) (lf 13355835527)) (node (lf 88255274414894044227608610) (lf 7822230218754297856024) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 532539) (lf 1044951121154342920) (lf 532539) (lf 532539)) (node (lf 15101272277) (lf 1044923083607834632) (lf 15101272277) (lf 15101272277))) (node (node (lf 774698310208405636) (lf 3457359) (lf 8781713118765142343716) (lf 774698310208405636)) (node (lf 3288703013) (lf 864793387331960860) (lf 3288703013) (lf 3288703013)) (node (lf 117111478853765) (lf 950352989795991572) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 8559928838321111941132) (lf 942183) (lf 942183))) (node (node (lf 1204243) (lf 105557411520540) (lf 7231952435987167510576) (lf 1204243)) (node (lf 105564995944592) (lf 12214255656) (lf 105564995944592) (lf 105564995944592)) (node (lf 59928820162573) (lf 950357389050527782) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 8707908114877520871436) (lf 16846266603) (lf 16846266603))) (node (node (lf 119307817394313) (lf 1008885487810871312) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638307680295) (lf 7527136373262611120182) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573325) (lf 1098994319904112696) (lf 123709085573325) (lf 123709085573325)) (node (lf 1103514964915290292) (lf 7674638249566820237332) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204359) (lf 1007675) (lf 1062939682751217700) (lf 1204359)) (node (lf 1946378253) (lf 8264979093723850162192) (lf 1946378253) (lf 1946378253)) (node (lf 9076626847213796245654) (lf 109964048269376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 1062965524495695952) (lf 1744981) (lf 1744981))) (node (node (lf 7379382255801213173892) (lf 3211559) (lf 6494001601647080685604) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 8265042148516679974936) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576148511) (lf 950360685840629772) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056413) (lf 8781397851398063046664) (lf 2056413) (lf 2056413))) (node (node (lf 927828394321764490) (lf 3539297) (lf 8560118003799113007142) (lf 927828394321764490)) (node (lf 792728653582860428) (lf 1008919572671741980) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57729796874309) (lf 116010423418930) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 6272631652368769122316) (lf 7852597349) (lf 7852597349))) (node (node (lf 117108257235091) (lf 878304193998700596) (lf 8707908134668730171440) (lf 117108257235091)) (node (lf 133602945163411) (lf 1008919572671741992) (lf 133602945163411) (lf 133602945163411)) (node (lf 130306960629957) (lf 950367284923760682) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307833036972) (lf 6494001589552452780046) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 855777398426681386) (lf 4630618117)) (node (lf 8191210140627843104910) (lf 810731499300290584) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 101717107974297) (lf 116561923440716) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002017000365523092) (lf 720652915320127496) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 10403045515) (lf 3211577) (lf 7231916400593078714404) (lf 10403045515)) (node (lf 31339370061833) (lf 98959536488476) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356228145) (lf 950340894765252622) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820749) (lf 8707664918298619166728) (lf 6241820749) (lf 6241820749))) (node (node (lf 10035389090457605750792) (lf 3277173) (lf 9003074048749571244070) (lf 10035389090457605750792)) (node (lf 4228210727) (lf 8264952079822667284510) (lf 4228210727) (lf 4228210727)) (node (lf 114912455598217) (lf 130856850292846) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 7231889365801174908940) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080563219) (lf 1008913531397734458) (lf 8781587028970692018232) (lf 2080563219)) (node (lf 3825639445) (lf 112161729380396) (lf 3825639445) (lf 3825639445)) (node (lf 131405532717199) (lf 1004407182319927344) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449747505) (lf 8781505941087655018510) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 1006706695) (lf 3408145) (lf 828760198708920370) (lf 1006706695)) (node (lf 1008911880453079184) (lf 900803493189976088) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 138001528610995) (lf 950350789967396872) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023647) (lf 7231790284410349322248) (lf 2023647) (lf 2023647))) (node (node (lf 81000833945388945089052676) (lf 3260741) (lf 8560145024297365651492) (lf 81000833945388945089052676)) (node (lf 1053944578863022218) (lf 864790088797028380) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1663171) (lf 950367283044712462) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 8707908112678497615880) (lf 1843297) (lf 1843297))) (node (node (lf 114909770817677) (lf 878307490654584856) (lf 8781587021274110623786) (lf 114909770817677)) (node (lf 3288670225) (lf 123155906297886) (lf 3288670225) (lf 3288670225)) (node (lf 13893214411) (lf 1004417077119418404) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 7674674273965792755724) (lf 1908841) (lf 1908841))) (node (node (lf 10330573011789929414664) (lf 14228676692) (lf 8781695128555888640080) (lf 10330573011789929414664)) (node (lf 134702591025301) (lf 109963242962996) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412305) (lf 1062965522482430002) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 936836693356052500) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1122313) (lf 3375389) (lf 1062953976402378814) (lf 1122313)) (node (lf 99517413499013) (lf 7379517368183718068248) (lf 99517413499013) (lf 99517413499013)) (node (lf 483373) (lf 1098994316682887176) (lf 483373) (lf 483373)) (node (lf 15101272265) (lf 6125057697579801018376) (lf 15101272265) (lf 15101272265))) (node (node (lf 918828891648401540) (lf 3424597) (lf 7010528451209908797478) (lf 918828891648401540)) (node (lf 7315267629) (lf 1008908577555300380) (lf 7315267629) (lf 7315267629)) (node (lf 125908377182341) (lf 950363984912433172) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 6493920523659648335884) (lf 1892581) (lf 1892581))) (node (node (lf 12013707411) (lf 109964249595932) (lf 8781478938181588418608) (lf 12013707411)) (node (lf 12886352016) (lf 927843783054671912) (lf 12886352016) (lf 12886352016)) (node (lf 100344827885064449117683724) (lf 1004407181648838694) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 9003074034455920082956) (lf 16040943819) (lf 16040943819))) (node (node (lf 7969822190145161576596) (lf 86871082516496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091763) (lf 112162400469046) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573265) (lf 1044957721847988286) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880247) (lf 6789203541226405904404) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 155653) (lf 2023609) (lf 8707908119275567382548) (lf 155653)) (node (lf 2080612379) (lf 918813493921382416) (lf 2080612379) (lf 2080612379)) (node (lf 101717107859607) (lf 7527136375461634375738) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322191048) (lf 1098994320306765886) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 79790579942186610048679940) (lf 3440927) (lf 1062957274937262148) (lf 79790579942186610048679940)) (node (lf 1026919682161262724) (lf 7379535382582227583000) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 532509) (lf 122606285062156) (lf 532509) (lf 532509)) (node (lf 1777817) (lf 7674584199774221926408) (lf 1777817) (lf 1777817))) (node (node (lf 5301854223) (lf 3359067) (lf 7010555472807673069606) (lf 5301854223)) (node (lf 7315234829) (lf 1008911876090232860) (lf 7315234829) (lf 7315234829)) (node (lf 8412670172895966150788) (lf 1062965520469164052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 765699906978791436) (lf 1925351) (lf 1925351))) (node (node (lf 46730922074131) (lf 878304192522305566) (lf 8781505959779352690736) (lf 46730922074131)) (node (lf 92487031319406406334308386) (lf 927847081589604392) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130306155323595) (lf 1062965521677123622) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 792721504877281294) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1597579) (lf 1007725) (lf 801732003874881574) (lf 1597579)) (node (lf 10551960982613777399830) (lf 8265006115321614434320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 31339772813337) (lf 113262583201856) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762089264516544363790356) (lf 1062977069569114216) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 1138699) (lf 3260715) (lf 8707610890496253411364) (lf 1138699)) (node (lf 26940786663433) (lf 116558433779736) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691372703) (lf 1004410478438940684) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 8707628889501600137224) (lf 1728715) (lf 1728715))) (node (node (lf 26939175854093) (lf 3211625) (lf 8781505954281794551846) (lf 26939175854093)) (node (lf 1062946280693858444) (lf 819741997224230942) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 99135164195684672269221896) (lf 116011228725310) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 8560027917512914272268) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136283269) (lf 13087703092) (lf 9003083061446384140336) (lf 117110136283269)) (node (lf 8929061900174174208146) (lf 8264952087519248678956) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8117504253868195217548) (lf 1062965521945559082) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877774) (lf 8781415869095107444750) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1071950180540858410) (lf 10000343173)) (node (lf 123705863954585) (lf 918817891967795224) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288703129) (lf 116007872749580) (lf 106115288703129) (lf 106115288703129)) (node (lf 974871) (lf 7010393326728413020168) (lf 974871) (lf 974871))) (node (node (lf 7453250302387237781643) (lf 3277117) (lf 9002803831672416895012) (lf 7453250302387237781643)) (node (lf 89464347826477860678565896) (lf 112155286634524) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115691323553) (lf 950350790370050062) (lf 106115691323553) (lf 106115691323553)) (node (lf 761885) (lf 9002839845076273135624) (lf 761885) (lf 761885))) (node (node (lf 114908697059469) (lf 3391869) (lf 7674638261661448142890) (lf 114908697059469)) (node (lf 7449436175) (lf 8264979101420431556638) (lf 7449436175) (lf 7449436175)) (node (lf 119311039013001) (lf 1004396186398179364) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274535) (lf 9002776796880513089548) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268893319) (lf 918841539252813888) (lf 9002947961154144174142) (lf 10268893319)) (node (lf 7852171301) (lf 7822239241346715402292) (lf 7852171301) (lf 7852171301)) (node (lf 8781650092566125265038) (lf 1044957720908464176) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657385143260479568) (lf 8707908115977032499214) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 4764852231) (lf 3178773) (lf 1071954578587369522) (lf 4764852231)) (node (lf 417827) (lf 6715389545532692463640) (lf 417827) (lf 417827)) (node (lf 855786745484361882) (lf 950357387037261832) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002143725928598) (lf 747685508200841224) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 95117487743115) (lf 3457353) (lf 8560226089090658467876) (lf 95117487743115)) (node (lf 59926672416811) (lf 12080021532) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681079912863791333380) (lf 1062972117136277518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 720654015100207116) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 114910844690577) (lf 98966985670684) (lf 9003083058147849257002) (lf 114910844690577)) (node (lf 3288703017) (lf 954862082686615592) (lf 3288703017) (lf 3288703017)) (node (lf 15772246155) (lf 1071972720797663268) (lf 15772246155) (lf 15772246155)) (node (lf 15638257865) (lf 8707718963693170966540) (lf 15638257865) (lf 15638257865))) (node (node (lf 84122774184073) (lf 83572547584016) (lf 8781713156148537688168) (lf 84122774184073)) (node (lf 1098977826827436180) (lf 123157382692916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53331750395921) (lf 1004407182856798264) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662549) (lf 6567779561946705330196) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443580601) (lf 765702107344224292) (lf 77978150488493595035746308)) (node (lf 10671579283) (lf 9664004112) (lf 10671579283) (lf 10671579283)) (node (lf 135802505322675) (lf 7527172404258653405242) (lf 135802505322675) (lf 135802505322675)) (node (lf 1008921229187940496) (lf 1062965523690389572) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 110510650499207) (lf 3178789) (lf 1098992669026058320) (lf 110510650499207)) (node (lf 88859811120682653817520134) (lf 102264782405656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11658630516849915559964) (lf 1004393985764278284) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1007691) (lf 6272640657369000624136) (lf 1007691) (lf 1007691))) (node (node (lf 113809185431687) (lf 3318163) (lf 8707655927592038826022) (lf 113809185431687)) (node (lf 95119232770189) (lf 1008916274136809500) (lf 95119232770189) (lf 95119232770189)) (node (lf 15503794375) (lf 122606553661476) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 882793497290637324) (lf 1990891) (lf 1990891))) (node (node (lf 46731190509573) (lf 107214597963816) (lf 8707746005082144538672) (lf 46731190509573)) (node (lf 100617462112403) (lf 927851479636181032) (lf 100617462112403) (lf 100617462112403)) (node (lf 130305886871693) (lf 950356289807319082) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 936836692953399310) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1089541) (lf 1843393) (lf 1044926383753330726) (lf 1089541)) (node (lf 88521357615247) (lf 7600977371862391160848) (lf 88521357615247) (lf 88521357615247)) (node (lf 31339638497305) (lf 7600977402648716738632) (lf 31339638497305) (lf 31339638497305)) (node (lf 134704738771093) (lf 1099005866588143720) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 5033271307) (lf 3227955) (lf 6789167521225479897124) (lf 5033271307)) (node (lf 57727112241161) (lf 819741997224149020) (lf 57727112241161) (lf 57727112241161)) (node (lf 864796144299327646) (lf 1044957718492545036) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1663131) (lf 7674638242969750470664) (lf 1663131) (lf 1663131))) (node (node (lf 44533509398543) (lf 3408241) (lf 8707800042780114944038) (lf 44533509398543)) (node (lf 7449485355) (lf 10603528222) (lf 7449485355) (lf 7449485355)) (node (lf 114912455614661) (lf 116012436684880) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 6789149493632830849036) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230218758660702340) (lf 12214255651) (lf 8781505960878864318514) (lf 7822230218758660702340)) (node (lf 31339638579237) (lf 7822257251347178405932) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 1098994318964588586) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040902862) (lf 7674638246268285353998) (lf 16040902862) (lf 16040902862)))) (node (node (node (lf 11074117765) (lf 3293449) (lf 855780696961564720) (lf 11074117765)) (node (lf 106113677861009) (lf 10200776728) (lf 106113677861009) (lf 106113677861009)) (node (lf 864792845495992472) (lf 950337595827666952) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777863) (lf 720654014831771656) (lf 1777863) (lf 1777863))) (node (node (lf 42333143932939) (lf 3440961) (lf 7010591500505180471332) (lf 42333143932939)) (node (lf 129205167038635) (lf 810742494416699420) (lf 129205167038635) (lf 129205167038635)) (node (lf 12953526449) (lf 950356287928270862) (lf 12953526449) (lf 12953526449)) (node (lf 123160135106764) (lf 7674728314962298044424) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 97317584773263) (lf 107212047613968) (lf 9002803834970951778346) (lf 97317584773263)) (node (lf 7449600015) (lf 7822284265248361283614) (lf 7449600015) (lf 7449600015)) (node (lf 7969930299079227113608) (lf 1004400584444756004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 7674638245168773726220) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671546503) (lf 12886237248) (lf 8707800059272789360708) (lf 10671546503)) (node (lf 101716973740181) (lf 8264979113515059462196) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412365) (lf 1071979318672736304) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990771) (lf 738678309751390228) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13355786375) (lf 3326229) (lf 936849888300892216) (lf 13355786375)) (node (lf 1466531) (lf 8264916047727113371672) (lf 1466531) (lf 1466531)) (node (lf 1126002723126591642) (lf 950367282642059272) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288969) (lf 828750301493657608) (lf 6510288969) (lf 6510288969))) (node (node (lf 112709673787525) (lf 3359055) (lf 8707908128071660404772) (lf 112709673787525)) (node (lf 3020251149) (lf 918834384642424860) (lf 3020251149) (lf 3020251149)) (node (lf 125907840344261) (lf 116009215361044) (lf 125907840344261) (lf 125907840344261)) (node (lf 8302034753247350751392) (lf 6789041407241773760524) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7674638256168252850316) (lf 107214597963804) (lf 8781451916583824146480) (lf 7674638256168252850316)) (node (lf 3288670225) (lf 864791188308672552) (lf 3288670225) (lf 3288670225)) (node (lf 42336231399437) (lf 1004396186532397094) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 8560226075896518934540) (lf 7315742763) (lf 7315742763))) (node (node (lf 101715631349909) (lf 837748699420655632) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339772796967) (lf 7822257256844736544822) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436416017) (lf 1044957721445335096) (lf 5436416017) (lf 5436416017)) (node (lf 16443547829) (lf 8707610881700160389140) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1335429) (lf 15638143161) (lf 855774099891798052) (lf 1335429)) (node (lf 12550627467) (lf 100065222246416) (lf 12550627467) (lf 12550627467)) (node (lf 7010591510958326464662) (lf 113262180548666) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728707) (lf 1044949469739245648) (lf 1728707) (lf 1728707))) (node (node (lf 110511187370117) (lf 3309861) (lf 1071986464424575084) (lf 110511187370117)) (node (lf 126455045701766) (lf 7822284261949826400280) (lf 126455045701766) (lf 126455045701766)) (node (lf 35738356211743) (lf 1004399483322499084) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 7674593206973476683784) (lf 1827037) (lf 1827037))) (node (node (lf 711647915559436422) (lf 3473761) (lf 8707664934791293583398) (lf 711647915559436422)) (node (lf 130304007577765) (lf 1008918473160097820) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503777927) (lf 122606956314666) (lf 15503777927) (lf 15503777927)) (node (lf 1990819) (lf 1071944681640542220) (lf 1990819) (lf 1990819))) (node (node (lf 83418980840616371454885892) (lf 11544059948) (lf 8707800048277673082928) (lf 83418980840616371454885892)) (node (lf 133602810945683) (lf 927853678659469352) (lf 133602810945683) (lf 133602810945683)) (node (lf 130306960662733) (lf 1004403883382341674) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833233612) (lf 6493992582353198022670) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 4630585349) (lf 3227907) (lf 792727003643379754) (lf 4630585349)) (node (lf 87421577519247) (lf 123154966773776) (lf 87421577519247) (lf 87421577519247)) (node (lf 11511056563710617616408) (lf 116561655005256) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8117540287063797563540) (lf 1099009165123027054) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 10403029131) (lf 3424567) (lf 8781415881189735350308) (lf 10403029131)) (node (lf 31338833158153) (lf 954849988058529820) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 1071979316256817164) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 9002803816279254106120) (lf 6510321741) (lf 6510321741))) (node (node (lf 44533509398537) (lf 3506545) (lf 8781695105466144456742) (lf 44533509398537)) (node (lf 4228259855) (lf 94568603549726) (lf 4228259855) (lf 4228259855)) (node (lf 128106595147913) (lf 129756533358700) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 9002758782482003574796) (lf 15906676933) (lf 15906676933))) (node (node (lf 1677910035) (lf 878307492936286266) (lf 8707746009480191049784) (lf 1677910035)) (node (lf 7852171315) (lf 7822320301741961707564) (lf 7852171315) (lf 7852171315)) (node (lf 100949364644900102929432590) (lf 950360688256548912) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976881) (lf 7674674275065304383502) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 13221798021) (lf 3293453) (lf 1062946279820984368) (lf 13221798021)) (node (lf 864779649745617040) (lf 810731499300388888) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 3959840811) (lf 122606285029384) (lf 3959840811) (lf 3959840811)) (node (lf 2023635) (lf 7674485120582419595272) (lf 2023635) (lf 2023635))) (node (node (lf 42334217707533) (lf 3178821) (lf 8781478931584518651940) (lf 42334217707533)) (node (lf 1053944578930204834) (lf 11543085084) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 565315) (lf 1004403881503293454) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 8707800026287440527368) (lf 1843423) (lf 1843423))) (node (node (lf 97316510998665) (lf 107212584484888) (lf 8707746001783609655338) (lf 97316510998665)) (node (lf 3288703017) (lf 112160789856286) (lf 3288703017) (lf 3288703017)) (node (lf 8560262142083443753096) (lf 1004407181514620964) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 9002803818478277361676) (lf 16577781927) (lf 16577781927))) (node (node (lf 1253401) (lf 13691805772) (lf 8781713136357328388164) (lf 1253401)) (node (lf 134702322573461) (lf 7822284277342989189172) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465225) (lf 950367285460631602) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 801728704534691860) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11208417415) (lf 3473689) (lf 1098979474886524984) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 8264952076524132401176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 3959857181) (lf 1044957718224109576) (lf 3959857181) (lf 3959857181)) (node (lf 14564368585) (lf 1062937482117349384) (lf 14564368585) (lf 14564368585))) (node (node (lf 918813498284261508) (lf 3490127) (lf 9003074047650059616292) (lf 918813498284261508)) (node (lf 26941055082509) (lf 918836583665713180) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377247941) (lf 950356288330924052) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 8781289767206029213708) (lf 942187) (lf 942187))) (node (node (lf 3422724115) (lf 105564055535644) (lf 7674674293757002055728) (lf 3422724115)) (node (lf 12886352044) (lf 864793387331960872) (lf 12886352044) (lf 12886352044)) (node (lf 59928551661581) (lf 950360687585460262) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 8781695091172493295628) (lf 15906726091) (lf 15906726091))) (node (node (lf 119309428007049) (lf 9663905808) (lf 119309428007049) (lf 119309428007049)) (node (lf 93694038668630720082395158) (lf 7822284278442500816950) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912858316945) (lf 950367286265937982) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023667) (lf 8560081965106489327636) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1335431) (lf 16846315707) (lf 1071946882005975076) (lf 1335431)) (node (lf 1946329101) (lf 102264245534736) (lf 1946329101) (lf 1946329101)) (node (lf 9076653869361651826838) (lf 7600977398250670227520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972254741) (lf 1062972121565462608) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 900799099506311300) (lf 3227943) (lf 6789149506826970382372) (lf 900799099506311300)) (node (lf 31338833174565) (lf 109961363914776) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228341791) (lf 1004403881369075724) (lf 4228341791) (lf 4228341791)) (node (lf 1810587) (lf 6494019600652427411464) (lf 1810587) (lf 1810587))) (node (node (lf 927828394321764486) (lf 3162467) (lf 8707691956389057855526) (lf 927828394321764486)) (node (lf 1062946280693907620) (lf 13825064988) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535120437257) (lf 122607493185586) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 6493992581253686394892) (lf 7047258181) (lf 7047258181))) (node (node (lf 117110136283283) (lf 864790095440904244) (lf 8781695110963702595632) (lf 117110136283283)) (node (lf 133603213598867) (lf 13825065000) (lf 133603213598867) (lf 133603213598867)) (node (lf 121509793800333) (lf 950373881993625642) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307430383788) (lf 8707610878401625505806) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 882798996190953514) (lf 2483200005)) (node (lf 8191210140627843072142) (lf 819738698689249304) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12416639157) (lf 123158993305676) (lf 12416639157) (lf 12416639157)) (node (lf 729159) (lf 6051162634893771505672) (lf 729159) (lf 729159))) (node (node (lf 11476787339) (lf 3277113) (lf 7674638258362913259556) (lf 11476787339)) (node (lf 57728186064937) (lf 100059182333980) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362543153) (lf 116009215311886) (lf 4362543153) (lf 4362543153)) (node (lf 761941) (lf 7674674271766769500168) (lf 761941) (lf 761941))) (node (node (lf 10035389090457605734408) (lf 3252619) (lf 9003083055948826001446) (lf 10035389090457605734408)) (node (lf 2886000655) (lf 98966650126366) (lf 2886000655) (lf 2886000655)) (node (lf 128107668906181) (lf 134154579869812) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 7674611223571009454092) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080563207) (lf 12482723875) (lf 9002947957855609290808) (lf 2080563207)) (node (lf 7852204085) (lf 113261241024556) (lf 7852204085) (lf 7852204085)) (node (lf 131405532684431) (lf 950367285326413872) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315726417) (lf 9002866869972572291086) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 1543577607) (lf 3440913) (lf 855781796473192498) (lf 1543577607)) (node (lf 1008911880453030032) (lf 927825091356852248) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105015911211163) (lf 950352988990685192) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826967) (lf 7674512142180183867400) (lf 1826967) (lf 1826967))) (node (node (lf 81000834017446539126980612) (lf 3293509) (lf 8707718976887310499876) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 900818886352863260) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 1004417075643023374) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 8781695088973470040072) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114910844559501) (lf 13087473688) (lf 9002947950159027896362) (lf 114910844559501)) (node (lf 401449) (lf 954857684640038952) (lf 401449) (lf 401449)) (node (lf 15772262603) (lf 1044951123033391140) (lf 15772262603) (lf 15772262603)) (node (lf 7047274537) (lf 8560117989505461846028) (lf 7047274537) (lf 7047274537))) (node (node (lf 10330573028832560988180) (lf 15033983072) (lf 9003056057440805912656) (lf 10330573028832560988180)) (node (lf 134702322458773) (lf 112162266251316) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465169) (lf 1071972721737187378) (lf 5436465169) (lf 5436465169)) (node (lf 7852679253) (lf 1044923084413141012) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 22541666230281) (lf 3391773) (lf 1071961175657136190) (lf 22541666230281)) (node (lf 125906229502117) (lf 7527091320773662916632) (lf 125906229502117) (lf 125906229502117)) (node (lf 483357) (lf 1004380791624548364) (lf 483357) (lf 483357)) (node (lf 1843417) (lf 6272631650169745866760) (lf 1843417) (lf 1843417))) (node (node (lf 1171471) (lf 3473749) (lf 8560054953404329705510) (lf 1171471)) (node (lf 59926672416781) (lf 12482723868) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172896167502018) (lf 1004407180440879124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 8559955859918876213260) (lf 1925349) (lf 1925349))) (node (node (lf 12013723795) (lf 113260637044764) (lf 9002839867066505691184) (lf 12013723795)) (node (lf 105564995944592) (lf 1008908577555300392) (lf 105564995944592) (lf 105564995944592)) (node (lf 100344827939109294114947084) (lf 950367284655325222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 8707529813608332689422) (lf 16040943787) (lf 16040943787))) (node (node (lf 7969822186296669536392) (lf 810727101253877776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107957927) (lf 113261912113206) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556937) (lf 1062965523287736382) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 9002839851673342902292) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 90119) (lf 16577798329) (lf 9003056024455457079316) (lf 90119)) (node (lf 1946378251) (lf 927820693310341136) (lf 1946378251) (lf 1946378251)) (node (lf 135802102669479) (lf 7600923351756606799930) (lf 135802102669479) (lf 135802102669479)) (node (lf 941365585509941392) (lf 1099000917376532542) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 79791760605864921497911300) (lf 3473695) (lf 1044949473497514064) (lf 79791760605864921497911300)) (node (lf 8412526040113556504708) (lf 7527109335172172431384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 434221) (lf 950349690724188172) (lf 434221) (lf 434221)) (node (lf 761931) (lf 8560027915313891016712) (lf 761931) (lf 761931))) (node (node (lf 87420906365067) (lf 3391835) (lf 7231916401692590342182) (lf 87420906365067)) (node (lf 97318390292645) (lf 12885426204) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630279) (lf 1071972719723921428) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 792721504743063564) (lf 1990887) (lf 1990887))) (node (node (lf 29139004497941) (lf 878307491057238046) (lf 9002866888664269963312) (lf 29139004497941)) (node (lf 92487031301390908245950482) (lf 954868679756480552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724082829) (lf 1071972720931880998) (lf 114912724082829) (lf 114912724082829)) (node (lf 893029) (lf 801728704132038670) (lf 893029) (lf 893029)))) (node (node (node (lf 1335443) (lf 958573) (lf 828753601639153702) (lf 1335443)) (node (lf 10551960982613777399822) (lf 105562780467216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953558569) (lf 8265096213702441074752) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632852) (lf 1062977070374420584) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 1006739467) (lf 3326251) (lf 8781397866791225835556) (lf 1006739467)) (node (lf 57727649128487) (lf 123155503644696) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015911309471) (lf 950373879980359692) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056403) (lf 6567833598545164107784) (lf 2056403) (lf 2056403))) (node (node (lf 44531361898509) (lf 3342697) (lf 9002866883166711824422) (lf 44531361898509)) (node (lf 3288686631) (lf 837756396002148382) (lf 3288686631) (lf 3288686631)) (node (lf 99135754491495030974873608) (lf 104464342835262) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7852564517) (lf 8707601870102859120652) (lf 7852564517) (lf 7852564517))) (node (node (lf 810731505810817156) (lf 878304194132918326) (lf 7674674294856513683506) (lf 810731505810817156)) (node (lf 8929061901273685835922) (lf 98967589650476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8707800064226900869260) (lf 1062972119015325738) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040935654) (lf 6789194530728616263694) (lf 16040935654) (lf 16040935654)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 1098971778305130538) (lf 11074084997)) (node (lf 106113677910161) (lf 927825091356753944) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953526453) (lf 116010288668720) (lf 12953526453) (lf 12953526453)) (node (lf 103367511432038938879508502) (lf 7674476113383164837896) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 1155085) (lf 3309885) (lf 6789203550022498926628) (lf 1155085)) (node (lf 1400875) (lf 116553870016540) (lf 1400875) (lf 1400875)) (node (lf 12953575601) (lf 1004393985898496014) (lf 12953575601) (lf 12953575601)) (node (lf 15101305045) (lf 7674701293364533772296) (lf 15101305045) (lf 15101305045))) (node (node (lf 88520417992841) (lf 3416479) (lf 8560081977201117233194) (lf 88520417992841)) (node (lf 4228177935) (lf 102265185058846) (lf 4228177935) (lf 4228177935)) (node (lf 128107132035209) (lf 950356289404665892) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 6789194529629104635916) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282175639) (lf 927847087293972544) (lf 8781713133058793504830) (lf 12282175639)) (node (lf 7852171285) (lf 100067638165556) (lf 7852171285) (lf 7852171285)) (node (lf 8781650092016033906830) (lf 1062965522348212272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657385143260282928) (lf 8781695092272004923406) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 9597689991) (lf 3227925) (lf 1098976176351641650) (lf 9597689991)) (node (lf 1351843) (lf 6862963498122637312024) (lf 1351843) (lf 1351843)) (node (lf 1126004372998078634) (lf 950360685572194312) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288981) (lf 765699906710355976) (lf 6510288981) (lf 6510288981))) (node (node (lf 112709673787531) (lf 3490121) (lf 8707800041680603316260) (lf 112709673787531)) (node (lf 3020251173) (lf 837769590141796380) (lf 3020251173) (lf 3020251173)) (node (lf 97926681115941660810297348) (lf 1071972719321268238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101304993) (lf 6124958620587021942796) (lf 15101304993) (lf 15101304993))) (node (node (lf 6493974569610265067656) (lf 107214463729692) (lf 7674647272159237783600) (lf 6493974569610265067656)) (node (lf 3288702993) (lf 1008905279020367912) (lf 3288702993) (lf 3288702993)) (node (lf 8634004080183119200394) (lf 1071979317867429924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241481) (lf 8781505939988143390732) (lf 15638241481) (lf 15638241481))) (node (node (lf 101715094462613) (lf 79167521783824) (lf 9003074085033454960744) (lf 101715094462613)) (node (lf 1098979476296204436) (lf 7084387493895012302902) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5436448785) (lf 950367285863284792) (lf 5436448785) (lf 5436448785)) (node (lf 16443662517) (lf 6789140490831622602772) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1106053) (lf 1908953) (lf 792723705108496420) (lf 1106053)) (node (lf 10671579275) (lf 6715389541134645952528) (lf 10671579275) (lf 10671579275)) (node (lf 100617327796375) (lf 109963645616186) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728595) (lf 1071972722945146948) (lf 1728595) (lf 1728595))) (node (node (lf 110511187370119) (lf 3195173) (lf 1062977066146562152) (lf 110511187370119)) (node (lf 127005875298439) (lf 7379562404179991855128) (lf 127005875298439) (lf 127005875298439)) (node (lf 1564735) (lf 950352989259120652) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 6494001586253917896712) (lf 614427) (lf 614427))) (node (node (lf 113810124972175) (lf 3375457) (lf 8781442903887011250214) (lf 113810124972175)) (node (lf 130303739125925) (lf 13422362652) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490512007) (lf 116009618112550) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 936836692819181580) (lf 1925315) (lf 1925315))) (node (node (lf 46732801187861) (lf 107214866432040) (lf 8781532981377116962864) (lf 46732801187861)) (node (lf 133602945179827) (lf 954873077803057192) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510062301381) (lf 1004399485335765034) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 1044923084010487822) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 872488965) (lf 1835200) (lf 1062940782262845478) (lf 872488965)) (node (lf 105014166282395) (lf 8265060158517142978576) (lf 105014166282395) (lf 105014166282395)) (node (lf 35737953443865) (lf 7822338331533634011208) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510330671253) (lf 1071986467847127148) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 2885804043) (lf 3277107) (lf 7674611236765148987428) (lf 2885804043)) (node (lf 31339370061861) (lf 864777994168942620) (lf 31339370061861) (lf 31339370061861)) (node (lf 105565935583390) (lf 1062965519932293132) (lf 105565935583390) (lf 105565935583390)) (node (lf 2056347) (lf 8560081958509419560968) (lf 2056347) (lf 2056347))) (node (node (lf 26939175837705) (lf 3441009) (lf 8781587019075087368230) (lf 26939175837705)) (node (lf 4228259879) (lf 6641602572536254922782) (lf 4228259879) (lf 4228259879)) (node (lf 128106595147973) (lf 122609506451536) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 8560036924712169029644) (lf 15638241477) (lf 15638241477))) (node (node (lf 954862087049461892) (lf 12214362166) (lf 8707746006181656166450) (lf 954862087049461892)) (node (lf 31339638579221) (lf 8264979109117012951084) (lf 31339638579221) (lf 31339638579221)) (node (lf 1695823) (lf 1099000916034355242) (lf 1695823) (lf 1695823)) (node (lf 131407344877774) (lf 8560081961807954444302) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 13221601413) (lf 3178765) (lf 882802294725836848) (lf 13221601413)) (node (lf 123705863905425) (lf 711652306692849688) (lf 123705863905425) (lf 123705863905425)) (node (lf 1531963) (lf 1004380791356112904) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 6493893499862860808200) (lf 2023641) (lf 2023641))) (node (node (lf 42334217674763) (lf 3506497) (lf 7674674287159932289060) (lf 42334217674763)) (node (lf 129204227498123) (lf 864785690750451740) (lf 129204227498123) (lf 129204227498123)) (node (lf 12953526433) (lf 1004399483456716814) (lf 12953526433) (lf 12953526433)) (node (lf 794719) (lf 8707745983091911983112) (lf 794719) (lf 794719))) (node (node (lf 114909770817679) (lf 878304191582781456) (lf 7674701312056231444522) (lf 114909770817679)) (node (lf 11142328850567661961230) (lf 105563719991326) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 8560226109437932765320) (lf 950360687451242532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 8560081960708442816524) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282224791) (lf 13087801408) (lf 8781587035567761784900) (lf 12282224791)) (node (lf 134702591025331) (lf 102266661453876) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465229) (lf 1098994319367241776) (lf 5436465229) (lf 5436465229)) (node (lf 7852679219) (lf 747685509006147604) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10134610055) (lf 3375385) (lf 1044936279357980728) (lf 10134610055)) (node (lf 1351717) (lf 94568200896536) (lf 1351717) (lf 1351717)) (node (lf 4362559533) (lf 950373879711924232) (lf 4362559533) (lf 4362559533)) (node (lf 6510288921) (lf 855771899257929736) (lf 6510288921) (lf 6510288921))) (node (node (lf 112711552868493) (lf 3408207) (lf 8781695104366632828964) (lf 112711552868493)) (node (lf 7315234859) (lf 954863182198259740) (lf 7315234859) (lf 7315234859)) (node (lf 112713432342661) (lf 950349691261059092) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 7010402336126691033100) (lf 843877) (lf 843877))) (node (node (lf 7674638256168252850312) (lf 102265520603164) (lf 9002812845468741419056) (lf 7674638256168252850312)) (node (lf 4362477585) (lf 918834384642424872) (lf 4362477585) (lf 4362477585)) (node (lf 59928820162629) (lf 950356289538883622) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 8707800028486463782924) (lf 7449960491) (lf 7449960491))) (node (node (lf 101715094446217) (lf 864770297587531792) (lf 101715094446217) (lf 101715094446217)) (node (lf 65424767508531) (lf 8264979114614571089974) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510223377) (lf 1062965522885083192) (lf 6510223377) (lf 6510223377)) (node (lf 16443416757) (lf 6494019607249497178132) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1597573) (lf 1108019664322756792) (lf 936838893184614436) (lf 1597573)) (node (lf 837756402512576650) (lf 7084387473004291375120) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9076653869361651925158) (lf 116560715481146) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990867) (lf 1044951125986181200) (lf 1990867) (lf 1990867))) (node (node (lf 110511187435657) (lf 3326245) (lf 1099008062188847212) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 105563317338136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592287) (lf 950357387305697292) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 8560036922513145774088) (lf 1810643) (lf 1810643))) (node (node (lf 7600770206283894702214) (lf 3490145) (lf 7010591501604692099110) (lf 7600770206283894702214)) (node (lf 130304007577741) (lf 13690830876) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486430125394151096454) (lf 116010289201200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 1098966279404814348) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83418980840616371656237060) (lf 13087637548) (lf 8781587024572645507120) (lf 83418980840616371656237060)) (node (lf 102816619585683) (lf 1008918473160097832) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510062301325) (lf 950363986388828202) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307833233580) (lf 8560027918612425900046) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 801734202898137130) (lf 1409392645)) (node (lf 8191075032088930599054) (lf 83565568294936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11511056563710483300376) (lf 123158724870216) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9003002018649834406036) (lf 1099009165928333422) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 11476770955) (lf 3506487) (lf 6789194542823244169252) (lf 11476770955)) (node (lf 57728185999397) (lf 1008893184392282140) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592313) (lf 1098994316951322636) (lf 4362592313) (lf 4362592313)) (node (lf 794717) (lf 6789203534629336137736) (lf 794717) (lf 794717))) (node (node (lf 10035389073414974177288) (lf 3539313) (lf 9003056034351061729318) (lf 10035389073414974177288)) (node (lf 7449600049) (lf 6862999530218191224862) (lf 7449600049) (lf 7449600049)) (node (lf 119311039013061) (lf 129757338665068) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 6494019602851450667020) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080579607) (lf 900827140340645946) (lf 8560226100085774745656) (lf 2080579607)) (node (lf 64324987412501) (lf 109962706092076) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858267791) (lf 1004403883784994864) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449944145) (lf 7674701296663068655630) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 7231862348606289805445) (lf 3326221) (lf 1071953479075741744) (lf 7231862348606289805445)) (node (lf 1008894837821472912) (lf 837753097467265048) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105015911276715) (lf 950349690455752712) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728663) (lf 8707502788712033533960) (lf 1728663) (lf 1728663))) (node (node (lf 42334217805837) (lf 3195205) (lf 9002839860469435924516) (lf 42334217805837)) (node (lf 1053936882281627786) (lf 819754091852234780) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1614019) (lf 950363984509779982) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 8781587002582412951560) (lf 1827023) (lf 1827023))) (node (node (lf 114908697043081) (lf 878288798956634136) (lf 8560226092389193351210) (lf 114908697043081)) (node (lf 401453) (lf 113260301500446) (lf 401453) (lf 401453)) (node (lf 1663051) (lf 950367284521107492) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 8560090967907697573900) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759285257) (lf 13826023502) (lf 9003074065242245660740) (lf 31337759285257)) (node (lf 101716973625493) (lf 8265006135112823734324) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523123217) (lf 950373882530496562) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315699) (lf 828750302298963988) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13356032135) (lf 3490073) (lf 936853186835775550) (lf 13356032135)) (node (lf 88255274414891845003001860) (lf 98966247473176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 483381) (lf 1062965519663857672) (lf 483381) (lf 483381)) (node (lf 1777877) (lf 1071944681372106760) (lf 1777877) (lf 1777877))) (node (node (lf 918828891648401546) (lf 3375445) (lf 6494019617145101828134) (lf 918828891648401546)) (node (lf 59926672416805) (lf 927843783054671900) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747289221) (lf 950357387842568212) (lf 117111747289221) (lf 117111747289221)) (node (lf 942147) (lf 720657313635139596) (lf 942147) (lf 942147))) (node (node (lf 10134659219) (lf 105557613084700) (lf 8560118009296671146032) (lf 10134659219)) (node (lf 11879678096) (lf 900822184887795752) (lf 11879678096) (lf 11879678096)) (node (lf 100344827939109294114947140) (lf 1004403883113906214) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 9003056020057410568204) (lf 15906726059) (lf 15906726059))) (node (node (lf 6789122479188201341064) (lf 711647908646338576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93696104730989123407855654) (lf 105565330604086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085573321) (lf 950373883335802942) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023655) (lf 8707655917696434176020) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1597575) (lf 16846250171) (lf 1098968479770247204) (lf 1597575)) (node (lf 6241361933) (lf 7379562399781945344016) (lf 6241361933) (lf 6241361933)) (node (lf 9076653868811560468630) (lf 8265060184905422045248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995510293) (lf 1071971067906121808) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 900803497552822404) (lf 3424553) (lf 7010510435711887654948) (lf 900803497552822404)) (node (lf 22542605918217) (lf 7600977376260437671960) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228309023) (lf 950363984375562252) (lf 4228309023) (lf 4228309023)) (node (lf 1827019) (lf 6789167505832317108232) (lf 1827019) (lf 1827019))) (node (node (lf 927828394254614662) (lf 3228003) (lf 8781478932684030279718) (lf 927828394254614662)) (node (lf 8707655931444491223180) (lf 14227767324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 116010826072120) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 6789140486433576091660) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516071190661) (lf 878307492533633076) (lf 9003056039848619868208) (lf 99516071190661)) (node (lf 6863008549520194945170) (lf 14227767336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130305886822541) (lf 1004417077522071594) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 6494019603950962294798) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 936842191719497770) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 837753097467166744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288719513) (lf 116562057658446) (lf 106115288719513) (lf 106115288719513)) (node (lf 974937) (lf 6272523563778688778248) (lf 974937) (lf 974937))) (node (node (lf 13624270987) (lf 3178813) (lf 8560081973902582349860) (lf 13624270987)) (node (lf 57727649128457) (lf 102258474024988) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187619047669808) (lf 122606285078542) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820701) (lf 8560117987306438590472) (lf 6241820701) (lf 6241820701))) (node (node (lf 79724190736521) (lf 3449251) (lf 6789194546121779052586) (lf 79724190736521)) (node (lf 7449436199) (lf 7084369466302363254814) (lf 7449436199) (lf 7449436199)) (node (lf 119310502109321) (lf 950350791846445092) (lf 119310502109321) (lf 119310502109321)) (node (lf 9003074085041038983332) (lf 8560054939110678544396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3691241495) (lf 12482797626) (lf 8707908139066776682552) (lf 3691241495)) (node (lf 31339638464533) (lf 8265096202707324796972) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297862) (lf 950373882396278832) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315726385) (lf 8707745986390446866446) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 2617319431) (lf 3457297) (lf 936846589766008882) (lf 2617319431)) (node (lf 303139) (lf 954846689523728408) (lf 303139) (lf 303139)) (node (lf 138001528610987) (lf 1004396184519131144) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023623) (lf 8559955857719852957704) (lf 2023623) (lf 2023623))) (node (node (lf 81000834017453136398098442) (lf 3342661) (lf 8781505953182282924068) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 918833285130780700) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734412161093) (lf 1044951121556996110) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 9003056017858387312648) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 97317584773257) (lf 13086556188) (lf 8707908131370195288106) (lf 97317584773257)) (node (lf 4362477585) (lf 11543085096) (lf 4362477585) (lf 4362477585)) (node (lf 13758980235) (lf 1044957720103157796) (lf 13758980235) (lf 13758980235)) (node (lf 7047258185) (lf 8707691942095406694412) (lf 7047258185) (lf 7047258185))) (node (node (lf 10330573028832560988168) (lf 684626310882066448) (lf 8781713142954398154832) (lf 10330573028832560988168)) (node (lf 828761849185206420) (lf 113261777895476) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5436448841) (lf 1098994319501459506) (lf 5436448841) (lf 5436448841)) (node (lf 7852564565) (lf 1062937482922655764) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 40133852274697) (lf 3440925) (lf 1098982773421408318) (lf 40133852274697)) (node (lf 810742502000967812) (lf 7600878297068635340824) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362510365) (lf 950340894631034892) (lf 4362510365) (lf 4362510365)) (node (lf 15101272217) (lf 6493992579054663139336) (lf 15101272217) (lf 15101272217))) (node (node (lf 2080514063) (lf 3539285) (lf 9002776811174164250662) (lf 2080514063)) (node (lf 3020201997) (lf 918839882200645660) (lf 3020201997) (lf 3020201997)) (node (lf 7822338331541218279556) (lf 950367283447365652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 8707529812508821061644) (lf 1990885) (lf 1990885))) (node (node (lf 12013756563) (lf 123158389325852) (lf 7674701315354766327856) (lf 12013756563)) (node (lf 1466419) (lf 12482723880) (lf 1466419) (lf 1466419)) (node (lf 100344827939107644646129676) (lf 950373881725190182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846250155) (lf 738678309348737038) (lf 16846250155) (lf 16846250155))) (node (node (lf 7969822190145161576584) (lf 837748699420753936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107957911) (lf 116560447045686) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912724066449) (lf 1062972120357503038) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023669) (lf 8707745989688981749780) (lf 2023669) (lf 2023669)))))))
set_option maxRecDepth 524288 in
private def p40375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x229e4538ed9075209fc7568267077a0ed41e38ebd1d72397402882850dfe47bc1fe83fb1271229e1d482670e760a1402888a71cb924e649c8ec6a5433b5475687bf1247202476948a78776202c75e489d906e2272421c8a70df2210c491529f83da39c2947c79525031dcc3ba86b0a4d31dc43d352659d423ab491b832908123b1a930c71700560a3c38b802b0ffa074420e4939865e3a523cec02105960e922d6c2670e761f541438013074509fe93492611d7a16b472e83bb24d2099c940926f1d4209fc76389390506003c14884091d721154934928124de3a8413f8ec704ce24e4141800f052a1d4c76b876f0522102475c804d1c8e02ac1f492a10b5a397494988ad106e0bb445182c884ff4a04950827f24ca1e7249cc5ad1cba1cec76c92692502496c398854f251e1c6437d926f1d424a84766803f09aa099c149829500b201c472a80af253e114c76384091d7205d43e7800d0fc624e4418529f87d216b472e873b1db249a4940925b0e62153c9478719254209fc3ce8ec708124a7a937c267253a0a0c37d86fd24dd4a8613f926904ce098c1328ea11d724a7414186fb0dfa0a4c1c582d4a53b003c00882950e0a0b5a932d26904ce113c2298ea105aa0b4c37e8011050509fe934925b1d9a099c140926504fd1e76934929d1db2099c3ce804d250b0a0c39b925c9273250449c479d8b5a49a4940925b04ce1e741f492850e6e0a0c00782908f3b16b4934925b1d9a4a7476c92a10f3a4a12950ce5d1db21884392929f9d721f3c94988ab106624e43f1529d8b5a397493492611d7a099c39d82830502004402683d31c8e3ae410e817508a20fac25b8383115620cc45f848d060a0bb494dced51d424a663bb82d6a52f4924763529382ea0e0a924c33b24923a82457c83b115d49261a4834724914a069498ed925021cec934826705063b5402680551c8e3b342d38575060a2eea940ce9525263b6439d926925014a4e9498e94a52b4a2c4275293a4d2209c76a873725014a4626b80550e7a1402947c61b0c423b34946c4d700aa1cf4281528988ae1eb2941d2831ce149d633b8638907f20fc435479d9c8e1cdc766872524d24a243ce8ea10ad202ac1769274a50b391c72e821d250a3b32945c94111414a263bb8796a50f1ddc3cc52859daa169c2ba830515a14a0e0a683788b5b49a413380510b5a3b5439b8282a5031e5c3b887771dae0cfc750527b84ce09fa93bc1591ce149be14a926d80320b5a2d6d27700a249a4133926d050d169e2d686990b4d49a6133831506260c1c76a8e471d4249a49378ecd0e7a49ec142527f8036143c0d686830aa549f61198254a4f749bc766873d062a3b541898e47060e3a84934876d05ba0ea493b8e5d24f23ae41e9926a90ab243442a5279806e087426b80ab04c611540ba82c9114220cc427886501c206542b4861b0a0949de1ee926aa4df0c4c72383071d4202ac18a8ed50eda098c16e87210aea00ec93792751d72115416488a11066213c070821d104e39741ee8ed8a4eb00ec26a83d107a6397476c821d0c420384274927390a249c649e88d8a4df0c4c72383151daa0c1c750926904ce0a14936c73b24d7209c76c526981561db413182dd04ce004c016805504f601447668e5d09aa1c842ba821d01c2213c4288833106e228446c82c909d2113c22a86211d723b64933c7d507494986133925b1d9a4984008802d009a01447238e5d24ca0a041d483cb07b23ae476c826502ea1f3c310821d032a219441988ab0712113c22a82d31d4149960288e5d009a391c016801109aa099c37e87190e6e1cec76a8ed90aea188427488d9106e214416b8ea101560bc4931c21d01c14986133827f05060f6439b925f9db249764138ed4a4b7099c02a873d050549660578e550286495e1bc9255898a39c2929c93d112149460388294a49f1c8c01e8278a49b1e0406182d8a4970cf472a491f906e247c37c52499caa3b5c05e92478efa0b5a922c6c70ce61bb23cdc79b0dfa1e72921c859023b2524440411b8236006408e52419d0a0f0c72e4fe9878a0f1c7f44ed189aa010427484e51da2146c3108e5c9da33b6428d8ed0a47f02fc358523d817a1ddc16d523b8ea648e63b887ae91cb24cc47252379d2a3ab41938ea0a46b1b5433d86030dd948ce36a86130ce61992918c2a705363a1a917c6d50be6156c2e052038dae480a29ec53d0a5e1992916c77d0f51327e64f8ca10cc948ae22b83a70e1a0b6a914c77f05ad46fe91487c30f8246fa914d1770f7a45e2913d21b0f4948962369223903e207438b5221a3fa08fc90fc20f005515563a2828c8a9f1554326854ea43b135c31887390a09486e3bd87790d61486634181fca42f1a0c0ff52159222484e4a388f8a423083c062487f8d7e189411088fb127e21fa907c6b904421b7c906c87d128e244247ac5630b8d211642288f4a41709445575209834607f2903c6d70a16156c2f885c0a40b1b542fb92038a161712900c50b0daa17dc2e051ff9d1e3aa41558eae8f5b1df416d47ab8f5a1c143d5486f9102252443744678886080634281fe83ef080432881f688cb119c3578464a3fb0724106823ea3f7084411c51f98d9e199c35986e0a3ef06fc11251f58d9e17bc33786e4a3e71ad436785e523e319bc36e40b9816a02e435851ef82f60e8a8f6c25f04e9) (q (ReplayFast.packedGroup 6 0x130401c80ab16ba0b243b592d71da64b34448893d10a220ea957c26d04fe3a141d483c5255e0e8a97ec79525cf1bec3d3483b84fe3a1401c92d310764b9a96bc72b0f292d7613f8e850072228c49e8891259a2d7241dc21d1cba39c41e6883aa59b09fc742871f04be09e413a92cd0fc54a6e010929b25ad4bee97880f8a5370b74136827f1d0a0b9c180929aa5e316342d086b0a5af09fc0bd8e5d06e60e741c881730026008422792d324824b5c76a92f125f63b64399886b84fe3a1401e825f0fe6203430d8ed3032a1c7c4358279121a225297dc27f1d0a00f412f872704f22244449893d1252230c4348191091a075425a844ca5f314342a952f1843a39c47238159062e03ca96bc80b24d51f8e1508e948aab0cec1488e9486e74b4c13f8e8506e609b42aa83a10faa3b641cf817b1cba0f2497887e28aab0ff474a83fb1d8e0dcc13685551db24b5c933455596ba09fc74283fd1d2a0fec76383e925e20dcc13682a125b215541d292d780424b5a97bc17b0096069a96bc33b06923a843d68ed68aab1c3413f8e8504be22344a0889910223b4c150855500c60cec72a92d71d414bd619d8ea0a5e309fc742826d25d64b4a1b9d2d304da09fc742837325d70bfc17383011c8e3a8476a80b70eee4bb21b9c3cf1db24b4c13692eb06e64bc41d383fb07fa3b1c74a833b1d420c24979c0b705a54bc601080131ce20564079831724b90dce975827f1d0a097c1e78ed90e4e0ea41e68e5d007a09e4449892910d2224449e885104da31bc6388e47043a4bc474a837305423b4c21e83a7002600a40b9817d032a186c3108ecd25e61cbc281853d0e961c5a979c6fd25e615a428252f184da0ff41d3801b05210dce72383cd1cba0874975827f1d0a097c1e78ed90e4e0ea401e8279112224f442892d304da0dcc97882db004210f41d352f19c8e3a8405580d902423a8419d8ec709820dea1b9ce47079a397410e92eb04fe3a1412f83cf1db21c9c1d4803d04f2224c4948869112224f4428888d1282226496992f30ad24bd406c812125e23a8419f833b1dae3b1c3b884c106460dca97ac70f0dfa09fc742803d04da097c003800b01560654750861b0c421df47668ed70a0a1d1c009828d07d20e9a979c0e101563a84978c77724b94bbe28c8762a5db0c2416c52eba5a60ea41e68e5d079e1f8c76c52e98a1e00aa973c0d9127704841bd47e38f9a1c3437f827f1d0a097c393803d04f2224c494893b112224f442887e3104e188476a8ecd0f2a1e5c2b4859f0616391c750821d25cb02ac07052e389aa188427352d39d5a4a2496983fd04da4b8c14c87531dae0cb47508457066e3b1a971c0711caa0cac7508457066a3b1a969d28907fa4b4c75652e184da1c14386829900360e9a96fced706863b1a96dc26d25b54b7610e92d4a5a709b496992db8032008414c8707074d4b4e13692db0532006c03883a71caa1c3419592d2a5b71c143a982db1dae0cb475052899d5a09b474a8331246e0ccc1978e551dae3b1c05e9288914f1ccc13f8e85005a010401e80391d9a397472384d70c62229a96cc25f0e4e0f1413952d7817a0b6a96ac0a7024a0362969c2db1d414b4633a8664852f01dc14b52cf8eae199290ec05324394b361d4826904fe3a1492083b1078a3ae476c83fd0faa47ba965c7710f2d4b2610a821300554b1e72a875300e20a62962c05900554b0e0bd81a6a5831c343d348319062003295ad2991da926867238ed509ae3b342d3857513414ace1098468a56309841f68384a55f1f5476c52a98e6e1e5a953c93d11854a761198e70a50b3b5405b92989157135c453c59f0a0920de26a87250c4213a2419c59b0b121ac213fc27f1d5a099c41982dd106e0a0c02682f91c8d20de419827f1d5a1cdc17d8ed490674a7476c88271daa1cdc94e8ed9106e209c76a8ebd04ce20cc3e78eb907964a9a419d28500a2397494e8ed900aa3b34310804d1c8e08740168011106e3af445392af04f60f2c75c826502ea0654432883311560e2422a92a91d414abe94e8ed9104e3b5413392a7a54e0a0243cc9411155211e0ef884710f1497e35585a896bb204476948d9a56622aa41dc1ed089920de94e8ed924be20dc3928ecd254e496a41bcc6f04fe3ab4453929d1db24a140288e5d00aa3b3431092b11da64ad4723821d09aa00b400b925f0e6e12f41338c7116ba0a8c74a92c10e9e1da428c84e711b2236c957883710763ae4461893b081212343f18ec70f9a114c38b87771d412d76028805516ba09ec55d4b5d96ba1e6c365863aa563014402a82bd258609ec95852c3a4ea2d92942d28524bd4b063a7829700ea01dc40788030cc94afe0398664a50b4a9c94252bd89ae1412953c30f254d497e94e925ea57701dc33252b98e921e9a95bc7490ed14ad60269285061a4a9a959c941117d4a1694e8ed904ce4a12958d27516b94abe3e792ad91b620ec49d87e2a5573b5c72a80bd0f594a86148829300321c1416d529da54e4a7413f830f25414a76953873b114e09fc756826705020a0c1ee83d907a600440268e5d1d7a3ae4723821d097a0994954848d117e20cc94e88ab1d2a0fb494952a984ce113c16952a79d4209fc756923706564a9c0388e54a54f3a8413f8ead04ce48dc19682950ea63b5a952c5bd0cc94a8e4a088989273099c02a873d0509) (ReplayFast.packedGroup 6 0x16ec76a876d24b20b2292ac0fb06e63af413f8e85053a0adc74a85051da516ee6388c6f01f6116c22c92f102e649dc07b40fb8b7609fc74282e71d4216ec9828e4702e609b413f8e85016e0c0495a40f781ee004407d4ed9891a4a9c44845bb8b763b62925c1d5086d492634086649db33b1c0b983731d7a12dc5d949a18ea61df4936829890771ddc16a45bb89a239c22aac27f25d63a121e0c3731d7a09fc74283bf0782397449d8ed88a0b09b4204874f052505ce2dd8ea106163b5493587d504fe3a1412f82dd06e63af41dc85bb1d420c2c76a87230612391c01c8279112624a4434855503aa09b4282883b096e1214763845702e514163ea827f1d0a097c16e83731d7a0ee42dd8ea106163b5439183091c8e00e413c8893125221a42aa81d504da113c23e817392763974282819102e60e9a49dc26d134120ee3ea883b1dae0dcc75e85bb1d4209fc742825f05ba0ee41858ed50e460c24723803904f2224449e88c3111e250c45d855503aa09b4246821d1ce23974268817b07aa0e8c5e483e908ae10c4763829d056e0d3474a8ed32482395241dc3731d7a16ec750827f1d0a097c16e83b906163b5439183091c8e00e413c8891127a230c4478943117615540ea826d0efa209c76c87d51076113c22b8ec7096e123410e8e5d02f60f541d183e9086920ee3ea85bb1d4209b416d80210f3a0e9c1ea85048b7709fc41d8e9512760cf472a82c718de31c419f8ed7098e248c2dd814324571dc4191483b86e63af413f8e8504da20ec15b8ed30e9e490446e8e5506823b1a41dc3731d7a09fc74283b90aaa075416e88a7111e250c45d883b04da492414980710ea63b5c1a28e5490770dcc75e827f1d0a0ee41f48409086212dc763455590763a5491580710aaa3a84924c26d052a0a443a9840925bd49063a79250a45720ec74a85551d4239541a083451d8e3b5c766c75311b9229e13f8e8504be229a41dc5551d4224ec41d924a914f09cc96c82710e463b644538ed48b773b343d387ab095e248c37d85bb08b611640a186b106461e54364882e9077495441d8e709d9b1eac087892296bb01bc33248c5925223124d0c17b07aa499a491c4c706f523761368409052522663b5827f1d0a097c16484531d8e1024970483b829a49f23a3c233095118ae36386368aab0b741b9826d04fe0c2c1848ed51c8e155431587470a0a0e9c1d0802107ce1eb476b87b112451d1e3ea926a8a0b0c247238e5d043a09fc742825f05ba0c2c76a872300720dcc75e83b904f2224449e885104da31bc63887470022009405282cf0f3a03841f385690aea3b3439c85050a021c5c31487fd0a1a154c332874f0e92102c74a8ed706923b1a3a3c3e90612391c72e821d06e63af413f8e8504be0b741858ed50e4600e41dc8279111a250444c8891127a21444478943117609b43d68ed7104e3b643a38ec7096e20ec15b892290770dcc2198ebc8e8f0fa413f8e8500720dcc75e825f08123a5414e8747051a0d2c02c80071caa0364090883a8c570c2c76a862b07aa49aa435c26d08120e9c915870700320a62315c17b05ba0c2c76a83091c8e1554136926724d5155613f8e8504be1c8c01c83731d7a0ee413c8895121a2374448893d1186113c22b8ec7096e1234413821d1db239741ea817b034e06ac029929c880302f416b4373a5a613342aa83fd1d2a0fec7638373072e0e641c583e925a609b413f8e8508020cec750862b05ba4c1418092851c8d18ae19d8ea104fe4904315888d128222644358ed924920c2c92e486b9cba09fc742825f101a3b4c1508745051a492402c800906160c241658e47134200ac10e80570e7221aa315c27f1d0a397401e924104be09e49668727253d10062aa83fd1d2a0fec76392d3080218ac18592f492770cec763462b84da15541fe8e9507f64a5a200c55507fa3a541fd8ec704da492413f8e8504da0dcc2aa838b07fe0fec1cb83fd1d2a3b549808b5d1c8e00e4763833b1d42225448688dd0e4610046378c7105960d1c72a893b0c364a6c76684d700a618ac95f802a927709fc742855506024c041fe8e9507f63b1c19d8ea106e60b2c13692d307160e5c5ae8e47112224f442892ff127615a42ba8ecd09ae014c28284ff00561cbc93f493b84fe3a1401c893b01c54c0e02981aea60309fc742855506e60e5c1c5930100722d74723530184fe3a14180872304be09e496683c5253f3b4c4068ed8a53b3b3430d929b89aa15d42744b5d80964a7c0d3483ba53a04522aac5551daa4a6c768926a8aab0dcc136883b16ba118422c8ea10aaa3b1a957c00f02293b4613683cf0faa0e8a2aac3410676155472a80711d2920ee94d8373089e4b4c136827f1d0a097c3b987d708c60e8c75083a9079a0f3c1738e5d1db200f439382791122225449e890d10a2230c46e8ed1062e391c980821d091a12d441d4ed184fe3a1476c87270f2e1e6c39a872b0ad23b347688ed296bb4a6c969826d04fe3a146378c7116ba15a441992f11d9a391c394804126024c14981930504fe3a14020872909aa4a6c12f92af25fe09e430d889509d24c1e48688dca60b09fc17f8e84a60709fc742825f01c2214449e8891255e09e2980c0a501563a841859298a5ff087472e8e71079a07b40d54b5d86e6113c969827f1d0a097c3cd82dd06160c5c2358ea11c8e))) (q (ReplayFast.packedGroup 6 0x47ba233c1c708cd08f636c823c846f1b6411b51fb8db247ea11cc6d9047108ee36c823aa6eb19ec9ba5333894e4cca1e0c26b078149061349240a49b09ac926538f860e49ba8fec6d923f94e36063813c847f1b6411f538b8a1a19928f8c1b90cde1b3c0ef92f523e14e262ad85a8908f211c48d5387808602629c2c16101414e0e2ff854ca7031b5c2858664a6ff07ec0ff819b263d49b636c926ca6fb14d4332537b8aae031c2d45379885606e476b53778c42373a9bac6d50d9217f4376533f8d9e10ac99f53538f92238e9a988e2a6e71cc43b452458d9e49129b8c107021600aa440c9491102234a370c6cf0dc14dbe10288d2a6db156c36485f30b454dae36981b704494c2e133930aa6d324fc47148ad927a22b29b3c15b0b454b6636c850b0bf24b629b2c28b20454d8e063857ca6c303b401546258c2218929afc6bf03123b5a723c6d31c8d4d763759192a6b724ac3e453598276238c49f885ca6af1424294535591962162997c6c3265d4d4e49f892ea6a3093c91a534f884e0dac25f534d84ce0f828fbc3e123ee0f8a41ec00d121a20f29a5c6b9040a222e369888aa48f09ac92353498e561c5a9a3c1b703b94d1614d904aa68708542af86b0a53318440c18626a3ef014414148d38da647da431c8d310c523b676e8e8b05423a6a465c94911d922ce02180f283c309ac94c41d983c219040ec463f9166232a1fcc6410c7e0fe2319c6130c654d0606985d10271229e30988a6926324cc498533f83724bf299ed0f71f360d1488744f989f2015a99bc1c30db2090411b81ff03f6041c99b533b8e9e205a8ffd10b058247fa99cc35b22094cde0cc931e915324cc45446378c2618da99ac1a5033a00aa999c6d9039e084411f53318cc2197c20c532f81a60882996c55b0d614cae1f383fd07c9105e0cf802a882b10543318416a65306dc76b53278cf207ea992c69b0d3a11a292ac6d924a9391e1128e47097d4c8e2dc811aa4fb1a7434a927ca643025c90b531f8122022c01548b3929222ca480c9491202191a98ec3b12025234646988d091e724cc479531b80fe077a8fbc49f23ed4c6622281f68c6f068c31b531787160f8a36ec66d0bd21b7298ac10f240d4c4e30b86b0a6231d3c3b4530f8c86076a986c07f03b54c2e3988280a6031b6498053098db21294984806704794c2636c84a524fe2b3c106802aa60b19b42f586dea603128c8fd52458d724912315c67d0c2618aa445d245036e246c11288d311154bfe36486010dd922d649f88b4a5fb1ae4337924503ba4bd64898873927e21ca979c7f70fea1c5a941d28311014bae2dc87a8a5cf012c0d3802101f14b7e3958768a4eb184c93a52d9821e1702969c6130d9618da967c6130c6d18ce2758632a59b1cac3cb52c7a0d212f482652bf8c2618ca48bc919122d4ad60bd839e90df21bc0ee40a38a1e1992050c0a1001e028a955c429097d4a9e36980ff04514a7e3f387ed0e2d4a761b084bea52f0e2c2325289871611a2942c68503f54a0e4a4890ea4ff1b64252927d839e08e293bc6851ca949b61078107046d3b5e33586111dad233e48b8919119d49ae1c58418a4cb1fe40e7925d871610f420c52599016134a92bc7650eb1495625381cf23f5491633786e0928b142c2a948f9928e2512470c8f9128e238274ac68508963a5247dc93f11f548de30886670c4e48548fc4ed78c4e077476ac8f9128e21c2750c8f9128e220a74ac243038607ea72ac1c703f5222648c888890fb251c43e4e47910225244654565842a15943584c718daa4912567c20f047109d60208274914f1b2c2758634914302dc92348998efa1e9a14bc2690eae0a5a448c7f7259d21de388870500d60a5225dc04b01f10dce48c887682e7050c07940fb81f64a240b9826d06e63b1c20492e125b612ec16d8e551d420d1476b8753052512ee038829087831ddc05b831105b10dce07d8ead06e60ca4750437382e603ec756826d066e0cd4955417386e63af413f8e8501f63ab4157826d02e63b1c25d83b905e60f04447894311760cbc19b83351d2a3b5c72a875300e20a64435c3e908650f061b98ebd04fe3a1407d8ead055e0ee44534173889e03ec756845708b611647508173065a3b5a0b9c3731d7a09fc74283b901f63ab475082df055e229c4468941114231bc63883c10ed61db476a92fd02e64bc418d43c181f63ab413f8e851d420b7c136825f059202bc91b9265258d05ce3b5876d1daa4b9c3cb40fb86e63af413f8e85077209fc74283c11c8e00e492a80fb02e6097c435844f08ae4c147508271015622344488941127a228442882c90ed61db43b78ed51dae22642b480dd0242495a44cd2e70f3121ae43588991d4121ae07d817304da0b4c16a8021017a1df44358e551dae0d2c74a489981f6131c0b983791ce2053472a833d068a3a5476b840925c216ee3a987a68aab030435843c184da16ec2aa826d02e616ec9798ea10782050c07d817324ad0f065678ed524aa16ec1e088a7111a250445080fb02e609b46388e55015e0cf474a840911320d1476b875305321ea400d8077074e170437f858d0f312b3e3b6827f1d0a49542dd83c1114e22344a088a101f605cc12f84c72506395405782c908e611f456745bba4aa03ec0b983731d7a09fc742825f089e115c75083b905ce229c44689411142) (q (ReplayFast.packedGroup 6 0x2eba5d2c5b90c152cc61c5848917492cbe5d9924512222cbc9099401290a1fe42528441039e10641c58ba6965f1afc0c492130c4e1f6c23e940116625204597547fa8fe2b52440c881121d521e3bb92a8a9072f0456a8a6b14de51fca419484975f11f45d7548588fa2ec2a41cbc3036e062435f8bb3248a250448892130c4e0ef43ed8ba729031fe4220926b0716205c1f183e100a21cc4141547f83122f0c5d4933f16bd51f621281dca8f702dc16b547980d64e1aa3bc049257951d626d86b0a8e704141115471810204eaa37c1b3083151b626e85a4a8d7246ca34c8630275519e35986dea8cb4a0c8fc546386c603fc09d54618e921cb438b52a7893e4a9aa2fc78101860b5a935c6510c9e1284935545d893a089aa2dc04d050d516639994578ee21c5aa07c101281e16caa2ac68f0af9514e0808222a8a3082c24e936a977f0a0c007829494db003c14c4a6b94da29ac3378bbe94db19ac3338a6ca89f01f48f8544d84f2512e46f8896a8931cd42805447841e044411b5445840a089228bc5170cc9510e31193bb0b0151060338118a41b4834370543f838a0272a1ec0b301e550ee0e381fea873142c2df54378d1a15f2a01c789280615daa1ac5c7029e16faa19c7f50fb150c602784fea85f198c0fd542d8d5a16a2a15c509273550a6086802aa77b4ef431354278a061cd42d454258f0a1f2aa11c3990fb15086326866103f9507e2ad85c6a75714249d5541d8e7a4af2a0dd08720560a8480b54198cc607faa0bc8f3122950560e181fea82717349cd54118936082c9cb540f8d1e088aa06c50b0c11502e3ad87caa813137431c53ef81a64fbaa03c04f0a014c3e29585290c424c3aa02c57d28071a3441554018d7a062c3f08626a7ff1aac2d553fd8dd609729fdc04901354fe633a87eb09e24afa9fbc01b034d4fd64798886814701bc05152998fb64a629f9c0490086169a9f8c5a3009e140a9f7c6c310fa23a4110868f0af14fb602580f2a7d7157438b53e98ff60e3c3ec53e784220e2c999846908ca207c20053e588c61ac29f1c211047d4f8602185a491c3238431153b183964ec29efc0bd248d4f76283922ea7b7190c29253d98a1617029ebc7a302063f029eac1b9084a077a9e9c55f0b494f4602484fea79f194411f53cd86c604ea9e5c733102d4f263998796a78f157435849a183a226829e2c1b7040a088a9e1c11d121e1b829e0c6b90dc208149dfc90f023a088a9ded21312221b829ddc8eb11f94ee6312921312221b7a2d8c5b10f8a21164228934a76f072401553b5846e084425553b38f121f1a984d3090aa14ec61c68180a75f156c2df53ad8a1216d29d5c7a30b694ea638f91eca42b1b7c90a8626a74f07240c053a5a5220f9a9d1c0fb04fe0f829d0c72f0a014e7e02a873d050d4e7608e890f0dc94e6e2ac85b0a6ff0e2c20a53098cbe205a982d2bf259e069428052fd902e13743ad8522a5db156c2e045858b0a1ac2950c83510a14a6e3fc8816a527142c2a5527990124afa927c06700da17028f8c42b23e148de375882ea46301140248634a44301b433244f589ea4afa907c7a30f8d482e0c186389343072c0154949876649e24a3c67926fd250e0e7930892831b3c97e493f8db2488243fc61110fd24f6367920e92671acc91b49298d9e4c1213ac72904e9249e13592a0907709ac41d492184d64bb248ec7212535246613589a0921b0a94918479d80461e72485c2652525242612f924e8da7091490542278da6089a372c6cf0dc90e1e1328386870b09941c2438984ca0e221c1c26507050b2613182c889cb135427244e789aa139a274c4d509d109ce12f827284f3097c13c46278c22189a311c6110c451b8e36786e284571b4c11542238da6088a114c6d3045116d636885b48b631b442d845b38da216ca13bc25f04ed09c612f827090c3246443048e79232239a41ac93d1069219e49e8866909724f442548d79286235a460c9431181223e4a1888e91d724cc475485f9266217a323c93f0c8d227e49f889e9083251c42048e9928e23a2481c94912052326464892691bf232446f484d921a213245ec929117921a64948868920f25044834831928220c237cc9210df1241e48e86f88d27242c349490592121a4a481c9050d25210648386928c8f240c323400d9082003241cc839001920d641a800ca7331d14146c26105191b7636786dca72f06fc112c6d304494e5633786df8d9e1b7a1ffc3cf0faa05f41ff83a28c6719d43658632a727070c11c52ff8daa4bfa567c6d9159d49de2219276a56b09b495a4837807e20da200c26b080149461349250914309ac450523d84d648f2933c26d24cd16b61e985aca7231d4c916522984d648a247ac6d711e91eb613587ac850f099c143428584ce0a1227ec4d709f9140e26b85028fb3185c3ec41818c320602140c26705010a0e1338282853309a414c42d384d60b4a376c6d50dd90a561348294852709a4149429184d20a4231dc6130c7518d630986348c73184c31c456789b6159a27fc4d709fd140626b85008b831b5c2e0451789b2145a16dc26b05b50b5613582d485b309ac16c42d784d60b5a2e1c6d70b8516fe36b85be8b8b1b5c2e245c78dae171a742c27f1d093ae607d8eb8874b09b41d243a784da0e9a1d1c26d07450e7e136839e874309b41d051ef84da) (ReplayFast.packedGroup 6 0x3bc0a08b970b9e337209bd57f13ee5604ac1820b0dae1b545d08b9d0bb604dc5b99209121e04742298226a4131b545d09467173e1b943378a63093710f43f7954c826f1b545d086d7173a176c105865d0c96126ca088887023a217c487813700f6519c5cf939d0cde298c2249208a73b1b545d086d7273a2e72a33c66728cd560e36b86a30d421b5434a864b17422e745bf85db08da11ac1c583d107a6123c5b992cf037e560c5cf5589871611b2ac1c66728ce4a0c11455818db22cb2abfc32b13ed36be36b86d9164e04045bd4d9f958211f45ba49f7863255e436b86d50db255fcac189f72b02096c6d7815b01de36546cf84bd17122e142e68b82ab03369c32e864b088a56040fe49f78632369c13d86d70db2054cac480e913ee561c66549f793ee0274035958b866235b24fbc6d70db2562c4fb8105140d562e0968d9f0a8e1efc6d1558982a653dc66595891b3e04b4ac255898daa1b5c3044daf9b4e0f646d7558780ce045aac2c6d70daa282c50385cd1409560e18c8da70daa1b6412b815b0f82367aac0c3dd1b5f209c6d7557faafa363c1898c90aafb0c1c1868c94aaf3321418683131a2a34641968d3b2af23462abdc6d70f5555e61958327197e3444abbc75324a155d601c8270aae71b5c36c91fd817a01c408f5153a2a637b46db82b31aa1461e8fe84c9046d454e8a98dc5056e35228a9c2af057a357a322cdbb1b1e0d0c6e643f787ee461c8a6834323490fde1fb91c9065a454a1fbc329066e45921fac3f70c8a0fd2ab8c2b305723aa2ab7c6810d0a027aab6c1e5295555ae1f0863107bd036e01d84e524e6036aab4c03323d9559e03b80710b8155963bb830b08014bae3b8875325d5558e01c91ec9ff7558c7fd83c3218d558e1d983b11fcd25060c3842d1281558633f824f25fd4e7608085db273a089aaafc7a30bb216caaaec7d5074553de021813f29ed30b62f18c2c9863173c2ea8c30985b17642f48c2caab71dc43ca555980d20794a9b521182224842aabc5070f3e171aaaac5410e5e0124281554d8d0a068c969954d0c714c263409308a88719a4a2140bb82f202ec01555538cda1b92aa8c1cf094a091c11e554f85aa0b6c05b8324a5631f3c958554d8ff2071c40b81fd2a97012439785410a0146de8dc91750f7e46daaa4c7770e6e0c3c3cc5547a12a415c3df9090aa8b0c3402680f8aa870b6c18d5541aa82434485182a91d0d5506aa0829d056a3a5aaa0cebf053e446aa9fc9311229542e0f781a69d1f3a3c15982a7057e39ea747d50b05720a84747550baa1639fa957d2af01e954f6a9e82e105e642c2a9ed0bf05ce451aa9dd53b1e9e0bcc792553b85fe0be485f55399ce640b414f9018aa6f011404f553585da0b9c79155339e7a0bfc857553187ce54be0bd83a6aa5b54b417682ff216554b67a082e71e4d54ae0a1815d0b8154a600880210351549e007801b03515496012801701f1548e0f58098aa43548417982fb21b9548685c83012305547e39b8282aa3b0a8415390b8a42b199c90a551b90c6246aa8cc2430471545e069813caa2b1cec14055139e0a0b9c7805511809a49eaa87c0b927d954363be82d4aa170ab484d55098516409aa83d2bf035d541639b8280aa07012c0d7550180a600aaa7fc5b30d0e1b7aa7ec6b50bc61b7aa7dc113022200aaa7cc04f29ef02cc07a54f5816e03d2a79c0510c7553c602880550c6953be384870f0f5153b637e87a897471e2c3c48ba29bc3378448854eb8ce61b1ca72d2bf29ca4b3aa74c21104ad539e96792bf02f6539602981a6a9c71a6c34e846aa9c3224414c493fa3fa538411f893f0d5a144c2e054e18cc207342e094df8ac600aaa6ec675114d536e1989030a9b3012c0278634a6e3531c9b8921fa98e08f411d81cd243d525e0269496a9af02cc08c54d58cde1b82a69c6ff0741534682484552069533e35585a2a99b084411d54cb823a4dbaa32c6510cc215429cbd465272d5326289810d0b81531e10681c9047153163f08932a77b1acc9de54c3a89613929d3c20d274d51fe0dc947ea98316e430454bf808603d2a5ec5cd297715642d94ed783163b5aa5cc0ff06c604e2a5bc7d707454ede0e693b690df0624335820510dd52d633d86030aa5510e35d84df28854ca635e93289daf1af476b486f837e21bc9cb54b385a652b2a58d25310a152be18d923d064952b6a5682f305ce0bfc79b54ada95a3c7417690aaa95b0b8417c8f1aa95705dc0e954a99eaa0bb48a654a780a2529639d8286a947127c24c8b46a94306dc437936a8a87014c95e45338a8614cc332549f8e9a1d2c332549d8bd22f6aa4dc6b30c4d2a6e333866b0cd22a6a6f0c8e90af935a66b48de0a93317242df4d69876a35a2a4bc73706320a1a6f0cde120cd525626f8624a9271f548f7549188d248a4232548f80220b5a6f0c3b1203d35a61e290109a9b35a46f083c51a9935a61da83b11ad1523618881e0a9170b3438b54899dca39340978f84a90b17bc3715483a8ee152aa3fc187128151f60c3947ca54f12841c59324836306fc95341ab8362004c0d5493d8bca034c49e53e783122502535ca6b105a2eca43dc90310f53a861128ea10c4d2ebe02680f2966702f40154b318bd22eda597c4a527cd29ae5e08a6f290629ac56a8bb328fe2cbc59984a508821fe40e784191662)))) (q (q (ReplayFast.packedGroup 6 0x4a22abcd57905820ad46af557998ea0adc62c524b808a02726d7c26b0d42196c325827d07ba4fa46d74c9d9962130c64e84c91a4132760028c9d057a0aec15184c924963442aa6c74f1ab5492e62a8c811a6532762638c9ca2a7454cabc954d1b6e0a7415a924aaaf3454c6a48d5105460aec6a08c8118b1553614d82af056235dc6408c68a497454c6b88c8118c548ee0358294a4130a4c148874f00d631d26b6c06b052132060358b958e9e0a52002ccb1000a1b5c26487ab1a76230636b86458f462e72002c6a10d461914234838b190232c423586d70daa1b640028d2904ae0dc45ca87ab1c05001616e8005196212d4322844f0d421a8c234838b1902230445d8d6d1bca0ea49254cfd8246016c04248c18752223c4609575091a355410e83d119f935b636c8d6d1b572cb424f8b729adb133c6944645996219145cd86d91ada33645968105241135b636b86d9023602f41b887ad172a380a322ccb10dae1b64322837102361eac6b68ce999d2332c1a68daa99d30d0c1a08ce89adb1b6436b811b1b32336463ec3451c05191600280c7064219146b68c7d1b3135b636b8329065e0cdc6b6923b1b55191636b8dbb1b1e0cec322923b1ae14e761f68abca6771a5432583d107a64b3a904c6d7173938de36c8457095d339671b8b9599ca0cdc5ca4ce599ca36ea71bcce91c060cd46e64e31a9620362715c6d90961387621e84b09b671a8c350865b0cba1b64234841b096136be99d8d5b852a007c38b428f851e106a672c33906663364ab98d7a99bb12745a74cb980d632d63a98294995b1b5c36c8149023531f619686d71c060c9c91d8d7a93ff1b6424b8491168d001636b8c7d13fe1b5c3d58004826f10f420d4005800a31f409b8cad062238c43df8e2b1012209c71b4cb18daa20ba656c353063a0c6c36b86d9195a02cc08f811b00e2050468883271a2932b636b8cad247632c46658327198d32c6195958a995b36ac1958ce8994b048408d4c9f8dae1b6464cc067023d31f60028c7d19320c4436b86d90672329408d8145193d32963da8ce4993f1eec3da8e1c9933001463e86d70db20cb419983391ada332c03880b3023d323609080f498fb00141a9813706360ccc19c8c8d2ae631f25bdc6d5088e20ba002c6590cb61b5432e864b193200145bd8309193e131c4174b7b800a326436b86d9165232846cc957b1c060d145c28cd89653131c2e9c6d916f612c2002c6d70db232540028d8f2af637341a28ccf0166047c038833f1ae1001664c8c950ba60b7418883a91b921c8c1398895109a223443c8dbb194a001464e8b28995301ac0154b298db22ca2002c3a90daa1b6425a84b1095e0fa422784571b660e0c00280091a32096c12c812102a607540428c62994b0ea46e4872304e6223443c92a31b761b5c36c8ca5096a12c425783e9089e115c6d9838507061bcc004828d1ae255cc6678105173932966dd8d1909922e2a64ec4c91a31326635186a1091e2e6c234838b19032dcc36c849f16592e6e5bf849d2b012e561a48d712ae60d346674b858286046a2e9c1370ba632225bdd39d095d2de63c88716940f1b5c9c845d38dae1b5436c8b2d17422e740828cc3023603bc0a28b990b9a356a09bc137061a55f42e9844f140d2c9e21c841c940f1b5c5ce86d9165a041463e80bd2ae61eb46468333196927de05e87ac8ba71b545d081372afa0c3418795790db2174c4fb8b2c93ff1eac65a49f78d421a8c66e8469196227dc25086d70cb619744ff8b85020a209c63e8cb92ae60f6420d49ff897a10f464e49f78db2132425845d38ba627dc62586d716f61b6459389ff029e041463e49ff8db21b5c4ff8129023631f24fbc6d70db205844ff8daf18fa02f4ac345d38dae2dec34f8695195216a45bc4137aaf21a8c35086d9026e3244904807b0ba6060c1e881eb08da32644fb8455164e295c0db866f03b621c443e8abf114f081435c82208ba704dc9048c912af21b5436c85d3114e095c1b88147192a0cac63e48a7aaf204dc90486950ba612d4640827b07521b5c34f86d503aa111412688a71952281c304860b0a7616aa503cc9d0dae1b54304860b0ad2164428c8547194a32b401f871d09ca236c21bc8bd086d229e2e98c910dae5534abf8c95140e229c5cd85db0bca2e525cdc6d70daa2e6c2e88b96914f172434f86950c96229c2d295550f8632b2503c6d70daa281c2ec8a0aaaff172464886d70d461a8434f86d90d2a0c5426285a902363284235958518fa114c6d7554d813a019c0358c7d067a32322e9c6d70daa1b6412c825b03e2025c0b0815f193a32a464a84bd17122e142e98b80a41304dcabc86d50db24824267941188920962904cc4b19221a8c350865d0c964824a0881fca413327464886a30d424824a08c3d108da326422a8b7ea41332040eb8a629ba307f412c4cdd99620f4c4138cb893ef324435186a10daa11b49048c98826f1a8c35086d506320c4c4fb813719ba37442368db3241311545be4cdd86320c4c09b89f72af233746e886d70d461a842368db308aa36bc5bd89ff02b603bc6e08b798b9a2de26e8cdc907a6209c6e84cdd862604dcabc86d70db2333c0a0811a826f55e4abf813719ba48229cec6a30d42562266ec6d7173a28340ad80ef02822e642e68cdca41304dcabf95790dae1b545cd8a0b02b6) (q (ReplayFast.packedGroup 6 0x1f1a5cdc6e32506089a594c6890d22222a4ffc00513fe2ca45af4b859a3232fc19c8d3a965304dc5938c89016e52344554b27964e0b841798d44964f35241738d8e93ff04dc4ff84ad18b2133c6868ce11a3127fe25689ff087204dc2678c6293ff04dc8a948ab91560bcc1808dc89157352417d8d628f5f566463a45d3809e1cd445544ad826e001464e8bb3095a32242e98d4905ce0c046c78dff1b91174e09b8005193a2ecc2568c890ba60b8417d8d451bfe358a2e9c005193a0bcc5d944ad800a12b43d789ff05061bf40028c9d176604dc16b80b72b1e174a4ffc0050f5e32745d981370daa1b6402694110ba51ebe0028c9d176604dc3d78283009a01440238dd10ba7346417c8c84895b001425685d305061ebe39d87312b09174e2568005193a2ecc02880471ba2174a256c005193a2ecc35186a1079611b425689ff0f5d12b635083cb0d4611b436c84ac8ba7345417685d28f5f1a8c3508d9908d635541768ca08ba7345417782e71a1a3214ad38d36826f00142e986a30d4232c4247846b13fe2e1421c8b27165209a432d865d08320e3cad68b9b0f5e04dc1a08d951a8a0ad46d382b718be368c43b95888f5f174c35186a11962123c235800513fe2e1421c8b2716521ebc6744b29995a2e6c594925124821bec1419578970b1b64ad594a3093a2fc2594c6d70db2281e0078011023d174e6588a07165232c463e8cd90ba6131462a8b85197d315662a82ed190931560028cbf1a4232b462a8b5f05820aa469992411a21336636b86d919b131f659486d70db231f466cccd9023605346944c7d996213042e94a079b32281c2e94b2999622ca46cc957b18f92ca66588b28977f1d3c3988bbe8f5f1b5c3a982950f5e003cad14cb1800a36ccad495650eee55ec16a82d7251200646588cd91c060d2c1488d7a996332c4ad48db32b5a00143bb82d70022547c05b84d11c0d56a665884d11b6600146948d372b5a56a41828c85016e0134ad7d5a305ad56b600286d9166a001424e849f17624a245d455ab8db2528c5a0520987a211a271bc2d305aa0044ad14db39b6613149044db3993a00146d9938f1c6e131cad48bb29c6f36cc9c78005193a20ec3bb82d7003202dc14884a12b5536ce36c84c7095e38dc6d94b858dae1b645c24db38db212c421e8db2ab57381c5d955a99a6e0c0468655a584da09ac2364dff816e52326d3c2e70602369a6f6c7830e2d360e68c82f31a1935de0aa94789abf01ac04c4ce185623152631cc631a3131d663a8ce09aa31c1416b4d419aa235046af829d1b05350615582b71a8135466bb8ded054235426aad5a51bfe0f046cc82e71aaa569e026951eab4b0bbc1808d991aaa02dc16c804d2b471bf414155a1816e0b4aacfd29f102d5676398959b809a0a0a256c43d0959381e7038c84ab331d3c14955978f9e0e22acac4b108d13226aca8c9505e63222acac2ff05f23522ac9c2b305ea2d7aac8c0391bc9563e36a86d92821563600c82d6ab171d3c2018292ab131d3c3958d5aab0f1cc4ac14dd18daa197436c864b1ba1561632d864b102d560e0238282aafb0e2c2585579aaf255f46a8557faafe2252ac0c57315a155fe4268084aafb31a415c8decaae7021c96ec84d1129482600283749c0f0bfc6864c9d896a32c263acc9d18ea0ac46af4c9d856632726dbc03725b9318e686829b056634446638d3298b336dc62c8d49056a318a62cc2bb055e31626dbcdb71aa20ac46344dbb8a8e02726b8cdbb1b6e35c41558dc49bf700e40538de59c6209e26ddcdbb1aee0a9c6f64dbb85460af46c1486f885621ba6c4cdbb1a3133866a48c630572371266ec74f0531332e3e78175070d331e3a78cc380d60a6264ec2bf18b127fe36c89ff19ba331a627c75305252dee42a88c6940f131468a413799aa330c15b82b519c232046274005800a1b5c36c8c9d1bca362466781370236281c6b88b7b1b6e0aa46654d899b12001464e8de51962281c5bd84c91b7734441518d209b13001464e8de51962281c6c48b2716f648226c4c005193a37946588a070dae1eac6c44b278cb619745934daf80e20a426c4c32f066e3622503c6d70db2281c667811b00e24944148874f087237146db82c11997318c0a38d18940f281c6658ce10e9e0a4c14a843900d6335415d8c4e99970af415f8cd5189e10e46b64a078dae1b6408d807124a20a443a78439140e051c69982bd1a41281e503957d18e9281e15f82bb1bd904de50381371bca00146659573017a35c464f8c63055a0aa46e288111b6d332e6dd86a30d42363c2358453198f27fc60541378cb6197436c84b10ba638dcab98136940f379464e80050db2333c50384b1095e174c71b82cd198e33548a98db31b5e0af41f1880919c1331e36c8e1c940f333c66c8ccb065e33945038cc6999733641948cca9bcb327436a882f0dae1b641b8811b09a232fa64ecc9d2b0255fc0028cb10dae1eac701834b068a35ec6cc938f061635546ff88271c0e13346f28809056e37eaac0d57f193a1b5c1a695830f565602ac1c6d92b062d3c4ff849325122d02ac1c6d7092e0414612558189a234eaabfcc9d2afe560419a832b1b3156066dd83411b1d55fe64e80fd19ca281cabf8d7b066a35c2abfc347066236eaabec2bd057e31a2904cdbb1bca0a8c15d82bd241235ea944c6a30d42) (ReplayFast.packedGroup 6 0x188ab3cc7a3232d4cb636b932cacef13dc31a541f83622fc2492c0fd0f3e141ca0f48d791ae2492321c1010c85503e07f87a30c87503c32185b4a8bb082ca2e56758ab617c4a1c567380fe04ea989c71724464c4ab38c68b0dbd4e56111940f0d16232c4879394acdf221c08e88f3121e53faa2ec0ff28b959b61cb8180ac9f14242ea964e9103220436f4ed39da6439414f912aac9f0d74b27520d8d724834453566b8a221992b25c0530a995066b25890e8c9f193ca0c566988aa4102b33c21d0af55996967863b0cea4a42b31c7352579598602881ae98c7014c631565f89be2bb2b2ec5e90dc9504e32685c0950f1424aa9890f1196504a482c905150d55360cc954cacb71a0c0d08056acb354fc3e4565784f60c6a52ec10514b95956136826b08c958ae2ff962aaca71cd439992beaca31754284964f820a2112b26c04b0351592e46594baac9317549ab5647abe65422976c5f525d959163828796ac871c443cb4b5d80e62d723f4c7e927d1222e35b888aab6b1adcada564180ce00aaa01c6c1280521fe06984df10fd5536109954cac7f058c1bd5427a84e1692b1ec5932861125624a81bf1c8d56be02680b7061a56ba921d243044d58ee045954f02d958e6380802a9083209442056378ab617d42d456358e3e09e2b19c36b158d395621d8e54ac630b2c23648458f462112b17c72904f153660388114a463536407a405789e648c4a6c94f100ad50ae2e5942aac5b03bc2d3562b81de05c2b14c5f30dd9589e33f86ecac4b02cc0b856238d6e1b82422c7c9108a16d2b10c49706c2391a47fc86311fd587e6f48db5025a334aaddc5572b75587639a84fcac37031c18d5363863a0c6c3c293628acf1e042b352e98cf6142c2fb854c8d1b1364974457f90561a342bf540591d223e4a0256199f821bac7c954838bee142c33d94831289585e39a872b0a95233646684be8d231a441115615ab860c92921d2430271584e2fd94c8aafb11b4abe846aa40717e490154bb8b9e0414a5d561191e61a4ab07c08303bd58361e190d6abbb1becaee4d558e12136438784db1aa9582e0599602ac13127c60056078d060272b02c30b0f35580e0338114a83b107420a87fb0749278e52f808113c52a2602a941c920b137c54446478c8e2412b00c3d72bff014414255fd80a20a1aa98d53107c157ee1ae9102abf302cc08a55f78dfa1bfc41055f582f60e92af9c291052601d444855f1a3460bcc87a478d852a01d420c40d58f1a0d9c06a8f50abdf030c16d55ed8a1e3742343c26704d60c6a2c0c26d072e49822bdc57b0d0e1602af5c4c720d157a61ae87caa74314e49d055e782f60f341d155e582f611a2af1c7350eea1e52af0c7370509577e3bb8794abbb1c143ca55db8c9e194420c47d38fa62082aecc0670131574eae99070abaf1cecaeac3132b35574e7ef81d71ce9236646c848caba310241d355cf862a1e6aae6c7392b97013c95e440b881a102c33255c9862e1e6aae3c64b0d61571639987350c75570e37f870d0f290a1e39b8286a8530424a1455c1859611aaadfc73b050956f628985c6a81b1544a06854eab7703f42e355b98a163212adbc26707bd56d69a392f529a956ce3d194bb108a1f1aad8c5e70f4652ec4228c7ca9771e8ca5d49458cf617dc4a255abab56412aad4d0550dd646528e6d1e1200218848e65437ab5241c2344c689286d56b63fe8511246556ae3759174ab531bac8dc55a3a0d2114c81c558f816e00aaac4d0c105ce4522ac2cdc71c4a1ee4717557189b21854332556d8d6a1b72aa7c0e501d600aaaa6c3912a893bee7aa86211df555160e08180aa6b42ec180918caa67192432b81faa85f193ca175523838a01e2a8fc26d04d2106a66ac72f257928c666a8cd30cc925b62f385e30b9e28c24b4c96d12d200aa470c8e10a4554661f383df0faa0e9aa6fc1c5011e07e2a53c5f927b1528e33d85f70dd9525632686eca91b17ec376864d0ca217043568236a8fb1aeca4a4d5b84d2356a8dfc2692a9946de8df91b69daf1f8476b5411837251f2650c777194130c62ec8c30a8030114a9153b9856e55c290ac6b32429461e0e4918698c71ce463153b383865462908c0692ad9158e2b19210a5a302dcaa252c7808e49ea935c0bd05a546a621c926aa26b19aca00427584be09d248ec03b1239432633386b32771380e0e18e0298eb19cc63a4ea187ba529a747c5c50b86144ca6f4e078dba17a448a89310f95380e12193009ba3184c9684db38bca160468694669b4f084411b4da380fe4f326ccc241038607fc936931e9b2b4b1c25b84b92095238e04188e29af74564170919499c319cc36392be91db338447682ad0572429a674c5ff19d1358e8ec91930f6a476a6aac7a70b8d352607e807b02cd338676e9135053e43ba486ce8f19c2243485182b11d2d3516a9a95329a7709bc180952c9a6f11743584d158bc2510a688d54f063932b635f8cac9a1b23ac48a4ce989ae136404b86830a9933867478eaf217e0a7c8854cd98cee18d265fc6850c2a13643fc81c70cc932c62259284995b063c1028ea099430c2c3cc4c9d993a0eac1d890d4993b43241dc91a8938b271426f89c8924302dc49048e38baa4d5c47187ca990b04242b185c098fb179c9d94c758d8e18d2631c6310a05317e3a487790e2d31661b38c558f16))) (q (ReplayFast.packedGroup 6 0x5dee39d96f2aef3199429a81feaeef09b41348414aeeb11f456556bd8e3a5af2379c6f305195dce8ad833d225d5dc6bb890a1055a3b4abb8c26f05723b4abb7d69323de1f5c358576d83820664b96576ba95a0c6c5d95769a71e134abb3d25b257d5d9692687770aaa0b62bb1c12303b55d86814833f20f95d7e30b83a4aebb071c20e81ff03f601ac92548458206211205fc0bf02315d6e78381231cd15d6693980e0aa3b54748825757838a48826f2c3030e463792baac2f12155591637d9644a4cb12145d944a7894e499229ec74b293e14f4ba9c6770a0552863b487f9249132b633581b7040a063ca5083bd19595d460879550ae9f083c11b560d894612941d3544d808251342724fe79fce0f1cb0650c7878a431aba6c3b521955d2e0bd91ef09420e92ba4c08f012a570601592c92b815d1e2ee864291af1c5c91187e7072650ca38dc0310e36147c31084e711ae1d8aba2c7230606558aba1c1c3048a369aba0c4410ff21062b9fc1c7083158a63649628ae7b178c371573ba4ee119c02281aeae731bec3a787f3102d5cdeb7d823cae6b06bc0fe5733a78e1c5ab98c5f32cfd49763fc925cae5f01dc14a572d88924a1290bc1c5011e485ab95c1051f65571607480f10055501e03585470142492c94281c7198d37b6ae2863b259e167c33a940695330c9c196832b204e41ccabb8f889457185430b86a50d4e37b2504ca091fae0ef47f04a0987760f1c83a49e393c62824041807d1455278e4f18a98ae531cbc28157278a7213f2956c621255a4b8ab92c3fd0525572e39795ca92130c04484572388a2115481d572181565c7e3b682c8ae231d3ca96c297053201d433253b5a76a12c2a6dcf8120ae536c7c94f819f020ce41a590229f033e141998f8090730bac48443c98032004404e425f824e3c1a067c01900220262066d52d060a0bbc78d40cb8792188412f872509aa033413c80cb001a20e446f8869106e035c0ca40cb8196033cb888194819b188426a888d112622544188869260e06540668836870f1f3c1c352dd806a4b7404342778e3e09dab8ec29d04ed470e8e186eb20f94c6e338931aae37014c2d254d780ce535ab8cc1c303fe3664b8bc14b2e2b083411b571388720e2c9bf84190eaa4942a46c5fb2919596e04b86830d9613aca6e85ff2cb615340cd868d01ce4f4aa1fc1fb287e07da0c9c1932e2359f4274570b82ea0642a06d70b281a1832b87c739280d5c361ea91eeae171a0433e860cae13006c0108118ae070044b815707801e006c0d792e0842f05e410b57058d661ad435c8b12a77f08149df86e2ae0702f4b4e52dda5ba09d2453c6b9114e21f448886e2aa4757cca9147af8f5e57ca5cdc20517354c661268097263137862ac85cd0f1237843715701849248d2b7fd3412daf546c09c56cfad9e5b5ab7ed5e1064249eab7dc685089607fc0fd8067008a02eab1cc2672c720a12b7cc0472def1cc414256f58c32184c0d756f387ba57fab78c05b005e048c04356ef83e20262b76d4af00a2578414283210dfa5b4e05e82daada34cd431551abada65b4231bc6790c6d015e33a8056a1af08740ca50cba1ae432c1dc91aaa1af0eac1d890d6add734b469786b0add31ddc3b9846aadcf491cb72c01905295b8e66c87f2adc300dc10e80d8adbf0f64adf56dd814e0372b6dc06b013d5b6685b90d1054e4272b6bd00f20260af480c56d5843a2b42b69c2f306020bfc7a856d1ada20bec1828f1cada3430417c8f26ad9f5b3c15982af20dd5b3e82982b720953e3e19c8f8ead9b224428b56cb8efe0b52b64c1c30486485a949c5f125254d0635a85e50dc517462ac85d1020616cc9aa9340ad8f05e40d356c58c26185c3f956c1848a070c9da96c09b4717b46d156738bd659ca94ec49325395236087948d04921a6434e85c10cc208dab61c43f26415b060e1824504795afe2018290ad7b147c27256bb88ae1eb27fec30f050d3f9e7fe83c51fcd5ae62249337a66e08346cc56b78eee1002b5ad23b03fd250e12181c7087e485c04a89428f1b105438387fb0f195ace0e387f90886547ab38c229044e1904b38464391960474321566f910e59bc479863d0b695a0e35b86e2acf701bca5544f58fd619dc27a548d84925232a4dc667293557be1099682abc7199cb3d54238ff6508aa6fc5892bc551f6334947ca5c31a0ca6f5187841a461a3c0c7812bdd4b6e204845725b64b8416d530f8ce24c3a4a4c2ed12915ac64138eb4ad2f0f4c3ea87f2a68f1adc337891310e6244447c882b2d2e0f1c9a356af8ea62262b56c0bd29b14d669ac8528ad57555402485030e72205ab54c7652d4f14342a556a58bb21b8ab51c73b0fe55a862108816ad3f1d84703569d8642578418d4b8f83624a0c3714a09941201fc5c752f5a5ea076ab4dc7330fe55a661cb8418ad2f0ef4415458187321602b4ac511275d3bc6778812f1f595a4e30c861707454c463989310ad1b14442e055bda4361e9aa27c55b2b794dae03e968c911317bca27468b922e2224a6a868b26d55a4633b92d2ab6b19bcada568facea2a728f8c08323e15a3621581dead1706dc1144d0d9a1a15eab44c65f0b8956e62fc95b8a7874f0ca2e568786b604eab42c55f018951d630a9474ad070e5caa255b784da56dab40c08f243159fe2ad85c2acfb21a446d567b8d66) (q (ReplayFast.packedGroup 6 0x4da448788cb002e00a4c0181a9037e007c04d86d10c1625640dc89850c2225c44bd850900fe4c6c48083ef1d7126164e8850900fe4d5c08189c092e306e4489887303124c344e94959802e00a4012801f135225a44d5807f031239724a7c6430d025f94c0189db130626c40c4966e8c87275c4c4866f0bb61b6cc0486df121e04740db9453040a260a080c1bf300e275c4a785db134a26dcb41891310e604044ac8971130a1e8c32149718d025f944d397d7131d04064eb9807037e253c4d289b712e2262c4dc85db2d0612244cd8449131e0db448a89311236218c6748485043a26d409e813900f60404b64898499d34854413920e9317135c69d81a31315269636d980713ae253c2ed85190c1626924e0c13b0f7216d24d2d807129e275c012801f023253bc9eb498b8912266a0dfc1bf08ff601c4e041bf930606fc4d281c708861a143fc870908fe128412697f52476107223fc1bf0ff2269465f8443038e33a400b87090e02007c14a841b07160a146a0899108fe262a6a0c7090e021da46a049a593ae1b6cc0489a513065a94487811d272a25729dfc76126ad06fe4c189a50db660244eb85d9136206fc08293be934b26944c4580389ae005c01486770d964afcc018d3b8d9633624d2cd3b24aa26c4a398983139e380c4ae89a52cdf4cfc4c95473890a260a69dc2472f1526960c38d3b13494e560db820528e5190e0db81010bb659bc9ca46418d7208142ed81012cde190c320581582324cca801c6eb2005604e8a582f3216960468a282f3215d603e12081c326415a1e0819686b01b1fbc31951b1ae46417269dc4d703060624bfd89da819b34ec06650cba24a0fb48d850c7a196431cc05c3bd2195602635b86c512fd601e23e8982a5ff092497f580589ae005c0148c7519c2600e3f781a6aff719dcbfd58018fde5fde33c97f6af931c2400f8294af8f5f1cbe457e58ff21b640e79570ae331a9c3508664ad2f1a5434b949eace703b40498170abf7546cb3954d38f46309207bc15b01ed526e3998716a9234a0496653378e765a5a993c3072b0544060288282a1f7049471d48eb9cce1154735457991d615e2658c1a3264d2f063f0949a977b10940c38fd694df534c1424995a9220b5c38683a2870326545af824707d20a2c5e097d520522d7c1c08bc107d2265412397d514de0a2c81384cd09322d7c5e083e9132a091cbea828b176253340878bbd0f461eac1ae910e94df10ac5374bc196be0e042518bb1178210ac23e8a3897830e0453781b916be0a2c1f48bc11962131cafd4cb1888e11dc5d34bc1848e1b646d78291039a08dc56a86a9105a57cc5e1867727ce2f02598d0fb2201265ea4f881687032d7c1c0844b0d0a26544cb93368703070c123844b264232c43428e0307d24ad44168bc3132a265c5d88b31174e5c641c0529d88524a72466c5e72fc9077e46681deafff0a748bb57fd8d5a168abfdc7ef0c715fe6bbc8816afef068c31c57f5887e50eabf9c38b26fe10643fe96b4ad9b03fc9e054f183465e62a52c7ef0c5549964169264a61b19c49865477a9e2529295dc73928ed238695d96cc8b9719a426f85cb0a12238247fc18900fe51f447f9516afcb081407f97e4afe31fe433246278d7a189ab86c7d52e195fbe81682b720155fb6bf6917522320a6c86757edafda42f415190a0afdb0a741579108afd73aa4748829b1d014c7698e905aafd31c1c3fe83a508315f9e12689e8aa03025c990921703ee0704a8048818d7208144404a0f81fe283ab5ec0352d795f961b180d324855f8e00f802903a655c29aac42b2205175e03f85090206175c09d93550b69469e88d82b32205189e33486268c83088c48784238c821b7a1c0c3810846469abf0c5ff0b515f7e80582b320595f76158900aa1f70a2c24c845521f5444e159909ea2030a2c88950f7a1ee115488057db8806313abecc66f28215f5e337936b83724daabeac2931b5e0a44384800f243d444e24c9112a9e75454a79927aa9ff19bc03e835b0bb6040c09d885910be232c48a94fe8f1f164c9d041938c421c840ba878f03255f4633c92beaf9b0bbcbe652e3807e4b8abe7c2dd24b55f36be6900d2f9e1e14be897c0afa71b2ca7957d1abae209c82357cf85f640d2b3ec837007e1884b3e57cd8f0a5f1abe5c01901e5565e0ba959682e702cc0b957c1af823c141778f12af934034177901aaf8f0c041739042af8b0bb417f900caf870bb482057c1860a0bb482157bf85c23c12bdec2dd01ed59f6b3e8196af77146404d57b9890a2c5abdbd25b0c71512ea258274af6b408c807829f1cd15ece0388118a9e70154a7957b1a76e1992bd7c5090bae16d2bd6cdb51b620fb46b757abaf4e371abd4c7b50f7e38a2bd3c8271b9d5e960c48624af471a042a657a186e25e7e12384d2af3b084435853e588c24f9202bc1a500ad5e6e33b92beaf331fbcb48579786a6134abcac01901e95e4e2f985a4af231afc0c48220af1f4cd4967578d8d0a11240fe578b8db620bab5cc6852d7150c628c84df0bc23c3ca189080af131fbc31b4d9988961a146cc5787a93e1da2b8bc1c3048249b4b8b931eadaf5b5c37157858cfa1bb2466c87311995e0e105888aa50b070494257818d02154aa7cc59329f15dfe2dc87aaaefb2dfc24e8b2cade71cecb79846529c60f4c3ea89392dc5) (ReplayFast.packedGroup 6 0x215413b8d9b0082226c449886905fe0a246c888c50c2e1864773941519e60fa410e83a7089e123421484bd1a2606446c6800b2a8e038466485690aea0d2c6d28da92bba49a2a0ac26f053a0004016888d2546226c44988bd018e4f466898433096a12f46c6954702be3324031834b06f20a346d483230e8249a2773c6130c3201141ea81ae85130a2421086a90d4e184c30c86550cae0dfc1f6841b08da3b9c6798045273306a4977c1eb1a253b9e30c8183043a546456b489b805a09dc6cd8041112a213442a8001053a317402f8745010e344c62e851d1b3a1d14063804104de184c17f878f02ca551c5198cc909be5b723c7c31b16bd0eb635286130d2e1e3a13bc895109a09dc647889b0c260eb47738c5d2aaa14ec9e88da10a06164437d86fd1b4a1ec43d38da89dcf00e4000829d0c26186402f874505fa021467981d503511d1609187449137000414e804900a63174679805f03ae0bf467e8745825e332468995471b190eb613b8c8f00720a746ce83ad0092014c62e8cf300be04c417e43ad9b3a323c44b88c9112a213435286130d2e0eb46d087450ec614643c7d42709fd0eb630995552e52317428c805f282909de44b88c9112a213414e8613009e0eb46ce82771b425554b948c5d0a3200cc02f80891dce1bbe0ea957f19e50eb602786130f1e164c6d084ff0e8a4bba13bc6130ba600f63de8da4805b00f40164001800200f6393871f1b5a20246d040018002226c44786550842195c144841d075a00b6b8e802d006600f462e8cf3001356c468940018caa108432b8289083a0eb46cb83f1053a184c0048879111a00049cc828d1b421bbcb8e80410066366caaa8c5c80030a74309800100be5c7413b8c5d0e523684aaa8d9a875b0ea41d696931b211bce45e84328013365c1f886550842195c144841d053a1aa435386170c320ee423583a71b2211441c1838500121bcaad9c0430c2a18640599640ab63184c30c95a783d606a24ccc4210caa195c13682692b6e547c6c88d6b07da2662acbc30105ce3692abfc6130c325932ab8ccfb03ae31aaab4ccf503ae31821dfc6492b8d0bf614f8033077e075cabf971c85ef1b2c2d442e585ca0c141778f3685cb3d44176914885bf0b7c17a82fd05c642ca16fc2e51e4e0b7c7a042e585ca0bdc78d555f85ea0bf46b05547898a05341bd54f98aea3822a77c6fb0dfa1e9aa61c5731c19521e00f8025022951ce35285be9eb33d6c7af856f1eb1514e00d80210229431eba690c6a4571bac3064feb8f4e22649154fe79fce0eec1dc83bd1fd5508e37882c8a83b1464a2454198ff212c269bc45f1a6d50560988086a81f05ec0d44efb9df63d2a9ebc0b3028a16e4bd940cb807a032a6f2c0391bc9435e01b90d6a77b02ccb81511b86c6446a13ac04104e933f60178cfc92a7199c4a946bb8bfe59ca2e5c6bb0b954d5e33597a4a637057cb7750a38e52428a97fc30f290d0ede1db9596a5c71dc496652ad828a53e2955c13f2c1524261e18908a53b1c949715283808e5b6a6aacd550201498602396dea42b0c4cace45678632569a061c0c30acd13d636584f4a3ff49443828400a34f5ddc93051398bba503a895c5cf2b65446e08195b09b671ad46d9510b8cda5972851c04109d1426e2f296fe9f83216442f811d122a59c27cec04328793cce53b818915c93cae40e94229dcf075c0444eb98eda02ac46a88df2516215c164847d01c109d639494c304e93a5e02883d724f5378686882ad21392e6ebda8de11736402a6f0c2a505465faa6a0c6cb2ced33a66748d41217a0a9c8724d4185420a6c8c94ce9a256442415990a097370abc8134a878e4a4ab24ebc9d7150e47fc15e82bb1d2d2a1e4eb8e9122060afc88d49d793ae2a1c15282a71d7d2a1e4eb8ea9055a45da4ebc2a305560aa475749d59012274e4ea89d32db20a8c15590be93ab27548d382af056e442a4ead09d21360af485149d385360a84bff49d18db21ac432b8238939f09ac0088025017a487a4d8d26b1361270639195689373551c4dc87b50f72423a4dcd0550f62414a4dbc6390d9926d6341809503f126c611d820f05a526ae4d5913906723e724d5c33306623f224d4c2fd13520ccc1988ef493533ccc19c8ee6934f3cac7a9834b1dd5269688691a106963ec24cdc1cf2839263e83d907d0f6641da4c5c6b917352616251810f299925c62258685048650520c6c6bf01a2063411043db98ea0f6c670495da57e0f7431a495987a20f4c31d4955afda46ac5af495383124ef2480c1051f81233e10282268f4b5f3482a4101a8e61e9408089dc8f4b20b44e7447f890a2552120c67d25fd0406080890112a627544ac847f13ae1c3c38487a50b9a1e8c4b88241150e25744e988cf0d025f944d849718e121b6400f925513620a64467895d0d0a070cab88993084e0a2c402911e919f19bc94e88cf29f9256623f821113ae15644e782471c06128c11d895d01fa19bcaaf941729f9254e08089d513ae173435a898928321b8a4a7c2bd056e39fa480c10113ae254c4ea86b71bc2034c4c146418d0215420dfc35f09264aaa080c101037d176e9419682837f06fc4a9410193ae176c08089830f461902080c9890202380c321c983090a273a2edc95d129e06fc00f81010c860094c0a866f13ae176c36d98090dbe246c431891310e6))))) (q (q (q (ReplayFast.packedGroup 6 0x364c13b815f1dcd09de0008d93007a07c413b8cc905fa09bc6c6831b0086054c1988d5f1ad509de13b803d05fa00046c9826f00ce131468981f1174a226c18d4ba58002364c01e826f05fa2e94773c4cb06f513160008d93007a019c024931b04ee36846c684c51ad61ee4acb4ba5829204fc18d4b8d8092598a262c2771b4200f402482fd04de184c6c6833119921314281853b14071f0c6ce44c58e061cd4ad9831e8513029cb7040898a32028201ec0011b2620445c68c5d0066368415c94b5112a21341448121007a1464290874500fe36746478cfd2a5633246d287b10c1616e46d4403d9b42317401982b9296a225c464871f007a36740448da90e861d8a01ec28918ba13146c682fd0262323c18b803c92471d0492840899b420a240908c5d00660ae4a5a8895109a13146c68b8d0002364c4918cc900b6022468981d509960972491cda10512048462e82b9171a0bf413786530c9216e4a60860b2b4e15442c883228513317401982b9296a22544268855098a36345c682fd05ba248c6ce82891b52280c043805b00be3324abb8d6a9407317428c8745191e280c2b480dd014e33240a88ba494071464773860c851300046c98c5d006613146c682b9296a225442689231b3a280ca9582889407248c6ce808700b633240a884cd06f5248e290808700b6017c6648d6b2aee1edc6d444c58002364c2628da9066635ac19b8d972b161ee46d044c5898a367449187c31b41248e62e84c51b3a04d401982b1296a225442686130e92248c5018269002a35ac02f80870a321474b948d9a924713146ce87c11b49131662e8353098a505413b8da0898b317401982b1296a225442683530002364c2628cc927ae323c097808700be35ac9758922a7af31741588033296a225442684c519922e340a293d72b4e53046d08da9066655faad3c2fd05ba569a9ebc2b1006652d444a884d098a33243dc8da927ae35ac02f8363010d4bae6c682fd04de0c7c97587b91b51505617e826f0e8a54ac18f4b8d971a5052ad3c5690b2609d46cd5597aaee36a2a0acd8d282a00046c98d9d0f86248aabfd2411ad52e360008d93099a2e32a95c6130a32147c6cd85912c392e365c6837aa96b0bf416e80011b2647b4393871f1b5a20346d054578e92280a5c6cb8d282b1bac6894b8d98ba00046c986a50ca61a5c3248d9d0dda09240a68cc90b8250544088da1296a14845c681051655505662e80011b260ae449147458c261d129e8c6210aea2ee298dd31b1a254f2e2018d6ca55f209c6d242fda55e0dd417e52af85fa00046c984cb1a2549a60f88d12a46f188467949239022368217ecd8d05e609dc6d082b316bd09de00088111b25000613780011ad609a413b8d8d097a0bcc17e874f2482332419c83351b52365c501831d1246344a501c6170c2a1caca2b492389922eca17ec2771b1a0abc179826f05fa0c745af46ef9a2619162648d9685fb191417e8d128c8b184c02080391b36174c64742fd800235ac3228c5d00d609dc6c682af07720bcc6d0871f04e6225442a82690c2a184c30c86ef00920bf429d96630ba600ac6ce8569191e029409980dc8ddf191462e82771b1a36841378d9b0dde323c18d95928ddf010c0a995b119e61bbc28c851b1b3a166491546ef84ee363415783b905e61c7c1398895260e00046b582690c2e18543dc929d1b5236b43a994588c8b368413b8d8d055e0bcc137861316be1bbc18d851f0ba6366a13bc9230c8a1a943298277096e344c6cb95470b8226660b2837a84ef00046b582771b521d4c13484210c2e185432a864913321dc438b872b2795266632986a50c8a09bcacb8bb3064654ac1bd464584ee1eac6d442778f3e191432986a50b8e248c13b86a90d4e365c23584b7181612644cc46459406317415a86449dcf05946894a03800235ac91d874f1b420adc3224999877200046b586a50ca6171c2df924102a236841bc871f056e0b7413986f31125248e2688d129137010c3298649013e02640ab854a8e8b146428f85211b3658f46ce46ef80660ee41578271112a21340008d6b0f7213146d495771991131602d8129010d0bf602486130a061cd43df8da485131ec46d241919b4255546cd8621101236b2042c421005b1954324881680030ee4000829d0c2600b444a884d03221ca439187270e3e366c6d28dad1b42174caaa8c8f18ba00e402f8745010e021428c81d718c633ca0c8c00105fa064413bd5471a25064614e802d112a213413b8d9b00820644647828907da364413682fd2b66317402f889b016600041378d8d05e626645af8d13063a08cc2cc92ae85fb064464782fd098a054c68944c5999213141988d8c898b248c00042fd805a09dc6cd80411992018c0008191191e22544268c5d14060bf409484c51a250bf614e82fd0dde0212501c29d0c26186409082fd010a33cc0ea964c933331746cd86530c9236742a6851d026a280a44dc121028a021c28e8d9c8513344c0c88c8f005a224c45e8001053a0a2421881d52afe33cc4cc81d718ba054cad98cc9066213166c684c506f50a2600086a50ca612d425e8d8d2a8e33241a58da90f5648dc2e04191805a224c45e888d2546000414e826f018e226c0c883e927a10646689889b084209bc0c886190c2e0a246c883a307ce011430995a6832309bc000802d112a) (q (ReplayFast.packedGroup 6 0x11c46c984cb07ba0f446d68d91102e00046a1827d0752099ca2b8da9098235ac3a780011a86099ca2b8da9007a363415d87cf0c2e185430987170ed61e443b48a890a32366c26a87250e8a212445c8087086601641f48cdc8e8b09943d089068997317401e8d8d1b260aec64786570c9233cc0fe821d098b075c51b44c1807a0ccc6c644718326111c0c84277807a36340008d4316be0afc15282bb1b4235ac6c987310e9e10e45368282832300f46c68c8f05f2064c0008d430322003c13d804716be2ecc62e82bf054a12f425c8da11ad6364c6cb840319b906463098619032206a413b43a585460fb45b64387828e576213bc191007a363464780011a86099c35486a50c2a1864679821d04ee364c25e8a4103ae2b0462e8d13054635ac035802b0132051c0624277991e33cc10e86a9032600f46c680011a861a9c30983cb07b211b46d681ad1b364a3413b95550a76280c6d042778c2600046a18cf30d52323c10e819307963644353846d07b236b40d68d9b151215a494687cf02ea099401b803d1b1a0be41d48c5d025e038c428884f115a0e241c3845107d2365c13b87471a2509de01e8d8d191e31740978cc900b6029c418894b0bfe05aa0d6c62115f211cc5814191807a363464782f903260ea40008d430d521a9c32b864903aa06b46798037043a06441e583d9087636442368dad02ea5c2c3e7886510d221e4429838925aa11446648d9724d21d1c0fc4191991e06b4679821d007a363430986570c92364c0fe84bd16062b0415e8190835b4bbc0008d43032600f46c683d71b2612f435386a907a211b462e82bb1b3d064e0008d430c261864b3086190c2e1a9c354819308da0e8c23583fb094210246b581ad191e00f46c68d93097a33cc1dd821d15b506b601e8d8d0002350c13381ad2b660cc466441ad8002350c026803d1b1a364c25e86130c32317413b81ad19e6075c1dd8a7084ef184c30c86570c925cd20c9c6170c320e946c881931b2e114413b84cb18ba00046a1804d007a3634b7b8da111360afc3a28b7684ef18640008d430c26598464786170c320e946c881931b2e1144679821d07662b620c9c6170c320e946c8803d1b1a00046a1819304ee323c2388d93080635ac260804700a2317467982a5043a0ecc55d44c1807a0004b7e8d4288e3323c6c8803d0002350c21083ab0982131213bc0011a86525c6d2804d007a3634b7b87bf1b41064e30b8619074a364413b8193191e132c62e80011a86013401e8d8d2dee368415f84709137184c32986490aa2154c2c98a88899700046a19497009a5be42658d930002350cadf8084899736940008d4324c22e920c9c03d0002350c0638193098b317402396fc8327031c30b8619074a364401e80011a86064c6b5827709821314028969d1d2d131601e8d8d05f2031c679821d159a2aecb4e82bf001e33746d044c180f600046a186570c92364c1be8cf303fa08740eb8a3a86fb184c30c96608327185c30c83a51b220df41f68d9304ee00f46c682a5032611c66d0807b0002350c32986491272366c2a8851f16c5064e0008d430c261cc40c9880d2c02366c5b292371b590df601e8d8d054a09dc5b04193800224e46a1403d8002350c35486a70c2e186401e819307960e941d1828987f611aa0c9c03d0002350c0c983151b4a0a241ec8ba4851300046a181931b2209dc35386a908da00f418a8da50626323c35286971272366c2d5857517960a242288bd10982365a144c6970d4a24e42d5847115bd09de0008d4307660ed4679977b1b5900f60008d4303260c546d28ba51b2600f462e80011a86064c1898c8f005e0b7432b86492ef633cc0fe83bb043a075c51d8a3707a60aa41608d911ad63684b85924110d2332442981230511064e01e8c5d0002350c32b864903263a8467995d72a2a323c1ec821d1b2607f40eb8277146d064e6d681930002350c02886550c923a5c1418731102d064e0008d430d521a9c3098cf3098a364c92d8d9b0c42064c6d0959d2616323c1e5846d043a2be423d8ad2832733cc0008d43098a364c92d8d9b0c4200f462e80310c26194c32b86490eb6147c2a88bb5113607540fc84cb06fa323c026856724f636941d483cb032636421bec613176a1a9434b80c712d630bc2d2816506f925ae06b8b0a9137194c324803d0eb6154462e8d9b0a3e1a94309869713c6344c0ac8165191e36742d28571185d131601e8cf30cae192421081fd007a31740eb80011a86184c92d8d9b0c42297c13bc2a9058235ac5df8da0807b00046a186550c9209dc262889b04ee019c0008d43008e052404c896b2a66551c6cb8cf304ce56cc6478d930d521a9c32a865708d6087401e95bf07a6364420c83eb08a22b9a01ec001007a350a4b5c89b00ce0524a008d12913709dc0008d430caa192444d977b12d6561c40b496b8002350c44d977b0079226e66482771b2600046a1804704ce1aa435286150c26186432a865719e6226c16e8313062a323c0628da5014e00dc10e802b00b201ac6b582611dce56fc1e9841b1b220fb40ba8abd12d620d415588511b420384aaa85751b353b9e6d28ba5904e36b244dc2770002350c32a8649098b560cac382fd8e76205a13bc0011a86011cb6f8dad04ee560c39b92ae84ef00046a180472dbe00f66d68315255d0006689803d0002) (ReplayFast.packedGroup 6 0x31c69896e1099e0dbcbb5496bac6a09e43938e2c90db0b8c01c80ab07520ca410e977f19a6049496a8de510a237bc929963510d9252e13782c706a6586a491c327043a248a483c039006e33ba043c37f06b2021c4838d0104da515c3e18d02920f34043e08d04810f087417180c70d2e0b1c1a9890706421a942d48ad106fe0ea4309894b12d60f2c1e98a891406385c71180871c11280e2b894c292d700dc17180ab0c2625ac09985710ae65b846b08e0d1c4a2144aaa925318ee0ac4138496b8c26385c70d8d591bca15d40978e092aaa31ba4a5c3a905c6031c34b82c706a6241c19086a50b522b441bf894b12d6280c1e78a5f14e3386c536c8271c45297e01b82e3015604cc2b996e11ac221449299634940737bc2b98de892d70b8c15e8b5e92971d6c32a864912c1241e1bf826d06b20b8c05582c7075219543249457120e385c1948df7129625861e58276929700dc1a980c71ab258d444a88552dc20dbc69684c92ed5241e1bf8359043a02ac01b813305c603644289253018e0ca448387c310db09b4a2b8771075237e49548d5d032209c414d886d1b01241e13694570ee20b1c1a986170c2a0c6c13e87170ea61f0c1938d8086ff0d641bf82e3058e0d4c06386170c2a33dc10e894b1bae25ac3b88961063609f4133890692c32584a2b87c31bb125ae6eb80c70d4a1a5c6ed83210b5256024a5c37f06b20cacbbf8cd0920f1c5c3a983271ae51d166f986211bcd0d661ac832d120d1306393827886b30dfc260832906b2113c3a24359858e1aa4353835908da0e2c196832b1b5e339a3a2c6170c320cb46ee95d11c010dfe22a86a90d4e0b1c1bf846d06b21d12491ccf1065a0cac683957719750d6617180ab0752087455f835b06b25b8448fcb7b0919236611988d88e8b0cb46838745064e33c23a2d5770e89241e1938d8691b3051c12a486d8ea60ac4bed923b18cd219e30b861528b121261958cc09087219cb8547a1854e35723a3c7530e2d1d161958cba832300e41578270810f021c26e80c70e62000435286130d2e0d4c17181910b561d1463b85750e8e0a0c5dc80510c4231423a3c0c706411d16063800105c60d4c19080c70d2e137435285ab0c260a0c5af8051057633e49e88dee881337c419f8d748323099ca2b80010326021c000826728ae064420483d109830cb46834409810e099ca2b800105c6102439284d501561aa4353846d0e62099c30b86150caa195c1968ddd08aa1f3c260876b0e2e1d3c20d8d8707da2daa260c32d04c60b2419588a3064e339c48f89231b0d1026133945705760cb463c41918fb618843248657030607f430983e3043a0ca45638a490322064e1968df08323184c15d9571054610ac62d840915dd021e00080ab0752099c023958705ba021c18a94570322064c26085710c4200ec00080ab0c2608743a288df253a14643a396e110a2219c0cb832d03aa38849c28d388e8f0d6c563474590ae21b496a8197065a34e467381d5070d130601d80ab106e237c42b9262832700ec10e81932eb220da0c9c5690ae2064c6df419184ce021ca2b9587062a0b7439284d5000202ac13181910ad215c42608dcb19ea36fc3b783d10a8e36c496f84550f9e1d0442182c88983000419684c08ddf0cb400044c184ce515c71081938a8e577496f419184ce021ca2b9587062a0b74023803b09ba000405580c707521a9434b819307a206442d2854725be1d3c2608851115a1bbc1968df11bba361c22a92b08ddf372c19f8d6e8983037409080a1013a07ac0338d1708e3049465e41939a0e0cb467a419184ce021ca2b9587062a000439886a90d4e0f44236819108aa36c41968ddc83230b74392803b01561a9432981910a32151c27285bf11aa237c608928b10ae0b2406e876f0bba38820c8d5dd0ed1021eac382dd008e031c0008321010e209c063869709ba1a942d580010d521a9c30986550cae34146f783d108da32046ed841b1b0a11541f68bed17d6137c2b88be90a8e386a043c697018e137435285ab0c2619240c18621010e087458985711c36058c2a380a1245650fa043c621007615d475c891c807b195440b4009808e5bba000c0011a86064c004803d07ba064201ec009032600f46c680011a861aa4353861319e6021c25e848308e6364c1e583d908da36b44138da50632174c5d686211b35021e04380011a8600240268193007a363435486a70ace36944138dad2dbe0f4c6c9846d1012368415e8d9e810f00046a1819308e20f4c6d680090002021c6a1447183260ea467984b508e2364c6c884c10002350c1f1873b0012013414182dd0dde19161f584510997236448544c188e2064c1f186a70d5211b46c88d93007a363432a86571a2611f426488091b2e10646d083eb057a2daa238c009032600046a183d9032336b4043c567255d00260c98191088e021c01e8d8d1b2611c400482a3190235aa004c0870c2611c4aaa8d9b1b26323c0c980011a86195432b800919e6087456386211b5a0f4c2608d90801300046a18087008e0022260cc811ad6106c9ce44718002350c04380470c2618649cc803d1b1a364c6d082bd0322323c0c980011a861aa43538cf3043a344c01683d31b2211b455f84510c8909de1e98816810f323c62e802f007a36340978191096a0be40c980011a86195432482770642))) (q (ReplayFast.packedGroup 6 0x33bc17a82b30562340c62892410e9e555465d8cff014e04943948279112a215406e874503231ddc9a44085810e00040c88359010a32ec063833119e21d4c7f582e2810b0d64abb8cf1065e06441ac808519f2021c00089f710ce33ea1acc087000209ac0c8835927be27dc1a980c7064a55dca2b844f05ba241c042821d06fe0cbc1af47a185361e821afc849010a0644483808700024f7c16e89f7089e0d4c063832504d6515cabb837f0752227414d827106be3b6244ecd4f1aa6219e22b885390160f921afc27106be15a4aee435f912a21541af80e29093021c000826b06a64f7c0c880c7064a515c05e8867245a0f942dc96bb1bee1f0c6fc437f87520dfc69f82711126231424684b5097235d46878d79046638721bfd57710a50d660c882f9043a0d641bf884919823314158875324763132424c191120e021c0008353018e0ea4053812525aa21449298849064a0b8c69f8de51b09212613594571092219c3a988539a7e0acc6c0484987520f941f3896b1a7e0f3e1fe8c4e86ff0d6417c8191120e021c000877d04d60d4c06383a90c2e18541e792d510a2214c92988c52aea34fc3a982e306fe1c5c192844f0e6612341f284b925b6354a1e7c77d04d60d4c1d486170c2a330466282710ea60b8c1bf88930e2e0c9422788c50e6612341f284b925b6335a1acc08700021df41358331079e515c1ac8ce30e8f209c67543cf810a0cc4669844703220f3c1988cdf06a6031cac983250d4a194c3d58feb105e17042f995dc879f0cc4660437f8ea65b943d642e38ea65b9a0c8c74706fe0f640438001079e06446848a3927be0c3c171419185f20f641e58613043a0644424889d15a60cc4310925b19b522761878331104e338a424c33119d50646135877d03220ea49ef89f7061e113c4248e330f7e38b2424c849104e376a424c21d006e0be406386a50c261a5c0ba83b7116221e441f88bf2e16435c24681d50c4212d44138d351c1a08cc544928d2fc209521e7c37f0e8e5f6c043800107b20f2c6c58cf1079e21249ef43cf843a0be41e7844f006e362c6b98cc5076e4b54436c85511610f3e1e7950d1b16212618788271b091d1e1bf83cb010e00041d486a90d4e11a44fb83cf05f2248c6bc8cf11ae6331425c8037043a114448f92d4879f1df413586170c2a1d4c38b827d2a190dfe042837f1bc633e4043800106a6184c17c821d09720f3c9ef8bb319a6134c09297e714d50f3e135877d0c2e185413e87170ea60cbc6ba437f810e0004135877d032202146f58cf90d521a9c30b86150c32195432b821d06fe09f413d87170ea635d4153833119a602f44fb802b2d76019c20d8c67025e279c0858d1f099256521bfc77d04d6185c30a93df2a1a334c22b833107c635d439d8746810b0be404241918c2e18543a487310e2d02160c88421010e00043be826b0c2e185404287530e2e09f439d8c4f262e5432042c191010e00043be826b0c2e1854042871704fa1cc41e78b5e810b0644043800107521d24042844f06fe33c46c0886d043a00dc463885525aa33149ef830f12950dfe0428749079e1d040c88b5f079e021c000826b0752185430c830f04f60b2c015805906fe019c424821d1a061efc68248498c92108432b81fd0caa28dc197957108ae106c55e83ed19ee075c632437f889e28e4424821d1186231c44e8855065e0a341bf83e908ae27a2042c749079e064421080870002195432b89f72a1a0c3c4b18a39043a02141e9841b13d128e61988cba93d32af41f6833119a1258e6c0894b8f7e3612491c32f0662335a1e7c2a3057a36021bfccfb1b6e335a0c8c421010e00043be826b06a6031c1bf82dd07ce0c941ac88670ea6274c1e7842107be021c00083a9089e0e2c22b8923032233bc69f8d53043a0fc455e492391262314436832f109233ea436ccf1109312f441cc21d09190f3e1a98421010e0004135877d07ce0d641bf80c7064a219c3a989d305ba241c1d486190caa195c4fb9519083a0f3c0c8889510aa20e419892d5043a33c241cccbb097a087456084c919791d16682857519fd0dfe210837e879f33041988d3e86ff021c000877d04d60d4c1ef83e72a1a0e2c48c835905f206121acc6170c2a51820c2c9d316bd021e0c2808685c7209c6824087810e0d64195977f197506161e782e3075206143a28191112a21541bf44718ee24f221bfc2e301560d8cb704185818e0f3c1bf826d06b20b1c1a983d3030a0c84a2b8084830b0dfc1e983cf010e0d64171842104da02ac16382630c260ca410e84bd15a62ecc0c28e050c42496c6fa41858c2608745698963006e0d4c06386a90d4a185430c84c92efe11c4a9980c52dc227a451c885102ce061402392c510691d1606382c706a60ca425e8d532ed6132468543cf86fe021c1368359058e0d4c06386170c2a0f3c18d827d06420f2c3b887170ea635d4bbf833d19a50f3e171837f079e20e404383590c2621246a7821d07a62b4cbbf874519a62a2494681250bfe27a2424c3cb2efe212241cccef079633e21e7c08706fe0d6417180ab075200e44a5883919f20f3c5668d090e4e09e444a88551246036241cc03904da0b8c05583a910da0f3c52f9457159a5b844289253107209e43938e32959b0db45af4a5f879e0b8c01c826f075225ac44a88552b260b8c05582c706a6) (q (ReplayFast.packedGroup 6 0x40ec7c582cb2c0607dc664c3d5198b209c83f4cc1898e0fa465d8371141a41f459680ff1f164c8c83b85e70bde17b45cc8ba126ea2e4a637c4cd07d232ec53184c7298e41a41f48e03038608f46d7902907da417413683a70e2631ba65dca631b56380c5d6434f858e0d3a5bbd07b07e240ba25ccb7d14ae2ddc25c8abe9953224491d4c8f867e40ea63cc46508d60e2c1088daa8ba31e8c2e84c7386e22832637c4c716c128261da8c7318de2824009955c98e70ed4ba5970d0dfe57fc6284bcb876a2f2c628893b18ad2f2e5e583b5876a0eac63983b9077a4044bbd9066876b416c98e83b3076a3f5cbbd907498e7416c1dd8fd498df2824adf8c5698d71c1c9604c2f985e2da2502c7891409319623294b708d531763c48b9898af315c80983c31fad315e1dc83bb1f99314662883c5077a404a628d0750772407a626c3072de530be2448aca97db17bc2f18a0497d31d4c7f54bcb977e2824933801314712efe02895f517731bfc1424bb5a3625c8c22990369337531c0e7823d13365fa49284bad96fe12645b94ba5849a02440fb4b7b838a5a025b6c3930fb12d96365979a96c72d8c15a82bb217d2d8e8bb82b121a12d8612181c32e6e4e4a589c47d16f92166310882a8847216442f811d122a108c1114b0b85be43048a482e91ea12b660d5940f07c12b4e16b945f05aa08543584ad1817212ea566c65524364bca52fc24503865cb251cc3d32b7d280e390803b09c927a64f4812d026a39324f4ce6902563e124b5d0511ce204bc7874963862a496a4a5c71f057247b2494c7a3148d248e365932c923f19dc3324907a5922684b3648c7a0fa0cb419c903b2da63e2a461c00f27ed0cc6bbd8330913b594c3ca48818bd247c2429c53d0ed121260fd960703ed1e86397872d257d1d1e33685e911011d1607793c8897357ec25c4615849a071cb6144b98d7224a219bc07129c10cc649c873b2dc50bd6242847315b106b630c975e832317cc2ad93f12711021e50194f91c3502161988085010e000413586170c2a194c32a87470eee21240c881ad25b61e843ac949b07cd06b642983de8323212404281911c021ee46fc41918e8e0ea40d68331120e0bd40c8827111262314042808700020cd419b8d0719ce087425c874490930cc442447a18c2e18643d04849901220441f347a188ae0fec1d34747835a0cc417a8353018e0c945af4745891a132e227923c898b1cbcb934191866202146b281910f723572197c70524a106461988191010a35943da8d6083230cc40428d65010e00040c8874f066634fa17ac2f50662021c000955f05ba02146b296b7065d0cc619881ad010a021c00082f916be0c3c26297a91c49131604281ad0662021c00082f916be0c3c1a987bf2b090dfe1998ddc86bf341471986211c190cc6063837f10ce06b404283310e8a280c10e84cb1c1a0d7c30986570c9231dc56386211c660f646f781fd0989132e2ba87b51c1d0d7e3098ac70aea137c70d854715850cc6063869706fe1a9443385ab035a0214562821d1a0e1ed468241ad810a021c00086530caa06b419882a3054a0be4265874710920c3c3ac958718a2319c10e880b06be31ea3a3c3310f420a6c15188111a9d132e17c8331054a0a6c1a980c70d4a184c34b84cb19de1e8462b8d612aaa16ac6ab8575064a5b52265c3310546021426583331be1132e19882a707b220443a34331835a0cc46c280850f6a361a198c33106ff021c97f8000866306b469f82af056635d44088d80865f0ce4660419184d6185c30a8190835b06b419783a905f20cc43a7821d06fe35b41f4889d1aba0af46a783fd0806352c2658d52913b0fa415782b31bd60ff42018dd91bf2132e22884b909950dfe1bf82b3056231ca1bfcc57057e3572198c1ad010a021c000923b05260dfc198840325b60f7a1bfc37f066e35921bfc2b1066e31e2198cd53056231aa0d6c08700020cc41978085035a09acb72837f18f2494419c8c4c86ff185430c8047195109964138e2c835b212413586170c2a0aec15f8265035a1c5c398874684cb087417c8037018e0f4c1ec8dd31bd609940ba924110ce334c1bf8de6835b087417c8037018e06b46f98e2d079649044338ddf19d6384c132817506ff029c02d92d509aa4a820d6c0c706fe490443381ad104e37ba0d6c12f00f6087417c8353018e184c44e862114662b4c0b382cd099e06b244ec8271c19219e35286130d2e2a2494685390b51212613586170c2a1ddc39b871686630cbc04380010c261d3c19882bb057e37ac1ec8e2d05f208743a3830f24b62b4c3108e0a8e8f38b41bfc8271c490cc63a7832f010e00041988c73057a319c17c821d07b231ec1af830f104e31da1afc61324b62b4c3108c6c86631bec0428087000209ac30a8619008e01ac141802b061e02f41988e2f06b30ce46714331810e000402386150c3209ac035802b017a1d3c1988cdf057a334c1ec874686631d3c0428331067238a2198c08700021bec02382830c2a1864135806b00560b2c49380a505ba0cbc04282bd06620ce46f8433187d20ea41e583d9024a5b8442888ad067237746658e34865f0214043800104d60ea430a86191a0e0cbc1ac874f1a060afc628804700d600ac05e833086b30214683923b18a20afc681924106630ce465d432f84d6185c30a8613120e) (ReplayFast.packedGroup 6 0x1f5cbce478fa95a1e3a637c04d2ded30be5e4847d15b515ce2b98f5897d3040436b9474975b1a742364b0bb0220b9c58542df85be06125cecdaf1ada059a5bbc2e722852dc6007801901f12c2ec0882e12179264e4c982e705e640d24c9d00f05c240324c6c4d909b616fc08049439286263417082fb2165263686082ef2155250e17983012b1125064a08f4705f63d7a4a0c30505f245e2493c39125650b6605b82d8923b523c1414905920a2a1245ec8bd227e0bcc85648bd85ce0b8485b48bb802a009c0d495b6911f52a417c82e11e8921ee43d8c9505da363a43dc2e105f23242172c2e505c20bec17c8f4090d71c543fd802b07361f62426c499180120e600a8027035d20a6be69070904b5ddcba8810126e11bce2ef84df0af50baebe6904285bf0b7c17540c1818208da316d477257d0c0e3b892b885d72c2c17583032ea90bae78e82eb1e6d12e6009817f25f510de3fc841c88672244a4f89d28863008400980f287e706dc4a043f1808a069a1eac6570caa10621a4d3310b8d09c61a9813502523bc2110c74f040f48ec23340d181a25fbc81340d181a241bc14e901881a30a8415590128163398c1508e6480c730bc26380b101a20884063834904e2018c0ea8c73000a13341a99775159608741ea965518f2538c232838b0d561abc40f8dab040e08ec11c83f10f565dfc3d385630e124edc13d83232bba5c6c7e8833b1f9d0fc6822833b20610f56bbe8bad0ff2073c93f882d083a08f435484b924a21d5c924434984e202c4068806318e60d4c4168ba104e601fc3cf83490f460d0c5ce8b931f064084b3a925118ba577482142738bde51ac8fa4271844202c40688c7302460d341a383412042411465c8e66844302c4068806303aa31cc61783a9099a0b7425a827107d208841a3834120723c14810843306260c5c6bb88bb201a410c733888f138108861a9822084e3131c1a98dab175a533407e8221905a2e842f786b72dad06d63d88f1081a35dd41848307061602c403184c7185e0ea426682dd096a034483890131e1255d44468893112a21e44629307091a20e44138fd720ea0f5482d822107d210541c18be9036a41cc9af87b10f662474837906d20d614e46314221a0ea0f5482d826b1b562eb41039301139e409c0d981cd07e64d7c4c6933516e103461848307061609ac0588c73098e30bc1d482dd04e610c4565821d01a23f34138889304420fa41f882071f9d09ce26383a91e263c043918273112608841f483f1040e3c0a218cb7f060e0c2c05884c7185e0ea426682dd08624dfc21b9575112608845bb83eb07e2209c81283d5206510de80583f116e510c61658309060e0c2c13580b118e6131c61783a9099a0dc416e8be9040e0fa492a94d90442224caba901b1efe407409381230f62405c7319407203108861d484b50de5081ebea8daa8163018c0ea8c73098e30bc00283a9099a0dc416e84b520d2349421b844f01620c2c183830920f640547859745112622f44628839104e3f6483f843307aa0fa482e83ed205257cc148862d2a4d02c6227906903aa0ea481d8465071602c478582071cde35b481482212bb2249a110c0450861081e09181311f1641dc6d7977f2ec102c66938d2303aa0b740638313062e405483d872304e62234449928b12862314b8f8e6f091a081c05881d71052209443d8220886f131c2668c2f00c60dc416e843720f62134785831306124054424886a9287010c6bb95d92052249e19e8f8a90d70ea439182731126231445e84c720d2075425a848d104e2ed483f83d50faa10cc7ec83e903ae0e9c737801b00260262426c4c7086e41ec61780c7109221341918cc507a62ed455f484d896a0dc461784c700c60754639843720f6133483483a9060e4054ba28893117a21343d682db20fa1c3421983e91982249c1d39029298e334a426c0cf017a3e2c0918e6e886f131c2668c2f07520b7418a83170616405478595750072224c44a88bd118a21542188437109311f45bf4437898e40ec0559069075212d424680e1176a15a40bd95c310d60e9a218cf0b1fb208745654063898e30bc1d484cd05ba12d40318315062e10c483490151e1655d421b88928863131c61784cd1976298c2188741a3522122218c4c7099a5ddc3a04063898e30bc266837100c632ecbbb8a6308621a0c424977d1326250a424c1c72fe510c6263977708621d06bbe899316c110c60e391a926fe5d743aa96b4851b1b24b13406386e2131c42484b5185e0ea42669069086222e445d888f20f6018c3de907910123312031cb7320ee1d0483e977f051a3e2c4ef8063205232e4233474194c61ec483c84670a8e1a14401975c851b0b74bbf8f8b00c640a465c8e6f0246270478583132029018e951833d00c60a3481d87411131212626383e9197641ec6378a63109a133426383e9197641a41b88c8f20fa313c635902907da41741d3952f0036004c0be8848991f13348348c2f07d20dc46608ccb20523324647951919a7514c1a58f8a991f0c1c6474ccb9ada0a4c0fb87072a5d33061f4905d07da40a4acc87b120f1213626684c707d232ec8348c2f07520b746608a631996119482e830706120fb480a8f0b20521c8c1398d6d1b5e22547378f8b109a33f2665cc2f098e13341b88d2507d2001466590290d0a57ca665c33f0696)))) (q (q (ReplayFast.packedGroup 6 0x20c50f4b8180fe01f45c05249845a480287dd22321f548de0c181892d221d02688c7951a21482e9ed930ca3eb17c43d54d23887e1294bbb86d91a4547c6ba385dd26b546fe080810f1aa90e360cc838d274d46c6a248324a21700448855177a5a64a4253dca7b09be29f235fc6bf0d8630ea8a4d63b02dd442e2af9426a1f7522c23550d180fe02045314a87807e2a1a747c98d1d1d0bd624082f4a1671084c054d27888a349a5dfc3d1177d252e019894a940715d45014b6d903a2db27cec13f1f3942ae35f9356a14701c4b5f4b038e822c0a799c6791e6525561928954a1375954ba4506b8c3650c2833c6832ef1410e38397388a7b1bec29e503b89ae54027ecc4a12e253f5e03d97709fab5224bad812921f51fa640e87e89f1708542af93129f070b045b14f7f833657ba7a2cc790a264b227a0c6d70ffa59aa2dbc5b70cc93cde0d981da9db3112434287ef034653c4c0081f7285e3b625f2c48917c93cce0d08d409e3b0cfc82b4f0b8cfa17f427586330fca2024b538e6e9dcf19dc3f7978e9db3552c40b4e6f8c2613d43658e4da4465cca711c7f725e6488c9e345cd8b9a388ca5e44f389e618e271ac7ef260a1e84716c7f9087a205a714c6132ca64a3a31fc63f07f1388ea0b86e29c3b17040804e1789ba482a707c4f10c712d663c48b5888eb2fc423a8bc69c17020c5bf4e098f22550a702c5ff2d51380631987689bf34a043cb4df58ca208da6f8cd570dd923fe1c581c71b3917862f088fe9b1b36341f04d5b87164a5c20a95db07aa0b344488d5a851f0b34165871700561ff41474deb833e09ec1ef4de59b0e10725a2c47d1689378e600828b174137762f080812a2d37664a993e70fb65a826dbc34b267936b60d78051064936a66da95f322053696165969c9b431fe4b9f4d9d9b0e106a6cdc07d16e5365e0e2808b03fd364eba7802a9b232de42d385a909da4faa0c8c6c90321363e2f9855b2ace0a542888753275d363694c83de9b0f1994448972e9b031b2419185ab0b5217f4946418f831e3cca6bcc6012c5935de3b489d29aeb07444d092c92c61335e22181c70ff2497466b4d6f9b720a2caf9910490ff19a443f4b798f262de26b5c493269d27662ea89d88f5b1b242f993888b2f408c82982ad1cd103063d689f70181161e2c385970d61238618e8c6f0641145e00d81c10a2d14ce29988e08f531c1c3d44d65912249426aec36f06d6282a6acc6a9046d355e34e82369aa7058c2d34d4f831e53123d4c70d0f51336e08792ec99231d843e44c438baa32425acc5e30f8d29d62448a7490831b144204aa58f46040cbd745d186c617422d9c7a30bba040c3e385b302721e149bd49dba9764fd49ca4741963e310c5528c171c06336c61d87411466034c2f293411236218c5ac94b913b52d666a78cdb1876310c60b874114664d04487811d154a380c5ac4d4f982e2a94539c1c7094249723a0ccdb18762a9460b8c4314e609343a08e0316b2176e2f185da988720b46214d43a9ea0c7269fd62502dd349e0cf8ba49a4732fc5b04d07801e5e52681d455265d2ffe16691be97c3173c8454aa5905a2a9458f4b9f81a6426a552ca73154a341c6219245122621cc5f08d03173e2ffa5f0ccdb1a0e340c5f09255048e28cc99980fd1876034c1b1909a97c3341c68184a717c1340e5528d0318864914487811d16b32d649b78bfe9a271aac35684689a0729cc66d8c3b1886491468384a1122a24c4337925d03662d64681934a9a0f2c7c60bc47d182d340e9e085e30f1233ea680c24706e233ca67ed2450f12178c48a8931121e04749a593c519f70cd41a687c699b720b466d4741888a12843a04be189122f8266dc56919b6310a679c4a50872134a422c50906c6211266ec82d04ad336e20b8b1e971f17bc5c74c3f812e58aa61ac6b929092fd634d86ab0b492f8ebf6878e96735bb48c34a95812e1da2535c27b1341105e23e8b1f082e305a4ecc1052755105e20b978a863f03bc3c9831e85fb1cc417e44bfaef6205a20bcc3b097e276420b49db89122ce24ecc1c70942497453944179c062ffc5ac8a732a9a33744ec89db22165a0c61a85c90bde17645198c3f2632156cadc94c9082d278e0789656897f2c7c66d8c17154a12fc61d8a95094e49541239333039e19bcb11891b10c6110425087f9083a29ac0388a3301fa55dc14a96750eae278c9d785c9279929ae03884b502322f8c2458a6a97c713449de4a95897e2a9461d8a73094210e41c59331248a243c08e8b59278a4e5407e80ff187e4bb45194a7389122f8a25fca73154a2a5425f8aef090a2fd225fccdb160619bcb11891b11a210a42499633097d339e073936099b712146144a95982e2ffc58f8aa5152a49144898873173f128cb2a8447173e10acbeb828b1466091cbea9026978b164c1924a95954a4914487811d26de2d62524ca49090a2a524c2c247130929ce58f8a7319b612245e24cdda996243a66dd245122621ccbec8be294e729242448a7299af5a64b9d4cd399a60c041828f2499a73dcc17f90ec99970a847484cc9864a0c6cb2995de998b030c69b4cc1ab4246aa65dc411082623824cdd255133532463388083277d323e33f8245038607e263cc6c9265926cea2590a292df31e44b78485136531e6239847d12e930be17a8c2e98e71b641d1839f2d26) (q (ReplayFast.packedGroup 6 0x8c7c544d989b23d125e5c6d51e1528261d48a088973008425c45178c32145a110c2212b312b3632d8acc8c8b12dc3224bab85e23ae25ccc56920d52e4e3fb90428b9b1ad42e6486b8cee38d2422c5ed10891c4e389886a95430ea45e54a6796f20c92424c35d08564134261904a869b0d34424835d06c62832424c34d06a6091ca5b84a306ba2122412c447030606241f387ef0e810e060e78fd926650d361c08447104a0d34a5a8a6717562a8435c8889037217bc922891310e62444474887d0cde31f40ed807b172634043a08633173231740698d029a03491448a89311222484c855895309ba209ca05930898fb060c0c49237043a1d045cc8c5d0cee50242bd4aa19b3617bc25192451236218c48988730cde09cca8b80fd15422fea5d5ca1509460734506828b0856409c551c4d122052a869f192371e6d299e35c88fd14ce22244244a6788fa2fc247ec47d14390d361c0882514ce279461a89151262246c43185ef1502128c53181cd051623f43cf87a315462a8407e834d299a13448824aa1973e04ec55090d12d1d23f62518c7d0f922a843b08a9d11fa1344a66902b2efe40c247ed10f23ea44220e6cdaf052207349f14825904a1b6425281cf094e111c3fc841d08fa491448d8863122621cc9b4946d0e82254c50e8b7f0bde01f498782732a2e5a1c60780fd1826481c60a4825894e299a1c0c48b088e209447e8bab09460e025d5c2470702131c825847d17e210ac5bf4381af420e045d448fd888e299c25197a111f9299e23e8a8c904b111c12386d9094a2094aa89751039e49a494797411a0249fc93e87f9001e05440a481430d521ab420e8b5f1aca0a5434096450b5230b423e80fb1756299aa5bc44709a552d63ed87ef12a61d02a54d6452f8152860af9104a9375f3483d4d938ab617d4b1b94c919cd272e0e1976d1b2525fe4bf848513952d3e55c8485169d523e0e3925ca913121457e5485a4da46fc98f42c38ec2020c161547b9fee463431091a2a8f3445c84f82b51d2551de310904e9757020c5d5530f810617a43b0930ea8db184c33b8d8698ab519ca9f8c54a7d31fbc33b8e2ca5fb1f9c9f443bf877e205a70bc67725fa2d92707c52b1c2e076a532c2bd054640b2279c67509e523f61c08a648d1f19d4707457991fa1a3c2bc52b1a8da4ac40408a42a8eb10acb07546f98920214630532f80624cbaa36c1d500fa4ac2a35c7f9038e110c20d53fb84162bca2ebc3630f46175a72fc7611cbd4f869fd93e0a45f01b4917546180d201b491954598c02169aa2ac66b0312076a5a6c6c72f112ad65a68485156927b650b848513d9514e2f9855b28d9513e33f943aa897339c2d348cf840a233c111848f28dd13e607884f8a6a71d849a98c42968708145a154499cd2414c15c900ea87f01bc0e95431890a0dac1b789e68e371d0c38d542d98f2047a71cc12d026638e2a0bc1311dd52e4e8688b92929700cc15c85212ae6252a9f3c77706164f9c3cb5415861e496aa03c1b70cde4f022ddc7710b754ffe0e98dd0a5db101497653578c82181290fc13f29ad12ae135921f276a4d5c2554a8f985a2a3a70ec047050907260e4971489b7136426d8e1c873f004c1cf43ad8a8201243b483ad2ab214f216ac4a105a94fde32b81fca7eb1cc49c9d3932b314fc618695a0a7d707c4a3c53938e9e2e5403b9392a7cf1bec37e958d05294f6e00797caa7b30b7416b53d782a652fa4e0c9c100be55ca5d7c0b7061a2eba9e8c313175d4f1e28c860ca77f1d242dc522180d248829d3c0472b7d4e1616e80f2a5831a74bfe460b808e4b042a3860b013a4b14a27527ba8be1eac44c93df27090a06140927b0dfa523a92fc69b24bd4e7634d93fea7331a74a16539380ea528295bc68101411de63bc87a68ef71d243d587a729de1dec9ec92b6a70b1d442e043a1aa620e829bdc55b2acd4dce05592d4a6c30a4c14886fb001e0a0a6a8c291052600646a8491f8c26247a9afc57525a907ce0f981e90cc94d6e00c8011013d4d5e16593b6a69f1b64bd84d5f88c61f5c1d340e3808e357a06fc9a10835000e06f800301c54d2604e80a10d0a5d5a403c74f102a201a303c5190c0d4d0628c8500822b048408a532f83ae5c2a972c2e925c94c8e183877d12394c7605582f101c14c6e3be9304a62f4b94a589562a5cb00e49725305861251ea962c06725894b062a392c0a5f700cc718894aa5df54fca7e52ed880e19926ddc04302ae36ea514c5ef14514bae39b83152b054b6e053812701b54b5601d975909c94b160a5809ca5831d249b94a298bc628a206dc51b0ae21c7406d4a298bd228a2959d29501b14ac64f38a3700fe2b0a403c8072a593576053812301b116e62dc922c971335741b7836d171135766ae8a24a55f040c5804491960e124457e4c3186c60d844f74a8f986230cc2ef8c3894471e8c620484d909a30624f0c9e1151e020452c49f993f203fc0828a2293f327e40818b4aa5531e8c58e52a38eee1e042aa82da9e1b18847b54ef79dee3c343108f168dff1bfc38687968eff1dfc410520b80fe19c49b4887324154a860d396c72bc90de616e8378a5334b1c93d805103ed4a3e252979ea50f454c6c3526785ba499a934c24724a9499e8d594ad2ca64a1a931d4e729ca072cba04b81887e09341b88a1f8942134a500cb811402) (ReplayFast.packedGroup 6 0x6ec2f7836328c652e403d80c701925e3441883d1117252bc21a8fa692671d04333818f126647e45288a6b14ee1ae43a086670db61fd40c7812104ae47e448892130c22243c5288205023a255a535c7410cce063c49991f914a2243c08e945d151929464898873122221f4487811d040a06240db93c52ec65e42499c9070fea2cf435c87410cce1b6c3fa818f0242095c3708911242618443a087f514a6062459687f5267e2d02483c7f508fa2d1a0c7c489031e089450948d3823a0814469490381d60394483954e831f1d046a7818f0e8229448fc890f023a081411288d391a62f1a0c7c74114a247e448a8931122621cc487811d044a199c367818f14ee4834499934b036e4f142458827018e076c07e8ba700f60dc44814a51844a1fd450ac4891679255e4698a8092a7067c11381f68c230e2c250843926fe4a5cbb48d8c844f011c02283e6844b1ae43a086670c22089411391f912ae243c08e820507ab234c50a42278fea27ea112c3d50c22254c223824d0d0a365c35c87410cce47e44ab890f023a0814528837109a60a442479397044a089c5b981b301fa0d749908f810fce2fe2528c74123f2243c08e820511a61ae43a0866723f2255c2458ba892a71d041ea91f90c22199c35c89570e8247e4487811d040a234c8fc89151262244c439891110fa243c08e82050cce2a040c4934b036e254c9e2979103b6209c24580fd018e01ec67d8ba90b920dc40b54957888e24449098c15121e04741c584a123524dfc3fc8465119e363492e80fd05fa07446aa82950e0a29ac48e43d58c220f545288447049a1a146cb87f512ae37641268371165a0a447024e0786ba408a6ecc48b1669305613682671b1929463a087f514a606245288bf1a67e2cb2528c61107aa255e3fa8b4087ab111c3a086670fea1ae41c584a12eee119492e948f0dc224449098d8d12ae128492e81b30716111c1ea92890ff24dfc8d493f51bb1255e4ab848b14a229ae1658a6a96ff5dec9d381f6966f1fd46a78b36920705ac2e48cfa91fb12245e746cf88961a141268d972d665cec3fc92770042004c014817b01be2e4c14a46118e82184423e8a1d0fea2d1c10291f9121e047436788d317e11b3e12686b90c2a49dc5bf8c0f03061d841ae8933104e381a308c7410fea305423e91f9122621cc488921310fa243c08e88fd0cce184435c86cf17620dc45a38a8d040a06dc9e2818912a642acbc881db01fa208c063807b120605ac2b685f518254326b3a8d9b0f4d30568648c14a19711f460950c98e8211f43fa91f9121e04745a3939515192ec62458bb0982b11f460a44f98f264fcc27c506b8e121c3c4c6c7a7131935662448bd89a87031c10e85a709ba43225f1c1a308921fbcc0094f127492a7e56794410479266e408890c932f09b49a6494790064df241ccd4306491fd6060978a8fcf1b742f487612cb108eeaf5904a818308ec22580c08e2b011cb1c40c18476070c121899b0d0a1c5428b897100f604fc263823b1c06090c0e18c350bde0d8c48d946901fa408ca6d833d018240d238ac23b12e204fc12181c3047a03f403d8c350bde246c431979702751c2e3d891968a2f1b646d78d592be50c7ebbd893900a2541a09fc13f0476380c47e42df8c2e1fd438a9348827f08ec225899b0486070c35c8489027e32c43858740827f25c412181c3027e08dc10689a3290904fe36c81c30d0a090c2258d971d2a25c402296f529c246fc936813f1346251a09fc971027e05240a5810f237e070c121844b301e3a5402286851c061b6436d8839035e5bec18f82df0d9a145c2d38503251a5ca437e89d32da61e3a28bc6852d36578491e85170fee5a5c40b45178fce1bf454a8a9e863f1a1438387f50a2d0b7e41c813f0292052c02296f5132e0b7c616831f0efe1e04358431f808a5a749638be285bf509c2d387810a064a34b94831f05bd265eb4d95e1247a4a043f387f7132d1f9e38b872b153d1d163fb938a8e2b1a143f387f52ff11c2e33382430386112c658976d1d2a25c402286851c061b6cc0794851b2e0a4413687030e16099c13587110e2a140c54a8d8d2a621e9c909891128ce172454f82370d3a1ab42e18a8f0b4a1d142d14a9f829204fc4e9878e9337348c11d434d80fa0db4139423b891208ec4cd834d153e41aa5edc2cb18c92a7e2f792451236218c4898873153e2f1cbeb8b68953f0d8c99980fd027601f45b445cd8ff217324cdc489069a432a11dc23b069a26162448a129247184c49145cda8da10722dac1610a9511d62f185d9153d08eebc58247069a41ac3379245121e244c43984750422128c934898504761eac4cd941101fa040446589a317be4dc43d185d90b9a16d48458bdd0a12054435d8bda933712245e34475a0d60d344cd834d08ea491448988730cde5044865c47d179d11d61a68474a0d70d34821c48914ed3f6686591ac932b2654632499b848e1294220899a9f17121423e8c089e8b121423e8c049e6f121423e8be69e1718e426e96669d734a448d84a6781de299a71ac48508fa2a0a1a6c6db069a20ba2f2d1f32a361792711d25b12b117962f295169c0b0d749b24645875e191249fc4db127d36860a993ea9abb00bc6ae4d9b8d02381255ac741156935962218da09a074cec4ff428f84d60a3a2d9c3630b65340632a8e2298fb))) (q (ReplayFast.packedGroup 6 0x244c33693690a4615d4b4f40a38fea19dcbf184750c2657cc38b876905a2076c051933489e31c14b4b82d70032074a0edd45f0fea19dcbf181830d721d94a53871705a24cd425d808d2bda05a40d985c909161b8c5dd890f1226232c439862f0cde56d40ed82a9056a402a0c2c6770c2657cc23a80d110061fd4a7192bf0f4206142788769287e14f2278c6130a5e028c9ff447589162d7a0c2c677257e135c0c186130fea1d6c40184750c661da4b22853d2f8e364c0d9921116be2edc3369623241a244c063936902d217240c28e170a1229a223ac4d70a02552c9d0876502d2488c56840c3801a1fbc4cb84330cee216410286130fea1ae4269847511fa030c99283e307c24afc0c181a524b61cf400282cb059a0c3499a92f316da205c38b875b0a7a1d940d9806f242205ac2e486e3121e0474a228dab12ae061635c86e3122621cc9b4866f267e17c45fc40c391fa11d43f789970cee184c3fa83930722340c6af84612be6030c3f4945f07ce1ac40c186cb0f3606143ad88030cc613c437e876705ae4d6c00c80b703a646ac0b5891f16be2eec5db85c90a0e19b4ab688a7122624549b489310a4615d4af446638fde0f9c0d289970cee184c0a080bd2852053c99a8955014630b20c2c9d3030a36aca9044f18d9619dc30995f30fea200c27882d70e2e00640e9969689e306940c186b90e0a0b443be8769266a12ec346808d1ba2480c8d5816b03662d7c5dd85c90dc6243c48988cb10e613c4317d4bb14d113c633795b503b60aa415d87892219030e33b86131a0657cc23a84610722357c1c988fd0fde265c3fa82cb059a1e0c1f38183034a4cd446984f529de030c95f869909e203f40a08073021a019c0a783252f461cac61689d31b56262a278d4ef040a1fd4278881713a6198c32f8dab00f2171c445808d185a29744c544f18ece1cac19280c702b6229c2e18c2c818713d433b86130c5e1cbc2788eb90d62205c0ad81412d12030a47ecd55029e41aa469c6770c2600ac87d92f30a2a205c48f87490eca01bc4698b65257e1e5434c83250b8e031c61688a691a71404077878f90660c923c1c2cd08c20e4c3f789970cee0f4413d827d061a5a4431c8eb909ae43ec9798765102d11d63f789970cee184ca718465257e4b3c1c983911a06060c1e895f308ea1e0c3979653128606123c1c6770c2657cca7192cf03064afc02982050fea1e0c3fb9645102e250c3ad853d0eca2d7c0d981d300de48445db866d2c4648344878913018e04749b4887302d617242f889568f07135ca7192230e2e11ac356878f0f061eaca1488d28f1f1e6c2cf86331aee1e3a469c4d70f561dc4a538d930a0111d618d831d018e056c07781410e6a556ca6f88a7241a170c33784748fe34c94bb383e08fd30f44bdb441587161054be49297059a0b2c1c587e9119e0f7c1f081a5033a1fc48d348cfa52e0b2c944965504f609f44d08d5a90fb168c6ff85a490b310cc0068689887212841c584152512184c3f793e927ea0f82219c47d11fa11f4219800d0d123b64c00824d09ba304c50e85e30f1230d40698d0c8d1311f43fa8b4708fa10cc34447c991d2060c7854689982633f454645f18106383a294c66f036e5b32219c00d0d9610ccbc4847d11f910ce006890708fa2a3433781b7248a12244898bcf10e61fbc3199237181e382c0ed41bd8cee498a0ddd153250e10cc6bb418f89d618cc6cd85ff0fca36420c6c4d11e99017635c86e111a6243a006c7411a9e06ec3a086670d720034370818d121e234c49981c7087e06f4250800d031e1d043428cd70ff2359420e84d107320e5c5c986d7197e1a14bbb81c70cce1ae4370848b040a246c43185ef00ba518ca5c8ba717ba01ec0638b791b5a07f20ddc7410cce1ae40c7800d0dc2063448788cb023a44e45ef418d801a1fd459e40c98bde0db4294400d8be224cc00681bc80bb17bc33386b90dc22444474805c801b1ae43a08667031e1b84539890f023a111446781b10019017606987890d122162006c5ef040a199c35c86e1122221f40c689151262246c4319213121e232c08e89af135a03fc1b194b928c644e49e08b9f019201ec02e8bfd036606ec5fd9219001a59d40c188df0f3e1894b5e87c8919f063c3a086670d721b84487811d0362233a294c0810ec21f9caab8528919f063c2f787410cce1ae4370891b10c61fd45fc80ff131620c46d548598cce1ae4370891111f2034c3c48db310b224f22f8c6b90fea1d04333818f0dc2244448a893111d2233c5a985ef06c6249428589bd16aa59d42f892070f3e03f43e396d70f0a350a4dec5ef0d72034c3c48b59173e15f43cf95ba924b0d8c090811b16ae1eac3d181031f6613447c948cf8d721fd43a08667031e1b8448788cb06c62a945ab8b2d0bd717ac35c86e11236218c48993690fea02043b08ddd10621f9c294892516a920c61b694708847108c09d41bd906206f45e748318e82199c35c818f0dc2243c08e945d037a1d0423e8b36837b241c49981bd0d721d04333818f10621b84487811d283d20c63a086670d724f0c0c741bd8e82063c222847d037a088626381c70ff21a142228d65083a20c449d8e2d09a20882418c4d124ed06f65d881c70ff20fa433386b90dc2244443e8205031a246c431890f023a075424280ff2782233c4de89bf037a) (q (ReplayFast.packedGroup 6 0x882105cafd041603fc2f78422876b030c02e8d23081e0b7c1ae83b5044300141108d1724ee119c02287f9038e1a146c38d9d2692419c1e889d2876b2a8457242df80ba128450f852319ad030e0618499076a0b7c1a8c47d17dd0b7e24c80c317ca0ed41ae868506a22d140e1851705be0a2c263902285bf5db402e800512e23a5402281c305be0e9c342851709a608f49d98a9f02261aa492593810ffe265ca988b61060e2cc44dd490388fa30621dace0318022d6c1a8c35d146a378cb0488cd01fe06c461e888710be22a41a8879f144659d461b85ed1061030e24c800d1db210cc02e8903120e134c0618bc7076a315ca498c50920f28245e3490381821b144c28489171e2cf2469c9472f0d126646988b70932131c45b8af103861a1428b8e04893325c474a804503861a1428b86d900ba134c9d994c7047a2b3c54f86a9022625a404e849905164e044a387ff222e448489382b7104e427c18a912291a7380c45bc9f515e22c8455c86b7171d229e69096468187313406184fa91330aac811488b8c9a19840ff485996b6003455c405d905a01721cfc39f14dd0176223805d10b2222621987ae90b3111c42c805d15f9216623b8ae490930a2c578484789322bc241cc8891499209623e8a1a8fe345048c283451f51126624c8afc8fd32bec23b8ae28fcb460422891688f5f122423e8bcc8f431ab434e85a50632168a306d4490c1a398c15f90188f3b17042e1851111311e36049816702e217e4503478387ae59923aacfcf054e3f72371ca4d163a4aa4a7f468f8b222f1202ec82d00b91a2e1498291052e1d54a938075246518d610a86348cdb1e2458b463580422f6a0eec29305221c1c00d83a280bb077402e863483bb2c8402ec05d0fea2b2c2208af1088e2b9421084cd0fea380c52681b90cde260c25196552c463b5c489874110e65f5c9ea81dd13ea020c0c1824726e22c3c92c84f287eb2ae45788a4d15ca0a2c24f95b50d160ecc45b83f480bb01745908635888e2f9202ec44b099a133c26184210c6a111c2208813102201746d5866d149e2c8ca3f8b248cdb4d2c2448a5480bb108402e83f394a62d04a3f8b3c80bb19b402e83f3093e2a0231ac44b099a133c2208ab90c6a2b2a336d04d1a4a34a483c82a70cc757cc814463595e2293424f88488c5f12245b345819ada1eba297c4891421136e01284da89f719e427d4529854e399227dc52f0a51136e00c80110042136a07ac58101ea13ea306d44905660ac473945f18d8220aa2c0d231199103d6365932529c65574165801301ea20e439981848a5f24e4bbd95bf0c6a004caae932489f719e4365932509f618e40d091ef2b8620e227dc52f09f6013c0c2452f81ea20e439a81848a5319e449c97d10c724c940d08bb923dd0e66219800d03b61fd45c08399081e148e33c8b811efe071c26897f50b9a1fe4350909b2eb9103ea438d5487332e040e385cd0d421a8c36b957b08d6046c6724347866a17343fc86950d421a8c40b841d08d61e845ff433587321e320edc3350db61fd40ed8257001a10cc28084a1143e018c1a3818320861ae4244813700fa284a1a3c6db0fea095c1a38c4d18ae29dc2948a12868f1fe433b96550db63cac967863925a6205c34e94e309ae24e4aa5872f2c0a43ec27887651452183483682b5202d076e0ed833589120176280805d0cde29da0edc371001a10cc28081db03060cd4404977b0d7212248218b69026e3e0cada43358ff219dc25081bd102e1a6c36594e325420b34028804b25ae0c920edc43306e212840068501143e23f429187eb1012076c1a38335023a243c92296830bd22a721a3c677094259541b880ef1a825a7416582cd13421604ba043358fd61f9419a85cd0d2a3364198970f03090cd6b2a820503660744a22822312060cd41a3818506624e9cb799325061e103c88689d718b9076e1b884a110121fac3f286772caa287c29797410b9a0e5c34a833103b514be0e581db12724e9ca3245238ff219dc25083711e5606f431c92d3102e4c94a7189390e5e0e5c3ce82cd030a03ac8d340c3aa9a068c33c86372fee0f9c1f1869b09ae09ec0618b7b09b5140600680a3088a14040d186790fde0f9c3f483e28a03003421980a307ab11140d187ef1db25e241f383e3099213443c194e28147111c051885907aa1404a0382051116122c24f8a0e87ab028c42c83d50a031ae44f28b8f15010f5636d87f50146095c42c820508660f54280807b001a1fbc33b86db0fea095c35c84d3026e02840c18825259e1a3c99394e287ab08141ea8501891e222a1eac2050d72134c03194d5121e0474280807d07a9140600687ef0d7204dc2788315104913c673c88271ce9028e22380a289b75954ae04475a556055c26d954e85a319bc0db884729a9076ea6e818501d6056c072868d02a6154a0c2c31b064a0b343ca41378cde06dc97a94d481870f448bb86388147028c26380a3001a19dc42c800d0c2613240618c4f2be636bc5c240c3891e0814264888b14c6381454040a3801a1fbc33b843301860dc43f888590866030c1b8800d0fde19dc3f483e7030611d40d283910726184c09b95f306a6265c3fa86b909a203443ad8803030a517c6af84610d621b2c27880a30dfa1d9c16b9305080200649ad816903a6172448f848b0dc6229c2838bbb176e) (ReplayFast.packedGroup 6 0x60403180ef0e8220b416885239642216427dcaa7180221bc5d042d18e821af40318371105a04841128acb149a5354487811d10b20b446a4968a85a30b4427cc42b15e10606009818100c60dc4077868700ba134c247882d02421a14bb68d272e5a07dca178d97036601ecb5581d301fa052c83585a7263e4b24a1487850596442c18d869b08da0f4c40b875b10b21d0427c84fb040a08ac4429369186e3104334964889f72c6c586964f159113e63a086bd044a0d1e5878acb06ba5a7a0e9c0ef1aaa4c7c96482cb2d09004e111806301de0dc402e84d30942123c4168b9d09f6148c009816702e2275c2fa8a072dee2e6a009c05d00c60dc441684d3091e1284111818109f6148c0778b9d26b60d1c0a58067193e326404f855b0026011c02485a503a613e44e98697101e5e1a291c74115962da40068cad14e9145e565800d0c5d0d1e031837100ba134c07784a1173a05b41a385f50f5513ee27d8be5156d13ee0068acb149a0fd42168aaa868f018c1b894da84532f94590422380c60dc4077868700ba134c3428ba503ee07ec6cb969d03820b2c22f845d0e2a4c7c5f483250b2a41aa0c0c06306e203bc343805d09a612843a0848f105a1a043c6962b0bfe2e74046809720d605b496480fd09f6088ca14839103020f8c0d987db10124a4c26e8347045221621a3c6bd1106484caf186230cd62a9a111c347000a1a1c08f87ab00420b2c2af81d306421e4497982230d2e194c92b931284474bcc34088d30446567a27dc5ff20d603bc343808d25925a749de82cd08be00ac64f811f0c32432449c878e89332bf4526978315710eae7fd83b907760eac7f2442381fe040c55944158e424d7a1fcceb707623a021ccc983001a27721a7c8a9069d030660080c115e10e0655380c114990d4668395f8868f1fb413e84ed0f261d9c39f40c381fe17bc7e080c285bf1c0c133826b0e2259543ca84c7063909ce594934684a3484c31341cda18e4ad47f3413b9a2621f423240f587ce05ec1f040c38bde4f32031c82d00c6030c07a813b0182122423e8b67094e2df209dc0f500c6030c09d84a105bd04ee5d0805d07322cb2071ced52619018e41680c301c60754031825701ea03045d040f581862b2a071c0c300c6038c1288a6281c7030c03180e30276030c07a8b2c8277090c0608a6081eb1b140618ba116e62e3c50640e38186018c51b89e7157a2b2412186b7171e2aa2064c35d1b51030e416805d01ea073425281cf0186030403186d90b9a0d743a08273104a04ec0c4807d09a2017425281cf0ff21074ba082430db2038c63080c91cb2361c5df880f1cfe0adc75742738db212940e785cd0e821fe420e80c104860e049998a750356494429781891726134403e92b71cb1088e3408744839b030c07a806300ba07341ae80c10486209409d807d06a210ac0648d6d0445073602e806301ea090c06180c10946073411dc35d04472a9c6f18223180103d60318257018603d411d89030942523c5f2423b81ea018c12b8685018613445f2800506ba3004264823b1add03d603182570d0a030c02e8433001a0f5407a81c709420cd41a385cd0d2a0cc4268915281eb018c12b84d1018610cc006806309920f54309868500c6017427d863522a603d42c089d309ea3ccc3658809259e5f4431981e310a5038e035887701c6033c9c39542844710ac551413b8182090c28b40c3905a030a064c4d11d51030e06180630276095c252805d149a27d4590866f0d6e588c4899369149a19bc0e786d90dc60d3407e823f0ff21aa4356841d0192361c110c681161d04ee03180c300ba04ec4fa41b180ba128419a84150716233c6c687408277090c55c80ff06b62c842f79683121e246c08e88cb10c6517489c883115fa2c7458784d10d061b5c25081c70ff2523c2e69381083a2e4c9288ccc8187030c031824b04a22bc44fa8a4d15722124215849f0362221443988b507f24daa061c0c316422bc44fa86b71071030e0318243116d018e02e82210186018c50f8acb105a0b7a061c82d0276088406192550182240a061c13b0186082e21989028187030c110813b0416017450f8353081e01f41118b5b124a19bc13985e50bd603f45aa920716a5088e250805d040a0e640db80ff17ca088c20a88850e8221cca2a440f80ba0ed4553420b80ba28d40ed89fa827720b4211840f0442082c4fa805d094a073c3fc841d047a49fc3568acf164201f433786b70dc2246c43180712aee03f41ae9251023204ec2889498841727d4590807d0d6e0d741058ab88847103c11089f51642495433796231236218c55c85ef00fa518a207c0c314990886416822117420884061840f0fea36ac211934b1659108e3fa805d03b6293a207cacb0443030c1108c0115e21fd402e81db1681088624c84230442030c02e85170856103c42690688a2f11f4545449984422c82211c22101860174553842b081e41a411d81cd2a11103e1ae842b098e412a11dd60916b50886061822108660174526842b0866211c1ae823a8443030c02e8221001a184c33b840f0856229a207c7f500ba0ed60ed8a52844322dc25181cd149a10ac4249026818701740618063105a088450f8acb05bf10cc589422180ba030c03184d317422824565800d1db22da2061c82d076a030c691805d081e0b7c21987af06ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16002811d00c6004c12989030191001608e80630026094c5ad80c90362004c031824d04a604745538185187a276c620800500c60174250838b252e4dfc9988d132d5e50d20d8c01300c6094c0648be5023b06c402e80c9001a1fbc2198689023a49144888063002609340ed8677030a2d045aa85e30f121f245f841b18192018c0de8012823b032402e8063002609341da40c980c6004c1298b2100c6004c126820b0026047435b80c900c504760318013030a0934526866f2c462454498890f023a19b458b8ae5157209cc2f181b7268e33ec3484185802606c4110818500c6094c481418583621b140318013030a23f4110837101de1a1c129824d00ba088c25092a707161a2492e92970e8207440e582cb005609ec1f083df10120114029946502762a6c2fa8d8d11ee04745538859272a3102111c013030a08840d8800580c6093412980051742088c30986772be6018c129824d00ba08ea111c74110b2582427d42218362061400280130866003433b868900c60934006861304a657cc11241b180c6004c1298b2100c6004c126820b0d6e018c00981850193093447e8a4d0cde588c48892130cde0014031837100ba06c45658af101922204110418580c6004c1268253030a22243f4820b8d6e293455c866f0dc2243c08e945115f906160c280630026094c5f28063037b0934111418b8b02274a0c2c18b0d96018c009824d30060dc4077868704a601740c284a1066a06f4198832514ce1e141058b210d6e0d1a105c4eb1b3506160c28b208317018c0098253049a062c0068be483171d0410591f915c62b245258ab70fc210b40c5932884171d040d0c9112426293489a8ae481471fbc5b2401380c60dc402e84d30146004c41685230a5d028e051806306e2017426984a1002620b42f240a380c60dc402e820b09a612840d08013105a003433b800d0c26028a112c05d03b6188a105c06306e2017426984a10342004c416820b16420014031837100ba0b44112420b905a2c84031837100ba134c25081a1000a004c247820b05a319dc28b420b80c603bc16841a18026018c1b8805d09a6123c41681a1111212643f441bb9c120c920d0c82d03422f940d0806306e2017426984a1002620b402e81db081e2cf45a0842507e506864168b210026018c1b8805d09a612840c2c3f51595004e00981a10336068c309861b030a1a14031805d1b2e0dc441684d305ba12cc3fc96b3038e5fd430a84752dda05b410585690d9613d42fa831f0f5606ec3478b65127636744608e111366359a105c06306e2017430286d71b3a5d2c5df9614834306140d08433105a240a0e9c7ab16a22e446198a2306ba5caa0d0c82d164206843a086b300c65db40c2805d06e2134c4c0898300c6349c1b884b30c2a2b2c587822907aa0d748a487e70bea4aa20d0c18500c60dc402e84d30d9e12ca0c0c06306e206020c2c013105a06140d1845d17ca06840cd81a300c60dc402e84d30d0a365c24781d305be189c080906b1aaa17e410541d381de30fc34381d3041703f435c862f01fa26245a994290bd21b741058b568c5f262c244949c88bb004c0c2806300ba1a146cb882d0c5e1174590462f80c60dc416f89830c4f06840cd81a30056553c6d2445d802606140d0819b00c60dc402e86851b2e03bc61f868703a60f5607e8983161e50a435b86dd0bd22c74105c90f11964eaa0c2c06306e2017441686851b2e134c2508185001a082a0e9c0ef03a6059a105c2911742378c7034185905a2c84031837100ba004c3428d97030a5db469387410d66260c4c0802b2a9e4b24165831b064209f41e88785244a0d1c61f95dc830b20b4590874100c60dc400981830303199c3598ae51782484c48894fd0dba2c5c61f8b0e802720b4009820b030a004c0c0418588ba004e009806306e20174269882d094206141ea85e5954e018c1b8805d18022e841ae842b20950f56009818500c60dc402e84d3094219dc309882d0bca0f54051c0052be6028c311c06306e201742078b41165a17ae145835d26a90f5602e81db081e2d045de8b3c844701740ed8a14830b018c1b8805d0cee0f545d281f703f6365c111809703820b7c23a8eb90c721fac5bf81848bcb018c1b8805d09a612840098677091e17942f58273000a145a139c6b7149a2b9455c866d04e653522f5d6912f32202435b8af1149a2b9455c94d5084a2ca49a3906f0f7e412a2f2c06306e2017426984a1002619dc1ea8ba503ee07ec6cb8223012e35b40e082df08ea5a7475c8acb059618e4b1c89d4830301740318371105a134c2478b2108661262009c013105a0604297c90316410606031818100ba004c1b884d30a4710cc247849883030174009806306e2060222ec06306e201740c0c4d324ee12ca009c74100c60dc402e84d3091e20b4250801303021174291822580c60dc4090805d044a5c1411480050d02145e56580c995e22934424842b019111760c0805d00c60dc4416801309a612843a093191a4e07dc27f8d6d08ba30dc61e8de31742137c1ae910688bb04841129705045319b41a3418180ba018c1b8882d00261b3416f84d30302128428b8229001a0fd652683f5085a10ac56b418180c60dc402e84d30d0a2e940fb81fb1b2e070423a969d0596117c22e8be9263d004e031837100ba134c250848f0026) (q (ReplayFast.packedGroup 6 0x1a1417e865f11ea0d9425981d314461d848ce44b3800a06141b2800d25522124887408b802e09342698005040e4a646938283105a0d54398865d13ae025c0458d7124b61cecbfb873704ce0614342976d2d720bf4259931f0caa197c64286df151e1b3466286dc8dbf005ca2546dd9af60bbc17d91448d770aac8864355840e001412692991a4e0a0c398865d13ae1cdc37e84d3030a0b54a7782e502ae0d541ea465d840e001412692991a4e0a0c37d923b08ce4d82103c24d000a0614103831d235602dc16b86fd0e0a02dc13586851b2e0a544e98769152a4c8481d81f70a2e12ea103c24d000a591432e89d3040e0a4a32ec0170f36591496682530e561da4342871103fe17fc90b86bb038234fc01541e3a1ea0bec86241db800a076c0c241cd8752431c7f391ef0d22014c0e681e3038619740d546dba2fa0f1485b465d8ca24afc36595c28a2f1984328938283c73f9c348800f03c652aa0e6cfe707520734863869100960334230865d0dba5dbc28b86c70db5145e1d490c71fce1a44025801123de1c3428b8005105d1b761d486991fce1a440298651257e1b6e0f181aa8d230ea47f390c702f61a440d346cf86020c1478f46b387720ef4875469183c63f9a344cb49090a2ac2343c5190ed1199e00b865d0cae01bc964923f0055078e0f18c508c87330c4e946358d0a205a317c6550cb64bc2316cdbd26ee33d211ad4cd13a208d48fd46278626496a019c033053e2702311d0b505fe3d0a30ad0e705fe3dba308c3051e1d18160028357030917ae6d580c91741179600295a08b6b00143cd458192da16042ec85dd145d16064b68a2d0bde30e2291c0452c951176be6908887330e6422e899d091225d222ec48108b9135e242898088ff09ac1338687295a061218ec31d1286061222ec45d073300140c284871345076637d94ec830f1a6ca674137802e09ac59941019d36447c15a90a681e70bfc8584029800a121c0c24025a5de2d6200fc4df0dd6420a00bc643000a00943878701002e1e64a92801f0b01005e00b81010e1e1c242fa898c803f41ac00b81511aa9005e0798399002e11fc4ad401781e6007c00b89830306135c2428189030e2724bfd899e803f25342428950802f03cc1cc810109ae005c01487090e02007c04c813712f2257c217807d03b221cc4898523300a4ba40d4897b0ed2397a291c97f301219bc2f786de826f007c00b8399013203cc242899100fa148c4bf98090fea04dc4c3452381e60e6408084d7002e00a4c0292e90352270c72d85ed138a17cc72e40f381e61c040028017050503ce38780050e021e5c0028017004a03cc291458185ae0b921ccc643105a190c1cc857d800a122c0c243998c8600140c2848712ce135cc0083988a471c3c012851785ae0332172c2e506430c840c243239812300c26f8c04819b0c8c06681848a03157494085a289f71fb417e83e68937128c4ca418589362f0c56a848517661fd40c28501166906160c28ad48937499456a437186a60dc41c04499983e121458a4475890a2c4222ec99d090a2592212c07725d9103e135948a87eb1edc3d990ed22660a7c76d43f3991222ac593845707810f561da919323361ecc8ce43b5876a1ef43db91a0876b1c2c8ca43819ac61eec3e091e486e31ee43e191de868f0d1c092812d1eb50d1e7da81331dd90cd60b2922a86633f5c76987e31d090c7e18f830105fe3c4a18fcf01060a406a16fc2e11df2188479d42d185f20bb47f78621228509ce78d8f39056e3cfa11ec7a505c20baa11dd18b1fea18848cf420b899a133c0d0c1a105e60c0482a41a1a01e0bec80d413f9e0e0bcc78040c9827e0014064800d15a904fe10584a5039e0684123800524d255444d8813f087233cc0a187f9083a52a411e420b84e608ec064820a84e7128406487410cce1adc002844123f22444909813f07164a5c9bf926f1b19094eb22872b15290686064800d000a2b54064800d034208a211ed251047906861298d2301921d040068005165e06848fc4253819200340028ad50db61adc11d825701921d04333813f23f22444909861104170034105423b819204fc0068a73045311ec57e413f8192003409f4225a0960afc7364223817a517c91486b0844316d42a841db9982250a0ded25b12b906c6a9d95a12a79066e9cf862c831f00141bb4181af8a544a064c0c90302122c002818589122e9a0c0c00515aa032409fc48715c9047627a8e008193110406486d9094a073c2e640c98d1210cc24d820a818319c4a3a406381de1b2c0c74005905a0014031805d2f42128c297806300ba0014bd08121027e06141b880c90946060408e84a500c6091c1b880c0830b0614031800500ba5e84251852e830b1adc031805d000a5e84090813f09460dc40648181023a031c1c0866d162e19bc2f194fd122223a42be85570ab22c7496c8228823b018c8df8971023a3664a7b918683031c0c13387111a210326031805d000a5e8425180c90a5d047603183710d0e0174bd091bf09463a546cc96b916710326031837101de1a1c02e80052f4246fc25286d9024204fc06486770a2e3a540cd8d988193018c02e80052f42048409f837101de1a1c12384a50e820324060cb9d00c60dc402e8381018217ac56540c980c60014090813f237e091c74a96b903060602009c35d1921) (ReplayFast.packedGroup 6 0x83c3a286611aad197650a92a914220014be7882d04ce091c50a840f0192286c32e80511a761d0402388a70f56287498085171426315250ec84712aa3d9c1769150943700142518228942b15f45084a1394262c6c2ea8b0c942717a42ec8b089423090441743d5a9a6121495443818e6e0a0a1b8c3d506e21efc1c04a0f8e2e247a107c0e7041e5a12504c9790b4527ee245848308f62bca3a2c26700561d1402a85a48e37423c84290951cea3f7c38d909693cf19dc71447ed85fa1fb41f04903a52e0b2c37042dd85ba240a461c2dd11850b6616e82d893cb0b7496546df85ba1b7a4f1c2dd2a211aee16e86ba84470b7411149dd85ba53ca0dec2dd2965061616e81bc802f005c0c2484d909a0612031c063030906c616e81b0837706ec0c2419b85ba066a4eacd7903091e863d0818493a352bc0c24839907206124e5c2dd1c451a3e347818489b7136c0c24005800a06124e4c2dd2c8922ce16e88b2938b0b7493d42e385ba0b8a140c2dd0501270e16e93da85ab0b7416a49c185ba566a4dfc2dd26c126f616e8d50895712ac0c246ff85ba1bfa4ddc2dd27d91fae3f58184936737ac0c2428f851e06124d8cd8103091f263e481848f5f1ebc0c249af85ba37e20f0c2dd03c1247616e891c91c323840c249ad85ba2dc24d1c9e30309268616e950e933f0b74569499d85ba3e72218c2dd086112e616e84b8932b0b744d8499185ba5d924c6c2dd2599262e16e95a093133fac0c2447185ba11c24c3c2dd23fd261616e8e9693070b74a4840f785ba03da4c0c2dd2d6d25fe16e92e282e70b740b9497b85ba560a4bcc2dd273d25d616e91f692e34d8c0c2496d85ba4c2a4b4c2dd28b5259e16e96ca92cb0b74a2f495f85ba4f22143c2dd050d257616e95fc90770b7441d46e38dc606124adc2dd2b0d255e16e959c92ab0b7471b495185ba4f7a4a6c2dd248d251e16e943c92870b74963493d85ba2e8a49dc2dd2a0924ce16e926a924b0b74750491b85ba520248cc2dd25cd100616e840089770b7425d491585ba2462450c2dd1141244e16e924c8b5b0b742d6490f85ba48a23c8c79103090c6618c8184862b0c540c2427b84f60612186c30d03090c4e1898184862f0c5c0c2431186220612078c0f103090c3e1878184860f0c1c0c2430b86160612184c30903090b361668184859f0b3c0c240e981d20612141c2dd05050dd616e837486ef0b741bb42d385ba0b4a3cdc2dd0f3503e616e80f8864b0c940c247938f26061213ec27d03090c6e18d81848f2f0b743cb40e581ca0612075c0eb03090b2e1658184920f499c664818481df03bc0c249038d521a8c35780b52a1e22cc0fb434f869e221a47ec005030a18e416f48f7ae9e00aa46bc717102d233e00082e105ce351a461c155116523061c583e0916f3c1c17d8f12916b22d40fb830520e23f7cae9907b07d6087451e48b5860a418a250c8b50942466a45ac2e105f6457a16fc74105be0be417d8f6b1ef6188477f488f9dee0bb481e8fd10c42411a168c2d1111d0b7ea3d83051df50b4616882df1df522a61768f2c89430bbc8a34439894210e494b976926fd229e076865c9113582459d4881800a06840c2449b800a49a4108849a90c7230ca9b48598efa0932429c48b1641103e416857d1641005e00b840e909b005c6c84063802e018a41cc0172b8920c600b94fa904b005c4e544ab802e12aa06fc01701bd1ffe00b934e8fd7005c87d47e9802e39323f1c01718f90a3e00b828e8f93005c5bc47af802e35d23d2c01717951e6600b8ee68f1f005c680478d802e39ba3a2c01719cd1c5e00b92f28e2b005c566470f802e50a2386c017276d1c2e00b88d68e13005cb684701802e4c4a371c0172a9d1b8600b89a08dbb005c62f40bb802e02ea366c0172591197600b93708c2b005c94f44b3802e4cd2233c017244509ce00b9224849b005c38b402b802e00aa045c57d01162b2a048cac908f22df2045c24d000a061404580910d0a112c2338d9703fe193c0fb829103821aec32e86cd0966005c002818505fe0b9c36f8ce70c2a09cc96687771c7e0ad479c44b3802e1b3400281850122112c12686851b2e07dc233829103fe070432786bb0cba1b7c67384b305da1b743bb93c9259a18d236fc7032c851b7673e9099055242b2366c005030a0244225824d0d0a365c0fb8467052207fc0e0864f0d761e6c32ec6cf0d9a012c32e830521a642941548e888d9f0c043678ec1053a3a62367c2b5053e4472366c0170dba1b7c15490d30d9e0bbc36690ac8dbf005c852830505de12cc36690988dbb005c744830505de12cc73e86cd84d6563a35dc2fd2201197625983011c960ad47af44b39c7a3c641548f1e84a7192432b81fe8123022c266824d0116024412992eb000a12ca30ac2b705423cb2129c091000a094a139cf251eba0b9c14e827327ce3cba048c82d000a061404581550122093418f409181160524048809702c60934002818504ce496cac192c72b0e0b5c37d923b2eda53bc7478a8f0f16476489682ab237112ceb22923b01a10d5630a8301060a3c8a16bc1551aa5022e225808a840f081c17983012335081e87682fb217d074e8bc86bb2335022e00b8207000a093494c8d2705061cc432e89d7012e496c39d97f70e6e1bf4133818506aa20b4a77808b2e2e055c96282e505ae))) (q (ReplayFast.packedGroup 6 0x63c416808b030a131c26884cd000a05540ae80b726364c1437e87050b9a1da440485eb023a13cc0768ad91fce0f9c56f863b801a2b92279c9ad09760a547f383e7127a1b3c80d411d823a03e425d84f28b9b00144c5808b000a17ac54d9579137a0a5403a80c90b9a4974a938c5715bd17ae2f5898e8b5b2c5400244f98ab659fc3b884f88a2f1c443d344f98b82170c28887a6887334d41808d0a85d73e947d187b71f410b5e16b85ef0bda122c58642d793e217a424589f285031ef43db8b168473148428e8f68846b5f34ae941b59e1a3bfa0c2c00506ee022cbe78185098e13441a981b5081e08d41408a370f161adcb4f8a430bfe08e416b85a7242a153a140c4c7030a103c11a84d1099a0a0456580c909f10a0600280c9137e0a0211cc3770bfe5f3c2b3874525d61cdc32e96750a2e05a4141869d0472281a140c235000a5f3c1408567164a568c1758439157d0bae0028b252b46159c11a80c92f9e0bac21cd6f329c618ec44742eb95ce0a2c45490f8850320a400241b5830a131c26881b4846b0014006843329c6272c23241b5800a1e6c1bb97cd29360bacbe0834102863e420c2c4c709a200144b2871b031e5f3c4aa8281161210e40c281b50b5a118c59b91fb046a19444db4b37800a13444aa828108721334263871b2a924e3c59b8dab0f1641ea59bc78b166d06d626684d1098e063c0c280052b5e255414084390e3655241f1873b12f64c8c40481b4830b0014045895500a22cf414193250dfa4f64a94867703092cf602883d125851c6e0028965271e131c268818f2f9e56bc97f895505020b5c2d385ab273a10e42fa869d0d964c9490487410b5a2cf400882830df61cc4916871a967b00144b285ab0d961d042d385ff05ae4f644a686fd0e0a1da438dc4d1099a001477b8305166e1c6a59cd1fb139e1c3245acd2b19da188469e41b5916a06d47894b37a0e240bc59b8b39053a256c80d4a0b97da2e5c2f38a0a911f223c3a04b3ba07e0b9c80b49f1891627c259bcb3720e106d60da8f14967341c481782a91ce92cde81782ab211d2cd680b830121112a8632b86530c322a82599cb3305de0c048574b33a2b20b9c8734b319ede0bb48ac4b2f965e0b9c80e87b7202d2cbe82287b7207d2cb61738d0a96535ef49c285a1016a26ba592c73700a20a0a58ad7c320823c441738567203103ce07982ed16292c5e7bc82ff21e52c561738f249627259469b82d28aab3ca41798f5285a725944b3855505a52b6e5698ada961320b41ba40f381e63cfa57ec23d15fa0be417982e1201a525c7824afda06a0bb41738f07292e403a57dc12127092bc6021804b03ed2b8e0f080111ff903460688b6895c306b43324adf89162b8a56ec4b722fd2b5ea3e93bb0de52b562f185ef0bd2176456f89eb15ba4c545704ad3890a2b9235ac6b52e792b46301867b012e093c2a6888b1022153a174c2e9262d235e4cb88d68d77261435d4a69896a2c1a51ad6fd157927762e48a68833704ac51a4185830a066a060c1b90181272e4e589dc959f17549d543af875e4cba48dc0051c551f5e48d80048eff1f5c3bf4acd808258ba038c26900e12166135885885ab0b5400248bb91760e62564d3d900092af6a56831a932f265c1cc44ab800a12aa3f5c5d526a51e3eb2a87ea89b3194c26c465b8cb61e3a25cc619097125d64cb8974864b46ac1924ab98d362eb2551caa3160d2ade0008ab185c20bbc6e34aab83520f92554c2a11d252a9e25e8d9e93c304844f0848525612a3654689128137156c364809a954712146ac4aa180f200aa54fcfe7218e06ac0bd94ea94033b041778e9e93c328044f0477f88c61dfa54eca9d1a8e0bec6b04a9d85e60c046e34a739b0a209c6c542658d4e1a941328a7293d33c5c846813320b10d1e1a38f471f4e049c8ba425f80ce04da092c12504be3b940998f8484bf04b412f412993d241447c681291ce109c650a827f04e228d472744b5896a125c5a74a8d8716344a517ca8d2329285650a8a2e9537550454d86cf055a0b0484e4a9b8d9e550474082ab1cf52a5674082f31d512a3e54782fb060239fa547ceb105e63a22546c301217904fe54682f9027d2a3609f82ff201d2a2e89190dd053e3b2a37acf6f05f63d321c1d28b10f20e0c1c2800b0dea0b22038c0b300e200aa540c6cd08d909c6534827104fd29de4b286b094eb312462586b094e7389c71286b094df370c6e286b094d719249fb4a6984e238e242cc74910b128963fc863493df28943fa89ee94cf25942d443ad8e5e0eb2531cf0f05fe405a04dca6127c2026a530c067245d29763eb882094ab295415e82b72171295686682b322e1294e1539112866743fc1999164813f146404f4a51aade4a6a527c1eb04b929368a691a5067e4442520c2af1d5d28d609681271c8128560958a14945f3bc409a9416945b38c48f641dd87fa0772514cb6314520ae485b4837a86609322cac03b000a20dc31088df10ae038420bc485082e309a2c2c5950b0928a615f8b62824b414478781251f19288e2f185d908ea178c2ec8c1c943f12145784a1d890a2932061c07b0185286e71a8a40942b09c477881231e99284e39b879694230d8458048a7a34646643de919e8e8b1cdc4f2465d8b4e169439b855d0f2d083e50882470c0a19742fa810f0ab6336ca64879d230e) (q (ReplayFast.packedGroup 6 0x24761a9891c9053002428c882925d6253c4aa862d123b24740428cb692ab184c581895508e62be24aac6130d522c0c9758737008e1a9c46a8085097a326c1e58283061e11b246ac44f0c262c0c1d48c931b9e33d46de929d006e235446d887910d20edc0cb8db107960e2c6da842915dd253e004882925d610e42da86a90d4e184c242871b123a122c1878b871f1611b41e5838b127a324c10e8cf4927b021464d82bd054632ac6638c8a923b18b4042837c916b32bc10e8d049053002421c8645000a184c4148c3b115232bc04280872c7e371a454c83b0aea223e4138e129077209c65b482980120d7c28c8645104e1da67098cb70076280c2ba8085175618b418380008c8b122c3b4835f0c8a0c1465b47698c26120c581464586be0c141becc7f0c42328a004c37d1286002231dc6a90d4a1864046814b018a00aa004c37d274e0df402395e10c920df402386550c8a025c047828505fa002431d471b9a12087465b4645800a194c324837d2df2152c31d816127f918ee69a88271a790df632280050c92194c2a8880906fa18ec32486530aa2204430983bb15a622d45ea463b8c8a001431d46458c92194c4b685508c771924329855110120df431d864515b60eee38d8d09077637ca38dc3bd078e33e2322c37d0c92194c2a686570c76486438d86eb0c891c6e12c860304a91a36b198b028c77192432988110aa118d600089990c47146420acc831a6a34ac67680ab043a1052305c32b19d510e621c86230bfe1a9434b86350b56182c39b859500021ddc48e46358c46166421c85ff0c1656bc55b460b830a0de22d6c0010b2b0bb41708c92887310e41be86a50d2e16b42d586130c2e10e4b4d863b061e000431185fd0ad2184c6418d2b1a7a33b40558594887318ec35286970b5a16ac18a82670c2e1f2418780050c4617f42ff85190ca6195c32489a30c165cb43b284390aa1182e30986190caa195c32481a907ae0f740ff860b0c69190e15e8aa68c771a9434b85ad0b56099c30b87c9000a188c2fe85ff0ca6192431d8a4f0eca154231dc6230bfe00142fe825d03aa096c35286970b5a16ac18a82670c2e1f243c8830f0e6e15a4309863b2d36190c6188645890a1fd42448bd68c8733d46de8dcf19260f1c10e967c8c77001412d825d04ce1aa435286130c3219244d184490eca2dec46b802b266e0314119864319ea36c46498db51b72087432245ad8c4617f42ff82670c26186432986570c92013441c85ad011e154431d868d2f1a5bda346c00504b60c3418983190d521a9c30986192a060f741e881ed08da1a34367cdc71bde31dc15d8aa68d1b0014327d7a70c8750c45c489ef0fea0db4560463ba5c2485c1eb97068b5b0c6400286230bfa17fc28c86530c92097421c8d350aa2209c4048d3c8873097469582670c261864023860b035234c4676871d087216b45d783132b66000468b832b197916b669585690d4a1a5c2d58c83061e000410e9372887310e42d646238d4a194c34b86490b4616942a6854b12b60c622f5c7411491173606483a28b5b320c17c83791a2d10e621c8baf0b9a000439b82e12baa345a21cc439165a16b221cc4390b9b2ebcbe68d348b5b37fc00045558c860472291c83b000913d67a182e11ea513cea9481e089a3324c1798c86899b133417f82f9216d13367a382f31e3d06360c684c785f2126c3db82ff2185126e17f90bc831b00142aa87b90f6e0632238c2f31e41116e141800488670b443a0440f8c460bb41738f2886ab0a1c504411d8582253a061c11d0186034455e80050f361664585847105af2024a9e818b8f861edc21940c3823a001406888cf081e2c9c24d80c3157a0d54416818b16521cacbde859f0b3213242189385016a131c05c845b07ce07ac2a782d71615116eafb8a2518c9062e0688005157a5ef42cc8b0b0b3e010c0259421000a5e8c16b40c389360d54002811d01a22af420788cf164e2bc459480d1157a126c1aa882d000a22f408e840f119e2c9c3958005098e030c4d080b9116607da061c0d109a6123cafb8685144a18d422d818b0c9e42cc1f089fd1646030c5b3449b81a200141aa811d157a131c20788cf164e1344269849b13421abc26695f708b60f8457e44d1881e3372219c4333025133626389ae89370f9c57e443385ce430a1aac447000a03441aa440f881e10cc22383e68883116c22c92f08867022c0688abd009611042618ad9000a10cc08e4441881e110406894b68883034455e808b0096133c56c8005023a034455e843388821e6a207c08b01a20474002849b023a103c21944c78b421e6a24dcabd123206ac220c59f16c910ce41680050f362b7cb48863a881f022c0688abd000a0ea41408355899e2bf218fc00508821bfc1d142818752431c97b8fe6823b0c74068c00509a2061406897c7023a0606002840f086608a208ec005031e1e6c4e486df09a2131c0c280d108ca06040aa815d0286039c076859f09f21eac08e92df131a5e8c3b9865909721a3208ec005165e16b2068c18f030a131c26884cd000a09ac06894c7139e26549808b39093607849ec894d299a194433086fd0e0a05440a183550502334c40487690a460f9a068c18f0116061426884cd000a04743cd89c903c21ddc00c898d0f2e257c14a84f52a523f9c1f380d0823b06142688005063e) (ReplayFast.packedGroup 6 0xb243b5879483ab002403083d107ae0c8401e83dd075219541f480510c92075440b86550cae106c3a7925111a9075625e86130c3211541c188b90352075421a432186fa002401e827d000a01841e883dd07ae099c35486a7074a000423683210632371c6f78ddb097a11544148be71c4a1d941f68a2b189e29ca1d2c37d001200f4002806107a20f5c1878dc71bde376c25e8409074a3612204c6530c9256646b6855086ff194c32485510a9618ec03594011a3d0c861338439001201841eb83dd07a200f41be837f058e0c8432986492b321544aee8cc286ff19543248817058e0c84002945706fe151c20481931b69102623783270812322a237c6a70d520b1c23684159b625eb422a8f3715cd102635386a9058e11b425e83271ae635f46bf84550ae230121bfc409000a0dfc35386a9058e11b422a8415090a12f4bd68ae6882b2dd45f397ad07da0aec62d437f9b620dfc6b9437d801200f413e800500c20f441ee83d700a210e428c82670d521a9c32a865706260c1c18a800108da0df420a841b075e37bc6ed8caf1b0a11541f68beb16d6021c154854718ed105630986190ca619243a78a2b19720decacc854d02ca50ec0d443af904e384c3058cb686fb194c324854b0aa2058c01e8197800a0dea01ec649001201841eb83dd07a200f4398897480cb019465782fb1925019617c83051b8d01860cb873b00ca2704032837d087201846498595060a0004aa48dc680c301940cb80610c92194c2a6873b08720ebc1bc816519060c144a78d34875f192432980610a9a019421c83af06ed0fbe17782ed195d0ebe2da81651a6a0c146414065801200140cb83d90cae018490c837d07a60ea435486a700ca11bcaeb800108da36d467a8db118c255a422a8a8314ae1214213862d075d0196004819707b2195c030921906fa10e40328307061e36d467a8dbd1b8e324cab48575043a2912032c6a9001200140cb83d90cae018490c86490ca615341be83d30d4e00042368065062a188c0b293fc80cb36d467a8db1192655a422a821d147d01861be8009032e0f641e983a90d521a9c03092eb1b6a33d46de8db1007e01941878319000211b4649821988aa08743774065832e1cec4bd4061832e1cec4bd837d0012065c1ec83d3075210e428c800500c20004183846f1b6a33d46de8db11b8e324c10e80370aea280c5628aff11b610bc434970a80c31464004819706fa0f641e983a90872099c35486a70c1e098c163846d082a575cad98db519ea311c6de8db11b8e33340ba803f09aa115439080af2e3e228c4569271106a242c1c484e709ca019403083ef0fa2187c30e856b0c8e086437744158d4e1aa4163846d000a0ea428c82e50eb2325c64d8c4518fe328c6578455007e1bbc2428219180a10542b7856b1082057c4f6484180f6183ca8b884110b51bbe00286ee8eb31aa435382c708da00141d480ab0eb233fc7068de71baa087401b876d08aa0b245798abf114610bc42147598d521a9c163846d000a0ea401d860b116a34146f78ddb08aa1bbe5798abf085e109cb85862d87062192305c03b0aea2eac501437d8012065c1ec83d304ce1aa4353861906a60df4305800108da1bbcad98759156218b442b8547001200041a98ab1000a0f641e9843911be11546ea8ddb19a2375c6e9856f025a12f451048df801200041a98ab1000a1a9c35483d308da0f6421c88df097a379c6f4961f1bde15bc50c48df96ea0d6c50b485786a61d6455882672b66215c1958cde90af215c46ac32b19a1215e00286530caa195c324845510520cac5184829897a0af45ba475985c20c62377c6a70d5200240cb83d30c1611b4000837d010a0d4c1ec84390c26195432b8c97193631fc1728455097a16d46048af316ea062449e82bd1506106c655808f1729182e1be8009010a065c39d846f0c1632bc4bd830e8c17185c32986490c16152c42c87b51965182e2a387bf19550df60cb86490ca620242a84197832e1d641be860b0dde056c69e460b8eb20df40cb846f0002373c00482e1063238cc0028d09009a10e432b860b18f620a41e592191be60aec0eb84bd14b120a600082e1000a1aa4353861908da377c22a832b19d601c46c582a5140a0dbc5ba460b8eb20df40cb846f0002373c13395b30c151d660cb84390ca6192490a83130aa20554bde437d832e11bc1be87590ace2ada3acc319104e371a377c2670c32194c324854d0a96256c316437d832e11bc00082e106320df4413835e88df10e4968437d832e099c3098619000a0c64237862d06fa28ca31ac759145518b604686e288df001430986530c9215341be8a3302b6209c69a437d86da0dbc5c34197801210e428c82670ca61924414855106fa18d4a378769032e324c31694572a921bbc65941978ed20ea43098085005e33d46de929d043a236c46f8b0311aa21a442b8af921ae065c237800b2dc201f45634769996e02146e746358872184c1be8c3b0c92194c41485510e6218d47098cb70aea253c719463586fa184c3a086490ca620a42a6855108721da448e86450c692476398894e8ed3573c316c827195d0df63248653105215443988009087214643b4837d08720024324865310521544398854d123a18b44a78645000a18d618386348ed324743168cb7129e19143b4835e929f328418a82ed0001)))) (q (q (ReplayFast.packedGroup 6 0xcd4aa380870b82386c60685d5182100b603c8085007e5dec01e8009262200b201fd38f00020fbc35386a908da1a9434b861300124a342d5803d00e2035c01f8ca281af00143098009251a035c10c8cff1baa379c01b81d4843300142ba8aff08e62bd206bc61300124a34242821d19fe33dc22a832280e301c439d83a92d89021604286550d4a1a5c3098009251a01e42d586490d76035cbbd861300124a3435486a7060e000423683af09c6137c41d80ab000a3d1498e884f25165c7c22a88271bbd035ebbd861300124a3444740858d4a1a5c3098009251a01e42d5803d0d521a9c06b80710e764e9c4bd9327075200042368085194633fc6ea8de7006e08620eac4550ddd0216002803f0aea195432b841b03aa33e46e9821d010907560d68485043a2fcc67883ed19ed06b65628aff084e2bb201fc0050c26326c63f8c97007e115419184850ddd035e35286970c26002494680790b5600f435486a714d6035c183800108da06b46518c9b18fe325c53a845503ae24120d6c0790d4a1a5c3098009251a16ac06b80710fb61aa4353830708da000401e86550cae106c0d681d519fe31b40eb8de683ab0c1c0008005007a15d4305861303aa2b1457f8aed0106109c63341d5890a1afc0c48bf326f22e0a0d6c697000a29ac352861300124a342d581ad0aea29142428a90835b37546368d7d1bce11541548a5681af00f453586550cae106c35486a70d4a1a5c0d681d504ee0fb406b830518fe075c53a40d78c2600249468a3d14fa29ec06b8ca284ef0c1464d41d5860a325a0d6c305191501e60ea8313009a099c35486a70c32194c32b846d035a4e3c05b86fd005625ec0b9807883ab0c4c90a803d0caa19240ea8925102d099632a8649007a485440b41d583aa000490a803d0c260024946826514d609dc7068def1a0a376c7128c770a3e075c22a8a8484ef0bbc18942658626575c1f1894283ab0c4c0268267271e02dc49089330dfa25ec550403d807a0c4c4f183cb009a0a0c37e81ad0ace575c4c2861300124a340ea835f0e8227ea0eac03d0626013414186fd13c60f2c0d682d905de00020d6c6a90d4e4c14236403d807a184c30c880b2cc2184c004928d007a075435486a70c2e18640388645035a0e8c183828883ab24ec18a403d8c26002494686a90d4e0f5c1e583d900e20c5497f800108da00f438d84850c260bb423c8ca318fe18843a08c08807b1aa43098009251a1a9c163846d0c260bb46518c7f196e325c310803c80e31a5c354861300124a3435386a50b561914183800108da01c445488270e36377c042c45515e901c630988b51bb60d7c01ec45515f1002601e80092f9e0024038826507b20f2c02a873d08b6184c54482670d521a9c04285d30b260c34077800108da5eac0ea8ddb1c3611544f68135025a31dcad98ce283ab1f04536408584ca01c41ec83cb03aa184c0048a890ad21da4413808519ea371c6498db1006e505410e800101561154070819390da0eda042c07104ca0f640ea8769104e00243098a8904ce185c0428caf0b2250543e48001065a32cc3a481931955099649c800883ab002402a80710c2618641eb81ae80e3002432a864904ca150425f800904ca15043098a8904ce5f3c30b80710f920154a0a85d3007a24e4002873d0caa1924190875304ee000435486a708da07540428c9b0c8632aa190c009127200f430980710ba65f3c3548265282a000400286a70caa195c190846d0836105449e8085154e326a190c655001209942a089390c9209da132c00900e2184c54482672f9e185c3e485910ca619243b2855280e300f400497cf000a01543098a890d521a9c35286190d2e09942c980ef06425554038835903520974b758ced18a6345c68f813503ae0aec4ef435980e2002430983212aaa5f3c132830d151203bc01e8939000a1aa435386570c9229ac0ff977b07a2096c236864f0d9d01c6004861306425554be78265061a000454482670c3220e40778593007a24e400280550e7a1aa4353937510120d6453583d108da1b3cbd38071064e29ca038c61900e21d3c3bd8a2a86b31aa430986190cae06a412a83e306b201c43a7823f1d9a28aa1acc6a90d4e185c30c86530caa195c03c8233083a11ac1d3432180125f3c132830d0c262a24133861910721cf444d95b300d6481c3d5832084cb00243098a890d4a195434b86492fc2219c2d4853b0bfa12fc01e80092f9e001432b921904c900f600497cf000a184c54486a50d2e258c313803c8643194c32a863484cb097430980091512194c32485530b22345c69887bf1a6907566d88cf51926372c3b78948832702143e18ca680c301843df87c31c3501866df87bd1b8d00f6bf0837a8013002403083dd06fa064cbd3800900c20f5c1ee819303aa1e143548697007a0af415d82a304ca29cc3a7923b104e31ea01ec193007a001421c83210f122e0a190c00900c20f5c1ee8193097a07564138df2832700f40c98001061e002403083d70caa195c1e8832108365abc717837d007a064c000830f1b8e002403083d707a20c8432a865708360f74324881724820d620c9c6550cae002403083d707a20c8420d83e906fa00f413e83dd00a20ea421c8267058e0e140ea8def06320dfca2b8192870b373c6d88dc70f9e115418c8385192622bc05588a5074b) (q (ReplayFast.packedGroup 6 0x76e18288b683af2a249ba928c831b02442b380848123001404297cf031a02141e880050b6a02440d880d1000a1d0497f82d083631b2c4ac418d8b6a02140028091050e5f4c4ae897901a210cc5718004812324943ea83d32d4625e469d408581a200140428091157a0c9405ac77712bd024604287d501a2001404880b51016134c1f98dff0186128cb068381097102d606888810123001404880d10b6a0c7405b80f9009e5ef407b8085101206c2048c08501a20014048831d11562a7405b818d08c6118405a93d8836300140688207066a133c063882d0116091c0a98a8f0a9e14841c28ac31722296c59591b70cde075c90640b58efa02d20c6c0d10122179418e40b581a2161c4048370812302143ea80d1000a16842cf8599031a0f0459380c3119e091c21883a701224bc428087d2812303241e080c3048e034400284cf117a02d445988090496034400281b1023a02420c6c005031a126c10880c2831b021426480052dd2257a0bfcdff034102160ed85b501a2001404286130d960b54264818d0db2091c0bf8abd0b3e37b402589a1257e251c35793ce82ff0b540c684c903b616d404286cb000a126c12192bf0ca205fa0c6c08503b6030c0c68243800a126c2da86cb0c2603442cf858919121ac42318522831b030c00282dd010a076c2da86cb257e192c00280c30eee184c4cf417f930208fa042c17f105a076c06880050dfe090c16a84cf010a030c55e8247050210c4b2683e70b9a2b7a042c4cf000a076c4e485b50eee126c3bf898d010a163431783be810b16d40688005010a3224a9d932d244e16140c642d583b6001437f80d1063e134c1d080c30eee0b521d0c4a3094a0e8218fc1db000a03442618447063e531c061877f027e360c25c424383b600142da80d10b42090c09f42d589a6115c16a83a08487076c0bf84cf08f203442da85a1000a13cc55e417f905a076c2da80d1000a05fc2d086cb157a1ddc4c6953b07de112c37f84cd0742115c269847903d604745d0800d159505fe068800502fe2af412182dd88c6259a121c1db02fe034455e8777000a3224042899e82ff076c6ff85b50b32167c0bf80d1000a2c9c06188cf0a02380c52e92f082ff022c06880050d3a1ab40bf849b01862af412182dd087e1114639449b8d5e1a8c354869d08c22642105c0b727a5078e0f195f083b7001410581da83c70c040f141db81a20c740ed846108c60c9405b8005153a22ac23c804b137612ec0458ad90d9629da23ccfe707ce11be2be8ae483b703440ed445b88ce1d44b8c44398dae16da21bd1210536460221ac3272081107e570841e883b0a7c89b4415aa7223b43d88253203510267ac85710ae646d20d7d541056e06ba200cebf27723a021f7c44314490fb61f687bd0f6e43ca1f6d0e70f6243a2104c3ed04122d0a1f6d3fb155d0f7614f8ec286670ccc196832722790f2600192952e410eee1458ae8875f122c2438ada870b0474514408781a6021a136c0d30d8621fca3e84df0af1009e1368015004e2aaa1c0c77310410c6e18d92a306490dfe393872923a50df68e38827239101d603b80752fe257ca132c26704d60c720eac26503a90de62cc879a86b32bfc2e78b00866b28bc17d82f321cd0c8e24d8f4c864310f421b42d9855a4262144ce4305da3a7a13bc27721fa0a7c751427785720a84746426584ca448414f8ec884cb0ae4554425385720a8474c42359d320a8476d41d583aa436a0f0c2ad2015075684f82ad1d0506be15582c11cf506b685290ed055a3a220c2c12106ed035e77582e11dd102860508cf70786352a050c3b3076233ba043c7891a29021626882f905fe351a03cc77d0ee20c7201fc47709122bca01ec48115a500b6309802d0e82002401f803d02aa0f249e8403d807e00f40ac8379062500f601f831300f200f4129803f062601c401686132b5e08d42f54079924a099201fc071005a00f43098009251a1a9434b85ab187601e4417803f010a29ac2f586eb0f12574a042c697007e184c004928d007a00b403886a50b5630ec03c816301420cd4a99403f8c260024946802d00e21a9434b85ab187601e4b1f80510c260024946803d005a01c435286970b5630ec03c8999007d01e60438ca3195e15bc653407186ea0c52016c185005a01c44fd831480e300b418a8085002201340f08071005a0c543098009251a1aa4353800108da4cdc1768ca300f231fa042c02d07020c52038c02d164a0c5201fc6130c32094c0d4402d8c261864016803f00e200b401e861300124a343528697010a0f4c06b85ab0c8a06b44138cb70e36086470941ad800a184c004928d07a60e2c4138cb71be61c6c70985750359035e0388267009a0c4c1778001271e02dc06b897b1542050c5d740d7816e4e3c189804d04ce1bf420088c3154102160388085062625a437e82ef260a0002042c0710c260024946803d010a4cdc01640858d2e1a942d58645000a0eec569878917a101e63108cb680e300b43098009251a01c499b835e80e3184c30c803f80a20f440d7402d805a376c01e8def0c2600249468e0d0d4a1a5c03c85ab0caa195c01f8001271e106c6c283ed00e222d4b2f8aea80e30c1c32a86490d7500fe6ed803d1bde32bc3098009251a383435286970b561aa43538653058e0fbc22a846d000a0c8c25b8dfd1a6a) (ReplayFast.packedGroup 6 0x5e60bc964c87e700141f9426584ca167c23f43f384b206821f5c43d0dc236721e0c6310fe50ebe3409752871f09a4af986e11b0d0dee309800925190dde1bb901f078e3f321bbc3c507863f821a4c005160e1fd461542f5812e0602177c2a905764422171c54f03010b7e0028af7090a301a16bd37503010b4e2ac85cf0a121d842d8428f8ab60a0ea1c818085031b24bc2425d93a6033a12bc27b0649092e1728abd048f1cdc3ca422193362e6a009c013019d06361ae80ce830306040c641d383a60e2c21e845f25fa1ebc14741d3920649720c7c38f049900a632986a51a5a37dc0148dbe831b001460d4181890a2c3a09fc00504b9035621780ce81a300141bd83630f56465a067c005159612145c540c986c2483a061d05928ee3f4a05ac0050bba2c02048c005075d022e002882e810b0014254405da36646e42ba8f588053551c2e0400da45a0332002c4c903020214048818d08ca4bfc0428091000a06040c693251a260034be785aa801b021400297cf0b6a20b40c08091031a344c2328029001a022c068805d027e02d49bf91a92662261c25c82e30442032494180ce816b04fc416818101a216d4048856b00ba021400297cf031a344c232800d016a03240b0814f0186033c14b83f2819f171c9ab40c38186001448a8280819316d40c08085012206342328005138a0dc205ac0850052001439881d305050246250808581a2132409f800d016a0c940ad8005153a0c7404880b7030227fc006808b000a017404293251a260f7c25d85a32ad60b4cb2640b58122001406480b500ba02141f040c985ea0032061c24700190246264818108de04fc006808b000a017404293251a260b5c86383ab064a06ac318936712310036416805d030200340c7813f29d2035400284c9010a119499284690d4e1a8404884cd064a02d44e482d713060f84a9d80c30aaa15f455d40c3abb6112a048c181099203540428465001a063c00280b713760eac1ef80910b6a16644e4813f01aa001412b89c315be1fd40648ad515760a64bf6409181aa0214002818f027e06042648465016e26ec1ef83ab001a095c0678adf151e1fd451d8abb00fa27aa006c00506ee1a140c08e0301aa0014061824b064a1ddc26480850122359416b8797016a2634b2983e12a760bbc56f8a55001a2aea125c1811c06030c34280d5000a5ef405b88b313764e140fe8d41038e37fc26480052a4202141ef83ab05dd030e06180d581a2001406a8731050600a40e9c4471012161a06ac24b0942035400297cf25fe13240c6818107824c942d540d581aa12841258029088e00140e989d705c60fac4c385b5049600a42238005099220b40c68a8d06920b7a1f5c00504960354014844703a626f44eb41d38b6a035425080052f9e20b4a068a0b0ae50356250824b0052111c00297cf12f61bec39b873b128213240c6818107824c943eb85ab1986074c50683670f1603548b5918307d62dba0e9c78b03a51286ad7824a8503275c6d5424b800a13242ca89c101a200a40c0846507a2159c14096f304965f3ca71895912ae1d0425086210c0a53bca3d87b1231d16560c0818d08c9161e0268051031a0f8a2c2c567047915e6176914a8adf229c8ee87bf23c115ae06880050ade15aa16fc6090af1063601483d307a203440c680052f9e49d416f4029805211ba177cae5001a222216eca1325fe1dcc3ba887b0b5a1ac216ac2d505ba3ac216ac2ef05f63a72140c28105a916061c08eb08af316042b9c573060a1bd22b9d19505f23dba2b7c30505f2460a2b5cf4905f63d9216bc3ab05ae431a291cfb105de3e7a264c4c9027d1406217842714fd13ce340876525f1139e2ad968c804f009c1cc44e3800a03bc1bd43f591da0fd419844d38f663b02268d5552f32552a0b9c04d02e5133e28c8c6289870f2c0ee44bf92ae0c3225cc0d1064a1cc40028283101e202402888fc86f312144fa42d7924a0b5c05a8abc8123024409f84c926490c8e19182f305f23c8a16bc9250e6637fc4f2837905ae2c2a17ac0c3048f091c09f419786ee065a01fcc2f05ea00fa1bac0d106e9033e06788b2883b3b7c20e90f086670ccc52641af835e12e2200ca29080112e6aa084b919963a0225cc2b91bc112964199662805f02ac01792b32e41128e3868da6817f019c05f449b807228b2107c259041e09721c7c43d0c2a0e3c1f04479a5fa0932231c7030e221e541324461a96209e2180cff706023f8a21cc4390231112e3bb80b5131a4a6a169c02112ca0b4c48782130d610f563bb8796874f1eac1ea840e87470e9c1d182cb04f600aa222cb31060a0bbc79e4437886e436a21fc3910055074e1b281d288670a848864431ab0a5ea46e187b11b950fce1f789a9060a269a1f7c9ab13490f066898912877f0ae415f90c087431df495c438585f2392a1c0c2fb060a390218fc2ef22890a0617d82ef1fdd092e140824a85bb0b8475242d59fe20b847fb42d1a2aa18847f84229891608a2125c24b23450a0617d82e122c5092e177914c81af035c1768f9e82ff45141768f4c827f092c09f80d1000a0a040bf4287835618cc4314281849604fc00280b715921bf44e0424b81a2001411e813f0ace264a09fc0d1000a04fc121c24305f20bb481a4243af7e3c1a09fc00501a2076c97f813e83b7076c82a82f91e25))) (q (ReplayFast.packedGroup 6 0x17b420b867d0c360d8c24282510fb61d1c0e182450c7658a4b84864f0d7e181422480f9154a254c90f80bf1196097c4958c590fea1f1a3a3c4850b3109462428599082e19f435c8379048a58a424286bf0c0a297c552818304a223ba35cc4170d7209243018241291a121432787ab081212145f0862c8d73105c120948d030212143278409090a1ae449588cb285618b235cc5d50025105e20b8349890a0d22006d2390019176e43780ce882f19543c185db0ad2127c10284850942133435c9397171e1d1c9a5841706f20604b2d85988bb71214250862d0bb64dba3fdc5fd03011fd63c289b08fa70d8c3d191f08f07121431747698ed239140938e528ed304ac0988eee8e273edc7b081231d8d09c6138816b82d60de20bfc17f05f20b8479e45a392b60024000818105c21aa43538dbd1b7e146c537454f9cd225ac0988f068a47153c18f812b0a45153e17d81351af51476352837b0b45129602a86cd0949081e3669281040d11c62a7818108e214743e98eac8a3b146c2908eaa88e3153c28e818087cb0f942388f4a8a3b464c757851d23151aee3fc86810d75189e585953d0a362ddc85d45d98b22598a222c445242a2cca2c0c58121420aa440890ce8b030ad414f8811223115f62e185bf029a525223ac4750c4d0e1630e85d90af908062ee85e70402121431343818b020e041c246838a9e1da218fc31f1af512ee258838b095d107e3fc867d0daa08cc116823108d60c8420f40d18bba034225cc8cb1256004a223c845086f1d84067440183865db407c972d008a20c21f9c5f703010e6e127837880371fec023801b00420e6c06f92611c3a580438986af2761038e33880e30c490f9617c82ff21750efe3418180846b08d40d64301957a0f2c23642f3886e294ca8e4207849a119c22342018bce177458841e3a27e3e9c1a2917a831f1d3c1348abd064a1ddc395818e8343033c08ec401023a2d8c5208e8681eb170c74785610c2a03d20a2caad090a12e207cc449040103de21e88c080970c9418e804b151e02dc3fa88b280970c94025831d016e013c07c8593028a202407b4145863a0c94450837081ef0c94025831d016e013c07c8593066a2a7425682290b3a162c9f283e1019e204410387bd077d012e045804b06ca033a025c3f301ee33840f1807b05e62a74192814500960c040d086210bd5012e33e84ad0096593456c952702ee10f440894e10895068607b807b04520c941f283e70716033c0d0899b0106056c14b97a303010fce07b8ce103c60bcc18e8325016e0de44dd878307ce0c0422486210bd601f40674145849e068207bc07b05e61ffc404822928ca153c07b85fd011503de18e8325016e5ef425d80f901ee051430189b51b4e0fca3ffc1810a3e202410347f582a60682179d53505f654d417990e28faf122c26446418c8206023e9d1890a3e464a3e8d2a9090a193a2a8c55103011a8635084990b9e16de2db848516351e0e1b3837886ab1a7c25683548edf2d7408f46f787b21e0a2c2c3250e661d62092c16d024a0de2260c325247a2af20b3c1671faa0de21a1c5851325098e32886e12e2107260e488f6847318742ea83590bb206049ba857c815f0f14260403586ea0c4c1838f3f0dee08e477980351c92011c14286fb24761dba01ac30706263cfc11c8ef3015e1bdc49c8f6909aa098c18a8f7300b600d41a18f5708aa5c7c451883502ea3bf4bbd87d086870c4c11c83431de51dbe19e8f2e84731bdc49c8313032e05440a48f6d0a9e392411c81808def0c4c0cb86f71de6053478846f786261dbc79783a9060e3cfc13183151ee602bc3e98f5708aa5c7c45188ad104e3ddcbbd8efd02ea242c1c483e90dee35b41488e4900b200c441a47d386260d0e3b78f2f060e3cfc1a188dd0ea60d147ba476f860e0c4c3b743439ec60d0c1a08f752aee3bca3e8c8271eed1ebe1a28ef28edf3cfc19e8ef306761dba3bfc2a9019d1dbe7b195471e211da628f81808eb30c94aef8abc8e8325140c0473b862a169a390c6190ffd1bd6285818086f30de437a471b8cf60602388c5c90bbe0a0a30fc121032e4ce22d6c61f00fe16b22e6c5cd090a2aca381c047247632a437d84ad05091bfe52284850b59102658e84850c090176204805c841f0914b134005800a083a038c00500e108260028208877700141dd43a7800a0e9a20bc005082d0d6600283588deb001451346ef800a2782367c005255d1b0e0028ada8d7f00145514689800a1a22351c00514211a860028a228cdf001450d4499800a126232bc00514d119560028b4e8c9f0014a69464b800a27e2248c00509211926002896e807f001401f4647800a2362322c0052831190e00293b48c770014b604635800a55f2256c0050959096e002825a8c6300144e34259800a0962226c0050899095600282548c5f00145fb462d800a3082313c0051839188e0028bf28c3f0014510461d800a2c02307c00517a518160028c248bcb001454945cd800a2d2a2dbc005184516d60028c288b5b001454845ab800a29e22ccc005152d16560028bc88b0f0014602457d800a2c122bac005160d15ae00289768aab00144b944cd800a2732257c005095d13260028aae8973001459f44b1800a12c2254c00517b112860028c2a88df0014605444b921a033a223c39315010786a9c82b903c1) (q (ReplayFast.packedGroup 6 0x3d60698b9881370d24a46837900ae038c06881810bda129c0e7843d0ff2547c33e80a30be6305c3759447046e044c21c86191062021c3ed848b04f60f9c0c1826d2195021e242808708fa161a014c349291a0de402b80e301a206042f68363039e10f43fc951f0cfa028c05686d9013608fc07a848f05fa00a47a081012b7a170a080c6ab0ac211e204dc34901365e1207ac1810bda073c21e87f92a3e1b6411f848f00523d04ade843d0b8603d42b08615044e1bbc9d1409b869252341bc805701c603440c085ed06c6129c21e87f9014602b40e784850466106423e866f182e01fc2f080fb0136161a068c1cf0ff2129c33e850b0bee4e04b8c86970d4a5e14a1c920113ee55dc20f40ad839e19fc122838d1caa08dc0cf96b31061028e1a480e30db2015c35480a30cfe091421d8e552876067c3fc96b30802488441240a3869202b40c0820d04225234051818301a205e40d4805302020de460b90cb01a61e2456b41018d5a1a74bc940d1869202b434e80e300ae073c33995ad034a21ac2f99629045e08b449f85172e61028e1a480a3015b1ab434e92492945028e1a4948d06f20d8c10886af0d52038c02b81cf090a0604114866f0c9211f433e87f9087a4bf4a528f4109f6305c12685e10b0e1e440c8406386b6033a004c009011501460c0860306f1002602880090b9e018c30181810f4612e4a154063890a1afc24287a30b5e1eac00485cf08fa11bc71080570ff219f436a843d11fe015c242859908de276c253865480a30de42e880098b5e121432787ab0146002409085dd0206046cb0c4009812e16bc242864f0f560de430095610d921b5402b97850cfa02b4071843d301a22ec24580ef00c6002402880cf06ba03440af831509e6497c97e884c81a33d4c10e8ff880c7033c1ae80ef00ae018c068815f0c2e13cc42640e3890a1afa068c057019e018c0af84f300ea030608080c11d160aa486a40c1853a0f7203ac0750529018e06780ef08fe430c7a9917b00c6087415b829d1ff24674887818f035501463fc826700a2018ca9481ab281e0faa056c0970d920de430097850b5e121432787ab0cfa028c02b81810baa122c0778f71043a400c05680c113aa477c631882723c5030671086d5062a4bfc8cb915b064e0ca48978cbb238502b60c085d506f2180424580ef1ee20874801821b1c3e1b14ab086d50da243a401c80d118c603048f18819015e225442a80dd2dba02b4b0893ac81a317541bc860101de142436494590b4a1e142ab84370b6103061bc80ef1ee243a401c8e2118c6014c8f18827015e477c44a883310aa5b1c06e80f7014a085a05fc5d523b5028e04b80a304820de2051c485012e028c2238180814716bc32786c90bfa5c040688378812f1214316405780ae028c20b8783090a02fc32a8205012e0604060837906c617b446680ff01c64dbc92188fb110e16d431680c7043e087447986690d92276431294530c0903060608417049e1e0c05184b1017e121409d96270bf6193c3d5907c82771e0c0518417017e12c433e80cf0516030412786d50d2e198a04bc0c10f06028c20b80bf096219f402b86d502760de49a88ad1049e025c34b81d7019e57cc0ea828b102251e209dc783082e028c2588655017e1214466936f0c5a221c36485fd11e6217c49885b30c0a481c0678daf0516187a060c0a30caa1e0c0518057090a166405f84850bb616d202bc0a30f06121402b81810276166407188730182033a09dc417090a2d3424484a880af015ca6e86332e1a105c27585fd0d8e028c242847d301a12c4244813b0b29015e24286bf082e1b1c3c180a30912121425880bf031209449a886730c261b5402b94a5033a0df40a0814d2cf6118c48383370e1e0f4437b864f0f563f621bec417090a028c36394a50fde1e0c24484b1017e062412893510dd64fe433986130daa0df43d5850b019e57cc3bd978106ba0a2ca50437d890a105c05184b10f0602fc22d92050c9e0df43ca877722a20cf4345912488b73ef44138fb92ab648143278fba84a309545a6863a8313528c91a864f0f56046c3258fba81c722149b78654817f127c32a40a38d720de41b184170f061b1405f81b9014609440c085ed0bae01fc24285b5081206242f0945501c618b443a84dd0d9217cc2ad885f271a1692128c0a30d720de405f8363082e1e0c242867b04a216d431687470f12446c2f384090bee142c2929617125e502ca41425181461ae41bc80bf082e1e0c12884890cf617f431d93750d92121410884cd0b6a1494478885d125e16cc20492070ab659d41188233022653bc38a845b08d6249c43e84ef026d1496335887326d6033a051c0bf0d72105c3c18251042214943fa84eb01460e643d247f58ce61b1c36a8e290e8f0de41b184850c5a1e242f381972b5114962448379037212140c085ed0a4a18ec3f794a519c2060c26e930d10e24fbc316463b890a12a2292c3790302121425485d70ce217b403f81b9294a028c0c184dd261a482c43a885d11ca368c29280fd27ba1022128c47d01f3121423740bf8d720de420b80f9082e02fc2428747048a4dd435f8be30b6902fe20b8485017e06041289375048a1662128c4170d720de407cc0f90e8d02fe24280bf0b32105c35c837901f3091431d8485099a1afc31684012236181205fc6b906f2) (ReplayFast.packedGroup 6 0x3f4c1c1884f2dc105b615896cf02da159c19c82bd05763c4473982f900d60c3c8208cb5065a424219cd6cf02da159c78482f9061e2a6481c42b18562299483782a7204d0ac68298899209508961ad96cf008e01ac04c809d077e345c6b681c70e0506260b6905320960b0473482ab204601ac65a89b882db062415e82a7044a409c035816d196a0dc4839814b06723e220b6d6cf03120af41128047054e409c0358d1f1a42026404e83bf02da062415e82a7204e48ec1124189ad9e41bc15d82a31ce640b40358295008e1d4c1b890910312052c7c741898ea60dc40358d311a66026404e818902db22440e38d6c818b09a418c816700d6330c0238a3515021b3435580c50056553404c809f02da075caee400185620cbc121891b01a6534420388eb05760afc22a90410002201c81c440781a6331cb348c4f080e1ee4822440788aa034a197cbb50567119406942b183ea40dc82482b106563e1a158d577065a41920fac1f5065e5b4a0fac0d320920ac4159906103ea033c82e82bd2796416a159cc810563033c8248e6b02ce0ac49f8901083eb123c5da844f0452114406781f506160c1c831901105660ae473542b399721ec483241f5819e114482482bd20b6113c24484512092347468d848f176a113c2038405019e361c15f82b31cd64044035887703ea011cad796d3013e02640c4816c891300244234485a0f24054159904c88f31bd40e8821e88df06ec208446981121bd41c380990b821a94910445b8e361fec37644478ab60dfa21cc04904590fae38d83ea88330d3c20c443180a231c220dc3b922e910660778170851b0e6c1a7828c820f041c0154417827619920dfc42f092606fc145863f0745104e37a822a8823046c115440b8dea17121f5c0510dd90f7608983c98dea06021d1c429037201f41b481de871b060466a821e86ff1bd42e0437d827600aa090c1212f750276090809c86f30484303435582424f1a04cc12101310d460908608822f048408b411982420462044c1210111096e090825a832f04840cb413f824204fa12ac12104a905c60b8837882d305a41bc416d82da0de20b7c16f06f1075e0eb837883a307441bc409381260de2046c08d06f10bd617a837881df03bc1bc40ed81da0de21a7c60106f10d262fa8378868717ec1bc414f829e0de20adc15b06f105960b2837882b305641bc414182820de20a8c15106f105760ae83788287050c1bc414d829a0de20afc15f06f1052e0a5837882c305841bc416382c60de20aac15506f1055e0ab8378849309241bc410b82160de2086c10d06f1043e0878378820f041c1bc40e581ca0de2075c0eb06f1039e073837882a7054c1bc410982120de20a3c14706f105260a48378866f1b04a0243298b023f5a178c26b0745078603d81e0805f0bc4017432185e20f2217ec3a9153d0b7e40f856484db1a541aa42438686090a128c6970a39093e38f837e84831cc4b00409d8a32027211bc51909f908be28c8502845b146427f41818aa60602115c54b0301087e2a68180843714e40c042178a760602106c4eb03010816277818083af17fc0c041d18bf20602049c0930301073e2988180839714b40c041bd89da06020ddc765030106ae29a8180835315240c0419f8ece06020cec541030106462a38180831f14dc0c041898a8a06020c1c53f030102360468180811f023c0c04095812a06020bcc675030104ee2878180823714340c041138d020602088c3990499040e311848515d903e62d58485147903de2f28485148d03d6bdc862c81c728742cc40df943e18ba069d48908dd0346318848512f902b626b84cc814755ec9134097837a06ea043c6d50be65a543c6405787222ae2014c1cb2cd90026045847d0052195402b808701c6002407c843d00ae0e2c2fd80971a264dfc99892972d5e16fa04bc0a300ae0e2c01480970bf61b14242848f0dd202b43fc841b036619840e89445190a13342cc888301be484c37387990b6a19ac6c6848b04f502b605180570bf61044068841304d20e2c36a87ed0dce02b413986a91b3903462888f410ea651ca056c5fb0716104c3f6841104d2117cb5792fd015a034428894731e81034622f92fd0bf61b54385801702021ddc589857d086102b61c588090e9e03dc1f180170d764c42051c057071600a404b82050bf61b5463882812f0a22ec34b86990d361a74b09867d0ff24bf4234846d0fda028c20888910916005a051c6990f3a042407e87f90fda106c06f81b30cc2072c2df879f0efa0e844a680a311ae1b8c13d83530b09028e34b848f081612bc115834f1571026e6f284bb1b39025e2fd86d5038e19fc21d824f289e589c34b8ca9064212eca35408781c6021c0148654810f00241bc802900ae1214043843b01f20e2c04b848f119a18b46c7946a812f0e2c94b933126fe344cb5696af0b8d021e004802904aa0de407f8087012e034c1bc80cf032e0d6c7c283511e0d021e36485f32f09002600484088053002402b80e3005211f425382de8053015c01483490146038c04381cf2b5a17cc2ad89230ef2170c3fc843d0fde0444089951f0e11021e36380d110d500a602b834901c6028c056948d06f2073c36c84850cfa1fe4253836301a206042f6809b00521a5c3648665182e141c33480870fb638b4373875b046e03f407a85ad26b1))))) (q (q (q (ReplayFast.packedGroup 6 0x5be920877f205500be7388031062a42241898f0f024a40fc09790810b4e04a430582411fb6033c10e80810432113c017412f8062049481f831521121db41898f0f00aa1cf449c960107963f6c4a4905e8253421c738868321010496092812914c604bc185803082db0024246412f8252405c092812f1ce23c3c07e8f8d019e048e14f82b9205649048434033806640aa07ec0fd024605a2097c129024a0c948448f0f202e00e4531819702923e34097889510aa1e24b6e412f8252405c39181251e1e00e4531827912120ea41d883b91fb6417c8368045032904a60948307006104a6092861125fe4222092c031024a0c24ab28173166904967c680311bfe0c2498d8b3521164e3c1a5902a806f00243614031819e00a601b812f0486049403d8189025200c401482a5205604d40b880eb0ace5b7c0b6902e805300c40148125031204a403d81dd0ace05bc6374031805204940c48129025e090c0c6803111c205be82a83d9044900c60c6816f01a604940148189025209047e98031006e408c02f8261025e40d41218567102a3c1c055821d02ee412455c83b302ea1b0c13d83d920b24b3c1db85d91162413c26a883c82ef00a40928189025209047e983cb101a1b0c1e3905882df04bc81a8129024a0624227839f29a105b641390328253049401b8129054a0aec8134129824a00dc81182a920950496097802902da0644092831d05ca1cc409481571b7605bc1b680691a2e234a094c129005220240bb41298252049401b902f20aa0a8c8384177825200dc11287c120560a8c8364125824a159c0948177006e07048134191806e00a44088d88824b00a4395816d025e2af4b7c8047095a0d7468b81fb024a0224343809d0d0a01a4a4f4125825e40d401b90231a2e00a455e96f9095a0ea4023847f0e5606a40d5819d0322413c092806701320cfc82b87490ee21854126871713d21f343328a8703ca3f4a0fdc35d1e0e04bc55e80290e5605b4110819103f64142110c12f206a00dc81180290d0e1d2478e41fb825e40d405580292df2090c0ce904f0ae200ec06e8851109e49c494584e50de21c94164905907a653420b6c12f006e399c73483271cc904be01b802902da088425f8167025e39a471d82f9061e39d40fa93bf0f6a39da0face3b1cd205c40998e70825f05b40148037044212fc0b381f520463c0c17c812f061e05c481793bf0f6a40c20fac2a9054a04a482541dd8a9e05c20c4c189053e0a948074189806e5f74811416d82da00a40c48811038305dc9a29012833302dc646418982da05dc01b8129204d05de01b817720460abc805417785460a74807416d806e04a40b7816d1a1e345c1518d1e82df203c014416d80525be42568047006e05bc0bb816d1caa0f44a35416d8052011cb7c81290e6212b40b7817702da256c34387070e96527c91081e505e206620bbc029013e200c910416f80525be425684bf008e1cc40c8812504be06240bb816e831300a4b7c8129008e12fc0c8812504be06240be819990120f8a0c4c0292df212b4398816f91a600a20b6c199038207ea094c811005103164fb85be8187488404f403780523204014874f24a200a40b3803701c204a46378731138201343a7868706da044c0e880e5095a09a440880c310060312094c02901c2345c68c93f481c300a43a7835d201e038482582b5247639a2070c35d1a2e3464014874f2b320a5440a8424818b098c29940c398a60aec68f4037825205ba014c0370002030cbef80290002183401b80c32fbe05b49e58001006e030cbef8189065d030e153829b203101ae0bd81ef079a0fc2014c0010c1a05b403581892796121406180292aee02f46d792511a2649543ab8c99022a052c2df40c3831200042428029299a0e0a014c0d308a207d2000c16d03ba030c01485670e6e0004121898712f6059a000c30f065e100c85180c5000100a607080c303ba05b415e8029061a4f2c1974029857a05b407080c303ba00dc172806b008e099c6b68403005200ac16582cf01a607d465a8451118d00a6035804724c2099c15f86cd247600a437d9600857f100c17280d303ea114483f882720f50af6061803702da0af419c8166857b0134b6f84f1057e423c158c827212503861b28036818705b401b81dd057a030c93080e105610af606192610562011c2b387372bc258044bd83a90eaa0c3c15e82a708690af68128f0320421f3c0ba80ab043a11541c488b110f2215445f96e106d212320eec03702da0f2c26180c324c2011c15895e103b90ac681982a7212507760b683cb006e0774070c0e1104e423a0cac17b2a1503861538827205d030e06182bf0a51030e81682a51ce500de0b69053057a165c81182a1201e498482c804707d2090c81a82b10ace1cdcaf08f072c020ea41e580ab1fa64124a688175006e08741db88b110aa20fc07081950ad2186c5c680c285630a84807926105610e7e1e580d3073e114c1fd904c87d3498482c92ff104e415215ec16d0312412415e8403080a413422880d323f60e0e0048656867355dc4dc42bd82da35b41488daf0c1a059c00785672dbe0ac682a8225904e41620c4c16d07fa130c6b6860c82db5b3c158816d20a6412c1608e69008e089403581890ace1cdcaf08f0712f60ea41878d6d206a02ac02383e914a228e4bbd904929a2) (q (ReplayFast.packedGroup 6 0x8e60048238868f00241c240b5801202d21a0c00909350ce600483ba86430024190432f80120d62193c0090d9d0be600486a285ef0024b3e42f180121a32174c00908450b3e00488488593002433642c180124bea15fc0091ab90af600492da8577002496a40db8012036a15ac00925c90abe00484908557002449442a780121b4a06cc00901b1000e0048002854b002457742a380122c6214dc00914950a1e0048b1e850b00242ba427580122c82134c0090ad5098e004855484c3002426442578e6a1e5a10ed16708a245fa079c40f01e61edc6a241ed901206ba062c7810189079e0378114839b1c8401541a78e3619cc1174021801209842d3825712721b0c067821d0042069c0f387610236044c0c0819702be0dda0d3c021043a1fdc06782610b4e24e412b87070df60e64b6287f30c521b2c27b820d0b521a7c2af838f034e488404e80c30056057c4059284834f202c0d7402184c2169c38386fb0782002413085a700a65bd437d83af004208743fb80cf0d8624e438288d7039a098c0f681a702f6353433288910ea20fd20f6c6fb0e0a235c0f680fc84c707bc14341cd87321b840e6421d80121b0c13085a712721bec1cc81bb043a008402984cf075e08bcb7a86cb0b521a7ca4f86e10d2207360e6844c843b00243a687f70d8609842d389390e0e1bec13485a90d3e157c13187f3101a13dc48f821d075509a638386fb0d961fcc131c8111fcd098604880090df603bc07882850d86033c1b684e304c21d243a989d304c6202c4534263904e0f14860426180121b0c1b881bb0e9a12042f693af2cf2187212fc113045500862d380210abe0bdc98142578b4e24e419242438bda090609f80108143002436196f5014108f63e887ab193908961df8679045d088609f8030843b0e640be86e12ab9079e7f49007078643c20e6c1c703ce073204acdbf1b8e1ecc6e54023812a008a0f4c66103d2060210cc0eb04ad081ead2870a84031eac1b841fb8e3611e20fac2490dda1a6408785c10cc237c20f1c0990301023e0cb80288047023c015401580460054646847e83bb1bb400885ed0e35066e0e2841682671bec395873724760972096c1ed027d049e0cb812682573b843de8edc824f0d8c06b812d0256049c75987b31d6237fc1a28e9c825b0d8c06b812d1f66333c66687b31f6237fc3958f9f067e4e4c99e412d81ae04b43dd87b30f6e3ebc0cd8fc4825b035c7e387c30f7a3ecc0cd8fc8824f035c2e485ed0816179c09681270266065c82b8371233a37fc0ee918f0ace430c0c5827505420adc8878da103c50796103822883bb167c1004133832e17b42f3812d03ba010c09980b715f606748c7830d218609d4640910f053a20448bd41339b9637348a5831d27ea04ca0eecdff0336452c6408133867a443a093c12d01ae17243d987b70266049a0cdc185062d04ce6ff819702660d148a341339bfe32046db4127832e0dc464083ee81af035c096812702661ecc3db819b032e3d420cdc1971e9e324c64a872b2726269a099c127025a065c7a940d781ae3bd409981971f65035e3dd87b301ae065c7d840d78f6e1eec2e485ed03ba066c2f381971f5e3334667872b27263e6c0f283d501ad07960ce8fab03ca3e5497f833f1f3d079613a829d10220d1a0eec5c9032e28520cdc1dd032e066a0eec9dd032e393a0edc7690e25070608d8180832b120c243860e8323013457d4177889e274208bcb5d022d04d600881f503ba04d40b84175847a22840ed4129a03a42441509030824b1944330822a82471d24343402f8e6a08aa008c02f002241b2017c123019e04940179017207e0adc14e9087205632e492081292115004609180cf00220494017903f1022204c843941b0ec232e4237908b24a204a61a28f8c8247033c01790170022049481f8e7102520a7c09182b520563e3483683412b1641da0b9d785011503f6140808a806704940b9903e802300bc09280330022037618e859f157900460179017006603f42cf8f0f0072049481f80ab0ad2004459d819701ba214492980af1012423207ec125005e2cec27180cc806700443978125005e2cec80b8d2d1a5e552c73880fd063a0334844804f26824e4c0cb803281fb0044aa58e71024a00bc59d903f00620c5c78780fd1f1a4904815833f21161d244c44011806200bc80b90870e3e049459d903f086e05dc0668f0f0e6a02ac01c819102ea09e444a8855032a4af42a18b8d001e00447ed8e712dc203f47c683dd02310656092802f019a3c3c8438c71024a40fc0178b3b0156405c38f803904f2223494583a5089e225c464955b007e14bc845847d08e63b643a183452b2219bc1a68762832305dc0178125019a421c21b859b032105de843843702ee16740c8c45b0115062609d9221030105de092802f16760c5c84490870f62422ca77804f257a31c40454175805e405c1e283c3211a48747ed412f80120ba2017c125207e00c4017845d05da4bac78792150252167cae7402f8062049481f8d2f06260c547879089005e04bc84387312df205bc840860b0d0e1d243a7908b02e70cfc815416f875a1342097c031019e0c5484483131e1e049481f812f21021d84305412f806200bc0678315211204bc83682ab205632e43d8908a805f00c41898f0f1ce203f47c6802f20da05bc84382c1019d) (ReplayFast.packedGroup 6 0x21ead58315286e209c8de86eb20e901ce12c802880df149c31e852a80db466c413919e80030004069806988e60a12002c6c901150006036806904ce0154aa6837b095a0004083802b0e7a08940028073010e0b3409b806f0e2e066a09bc26700aa00ac39e8225095a0dec03d4073819e0db4aa6807304ce01540158593026e07ac01184d1021504de39e8055044a12b41bd806f033604ec4018180810f033c034826700aa55341bd84ad0002041c015873d044a001417287910b2204dc0438270826f0db4256802302de042e2f687612325041e10a80e9059620cc17240738e7a01541128267005607140838023045e01cc658410783f258040ff407b8e2e4882034c06d00d2001400084ad00aa1cf41bd8267019e01bc03d80810d920b5c0d3934304aa084499686b10aba162c1388119010f1c5c5ae4081827e00a203dc7fb044101be067836d00aa1cf411785ed010209fc2c88eb10fde5ac2036c197000901a60028197000a022410b80550132019c22380cf06da1f443d58127232d001603780ef000212b402a873d06f6099c06780050b22075c2c7858306920d3c036822f0d620844366806904b2059c1a987ef09e2020c14d82ab0d6e1f9a039d6df2c024b4a034c0550e7a08940e2863703460f640fe400581de0014034816a800b03bc00084ad00aa1cf41338315060e01a49cc846d00f605a41c580730d921b2c117813b000a015439e837b010d01ce9cc846d07160e4c133805500f612b439e837b0fd214540398087844a548a039d39902d20014124863480df01a40778001095a015439e837b04ce01cc112808700de1b349cc8b5d0f221c5a037c00100d2021c083814d2a9a015407784ad06f620cc172806f026d041e0778171062a0c1c9cc846d07960f440fb4087aa9a1cf402a822504ce075c2c7814f045e199c0d181f880e7033c0398151029e00a2039c06901de000425680550e7a0dec13380870d3a084410986cd2732199c03983150f2205c412c81a70e2e1992043c069000212b402a837b04ce20cc037808708d62a041c881070975021e0778307059604dc0b88927000a08cca16406f895a015439e837b04ce042c037810d0c6a0c1c16682010a7a1c2a03dca812d0a10fa036c16102c600c2034c0cf00d205840b1802880d3021c25680550e7a099c03d86cd00d201b40f1407b81de12b40b7826706f6015400080870d9606cc419807b0401078e077826727321e4450741b386924cb42ad924f0d99021e0778001095a015439e837b04ce08bcaaa81d7011a1b34252807b04021eb4045407b81de099c0af8149060e18d4b4284a2800312b402a873d06f6099c34d86af08ce0004106811b010e03bc0eb925f25fe022c16b871b051a033c32d81bb0cca06040c481b300f6051cb42802b0dc20e44232848f031a0a140f1842f084e03e20f1c0e303be19ac1434087810e1cf413384670002046c357869b095a01541bd808b05ae1c6c32d81bb031219940f481e2834317bc2ee85b6810f00043fd808a80030004357873d00aa08bc0678267103a068436e979929e258040458087047e03640408083069e03dc15585d5237508fe133881d0e7a0154117800103421b7435797992c02119c3f7808b010e1d3c067823f010217b49d185910dd613c211fc0cf01de0d3c92f8315031a1f4475982a9221d068635782670d36022c33e97990cb61fbcb00881680031cf402a822f00020f4c1e8862b01150006357873d00aa08bc067837b04ce119c3b084ad00024c9c165845f031a06840348067047e14f41c1918080031cf402a822f000253c4044400181de00040b1859105c9000607786af0e7a099c233881f24be0c5407784ad02de1cf402a822f019e099c00080ef095a051cb4281a10a2a01a450741a1813e00ac25995448223214442792532516508c13c40d98222065c06c4111819e3aa41ad80d981b23a7c08882e7058e3b0418781a10512390c06c8e9f02220b1c760830f1d020b9c75483651d861eec75e88091d8a1c9c1e2834b1ca2053c73642c785ce0b1c75442e785ce3af40b28e6c85cf036474f811106163b043d987bd1d860e8475f42c78f6a1efc76183651d7d0a2606c8e9f02220c2418681a106223b0441388091d89044606c8e9f02223aa454a82fb051104461638e430222036474f815d26363af476187b31d820b863bb898c858f036474f82ff060a3a04144d2ff1d81044675f80d91d3e0a2498d81111d850a2675482fb1bfe3b02088c15d0f6e3af206cc2c701b2280414482e105ce3aa4740815d242a1d1475e8ebf0f6e3b0a06cc32d01b20d9475480cf13ae55dc1958e5081b3044475f880901b23b044138ec48223036476087bd1d7a0cb4067876103a21eaa06cc32d0ee20c5c18a8e431d0202ac01c80d910a2494c0578ec50e66202475f93a92c6a06bc3a98110865b3b0c1ae8ebd065a1ecc3db8ec11d7e0c541b4432d865a3b0a1aecec306ba0cb61968ea886bb0b1c0a8835c86d33a0417382c718d2319c1bb8369019a1cac9c9833f1d210dde3dd8ea886d30c5c26941119d020ea41e283f902221f54762436586d20d941bb815b1cd90dde1b18ea886d33aa475e87c106063b021b2c30307420b921aece511d3e0d147614359a32a20244139198869b0abc8c287d10dea4ebc07a4009801256421a5c0091bf5))) (q (ReplayFast.packedGroup 6 0x6620a8c7930f221f247958207101608f401b40478116039c0a885a725fe2fd40ff84af096211b4206839701ce1b242d2855f02a22fd413c8c792f0a07fc36a800508fe1ba400d821d008e00aa002c0e70b4e00340868abd02a2001416e41ff84920a020bec80904ed054634e865d0f4104363bb92ff131a095c11040738baa0be2032c2e514ce07e200dc0e7083205ac374876e801b039c032800d08fe07e43c98073051e006c00080dd040a166c2c4808b0daa0b5c12481510fa20e0c08684af010a12c422b861903a602820a8c08b05ae0924032800d0036000406e8073051e1f441c18151021b06348c240859a6e4a8a00dc08b0036039c13c8073051e019400681f90f261e4423f85690daa1b2416b871b0b4a092438b855f043a047c0b580930356063401586650dc205f42588d130699006e073827917ea01cc032800d03f21e4c3c8847f04260b8c046818d043648ec12681130456197c32c808b0d920b5c2d282490abe00ac04280d3007e006c1ca81fe810b0e743ec808725fe202c12e401b88fe021400d831a80e7019407380730d921c6c08682790b4a1ab42ad80a302ea1042086c7ab01ce019400681f90b12081400080730e360b5c364957b0f261e4423f84470dea04340a389d103021b343a4870080e70194073800d03f21eac22386f5021e01cc1df82f506060602039c073019d07661fd844c801b00340af82d701150036006828f0fa2022c146800d01ce01940ec827380021cea0ecc71b019e09640ec8811037620240608295001e09da12cc181038223b411cc13b05290896239848101a600dc166820684470b3406941d98d9605e41069278801b022c03280e705ae1c6c0a6844702ea0b8c0e08001001905d60ec87a90e92216491c82250b4d01961ba80e706ae01940ba8223051e120c3278f53233a0bb426392ff2295088e0738175139248e43a28771088e2af408493d882eb039c2d380efaf9e0c92032c3570f1603bc2d39399064a0b942b980651b92067413889510446120c14440ef86ae1cac4bf83d5051e120c32780ed8af213d2073c0ef04b2039c07681750f160d5c0a084830472111c1a386050c9e09243eb81051f6625fc7d8417581da039c12c80ef0f160d5c0ba919512fe0a3c154417581de039c07682d709060964139897f02e90aa61ab91970906193a076c0ed002203b4073825901de050424182398f160d5c8ca897f2cfe193c8cb40ed81de03b411c81410452120c26685e90baa214c302855b2cfe139c2e0877909b108e607785e90502214a073c25901de039c076814302b208a424184cd09461f5c1548239088e156c2e085e90c9a58a425042a9855259fc302864f12010aa64a6897f08890966077837501de039c15482592f9e037212cc0ef01ce0964154cdff129a0dc212cc0ef0f1609641ab8627019e159c3b0919a84b303bc0768375031a033c12c86df0b42167c238812502a6267404682f50392116c039425981de0dd41b8825929de270214dc32325fe05fa144c6c904e509fe1df82f5043d09e634b86a50b4909de56c819884e712842f4828f068d07e60fc85a684b3012c048403182a600c2079c7352f9e0f54079423f865203ea112c0010199088619183e50a3654ea10ed22116ba05aa10dc11308dd085e10b919d0a36465a10bd1d1231e1f0c8e742158596034a109c093040a0b8a100cdbf1b861edc6e541ff8fca08743db916d08a246120fec513021a17020fcc0010649072e00e8049039608ba0fbc499051e16da0f5c25b002105be397816f033a552c010868683d3167436392bc83971c5ca3041b38e9e07020c7c7350e5e0dc208ec3ff1002199200cc0190116014436a821b0396085c0c78001019e0db40cb890d036604720a2c497092605120f3d25501a5078e38681e683c309dc73e82d92161075e22480368367068c6e18d4705723182058d53903c202c20d1d2ed2be506667f383e7006d006600c808a82b720443e880c082a3117c2574137864a0c740278198803306cc00c8197069d04860338118803306cc1a985c90002137400c804f0092014c090834302a2033c3b0815b0f121b043e5892d11d223e42bb94030ab21f6c302862b090208dc26287190e6a071200cc1b3032e00049a087350032068c24087390e324e840d9813702a2033c3b082b1038b3dcc876834b1f89068e316878902420d0c30280cf0f460b4a090c197036500669a08739045a1cd49d081b306a6172400084dd018e05749568379191a006431687890af623a449684370f95006600c86730d8e4b3c2408037034604840e288170cbe53bc47a41c5890200dc37580190df653bc21e8299082a033a0d9c0010d1e066c39a872f064a0c7402780b7191a0d0c09b815708964e444dc419ba682013c3ac415b8ec211d4b2887a30d121fac64786fe826f056c0b283250e6a1d62043c6cd04e5000649c80011512021c5a6808a82032ae406940878116000407a80011512033c36386f702e21fbc142836b010e173c204800115121b1c37b80cf026e099c39e8055268205c4142836b0f1210c4124805102f212b41bd810101be195424a820313ce0b3caf9911c82031bd425687f927d2247c0dd86e1020204242e0413780022a2436386f7019e1fbc083813702e30a1421780e282cf1404302413786da021a083c5e701e9) (q (ReplayFast.packedGroup 6 0xa3c0688127194a030411980bb033e06ec0614095809a001402085ed0bba17bc0238569042a025409880b7051e049c08c8121194a003c09d81f70d921c6c107821f041a05f2098c04700020c3c2d34095809a0854111804106120c4495c800506c617b42ee85ef008e15a41478095024e07dc08c86d50e36200c5ae40b7809a088c95c404d800a01042f685dd009a04c408b80b705c2011c002819112a2111c0c24191816e0b840028047051e06160ca8191009504c602682e1000a17b402385a7041a55540c2800506ce011c192838104e204c44a88f510f663d4a026c0050bda011c02681b1030a0b92026c005008e08240c2831d009a256c16a8523016702cc57d4209808e00142f681b192fe05fe1478139890602d2020c047000a01041b381171b8236fc09c8b0b063e05fc02685a11426085c57d41398082045c02382e10ae602dc0208005008e045c0c88334822f06140024041808e045c02083170612082409c872d0e5e061c96080bb0a0a53bc0d8882722ba44c419f91e283634564896833f23bd04e608b8041062606c401b84ad06120c5c1a980c70eb6011c002880914e2082c8ac87cb126a21849c9912d067a04e2105c1b1006e12b4023882722ba011c9c99131067a0cec7e191c501fb551c07e4209822e010418981b1047a00da0d8c0470362433c1e28809237906c602388090d650106020800506c6011c8ba83bd0411010608b80f1008e0014020831900020c343d08187012e033c51c836d2332209c8ca4041822e1d6c00281b104220c741b18785006e12b402385691b7e42f48ba91890f961ca45668041289a24b4449889524262314983816d09d212dc35e866922fe082c6c64211808e0014188836306b1082640491988363045c01b84ad008e00142ce858b01ba0d8c6df8210822f1d6c0238005045e1e140328117006e12b40d88abd049a0d8c6df8f4d0f9600e44969213041246242cd85890423084411ec80907c1082602391750ad21ca4566944d11262254462930702da13a425b86bd0cd245fc0428d8c836300dc3c28047000a15a418780010f4209ec5fa8097019e28e41e8807b03620db47f98f4d228a1f2c8c491990c4202ac49a872505ee0a9415d83730ce24daa08bc065045e011c00283a9047a093418780010f425be413c8bf5017609c44b5823304b61b543648c7910061ba41048116849b011c0028363217908f6023800506c6106a088c0ab022108be023806503f108a638d822a8443202440892bf04ed0876404881119c209da069c13b0aa1021e04380d280af015c06940c5889e031210dc30101a5085e16f80d28427113c2604211a7ca034a0e9c1d301a5082e22080d284134d0c0694207889e0822102c8c101a507fe54080d283fb113c1144017802e034a0f2c4db01a5072e22782ae82eb1e3c069416f8fc6034a01fc44f007d05ae66280d282b7113c4fb4151894e034a097c70b01a5048eba180d2823f5954069410d8c6a034a084d54d01a503ce36680d281db538c06940e7a64a034a061c46701a5030610880d2817f113c16d40bb88d6034a04bc46d01a5021622b80d280f70e2c0694073889e12ba038c39101a501960cb8004808f011c045401d803a01ea023c005019e1bac04740218ebe04ba006c45901a50016002834f01150016073800d000a011c010806500e21cac03985e90baa16dc04283d5074d01ce002802100ca1cac038875b0f0a011c1a9800d01ce1f2c49589351196245caa9807302ea0c2c343874f010a16dc3d19773159d021603280210e56001400686870e9e033c073804702ea01c436488112f0a1f440af80c080e70f546a24065808e00340328047000a0d4c00680730bd217542db828d03fe03dc2e68671092e06dc067842f0106077a039c021000a0034073856906ea033c139830b0ec243948ab8f6d00720ad4055848108e60442010c00d000a011c01080e700ca033c3b0837504e60d4c2b480730bd217542db828d03fe03dc2e68671085e020c24b81b703bd01ce8ec8f6d21ca1e1c001848100721182032c0cf0ec2193c30287ab017d008607385a70e5e011c002800d06ea033c091868704e600843a784ad02de056a02ad7cf0001011e045800501ce1eb4140814d09f1006e0af8049034e1bb2002c0e7000a022c364978500ca1cd400d87ab13ca16ec18184f90002051c225401b800a039c04586c900ca162439a97850daa11fc00d967f03fa4ebc08481470ca6144402a8abd012e011c3bb93e508ce202441b40558e6a000497f805503ca25e2023cd8f0895006e00280e701161b24032873503fe1b5423f800d0fa2011c0b58a07045e184c039879100021c5c55e80bd003501ce1ab810d01d9011e073808b03fe1b24023806901a61f440028065070600340798735009208bc30985890d921b5423f87910002072c55e82cb27ca34dc3cc91ad21be0ec401b404781161b2407397850dd201940ff828d0daa001400688091006011c0b580492aaa184c06140478e6a1b5423f8a07045e184c315821d0176047c4d780bd00022af2002c08b000a039c00686c903fe16941c1855b0f561f448e1807323090016073808b03fe12c4006847f0b4e2fd400280470daa09e4364831b157a0214356855b08ae05443fe87d10f56082cbc2828d0dd2006c10e818d013e085c02288111012) (ReplayFast.packedGroup 6 0xee021857100761394939800281b71d6c26e85c90a36028c91c86f504bd0316055804301b5026e37a822880fb1cd40324073818a465a00ac0f5032e0054045807d0cfe1b541b785e701be01cc25a80e280e7120c03984b10c8a110c0e38481006e042425d809b13661fb435386a903a60432071d17f0dd612040eb8d9481bf022c0cb801500fa446c2048473048a048c200803c80fb01f4071408f8e6a537c044828280fb11cc067803d011e1fbc143866b00fa04f40a884b480fb01f4217836f0746077c06f81b702a21952047c08b019e00f4047875b0cfa38b409ec1bf01bd03163759056811f00f4062847302a2095404740c581160dbc02180e3018a1f2c0b7892f113e24d443080cf00fa0b1409e826f018e065c0b595a90e56041a0b7c0e30852037a0b5c08f032e4d7209bcadd22e9049e09380190dea1902047c08f019d0016002813682b700140cd413b800a572a09cc005113904c60028354824f00141a84015800a0052090c005074903d600280f4823f0014116411b800a10e208cc005046d045e002838c820700140814115800a3352085c0050b09041e002875881ff001412540fd800a1a8207dc005048d03c6002846281d3001419740dd800a4f5a06cc0050f35035e0028498818b001416440c3800a38a205cc00502d502de0028b8c816b001454440b3800a4b5a051c0052bb9027600295cc81330014ae14097800a572204ac00529ed0226002955a80ff001490e4065800a1e52024c00508e9011e002862c808700140834041800a4aea014c8050311008e21d820480430014a0e401d852e330c2a84005803a01040118047000a00841b18197040207e423f87930f2200a42f680d7051e044c65280b503421b6414084730d9208c438b86650312046c0b78118805300140cb804706c60084021828f0052033a021c047000a065c1b180210fa2465a014c023008e042c002402181161eac0108047003a13e43d6402180421b24023801d0ab616940208001000a065c0bb40218d9200743d68021008e156c2d2804900821e4c0d380650b7a1bb4000957b004600a432395470b76010a014c6c9008e00742ad85a500821eb43c98049034e1bb45308791000a047c38b807f042a07942b186a703e600a203fc1cd0229019602384f880430104023801d0d92156c2d28001004601943a984e72f0a112caa38041003a1eb401180470d92156c2d2800100ca1d4c04480050bda0254225830b2f0a0cc4159802101f60e0c03f824501c50256364804700ca5e14020801d0ab616940008005011217b401187530662139c3d681770996551c0e580208113008c023871b079100860208047003a1b242ad85a50002008c00281db004216f438d8180804300740118047000a15a42f691c11ec2453c01090d880cb010400e87ad0f221e9a00ec0410046011c0028065003a0d8c044847100020374225939126f632d2044c00506c601940118047011217b421b91928113022c364801d0082008c023871b0112000418c82510f4210449b680a28113022c38d801d00ca010407480f10046011c0028079012a487c2de822904ca06f438b8088812b0074023809481131b5c0f195b325490136b57844a803b0224023806500460dc42cf8041000a0d8c2388201009a1e443c980f1012e0a04374801d0131025e02380050486090414781a08113022c023806500460dc42cf800506c611c42d0820f25565cc409382e91f59010e12e81f1089500a6364804700520012020c1170046011c00283670082010c1b880890bda228418f40898082011c011804306e202243d5804f008e001405984468113011c021800506ce061c960809d063e0c742ee80890c9a197c37a819508f6008c4b08096813b010c023802306e222840204043808237fc0208047000a0d9c011859f1392010c3138b0b2a7a062c04486f524710226011804704bd010e0208047000a0d9c011859f08e2010c2c685a1142609b42d1877301722bea020c023008e001402083710ae60b9424185ed12a2111c05a4041808e001414d85ed00821d1455e8951088e04e2020c0050bda011c0bf402984aa0772011c8110112011c0028041005212842f781eb03861b640118363019e065c7568dbf22ea1a144018d8705dd010601480890082008c0fe8047000a19fc04e85ed016a0a3c22386f502b603f410f409d8052010402380890d92083c1039627054e1d6c023800506c6127407f945d0fa6490c4438605018e24c4a1293888113008c0208047000a033c014859900fa0364216842b006e202431793a30bde17b405a84a105ae06ec223828f0dea095406295770ef2107a014c4730081008e0208473019e00140328023010201041b680891012200c364845b016e01340238477006e089c1c384690ef60c9c0938fac80472024032804d019e01044cb809d033a06ac01188030051008e023861904f2008c0fe80e8805307cc014409d80ca02dc0268005019e0db402080470bda36fc4019221007e089c04e40b7800a06a43428088809b1b540454041816e001402085ed008e013404ac4470f550136002804d016e025402085ef008e030c18192c101fb00040cb80dc818755ec3a4804729de1e9c1818c6b02ea030c90d825101fa0c72061c6c904e902de0208095000a17b42b485ef0bba011c0fb86c908b6)))) (q (q (ReplayFast.packedGroup 6 0x9439a85d30042023c044817901fa029406e8259019d00962e48025005f177c07a4025802a00c417140139022011c00980890e6a009401785c90073177c2f180e901361282017cabd087a033c627802b8896055c67440258026022439a8047157a031c3c2880b0bce009401788e9005500be02385e70d82204406c89710ab2181437a84490226033c11583f30101004e02386c1157a031c40880d90f0a202c00985e7004a00bc47489710aae156430286f50506171c1f9809500bd00be02385e7005724b403187c6804b011c2f3802511d224b421b87c4804b011c2f386f30af616d426e97f719c204c41204013808e2af406380d90f0a202c075802b0042004c47486f30b6a5fdc6708599094219c40c680248027011c2ef892d002500ae02386c1102200ac01486f503a2537c12f402b808e03643c2860501d215644b888e9125a06343e3402983a20a0a001c0cf0056028c405802900b2011c1b58811005e03647aa919f08e6000c003884f01fe453494586fd01560482017c04700b2036418a830b090200dc21e810305260a2c79a800321522144929803908e61204b1a811122c100a6408818d0116202c0178067006e19f421e8285002a11cc0568029050e01c41a1805108121d842e5407180fa177c2e780710826102203ec2cf226101c605a8735016e023c04487d104b100a633e86d501b2202c30994a519c21b1c0d280190272085c3cc80210051019e2408284805f028c405808b0daa19f4b92802f1b9e01d2017c0d9062a0a4c14a8075087a003c050402b9016025c2b3802b122200bc03380cf00e24314408919f05720a8475a91111b420382038c0cf06d61ad4250402f805e019e02c80bc805f00ac496880b005e177c038881100cd01c606387850bbe510c06c801919c216d400a834301920a8a033c80b086e4772017c8110e36036418880970146202c033923901121bd41f9802e80cf0ccc1fb840319860a6403b806701a500ae04b80f10ace036418880c711f223a43c2880b014e01f407580e5017a1b0419b80af105617242ef84dd103200ac17180b300f20cccac583f68057023417a802b01e607fc05d807103b102f606c80eb0ace025c4058047090202f4067836b218a4644408824f289a1d848cf40bd808e025c06c80190042023c39a804901120d843d191a4815f1b042bf40a780b2179c3c48336814b0f6c00c8c7080fb206c23980470f1217c2033c0190301017e098812680b7057c0084059802a011a005ccb519d1001e0c680d925fe0c2c01d8007217a002c06c8019217639fc28f804d80a2022a005c0d90616001c97f803b217a0584807400781b20c44003830b00763d340058e4102c23c1a005c0d90616001c188803b1e9a00647a5851f05724b7402d8eeb029e3c1a003c0d90eee0c2c3ad8007001601f4238400b800e4bfc06c830b009a0294005404d8e3e1d6c1608341001224349dc83c307620f1472c8ea71d6a05ec1fe8ed08017001c05380cf25fe1ddc06c830b0eb60ae43b0890d1c9e07446d7814f23fa02fc0f3400781b20c4497f830b02161c7c97f80d90616001c053834b06820ea43b082a1056e0bd436d844d078a0ec488883fd22dd001e01d80d906161ddc03e804d0e3e001c7d681611f09001e01c80d906224bfc185826b029602f48cc83c5015e00244468007001621e403380cb1fe60114015817b22ce1f3c1098388809b46240a58faa80771f0c01d805901b20c2c3bb92ff0622013403e8f4b2176010c38f805f06963eac0a3904e80bf0f141dc9191101645ca026c05901b20c4497f830b0f861edc3ad8043009a3d4c8618eb30582001c4a5404da5fe0364185804c80b31f0c3de805900be00ec8c680db000217241da875b0099017e3e1803b0f7a01648c680db00020c942e4804302a6017c2f4811b0bbe31c406b405f81b601643e1803b0f7a463400085c9076a010c06f90c080b3010c01d80db06120c1c07787bd00b23dac871871f00be052465c8fbf2252029c150834080bf1ef42e4875b01c63b3a02cc0db00760c2418380ef0f7a043479381091c96252c02c805f196a3cc2084c0db060e0c243de810d1e4e00ec08480ee821b036c01d8309060e03bcabd87bd021a029c091871f05820d041a5876105420adc1e283b1025632e40e781831b0a447489d811d222904ae15b82531d820f3c75d412381b60c1c3de810d0246057c80d41238076036c184830701de1ef43ad8e890a420afc428884b2de25abc0d6410d81b600ec184830701de1ef43ad810d1f320524abb81ad019d043606d803b06120c1c07787bd021a0f0c1e28123029255dc12980ce82473df403f8fca821b1c7c06d803b06120c1c07787bd0012001c4a5810d1cae057c7c8410d8f7a1d6c0a49577046a033a077c7b70f7a17243ad91d51ef20fb4021871f01de0d2c0048fc9000e05244a5812a81df0f0c1e2900900fe47aa06dc37501b5038e29082e281b700ec3e187bd0b920ed48c688a101dd00ee3e187bd0b92036c01d80e3076a25447d882bd11423d42071c3750077036c3ad84dd0b92146c171871d0f6e1ef401d80e306120c1c7bc8f27021332e479882a1019d038e02180db0f7a1f0c38e851b00763d4418690c10b920ed43ad84dd05c6037e04680cf196a10ca06dc51b0e3a1f0c3db80d906160c4401d80db1ea5) (q (ReplayFast.packedGroup 6 0x12a002c00310160014005818d00d9002e0018007003200141b88055063a033c04586d50ec2018401d871b100a06240054005800e0064001800500aa033c045801b001e1d8401d87b70e3603340aa83dd0f560962007c003000e0064002801d00aa033c045880b21da479c7128727078a00dc00f8edb053e44cc21e86d5052257cc149800f0df6069a00fc14902aa071200ec01b0f7a1ecc405800700aa000c3c48047000a033c0458827090211cc8f48037100a007420e8c4f196a1014995802300ee48cca93401d82be424a00dc00700aa022c36a80031016007400f801b104e43aa00fc82723b9006e405800301161b540038055003a033c3b082a10226006c0e78a71104e068c898401d819e439c8f091d91c360a841e28761225a00dc089843d2be5001602a81970009006e0e083310302194c03a40138dea0fcc1144007850a00f4045867d0daa033c0098003101610f400380f500361e241af95f2803703d43c482cf22763fb43109128800f000c003808b087a004c30d880b0892009c1e69527019e120c00a84730d16006c124801d003e0334080815d2f09007e2398249090619f439f8223025e02c40b18045013e11ba00ec325063a086422580950955006e06780150d1612c40a282f301ce07540b1815f2f09004e4058031050d001e241800704fa00f2003c0072c020054001880b019e0dac009806d28f61d843de8827009a15ba009c015019e120c1898307005a004c2408473006e12b41e5843d00360b440da80ab003e188480288132be6007200fcfff235e064cb70401d8c4203147f69001055a058c730401b9ef6479c8eb9163018a204c8e695f302c644ec1568ee2802700b42418307002a0c4c06780130ec2044c3c480cf002a12042398827006e12b421e81032be60a2c79a832121fd004e3c48483060e00d4239882706424582003c80b003e49d414340039016036405180031022001c39b831925fe0c5407d87730026006c00e801f87ae00f200ec00124ea00741e5803c803b00f41788449087a17ac15281b908e6108410d82b3040603042478e471569006e00a800104ce1f8401b83d704f60f2c067836b04761d844098473010e02340694013800e03ec3b5873701b2000418a92ff1022000c051880b04c609a400985b5019e58043ef87dd0fc2063401b823b10260f2c21e87610eba007437c88c502da0ce487b4013800e0364000880b24ea0f5c01b80d9000e000497f801a800f0364009801f0e6a0064003815b0041001e00f873500ca1ddc06c80130032001c40880030146025c0cb802b078a0092015d0b1068a3e5c0a69018804b065c067879f0e4e002479f87af02924944724829f1e5d00261a5800901560bac0a4925103c1007e067801f0115006e00180990fc2006a00fc28509022044009801f0b9200bc11486f50fa1007e4088013000e01ac4058ce1050a0dac3c2802500a20d0c00f81d70555007e3e5893511ce007c62182a2803f19a4471801f0091009603580071022000c06c880b23260c2c04b8038800f019c01b80131022036421e80cf0ec2001c00c8021811e1f42003c0cf0ec2044c051801d00d61d843db8007004a0084171815f006500863db8021004b00ac55e402182c60594058401b8752202c240803f0b6a19dc93a92bf01da04041fd95e68027204400180d90026009400c87350112016402d802101b21cd404480190086033c3b08113011e096407e80b70d8e006a02dc3c521dd016601287350112004c40880a3006e10f414980cf032e23b40af8128804b01ac012403199c2022a012c013012e036418583531022000c3c2880b0842033c01280310b921f1c4958935125e232c48b889f00be1f84a33803703ae128421e859900a20ce41614031808e1334067835300621f1c49588cb00721d841718125011a024c089814902be072411582610dea52ec302403980b243941278062806300e40234025802603641858811006200942408473006e00bc171805b02be03b40b9405b85c605240af8125087a190a018c013019e2044051816302ca00f401880b0804b00f4009809701b20c2c00183a900b602248e790e922b63dc4392802480b70ea406c80cf012e0c2c408871900c61d8402d82e280c7455c7b690e5004b02ac00440139022000c06c87851016004c18881070e321cd4012806300d6001c038807d06c2464a03ec0f5019e0dac7a78571231501c602380390d823db43e290e51c2a472c70c8009104624c42b680a90d25018e40580a30006204400980d90622041c38c873500c601ae00a828480c7172401280d906221e1400387c5125624d4465891711ce018c1b0805f28ce075c250859900a20d0c0678c430c09018e7a7919d217e16e41a58fae804b03643c287e100c6172401280070f8a24ac49a88cb122e120402fc5c9008e16d467084a12aa61b940e8863d27361812012c0150b6a338433b8639004a017a031c7e101b20c4402c8007007600542da8ce10cee18e4120812d03de04d202cc481078a011c79290e50ae24382009c0670025009603581ef027e35a2010c3c521d1004e55e8811006e004c010802500b2018c1b0847080c700540a9801080b3005440880a302ae112c018c43d0525009601080d9006e004c00c873501120d848cb4021957a036401b8013002a039407588110b92) (ReplayFast.packedGroup 5 0x177c2e4800506c213740088013003748e43e8905680271c6c37a8479002609fc049821c802303d426e800f0012022c2ef80030e360014008847902a604cc083401181ea173c204400f81ea0a14004800506c2159c39b80fb01121dd4388800f0ae21f447a9400f850a120c000800506c21f448c74009850a03d4002836109061e2400483251ea200042b8918c80130a1407a85cf0116177c3c48361000a41541cd80090b92120c0a9814103f61d0420580010041002607a8285000a1e241b0800322f2035407b4005850a03d40458483000a002418484730902006c38d806b02ba056407280eb0286055400883eb006e003c10f85cf00ae03441be401b850a03d42ef8015002300240ae81590021002607a828500d600141b0808b000e1e24004871b0caa007420481fb02be0524007400981ea0a142ef806b000a0d8404580070f12000c0678655003a10241a18009003601740b8839b2111006e051801e801303d4142806b0116120c2ef8361086e1e240038655003a10241a180cf000a47648e58f6d01460c2c18a84e10902262400490e4800b0a1400a80f5050a001403484830032000426e808b000e1e241cd815902be033c001801b0e36008c03f8481006e0f7c03d8145004a028c0d98026804b0a4c0f64023850a03d400184830002066402982770c26022c17e803707c21374067801b0e361b540038789040a0514af980230b9e0094013c0cd010a2a2a012c28501161b1c26e84830002006c38d80190daa001c04780c30b9a03dc0b38203036e5882011c28509060064000823e803703d4142800306c21e242ef876108e61f2c4968935126e23a447c88e711a2500c240806f1ad61f6c01b8083040a03e2002c285002a000c142808b0906006463880010036046400287390331006e142808b0906006463880010e36008c00d816901260bd4020827680370004075809d0276006c13b4023850a008c241808b019e1c6c00c8c710002001c0a48a07022a045c0d781c10471008e142808b07d61a7434d86990e36120c00c8001001e00a437a808f0292050c0c080cd0e5e1d24112402180f24ae200fc72b0d0d006e17a888b0035001e07a82850f12022c00f80150492001c3d587d12129007e14280a3011600540018249000e48e400f87d120e5007e1428483011600541248007014648e433e86d9003e1f4414284bd20ad007e91c83150fa2033c69c901d00ea0a74818401d81ea0414895400b8736002a00dc18100321542007c3f30dda1a641bf4007821e001c3568343282607d2005c0510021001e1a1810f1bea07d2002c053023d000e408800700060154002809106ea))) (q (ReplayFast.packedGroup 3 0xd8402886e71b7e028c00086d5002648e405c9197157a45140a083451f59000607a8285001200141b0808b0daa120c3c480010032465423984810e6a00dc083815b0006013c2e9871b026e07a4006400981ea0a14002836101161b5400384830b92177c2e7871b000600240518099001e006c034801d0b9a48e424b8481006e00440c78107002e013c0a085d303d21fc4006c0c3001a55aa008c0f5050a173c045801d00360e6c07b8011000600141b080d522e5007607a800f0012177c2e4801d0115006e07a800f0012022c2ef85c900360076047801280370a1400280a306c2006a008c0f5050a003c00480a30116) (q (ReplayFast.packedGroup 2 0x8849f4400f81ea0a143c4800501160d8400495a9014648e43e88072801b03d41428789000a022c1b080092b52028c39b80890d0e033c039876123260d0c3e8400b81ea0a143c4800501160d8400480032b52014409b917520a2002c006873701f602243ba80cf232e0a0c21782aa801b0a1404580050012) (ReplayFast.packedGroup 1 0x285002a0a1423980f5050a001400483610116003c1a1800320a21ba4373839b001600048c484df090200dc0068137000e0a1c2588c75034a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40375 : (runProg 6 (evenMask 217) (s40375,get4 s40375 0) p40375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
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
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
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
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h62 h63 h64 h78 h84 h87 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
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
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s40375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3082 124),Z7279,(R u1 Z3 1)⟩,⟨Z617,(R Z4789 u84 84),Z617,Z617⟩,⟨Z1390,(R (R Z5701 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2090,Z6618,Z2090,Z2090⟩⟩,⟨⟨Z160,Z3460,(R Z7377 u16 16),Z160⟩,⟨(R Z931 u84 84),(R (R Z5001 u63 63) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z6036,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6783,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z309,Z3716,Z7501,Z309⟩,⟨(R u30 Z1113 30),(R Z5150 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1780,Z6210,Z1780,Z1780⟩,⟨(R u113 Z2509 113),(R Z6917 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z455,(R (R (R Z4186 u63 63) u78 78) u127 127),Z7662,Z455⟩,⟨Z1255,(R Z5373 u84 84),Z1255,Z1255⟩,⟨Z1969,Z6382,Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R Z7054 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3153 u126 126) u127 127),(R Z7307 u16 16),(R u65 Z28 65)⟩,⟨(R Z693 u16 16),Z4860,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1413,(R (R Z5767 u63 63) u127 127),Z1413,Z1413⟩,⟨Z2175,Z6662,Z2175,Z2175⟩⟩,⟨⟨(R Z192 u84 84),Z3517,Z7405,(R Z192 u84 84)⟩,⟨Z993,(R (R Z5035 u63 63) u127 127),Z993,Z993⟩,⟨Z1599,Z6072,Z1599,Z1599⟩,⟨(R u109 Z2320 109),Z6812,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z353,Z3771,Z7541,Z353⟩,⟨(R Z1145 u94 94),(R (R (R Z5186 u63 63) u78 78) u127 127),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1856,(R Z6256 u16 16),Z1856,Z1856⟩,⟨(R u49 Z2528 49),Z6939,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z500,Z4440,Z7682,Z500⟩,⟨Z1302,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1302,Z1302⟩,⟨Z1989,Z6430,Z1989,Z1989⟩,⟨(R u56 (R u23 Z2794 23) 56),Z7101,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,(R Z7327 u16 16),(R u1 Z45 1)⟩,⟨Z808,(R Z4911 u78 78),Z808,Z808⟩,⟨(R u124 Z1446 124),(R (R Z5846 u63 63) u127 127),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2214 43),Z6719,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3599,Z7430,(R u65 Z237 65)⟩,⟨Z1009,(R (R Z5078 u78 78) u84 84),Z1009,Z1009⟩,⟨Z1656,Z6110,Z1656,Z1656⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6844,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z381,Z3866,Z7570,Z381⟩,⟨(R u23 Z1162 23),(R (R Z5257 u63 63) u127 127),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1879,Z6296,Z1879,Z1879⟩,⟨Z2575,Z6967,Z2575,Z2575⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4552 u63 63) u127 127),Z7803,(R u107 Z542 107)⟩,⟨Z1322,(R (R Z5498 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2044,Z6472,Z2044,Z2044⟩,⟨(R u56 Z2856 56),Z7160,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3397,(R Z7348 u16 16),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4947 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1509,Z5982,Z1509,Z1509⟩,⟨(R u107 Z2239 107),Z6760,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z272,Z3653,Z7469,Z272⟩,⟨(R u30 Z1097 30),(R Z5120 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1743,Z6152,Z1743,Z1743⟩,⟨(R (R Z2458 u16 16) u64 64),Z6878,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z397,(R Z4130 u78 78),Z7625,Z397⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5340 u84 84),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u109 Z1930 109),Z6334,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2647 56),Z7010,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z591 u16 16),Z4741,Z7838,(R Z591 u16 16)⟩,⟨(R Z1355 u94 94),Z5638,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2062,Z6528,Z2062,Z2062⟩,⟨(R u62 Z2965 62),(R Z7186 u16 16),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u124 Z3089 124) 128),Z7287,(R u1 Z9 1)⟩,⟨(R u45 Z628 45),(R Z4793 u84 84),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1397,Z5711,Z1397,Z1397⟩,⟨(R Z2099 u120 120),Z6630,(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z165,Z3465,(R Z7384 u16 16),Z165⟩,⟨Z936,Z5006,Z936,Z936⟩,⟨(R u62 (R u30 Z1538 30) 62),Z6044,(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u45 Z2300 45),Z6789,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z330,Z3737,Z7506,Z330⟩,⟨Z1124,(R Z5158 u78 78),Z1124,Z1124⟩,⟨(R u43 Z1789 43),Z6226,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),(R Z6922 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z472,(R (R Z4252 u63 63) u127 127),Z7667,Z472⟩,⟨Z1279,(R Z5377 u84 84),Z1279,Z1279⟩,⟨Z1975,Z6392,Z1975,Z1975⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7058 u16 16),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 (R u30 Z3178 30) 62),(R Z7312 u16 16),(R u65 Z32 65)⟩,⟨(R Z749 u16 16),Z4868,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1419,(R (R Z5778 u63 63) u127 127),Z1419,Z1419⟩,⟨Z2195,Z6678,Z2195,Z2195⟩⟩,⟨⟨(R u1 Z199 1),Z3540,Z7409,(R u1 Z199 1)⟩,⟨Z997,(R (R Z5057 u78 78) u84 84),Z997,Z997⟩,⟨(R Z1619 u87 87),Z6080,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2324 109),Z6819,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z359,Z3823,Z7548,Z359⟩,⟨(R u23 Z1150 23),(R Z5198 u84 84),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1862,(R Z6264 u16 16),Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z6943,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z507 u78 78),Z4480,Z7694,(R Z507 u78 78)⟩,⟨Z1307,(R (R Z5453 u63 63) u127 127),Z1307,Z1307⟩,⟨Z1993,Z6438,Z1993,Z1993⟩,⟨(R (R Z2836 u87 87) u120 120),Z7110,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R Z7332 u16 16),(R u65 Z65 65)⟩,⟨Z812,(R Z4915 u78 78),Z812,Z812⟩,⟨(R u124 Z1455 124),Z5954,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u107 Z2226 107),Z6726,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z249,Z3613,Z7441,Z249⟩,⟨Z1067,(R (R Z5083 u78 78) u84 84),Z1067,Z1067⟩,⟨(R u128 Z1661 128),Z6118,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2357 109),Z6858,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z385,Z3881,Z7574,Z385⟩,⟨(R u23 Z1166 23),Z5269,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1883,Z6304,Z1883,Z1883⟩,⟨(R u113 Z2602 113),Z6974,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4568,Z7815,(R u107 Z551 107)⟩,⟨Z1327,Z5598,Z1327,Z1327⟩,⟨Z2049,Z6480,Z2049,Z2049⟩,⟨(R (R u56 Z2865 56) u64 64),Z7167,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3417,(R Z7354 u16 16),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4959,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1515 u94 94),Z5992,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2244 43),(R Z6767 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z283,Z3672,Z7476,Z283⟩,⟨Z1101,(R Z5128 u78 78),Z1101,Z1101⟩,⟨Z1756,Z6160,Z1756,Z1756⟩,⟨(R u128 Z2480 128),Z6888,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z401,(R Z4142 u78 78),Z7638,Z401⟩,⟨Z1218,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1218,Z1218⟩,⟨Z1943,Z6344,Z1943,Z1943⟩,⟨(R (R Z2677 u84 84) u120 120),Z7017,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z596,(R Z4753 u78 78),Z7846,Z596⟩,⟨Z1360,Z5654,Z1360,Z1360⟩,⟨(R u56 Z2066 56),Z6546,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2982,Z7197,Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u124 Z3096 124) 128),(R Z7296 u16 16),(R u65 Z20 65)⟩,⟨(R u109 Z660 109),Z4833,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1403,Z5725,Z1403,Z1403⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6644,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z178,Z3491,(R Z7389 u16 16),Z178⟩,⟨(R (R Z983 u84 84) u87 87),Z5013,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u23 Z1574 23),Z6052,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2311 45),Z6796,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z341,Z3759,Z7510,Z341⟩,⟨Z1131,(R Z5165 u78 78),Z1131,Z1131⟩,⟨(R u107 Z1827 107),(R Z6240 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),(R Z6927 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z480,(R Z4276 u84 84),Z7671,Z480⟩,⟨Z1286,(R Z5385 u84 84),Z1286,Z1286⟩,⟨Z1981,Z6406,Z1981,Z1981⟩,⟨Z2770,(R Z7064 u16 16),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,(R Z7317 u16 16),(R u1 Z37 1)⟩,⟨Z755,Z4884,Z755,Z755⟩,⟨Z1434,Z5791,Z1434,Z1434⟩,⟨Z2201,Z6692,Z2201,Z2201⟩⟩,⟨⟨(R u1 Z213 1),Z3560,Z7418,(R u1 Z213 1)⟩,⟨Z1001,(R Z5065 u78 78),Z1001,Z1001⟩,⟨(R (R Z1623 u87 87) u127 127),Z6088,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2328 109),Z6825,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z366,Z3829,Z7555,Z366⟩,⟨(R u23 Z1154 23),Z5211,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1867,(R Z6274 u16 16),Z1867,Z1867⟩,⟨(R u113 Z2552 113),Z6955,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4512 u63 63) u127 127),Z7745,(R Z511 u78 78)⟩,⟨(R u30 Z1312 30),(R (R Z5463 u63 63) u127 127),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2017,Z6450,Z2017,Z2017⟩,⟨(R u56 Z2841 56),Z7114,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R Z7337 u16 16),(R u65 Z69 65)⟩,⟨Z822,Z4922,Z822,Z822⟩,⟨(R u30 Z1467 30),Z5962,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2230 107),Z6738,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z258,Z3619,Z7448,Z258⟩,⟨Z1088,(R Z5094 u78 78),Z1088,Z1088⟩,⟨(R u128 Z1671 128),Z6126,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6867,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z389,Z4012,Z7609,Z389⟩,⟨(R u23 Z1173 23),Z5280,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1887,Z6312,Z1887,Z1887⟩,⟨(R u113 Z2613 113),Z6978,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4600,Z7824,(R u107 Z558 107)⟩,⟨Z1341,Z5609,Z1341,Z1341⟩,⟨Z2053,Z6488,Z2053,Z2053⟩,⟨(R u49 Z2911 49),(R Z7175 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3433,(R Z7358 u16 16),(R u65 Z126 65)⟩,⟨Z904,Z4981,Z904,Z904⟩,⟨(R u30 Z1522 30),Z6008,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2251 43),(R Z6773 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z292,Z3683,Z7481,Z292⟩,⟨Z1105,(R (R (R Z5137 u63 63) u78 78) u127 127),Z1105,Z1105⟩,⟨Z1771,Z6178,Z1771,Z1771⟩,⟨(R u49 Z2491 49),Z6895,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z405,(R Z4148 u78 78),Z7644,Z405⟩,⟨Z1241,(R Z5357 u84 84),Z1241,Z1241⟩,⟨Z1956,Z6356,Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z7024,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z608,(R Z4759 u78 78),Z608,Z608⟩,⟨Z1365,(R (R Z5662 u63 63) u127 127),Z1365,Z1365⟩,⟨Z2076,Z6558,Z2076,Z2076⟩,⟨Z2992,Z7223,Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3105,(R Z7302 u16 16),(R u65 Z24 65)⟩,⟨(R u30 Z677 30),Z4851,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1409,(R (R Z5746 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6655,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3498,Z7398,(R Z188 u84 84)⟩,⟨(R Z988 u87 87),Z5023,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u23 Z1583 23),Z6060,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2315 109),Z6802,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3763,Z7525,(R Z349 u87 87)⟩,⟨Z1140,(R Z5172 u78 78),Z1140,Z1140⟩,⟨Z1837,(R Z6248 u16 16),Z1837,Z1837⟩,⟨Z2522,Z6932,Z2522,Z2522⟩⟩,⟨⟨Z488,Z4422,Z7676,Z488⟩,⟨Z1293,(R (R (R Z5396 u63 63) u84 84) u127 127),Z1293,Z1293⟩,⟨Z1985,Z6420,Z1985,Z1985⟩,⟨(R Z2783 u120 120),Z7078,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,(R Z7322 u16 16),(R u1 Z41 1)⟩,⟨Z773,(R Z4906 u78 78),Z773,Z773⟩,⟨Z1440,Z5818,Z1440,Z1440⟩,⟨Z2205,Z6713,Z2205,Z2205⟩⟩,⟨⟨(R u65 Z227 65),Z3581,Z7426,(R u65 Z227 65)⟩,⟨Z1005,(R (R (R Z5072 u63 63) u78 78) u127 127),Z1005,Z1005⟩,⟨(R u30 Z1627 30),Z6096,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2333 45),Z6833,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3842,Z7561,(R Z377 u16 16)⟩,⟨(R u23 Z1158 23),Z5241,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1875,(R Z6282 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2556 113),Z6961,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4532,Z7755,(R u43 Z522 43)⟩,⟨(R u30 Z1318 30),Z5482,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2032,Z6462,Z2032,Z2032⟩,⟨(R u56 Z2847 56),Z7148,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨Z88,Z3392,(R Z7341 u16 16),Z88⟩,⟨(R Z826 u78 78),(R Z4942 u84 84),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1504,Z5972,Z1504,Z1504⟩,⟨(R u107 Z2235 107),Z6752,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z268,Z3635,Z7462,Z268⟩,⟨Z1093,(R Z5116 u78 78),Z1093,Z1093⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6140,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6872,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z393,Z4080,Z7619,Z393⟩,⟨(R u23 Z1206 23),(R (R Z5302 u63 63) u127 127),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u45 Z1892 45),Z6326,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,Z6994,Z2626,Z2626⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4690 u63 63) u127 127),Z7833,(R Z586 u16 16)⟩,⟨Z1348,(R (R Z5616 u63 63) u127 127),Z1348,Z1348⟩,⟨(R u56 Z2057 56),Z6514,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2942,(R Z7180 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z139,Z3439,(R Z7372 u16 16),Z139⟩,⟨Z908,Z4992,Z908,Z908⟩,⟨(R u30 Z1527 30),Z6018,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u107 Z2272 107),(R Z6777 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z298 u78 78),Z3708,Z7491,(R Z298 u78 78)⟩,⟨(R u30 Z1109 30),(R Z5142 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1776,Z6194,Z1776,Z1776⟩,⟨(R u49 Z2505 49),Z6904,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4152 u78 78),Z7648,(R u65 Z437 65)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5365 u84 84),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1965,Z6370,Z1965,Z1965⟩,⟨(R u113 Z2718 113),Z7031,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z613,Z4774,Z613,Z613⟩,⟨Z1385,(R (R Z5679 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2082,Z6610,Z2082,Z2082⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7235,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u124 Z3083 124) 128),Z7280,(R u1 Z4 1)⟩,⟨Z618,(R Z4790 u84 84),Z618,Z618⟩,⟨Z1391,Z5708,Z1391,Z1391⟩,⟨Z2093,Z6620,Z2093,Z2093⟩⟩,⟨⟨Z161,Z3462,(R Z7378 u16 16),Z161⟩,⟨(R Z932 u84 84),Z5002,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u62 (R u30 Z1534 30) 62),(R Z6038 u16 16),(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u107 Z2277 107),Z6785,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u23 Z310 23),Z3719,Z7502,(R u23 Z310 23)⟩,⟨Z1114,(R Z5151 u78 78),Z1114,Z1114⟩,⟨Z1781,Z6214,Z1781,Z1781⟩,⟨(R u113 Z2510 113),(R Z6918 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z459,(R (R (R Z4188 u63 63) u78 78) u127 127),Z7663,Z459⟩,⟨Z1275,(R Z5374 u84 84),Z1275,Z1275⟩,⟨Z1970,Z6384,Z1970,Z1970⟩,⟨Z2731,(R Z7055 u16 16),Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u62 (R u30 Z3165 30) 62),(R Z7308 u16 16),(R u65 Z29 65)⟩,⟨(R Z746 u16 16),Z4861,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1415,Z5769,Z1415,Z1415⟩,⟨Z2176,Z6666,Z2176,Z2176⟩⟩,⟨⟨(R Z193 u84 84),Z3521,Z7406,(R Z193 u84 84)⟩,⟨Z994,(R (R Z5041 u63 63) u127 127),Z994,Z994⟩,⟨Z1601,Z6074,Z1601,Z1601⟩,⟨(R u109 Z2321 109),Z6813,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z354,Z3774,Z7542,Z354⟩,⟨(R Z1146 u94 94),(R Z5195 u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1858,(R Z6261 u16 16),Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z6940,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z501,(R (R Z4466 u63 63) u127 127),Z7683,Z501⟩,⟨Z1304,Z5435,Z1304,Z1304⟩,⟨Z1990,Z6432,Z1990,Z1990⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7102,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,(R Z7328 u16 16),(R u65 Z62 65)⟩,⟨Z809,(R Z4912 u78 78),Z809,Z809⟩,⟨(R u124 Z1449 124),(R (R Z5856 u63 63) u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u43 Z2223 43),Z6721,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3601,Z7431,(R u65 Z239 65)⟩,⟨Z1014,(R (R Z5079 u78 78) u84 84),Z1014,Z1014⟩,⟨(R u128 Z1658 128),Z6112,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u45 Z2338 45),Z6845,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z382,Z3868,Z7571,Z382⟩,⟨(R u23 Z1163 23),Z5258,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1880,Z6298,Z1880,Z1880⟩,⟨(R u49 Z2576 49),Z6968,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z545 107),Z4556,Z7805,(R u107 Z545 107)⟩,⟨(R u30 Z1324 30),(R (R Z5502 u63 63) u127 127),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2046,Z6474,Z2046,Z2046⟩,⟨(R u56 Z2859 56),Z7161,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3399,(R Z7349 u16 16),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4951 u63 63) u84 84) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1510,Z5984,Z1510,Z1510⟩,⟨(R u107 Z2240 107),(R Z6764 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z273,Z3654,Z7470,Z273⟩,⟨Z1098,(R Z5122 u78 78),Z1098,Z1098⟩,⟨Z1746,Z6154,Z1746,Z1746⟩,⟨(R (R Z2459 u16 16) u64 64),Z6879,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z398,(R Z4131 u78 78),Z7628,Z398⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5343 u84 84),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u109 Z1931 109),Z6336,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2652 u60 60),Z7011,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z592,Z4745,Z7840,Z592⟩,⟨(R Z1356 u94 94),(R (R Z5642 u63 63) u127 127),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u56 Z2063 56),Z6538,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R Z2970 u60 60),Z7190,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R u124 Z3091 124) 128),(R Z7293 u16 16),(R u1 Z12 1)⟩,⟨(R u45 Z634 45),(R Z4794 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1398,(R (R Z5716 u63 63) u127 127),Z1398,Z1398⟩,⟨(R Z2100 u120 120),Z6634,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z172,Z3467,(R Z7385 u16 16),Z172⟩,⟨(R u23 Z941 23),Z5007,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u62 (R u30 Z1539 30) 62),Z6046,(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u45 Z2301 45),Z6790,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z331,Z3738,Z7507,Z331⟩,⟨Z1125,(R Z5159 u78 78),Z1125,Z1125⟩,⟨(R u107 Z1815 107),(R Z6234 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),(R Z6924 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z475,(R Z4264 u84 84),Z7668,Z475⟩,⟨Z1281,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1281,Z1281⟩,⟨Z1976,Z6394,Z1976,Z1976⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7060 u16 16),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u62 Z3179 62) u64 64),(R Z7314 u16 16),(R u65 Z34 65)⟩,⟨Z750,Z4870,Z750,Z750⟩,⟨Z1421,(R (R Z5782 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2196,Z6680,Z2196,Z2196⟩⟩,⟨⟨(R u1 Z200 1),Z3553,Z7411,(R u1 Z200 1)⟩,⟨Z998,(R Z5060 u78 78),Z998,Z998⟩,⟨(R (R Z1620 u87 87) u127 127),Z6082,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2325 109),Z6822,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z360,Z3826,Z7552,Z360⟩,⟨(R u23 Z1151 23),(R Z5199 u84 84),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1863,(R Z6266 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6947,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4492,Z7695,(R Z508 u78 78)⟩,⟨(R u30 Z1308 30),Z5455,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z1994,Z6440,Z1994,Z1994⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z7111,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,(R Z7333 u16 16),(R u65 Z66 65)⟩,⟨Z813,(R Z4916 u78 78),Z813,Z813⟩,⟨(R u124 Z1458 124),Z5956,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2227 107),Z6727,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z255,Z3614,Z7442,Z255⟩,⟨Z1076,(R (R (R (R Z5087 u63 63) u78 78) u84 84) u127 127),Z1076,Z1076⟩,⟨Z1668,Z6120,Z1668,Z1668⟩,⟨(R u109 Z2360 109),Z6859,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z386,(R Z3979 u78 78),Z7575,Z386⟩,⟨(R u23 Z1167 23),Z5270,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1884,Z6306,Z1884,Z1884⟩,⟨(R u113 Z2603 113),Z6975,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4572,Z7818,(R u107 Z554 107)⟩,⟨Z1335,Z5600,Z1335,Z1335⟩,⟨Z2050,Z6482,Z2050,Z2050⟩,⟨(R (R u56 Z2866 56) u64 64),Z7168,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3418,(R Z7355 u16 16),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4960,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1516 u94 94),Z5998,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2246 43),(R Z6768 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z285,Z3675,Z7477,Z285⟩,⟨Z1102,(R Z5129 u78 78),Z1102,Z1102⟩,⟨Z1768,Z6162,Z1768,Z1768⟩,⟨(R u128 Z2481 128),Z6889,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z402,(R Z4143 u78 78),Z7639,Z402⟩,⟨(R u56 Z1219 56),(R Z5352 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1949,Z6350,Z1949,Z1949⟩,⟨Z2681,Z7018,Z2681,Z2681⟩⟩,⟨⟨Z602,(R Z4755 u78 78),Z7849,Z602⟩,⟨Z1361,Z5655,Z1361,Z1361⟩,⟨Z2067,Z6550,Z2067,Z2067⟩,⟨(R u124 Z2986 124),Z7200,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u124 Z3097 124) 128),(R Z7297 u16 16),(R u65 Z21 65)⟩,⟨(R u109 Z663 109),(R (R Z4837 u63 63) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1404,(R (R Z5731 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6646,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z180,Z3493,(R Z7390 u16 16),Z180⟩,⟨(R (R Z984 u84 84) u87 87),Z5014,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u23 Z1577 23),Z6054,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2312 45),Z6798,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z344,Z3760,Z7514,Z344⟩,⟨Z1133,(R Z5166 u78 78),Z1133,Z1133⟩,⟨(R u107 Z1828 107),(R Z6242 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),(R Z6928 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z483,(R (R (R Z4312 u63 63) u84 84) u127 127),Z7673,Z483⟩,⟨Z1287,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1287,Z1287⟩,⟨Z1982,Z6410,Z1982,Z1982⟩,⟨Z2779,(R Z7065 u16 16),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,(R Z7318 u16 16),(R u1 Z38 1)⟩,⟨Z758,(R (R Z4893 u63 63) u127 127),Z758,Z758⟩,⟨(R Z1435 u60 60),Z5797,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2202,Z6694,Z2202,Z2202⟩⟩,⟨⟨(R u65 Z221 65),Z3572,Z7419,(R u65 Z221 65)⟩,⟨Z1002,(R Z5066 u78 78),Z1002,Z1002⟩,⟨(R (R Z1624 u87 87) u127 127),Z6090,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u45 Z2330 45),Z6826,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z369,Z3830,Z7557,Z369⟩,⟨(R u23 Z1155 23),Z5217,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1869,(R Z6276 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2553 113),Z6956,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z512,Z4514,Z7748,Z512⟩,⟨(R u30 Z1313 30),(R (R Z5472 u63 63) u127 127),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2020,Z6452,Z2020,Z2020⟩,⟨(R u56 Z2843 56),Z7115,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3376,(R Z7338 u16 16),(R u65 Z70 65)⟩,⟨Z823,(R (R Z4936 u63 63) u127 127),Z823,Z823⟩,⟨(R u30 Z1468 30),(R Z5966 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2232 107),Z6740,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z262,Z3620,Z7449,Z262⟩,⟨(R Z1089 u87 87),(R Z5096 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1672 u94 94),Z6130,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6869,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z390,(R (R Z4048 u63 63) u127 127),Z7610,Z390⟩,⟨Z1201,(R (R Z5284 u63 63) u127 127),Z1201,Z1201⟩,⟨Z1888,Z6318,Z1888,Z1888⟩,⟨(R u113 Z2614 113),Z6979,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z559,(R (R Z4620 u63 63) u127 127),Z7825,Z559⟩,⟨Z1342,Z5610,Z1342,Z1342⟩,⟨Z2054,Z6494,Z2054,Z2054⟩,⟨(R u113 Z2924 113),(R Z7176 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3434,(R Z7359 u16 16),(R u65 Z127 65)⟩,⟨Z905,Z4985,Z905,Z905⟩,⟨(R u62 (R u30 Z1523 30) 62),Z6010,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u107 Z2269 107),(R Z6774 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R Z294 u78 78),Z3684,Z7483,(R Z294 u78 78)⟩,⟨(R u30 Z1106 30),(R Z5138 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1772,Z6182,Z1772,Z1772⟩,⟨(R u49 Z2496 49),Z6896,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z406,(R Z4149 u78 78),Z7645,Z406⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R (R Z5362 u63 63) u84 84) u127 127),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z1959,Z6358,Z1959,Z1959⟩,⟨(R u113 Z2712 113),Z7027,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z609,(R Z4763 u78 78),Z609,Z609⟩,⟨Z1371,Z5664,Z1371,Z1371⟩,⟨Z2077,Z6562,Z2077,Z2077⟩,⟨(R Z2997 u126 126),Z7232,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 (R u45 Z3115 45) 62),(R Z7303 u16 16),(R u65 Z25 65)⟩,⟨(R u30 Z679 30),Z4854,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1410,(R (R Z5760 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2155,Z6658,Z2155,Z2155⟩⟩,⟨⟨Z189,Z3500,Z7399,Z189⟩,⟨Z990,Z5024,Z990,Z990⟩,⟨Z1584,Z6062,Z1584,Z1584⟩,⟨(R u109 Z2316 109),Z6803,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z350 u87 87),Z3764,Z7526,(R Z350 u87 87)⟩,⟨(R Z1142 u94 94),(R Z5173 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1849,(R Z6250 u16 16),Z1849,Z1849⟩,⟨(R u49 Z2524 49),Z6933,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z489,Z4428,Z7678,Z489⟩,⟨Z1296,(R Z5398 u84 84),Z1296,Z1296⟩,⟨Z1986,Z6422,Z1986,Z1986⟩,⟨(R (R Z2784 u120 120) u126 126),Z7083,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3324,(R Z7324 u16 16),(R u1 Z42 1)⟩,⟨Z774,(R Z4908 u78 78),Z774,Z774⟩,⟨Z1442,(R (R Z5827 u63 63) u127 127),Z1442,Z1442⟩,⟨Z2206,(R Z6715 u16 16),Z2206,Z2206⟩⟩,⟨⟨(R u65 Z231 65),Z3582,Z7427,(R u65 Z231 65)⟩,⟨Z1006,(R (R Z5075 u78 78) u84 84),Z1006,Z1006⟩,⟨Z1630,Z6102,Z1630,Z1630⟩,⟨(R u45 Z2334 45),Z6835,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3847,Z7562,(R Z378 u16 16)⟩,⟨(R u23 Z1159 23),Z5242,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1876,(R Z6284 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2557 113),Z6964,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z525 43),Z4536,Z7756,(R u43 Z525 43)⟩,⟨(R u30 Z1319 30),(R (R Z5487 u63 63) u127 127),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2038,Z6464,Z2038,Z2038⟩,⟨(R u56 Z2850 56),Z7149,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3393,(R Z7343 u16 16),(R u1 Z89 1)⟩,⟨(R Z827 u78 78),(R Z4943 u84 84),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1505,Z5974,Z1505,Z1505⟩,⟨(R u107 Z2236 107),Z6757,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z269,Z3637,Z7463,Z269⟩,⟨(R Z1094 u87 87),(R Z5117 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6142,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,Z6874,Z2435,Z2435⟩⟩,⟨⟨Z394,Z4084,Z7620,Z394⟩,⟨(R u23 Z1207 23),(R (R Z5306 u63 63) u127 127),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u109 Z1918 109),Z6328,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,Z6995,Z2628,Z2628⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4692 u63 63) u127 127),Z7834,(R Z587 u16 16)⟩,⟨Z1349,(R (R Z5624 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2058,Z6518,Z2058,Z2058⟩,⟨Z2946,(R Z7182 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z141,Z3451,(R Z7373 u16 16),Z141⟩,⟨Z926,Z4993,Z926,Z926⟩,⟨(R u62 (R u30 Z1528 30) 62),Z6022,(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u107 Z2273 107),Z6779,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R Z299 u78 78),Z3710,Z7493,(R Z299 u78 78)⟩,⟨(R u30 Z1110 30),(R Z5143 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1777,Z6202,Z1777,Z1777⟩,⟨(R u113 Z2506 113),Z6905,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4156 u78 78),Z7649,(R u65 Z440 65)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z5366 u84 84),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z1966,Z6372,Z1966,Z1966⟩,⟨(R u113 Z2719 113),Z7032,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z614,(R (R Z4783 u63 63) u127 127),Z614,Z614⟩,⟨Z1387,(R (R Z5686 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2084,Z6612,Z2084,Z2084⟩,⟨(R u107 Z3041 107),Z7238,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u124 Z3085 124) 128),Z7283,(R u1 Z5 1)⟩,⟨(R u45 Z622 45),(R Z4791 u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1394,Z5709,Z1394,Z1394⟩,⟨(R Z2096 u120 120),Z6622,(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z162,Z3463,(R Z7379 u16 16),Z162⟩,⟨(R Z933 u84 84),Z5003,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u62 (R u30 Z1535 30) 62),(R Z6040 u16 16),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6787,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨(R u23 Z320 23),Z3733,Z7504,(R u23 Z320 23)⟩,⟨(R u30 Z1115 30),(R Z5152 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1782,Z6218,Z1782,Z1782⟩,⟨(R u113 Z2511 113),(R Z6919 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z463,Z4212,Z7664,Z463⟩,⟨Z1276,(R Z5375 u84 84),Z1276,Z1276⟩,⟨Z1972,Z6386,Z1972,Z1972⟩,⟨Z2734,(R Z7056 u16 16),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u62 (R u30 Z3167 30) 62),(R Z7309 u16 16),(R u65 Z30 65)⟩,⟨(R Z747 u16 16),Z4863,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1416,(R (R Z5773 u63 63) u127 127),Z1416,Z1416⟩,⟨Z2177,Z6674,Z2177,Z2177⟩⟩,⟨⟨Z194,Z3522,Z7407,Z194⟩,⟨Z995,(R (R Z5046 u63 63) u127 127),Z995,Z995⟩,⟨Z1604,Z6076,Z1604,Z1604⟩,⟨(R u109 Z2322 109),Z6814,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z356,Z3794,Z7543,Z356⟩,⟨(R Z1147 u94 94),(R Z5196 u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1859,(R Z6262 u16 16),Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z6941,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z505,(R (R Z4468 u63 63) u127 127),Z7685,Z505⟩,⟨Z1305,Z5438,Z1305,Z1305⟩,⟨Z1991,Z6434,Z1991,Z1991⟩,⟨(R (R Z2834 u120 120) u127 127),Z7104,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,(R Z7329 u16 16),(R u65 Z63 65)⟩,⟨Z810,(R Z4913 u78 78),Z810,Z810⟩,⟨Z1451,Z5879,Z1451,Z1451⟩,⟨(R u43 Z2224 43),Z6723,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z244,Z3602,Z7432,Z244⟩,⟨Z1015,(R (R Z5080 u78 78) u84 84),Z1015,Z1015⟩,⟨Z1659,Z6114,Z1659,Z1659⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6846,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z383,Z3874,Z7572,Z383⟩,⟨(R u23 Z1164 23),Z5263,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1881,Z6300,Z1881,Z1881⟩,⟨(R u49 Z2579 49),Z6969,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4560,Z7806,(R u107 Z547 107)⟩,⟨(R u30 Z1325 30),Z5592,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2047,Z6476,Z2047,Z2047⟩,⟨(R (R u56 Z2861 56) u64 64),Z7163,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3412,(R Z7350 u16 16),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4954,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1513 u94 94),Z5986,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2241 107),(R Z6765 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z276,Z3656,Z7474,Z276⟩,⟨Z1099,(R (R (R Z5126 u63 63) u78 78) u127 127),Z1099,Z1099⟩,⟨Z1754,Z6156,Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6885 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z399,(R Z4138 u78 78),Z7630,Z399⟩,⟨(R u56 Z1214 56),(R Z5346 u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z1936 109),Z6338,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2662 124),Z7012,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z593,(R (R Z4750 u63 63) u127 127),Z7843,Z593⟩,⟨(R Z1358 u94 94),(R (R Z5646 u63 63) u127 127),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2064,Z6540,Z2064,Z2064⟩,⟨(R u124 Z2975 124),Z7191,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3093 124),(R Z7294 u16 16),(R u1 Z18 1)⟩,⟨(R u109 Z657 109),(R (R (R Z4798 u63 63) u84 84) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1399,Z5717,Z1399,Z1399⟩,⟨(R Z2101 u120 120),Z6638,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z174,Z3488,(R Z7386 u16 16),Z174⟩,⟨Z960,(R (R Z5011 u63 63) u127 127),Z960,Z960⟩,⟨(R u30 Z1540 30),Z6048,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u45 Z2309 45),Z6793,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z333,Z3756,Z7508,Z333⟩,⟨Z1127,(R Z5160 u78 78),Z1127,Z1127⟩,⟨(R u107 Z1818 107),(R Z6236 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),(R Z6925 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z477,(R Z4268 u84 84),Z7669,Z477⟩,⟨Z1283,(R Z5383 u84 84),Z1283,Z1283⟩,⟨Z1979,Z6402,Z1979,Z1979⟩,⟨(R u56 Z2750 56),(R Z7062 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R u124 Z3309 124) 128),(R Z7315 u16 16),Z35⟩,⟨Z752,Z4876,Z752,Z752⟩,⟨Z1427,Z5789,Z1427,Z1427⟩,⟨Z2197,Z6682,Z2197,Z2197⟩⟩,⟨⟨(R u1 Z201 1),Z3557,Z7413,(R u1 Z201 1)⟩,⟨Z999,(R Z5061 u78 78),Z999,Z999⟩,⟨(R Z1621 u127 127),Z6084,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 Z2326 109),Z6823,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z363,Z3827,Z7553,Z363⟩,⟨(R u23 Z1152 23),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1864,(R Z6270 u16 16),Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z6949,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z509,(R (R Z4509 u63 63) u127 127),Z7709,Z509⟩,⟨Z1309,Z5458,Z1309,Z1309⟩,⟨Z1995,Z6442,Z1995,Z1995⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z7112,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,(R Z7335 u16 16),(R u65 Z67 65)⟩,⟨Z820,(R (R (R Z4920 u63 63) u78 78) u127 127),Z820,Z820⟩,⟨(R Z1460 u84 84),Z5958,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u107 Z2228 107),(R Z6732 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z256,Z3616,Z7445,Z256⟩,⟨Z1077,(R Z5089 u78 78),Z1077,Z1077⟩,⟨(R u128 Z1669 128),Z6122,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6863,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z387,(R Z3980 u78 78),Z7576,Z387⟩,⟨(R u23 Z1168 23),Z5271,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1885,Z6308,Z1885,Z1885⟩,⟨(R u113 Z2604 113),Z6976,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4586 u63 63) u127 127),Z7819,(R u107 Z556 107)⟩,⟨Z1336,Z5603,Z1336,Z1336⟩,⟨Z2051,Z6484,Z2051,Z2051⟩,⟨Z2893,(R Z7173 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3420,(R Z7356 u16 16),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4961,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1517 u94 94),Z6002,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2247 43),(R Z6769 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z286,Z3680,Z7479,Z286⟩,⟨(R u30 Z1103 30),(R Z5130 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1769,(R Z6170 u16 16),Z1769,Z1769⟩,⟨Z2483,Z6891,Z2483,Z2483⟩⟩,⟨⟨Z403,(R Z4144 u78 78),Z7640,Z403⟩,⟨(R u56 Z1220 56),(R Z5353 u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1950,Z6352,Z1950,Z1950⟩,⟨(R u49 Z2688 49),Z7022,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z603,(R Z4757 u78 78),Z603,Z603⟩,⟨Z1362,Z5657,Z1362,Z1362⟩,⟨(R u56 Z2068 56),Z6552,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 Z2987 124),Z7211,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3098 124),(R Z7299 u16 16),(R u65 Z22 65)⟩,⟨(R u109 Z664 109),(R (R Z4848 u63 63) u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1407,(R (R Z5737 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6653,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z182,Z3495,(R Z7392 u16 16),Z182⟩,⟨(R (R Z985 u84 84) u87 87),Z5015,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1578,Z6056,Z1578,Z1578⟩,⟨(R u109 Z2313 109),Z6800,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3761,Z7518,(R Z347 u87 87)⟩,⟨Z1134,(R Z5167 u78 78),Z1134,Z1134⟩,⟨(R u107 Z1830 107),(R Z6244 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2519 113),(R Z6929 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z484,(R (R Z4366 u63 63) u127 127),Z7674,Z484⟩,⟨Z1290,(R Z5390 u84 84),Z1290,Z1290⟩,⟨Z1983,Z6412,Z1983,Z1983⟩,⟨(R (R Z2781 u120 120) u126 126),Z7070,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3321,(R Z7320 u16 16),(R u1 Z39 1)⟩,⟨Z761,(R (R Z4897 u63 63) u127 127),Z761,Z761⟩,⟨(R Z1436 u60 60),(R (R Z5806 u63 63) u127 127),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2203,Z6702,Z2203,Z2203⟩⟩,⟨⟨(R u65 Z225 65),Z3575,Z7420,(R u65 Z225 65)⟩,⟨Z1003,(R Z5067 u78 78),Z1003,Z1003⟩,⟨Z1625,Z6092,Z1625,Z1625⟩,⟨(R u45 Z2331 45),Z6827,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z372,Z3831,Z7558,Z372⟩,⟨(R u23 Z1156 23),(R (R Z5221 u63 63) u127 127),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1873,(R Z6278 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2554 113),Z6957,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u43 Z516 43),Z4516,Z7750,(R u43 Z516 43)⟩,⟨(R u30 Z1314 30),Z5475,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2021,Z6454,Z2021,Z2021⟩,⟨(R u56 Z2844 56),Z7131,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3378,(R Z7339 u16 16),(R u65 Z71 65)⟩,⟨(R Z824 u78 78),(R Z4939 u84 84),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u30 Z1471 30),(R Z5968 u16 16),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2233 107),Z6742,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z263,Z3632,Z7450,Z263⟩,⟨(R Z1090 u87 87),(R (R (R Z5101 u63 63) u78 78) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6132,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6870,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z391,(R Z4052 u78 78),Z7614,Z391⟩,⟨(R u23 Z1202 23),(R (R Z5291 u63 63) u127 127),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1889,Z6320,Z1889,Z1889⟩,⟨(R u113 Z2616 113),Z6980,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z565,(R (R Z4648 u63 63) u127 127),Z7827,Z565⟩,⟨Z1343,Z5611,Z1343,Z1343⟩,⟨(R u56 Z2055 56),Z6506,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2928 113),(R Z7177 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3436,(R Z7360 u16 16),(R u65 Z128 65)⟩,⟨Z906,Z4986,Z906,Z906⟩,⟨(R u30 Z1525 30),Z6012,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2270 107),(R Z6775 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z295 u78 78),Z3686,Z7484,(R Z295 u78 78)⟩,⟨Z1107,(R Z5140 u78 78),Z1107,Z1107⟩,⟨Z1774,Z6186,Z1774,Z1774⟩,⟨(R u49 Z2499 49),Z6898,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4150 u78 78),Z7646,(R u1 Z414 1)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z5363 u84 84),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z1962,Z6362,Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z7028,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z611,(R (R (R Z4767 u63 63) u78 78) u127 127),Z611,Z611⟩,⟨Z1381,Z5666,Z1381,Z1381⟩,⟨Z2079,Z6602,Z2079,Z2079⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7233,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3150 109),(R Z7304 u16 16),(R u65 Z26 65)⟩,⟨(R u30 Z688 30),(R (R Z4858 u63 63) u127 127),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1411,Z5761,Z1411,Z1411⟩,⟨Z2170,Z6660,Z2170,Z2170⟩⟩,⟨⟨(R Z190 u84 84),Z3501,Z7401,(R Z190 u84 84)⟩,⟨Z991,(R (R Z5028 u63 63) u127 127),Z991,Z991⟩,⟨(R u23 Z1586 23),Z6064,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2317 109),Z6806,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z351 u87 87),Z3765,Z7527,(R Z351 u87 87)⟩,⟨(R Z1143 u94 94),(R (R (R Z5177 u63 63) u78 78) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1850,(R Z6252 u16 16),Z1850,Z1850⟩,⟨(R u49 Z2525 49),Z6934,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z495,Z4430,Z7679,Z495⟩,⟨Z1299,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1299,Z1299⟩,⟨Z1987,Z6426,Z1987,Z1987⟩,⟨(R (R Z2786 u120 120) u126 126),Z7091,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,(R Z7325 u16 16),(R u1 Z43 1)⟩,⟨Z775,(R Z4909 u78 78),Z775,Z775⟩,⟨(R u124 Z1443 124),(R (R Z5831 u63 63) u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u43 Z2212 43),Z6716,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3585,Z7428,(R u65 Z232 65)⟩,⟨Z1007,(R (R Z5076 u78 78) u84 84),Z1007,Z1007⟩,⟨(R u30 Z1636 30),(R Z6106 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6842,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R Z379 u16 16),Z3854,Z7564,(R Z379 u16 16)⟩,⟨(R u23 Z1160 23),(R (R Z5246 u63 63) u127 127),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1877,(R Z6286 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2558 113),Z6965,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4549 u63 63) u127 127),Z7757,(R u43 Z530 43)⟩,⟨(R u30 Z1320 30),(R (R Z5493 u63 63) u127 127),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2041,Z6466,Z2041,Z2041⟩,⟨(R u56 Z2852 56),Z7150,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3394,(R Z7345 u16 16),(R u1 Z90 1)⟩,⟨(R Z829 u78 78),(R Z4945 u84 84),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1506,Z5978,Z1506,Z1506⟩,⟨(R u107 Z2237 107),Z6758,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z270,Z3639,Z7464,Z270⟩,⟨Z1095,(R Z5118 u78 78),Z1095,Z1095⟩,⟨Z1731,Z6148,Z1731,Z1731⟩,⟨(R Z2456 u64 64),Z6875,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z395,(R (R Z4120 u63 63) u127 127),Z7621,Z395⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5321 u84 84),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u109 Z1924 109),Z6330,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2635 56),Z6996,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4708 u63 63) u127 127),Z7835,(R Z588 u16 16)⟩,⟨Z1353,(R (R Z5631 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u56 Z2059 56),Z6522,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u62 Z2952 62),(R Z7183 u16 16),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨Z158,Z3452,(R Z7374 u16 16),Z158⟩,⟨Z927,Z4994,Z927,Z927⟩,⟨(R u62 (R u30 Z1529 30) 62),Z6032,(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6780,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z300,Z3712,Z7496,Z300⟩,⟨Z1111,(R (R (R Z5147 u63 63) u78 78) u127 127),Z1111,Z1111⟩,⟨Z1778,Z6204,Z1778,Z1778⟩,⟨(R u113 Z2507 113),Z6912,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4162 u78 78),Z7650,(R u65 Z446 65)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5368 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1967,Z6374,Z1967,Z1967⟩,⟨(R u113 Z2720 113),Z7049,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z615,(R Z4786 u84 84),Z615,Z615⟩,⟨Z1388,(R (R Z5692 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2086,Z6614,Z2086,Z2086⟩,⟨(R u107 Z3045 107),Z7255,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3087 124),Z7285,(R u1 Z8 1)⟩,⟨(R u45 Z627 45),(R Z4792 u84 84),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1395,Z5710,Z1395,Z1395⟩,⟨(R Z2098 u120 120),Z6624,(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z164,Z3464,(R Z7383 u16 16),Z164⟩,⟨Z934,Z5004,Z934,Z934⟩,⟨(R u62 (R u30 Z1537 30) 62),Z6042,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R u45 Z2299 45),Z6788,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z328,Z3735,Z7505,Z328⟩,⟨Z1122,(R (R (R Z5156 u63 63) u78 78) u127 127),Z1122,Z1122⟩,⟨Z1784,Z6222,Z1784,Z1784⟩,⟨(R u113 Z2512 113),(R Z6920 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z471,Z4216,Z7665,Z471⟩,⟨Z1278,(R Z5376 u84 84),Z1278,Z1278⟩,⟨Z1973,Z6390,Z1973,Z1973⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7057 u16 16),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 (R u30 Z3176 30) 62),(R Z7310 u16 16),(R u65 Z31 65)⟩,⟨(R Z748 u16 16),(R (R Z4867 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1418,Z5774,Z1418,Z1418⟩,⟨Z2178,Z6676,Z2178,Z2178⟩⟩,⟨⟨(R u1 Z195 1),Z3525,Z7408,(R u1 Z195 1)⟩,⟨Z996,(R (R Z5050 u63 63) u127 127),Z996,Z996⟩,⟨Z1610,Z6078,Z1610,Z1610⟩,⟨(R u109 Z2323 109),Z6818,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z357,Z3800,Z7544,Z357⟩,⟨(R u23 Z1149 23),(R Z5197 u84 84),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1860,(R Z6263 u16 16),Z1860,Z1860⟩,⟨(R u49 Z2531 49),Z6942,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4472,Z7691,(R Z506 u78 78)⟩,⟨Z1306,(R (R Z5442 u63 63) u127 127),Z1306,Z1306⟩,⟨Z1992,Z6436,Z1992,Z1992⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z7108,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,(R Z7330 u16 16),(R u65 Z64 65)⟩,⟨Z811,(R Z4914 u78 78),Z811,Z811⟩,⟨(R u124 Z1452 124),Z5907,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u43 Z2225 43),Z6725,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z247,Z3603,Z7434,Z247⟩,⟨Z1042,(R (R Z5082 u78 78) u84 84),Z1042,Z1042⟩,⟨(R u128 Z1660 128),Z6116,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2356 109),Z6857,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z384,Z3875,Z7573,Z384⟩,⟨(R u23 Z1165 23),(R (R Z5267 u63 63) u127 127),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1882,Z6302,Z1882,Z1882⟩,⟨(R u49 Z2588 49),Z6972,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z548 107),Z4562,Z7812,(R u107 Z548 107)⟩,⟨(R u30 Z1326 30),(R (R Z5597 u63 63) u127 127),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2048,Z6478,Z2048,Z2048⟩,⟨(R (R u56 Z2864 56) u64 64),Z7164,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3415,(R Z7351 u16 16),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4955,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1514 u94 94),Z5990,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2243 43),(R Z6766 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z277,Z3658,Z7475,Z277⟩,⟨(R u30 Z1100 30),(R Z5127 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1755,Z6158,Z1755,Z1755⟩,⟨(R u128 Z2477 128),Z6887,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z400,(R Z4140 u78 78),Z7637,Z400⟩,⟨(R u56 Z1217 56),(R Z5347 u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1939,Z6340,Z1939,Z1939⟩,⟨(R u124 Z2668 124),Z7013,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z594,(R (R Z4752 u78 78) u84 84),Z7844,Z594⟩,⟨(R Z1359 u94 94),Z5653,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u56 Z2065 56),Z6542,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u124 Z2976 124),Z7192,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 (R u124 Z3095 124) 128),(R Z7295 u16 16),(R u65 Z19 65)⟩,⟨(R u109 Z659 109),Z4801,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1400,(R (R Z5724 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2102,Z6642,Z2102,Z2102⟩⟩,⟨⟨Z176,Z3489,(R Z7388 u16 16),Z176⟩,⟨Z982,Z5012,Z982,Z982⟩,⟨Z1572,Z6050,Z1572,Z1572⟩,⟨(R u45 Z2310 45),Z6794,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z335,Z3758,Z7509,Z335⟩,⟨Z1128,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1128,Z1128⟩,⟨(R u107 Z1819 107),(R Z6238 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),(R Z6926 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z478,(R Z4272 u84 84),Z7670,Z478⟩,⟨Z1284,(R Z5384 u84 84),Z1284,Z1284⟩,⟨Z1980,Z6404,Z1980,Z1980⟩,⟨(R u62 Z2754 62),(R Z7063 u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128),(R Z7316 u16 16),(R u1 Z36 1)⟩,⟨Z753,Z4878,Z753,Z753⟩,⟨Z1430,Z5790,Z1430,Z1430⟩,⟨Z2199,Z6690,Z2199,Z2199⟩⟩,⟨⟨(R u1 Z206 1),Z3559,Z7417,(R u1 Z206 1)⟩,⟨Z1000,(R Z5063 u78 78),Z1000,Z1000⟩,⟨(R (R Z1622 u87 87) u127 127),Z6086,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 Z2327 109),Z6824,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z365,Z3828,Z7554,Z365⟩,⟨(R u23 Z1153 23),Z5209,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1866,(R Z6272 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2551 113),Z6954,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4511 u63 63) u127 127),Z7714,(R Z510 u78 78)⟩,⟨Z1310,Z5459,Z1310,Z1310⟩,⟨Z1996,Z6444,Z1996,Z1996⟩,⟨(R (R Z2839 u87 87) u127 127),Z7113,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,(R Z7336 u16 16),(R u65 Z68 65)⟩,⟨Z821,(R Z4921 u84 84),Z821,Z821⟩,⟨Z1466,Z5960,Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z6736,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z257,Z3618,Z7447,Z257⟩,⟨Z1078,(R Z5092 u78 78),Z1078,Z1078⟩,⟨(R u128 Z1670 128),Z6124,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6865,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z388,Z4008,Z7606,Z388⟩,⟨(R u23 Z1172 23),(R (R Z5276 u63 63) u127 127),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1886,Z6310,Z1886,Z1886⟩,⟨(R u113 Z2605 113),Z6977,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4588 u63 63) u127 127),Z7820,(R u107 Z557 107)⟩,⟨Z1337,(R (R Z5607 u63 63) u127 127),Z1337,Z1337⟩,⟨(R u56 Z2052 56),Z6486,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u49 Z2902 49),(R Z7174 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3432,(R Z7357 u16 16),(R u65 Z125 65)⟩,⟨Z883,(R (R Z4965 u63 63) u127 127),Z883,Z883⟩,⟨(R u30 Z1521 30),Z6006,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2249 43),(R Z6771 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z289,Z3682,Z7480,Z289⟩,⟨(R u30 Z1104 30),(R Z5132 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1770,Z6174,Z1770,Z1770⟩,⟨(R u49 Z2490 49),Z6893,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z404,(R Z4146 u78 78),Z7641,Z404⟩,⟨(R u56 Z1221 56),(R Z5355 u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1955,Z6354,Z1955,Z1955⟩,⟨(R u49 Z2694 49),Z7023,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z605,(R Z4758 u78 78),Z605,Z605⟩,⟨Z1364,Z5658,Z1364,Z1364⟩,⟨(R u56 Z2069 56),Z6554,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 Z2988 124),Z7215,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3102 124),(R Z7301 u16 16),(R u65 Z23 65)⟩,⟨(R Z665 u78 78),Z4849,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1408,(R (R Z5742 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6654,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z185,Z3496,(R Z7393 u16 16),Z185⟩,⟨(R Z986 u84 84),(R (R Z5020 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u23 Z1580 23),Z6058,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2314 109),Z6801,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z348,Z3762,Z7523,Z348⟩,⟨Z1137,(R (R (R Z5171 u63 63) u78 78) u127 127),Z1137,Z1137⟩,⟨Z1833,(R Z6246 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2521 113),(R Z6930 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z485,(R (R Z4368 u63 63) u127 127),Z7675,Z485⟩,⟨Z1292,(R Z5392 u84 84),Z1292,Z1292⟩,⟨Z1984,Z6418,Z1984,Z1984⟩,⟨(R (R Z2782 u120 120) u126 126),Z7077,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3322,(R Z7321 u16 16),(R u1 Z40 1)⟩,⟨Z772,(R (R Z4905 u78 78) u84 84),Z772,Z772⟩,⟨(R Z1439 u60 60),(R (R Z5810 u63 63) u127 127),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2204,Z6704,Z2204,Z2204⟩⟩,⟨⟨(R u65 Z226 65),Z3578,Z7424,(R u65 Z226 65)⟩,⟨Z1004,(R Z5068 u78 78),Z1004,Z1004⟩,⟨(R u30 Z1626 30),Z6094,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6829,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R Z375 u16 16),Z3832,Z7559,(R Z375 u16 16)⟩,⟨(R u23 Z1157 23),Z5236,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1874,(R Z6280 u16 16),Z1874,Z1874⟩,⟨(R u113 Z2555 113),Z6959,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4520,Z7754,(R u43 Z519 43)⟩,⟨Z1317,(R (R Z5480 u63 63) u127 127),Z1317,Z1317⟩,⟨Z2029,Z6456,Z2029,Z2029⟩,⟨(R u56 Z2846 56),Z7146,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨Z87,Z3380,(R Z7340 u16 16),Z87⟩,⟨(R Z825 u78 78),(R Z4941 u84 84),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1503,Z5970,Z1503,Z1503⟩,⟨(R u107 Z2234 107),Z6744,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z267,Z3633,Z7451,Z267⟩,⟨(R Z1091 u87 87),(R Z5115 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6138,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6871,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z392,Z4056,Z7618,Z392⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z5297 u63 63) u127 127),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1890,Z6322,Z1890,Z1890⟩,⟨(R u113 Z2617 113),Z6987,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z579,(R (R Z4672 u63 63) u127 127),Z7828,Z579⟩,⟨Z1347,Z5612,Z1347,Z1347⟩,⟨Z2056,Z6510,Z2056,Z2056⟩,⟨(R u113 Z2937 113),(R Z7178 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3437,(R Z7371 u16 16),(R u65 Z130 65)⟩,⟨Z907,(R (R Z4990 u63 63) u127 127),Z907,Z907⟩,⟨(R u62 (R u30 Z1526 30) 62),Z6014,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6776 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨(R Z297 u78 78),Z3707,Z7489,(R Z297 u78 78)⟩,⟨Z1108,(R Z5141 u78 78),Z1108,Z1108⟩,⟨Z1775,Z6190,Z1775,Z1775⟩,⟨(R u49 Z2502 49),(R Z6901 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4151 u78 78),Z7647,(R u65 Z434 65)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5364 u84 84),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z1964,Z6364,Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z7029,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z612,(R Z4768 u84 84),Z612,Z612⟩,⟨Z1382,(R (R Z5671 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2080,Z6606,Z2080,Z2080⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7234,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3151 109),(R Z7305 u16 16),(R u65 Z27 65)⟩,⟨(R u30 Z691 30),Z4859,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1412,Z5763,Z1412,Z1412⟩,⟨Z2173,Z6661,Z2173,Z2173⟩⟩,⟨⟨(R Z191 u84 84),Z3510,Z7403,(R Z191 u84 84)⟩,⟨Z992,Z5029,Z992,Z992⟩,⟨(R u23 Z1589 23),Z6070,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2319 109),Z6808,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z352 u87 87),Z3769,Z7528,(R Z352 u87 87)⟩,⟨Z1144,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1144,Z1144⟩,⟨Z1853,(R Z6254 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2526 49),Z6936,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z499,Z4432,Z7680,Z499⟩,⟨Z1301,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1301,Z1301⟩,⟨Z1988,Z6428,Z1988,Z1988⟩,⟨Z2787,Z7095,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,(R Z7326 u16 16),(R u1 Z44 1)⟩,⟨Z776,(R Z4910 u78 78),Z776,Z776⟩,⟨Z1445,(R (R Z5842 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u43 Z2213 43),Z6718,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3598,Z7429,(R u65 Z233 65)⟩,⟨Z1008,(R (R Z5077 u78 78) u84 84),Z1008,Z1008⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6108 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2336 45),Z6843,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z380,Z3861,Z7568,Z380⟩,⟨(R u23 Z1161 23),Z5248,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1878,Z6294,Z1878,Z1878⟩,⟨Z2574,Z6966,Z2574,Z2574⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4551 u63 63) u127 127),Z7759,(R u43 Z531 43)⟩,⟨Z1321,Z5494,Z1321,Z1321⟩,⟨Z2043,Z6470,Z2043,Z2043⟩,⟨(R u56 Z2853 56),Z7154,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3395,(R Z7347 u16 16),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4946 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1507,Z5980,Z1507,Z1507⟩,⟨(R u107 Z2238 107),Z6759,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z271,Z3641,Z7465,Z271⟩,⟨Z1096,(R Z5119 u78 78),Z1096,Z1096⟩,⟨Z1742,Z6150,Z1742,Z1742⟩,⟨(R Z2457 u16 16),Z6876,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z396,(R (R Z4128 u78 78) u84 84),Z7623,Z396⟩,⟨(R u23 Z1209 23),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u109 Z1925 109),Z6332,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2640 56),Z6997,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4735 u84 84),Z7837,(R Z590 u16 16)⟩,⟨(R Z1354 u94 94),(R (R Z5637 u63 63) u127 127),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u56 Z2061 56),Z6526,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u62 Z2963 62),(R Z7184 u16 16),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨Z159,Z3454,(R Z7375 u16 16),Z159⟩,⟨(R Z930 u84 84),Z4995,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u30 Z1531 30),Z6034,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2275 107),Z6781,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u23 Z308 23),Z3715,Z7499,(R u23 Z308 23)⟩,⟨(R u30 Z1112 30),(R Z5149 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1779,Z6206,Z1779,Z1779⟩,⟨(R u113 Z2508 113),Z6913,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4172 u78 78),Z7661,(R u65 Z449 65)⟩,⟨Z1254,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1254,Z1254⟩,⟨Z1968,Z6378,Z1968,Z1968⟩,⟨(R u113 Z2725 113),(R Z7053 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z616,(R Z4788 u84 84),Z616,Z616⟩,⟨Z1389,(R (R Z5697 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2088,Z6616,Z2088,Z2088⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7274,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40375 ok40375)
