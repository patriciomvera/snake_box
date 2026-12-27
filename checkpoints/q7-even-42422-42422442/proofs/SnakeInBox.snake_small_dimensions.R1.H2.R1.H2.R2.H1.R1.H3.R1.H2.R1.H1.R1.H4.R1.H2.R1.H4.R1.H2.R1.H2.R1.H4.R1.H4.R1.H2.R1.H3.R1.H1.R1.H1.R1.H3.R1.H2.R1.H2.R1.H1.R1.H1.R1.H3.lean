import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s14366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 846766899831537684) (lf 57349) (lf 57349)) (lf 16913006781) (lf 15906726059) (lf 136352328081528)) (node (node (lf 9887797121270128132100) (lf 1062977066146562152) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 8707854107422429315212) (lf 68727329169461) (lf 2080960)) (node (node (lf 1351843) (lf 9002812845468741419056) (lf 1351843) (lf 1351843)) (lf 2023575) (lf 1139544861982818492) (lf 123157516910636)) (node (lf 7449485355) (lf 942183) (lf 3252619) (lf 81373255860236))) (node (node (node (lf 1089541) (lf 9002812830075578630164) (lf 1089541) (lf 1089541)) (lf 97926681115943859833552900) (lf 1135039063399416036) (lf 15033171996)) (node (node (lf 12013723795) (lf 8707655926492527198244) (lf 12013723795) (lf 12013723795)) (lf 53331750395977) (lf 9298276040563618513108) (lf 17047388244)) (node (node (lf 8486322021408760414342) (lf 1062947375842525234) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1777865) (lf 3293461) (lf 1008918479602712652)) (node (lf 12886352040) (lf 7315726437) (lf 13087703092) (lf 8707601870102859120652))) (node (node (node (lf 13221666949) (lf 11007164452) (lf 13221666949) (lf 13221666949)) (lf 128106595131529) (lf 62129856946281) (lf 109962437656616)) (node (node (lf 1499287) (lf 114360215797796) (lf 1499287) (lf 1499287)) (lf 1080987069898670284) (lf 2039929) (lf 1080976068271767580)) (node (node (lf 97318121824421) (lf 15570796648) (lf 97318121824421) (lf 97318121824421)) (lf 8389402717) (lf 3227973) (lf 8855446074954330406990)) (node (lf 64325255864371) (lf 16443547813) (lf 13086588956) (lf 846773496364531724))) (node (node (node (lf 11342520453) (lf 936846589766008882) (lf 11342520453) (lf 11342520453)) (lf 59928820162573) (lf 132507192074417) (lf 1573046)) (node (node (lf 10671579275) (lf 9002812842170206535722) (lf 10671579275) (lf 10671579275)) (lf 9002984002601856041108) (lf 16980599019) (lf 136352328040568)) (node (lf 15704875170) (lf 1843423) (lf 3440993) (lf 950373883738456132)) (node (lf 134702322458773) (lf 108807751488355205353373736) (lf 131954482479148) (lf 127552744914956)))) (node (node (node (node (lf 1204357) (lf 6567806583544469602324) (lf 1204357) (lf 1204357)) (lf 12953551024) (lf 16846250155) (lf 1080976073842098252)) (node (node (lf 13691363466) (lf 16375873652) (lf 13691363466) (lf 13691363466)) (lf 8781650092566125297862) (lf 136905641320661) (lf 131954818023496)) (node (node (lf 29140078370853) (lf 11811618864) (lf 29140078370853) (lf 29140078370853)) (lf 8120901717) (lf 140204243271902) (lf 954868686199095348)) (node (lf 2886000655) (lf 1876163) (lf 3187075) (lf 792721504743063564))) (node (node (node (lf 4630585349) (lf 9932570644) (lf 4630585349) (lf 4630585349)) (lf 8412670172896167502018) (lf 1135039063399366860) (lf 1294380)) (node (node (lf 46732801187861) (lf 846774597486788644) (lf 46732801187861) (lf 46732801187861)) (lf 114912858317001) (lf 9298262528114529304756) (lf 136355548954736)) (node (node (lf 31338833174565) (lf 12617924658) (lf 31338833174565) (lf 31338833174565)) (lf 104576584825608356753915930) (lf 3490077) (lf 1135023667215827028)) (node (lf 1466419) (lf 7852630117) (lf 1597632) (lf 8560036924712169029644))) (node (node (node (lf 2617319431) (lf 792727003643379754) (lf 2617319431) (lf 2617319431)) (lf 8560262138234951729288) (lf 62129856913457) (lf 13422362668)) (node (node (lf 10805764233) (lf 96768163708966) (lf 10805764233) (lf 10805764233)) (lf 1745107) (lf 13872496542763149099064) (lf 123155906297900)) (node (node (lf 128104984289447) (lf 134153572876356) (lf 128104984289447) (lf 128104984289447)) (lf 6241820701) (lf 3424585) (lf 950367282910494732)) (node (lf 31339638464533) (lf 16040927463) (lf 131954482479132) (lf 8707664920497642422284))) (node (node (node (lf 1006739467) (lf 114359947362360) (lf 1006739467) (lf 1006739467)) (lf 114912724082885) (lf 1085498367919587536) (lf 15033876576)) (node (node (lf 999887088878043286) (lf 11408965674) (lf 999887088878043286) (lf 999887088878043286)) (lf 1777875) (lf 1711436586065756268) (lf 1008922875367522388)) (node (lf 26941055131685) (lf 1843297) (lf 3539297) (lf 6124949611188743929864)) (node (lf 1098981675319459988) (lf 136905372803301) (lf 100067639058484) (lf 765699907113009166)))) (node (node (node (node (lf 1204359) (lf 9002776801278559600660) (lf 1204359) (lf 1204359)) (lf 565315) (lf 68727060930605) (lf 1135030264486920288)) (node (node (lf 113810124955783) (lf 846770199440212004) (lf 113810124955783) (lf 113810124955783)) (lf 8781650092016033906830) (lf 139104933028053) (lf 123158993305676)) (node (node (lf 1026919682362613922) (lf 8707800048277673082928) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 15101272277) (lf 3178761) (lf 7822320306140008218676)) (node (lf 7449436175) (lf 1892547) (lf 3441021) (lf 1062937482385784844))) (node (node (node (lf 9463472261) (lf 134150351650836) (lf 9463472261) (lf 9463472261)) (lf 8412670172895966150788) (lf 140203907735759) (lf 13691502668)) (node (node (lf 14295408787) (lf 103365099323428) (lf 14295408787) (lf 14295408787)) (lf 132505178595529) (lf 16712130791) (lf 17047683192)) (node (node (lf 57727112241161) (lf 134153036005432) (lf 57727112241161) (lf 57727112241161)) (lf 2056415) (lf 3326245) (lf 8265060189303468556360)) (node (lf 819754100241744018) (lf 15906709733) (lf 16644333688) (lf 846770197829599244))) (node (node (node (lf 11208417415) (lf 882798996190953514) (lf 11208417415) (lf 11208417415)) (lf 13893214411) (lf 62129722499121) (lf 16643981356)) (node (node (lf 972865490509791368) (lf 792726996664057898) (lf 972865490509791368) (lf 972865490509791368)) (lf 1744981) (lf 136905708437720) (lf 100067639017524)) (node (node (lf 128104447385737) (lf 129756331606096) (lf 128104447385737) (lf 128104447385737)) (lf 15101305045) (lf 3391829) (lf 1004399484933111844)) (node (lf 103915996995749) (lf 16040911015) (lf 13087719582) (lf 9395699724))) (node (node (node (lf 13624254603) (lf 107764757299268) (lf 13624254603) (lf 13624254603)) (lf 130306155323533) (lf 16443662515) (lf 13423345736)) (node (node (lf 12953329823) (lf 1098981674580869162) (lf 12953329823) (lf 12953329823)) (lf 1777815) (lf 1711436585663037532) (lf 1117024659587399792)) (node (lf 59926403964965) (lf 1585320401457348688) (lf 3342697) (lf 10738532360)) (node (lf 1107986125593821334) (lf 136905372803241) (lf 1116999922052169780) (lf 801728704534691860)))) (node (node (node (node (lf 1335435) (lf 9002803822876323872788) (lf 1335435) (lf 1335435)) (lf 1613893) (lf 139104396091627) (lf 1294364)) (node (node (lf 113260302033030) (lf 93469494558756) (lf 113260302033030) (lf 113260302033030)) (lf 62127843434573) (lf 139104664461525) (lf 17047322700)) (node (node (lf 10847144904496058220550) (lf 8781713125362212110384) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 15101272265) (lf 3244301) (lf 112163072426060)) (node (lf 3288703017) (lf 1990851) (lf 1597468) (lf 6567779557548658819084))) (node (node (node (lf 10000375941) (lf 90170691354660) (lf 10000375941) (lf 10000375941)) (lf 57729259970569) (lf 1080995317913796814) (lf 16912728188)) (node (node (lf 954862087049461892) (lf 1062952877159186468) (lf 954862087049461892) (lf 954862087049461892)) (lf 132506252353737) (lf 17114783975) (lf 123155906297884)) (node (node (lf 57728185999397) (lf 16375513144) (lf 57728185999397) (lf 57728185999397)) (lf 2056347) (lf 3359035) (lf 8855446071655795523656)) (node (lf 1089971177395601554) (lf 16443613413) (lf 2080963) (lf 8707628891700623392780))) (node (node (node (lf 9740205152082650513412) (lf 11409817642) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 15772246155) (lf 132507192107241) (lf 123157382692916)) (node (node (lf 118757994430600) (lf 96768432144426) (lf 118757994430600) (lf 118757994430600)) (lf 134704470204565) (lf 2056315) (lf 109963377885256)) (node (lf 1044928033423917192) (lf 16980353237) (lf 3359067) (lf 1062972119552196658)) (node (lf 134702322573461) (lf 66528037642281) (lf 12215148588) (lf 12617613324))) (node (node (node (lf 13624500363) (lf 1540256) (lf 13624500363) (lf 13624500363)) (lf 8707854109071898132676) (lf 2007157) (lf 15033958496)) (node (node (lf 123158188531870) (lf 129753781469226) (lf 123158188531870) (lf 123158188531870)) (lf 2023647) (lf 1139548161054703836) (lf 918839888374759464)) (node (lf 59926672416781) (lf 1013431976714764448) (lf 3457393) (lf 12617580552)) (node (lf 1414197356559417370) (lf 9150666052579047833768) (lf 123157517459552) (lf 10738630676))))) (node (node (node (node (node (lf 155655) (lf 9002749779680795328532) (lf 155655) (lf 155655)) (lf 16912982196) (lf 16846282987) (lf 136352529645688)) (node (node (lf 9463480452) (lf 15570567272) (lf 9463480452) (lf 9463480452)) (lf 8707854109071898083468) (lf 112434528969722038816768052) (lf 112163608428616)) (node (node (lf 1368227) (lf 97868346441776) (lf 1368227) (lf 1368227)) (lf 9076798002143725928598) (lf 1148555360443678942) (lf 17047142444)) (node (lf 3288653839) (lf 1892581) (lf 3408249) (lf 738678309214519308))) (node (node (node (lf 872488965) (lf 103364025581588) (lf 872488965) (lf 872488965)) (lf 117111747322053) (lf 1080994218402152652) (lf 16643981340)) (node (node (lf 12013756563) (lf 9002803831672416895012) (lf 12013756563) (lf 12013756563)) (lf 62127843418185) (lf 9298276040563618513076) (lf 131956428636256)) (node (node (lf 1035927981061849222) (lf 1098976173398360114) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 2040025) (lf 3326229) (lf 1135019269169315916)) (node (lf 16107577512) (lf 7852597349) (lf 1491107) (lf 9002749775282748817420))) (node (node (node (lf 13221798021) (lf 765703206855852070) (lf 13221798021) (lf 13221798021)) (lf 8560262142083443769540) (lf 62129856946257) (lf 113260972589096)) (node (node (lf 10671546515) (lf 9003074047650059616292) (lf 10671546515) (lf 10671546515)) (lf 1080987069898670280) (lf 66528306077753) (lf 139649252311080)) (node (node (lf 92919941079177) (lf 15839232108) (lf 92919941079177) (lf 92919941079177)) (lf 6510321693) (lf 3260741) (lf 9298276037806919712880)) (node (lf 29140480991253) (lf 15369543845) (lf 12215148572) (lf 8707655913298387664908))) (node (node (node (lf 13490004101) (lf 1062947379332612146) (lf 13490004101) (lf 13490004101)) (lf 59928551661581) (lf 132507191877809) (lf 13423263816)) (node (node (lf 1279072873654468628) (lf 97867943788586) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 9003002017000365523092) (lf 17114816755) (lf 1117002669354844232)) (node (lf 128654337392778) (lf 1827023) (lf 3473761) (lf 1062965523690389572)) (node (lf 846776247694688404) (lf 136905372803303) (lf 136350381572140) (lf 129751768203276)))) (node (node (node (node (lf 1335429) (lf 765693304271880212) (lf 1335429) (lf 1335429)) (lf 12953551008) (lf 15772246187) (lf 1135019269370642508)) (node (node (lf 112159649513604) (lf 91270471270436) (lf 112159649513604) (lf 112159649513604)) (lf 8191291231262545068174) (lf 136905641320629) (lf 136352864600136)) (node (node (lf 88255274378863047984037892) (lf 1062952877964492848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6510288969) (lf 3285391) (lf 1008911881727639604)) (node (lf 7449436199) (lf 1876131) (lf 3219847) (lf 103364831576076))) (node (node (node (lf 2483134469) (lf 1098981673104474132) (lf 2483134469) (lf 2483134469)) (lf 7822338331541218279556) (lf 1957999) (lf 12080889908)) (node (node (lf 10182981059645083369476) (lf 8707664933691781955620) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 123709085573325) (lf 9298276040562678857908) (lf 138554572243056)) (node (node (lf 57727112241189) (lf 9003074055346641010738) (lf 57727112241189) (lf 57727112241189)) (lf 1810635) (lf 3522845) (lf 1117015865776078944)) (node (lf 11289920812058490978322) (lf 7315693637) (lf 14228414548) (lf 6494019602851450667020))) (node (node (node (lf 9597689991) (lf 801734202898137130) (lf 9597689991) (lf 9597689991)) (lf 8560262142083443769480) (lf 62129856716849) (lf 13690830892)) (node (node (lf 10805747849) (lf 11140530214) (lf 10805747849) (lf 10805747849)) (lf 1728707) (lf 136905775554793) (lf 131951999451180)) (node (node (lf 128104447402121) (lf 8707908152260916215888) (lf 128104447402121) (lf 128104447402121)) (lf 8389369933) (lf 3457353) (lf 950373879980359692)) (node (lf 64325255864357) (lf 16577798375) (lf 138551552344092) (lf 97865930522636))) (node (node (node (lf 9597722763) (lf 129753110380600) (lf 9597722763) (lf 9597722763)) (lf 130305886871693) (lf 1085498367919587504) (lf 16107618416)) (node (node (lf 999887088878043278) (lf 882808892466692138) (lf 999887088878043278) (lf 999887088878043278)) (lf 1827033) (lf 1711436586065756252) (lf 1117009266424610900)) (node (lf 26941055131661) (lf 12986944728738600517712) (lf 3178857) (lf 6272523563778688778248)) (node (lf 100617260679318) (lf 136904835899593) (lf 107214598996020) (lf 12617629710)))) (node (node (node (node (lf 1335431) (lf 6567833605142233874452) (lf 1335431) (lf 1335431)) (lf 1614019) (lf 62129722466349) (lf 139653010710624)) (node (node (lf 86871016292486) (lf 7674611236765148987428) (lf 86871016292486) (lf 86871016292486)) (lf 1712209) (lf 136905641205973) (lf 131955086458956)) (node (node (lf 1026913085091496068) (lf 8781587024572645507120) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 14564368585) (lf 3211529) (lf 1144024268595068980)) (node (lf 909351) (lf 1990891) (lf 3506557) (lf 10738565132))) (node (node (node (lf 10000343173) (lf 765702107344224292) (lf 10000343173) (lf 10000343173)) (lf 13893181639) (lf 140203773485263) (lf 14228373588)) (node (node (lf 12147925125) (lf 1062939679261130788) (lf 12147925125) (lf 12147925125)) (lf 132506252353743) (lf 16712130743) (lf 17047715964)) (node (node (lf 31339370061861) (lf 1540152) (lf 31339370061861) (lf 31339370061861)) (lf 2056403) (lf 3162407) (lf 8855355999663247949896)) (node (lf 1089971177462849698) (lf 16443580645) (lf 16644595832) (lf 7231889365801174908940))) (node (node (node (lf 13356032135) (lf 1044928582776586282) (lf 13356032135) (lf 13356032135)) (lf 15772262603) (lf 62129454063665) (lf 16912449580)) (node (node (lf 118757994446996) (lf 846773498377797674) (lf 118757994446996) (lf 118757994446996)) (lf 64327135043605) (lf 1121531563521933528) (lf 954862087652933684)) (node (node (lf 128104984289417) (lf 8781713156148537688168) (lf 128104984289417) (lf 128104984289417)) (lf 15101305037) (lf 3424597) (lf 1062972118612672548)) (node (lf 103915996995733) (lf 16577781927) (lf 123156242350176) (lf 936852085981970444))) (node (node (node (lf 10403045515) (lf 127555966599272) (lf 10403045515) (lf 10403045515)) (lf 121509793800333) (lf 16577880243) (lf 13691781196)) (node (node (lf 15100813471) (lf 12617859114) (lf 15100813471) (lf 15100813471)) (lf 1728711) (lf 139105067245757) (lf 1135043456143425656)) (node (lf 59926403964941) (lf 123709622460577) (lf 3178861) (lf 90169080578056)) (node (lf 135252212498582) (lf 136904835670185) (lf 1135014320561684532) (lf 87970862792724)))) (node (node (node (node (lf 1597579) (lf 96766955749396) (lf 1597579) (lf 1597579)) (lf 46734412161093) (lf 139104396091621) (lf 360476)) (node (node (lf 3422724115) (lf 6567833613938326896676) (lf 3422724115) (lf 3422724115)) (lf 53331750412361) (lf 139104664461493) (lf 123159127523406)) (node (node (lf 819747502366670982) (lf 9003074054247129382960) (lf 819747502366670982) (lf 819747502366670982)) (lf 16711950553) (lf 3293453) (lf 116561118937172)) (node (lf 7583703085) (lf 1990819) (lf 1335454) (lf 738667308461096972))) (node (node (node (lf 11074117765) (lf 936838893184614436) (lf 11074117765) (lf 11074117765)) (lf 57729796874249) (lf 1144046262788374734) (lf 2080926)) (node (node (lf 1237139) (lf 1098981674178215972) (lf 1237139) (lf 1237139)) (lf 8855446076609906966728) (lf 17114783927) (lf 136350046027804)) (node (node (lf 57727112224777) (lf 13154877508) (lf 57727112224777) (lf 57727112224777)) (lf 9224371956932425629850) (lf 3350935) (lf 8265069198701746569292)) (node (lf 1482805) (lf 15906676933) (lf 10940039196) (lf 93467883945996))) (node (node (node (lf 9740205152082650513412) (lf 1062946279820984368) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1679437) (lf 132507192107217) (lf 136351522422836)) (node (node (lf 1269787) (lf 801734195918815274) (lf 1269787) (lf 1269787)) (lf 9003002018649834406084) (lf 1024123) (lf 123157517418592)) (node (lf 1044931881915941000) (lf 16980353229) (lf 3318163) (lf 129757338239032)) (node (lf 103915996881045) (lf 108807456308923179341512744) (lf 112163272884268) (lf 8707745985290935238668))) (node (node (node (lf 7453250302387237781643) (lf 1062957274937262148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8117504253868195217548) (lf 68727597867093) (lf 16107700336)) (node (node (lf 303139) (lf 134151828045866) (lf 303139) (lf 303139)) (lf 1826967) (lf 1139548161054703804) (lf 1080969474960392232)) (node (lf 59926403915789) (lf 1013431976714698912) (lf 3482023) (lf 6272559594774731063308)) (node (lf 139101174472885) (lf 9150666052578913616040) (lf 123158390030432) (lf 6493992585651732906004))))) (node (node (node (node (node (lf 1106053) (lf 90169885884436) (lf 1106053) (lf 1106053)) (lf 106115557105825) (lf 16040943819) (lf 138551552901244)) (node (node (lf 112159649513604) (lf 1099008062188847212) (lf 112159649513604) (lf 112159649513604)) (lf 61028331806735) (lf 112434676543674628493180980) (lf 113263120072776)) (node (node (lf 1400995) (lf 1062946276330897456) (lf 1400995) (lf 1400995)) (lf 6510288981) (lf 140204511772894) (lf 1117015860944044076)) (node (lf 7449485327) (lf 1925349) (lf 3424633) (lf 747685508469276684))) (node (node (node (lf 1409359877) (lf 1062930883168108564) (lf 1409359877) (lf 1409359877)) (lf 125908377247941) (lf 1135039063399416012) (lf 16912449564)) (node (node (lf 7748434236364146507923) (lf 96768029491236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62128917192781) (lf 9298276040563618382004) (lf 136354475212896)) (node (node (lf 1384489) (lf 11945836594) (lf 1384489) (lf 1384489)) (lf 1007709) (lf 3391773) (lf 1008922877649223764)) (node (lf 16107700401) (lf 7047258181) (lf 1597622) (lf 90169349013516))) (node (node (node (lf 1105927) (lf 103365234393126) (lf 1105927) (lf 1105927)) (lf 7969930299079227113608) (lf 62129856946225) (lf 1490988)) (node (node (lf 12282224791) (lf 129753378816036) (lf 12282224791) (lf 12282224791)) (lf 1080987069898653896) (lf 13872496543863466164312) (lf 12215107628)) (node (node (lf 128104447402149) (lf 15973449838) (lf 128104447402149) (lf 128104447402149)) (lf 6241820749) (lf 3293509) (lf 1144052860461219960)) (node (lf 64324987412517) (lf 7449944167) (lf 13087719452) (lf 96766418878476))) (node (node (node (lf 13490266249) (lf 11946688562) (lf 13490266249) (lf 13490266249)) (lf 100344827939109294114947084) (lf 132507057856689) (lf 13691699276)) (node (node (lf 1279072873654468620) (lf 1062942977796014122) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 974937) (lf 17114816747) (lf 1135017067864358984)) (node (lf 128654337392778) (lf 2089183) (lf 3490145) (lf 1062965524495695952)) (node (lf 1098981675319574692) (lf 136904835915977) (lf 136352529055788) (lf 130851279847436)))) (node (node (node (node (lf 1597573) (lf 846770198366470164) (lf 1597573) (lf 1597573)) (lf 12953452704) (lf 1941613) (lf 1117009268907638868)) (node (node (lf 13691363460) (lf 6494019616045590200356) (lf 13691363460) (lf 13691363460)) (lf 8781650092566125297806) (lf 139104664576181) (lf 17047289928)) (node (node (lf 125906229469349) (lf 12617908272) (lf 125906229469349) (lf 125906229469349)) (lf 8120967257) (lf 3318163) (lf 1116998272784728116)) (node (lf 352271) (lf 1925351) (lf 3391869) (lf 882793497290637324))) (node (node (node (lf 4630618117) (lf 9003074038853966594068) (lf 4630618117) (lf 4630618117)) (lf 8412634141899923931268) (lf 140203907735787) (lf 1491102)) (node (node (lf 83418980840616371454885892) (lf 9002812838871671652388) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132505178595533) (lf 16712130803) (lf 17047617648)) (node (node (lf 31339370061863) (lf 129754318340146) (lf 31339370061863) (lf 31339370061863)) (lf 2056413) (lf 3227941) (lf 1135043458425127032)) (node (lf 100617462112403) (lf 7315693605) (lf 14228676692) (lf 6567806579146423091212))) (node (node (node (lf 11208302727) (lf 93469226237994) (lf 11208302727) (lf 11208302727)) (lf 8560262142083443753096) (lf 62129722695761) (lf 15033172012)) (node (node (lf 14563942537) (lf 12617826342) (lf 14563942537) (lf 14563942537)) (lf 1990867) (lf 1121531563521933528) (lf 136350046027820)) (node (node (lf 97318121808009) (lf 8781695128555888640080) (lf 97318121808009) (lf 97318121808009)) (lf 6241755165) (lf 3375437) (lf 1062965519932293132)) (node (lf 64325255864341) (lf 15638257863) (lf 17047248924) (lf 1062926485121597452))) (node (node (node (lf 10403029131) (lf 134151156957240) (lf 10403029131) (lf 10403029131)) (lf 121510062301381) (lf 7852679219) (lf 16644489336)) (node (node (lf 999887088878010510) (lf 936852087995236394) (lf 999887088878010510) (lf 999887088878010510)) (lf 1777863) (lf 1711436586065690716) (lf 1135023664934125652)) (node (lf 59926672416811) (lf 12986944728738600517712) (lf 3211625) (lf 765699906710355976)) (node (lf 135252212596902) (lf 136904835899561) (lf 954870335466537012) (lf 738678309751390228)))) (node (node (node (node (lf 1597575) (lf 792714902036152340) (lf 1597575) (lf 1597575)) (lf 1630403) (lf 68726792233005) (lf 1135039060579942512)) (node (node (lf 113259295359110) (lf 8707628904894762926116) (lf 113259295359110) (lf 113259295359110)) (lf 44535523156041) (lf 136905641205941) (lf 136353133035596)) (node (node (lf 8412526037914533249156) (lf 8707908134668730171440) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16711885013) (lf 3293449) (lf 1144037462734798900)) (node (lf 7449403407) (lf 1925315) (lf 3539325) (lf 6272631652368769122316))) (node (node (node (lf 11074084997) (lf 792723705108496420) (lf 11074084997) (lf 11074084997)) (lf 15503794375) (lf 140203773452495) (lf 15033679968)) (node (node (lf 14295408773) (lf 1098968476816965668) (lf 14295408773) (lf 14295408773)) (lf 123709085556937) (lf 17114783987) (lf 10603560988)) (node (node (lf 26940786647049) (lf 1099008059235991608) (lf 26940786647049) (lf 26940786647049)) (lf 2056395) (lf 3326247) (lf 8265069196502723313736)) (node (lf 8929043885775664726162) (lf 15638241477) (lf 16912769148) (lf 7674611223571009454092))) (node (node (node (lf 7305658333200028598407) (lf 1062942981286101034) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 13758980235) (lf 13577312605488242360368) (lf 2080812)) (node (node (lf 118757323341960) (lf 8707655929791062081578) (lf 118757323341960) (lf 118757323341960)) (lf 102762974726248130400632900) (lf 136905708339416) (lf 1116991674238566452)) (node (node (lf 792726454291169416) (lf 134156257230956) (lf 792726454291169416) (lf 792726454291169416)) (lf 16980386013) (lf 3473749) (lf 1004400585250062384)) (node (lf 134702859460787) (lf 15503777959) (lf 123158389833824) (lf 1062952875548573708))) (node (node (node (lf 11476787339) (lf 129754989854828) (lf 11476787339) (lf 11476787339)) (lf 130305886822541) (lf 16846315699) (lf 13825998926)) (node (node (lf 123708011454623) (lf 8707800044979138199594) (lf 123708011454623) (lf 123708011454623)) (lf 2023635) (lf 139104664527037) (lf 105565331456040)) (node (lf 26941055082509) (lf 1013431976714764496) (lf 3244397) (lf 96766150443016)) (node (lf 66524279119913) (lf 9150666052579048063144) (lf 12886392995) (lf 1062937482922655764)))) (node (node (node (node (lf 1597587) (lf 801722101290909716) (lf 1597587) (lf 1597587)) (lf 97926681079912863791333380) (lf 139104396091597) (lf 1490972)) (node (node (lf 10403094675) (lf 792723698129174564) (lf 10403094675) (lf 10403094675)) (lf 62127843434569) (lf 139104664330421) (lf 131955220676686)) (node (node (lf 1035927981128999074) (lf 129754184122416) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1843417) (lf 3178773) (lf 123158188703840)) (node (lf 62125695672361) (lf 8929278100447367282850) (lf 1597598) (lf 846766899294666764))) (node (node (node (lf 13221601413) (lf 1062939682751217700) (lf 13221601413) (lf 13221601413)) (lf 99135754527527676485877828) (lf 1144046262788341966) (lf 11274649640)) (node (node (lf 1302679) (lf 12617809956) (lf 1302679) (lf 1302679)) (lf 1008921229322191048) (lf 16577781943) (lf 954862082686615580)) (node (node (lf 31339370061833) (lf 1062963873886077008) (lf 31339370061833) (lf 31339370061833)) (lf 6510321749) (lf 3547567) (lf 8855365009061525962828)) (node (lf 31339638579237) (lf 15906676901) (lf 13087522844) (lf 6567833600744187363340))) (node (node (node (lf 11342520455) (lf 11812470832) (lf 11342520455) (lf 11342520455)) (lf 59928820162629) (lf 132507192107185) (lf 138550545711156)) (node (node (lf 237595) (lf 846774597889441834) (lf 237595) (lf 237595)) (lf 8117540287063797563540) (lf 17114833147) (lf 136351656951928)) (node (lf 368683) (lf 794719) (lf 3375457) (lf 1728700)) (node (lf 134702859460773) (lf 108807751456828358694338600) (lf 123156241842220) (lf 8707800028486463782924))) (node (node (node (lf 1155085) (lf 13154648132) (lf 1155085) (lf 1155085)) (lf 8707800064226900869260) (lf 68727597867061) (lf 16644571256)) (node (node (lf 319523) (lf 801737494453698608) (lf 319523) (lf 319523)) (lf 2023623) (lf 1139548161054572732) (lf 139650863005736)) (node (lf 401451) (lf 1013431976446263456) (lf 3309941) (lf 6493920523659648335884)) (node (lf 12886450356) (lf 7315742763) (lf 112163072270412) (lf 6567779561946705330196))))) (node (node (node (node (node (lf 1138821) (lf 6494019607249497178132) (lf 1138821) (lf 1138821)) (lf 106115489988768) (lf 16040943787) (lf 1008918479804039244)) (node (node (lf 112159649513604) (lf 15839002732) (lf 112159649513604) (lf 112159649513604)) (lf 131405666967695) (lf 139104933028083) (lf 123158724870216)) (node (node (lf 1466531) (lf 1098975073886732336) (lf 1466531) (lf 1466531)) (lf 5973385289) (lf 140204511707358) (lf 139653009899564)) (node (lf 352295) (lf 1990885) (lf 3449251) (lf 765699906978791436))) (node (node (node (lf 2483101701) (lf 1098959680723943444) (lf 2483101701) (lf 2483101701)) (lf 117111747289221) (lf 1135037413930598604) (lf 2080796)) (node (node (lf 1220629) (lf 801730897383931940) (lf 1220629) (lf 1220629)) (lf 62128917192777) (lf 9150688575524852891828) (lf 17047486560)) (node (node (lf 26940786663461) (lf 936852088532107314) (lf 26940786663461) (lf 26940786663461)) (lf 1007643) (lf 3440925) (lf 1117009268706312276)) (node (lf 131954281685160) (lf 7047258149) (lf 1573027) (lf 747674507715854348))) (node (node (node (lf 1006706695) (lf 1062940782262845478) (lf 1006706695) (lf 1006706695)) (lf 8560226109437932765320) (lf 62129856913489) (lf 1572908)) (node (node (lf 10805764245) (lf 134151425392676) (lf 10805764245) (lf 10805764245)) (lf 696403) (lf 13872496543863466164280) (lf 112160789856300)) (node (node (lf 97318121824393) (lf 16376103028) (lf 97318121824393) (lf 97318121824393)) (lf 8389369941) (lf 3342661) (lf 1004392886252634124)) (node (lf 64324987412501) (lf 7047274535) (lf 123158389325852) (lf 846774595876175884))) (node (node (node (lf 900812293645844612) (lf 12617777208) (lf 900812293645844612) (lf 900812293645844612)) (lf 100344827939109294114897932) (lf 132507057660081) (lf 14228570196)) (node (node (lf 8191075032088930599054) (lf 1098971775351849002) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 974919) (lf 2072701) (lf 1117005967889727566)) (node (lf 128654337392778) (lf 1826975) (lf 3514795) (lf 720652915320127496)) (node (lf 1098981675319574676) (lf 136904835915945) (lf 138551552344108) (lf 134149814779916)))) (node (node (node (node (lf 1138823) (lf 8707628896098669903892) (lf 1138823) (lf 1138823)) (lf 106115489988768) (lf 68727060930637) (lf 1135023667417153620)) (node (node (lf 113810124955787) (lf 6567806592340562624548) (lf 113810124955787) (lf 113810124955787)) (lf 8781650092566125265038) (lf 139104933028069) (lf 113263388508236)) (node (node (lf 810740302977712260) (lf 8560226095687728234544) (lf 810740302977712260) (lf 810740302977712260)) (lf 8120901705) (lf 3350935) (lf 1135012671294242868)) (node (lf 909355) (lf 1990887) (lf 3416479) (lf 1044923083876270092))) (node (node (node (lf 4630683653) (lf 129752305074196) (lf 4630683653) (lf 4630683653)) (lf 8412670170696942895236) (lf 140203907735783) (lf 1573022)) (node (node (lf 12147925139) (lf 97867541135396) (lf 12147925139) (lf 12147925139)) (lf 123709085573321) (lf 17114800375) (lf 138555109113976)) (node (node (lf 57728185999399) (lf 134152364916786) (lf 57728185999399) (lf 57728185999399)) (lf 1810587) (lf 3309861) (lf 7600977402648716738632)) (node (lf 133602945179827) (lf 7852564549) (lf 15033983072) (lf 765688906225369100))) (node (node (node (lf 11208351879) (lf 103365502828586) (lf 11208351879) (lf 11208351879)) (lf 5302231115) (lf 62129722695729) (lf 16107044908)) (node (node (lf 87970997764232) (lf 6567833617236861780010) (lf 87970997764232) (lf 87970997764232)) (lf 1728659) (lf 136905708437736) (lf 17046945836)) (node (node (lf 128104984289445) (lf 8781713142954398154832) (lf 128104984289445) (lf 128104984289445)) (lf 8389369885) (lf 3457357) (lf 116012436684880)) (node (lf 64324987297813) (lf 15638257831) (lf 12215148702) (lf 1098955282677432332))) (node (node (node (lf 11476770955) (lf 1310776) (lf 11476770955) (lf 11476770955)) (lf 114912724033677) (lf 16846332147) (lf 2080950)) (node (node (lf 999886538786652302) (lf 1062952877561839658) (lf 999886538786652302) (lf 999886538786652302)) (lf 2023641) (lf 14020088513050675347548) (lf 1117015863494377568)) (node (lf 24741897609229) (lf 1585320401457348696) (lf 3309929) (lf 1062937482117349384)) (node (lf 135252212596886) (lf 136905372803273) (lf 1116991674574110772) (lf 765699907515662356)))) (node (node (node (node (lf 1204363) (lf 8707655917696434176020) (lf 1204363) (lf 1204363)) (lf 1663171) (lf 110016382146554406048989228) (lf 1135043458626453624)) (node (node (lf 113260302033034) (lf 9002776810074652622884) (lf 113260302033034) (lf 113260302033034)) (lf 53331750412365) (lf 136905641074869) (lf 138552156323916)) (node (node (lf 1026919682161262724) (lf 8781695110963702595632) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1777877) (lf 3326217) (lf 109964049170504)) (node (lf 1450033) (lf 1925283) (lf 3383707) (lf 6493992581253686394892))) (node (node (node (lf 13221568645) (lf 801730904363253796) (lf 13221568645) (lf 13221568645)) (lf 1646665) (lf 1144046262788374758) (lf 16644292728)) (node (node (lf 14295670933) (lf 11006312484) (lf 14295670933) (lf 14295670933)) (lf 132506252353741) (lf 16577880247) (lf 98966650126364)) (node (node (lf 31338833158153) (lf 15838576696) (lf 31338833158153) (lf 31338833158153)) (lf 1663131) (lf 3162419) (lf 8855365006862502707272)) (node (lf 1089970077883973778) (lf 15638241445) (lf 16913031292) (lf 8560054939110678544396))) (node (node (node (lf 1122313) (lf 1098971778305130538) (lf 1122313) (lf 1122313)) (lf 15772278987) (lf 13577312604388730732592) (lf 12886376500)) (node (node (lf 118757994446984) (lf 9002803834970951778346) (lf 118757994446984) (lf 118757994446984)) (lf 102762974726248130400632852) (lf 136905574121688) (lf 1135006072748081204)) (node (lf 1044931881915957412) (lf 14832804045) (lf 3490133) (lf 122607358115888)) (node (lf 134702322573477) (lf 66528037642313) (lf 107215269986344) (lf 1071960074803331084))) (node (node (node (lf 11476885643) (lf 134153036365940) (lf 11476885643) (lf 11476885643)) (lf 130306960629901) (lf 9224480056519836713138) (lf 14228652116)) (node (node (lf 15101075617) (lf 9003074050948594499626) (lf 15101075617) (lf 15101075617)) (lf 1728663) (lf 139104664395965) (lf 139650191917096)) (node (lf 59926672416805) (lf 8302034753247350751392) (lf 3342701) (lf 9127264264)) (node (lf 417835) (lf 8855486620552901755048) (lf 13087801526) (lf 1098966279941685268)))) (node (node (node (node (lf 7158066364012550996100) (lf 8707664924895688933396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 97926681115941660810297348) (lf 139104127590605) (lf 1572892)) (node (node (lf 12013707411) (lf 846773497975144484) (lf 12013707411) (lf 12013707411)) (lf 62128917192783) (lf 134705544077493) (lf 136353669906516)) (node (node (lf 1035920284480454790) (lf 134152230699056) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 16711885001) (lf 3277077) (lf 136352328237176)) (node (lf 132504104607913) (lf 1876069) (lf 12080930868) (lf 7674584201973245181964))) (node (node (node (lf 11074183301) (lf 1098968479770247204) (lf 11074183301) (lf 11074183301)) (lf 128107132035269) (lf 1974385) (lf 12886278184)) (node (node (lf 1237127) (lf 8707800041680603316260) (lf 1237127) (lf 1237127)) (lf 1080978823360118984) (lf 9372063017957968363702) (lf 17047142428)) (node (node (lf 57728185999369) (lf 13960183888) (lf 57728185999369) (lf 57728185999369)) (lf 6510321741) (lf 3195205) (lf 8855446073854818779212)) (node (lf 31339638579221) (lf 16443547845) (lf 10939105308) (lf 792710503989641228))) (node (node (node (lf 13490004103) (lf 103366039699506) (lf 13490004103) (lf 13490004103)) (lf 44535388872717) (lf 132507192074449) (lf 17047126068)) (node (node (lf 10671579283) (lf 8707664936990316838954) (lf 10671579283) (lf 10671579283)) (lf 9003002018649834406036) (lf 16980599027) (lf 17047142558)) (node (lf 11476942986) (lf 778319) (lf 3408225) (lf 1827004)) (node (lf 134702859460757) (lf 108807751488355205487591464) (lf 123158389325868) (lf 114358605185036))) (node (node (node (lf 42334217805837) (lf 13959954512) (lf 42334217805837) (lf 42334217805837)) (lf 8707854109071898132620) (lf 66528305913909) (lf 16913006716)) (node (node (lf 417827) (lf 8707664940288851722288) (lf 417827) (lf 417827)) (lf 1630359) (lf 1139548160517701820) (lf 1080962874132037676)) (node (lf 3288686607) (lf 843877) (lf 3342709) (lf 8707529812508821061644)) (node (lf 138551351550132) (lf 16040960235) (lf 123158390112352) (lf 738671706507608084))))))
set_option maxRecDepth 524288 in
private def p14366 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x45608081148453084c114422f842608ba23bc2cd08ed25860828960814b0b3c052411182020442089c1010225043e080810e8243040c09041238206048a0afc10502bd0dee1b0837a86f30d841bc437786c20dda1bac36106e9047e081811e823b040c08e411b8206046a171c2c905c50b7616482dc85c30b24170422b842608aa116c21304590a2e1b1828a86fb0d841be4a19820a05820b1c10502c50a361b1828c85130d8c144429186c60a42281c3650a05141e1b28506836f041c0db41b9820e06e20dac107036906c608381b08367041c0d9410b820e042a4e2c0c101b103b61b380ec81cf0d9c07340e986ce03a2075c36701d514161b285048a130d9428442b586320ad24c8c4dd13210fa625a89c486e7040c1b94079820a01e21f1c4d1099e0f8c25683e8942f08d41814a1589ba261220cc41913c522c61b182330605163e0e681cf1161154e2408552856b0d841a982b506ed16061b0831f05720df2292c34f13690dbe1a7835d0a4a0dba2a0c4170b021502292c55f0b1e14944dcc34f1371284e2408a128aa70b1c1a785528aaf155c2c9455389d602a42a9448b895e134426a848b1341284e1a7852694230d741b74a0f88f6283626d89a2941703cc0694a0986a60aac13c49f1816e27c24ebc10113ad15a605389c089c3138426f839c8a93161c2a4453d8ad226e4295c53d0a55265e1b08996940f12cc26a42b1862e0ac24c2c3671309281608081e48a4f02a42934a03895e134224ec1e51406079a16fc47905bd0ac624e82b0887b041421e42df85920d6416f4a03807e044a2abc5670aad059e082816694030d544f4c36101e627a24ffc2c7061202a423f834905ad0b6e16482da93170b244c545798af615e24cac2f113290f8e25883e3099927761ad84f885630b241ac89dc851f0ac414749fd859227724fdc47d134527e6128833a83db02a41a4847f0a4d07ae0f5830103d927de29485670b2527d626d847d09d527ce25d89e093e3030418b80d293c30d944f049ef814e038a4f6c2c708f60b5a4f5c36113d30c741bc49e7814e26e24f2c3171385268e1ae830d0682268a4f1c4b509720e7216fc31705bd278626e850493bf0c341a1836e93bb02dc16f436b86160a9c1b549db92b2007a1f4c3e9073a276620c84e109f1275e1db811093ab0d9c4e9804b01d9274e1b389af131a037c00f49d1896212b41ce49cf895e273619184d093970d9407483390a0927261438438938f1394271839c938b0b34271847693870b241ab82de93830b2416f42db84460b6a4dfc3b1084126f616482da8acb159c2b2498187fe11644c049bb813e06c24dcc0dd01c526de100887893430fa44d04527858e149a2c6c55f0b1e16344dac4db09d526ce216842f073926c619180d2935f0d9c06280e8933f0c8c4cf49ab86c226aa1f7c31f07de13524d6c35b083a13fa4d5c31506a20de24d2c361134926a64b284ea8b23163c2c645538b22154c16b49a78abe256a2a9c5870aa5269618d89968a4f0b5c2a985870a4e038a4d1c4eb06de25964b2858c934312bc1b283e3073a13942168502933f0304069499d8592124c4b4839c890f121c247839c933712cc26849998b1e14924cbc35506f1265618084d09327030425d81ee93230d94257850484b3096419d498f862a13424c6c0e101d1262e1ab822305b92626037843c87a70f541e98302930f101c21b498589761412051c393072e028c0db498387620fd24c0c3b1084525fe1e88436811b01dc19d40898112001c046497d863e0c0a141c3d1080e0a0c0914401880205824bcc10712f125ee1df84a286e70f3c0a4897285db0bb4177837292f3027c0ec869e92ef084413182208a8b156c2a2426b84d609dc19d497584220b4c10f496b820e0e341c98123002206e22c4c3b307ed15fe02082d90171143e020896a89af143c2bf44cf899e0bbc26b45818b0215d22a1c211075e0b4c1104537820200fc0ed81168a3f162429b4501849a15f227dc4fb065a1402118c2130461142e04d85430a16147c0554973809e047a214c101085115de28785768a67162429949718202010c1e181148d5f04041e08471022e00240da452182820404290811307060e143574521800a001c08f838d02c514361098043078608b2126c50d0a41000e07f812f049a000c0d546af823e0a0e007816284fb0a0c195827c8a37156c28d452d8202010c1e1811282cb16042964079881601e40b2469f88e206da214c3c108e206dc0048116884b10941c2842881330eec27c4097812e003c04c46858d0a25c415182950d391a164b8868905321a1232dc65b0d3e120435749718d1e1a4c14e86828a9701d40b3c40102cd0dce1b083730a060cd414443fb8af6152a1fcc3fb07060fe24b7c36106360de2147c363051d25b6037808292bf10240b140ef92be03bc070801e849b0f1c08c4247849a0bb4123496b84260b641df823092d31014201833a92cf0c8406a45518642035a1f0c55f07bf163c2a8437f87c20dfc1ef49658b1e157a154c36304660944154828a851f08cc147496388ea06da21ec40702cd10ee21e838d0875036619180d6819f036417880ce92c301dc0b2495f8186037c077441f883e0e724aec2fd05de0194124495b86ba0c1419e836e92b301b4038833a8217027c0da40fb81f6042a4abc0390109) (q (ReplayFast.packedGroup 6 0x1564f084b50336101402a801d0da227cc0dc8928880b04140cd810702021b4404c840513e6176204cc00b0032020a03dc3bb077e13ea02ac19b0412248c02a89e1097212d426e850700f6107c0448098880b22a446e816f0f8d02660cd807b077a0264125c667117907660f4809f0371026626e8a8b0a0d01ee368819b09ba141c4f984fb09360f0427e8a8b14ea223a02ac9e1096a137428389b300aa068a02ec05d00f61ec40b8879c80f705cc2d1405d8faa22e40b788ee80ab278425a89910336137428389e307fe13fc1ac84fb094e0d6c1aa832f136610d404c86d105fa0c0417789f305820154357814d029e092a02ac20b0112101c202805500f6078c059805c80f70224160840707fe076406a80650d0a19143e988ed02e624f202ec1e301e202bc04b807a80ab03c402e809700a90266368819b13c20bf417784dd0a0e27cc04c842d08660ffc44884ff14f225ac1aa835b009a082416081490497092c3428926813327844f184dd13c20bbc04c89f3033612e425a8669023a29e40a380050022230c0dc881a9187278418082ef01720352448c4b902391b4626e850703362a2c368481d80360034045481b821a126c0f242d7860a0b5a368c1f711e519b607880e88cd3066c10446678fb205bc479466581ee265a30ec3c10221169603f86648b4705ec44845278076043a27ec19b13c20bd417784dd13220d94044835b103a13f20cdc1fb13e629d454882050da2066c24cc903121207040df81bd123e206c53088a481330d6424c80991379066e548819b13e603dc33441ed81ba149a0cdc66d033627cc30e830d0da2278425a84dd0a0e27cc33585a50b4626cc06e8a8103da199a336c99113e619b20cdc9f303361912368c9f303f62a4407886d0912f225c461816d11451e8e3d188c302f2228a54ac8a50f4a05e44624a93910e05cc42c4a91924613742838a8b151f057442c4a8d91d206f444c496180f2101c4b0833a9517101c50c4a7380c2017400f492393e61912456c14d021d223e44788ad02e205bc3e448ad915605cc3cc488f91be223c0bd87ac9043005c05c481d92b229cc04147fd903a208445681cd0ff920860e581c910412076491881d039e229a544c30903d92a1e1de8110950b00e405c4a3587a228d2541c15d11e52a061ac841b093213e253fc5070a1212e44e3433f867e0db253ec03f05c529ee1c88395087129e609184b907a2140a53bc3b9094529d60d9847508e614124c5c313131529ce01c803d05b90bfe4f1850885e300ec52d406b80d60252124c2f105fe0922538c393094d030e06f80c301d1029606f80a4883f0ffc20f4a6f87b629b602c85150add291e018808489fb278426e84b509fa291c27f4a2394460de4535c2ef05e2272a511c32f065a288c28242b786a60ada4a4c21b129129a61c9842284cf0d1410d826694cf11f45064a658fce247c0ba88c6913f057c44f451982ca1462531c41509d9227e44f8a6514c6234a532c16902ea1ec2531c16f0f81227e44f889102d61e72530c03f14bf0f0408b46ff82ba1bfa1e5c3cd07960c0a52ec9471252071445e4a5b877a045a32ec47f0cb92966159837a856f0adc1bd49a781ba0d3c072495b89660fba29ec999134d0d261a4853d12b5295e1e7812294ab00ec0414a5388ca133a528c3c10941293e0cf8208940710c414444958966280c26a85050a121254526c3c9138d292e28285091406135427284e307920ecc1ce4a498076045a523c3b9094d29161f984d49487044c002811e826b04d44844435886a10cc1ce454f81c2023c073426785aa153c133425584aa0a02237c46f0945290605f806687c70d6424883e2947f01ac0414a3d8182035a51dc35713860b7423c82190479106620d841894730c0406943e386460f8a51bc32307e2135251ac04f024528ce261886a946312bc26a4a2f895e140a516c057019d0fb61f6839c94570c8c06a4231878608c2514c06512cd289e18080d68af70ffc2114319862215ea15cc31905720df2512c35312dd288e18080e8944312ec2814a1f87e60fb411649df89c20cea4eac039010511de25b81af08ed10f603a843c8ad311e42b443e184360f824e9c037045526761dc842087c30cf423d895b07c20b522a7c54f0aa901ee03d801e92ef0efc11644ab84a20a22252c4ab070e12922cbc31b06f90b5e1b683e105ad029606180a48b17137428344c58976141211ec23d0989161e1a8831106e90b9e02183c3022d08f6173823c8b0b1374281457b86a20de22b8c033006e0b72244c4891339122e191848a8a4f0d242934567818a274a2adc0c513a9142e0e0850a81df0d9c077435d86ba277a200c10308010a0e0828400843b0eac4bb41ab820a0a0a0b0c10302c103fe07f81aa8423084410e421f8422087a110c21104410b5e16382d685ab0b1c16a437186ba0dc2294c5670a5114fe2c5853e8a9f15ec2a745598b0e1612194c597065114e62cb85388a7714ec2b845478a76151a28ac55b0a290ca62ac832882330f1c07ec0fd02310dae1ae836a86db0d741b64a1d94320e4c0af8a1b802e06da16dc31306ae0b6a503c323140d26361b3898c9377041c4dd4543805e150a4b9c10312e5262608289888a9704142a5469f820e1a7a214c1d708511abe0eb86ae92bf04144af4963820e258a08bc101022d) (ReplayFast.packedGroup 6 0x29ec21d8439130a0e144e340e98a66147c07e838101fd028e2d082ef0aa2045405180f1017a03a42f585e900e5168607880bd1395154607880bd095e272a08ac0bd022a03c407485ef08af272c19ec2ef00e504561df85f080e7035c069804b006601ca06fc035076e0452068c2cf059202e2051c0f1017a26bc197833901c2037c07684b70206013c06885670aa2007c2d0803301ae27dc18e81ef036e1a7c051838f041a082c4c28197023e058c0cf820309f2103438a833d0dfe216219ec33d0d7a1c441a18456867b0cf422b87128b4303c44d780e101be02f407684b7009e040c0688567003e170c06781ef00c206dc1c789728acf0e6400681b70172170c0f740d1817a03c407689af01be12dc0278103065e03442d0856681a30c5c05a80d083c307844e44059808e008c02c49fd862e27f2251c4a911da128a534c1d114c206dc00b86ca8fff1ffc0e388b48813102450c4831906224e40e488c694c70b2416684a894c300240038163072606da528c0230742098c2fac2390421078e0f181e68aa303c4060855100c6156a264c5f507d7030425984c887cb0fac1f289c694770d044fc430f861e28ea24cc1bb093116361a0858d0689292e23884a894870f444c34a3989621352176c48105d9289e01f8116864b297c19281169447085c1098280836b0b3c16681b494230c544e1428b802a006c10a80930515078e52881e284fb28443384251850209f412882c2942f226446281730f492846153867a8e67041c3994a098cfe0ac433b405f80be259a276c96509d9103e128840f052127e626d841109d90b761b189f8844f089c16e4a038a7e15b24edc251055a280a22bc3d708ad0bde17b80bf13b50fa61f489b293ef0bbc51349ad89ba26b24f6c9c105c60c4c28644b5896a141216cc04105b127860bd885a92f70f0c117497785ba25dc4e0491b93de2702468c32d0a09160e1dd83b9137914a61a7841501ca27dc276432b881a1ebc0b9817911a108f623d823c81cb0d3403f80e4864b089417142fd80fa164c29489a685db1044192428985da10c4159832b065a0a2417e85028aab0c341a24347868e246a207c2f306750dde155837685b70cd419682db044611bc1dc8278868b0d0450842e585ba25ec4e0423d854608f20fac1f505c908f61a2821b07ae08f21fdc4bd142d08f6187823c8697030451442d58696298a11ec2d50aaa0f7c1fd858304790b961ec82e486eb103c209865285db10c41598a5905da0dd21cdc9b30a050a361a5828c87170e2c1cd84a293bf0e241c883f4897f0e441cc84bf0d3510de1c88215072a085c21b44b783e607ac25b81b68463010c118422988b6140a03dc07b0451272601f811483cb00fc52d41d983b207924b5c09f036d25361c38a6892970f0c29b491b861227b247bc3850726128a026c157009a056a46bc1bd103d22b625d850885d70bac19d423388e208ca146c4db14c508ce1e084a282470a341488233058901360268122912f0e1453847338202078a394c2a10d1103462b880d08e1f001400380928e131c3c23e847b0e111c3e387847f0e511b2e0b18385022d1a6e10a82cb060519b64c183b10e65199644b866502ee05a447b4665923605c446b45c585d20bdc06945c385de28e2264c107020607c214cc2a505321a6a263c5c50b86007a172c4c705ca13222f3c40f082a1b2a1f0c30b07c10a6e203829a853b0a7c14e42d7867a0b5a27fc1cd09fd0efe1b285e685b30efc16c4615817a19b2307c035115901d603a815e843b00b410e447388e60e4c1c7843908ea140a278c31109e1182e18e86648c1303d451145f383c22982202c0c10809154e184855288af0dac15385630af2115a25cc0f7063112d625c84b5138e26cc283455394260c9c2a945e78596085419184af0605176e2ed85e70c16104c30a45ed8c1217b423d85f28c1311fc23e860e8bc30be419d45db8bb6103c20a85e08bb7182420885da927b084c10b8a0892530c441a889bc86f30d4c1bc4927895e168a413c21307320e2418b82dd137a02dc25144459296243c222894c90071ff441381bd100510de21b82909247053408942498492154248fc36505960854461c4bb11851ebe3df87cd02da1eba481c217042a280a476c31505b9237619182cb042a12cc461c0c1060522ee06281f289e30d4416e42d985b208ba1f6c3e707d9100e1e48403073913a618d84af14950c96274832509e122e61e78141076e290a454c14f02251b7e1b283670dbd05660918158911f057c50c8007111d22460828163072a007a447c3850225206e037815e8fa700ec08947c78eae05e43ad479d879e047239ec3b702a21cde01a81128243052c0904733871a108a0d3c465034d04861e7804d02411cc6026811e8e5f0134368c3cf023d1a160a3804d07a2047a334c36106ce03e207ec04901f9199e1e283da8a6b14ec29a45d987a225ca2d1c32309a913fe0e488ba89fb0ffc1e8845b1391129e01580fa886b01642a38516880b0c7407b80d285371014399829b0e7910ce0e481bf1135107e20f81c9037e22aa20fc8b303862482203c2a5080d0a7614c829d0e61101e14f82a70e5d101614b82a10e6d0c1e3fc8841039221ba133c31506b212444de424186b6277a116c30704cd01ce04e8073003d066e26980d5006f00dc1da82410459))) (q (ReplayFast.packedGroup 6 0x8bc16882d903ae1fbc425802501361404074851c8433019c07e8833034e053c429814110860f1c01683a1024a1034427876d047200a410c884d015a008442b80cf098600fc35783dd0f0e15b410ec53f015502b60ed81dd0fde215c0568974834f03f441981a7007e043c0ed884e834f00b406740ad83ba215c16981d11096142c4264067805a03f4419840d1186223401d884f00ce043c0ed80ce80cf03f4419840d1186223401d8849109e234442b83a9005a1db409280670a6e076c1db83c310a6214411c844f015615142b7888306fd02ae0148239043e17d4168825b0172005c4ab4067824a03f4419840d1186223401d884f11a2215c1d4802d0eda1fbc012806710a214344bd827305a20c940dd81d11096213404d846d0156147429180e909ae210c241814513ad019e012812501fa20cc20688c3111a00ec42788d110ae0b4c03385470a2e21342858047109608e40e88853076e2922033c02501fa20cc20688c3111a00ec42788d110ae0ea44ba85430472105442983b7022e06ec0e88439109500b607e8833081a00d401688c31092223442780670286210c0c181a680cf00d446888570a5a043c42881d103b6212c3f7884d005e0b4c285854304b625f2016c0fd106600d4206860f046205341e083c310ae214403380ad0f0e07440ed802c8423003c041406780ce020a023c05b008e069e51f87e881fb05c442c40218c3a0f0452f8a49024a00840218035034e230c1268965028208444f18881108e0f1c024805b0a2214cc07e421182e621444298843047229440248434834f049444687910f1a1d9c4b2814107561e3c3c28239078e012402d85130a2e14fc29d821108260f6a056c8750f15008e0d3802310ba088443a824d006a1cf40a6860f0462234429681bb03b607441cf80ad02e6215c428802d8fde212c42682d3005a142c10e40ad90f622143fa886310d621fc01680ac849b1dbc0b9876c8443008c42e83bd04621dc2056c2d308da026c2858483044215f403f824d015908c601a89228047008c0d3c85902de2102011c85d062608c433684c1004621d443883bd145a00fc2f9811310ee04940a0814f075e211429a887280471c2433683130462217435780230bd2133c2328965029e069c0fd84248bd30ef427a81dd084e0e4c254402382e61304118802310f6217c0ee89650c3a22044f1812502820e942f4485f82e61fd4118887b13062212384c313046221744278a2d0d5f17cc29b81db073e0ef442f4535878e08e429a466d95260ef4189823100ae1abc33688710a6e033a336c85d152619b41de8a2d007e1c2429b811310ee21cc0928141075e08e442283c70a6b03f429a83dc8cdb11940a7866c90bf2594011803f0e12043c09281410b5a05cc44089e30bd3211c1e3804914da0f722d6c85510a621444218a5104720f1c2d64313862617a454986af878221e40ee88f68bd3217424b83150922259410184d509661abc2f4885e91ef13d447b842686272174189894b10ea272c18a89eb05c214b40218a1f099d27ae1de803f0226053c267494b8626252c4e549e3910208e443d494b90ba0c544a583591526294c212494b93da252c4de4867862e26f2189c85d06261c2601f870913c621d41de8113029e219c43984c310ed278e29b83b7077a21fa384c1730e12215c29b83b71106214a189c85d06262a4a441c4c3109921fe4428a33110121d643a870982e6213a189c313029e0fe64448883098621ba189c3bd0982044c296870905c20d64189842507f2119c43e888310fe08e412f868293af130c42949cb8d2a01fc311485d81121e4c42e816b10b127261c9842693070b4c19f497d9186022444648d183ba297a461c8c302f205cc42448c390aa05ac42d488d8f121e440b687868e5b03cc18c4709808629f22c4c9af0672288223bc4b30646281c2c484d0864f12ec0f942d589be11da072c0e5064e0b52375c4971421021600780848daf00d406741e187820782369c4af11a225ba32ec107020607aa2fac3a50be917b62598323140e13441d98a4a836b06d40858475067500660de892a8027004c00c809488fb11f42f642cd859a06da0a9c153019d0676323863f033a19ea2f6c65d0dad0bde2f682f688fb11f437984810dd511f623e847f0dd9197623d86d28cb70d94461461782e62232306c65b0cba0cfa2f8c7090e5a1c9c240870c85ef18342f884810c2d02ee05d82f68cbb11ec32e497788122a2c28143f587ee0fd4259897c868f11ec2928557068d256649988bd02522332498c08906b625620dcc0090371208e4a384c31281163e411858f126125960a789d692c712ec4c989630a091a862d183b3139d19de07985ea8c670c8c52243a3804a0e8c11c82d3043e16b650183dc894f0eb40bd84a68b5712cc0f7437786a60dda22bc1fb10f10cfe33b86a10b5a16ac31982a181e202f430a845701d90a3618582a1051a259419f4865865a121238ac41908ba1612389c053023d1c4618d8a308dff26842718a2e8d7b250c45e817111e517be4f185848ae315c44bb4509895e14222f5c31d06f917a60fb884e8b4311944c14067801e001c0334501813602aa242c0f713d510ee0698a41019d0fe623283f88873026c169846d0156140424243818386219208ac779047224ea07fc2570521025e51a83d1012e) (q (ReplayFast.packedGroup 6 0x13644fd86f083db07b41968485067218542e980c6846b0ce430a862a818f138c26e832d139e120c1da80c70951078619684850672185427184dd046a273c19184830952031c1da80dd03c108d611a81ed865a121419c86150d4a138c26e832d0cb207b42a982e5067d08d619680dd069e138c26e83710abe26642c880e3136a029c172860c83db0d3c05389b90a5616544fa86ee83c3174c1a7837107da157a023c4eb0cae07b419184af09ba07fc0d984bf01ba138c272832d0992011c38e85f703e21c6c1d9839d046a09cc16786f5132a0f940f08958846b12bc1e68235099a1c5c23c830b0b1907860f083ca808f0d9446e8047132507c61828a1283db136426e84bf0366128c0f684e3065a0b9418b896b03e107b62f881ed0e1a283438541ed86be07b418283090e550d7e39289fb0e4d07c619684d909ba138c25f81b303fe128c28c891f018212ec06e834f06660d9417280a701c626642af8517078618041af847903e226f21afc4bf036613741a780dd065a138c17280a706be038a1e1c34f01ba0cb426e84e305ca029c07189990abe145c295859513e907c60f883d314ba0f0c4e345198a3217c438f8a0d0e39146606e834f05ca029c07189990abe145c38e89fb0e3d145e38685550e15128e26e81ff036612fc06e834f09c60cb44f4865709460b9405380e30a5616544fa86e0894717c425141f1818207c2275c32d092727a431741f185ca25ac0f843b3862a0eca244c2150626024c218829087670ecc24984cc8793145c45641b38672187c30a81b3097e1adc35c85bb0b7a299c1da86ba8367219430f4047895e138c26e8365036617b41e480468807160c1d9846a876b138c28489270906100a1d9c3b5076626f21e4c339065a0c544c784d507921222063c213077e031c47644bf89d612fa28bc32712c6264c106809f0a271a1406744eb8672185426e8638897f137433f44b18abe0c5c1f644a3894a251a23bc4d301be12c2172c31705c90fb61a784d9065a26642c880e30ad213aa1e5c9710782128a167c3ed0b45019e19189a11461011e27184e506660d940608323140e019c02383ed079611da166c2cf059909862f386c684bf097c25f876484bf097c13043db94060f6a288c03901a112f627a84bc85d70ba4175450b82da1ec429b877a8a03242c3e0817311a50cae19587af02d6239227fc32b120913c6278817502f205ac44a44f189ae1e840b487b889af05b40bb87948033072c00c44bf84c61d8225ec3b914c5098613087628127005400d80928963163c27f8801039620aa081c2510589025e0818096864f0304193449d897625da241c4af0d41093e236824e805b0ffc016446d83a22982145c217051510de21b831288b3240c1894439927a0c4a207c363081d0a2e145831287cb12c41e785a287bb07ec32f43b1806228fa1d6c3ad01f500ae0158519094d00ae015826101010de60bb81790f05089e1ab822685870afc1bc82c2875f22cc0bc879a87530d6c1014297852e1a72070c07501d603840af43a38fbe25440bd88c0873f031425b437f90aa061c423424585de1612121c32104260854121824500ca277a1baca0f067d0c4e2ce83130b510d7e295859513690cc605e84be865323143f1816f11f10c96479890d02da250a18fc2cb042a0c5c32d431b89e217cc49442d585aa1ff40e081c50ffd0c4e00d801501e202f404a80ec860312e419f42b589660ad210ec49704390b861a88826843b0c5c10e42d58ffa200c0df81c311690ad61b0831b0d35037e0a880de84e70ccc198830284cb01fc34c424f83a21b2a0a5c35f049e0ca40a5424d940a1272124c41f1049056e09988c882ab055452b815a845f191432989f30ca908ae24682d4843f001c08b421d816e0b8210cc0b70dd5069e10d802f10f9044632481a7056a182c15c8110834f0c744cb89b6829715341324143855e17aa088c4250c9e192c1ba8886805f00bc4e980ce81fb0d4c24240e982961cba056c30112ba0194287896681570e3c25e81b703dd026e01485f480cf12bc18f83e509a9016e2578509149a1412023c4af0dfe168a017c041045500b61d88459084100961ff845d133900862e185a280070574426800310a20eac016823701fa20cc010884f004a043c0888035076e0922010c84f024a000c42883ab005a08dc07e8833081a0094017802112ca183c0a0885710a61db442184c3078e16b41ee83a30f0e15b43f7803b043900be07e8833000621441d5802d046e0094092840d11862124446803b11a2215c52483b710a6113c261837f0ada14fc01787ef015601943b6402f805e25d2012c0ad03b600bc3f74003805a08dc07e88330786010c2968117024a06ec42680250eda1cf4118814310a6212442183a1089e0f1c1ed884f0ad623440e885330a3e215c425846d0005009642680fd1066010c012885711a2213a012c0fd1066010c1e1852d024a00b411b840d00b6210c0a0814511862124429888d089e130c427837f0a6e15bc3f78515004a011a02dc0fd1066010c1e18117037614b4092802d046e012403387ef004a016c288809b10960744427409b813603a2033c0fd10660f0c117402d81fa20cc016876d00ce069c09281411086086410f8850845f14dc427421f80860f0c08b821f045e1434110c35713f9087e0dd80430786) (ReplayFast.packedGroup 6 0xec61d887ea8aaf01d43f5454d822a026c501854c825f233409789328aa704fc499418182fe17640c0890c8a9f0e0c08f4297852e1a4a2a6c4410ccd151e1de8230854f0a9c1528728854f1a4c15386828a8706144a242a3830223ca14ec29d0e6a0a8c39d453f85461a420c8c19111e5135e0c887ea894b05bc3ec44818dca086c376447f926622f44ac81370d0a1de20c0c18112890dfe001837e83b707740ed89ec88630c7405e8a0a879b05d41e643b587ba080a087c3b5021e00fc067442f870e272218fc07f08261f8a15bc1bd0f790ad604f8a8484cb0ad43538681056e197c07b8a250c160c7c21286b304ca1a6404484150fc50c7e2cb829313560cfc51285810d66099434c868d09020bb620a822c856f197c30584b9094a0cfc15b86b30d621ab44ff855705d90ade305833f063e03dc15c82b70d1a00bc4a4869882ff05fc3f542b5856a1c1c30583e9940218ba15ac7070d9e191c15a8702863f120423f874485c30c5c4138072856b03dc06083e9056a0b8429f41ad81ee21e2057c47908f627f419f40a5815e06b405240ef8bb2018c07741b389ca0cb418f8317016e06ca216c17909ad00ae034802a81f7009c07d423383ae08ca05ac31701690e76217842d08620c4c1ce453f803a159a05dc2fb0175060e3f58183121906ce0d9839c862b1c542338458844f057438240b5816a089a01bc497132a125c05b821d043228ac01b84ce83370c5424b80b7043a08640cd40db865e036c48d453b831223ca289c189119914060828a8280f701ec10d893a87e701fc34840e98966030407440ad87e602b431943d386060f4c389434981520d22278c4bb1175122610b8488868b26a41a244b58a9e024400f445781e2115c1e4c20d033e02aa0e9c0c1097607cc4c988ad079208340e9820a8583048c16040e58b22266407244a9899e12b4254406780ce12d21f4c65d07d1134e5458409145d03a619184d301aa03a40f941d383a6144a05fc32307d6247c05f449582ba13c205fc323092a02fa202c17112390fa6079831d147a156c0198404878f037426d852884e71f644a1817311e5056e40a8907038e23f209ec009150904d61f485ee803304d40998177003104d60de81c10f4504b60968925115e072c49741338f32226c0bc88aa8243048431e412d84e622dc0e28938810b0014042404980920f1c5374129921a1404479412782fe23ca090c12d026604840948909024e232a094c12902b504b645b88a5027a04b43b98121111504ce09a877702661dd209ac137026914060b587d881171404045853b02d61f5229dc8ef011705e40b687b08013005c004808a8a6f073441f453591b205dc47c452b91321324452452382be28640078017071a0e4c08f81b703d5004600880050171147e191899b0182267c4bc85aa8a3b01bc448451991fa229c0bb8920896f12dc0f9809f0b8505a600184f102d2216a278c00310a905a60b4883c86f313c41bc883d02ea1e42278c83513c21e2216dc4f105b5039e0af807500ee039a28bc4a3041913fe1ac82e289d705e446744e389c6202c47381c711b5138e2718811037e2382271c1cd0382202226fc4df02d605cc40b44df8efa05b43bf421f9432057c1c2821e86570cac27f44c982d205b446244bf82d205d43dd449f893e229216dc2db097e05ec30b44bf8f2e05c43d5441d883a022220fc4bf09921d1a124c177083e235c12444cd82ee1f240de87cc899313240bb8759037a1d6a264c757037a1d5225fc7c7097e1d4c0bc8750897f06f40bd87588963137c50d895e89470154219c0f10c75070e21984a3102a070c47e44a3839206f44094433913a10cc3fd43e5802e0f921eec05507b9127e46c816f0f8912160bd87c488fb001c41043f780de255a1f6c7a5114a05ac44c43e58012020a1e6c17911650f2e41883cb0396073440243cb9052073c45b43c387822922046c08d02bd0ed601a810e87670c8c4cd43a7832e2a540bb81750fc50d7e4438205123909161228996818b12ec06281f30b1217640764335907621a40de88608157030c06280ed073e02ac4b94309808e131205fc4af008e141202fc0bf00bd004e07880bd01da185419c8a6b0a0e10c4189801300e50bfe1ab825485cb29cc06742db89e2228446a816f0f850b3e3e588af02de238a139c1bd0382231a015c17b005509b61368273120206f445142738396070444d426d920e22740e288fc84d30bd44b489d082770acc2cb40fb874e04ec07d4235857e0b0c136826905d507de001879110aa05bc41e41f1876e053c1fb41ed91ea1f740b788be83c30ef429b41b3893e2702063c1f71519019e27184e513660bfa023c235036607b40638047097e0ce430a84e30b9e174403381e0836712fc0d980470672185406381ed03e2137436a80dd141a1554258847c846b011c06384dd115a258c193842f0022047c1018a4e83e30ce430a84e3066a249c244859f134107b6023832d090a1964063832d008e121419c86150366138c2ea85d300ce0cb424283390c2a037427184dd0dde1b6c25d80c103de25ac1728a890dd1078653386dc818f12fc0d98047018e13741018878818f037426e84d903c20a4c11a81ed13f607c413982a7054a0cfc063868b05b61a52063c3390c2a166c063427383da08d419c861504e6031c1f5866a84e7)))) (q (q (ReplayFast.packedGroup 6 0x47402a811d01ee0c741be8293012e074c02c84b9067e009c0358425011203f4157802f008a0284328842500fe044420a84130e85044604487db0436198a050c0a1045e044411e864e81430c7c355868908f6028207ec11d01ee009c035831d06fa0afc11b811100b20224212804500fe1f8c20a84130d55011607e811c804f011409280450602009c022806b05a2192c07b81a7022101163238027808a182c0138202808b07f4013c11d004e03dc08a4027824e047402c8045067e0b1c0fd80970c12009c03f834d0512037437981250dce1b8c26d8415052a052a093c11d00b201140fd8027012e01ac092833f0c1201fc18e80f703a60df401780890526049c20a847b045a1b62093c4810f19011608e81fb008a025a092c0f7057104761f48200804f009c07ec0970c1201ac318404580d6161c18c831106a2076c044820501f9009e01384e70401009e013806b03f61a5a013c09700d617f439184dd004e126c246839d14421c62013c06b012e0a2418985fd09ba0d5427c89d908360c5420c8027130204d41cd8a8b03a208ac0ae804511b2066437c405980b204743058202823b01640fe4115812e25bc3888597065a117c51740579516015a07ec0fd0a0e015c20184e5084e0b6a07ec45b15160b6a064c47b14c9018e06080b300c6035202cc0fd022a265c174809709ba0d841aa824512c20bbc1bd81fb00d6022406484e700b208ba064c4e7045e025c26e83550452118c06484f8822b186404b8609040103f607986188193077416d40a180fe0bb204bc62706d2099404b809b83f61a0204bc62700d61acc32a83c70d310216065857080d70d4c07e849280b3069442e404b854a19ca000c001004a0692000c04b0002152c486817d11e5012e3f5890d0a861fac0c188cd00b2012c52140258ef2000404b8209004a1174233819f08ca251449f89410476028431e80850a9601ac47988bd02de026c3ec4085928a1fac142808481430824000802508ca25042a98778810b19041478642804b08240d180010142152c47981570142025c1048933029225043bc800107fe13f451a8085127e27cc11d80250842133c41183bb048e1a2a050c7eb012e00040508191128902863f5809700020214025818d11e5026e1388088812f025c000854b022a23ca04bc8cd0fd60004141853a80d705044b983d5071a0ef408980070bb2013c0358421084e119c255809480d7050403581a308ae026a042c3ff12fd01a61c1806881030a5c3514069871a109a028c29b0e721cfc14a8740807b23ac40682d311e100c605081b08057101c14e402788321612000c0011516009c01e80010a4200aa013c0011516009c015c001121a25140c28556804f22f4000803d004e00c41e8802b033e012c4c34031807a05244a081250002250c4a2844100560144042402b807a05244a0894300020494018802a804f000445e894300d2009c4a0863d00a300c40074027807a250c093863d001f05ec3ec400192861d7c3ae803d001e10fc0138001121a113c4a0814501910006013800f087e23cc4a1875f0eba00f40a08051128a0f4434287790192047c4a080010aa618f2028c141087e1d7c3ae844101922502013c8f3128622f40b880270412191a013c8bd001e10fc4a1803d00a204940a4814712821de4220844d128a24fc04087d9004e1fac143809680a323cc4a188bd02e2014431e4069917a01a401e405180a211fc4a2405191e6250c007803d08820dcc4a0400f807a0144007811d0282082208ec94311e6014400788bd02e20824042c19f0c9d003e00788f3007a0604486400f823a23cc4a1800f007900060b987d900020212064c3b701921e72007c3fd0a5a22e4097800f127625043bc87d914a20eac0b982630a81047647988bd128605c401e863d00d324cc09b81390239014601e805100d20504192864680a323cc01e8051121a04ac2ec817e82570144151890c823b2504397877880a301a401e818707a21a1408f811d00a6014449987790ebe1d740c486fb025605920c4c77908c2250409f863e830f055c4794165827e25020abc18f128901a6034894281930f3c3688053019104be0a0823107061cc2095c3b707e9003e52a87d3001e153a093c1490da204660028210807b233408a88f3007a10f40c98944807b1fac0ca8a8b128900c61d08989011225b44a2825b007a00c426b4115830e2332040c001011101a645e88f302e2191a02cc127121900ae3ec817b0c8d009e253852f0a2a146c0bd8027005624fc0348059010208dc12d82c481f708c439e83c1099d033615e8468819301441fa409b92e61c3c1c1811280d7047408d8383000a044a02bc4090a0d013606680c90605012e24e81aa808b055c1e8804c808700ec0218280800300042a987790d0a04ba000c98911e600043bc8685119a06241d84001800222f401d825b008a23344c488f3031228fc3f5404580ae0f440a0811f0a5a011449d8115013600a421a4001931223cc1fe825b02e203ec3bc8685119a04ac34288cd131223cc0b883fd074206243f5804b00d60a1c49f844d082e15cc2ba853302ca0eb4000811881f70e8412d80fb0a5e14c42a285770136105c49d844d04de24fa138c3c50ef2096c1388275127e24ec08a8447074a0f6c04d41918802064226bc7790a9a24ea1b9c37309ad) (q (ReplayFast.packedGroup 6 0x7c0258a670c55011626d80dd003e012c1868a0d008a15541b784790aba157c05385391332269c07e81a903f205cc314404b80b2012a031c837037e20e202fc01f0c7100be017801f00be27cc316405f80b20cfc00f8637141e18e202cc02f017e007c316405383961fb2025c01f0c6d00be31d801f802619840098063002600bc32b8a67003d00be00986610026012c05e802f016e28a4164832106ce0fec02f811f09e21a02025c05301da007c009804b067d007e009867d0cc2007c4ad802f8026169c029802f00b2004c32b8a6700c719fc50a8680805f004c3308367002600bc031831700b2007c05e86570cfa19c4259830b07c6031433f858d06de11e4053809701a9018e009806b00b3004c2d3806300b2004c16886710ce62824146864680c701640098317016e018c33e82d1138611e40098a0d1411018e05b8497043a086428680e680b3004c0428059009e19c419f867300f619c419f867307c219fa02cc013003e016403140858026013c00f833f00c626b4025801f002601662d4848b0cf9012e507867e805f2374301401f802619ec0098661010a00bc18684c100260d0c047833f003e0db42af89990096279c1a5404b868600bc186801309820214047833f003e0db42b085590abe16444cc80dd009627d44f780130c7e19fc16f81f48097004c02c8656803f012c4c580b50162007a047c05900260d2432b4085868600bc186801304fa0db42b085490ab2157c2c883df1332016405e865713ea27fc19f808f07ae279c04283590cfd023e0098670810b0c5c06980d5061e021202cc0130cf6037407182b10146016200fc5a7053e012c00f867501220aa202cc053017a03a4514802f0026026402c83d90bae02a437e4059802600bc26080e9014a016402f8099003e0d742b18579017a28a406d8062803f0a4c14f804b048619d400f808f0551038e017801306ba157c2c880e281d3004c33080e901db285403140e9868600bc186801304fa0db42af85910cf6004c071c647147619fa06dc8ad0856067422a402f802600bc33e40a9864202f425d88ad03e6017c06d402f80c600bc029c0130cc100be05e83bf095e0c8c4c983eb09e200bc02382cd0a06196c02980a91162036c239896a81b702f41a580ef01a900be05e84f1095e03740cd80a9014600ba054c01301ba0d0c13e83710abe26642c889ef132203a423c85250cfd01ae06e806b067e02a432b40a3814e01ae1a1806b01c5018e340801381e202f400980ed0c2a0cbc2a880550686018c0518349067e0c5c170838b01b626642af835d0b6104ae078811d81ca21e2059c4411225004e33780f1135e0ce42628013037602cc07880c3073e0c5c51e80ab028e0832059c349067d004e078801300c60f22009c65f0166004a031c0f100c502ce07880bd023a02cc095401381e226bc05e898d01da030c32e80130b7212d2095c5c3019e07cc0a381a2824f1f843e884c30fcd01161a08044810b0c5c042407382f201ca092c04f03b10146027824c805700ac0284121809e0ed208ec04f040d045602783a88223013c0db40fd809e079a073c04f03d1039602782028193013c0fe40c5809e07fa057c04f0979028602785108137013c3074099809e1cca00cc1970031025e0dd8476809304c4024409585f209a2039c50b0859002e00581e280c7013c10540598642018a027c04f001607ec317404f801607ec02784dd130a1982027c09b0017013c0058654809f080400584330016013c31d405782be07da027c0bd01ce2a3a026ca95074e12141af4037893e12fc1f64013862602540278012805b1eec0bd88988027197419e81f280170804009800b0aa202fc01386da801708040098037067e273c0ee81df0aa20c14016800b0912122c26984af07de28dc4e78479124e0c8c21d8099040a01340398508809b1634329402d8402004c49389cf03be077401b833f060a025c23c84af009a142402b8505013200b426c82db00b2194a04bc20502a6068a026c2010026273c0ee80bf0906249c25783650a12016c02b820d005a005400d821505960034041804d05b60554090400b801600342454073805a0b6a02cc341068900be25d80bd06ca0c841a5805f07a6047c19983d11441004e0178653002616fc2e082a10d69004e00985e50bc60a84366401380b2004c3144059804e016426d834f141a283c02280af067e0cbc1ab861504c101662ee85df0d9201cc07880c300b21c02039c0a7016e0d1c19f4059818203c44c682e500b100be01786390b6e16d4150405981e20312017c02f0c46016401780130c6d01ae29e833e80b301641a7802f00d61aa42d885b30c6e28ec30a80bd01da164c039856506420dac345406b81e218da02cc02f004e1a92017c02f00b2004c30c405989b600bc02c83411346011423c847b082a104419f82210d81016601780270c4100be02c801300d603742cd859d09b614a4017863080d7009c31a405980b20dd405b806a80b3016401385f90db617ec150406b86ba157c0728591069e283c50689f9067e11e44f2869280b3074c32e8993035e07440ea832709b60d3c10288ad098a12741e8832d036602bc19f8665081a13bc17e80c8808b13b42aa402f941e1554506833f0abe11e41ab89991372029c171822500cd009e0138097023a03dc3694027812e) (ReplayFast.packedGroup 6 0x2ac058c4f501c902ae468800702be013c1e1832a803f19e400f861e814b13e44ee83590279022e0968062810313d40624063809e048432b4001800208c44864057816602c422780b480ab0e34129808a80930e9411c804880a71f2c3c081c70fcd00f601e83c10e6e01143058024807b014c1de8113000e059c296803f09fe011419f804702ba00f2029c4fb008b145c00ec045016e014c1ee801d0259011605b84a307ba013c02a847100ae26ec022405780aa11c41c9838f016e014c251804f004e004c04c851f02c202042d083f90d49015605b80530946011c1ee804f036e25ac00b804509ea015a029c04f0a4e128c1ee83e500a600e4022869f00c5014e0d1804f0a4e015405284a3008e1074029841d07ca046428e84a3008e046c1bf40a5894602ec02780ab0a4e0f7405280628177128c07084a3009e029405b83dd017613d409640bb8946011c0fb80b78946013c08740ab8072275451f806d01d5029606180ab036100360068a7e814700344e84095801a0252033c00d00cd016e006805a812f003405d4093801a13a2045c00d0481021e00684e0810b0034243402d8652285c0b8802c803b13d400e408183ee011a022c0450102072429b408190da073c41c406381020e0403140818fe21fcc0de87ec808b01143fb4051821604b2007c4a51179002645e800f1285000e004804f043e01fc023800300a101ce0408085037e01cc403408589d61eb2040c4df02da05cc0df87bc80bf0cac04081bf00bd016602c80851242071c49a408580b207340df892a810323fc3e4816b11bd014603f8051110d01fe25180e480bf137c4074059905a207c0e08824809b04cc47f81750f9100260908059009a014402780e5001206dc34f847509f20d6409e83ca80b3014400e404d80a2011c0268089016e0b6a026c40900f201fc023805100be01d45458081040a0164013815f143201dc07284f706760bcc07f82c1009a1d3a040c2fb05f207bc36f407f80f2009c03a8a8b02460b0402688c080bb04cc02e880480bf017c1fb807f010205ec15b87be810323fc0de890480ff05d4266405f8492070a02ec1bf075d016602880e500b20d6420484f880b30b54027847d02bd006613680190a320f343e781c50f35014621284a307ba13d402c812d084a128c02c84f5129a0f74027805080b3013c0f086d714b501464b583ca809b020414c804d053e1a42026c2990d1d012e42c884102de1e4a00dc01b0b4d00be1b3833a8037006c017804707ba04140808107025a13d402588af11c605c4496404b820a0404063402f81ca006e2808046802b049402881b902250036189836300be005400685a90c16015400d85c7002616f418b83308037003400d801f00b1006e00685a900aa182c309400d801a012c02383950712109c40e801b0c22171c303841500fe1f8a00dc0150426009c18d805c801b003400d8083005d012e0258598805f00541898213042e0e541c4835701790076023804d040a029200ac02f012600541ca8389084210e42ed801c805f005418982b30cee0a2a00ac02f002a024c02f833f0c0a11ec301402f80be00540498399071212840628946802b00bc0238097002a021420885c8810b0e541c48093002a108400ec39900be0e2404984a112aa0bdc0278942802b00bc023839900be0e2404984a1062600341ca801d042a006c00a85cd13b611640438427112202140cf81130116028c02782f6812f00bc2e58093817e016604b800d072a006c041809300b102fe05f8599003e16ba05fc0bf008e0c4c0068395003a006c1c4801506aa03d452c837b11220aac2118494817f02fc50085fe817f025c00f85cc812f01542d4409382c60c4c10b821501250136026804681270a2c0498097052102de10281f6812f116c23180848117006c44f846700b90216023800d0712022c16d804f022d017e05b80850b52025c1918313072a0e441c4802706ee017c09d89a5084e050c02e80fb03e227dc2d140978426025c133831306c6237405f802f805e16ba05fc00d003a006c00a84c6812f0474042c31306c62374006801d0036005404280f301e217fc00f84c6810b02dc0068395003a006c1c480151122025c04280e5124e12244df805d1152022a04bc5a901ee16bc109826706260d8c46e800d003a006c00a802f098d02162d480f7016e021404b80be810b084c10e8084817f0e241ca8427008e003408b805d040a013205eca2304f60ab4210405d872a006c0b1805c8117022c02340b7801a006c041409786260164156828a80bb0174023c0b7012e186c1328097008e02f426286c4817b02dc04b86470c120c2438040b78c36191c00f80130d89025e05b861b0c9a025c02540b7809e21e407b86468163065c05880b4816702cc48789150886245a059c0b3089a111c48c40b38166244205ac445089611444a940b18892114c4a740538242014c0018169107a067c058405390360de40cf8522808b014c3f94013808a27cc00940b182121b0a022c04b008a1892054c17311b1011602284e7025501160228618814b2104443817b0f25028e463895502f61f9a04cc0c1096e07aa04bc2b1005d02461ab8866811f0a9c343853f0d4502162e6802f0c25004e31d80130c4d01ee1f38a3880d712a426a405f804e083a02cc093086d012e02f8045808a))) (q (ReplayFast.packedGroup 6 0xc0058009008d002e141800300a9001e00181ac800b09cc001c00300fe0322001c003000a018c02780e5008e125402584f503ca21bc44481cd0ff10016064807f01120014027800707860b9c52a8059019d001e04483e5000e0014031804f00222754542807100da0c5c1ab8a3d01ae0bec0da812d0016004a008c0470006018c027849505e20c1a002c0c9002a000c0278063008e00143e880110f4a072c0e481bd0fce1e04167809f0d3d00460088005808e000c031804f000a0f0c04d82f114920b9c1c38a5507ca022402c81b70051001600280138006011c009820509290016002827704ea02c403183cb00ae04b2009c0030a56004c29a4015808e0054001807d005a018c00c8081002e0f2c0b780cb1081006603e8015000600dc0168019028e018c027820501ca13d41e5812d013226ea00cc1a1003a039200bc0031132018c47d81cb11d1004604d8010802b026c03e8011806a011c0278a5b0021004e001852b09921012008c003002a247405487c48017013c27a80af0155000e0238283001601e454580750192004450c815f1036102403b8003033e0112001c2050006045412a827f05d6103c11a838d070a013c111823f112e019c26a4011802228640af8393002e0442008c04f043e022a005c283000e0394027801106b6004c40d815f002e002c34f84b109f1002e031804f0032002c01e401380f20b9c021828100de1b2a008c01301ca013c50c8a1d0812087c44b8010802703940448063009e0b241ac8a1d043e107c039401180c60b5402780a50031003e00a890c800f032400380448017005c23e857f05fd001e19180630016001c267899501aa05441e540078192002c003820502a60082003c04700160c8c031804f000e039427a84f3094600c44d880cf0b8a00f417d80611262020a005c00f00160392007c00f00c6013c1d989cd099e12b40a780508017013c24884f709ea123c008804d00160cdc04e857f01720a0401f8033002628dc2d180030036016c3404013803e12cc2658158801713dc24884f3009a13d400f804f00360214005825305020b64020863301a21782005c00f09ee1244279804d09ea007c00d808508f2029c013850f015a004c0a783f10006008c1b182570676040c0058721067e023c16b4023815a009c15d802b0746011a009c0ad09ee124419184f3009a123c27a801f009e006c042802709aa0bd417c80950676102c12b8023057600ac0238a270025008e01380cc801f003c07284af004627dc25186808047039400784ad009e12cc085801f00c601940308023099e05440964023895e0be417a804f0036009c265849109ee021427a80b9013a25a4024846b058a008a007c0e50c660c8c26882d9146e007c027801b04ce13dc04284f509e611f40078a85014200e404b809d005e036425186690092255a017ca4701960b7412982c304f1003e19184d109e613d400f804f0036021427b863305b2099c51b802700d20184007810304a2034405c805f0006023c04e809f081600bc02940698c660c8c26882d904ce01a425180c880d3013c00889c5008e001c0aa406785f20bd4027801b00d6028c043825880bb153c3e94059812211f2014c059005205b42714057809e219c15a4045808a0392018c0d3018200c2014c02902b500f601e81c280a7018c01380f906690136027847d13a900561d3804d032e05e40b5894311f2018c003895500a600fc236801480a705e44a1804f032e001c4aa806302d623e408b838714d224b40e08936809b0e9c0cb80b30fb2013c03180070fce013408b838714d21f2c0e087d0809b018c01f846d00a500f602e817502ee1f340de804c805300a40e681bf120100a640c81c11025004e0f6802902f6004a014c79f0fba05c43da402380ae1ab200fc32300f50036340801f1402007c006867d0cc219fc26d80230cf2007c07c89fb141e0cfc4f886568047008c396862e8047187c33f833f068e029c218862e802b24b40e3882e8027224c0b9879e801f037c26a400d8036024a005c25f0e921d3412e874a800b008c0448283000a081407b8047004a151c1254005800a011c00680270016004c2d28047000a0034013800b0026000c00d80b7077a019c35f400d817a011a005c3f30c41001601180b5000a0ffc2518426800b008c03f804701120a0c094828301121eec0448283001e02ec0118205033e02d4006803d02260014014842f08ca151c233808d150e002c1198127002a004c11380f50c6d002e0058587004900a6034811f08ca14b42a38a87087e294c0eb81eb017e00a40c587d680531edc3b580290f6502fe3d387a90ed204fc37b40bd8506022409440bb816a15ec14180890f76063c3f2400f8506008c0448047001e02da006c58b001a0e5c21340b781120a0c01b8046816b0ef41418089008e00dc02383bd0506008c044800f840a003a011c283008e0224011879281570ee453b846f04d610ba046c3bd007e044a004c00910361af2007c00f0f7501ce03c840901190156541804680930e1402a40298052012202fc2db008d001e072807311a2001c02783c300c617cc27a842902be017a039c0b5081a02ac02783c300c617cc1e0842900e502d64688007049e02ac02783c30be6018c05b8179016902de24c8062816b1f2c0df878081671eec0b687e28157) (q (ReplayFast.packedGroup 1 0x2c0238001064a206c0074001801600240008003008e001401d8a3f004a1fac479814d0232017428940018006002410f8197111e04340cf80008013) (ReplayFast.packedGroup 0 0xc000862e80070034000c0070006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14366 : (runProg 6 (evenMask 217) (s14366,get4 s14366 0) p14366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h31 h64 h72 h76 h78 h86 h87 h92 h93 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u95 := (R u31 Z1572 31)
  have u32 := (R u31 (R u29 (R u23 Z1574 23) 29) 31)
  have u27 := (R u31 (R u29 (R u23 Z1583 23) 29) 31)
  have u15 := (R u31 (R u29 (R u23 Z1586 23) 29) 31)
  have u63 := (R u31 (R u29 (R u23 Z1587 23) 29) 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7193 u30 30),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1569 u78 78) u86 86) u93 93),(R u113 Z2714 113),(R Z4578 u32 32)⟩,⟨⟨(R Z270 u8 8),(R Z7388 u16 16),(R Z270 u8 8),(R Z270 u8 8)⟩,Z1994,Z2965,(R (R (R (R Z4867 u8 8) u32 32) u63 63) u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7641,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z2240 107),(R Z3210 u128 128),(R (R Z5449 u27 27) u86 86)⟩,⟨(R u23 Z1152 23),(R u49 Z2496 49),Z3854,(R (R Z6916 u64 64) u128 128)⟩⟩,⟨⟨⟨Z35,Z7246,Z35,Z35⟩,Z1756,(R Z2782 u86 86),(R (R (R Z4763 u8 8) u72 72) u78 78)⟩,⟨⟨(R u65 Z446 65),Z7430,(R u65 Z446 65),(R u65 Z446 65)⟩,Z2060,Z2993,(R (R (R Z4893 u8 8) u63 63) u72 72)⟩,⟨⟨Z986,(R Z7693 u92 92),Z986,Z986⟩,(R u107 (R u76 Z2277 76) 107),Z3418,(R Z5763 u32 32)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R u49 Z2523 49),(R (R Z4000 u8 8) u72 72),Z6942⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1879,Z2841,(R (R Z4790 u8 8) u72 72)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z7478 u64 64) u128 128),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,(R Z2099 u72 72),Z3052,(R Z5168 u78 78)⟩,⟨⟨Z1016,(R (R (R Z7790 u30 30) u64 64) u128 128),Z1016,Z1016⟩,(R u45 Z2332 45),Z3635,Z5843⟩,⟨Z1311,(R u113 Z2557 113),(R (R Z4132 u78 78) u86 86),(R Z6973 u30 30)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z7347 u16 16),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1959,Z2873,(R (R (R (R Z4839 u8 8) u27 27) u32 32) u72 72)⟩,⟨⟨(R u109 Z659 109),Z7586,(R u109 Z659 109),(R u109 Z659 109)⟩,Z2205,(R u109 Z3139 109),(R (R Z5274 u15 15) u32 32)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R u109 (R u107 Z2409 107) 109),Z3760,Z6630⟩,⟨Z1353,Z2654,(R Z4356 u86 86),(R (R Z7030 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7216,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1673 u92 92) u95 95) u128 128),(R u113 Z2725 113),Z4636⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,Z2043,Z2975,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨Z894,(R (R (R Z7651 u64 64) u92 92) u128 128),Z894,Z894⟩,(R u43 Z2245 43),(R (R Z3262 u95 95) u128 128),(R Z5611 u32 32)⟩,⟨(R u23 Z1160 23),(R u113 Z2509 113),Z3866,(R Z6920 u16 16)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1778,(R Z2786 u86 86),(R (R (R (R Z4769 u8 8) u15 15) u72 72) u86 86)⟩,⟨⟨Z478,(R Z7435 u30 30),Z478,Z478⟩,Z2076,Z2997,(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z991,(R (R (R Z7704 u30 30) u64 64) u128 128),Z991,Z991⟩,(R u45 Z2312 45),Z3456,(R Z5777 u32 32)⟩,⟨Z1254,(R u49 Z2527 49),(R (R (R Z4012 u8 8) u32 32) u72 72),Z6954⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7320 u16 16),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1887,Z2847,(R (R (R Z4804 u8 8) u72 72) u86 86)⟩,⟨⟨(R u76 Z596 76),(R (R Z7511 u64 64) u128 128),(R u76 Z596 76),(R u76 Z596 76)⟩,(R u109 (R u107 Z2129 107) 109),(R Z3078 u64 64),(R (R Z5217 u15 15) u86 86)⟩,⟨⟨Z1022,(R (R Z7832 u64 64) u128 128),Z1022,Z1022⟩,(R u45 Z2336 45),Z3654,Z6074⟩,⟨Z1321,(R u113 Z2602 113),(R Z4176 u78 78),Z6988⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7356 u16 16) u92 92),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1970,(R Z2887 u128 128),(R (R (R Z4844 u8 8) u27 27) u72 72)⟩,⟨⟨(R Z773 u95 95),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z773 u95 95),(R Z773 u95 95)⟩,(R u107 Z2226 107),(R (R Z3180 u30 30) u64 64),(R Z5298 u15 15)⟩,⟨Z1096,Z2435,Z3764,Z6717⟩,⟨(R Z1359 u92 92),Z2665,(R Z4422 u27 27),(R Z7055 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7225,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u49 (R u1 Z1688 1) 49),Z2749,Z4704⟩,⟨⟨Z344,(R Z7414 u30 30),Z344,Z344⟩,Z2048,Z2984,(R (R Z4878 u8 8) u72 72)⟩,⟨⟨(R Z931 u86 86),Z7674,(R Z931 u86 86),(R Z931 u86 86)⟩,(R u107 Z2269 107),Z3351,Z5619⟩,⟨(R u23 Z1164 23),(R u113 Z2513 113),Z3876,(R Z6928 u16 16)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7292 u64 64) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1782,Z2821,(R (R (R Z4776 u8 8) u15 15) u72 72)⟩,⟨⟨(R u76 Z489 76),(R (R Z7444 u30 30) u92 92),(R u76 Z489 76),(R u76 Z489 76)⟩,Z2081,(R u107 Z3033 107),(R (R (R Z4902 u8 8) u63 63) u72 72)⟩,⟨⟨Z999,(R (R Z7739 u30 30) u92 92),Z999,Z999⟩,(R u109 Z2320 109),Z3496,Z5791⟩,⟨(R Z1301 u93 93),(R u113 Z2549 113),(R (R Z4038 u8 8) u72 72),(R Z6962 u30 30)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7325 u16 16),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u109 Z1918 109),Z2856,(R (R (R Z4810 u8 8) u72 72) u86 86)⟩,⟨⟨(R u76 Z613 76),(R Z7568 u92 92),(R u76 Z613 76),(R u76 Z613 76)⟩,Z2155,(R (R Z3101 u92 92) u128 128),(R (R Z5235 u15 15) u27 27)⟩,⟨⟨Z1031,(R (R Z7839 u64 64) u128 128),Z1031,Z1031⟩,(R u109 Z2356 109),Z3708,Z6304⟩,⟨Z1338,(R u113 Z2614 113),(R (R Z4208 u15 15) u27 27),(R (R (R Z7000 u64 64) u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7363 u16 16) u30 30),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1985,(R u113 Z2928 113),(R (R (R Z4859 u8 8) u32 32) u72 72)⟩,⟨⟨(R u76 Z809 76),(R Z7603 u30 30),(R u76 Z809 76),(R u76 Z809 76)⟩,(R u107 Z2230 107),(R (R Z3184 u30 30) u64 64),(R Z5307 u15 15)⟩,⟨Z1102,(R (R Z2459 u16 16) u64 64),Z3800,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨(R Z1410 u92 92),Z2672,Z4460,(R Z7177 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7236,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1731,Z2762,(R (R (R (R Z4751 u8 8) u15 15) u72 72) u78 78)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z7422 u64 64) u128 128),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,Z2052,Z2989,(R (R (R Z4882 u8 8) u63 63) u72 72)⟩,⟨⟨(R Z960 u27 27),Z7682,(R Z960 u27 27),(R Z960 u27 27)⟩,(R u107 Z2273 107),Z3375,(R (R Z5664 u27 27) u32 32)⟩,⟨(R u23 Z1202 23),(R u113 Z2518 113),(R (R (R Z3980 u8 8) u72 72) u78 78),Z6935⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7297 u16 16) u92 92),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1853,(R Z2836 u87 87),(R (R (R Z4782 u8 8) u15 15) u72 72)⟩,⟨⟨(R Z510 u78 78),(R Z7457 u30 30),(R Z510 u78 78),(R Z510 u78 78)⟩,Z2092,(R u107 Z3042 107),(R (R Z5068 u15 15) u78 78)⟩,⟨⟨Z1004,(R (R (R Z7768 u64 64) u92 92) u128 128),Z1004,Z1004⟩,(R u109 Z2327 109),Z3589,Z5807⟩,⟨(R Z1306 u93 93),(R u113 Z2553 113),(R (R (R Z4048 u8 8) u63 63) u72 72),Z6967⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u109 Z1936 109),Z2867,(R (R Z4833 u8 8) u72 72)⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R (R Z7577 u64 64) u128 128),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,Z2201,Z3105,(R (R Z5249 u15 15) u27 27)⟩,⟨(R Z1039 u92 92),(R u109 Z2361 109),Z3733,Z6520⟩,⟨Z1343,Z2646,(R (R Z4322 u27 27) u86 86),(R (R (R Z7008 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1990,Z2946,(R (R (R Z4863 u8 8) u32 32) u72 72)⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z7629 u64 64) u128 128),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,(R u107 Z2236 107),(R Z3205 u128 128),(R Z5374 u32 32)⟩,⟨Z1111,(R Z2484 u128 128),Z3829,(R (R (R Z6855 u30 30) u64 64) u128 128)⟩,⟨(R (R u29 Z1491 29) u30 30),Z2679,(R Z4494 u27 27),(R (R (R Z7187 u16 16) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z7200,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1570 u78 78) u86 86) u93 93),(R u113 Z2718 113),(R Z4580 u32 32)⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,Z1995,Z2970,(R (R Z4868 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7642 u64 64) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z2241 107),(R Z3258 u128 128),(R (R (R Z5453 u27 27) u63 63) u86 86)⟩,⟨(R u23 Z1154 23),(R u113 Z2506 113),Z3859,(R Z6917 u16 16)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7248 u30 30) u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1768,(R Z2783 u86 86),(R (R (R Z4765 u8 8) u72 72) u78 78)⟩,⟨⟨(R u65 Z449 65),Z7432,(R u65 Z449 65),(R u65 Z449 65)⟩,Z2061,Z2994,(R (R Z4894 u8 8) u72 72)⟩,⟨⟨(R Z988 u87 87),(R Z7695 u92 92),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u107 (R u76 Z2278 76) 107),Z3420,(R Z5766 u32 32)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R u49 Z2524 49),(R (R (R Z4002 u8 8) u27 27) u72 72),Z6944⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7307 u16 16),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1884,Z2843,(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R u107 Z551 107),Z7484,(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z2100 u72 72),Z3067,(R (R Z5207 u15 15) u63 63)⟩,⟨⟨Z1018,(R (R (R Z7793 u30 30) u64 64) u128 128),Z1018,Z1018⟩,(R u45 Z2333 45),Z3637,Z5869⟩,⟨Z1315,(R u113 Z2558 113),(R (R Z4142 u27 27) u78 78),Z6978⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z7349 u16 16),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1962,Z2876,(R (R (R Z4840 u8 8) u27 27) u72 72)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z7587 u64 64) u128 128),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z2206,(R u109 Z3143 109),(R Z5282 u15 15)⟩,⟨(R (R Z1091 u86 86) u87 87),(R u109 (R u107 Z2419 107) 109),Z3761,Z6638⟩,⟨(R Z1354 u92 92),Z2659,(R Z4358 u86 86),(R (R Z7033 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7217 u92 92),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1674 u92 92) u95 95) u128 128),(R u113 Z2726 113),Z4644⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z7410 u64 64) u128 128),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z2044,Z2976,(R (R Z4873 u8 8) u72 72)⟩,⟨⟨Z906,(R Z7656 u30 30),Z906,Z906⟩,(R u43 Z2247 43),Z3324,(R Z5612 u32 32)⟩,⟨(R u23 Z1161 23),(R u113 Z2510 113),Z3868,(R (R Z6923 u16 16) u30 30)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7263 u30 30),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1779,Z2787,(R (R (R Z4771 u8 8) u15 15) u72 72)⟩,⟨⟨(R Z483 u12 12),Z7440,(R Z483 u12 12),(R Z483 u12 12)⟩,Z2077,Z2998,(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z993,Z7728,Z993,Z993⟩,(R u109 Z2315 109),Z3458,(R Z5780 u32 32)⟩,⟨(R Z1278 u27 27),(R u49 Z2528 49),(R (R Z4026 u8 8) u72 72),Z6959⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7321 u16 16),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1888,Z2850,(R (R (R Z4805 u8 8) u72 72) u86 86)⟩,⟨⟨(R u76 Z602 76),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u76 Z602 76),(R u76 Z602 76)⟩,(R u109 (R u107 Z2139 107) 109),Z3080,(R (R Z5218 u15 15) u86 86)⟩,⟨⟨Z1025,Z7833,Z1025,Z1025⟩,(R u45 Z2337 45),Z3656,Z6078⟩,⟨Z1322,(R u113 Z2603 113),(R Z4184 u78 78),(R (R Z6991 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7358 u16 16) u92 92),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1979,(R Z2888 u128 128),(R (R (R Z4845 u8 8) u27 27) u72 72)⟩,⟨⟨(R Z774 u95 95),(R Z7598 u30 30),(R Z774 u95 95),(R Z774 u95 95)⟩,(R u107 Z2227 107),(R (R Z3181 u30 30) u64 64),(R Z5300 u15 15)⟩,⟨Z1098,(R Z2456 u64 64),Z3793,Z6718⟩,⟨(R (R Z1407 u92 92) u95 95),Z2668,(R Z4424 u27 27),(R (R (R Z7144 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7227,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u113 (R u65 Z1714 65) 113),Z2750,(R Z4708 u63 63)⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z7417,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,Z2049,Z2986,(R (R Z4879 u8 8) u72 72)⟩,⟨⟨(R Z932 u86 86),Z7675,(R Z932 u86 86),(R Z932 u86 86)⟩,(R u107 Z2270 107),Z3352,(R Z5624 u63 63)⟩,⟨(R u31 (R u23 Z1166 23) 31),(R u113 Z2515 113),Z3878,(R (R (R Z6931 u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7294 u16 16),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u107 Z1815 107),Z2827,(R (R (R Z4778 u8 8) u15 15) u72 72)⟩,⟨⟨(R u76 Z499 76),(R Z7449 u92 92),(R u76 Z499 76),(R u76 Z499 76)⟩,Z2083,(R u107 Z3035 107),(R (R (R Z4903 u8 8) u63 63) u72 72)⟩,⟨⟨Z1000,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z1000,Z1000⟩,(R u109 Z2323 109),Z3498,Z5792⟩,⟨(R Z1302 u93 93),(R u113 Z2550 113),(R (R Z4040 u8 8) u72 72),Z6964⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7327 u16 16),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u109 Z1924 109),Z2859,(R (R (R Z4811 u8 8) u72 72) u86 86)⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z7569 u30 30),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,Z2175,(R Z3102 u92 92),(R Z5241 u15 15)⟩,⟨⟨Z1034,Z7843,Z1034,Z1034⟩,(R u109 Z2357 109),Z3710,Z6336⟩,⟨Z1339,(R u113 Z2616 113),(R Z4234 u15 15),(R Z7003 u30 30)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7365 u16 16) u30 30),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1987,(R u113 Z2934 113),(R (R (R Z4860 u8 8) u32 32) u72 72)⟩,⟨⟨(R u76 Z810 76),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u76 Z810 76),(R u76 Z810 76)⟩,(R u107 Z2232 107),Z3191,(R Z5310 u15 15)⟩,⟨Z1105,Z2479,Z3810,(R (R Z6792 u64 64) u128 128)⟩,⟨(R (R Z1411 u92 92) u95 95),Z2674,Z4464,(R (R Z7178 u16 16) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7237 u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1742,Z2771,(R (R (R (R Z4753 u8 8) u72 72) u78 78) u86 86)⟩,⟨⟨(R u1 Z414 1),Z7423,(R u1 Z414 1),(R u1 Z414 1)⟩,Z2054,Z2990,(R (R Z4884 u8 8) u72 72)⟩,⟨⟨(R Z983 u87 87),Z7683,(R Z983 u87 87),(R Z983 u87 87)⟩,(R u107 Z2274 107),Z3378,(R (R Z5666 u27 27) u32 32)⟩,⟨(R u23 Z1205 23),(R u113 Z2519 113),(R (R (R Z3982 u8 8) u15 15) u72 72),(R Z6936 u92 92)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7301 u16 16),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1856,(R Z2837 u87 87),(R (R (R (R Z4783 u8 8) u15 15) u63 63) u72 72)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z7459 u30 30),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,Z2096,(R u107 Z3044 107),(R (R Z5070 u15 15) u78 78)⟩,⟨⟨Z1005,(R (R (R Z7781 u30 30) u64 64) u128 128),Z1005,Z1005⟩,(R u109 Z2328 109),Z3613,Z5818⟩,⟨Z1307,(R u113 Z2554 113),(R (R Z4122 u15 15) u78 78),(R (R Z6970 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z7339 u16 16),(R Z165 u12 12),(R Z165 u12 12)⟩,Z1943,Z2869,(R (R Z4835 u8 8) u72 72)⟩,⟨⟨Z618,(R Z7578 u92 92),Z618,Z618⟩,Z2202,(R u45 (R u29 Z3115 29) 45),(R (R Z5253 u15 15) u27 27)⟩,⟨(R Z1041 u92 92),(R u109 Z2363 109),Z3756,(R Z6556 u92 92)⟩,⟨Z1350,Z2651,(R Z4340 u86 86),Z7018⟩⟩,⟨⟨⟨Z244,(R Z7379 u16 16),Z244,Z244⟩,Z1991,Z2958,(R (R (R Z4864 u8 8) u32 32) u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7632 u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u107 Z2237 107),(R Z3206 u128 128),(R Z5378 u32 32)⟩,⟨Z1114,(R Z2485 u128 128),Z3830,Z6904⟩,⟨Z1558,Z2680,(R Z4496 u27 27),Z7190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7201 u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1665,(R u113 Z2719 113),(R Z4584 u32 32)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z7393 u16 16),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z2006,Z2971,(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7648 u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u43 Z2243 43),(R (R Z3260 u95 95) u128 128),(R Z5500 u86 86)⟩,⟨(R u23 Z1158 23),(R u113 Z2507 113),Z3860,(R Z6918 u16 16)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7253 u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1774,(R Z2784 u86 86),(R (R (R Z4766 u8 8) u72 72) u78 78)⟩,⟨⟨Z455,(R (R Z7433 u64 64) u128 128),Z455,Z455⟩,Z2063,Z2995,(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z989,(R (R (R Z7696 u64 64) u92 92) u128 128),Z989,Z989⟩,(R u45 Z2300 45),Z3452,(R Z5774 u32 32)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R u49 Z2525 49),(R (R (R Z4004 u8 8) u27 27) u72 72),(R (R Z6945 u64 64) u128 128)⟩⟩,⟨⟨⟨Z88,(R (R Z7311 u16 16) u30 30),Z88,Z88⟩,Z1885,Z2844,(R (R (R (R Z4801 u8 8) u27 27) u72 72) u86 86)⟩,⟨⟨(R u107 Z557 107),(R (R Z7485 u64 64) u128 128),(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z2101 u72 72),(R Z3073 u64 64),(R (R (R Z5210 u15 15) u27 27) u86 86)⟩,⟨⟨Z1019,(R (R (R Z7795 u30 30) u64 64) u128 128),Z1019,Z1019⟩,(R u45 Z2334 45),Z3639,(R Z5872 u63 63)⟩,⟨Z1316,(R u49 Z2576 49),(R (R Z4144 u27 27) u78 78),(R (R Z6981 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u76 Z187 76),(R u76 Z187 76)⟩,Z1967,Z2879,(R (R (R Z4841 u8 8) u27 27) u72 72)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z7593 u92 92),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u43 Z2213 43),(R u109 Z3145 109),(R Z5283 u15 15)⟩,⟨(R (R Z1093 u86 86) u93 93),(R u109 (R u107 Z2420 107) 109),Z3762,Z6658⟩,⟨(R Z1355 u92 92),Z2662,(R Z4360 u86 86),(R (R Z7035 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7218 u30 30),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1676 u92 92) u95 95) u128 128),Z2734,Z4684⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z7411,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,Z2046,Z2979,(R (R (R Z4875 u8 8) u63 63) u72 72)⟩,⟨⟨Z924,(R (R (R Z7659 u30 30) u64 64) u128 128),Z924,Z924⟩,(R u43 Z2248 43),Z3326,(R Z5614 u32 32)⟩,⟨(R u31 (R u23 Z1162 23) 31),(R u113 Z2511 113),Z3874,(R Z6925 u16 16)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7288,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1780,Z2815,(R (R (R (R Z4772 u8 8) u15 15) u27 27) u72 72)⟩,⟨⟨Z484,Z7442,Z484,Z484⟩,Z2078,(R u107 Z3028 107),(R (R (R Z4900 u8 8) u63 63) u72 72)⟩,⟨⟨Z994,(R (R Z7729 u64 64) u128 128),Z994,Z994⟩,(R u109 Z2316 109),Z3491,(R Z5786 u32 32)⟩,⟨Z1283,(R u49 Z2529 49),(R (R Z4028 u8 8) u72 72),Z6960⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7322 u16 16) u92 92),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1889,Z2852,(R (R (R Z4808 u8 8) u72 72) u86 86)⟩,⟨⟨(R u76 Z609 76),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u76 Z609 76),(R u76 Z609 76)⟩,(R u109 (R u107 Z2140 107) 109),(R Z3099 u128 128),(R (R Z5219 u15 15) u86 86)⟩,⟨⟨Z1027,Z7834,Z1027,Z1027⟩,(R u45 Z2338 45),Z3671,Z6086⟩,⟨Z1323,(R u113 Z2604 113),(R (R Z4188 u63 63) u78 78),(R Z6997 u92 92)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7360 u16 16) u92 92),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1980,(R u49 Z2902 49),(R (R (R Z4846 u8 8) u27 27) u72 72)⟩,⟨⟨(R Z775 u95 95),(R Z7599 u30 30),(R Z775 u95 95),(R Z775 u95 95)⟩,(R u107 Z2228 107),(R (R Z3182 u30 30) u64 64),(R Z5301 u15 15)⟩,⟨Z1099,(R Z2457 u16 16),Z3794,(R Z6766 u16 16)⟩,⟨(R (R Z1408 u92 92) u95 95),Z2669,Z4448,(R Z7173 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7228 u92 92),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u113 (R u65 Z1720 65) 113),Z2754,Z4716⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z7419,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,Z2050,Z2987,(R (R Z4880 u8 8) u72 72)⟩,⟨⟨Z933,Z7678,Z933,Z933⟩,(R u107 Z2271 107),Z3357,(R Z5646 u63 63)⟩,⟨(R u23 Z1167 23),(R u113 Z2516 113),Z3879,Z6933⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7295 u16 16),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u107 Z1818 107),Z2830,(R (R (R Z4779 u8 8) u15 15) u72 72)⟩,⟨⟨(R u76 Z500 76),(R Z7451 u92 92),(R u76 Z500 76),(R u76 Z500 76)⟩,Z2086,(R u107 Z3037 107),(R (R (R Z5058 u15 15) u78 78) u86 86)⟩,⟨⟨Z1001,(R Z7764 u92 92),Z1001,Z1001⟩,(R u109 Z2325 109),Z3506,Z5797⟩,⟨Z1304,(R u113 Z2551 113),(R (R Z4042 u8 8) u72 72),Z6965⟩⟩,⟨⟨⟨Z139,(R Z7328 u16 16),Z139,Z139⟩,(R u109 Z1925 109),(R Z2865 u64 64),(R (R (R (R Z4812 u8 8) u63 63) u72 72) u86 86)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z7574,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z2176,(R (R Z3103 u92 92) u128 128),(R Z5244 u15 15)⟩,⟨⟨(R Z1036 u92 92),(R (R Z7851 u64 64) u128 128),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u109 Z2358 109),Z3712,Z6452⟩,⟨Z1340,(R u113 Z2617 113),(R Z4236 u15 15),(R Z7005 u30 30)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7366 u16 16) u30 30),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1988,(R u113 Z2937 113),(R (R (R Z4861 u8 8) u32 32) u72 72)⟩,⟨⟨Z813,Z7619,Z813,Z813⟩,(R u107 Z2233 107),Z3202,(R (R Z5353 u27 27) u32 32)⟩,⟨Z1107,(R Z2482 u128 128),Z3813,(R (R Z6828 u64 64) u128 128)⟩,⟨Z1428,Z2676,(R (R Z4474 u27 27) u32 32),(R Z7184 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7238 u92 92),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1754,Z2774,(R (R (R (R Z4756 u8 8) u27 27) u72 72) u78 78)⟩,⟨⟨(R u65 Z437 65),(R Z7424 u92 92),(R u65 Z437 65),(R u65 Z437 65)⟩,Z2055,Z2991,(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R Z984 u87 87),(R (R Z7684 u64 64) u128 128),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u107 (R u76 Z2275 76) 107),Z3412,(R (R Z5667 u27 27) u32 32)⟩,⟨Z1214,(R u113 Z2521 113),(R (R (R Z3984 u8 8) u15 15) u72 72),(R Z6937 u30 30)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7303 u16 16),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1858,(R Z2838 u87 87),(R (R (R Z4784 u8 8) u72 72) u86 86)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,(R Z2097 u72 72),(R u107 Z3045 107),(R Z5121 u78 78)⟩,⟨⟨Z1006,(R Z7783 u30 30),Z1006,Z1006⟩,(R u45 Z2330 45),Z3620,Z5819⟩,⟨Z1309,(R u113 Z2555 113),(R (R Z4124 u15 15) u78 78),Z6971⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1955,Z2870,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z7579 u30 30),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z2203,(R u109 Z3134 109),(R (R Z5255 u15 15) u27 27)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R u45 (R u43 Z2383 43) 45),Z3758,(R (R (R Z6598 u30 30) u64 64) u128 128)⟩,⟨Z1351,Z2652,(R Z4350 u86 86),Z7023⟩⟩,⟨⟨⟨Z247,(R (R (R Z7382 u16 16) u64 64) u128 128),Z247,Z247⟩,Z1992,Z2959,(R (R (R Z4865 u8 8) u32 32) u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7633 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u107 Z2238 107),(R Z3207 u128 128),(R (R Z5381 u32 32) u63 63)⟩,⟨(R u31 (R u23 Z1150 23) 31),(R Z2486 u128 128),Z3848,Z6905⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R u49 Z2688 49),(R Z4558 u32 32),Z7191⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7215,(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1672 u92 92) u95 95),(R u113 Z2720 113),Z4632⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,Z2032,Z2973,(R (R Z4871 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7650 u92 92),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z2244 43),(R (R Z3261 u95 95) u128 128),(R (R Z5502 u63 63) u86 86)⟩,⟨(R u31 (R u23 Z1159 23) 31),(R u113 Z2508 113),Z3861,(R Z6919 u16 16)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7255 u92 92),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1775,(R Z2785 u86 86),(R (R (R (R Z4767 u8 8) u63 63) u72 72) u78 78)⟩,⟨⟨Z459,(R Z7434 u92 92),Z459,Z459⟩,Z2066,Z2996,(R (R (R Z4897 u8 8) u63 63) u72 72)⟩,⟨⟨Z990,(R Z7699 u30 30),Z990,Z990⟩,(R u45 Z2311 45),Z3454,(R Z5776 u32 32)⟩,⟨(R (R Z1253 u72 72) u86 86),(R u49 Z2526 49),(R (R (R Z4010 u8 8) u32 32) u72 72),(R Z6949 u92 92)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7316 u16 16),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1886,Z2846,(R (R (R (R Z4803 u8 8) u32 32) u72 72) u86 86)⟩,⟨⟨(R u76 Z592 76),(R (R Z7488 u64 64) u128 128),(R u76 Z592 76),(R u76 Z592 76)⟩,(R u45 (R u43 Z2103 43) 45),(R Z3074 u64 64),(R (R Z5214 u15 15) u86 86)⟩,⟨⟨Z1021,(R (R (R Z7796 u30 30) u64 64) u128 128),Z1021,Z1021⟩,(R u45 Z2335 45),Z3641,Z6044⟩,⟨Z1317,(R u49 Z2579 49),(R Z4172 u78 78),(R Z6983 u30 30)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1969,Z2882,(R (R (R Z4843 u8 8) u27 27) u72 72)⟩,⟨⟨Z772,(R Z7595 u92 92),Z772,Z772⟩,(R u43 Z2222 43),Z3158,(R Z5295 u15 15)⟩,⟨(R (R Z1094 u87 87) u93 93),(R u109 (R u107 Z2421 107) 109),Z3763,(R Z6715 u16 16)⟩,⟨(R Z1356 u92 92),Z2663,(R Z4364 u86 86),(R (R Z7036 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7223,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1677 u92 92) u128 128),Z2748,Z4688⟩,⟨⟨Z341,Z7412,Z341,Z341⟩,Z2047,Z2983,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨(R Z930 u86 86),Z7673,(R Z930 u86 86),(R Z930 u86 86)⟩,(R u43 Z2250 43),Z3328,(R Z5615 u32 32)⟩,⟨(R u31 (R u23 Z1163 23) 31),(R u113 Z2512 113),Z3875,(R Z6927 u16 16)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7289 u64 64) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1781,Z2818,(R (R (R (R Z4774 u8 8) u15 15) u32 32) u72 72)⟩,⟨⟨(R u76 Z488 76),(R (R Z7443 u64 64) u128 128),(R u76 Z488 76),(R u76 Z488 76)⟩,Z2080,(R u107 Z3031 107),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z998,(R (R Z7732 u64 64) u128 128),Z998,Z998⟩,(R u109 Z2317 109),Z3495,Z5789⟩,⟨Z1284,(R u49 Z2530 49),(R (R Z4032 u8 8) u72 72),(R Z6961 u92 92)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7323 u16 16) u30 30),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u45 Z1892 45),Z2853,(R (R (R Z4809 u8 8) u72 72) u86 86)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z7567,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,(R u109 (R u107 Z2141 107) 109),(R (R Z3100 u92 92) u128 128),(R (R (R Z5221 u15 15) u63 63) u86 86)⟩,⟨⟨Z1028,Z7837,Z1028,Z1028⟩,(R u45 Z2339 45),Z3675,(R Z6270 u16 16)⟩,⟨Z1327,(R u113 Z2605 113),(R (R Z4206 u15 15) u27 27),(R Z6999 u92 92)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1982,(R u113 Z2924 113),(R (R (R (R Z4848 u8 8) u27 27) u63 63) u72 72)⟩,⟨⟨(R Z776 u95 95),(R Z7601 u30 30),(R Z776 u95 95),(R Z776 u95 95)⟩,(R u107 Z2229 107),(R Z3183 u30 30),(R Z5304 u15 15)⟩,⟨Z1101,(R (R Z2458 u16 16) u64 64),Z3799,(R Z6775 u16 16)⟩,⟨(R (R Z1409 u92 92) u95 95),Z2671,Z4458,(R Z7175 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7234,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u113 (R u65 Z1723 65) 113),Z2757,Z4724⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z7421,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,Z2051,Z2988,(R (R Z4881 u8 8) u72 72)⟩,⟨⟨(R Z934 u86 86),Z7679,(R Z934 u86 86),(R Z934 u86 86)⟩,(R u107 (R u76 Z2272 76) 107),Z3359,(R (R Z5663 u27 27) u32 32)⟩,⟨Z1201,(R u113 Z2517 113),Z3881,Z6934⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7296 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1837,(R Z2835 u87 87),(R (R (R Z4781 u8 8) u15 15) u72 72)⟩,⟨⟨(R u76 Z501 76),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u76 Z501 76),(R u76 Z501 76)⟩,Z2089,(R u107 Z3041 107),(R (R Z5060 u15 15) u78 78)⟩,⟨⟨Z1003,(R (R (R Z7765 u64 64) u92 92) u128 128),Z1003,Z1003⟩,(R u109 Z2326 109),Z3553,Z5798⟩,⟨(R Z1305 u93 93),(R u113 Z2552 113),(R (R Z4044 u8 8) u72 72),Z6966⟩⟩,⟨⟨⟨Z141,(R Z7330 u16 16),Z141,Z141⟩,(R u109 Z1930 109),(R Z2866 u64 64),(R (R (R Z4828 u8 8) u32 32) u72 72)⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z7576,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,Z2178,(R (R Z3104 u92 92) u128 128),(R Z5245 u15 15)⟩,⟨(R Z1037 u92 92),(R u109 Z2360 109),Z3713,(R Z6456 u92 92)⟩,⟨Z1342,Z2645,(R Z4276 u32 32),(R Z7006 u30 30)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7368 u16 16) u30 30),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1989,Z2942,(R (R (R Z4862 u8 8) u32 32) u72 72)⟩,⟨⟨(R u76 Z822 76),Z7628,(R u76 Z822 76),(R u76 Z822 76)⟩,(R u107 Z2234 107),Z3203,(R (R Z5362 u27 27) u63 63)⟩,⟨Z1108,Z2483,Z3817,(R (R (R Z6847 u64 64) u92 92) u128 128)⟩,⟨(R u31 (R u29 Z1477 29) 31),Z2677,(R (R Z4476 u27 27) u32 32),(R Z7186 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7244,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1755,Z2777,(R (R (R (R Z4758 u8 8) u32 32) u72 72) u78 78)⟩,⟨⟨(R u65 Z440 65),(R Z7425 u30 30),(R u65 Z440 65),(R u65 Z440 65)⟩,Z2057,Z2992,(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R Z985 u87 87),(R (R Z7687 u64 64) u128 128),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u107 Z2276 107),Z3417,(R (R Z5669 u27 27) u32 32)⟩,⟨Z1245,Z2522,(R (R Z3998 u8 8) u72 72),Z6940⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7305 u16 16),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1875,Z2840,(R (R (R Z4789 u8 8) u32 32) u72 72)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z7475,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,(R Z2098 u72 72),Z3047,(R (R (R Z5137 u27 27) u63 63) u78 78)⟩,⟨⟨Z1009,(R (R (R Z7786 u30 30) u64 64) u128 128),Z1009,Z1009⟩,(R u45 Z2331 45),Z3633,Z5828⟩,⟨Z1310,(R u113 Z2556 113),(R (R Z4130 u78 78) u86 86),(R Z6972 u92 92)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z7344 u16 16) u30 30),(R u76 Z176 76),(R u76 Z176 76)⟩,Z1956,Z2872,(R (R (R Z4837 u8 8) u63 63) u72 72)⟩,⟨⟨(R u109 Z657 109),Z7584,(R u109 Z657 109),(R u109 Z657 109)⟩,Z2204,(R u109 Z3137 109),(R (R (R Z5257 u15 15) u27 27) u63 63)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R u45 (R u43 Z2393 43) 45),Z3759,(R (R (R Z6600 u30 30) u64 64) u128 128)⟩,⟨Z1352,Z2653,(R Z4352 u86 86),(R (R Z7026 u64 64) u128 128)⟩⟩,⟨⟨⟨Z267,(R (R (R Z7387 u16 16) u64 64) u128 128),Z267,Z267⟩,Z1993,Z2962,(R (R (R Z4866 u8 8) u32 32) u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7639,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u107 Z2239 107),(R Z3208 u128 128),(R Z5439 u86 86)⟩,⟨(R u23 Z1151 23),(R u49 Z2490 49),Z3849,Z6913⟩,⟨(R (R Z1568 u78 78) u93 93),(R u113 Z2708 113),(R Z4572 u32 32),(R Z7192 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14366 ok14366)
