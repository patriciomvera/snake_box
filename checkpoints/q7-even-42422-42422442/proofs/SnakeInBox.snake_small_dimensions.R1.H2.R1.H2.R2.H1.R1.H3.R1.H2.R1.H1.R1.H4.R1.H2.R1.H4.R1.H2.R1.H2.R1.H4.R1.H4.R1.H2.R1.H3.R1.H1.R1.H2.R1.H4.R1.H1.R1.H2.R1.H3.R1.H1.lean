import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s40457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056315) (lf 1062957274937262148) (lf 57349)) (node (lf 1044936280432230564) (lf 109964249595934) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 141300197695649) (lf 109962706092078) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345375905) (lf 1044957718626762766) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10268778629) (lf 3440913) (lf 936852088397725744) (lf 10268778629)) (node (lf 132504104607917) (lf 1080971125838446656) (lf 132504104607917) (lf 132504104607917)) (node (lf 8560262142083443769540) (lf 918836583665713198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 1004410480854859824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220755) (lf 3375425) (lf 1153049060707205182) (lf 1220755)) (node (lf 135802505322663) (lf 11543969816) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353737) (lf 9298167919530025418806) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104396091597) (lf 1062937482117349384) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14832607393) (lf 3260777) (lf 14832607393) (lf 14832607393)) (node (lf 9224227823600260169882) (lf 113254932529182) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272265) (lf 131954818023496) (lf 15101272265) (lf 15101272265)) (node (lf 16846332147) (lf 1153051256509267982) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1335431) (lf 14020088509751603462204) (lf 6936741473815424745508) (lf 1335431)) (node (lf 1053936882281627786) (lf 112163273670732) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 46734143692805) (lf 1080963977670688822) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876131) (lf 116011094507580) (lf 1876131) (lf 1876131))) (node (node (lf 11476885643) (lf 3359007) (lf 1153052358302613552) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 1008918479804039244) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8634004080183119200394) (lf 927853678659469358) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 1004410481660166204) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2080563207) (lf 3375433) (lf 1153052362060709992) (lf 2080563207)) (node (lf 12416639129) (lf 7379535382582227583000) (lf 12416639129) (lf 12416639129)) (node (lf 102762089264516544363790356) (lf 9150503897146556252218) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503521126143666995246) (lf 936853185225015304) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 352291) (lf 3482023) (lf 352291) (lf 352291)) (node (lf 139100906021037) (lf 864793387331960862) (lf 139100906021037) (lf 139100906021037)) (node (lf 104576584825608356753915930) (lf 123159127523406) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13724936103172250566740) (lf 855774099891798052) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 11074084997) (lf 141304224686273) (lf 140751448342564) (lf 11074084997)) (node (lf 15906349229) (lf 1597486) (lf 15906349229) (lf 15906349229)) (node (lf 8412670172895966150788) (lf 1117002670294368328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 1004406082002976804) (lf 7852630117) (lf 7852630117))) (node (node (lf 43433863667727) (lf 3326247) (lf 9002893914660080746552) (lf 43433863667727)) (node (lf 16443220133) (lf 1135030264486920288) (lf 16443220133) (lf 16443220133)) (node (lf 14832771277) (lf 15033172014) (lf 14832771277) (lf 14832771277)) (node (lf 7181262891) (lf 1099000917779185732) (lf 7181262891) (lf 7181262891))) (node (node (lf 84628054252196339615170568) (lf 3457359) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136902151184537) (lf 8265060162915189489688) (lf 136902151184537) (lf 136902151184537)) (node (lf 974871) (lf 138550948364346) (lf 974871) (lf 974871)) (node (lf 1657386792662171752) (lf 855771899660582926) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1368103) (lf 3473785) (lf 1368103) (lf 1368103)) (node (lf 35738356211759) (lf 1008916274136809502) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321749) (lf 136354475212896) (lf 6510321749) (lf 6510321749)) (node (lf 8121147507) (lf 140748898172970) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11208302727) (lf 3227907) (lf 1153022671085568042) (lf 11208302727)) (node (lf 61027123585067) (lf 918841538850160698) (lf 61027123585067) (lf 61027123585067)) (node (lf 57730333745221) (lf 1135030262943416416) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003074085041038983332) (lf 140752454991910) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1812111379) (lf 3326259) (lf 8707908141265799938108) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 864774695634059288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 131405532717199) (lf 7822284278442500816950) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722662989) (lf 140753327874156) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 2080595979) (lf 3318163) (lf 2080595979) (lf 2080595979)) (node (lf 94905178124557991190806554) (lf 136349643374616) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002143725928598) (lf 123158187999296) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 132507057856689) (lf 1153022669206519822) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416589991) (lf 918841536568459288) (lf 12416589991) (lf 12416589991)) (node (lf 35738356228145) (lf 1008922871206674462) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826911) (lf 114358336872456) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164312) (lf 846777895753318456) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 155655) (lf 8255266875) (lf 130855843659886) (lf 155655)) (node (lf 1044936280432214152) (lf 123158389325854) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 9445602264933595545760) (lf 123156845821998) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005126304) (lf 1004396185324437524) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 900803497552822404) (lf 3522835) (lf 8560145030894435418160) (lf 900803497552822404)) (node (lf 11289668611578869858322) (lf 1135014321366990912) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8560262142083443769480) (lf 1135009369000722478) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196226605860044900) (lf 1071979318672736304) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14295441557) (lf 3506497) (lf 1153052359242137662) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 1080947480969199640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1080987069898670280) (lf 138550679928886) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 139104127393965) (lf 936838891573641224) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10551960965571011592206) (lf 3195245) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1423205656265465914) (lf 136347495284766) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 14564270233) (lf 113263388508236) (lf 14564270233) (lf 14564270233)) (node (lf 9224480056519836713138) (lf 1062937482922655764) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597579) (lf 141304224719085) (lf 1153018272636338212) (lf 1597579)) (node (lf 11879686315) (lf 136350985551939) (lf 11879686315) (lf 11879686315)) (node (lf 97926681115941660810297348) (lf 864793394579767354) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 14161674400) (lf 1892515) (lf 1892515))) (node (node (lf 1417349) (lf 3490079) (lf 8707718984583891894322) (lf 1417349)) (node (lf 16443187379) (lf 13691805772) (lf 16443187379) (lf 16443187379)) (node (lf 12249124504285601153092) (lf 13690830894) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15638241481) (lf 1062972120223285308) (lf 15638241481) (lf 15638241481))) (node (node (lf 12282175639) (lf 3490121) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 8855274908481676066840) (lf 136902151184567) (lf 136902151184567)) (node (lf 8117540287063797563540) (lf 9298086856935755857978) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192058063) (lf 1044949471886901256) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1400995) (lf 3424627) (lf 1400995) (lf 1400995)) (node (lf 16980123837) (lf 1116994970222805022) (lf 16980123837) (lf 16980123837)) (node (lf 1810587) (lf 8855446078252865290324) (lf 1810587) (lf 1810587)) (node (lf 16443662549) (lf 140748495519780) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1613957) (lf 141303956119745) (lf 1153018272770555942) (lf 1613957)) (node (lf 26941189349391) (lf 1008913531129298998) (lf 26941189349391) (lf 26941189349391)) (node (lf 6912860231) (lf 1008918478260535372) (lf 6912860231) (lf 6912860231)) (node (lf 7852564517) (lf 1062972118612672548) (lf 7852564517) (lf 7852564517))) (node (node (lf 113259295359110) (lf 3309867) (lf 1153051259327840312) (lf 113259295359110)) (node (lf 1098981675520901268) (lf 1135039060579942512) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 15906611405) (lf 16643981358) (lf 15906611405) (lf 15906611405)) (node (lf 15906726059) (lf 17181597904) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715631349911) (lf 3391829) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638710399019) (lf 9150512885654113337368) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 8265060184905422045248) (lf 1777863) (lf 1777863)) (node (lf 132507192107241) (lf 1062937482520002574) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10847144907794593103878) (lf 3219847) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 34638576082975) (lf 927853678659469342) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389369941) (lf 138555109113976) (lf 8389369941) (lf 8389369941)) (node (lf 7986798647) (lf 855780696961564720) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 936853187506716714) (lf 13355835527)) (node (lf 61026049777679) (lf 1116994970222878778) (lf 61026049777679) (lf 61026049777679)) (node (lf 12101532535098123534344) (lf 16644407416) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7047274567) (lf 1004410480452206634) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013723795) (lf 3178809) (lf 1153051259596275772) (lf 12013723795)) (node (lf 105015777091763) (lf 1134990677302820888) (lf 105015777091763) (lf 105015777091763)) (node (lf 8781650092566125297806) (lf 109963377180726) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314408036) (lf 936826796945555464) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1269907) (lf 3473761) (lf 1269907) (lf 1269907)) (node (lf 138001394393267) (lf 105564659515422) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901717) (lf 136352327729216) (lf 8120901717) (lf 8120901717)) (node (lf 141303419314385) (lf 936853185627668494) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15637880999) (lf 10200834072) (lf 15637880999) (lf 15637880999)) (node (lf 1441187619047669808) (lf 1080987063388209182) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843423) (lf 1099000913752653832) (lf 1843423) (lf 1843423)) (node (lf 13872496543862660726840) (lf 1098979474886524984) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16846315707) (lf 1099005863165591656) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 286750) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 581699) (lf 1409070) (lf 581699) (lf 581699)) (node (lf 876647) (lf 122609506353172) (lf 876647) (lf 876647))) (node (node (lf 2885902347) (lf 3293461) (lf 936856486444302384) (lf 2885902347)) (node (lf 12550856883) (lf 954873085252239432) (lf 12550856883) (lf 12550856883)) (node (lf 7181279307) (lf 954868679756480558) (lf 7181279307) (lf 7181279307)) (node (lf 13282196226605860028488) (lf 1004410480989077554) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 14295408773) (lf 3195205) (lf 1153055658179723332) (lf 14295408773)) (node (lf 66524816023607) (lf 6863008534118911098904) (lf 66524816023607) (lf 66524816023607)) (node (lf 679955) (lf 105565599039546) (lf 679955) (lf 679955)) (node (lf 9298240007368015970476) (lf 936845488643506184) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 86441664369572064459407374) (lf 3162479) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559227) (lf 864791188308672542) (lf 12953559227) (lf 12953559227)) (node (lf 1007709) (lf 9298167931624653324364) (lf 1007709) (lf 1007709)) (node (lf 68727329415253) (lf 8707709960891962720276) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1409359877) (lf 9445872513900345000124) (lf 7010609514903689986084) (lf 1409359877)) (node (lf 130303739125925) (lf 1409091) (lf 130303739125925) (lf 130303739125925)) (node (lf 125908377215173) (lf 1080966176693944378) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 134154579869812) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3227941) (lf 936852088934596664) (lf 1171471)) (node (lf 16443138213) (lf 1080980471888609364) (lf 16443138213) (lf 16443138213)) (node (lf 1495254456089550916) (lf 1135020364117164078) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 16712016073) (lf 140750105600060) (lf 16712016073) (lf 16712016073))) (node (node (lf 1253401) (lf 3391821) (lf 1253401) (lf 1253401)) (node (lf 1581241) (lf 7822284261949826400280) (lf 1581241) (lf 1581241)) (node (lf 729159) (lf 9150539925943575281722) (lf 729159) (lf 729159)) (node (lf 131957436268750) (lf 140751448113160) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1315106069256880132) (lf 3277173) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1548461) (lf 927847081589604382) (lf 1548461) (lf 1548461)) (node (lf 1728715) (lf 9150666041026793046100) (lf 1728715) (lf 1728715)) (node (lf 16712114405) (lf 1098969579281874982) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1006706695) (lf 1157563659344150720) (lf 1153024869840420902) (lf 1006706695)) (node (lf 61026184060967) (lf 12214255651) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512007) (lf 13825835086) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1004396186532397094) (lf 15638241477) (lf 15638241477))) (node (node (lf 3288457225) (lf 3178801) (lf 8707718990081450033212) (lf 3288457225)) (node (lf 1499191) (lf 1135043456478969976) (lf 1499191) (lf 1499191)) (node (lf 12322920488879339945998) (lf 7600896327959819272246) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846250155) (lf 1071984269629177960) (lf 16846250155) (lf 16846250155))) (node (node (lf 6789122479188201341064) (lf 3359063) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33539064487963) (lf 9150539907251877609496) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023635) (lf 112163071557696) (lf 2023635) (lf 2023635)) (node (lf 141303419363561) (lf 936838891976294414) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 15503646887) (lf 3506557) (lf 15503646887) (lf 15503646887)) (node (lf 105565935583414) (lf 1135019264605519902) (lf 105565935583414) (lf 105565935583414)) (node (lf 16980386013) (lf 1004393985495842824) (lf 16980386013) (lf 16980386013)) (node (lf 16577880247) (lf 1062946279820984368) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1062963872678117418) (lf 1122313)) (node (lf 1450033) (lf 13087752250) (lf 1450033) (lf 1450033)) (node (lf 128107132035271) (lf 918834384642424878) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 1071979318270083114) (lf 7986798631) (lf 7986798631))) (node (node (lf 46730922074131) (lf 3440955) (lf 8707746012778725933118) (lf 46730922074131)) (node (lf 135802505339063) (lf 837764098891923480) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085573325) (lf 112162400469046) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104396091627) (lf 747685508200841224) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12550627467) (lf 3162467) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 123156845821982) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 112163608428616) (lf 6510288921) (lf 6510288921)) (node (lf 9445818464107210014896) (lf 9002893891570336563214) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 15637815461) (lf 13087637534) (lf 15637815461) (lf 15637815461)) (node (lf 141300197744825) (lf 1135039055815114782) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348696) (lf 1004396184921784334) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956283577) (lf 1062952876890751036) (lf 141303956283577) (lf 141303956283577))))) (node (node (node (node (lf 1335429) (lf 68727329366077) (lf 140753327358060) (lf 1335429)) (node (lf 129205167038635) (lf 100067102187574) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663171) (lf 918834391085056054) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 122606553661476) (lf 1892581) (lf 1892581))) (node (node (lf 1400971) (lf 3424537) (lf 1098992670099800112) (lf 1400971)) (node (lf 16308986035) (lf 1135017070347386952) (lf 16308986035) (lf 16308986035)) (node (lf 13893214411) (lf 1135012667535654958) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 1044957721445335096) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1677910035) (lf 3342661) (lf 140753327751276) (lf 1677910035)) (node (lf 1405189058732695606) (lf 8264961083723387158552) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1728659) (lf 109963645616186) (lf 1728659) (lf 1728659)) (node (lf 62129856929871) (lf 936852085713371144) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 123708011454617) (lf 3375473) (lf 123708011454617) (lf 123708011454617)) (node (lf 12685107373) (lf 1008906378532012062) (lf 12685107373) (lf 12685107373)) (node (lf 679963) (lf 136353133035596) (lf 679963) (lf 679963)) (node (lf 68727329300565) (lf 1062963871201722388) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630683653) (lf 141304224751857) (lf 936853187104063524) (lf 4630683653)) (node (lf 130304007577765) (lf 138549404860462) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172896167502018) (lf 12886310976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 17181696160) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154239495) (lf 3162407) (lf 7231979461982978293816) (lf 3154239495)) (node (lf 12416491669) (lf 14228676692) (lf 12416491669) (lf 12416491669)) (node (lf 15906480331) (lf 1117009263874179118) (lf 15906480331) (lf 15906480331)) (node (lf 8255283307) (lf 1071979319612260414) (lf 8255283307) (lf 8255283307))) (node (node (lf 31337759285257) (lf 3539277) (lf 31337759285257) (lf 31337759285257)) (node (lf 2039993) (lf 9150485864056349065240) (lf 2039993) (lf 2039993)) (node (lf 974931) (lf 9150666026733141884986) (lf 974931) (lf 974931)) (node (lf 62129856946281) (lf 792721504877281294) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15369347237) (lf 3375481) (lf 15369347237) (lf 15369347237)) (node (lf 1564735) (lf 1116998268757737502) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 138552693194836) (lf 1663131) (lf 1663131)) (node (lf 16980549845) (lf 846770199171924010) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4764852231) (lf 3162371) (lf 936845490925207594) (lf 4764852231)) (node (lf 34637770743847) (lf 900827140340645946) (lf 34637770743847) (lf 34637770743847)) (node (lf 1646665) (lf 1135023665873649748) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1004407181648838694) (lf 15906676901) (lf 15906676901))) (node (node (lf 149536802717704) (lf 3195187) (lf 1153029269363392572) (lf 149536802717704)) (node (lf 65424767508519) (lf 16912769148) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912858267791) (lf 9150422830154240180278) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930667) (lf 1071986468652433516) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7969822190145161576584) (lf 3539287) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638576115755) (lf 9298167903037351002136) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 9298113881832055013440) (lf 1826967) (lf 1826967)) (node (lf 141303419363505) (lf 936845489046159374) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879637157) (lf 107213927677976) (lf 11879637157) (lf 11879637157)) (node (lf 12819316918) (lf 1080977167783411742) (lf 12819316918) (lf 12819316918)) (node (lf 1810645) (lf 1004406080123928584) (lf 1810645) (lf 1810645)) (node (lf 66528440393785) (lf 846774597218435122) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 9740205143286557491204) (lf 3293449) (lf 936849889374437424) (lf 9740205143286557491204)) (node (lf 7583834161) (lf 927847081589604387) (lf 7583834161) (lf 7583834161)) (node (lf 119310502109321) (lf 1116992771199516718) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 1004403883784994864) (lf 15638257863) (lf 15638257863))) (node (node (lf 1243039678052057092) (lf 3277117) (lf 1071971073275052094) (lf 1243039678052057092)) (node (lf 135802505322675) (lf 954857689203769368) (lf 135802505322675) (lf 135802505322675)) (node (lf 132506252353743) (lf 8855392018564662329398) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104127639725) (lf 855771899257929736) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1319061) (lf 3342691) (lf 1319061) (lf 1319061)) (node (lf 9224227824150620029098) (lf 100059182383134) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272277) (lf 116561655005256) (lf 15101272277) (lf 15101272277)) (node (lf 1990771) (lf 1071971070053826574) (lf 1990771) (lf 1990771))) (node (node (lf 15637881009) (lf 105557411520542) (lf 15637881009) (lf 15637881009)) (node (lf 106115557171361) (lf 16912449566) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890896033) (lf 1004406080526581774) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445854497302812229816) (lf 1062953976402378814) (lf 9445854497302812229816) (lf 9445854497302812229816)))))) (node (node (node (node (node (lf 90117) (lf 8389615731) (lf 140750643003460) (lf 90117)) (node (lf 1044931881714614408) (lf 112163272884254) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 141300197630113) (lf 112161729380398) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005191888) (lf 1062972117136277518) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 110511187370117) (lf 3457297) (lf 8707709976285125509168) (lf 110511187370117)) (node (lf 16174817457) (lf 1135012667535654947) (lf 16174817457) (lf 16174817457)) (node (lf 7969930299079227113608) (lf 954865381221548078) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 116012436815920) (lf 1908841) (lf 1908841))) (node (node (lf 14295408787) (lf 3408193) (lf 8781713133058793504830) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 837753097467314200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229322191048) (lf 123157516910646) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139104396091565) (lf 1071944681372106760) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1548437) (lf 3309929) (lf 1548437) (lf 1548437)) (node (lf 1548349) (lf 116553870065694) (lf 1548349) (lf 1548349)) (node (lf 16711950553) (lf 9298276015816687157320) (lf 16711950553) (lf 16711950553)) (node (lf 16443662515) (lf 1153052356020912142) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597575) (lf 141304224768245) (lf 7010528450110397169700) (lf 1597575)) (node (lf 8633913990596238000266) (lf 123158389948512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 55531042086981) (lf 1116992774689718326) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 122608164274236) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3408159) (lf 1153055656837546032) (lf 13624500363)) (node (lf 12685090995) (lf 1117004870861127756) (lf 12685090995) (lf 12685090995)) (node (lf 1679437) (lf 1008918473160097838) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 122609506680892) (lf 16175145189) (lf 16175145189))) (node (node (lf 3691241495) (lf 3408201) (lf 1153055660595642472) (lf 3691241495)) (node (lf 16711622839) (lf 7527109335172172431384) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400632852) (lf 9298077849736501100602) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110620845065368920025317422) (lf 1153025967338799112) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 417827) (lf 3506545) (lf 417827) (lf 417827)) (node (lf 16980091067) (lf 918836583665713182) (lf 16980091067) (lf 16980091067)) (node (lf 1827037) (lf 131955220676686) (lf 1827037) (lf 1827037)) (node (lf 139104933028083) (lf 114360216453156) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 13221568645) (lf 141304224555201) (lf 1153049058962374692) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 837769597188259894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1630279) (lf 1135017068803883080) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1004407181514620964) (lf 7315693637) (lf 7315693637))) (node (node (lf 81605370723245044522893318) (lf 3162411) (lf 1153029269094957112) (lf 81605370723245044522893318)) (node (lf 16443023509) (lf 15033720928) (lf 16443023509) (lf 16443023509)) (node (lf 15906513101) (lf 1117024657037197358) (lf 15906513101) (lf 15906513101)) (node (lf 16040960235) (lf 129757339058284) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330573028832560988168) (lf 3490127) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16711622809) (lf 8855355973274968883224) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038938879508502) (lf 9150485886046581620800) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1657386792662171696) (lf 882793497424855054) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 56628540203047) (lf 3506553) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356211743) (lf 1117002666804314142) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321741) (lf 138553498501216) (lf 6510321741) (lf 6510321741)) (node (lf 8121147495) (lf 801737501433020464) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 936852087995072554) (lf 13355786375)) (node (lf 61026049810447) (lf 954870335869190202) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259970569) (lf 15033794656) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 1004399485335765034) (lf 1892455) (lf 1892455))) (node (node (lf 3422724115) (lf 3359031) (lf 1153049060572987452) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 927825091356770328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131405532684431) (lf 9298023804341949300790) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930637) (lf 140753461993582) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3959676955) (lf 3375457) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559987) (lf 138548666662936) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777753) (lf 9150666030031676768320) (lf 1777753) (lf 1777753)) (node (lf 141303419347153) (lf 936852086116024334) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11879637129) (lf 954870333587488792) (lf 11879637129) (lf 11879637129)) (node (lf 35738222010417) (lf 1117009263874179102) (lf 35738222010417) (lf 35738222010417)) (node (lf 794719) (lf 122609506254856) (lf 794719) (lf 794719)) (node (lf 13872496543863466164280) (lf 855785095008075832) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 548871) (lf 16980599027) (lf 134154378543220) (lf 548871)) (node (lf 1400875) (lf 136352529055774) (lf 1400875) (lf 1400875)) (node (lf 9445602264933595480224) (lf 131952938975278) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 843877) (lf 1004399483859370004) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3178773) (lf 8707718983484380266544) (lf 1138699)) (node (lf 11289920815357227327522) (lf 12886237248) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8560262142083443753096) (lf 12482723886) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960349040712) (lf 1099000916437008432) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10268876933) (lf 3522881) (lf 1062963874422947908) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 1116976278525034520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080987069898653896) (lf 8265006138411358617658) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298240007368016167116) (lf 7231871349203642138632) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10551960982613777399830) (lf 3244397) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1423205656265465914) (lf 138546786975774) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16711884953) (lf 8265096220299510841420) (lf 16711884953) (lf 16711884953)) (node (lf 2007157) (lf 140748226986004) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 141304224653533) (lf 7010564478907416199204) (lf 1597587)) (node (lf 130304007577771) (lf 136352529481848) (lf 130304007577771) (lf 130304007577771)) (node (lf 97926681115943859833552900) (lf 900822191598796858) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 14966980768) (lf 1990891) (lf 1990891))) (node (node (lf 1679493) (lf 3522847) (lf 1153025970157371442) (lf 1679493)) (node (lf 12685041829) (lf 13825064995) (lf 12685041829) (lf 12685041829)) (node (lf 1495245658989871172) (lf 1008919572671741998) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 136905372803273) (lf 1071979319478042684) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12282159251) (lf 3293515) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 9150422813661565763608) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406036) (lf 113262180548666) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1080995317913796814) (lf 1062963870396416008) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1466531) (lf 3178869) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 1135009369000722462) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 9150593983432754987092) (lf 1827019) (lf 1827019)) (node (lf 139104933028069) (lf 792724804620124198) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 13221666949) (lf 141303419248833) (lf 936852087726637094) (lf 13221666949)) (node (lf 61026184060971) (lf 1135007169977434147) (lf 61026184060971) (lf 61026184060971)) (node (lf 98531217785703672605851654) (lf 1117004869317623884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 1071979317867429924) (lf 6778560549) (lf 6778560549))) (node (node (lf 13825597578) (lf 3326251) (lf 1153052358839484472) (lf 13825597578)) (node (lf 1098979476094877844) (lf 16107044899) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8707854109071898132676) (lf 16912449582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 17181573215) (lf 16846282987) (lf 16846282987))) (node (node (lf 88520954912905) (lf 3473749) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638710399003) (lf 113259898847256) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023641) (lf 8855355995265201438784) (lf 2023641) (lf 2023641)) (node (lf 141303419363565) (lf 1071944681774759950) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10847144912192639614982) (lf 3375485) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 34638307647519) (lf 1008918473160097822) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389369933) (lf 1004380791356112904) (lf 8389369933) (lf 8389369933)) (node (lf 16712130803) (lf 882802294725836848) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 8707718980185845383210) (lf 11208417415)) (node (lf 61027123585039) (lf 1135009371618508858) (lf 61027123585039) (lf 61027123585039)) (node (lf 12101532535098123517960) (lf 16912842876) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7047274535) (lf 122609506533418) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013756563) (lf 3211577) (lf 1153052359107919932) (lf 12013756563)) (node (lf 101717107957927) (lf 10200793112) (lf 101717107957927) (lf 101717107957927)) (node (lf 8781650092566125265038) (lf 7822338321638029361206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429734148749317144652) (lf 1152999579059339272) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1269899) (lf 3490145) (lf 1269899) (lf 1269899)) (node (lf 105015911276715) (lf 109962706092062) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385241) (lf 138551351017536) (lf 5973385241) (lf 5973385241)) (node (lf 141303419314353) (lf 8781505941087655018510) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 15637733513) (lf 10939990040) (lf 15637733513) (lf 15637733513)) (node (lf 1441187618913452080) (lf 1117015860944044062) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1827023) (lf 122606285078542) (lf 1827023) (lf 1827023)) (node (lf 13872496542763149099064) (lf 140749837697080) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1106053) (lf 16846250171) (lf 140753058922600) (lf 1106053)) (node (lf 10994736874783047434250) (lf 1335326) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 614467) (lf 837769597792239670) (lf 614467) (lf 614467)) (node (lf 942183) (lf 1044957719029415956) (lf 942183) (lf 942183))) (node (node (lf 5033517067) (lf 3326229) (lf 1153029268558086192) (lf 5033517067)) (node (lf 12282388627) (lf 1008916280780783688) (lf 12282388627) (lf 12282388627)) (node (lf 5167996939) (lf 1008911876090232878) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803303) (lf 1071979318806954034) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1745045) (lf 3227973) (lf 1099005866386817128) (lf 1745045)) (node (lf 66524279136281) (lf 7527091320773662916632) (lf 66524279136281) (lf 66524279136281)) (node (lf 1745107) (lf 7527172404258653405242) (lf 1745107) (lf 1745107)) (node (lf 9298226494919463764140) (lf 1153018270757289992) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12953329817) (lf 3285391) (lf 12953329817) (lf 12953329817)) (node (lf 106115557187757) (lf 918834384642424862) (lf 106115557187757) (lf 106115557187757)) (node (lf 761883) (lf 123158993305676) (lf 761883) (lf 761883)) (node (lf 68727597867109) (lf 1153024868632461332) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 2483101701) (lf 9445872513899808129212) (lf 936852087592419364) (lf 2483101701)) (node (lf 12684992683) (lf 1597612) (lf 12684992683) (lf 12684992683)) (node (lf 117111478853765) (lf 1116994973712973882) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 17181179987) (lf 1990819) (lf 1990819))) (node (node (lf 2080497675) (lf 3260709) (lf 8707709980683172020280) (lf 2080497675)) (node (lf 16443138197) (lf 1117009266760155220) (lf 16443138197) (lf 16443138197)) (node (lf 114912724082885) (lf 13825065006) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579048063176) (lf 140752455172156) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13745439023113) (lf 3440973) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 9150449835259330035736) (lf 12953526425) (lf 12953526425)) (node (lf 974937) (lf 9298113878533520130106) (lf 974937) (lf 974937)) (node (lf 131957436235982) (lf 1153049057083326472) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1315106069256880132) (lf 3309941) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16980091053) (lf 954868679756480542) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 131955623329876) (lf 2056403) (lf 2056403)) (node (lf 16712114389) (lf 140748629737510) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 2617319431) (lf 1157563658807279808) (lf 936853187238281254) (lf 2617319431)) (node (lf 34637904994319) (lf 12215148598) (lf 34637904994319) (lf 34637904994319)) (node (lf 15503843527) (lf 1008922876307046484) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 1004399485067329574) (lf 15638241445) (lf 15638241445))) (node (node (lf 18253725704) (lf 3211569) (lf 1153025970828460092) (lf 18253725704)) (node (lf 31339772796967) (lf 1135043458626453624) (lf 31339772796967) (lf 31339772796967)) (node (lf 12322920488879339913230) (lf 7822257256844736544822) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15772246187) (lf 1099005867393450088) (lf 15772246187) (lf 15772246187))) (node (node (lf 7969714099905612644488) (lf 3408215) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 67624059232307) (lf 9298113859841822457880) (lf 67624059232307) (lf 67624059232307)) (node (lf 1728663) (lf 9150512907644345892928) (lf 1728663) (lf 1728663)) (node (lf 132507192074449) (lf 7010510423617259749390) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15503515783) (lf 3383707) (lf 15503515783) (lf 15503515783)) (node (lf 105565935583414) (lf 13690830878) (lf 105565935583414) (lf 105565935583414)) (node (lf 1843421) (lf 1004396184519131144) (lf 1843421) (lf 1843421)) (node (lf 16577781943) (lf 1071953479075741744) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1677795335) (lf 3514795) (lf 140751448391722) (lf 1677795335)) (node (lf 4362477615) (lf 900827140743299136) (lf 4362477615) (lf 4362477615)) (node (lf 119311039013061) (lf 927841584031383598) (lf 119311039013061) (lf 119311039013061)) (node (lf 6912794663) (lf 1099000916034355242) (lf 6912794663) (lf 6912794663))) (node (node (lf 46730922074117) (lf 3178813) (lf 1153029269497610302) (lf 46730922074117)) (node (lf 135802102669479) (lf 900814493675225112) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178595533) (lf 7822347328837284118582) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057873101) (lf 792721504474628104) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1319067) (lf 3195235) (lf 1319067) (lf 1319067)) (node (lf 138001528610987) (lf 131952938975262) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 9150512912042392404040) (lf 8120901705) (lf 8120901705)) (node (lf 8892402629997261095088) (lf 1153029266276384782) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15637880997) (lf 100066497314846) (lf 15637880997) (lf 15637880997)) (node (lf 106115691323553) (lf 16107044894) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348696) (lf 1004399483456716814) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956054201) (lf 140750106132540) (lf 141303956054201) (lf 141303956054201))))) (node (node (node (node (lf 1597573) (lf 14020088513050675347548) (lf 1099009161700474990) (lf 1597573)) (node (lf 129205167022219) (lf 107214598930486) (lf 129205167022219) (lf 129205167022219)) (node (lf 1613893) (lf 927841590339813430) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 116010289201200) (lf 1925349) (lf 1925349))) (node (node (lf 1663115) (lf 3473689) (lf 140751448440880) (lf 1663115)) (node (lf 16308920467) (lf 13423108168) (lf 16308920467) (lf 16308920467)) (node (lf 15772262603) (lf 12885426222) (lf 15772262603) (lf 15772262603)) (node (lf 16712016103) (lf 1071979319209607224) (lf 16712016103) (lf 16712016103))) (node (node (lf 2080579607) (lf 3211591) (lf 140753461969006) (lf 2080579607)) (node (lf 1405189058262908952) (lf 8855256894083166552088) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1744981) (lf 7822338323837052616762) (lf 1744981) (lf 1744981)) (node (lf 62129856897071) (lf 8707709954294892953608) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 123158188531864) (lf 3408241) (lf 123158188531864) (lf 123158188531864)) (node (lf 1548475) (lf 1116992771199516702) (lf 1548475) (lf 1548475)) (node (lf 1007691) (lf 138552156323916) (lf 1007691) (lf 1007691)) (node (lf 13724936103172250681444) (lf 1153051256911921172) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 4630814725) (lf 141304224751841) (lf 1153025969217847332) (lf 4630814725)) (node (lf 12685025453) (lf 138551552344110) (lf 12685025453) (lf 12685025453)) (node (lf 7822338331541218279556) (lf 954873083708735560) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 1004396186398179364) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154370575) (lf 3211559) (lf 936853188446240824) (lf 3154370575)) (node (lf 16443187365) (lf 1080987068958376032) (lf 16443187365) (lf 16443187365)) (node (lf 121510062301381) (lf 14227767342) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742795) (lf 140752455188542) (lf 7315742795) (lf 7315742795))) (node (node (lf 10330428896601853558792) (lf 3359055) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622809) (lf 109961363914776) (lf 16711622809) (lf 16711622809)) (node (lf 679959) (lf 131953878499386) (lf 679959) (lf 679959)) (node (lf 62129856946225) (lf 801728704132038670) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1351813) (lf 3408249) (lf 1351813) (lf 1351813)) (node (lf 35738356244535) (lf 1135012667535654942) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056347) (lf 9150666047623862812768) (lf 2056347) (lf 2056347)) (node (lf 16443547861) (lf 855777398426681386) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 1153018273038991402) (lf 4765048839)) (node (lf 25841409253391) (lf 918836583665713187) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259987013) (lf 14228488276) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 1004410480183771174) (lf 16443547845) (lf 16443547845))) (node (node (lf 18254004232) (lf 3227955) (lf 1044949475376562236) (lf 18254004232)) (node (lf 30239992635415) (lf 16913031292) (lf 30239992635415) (lf 30239992635415)) (node (lf 131405666967695) (lf 9297996782744185028662) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722712141) (lf 1099008066416705644) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7969822190145161560200) (lf 3359067) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 94905178124558541550665754) (lf 123155503644696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023623) (lf 116561118134336) (lf 2023623) (lf 2023623)) (node (lf 132507191877809) (lf 1153018271159943182) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416508069) (lf 878301993096364056) (lf 12416508069) (lf 12416508069)) (node (lf 1581121) (lf 1117005965339246622) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 1004407179635572744) (lf 16980353229) (lf 16980353229)) (node (lf 66528440295481) (lf 855781796473192498) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10268778631) (lf 3293455) (lf 8707691961886615994416) (lf 10268778631)) (node (lf 1369155863667154990) (lf 954870336271843392) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 128106595131529) (lf 1135007169977434158) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1004406082808283184) (lf 15638257831) (lf 15638257831))) (node (node (lf 1243039678253408260) (lf 3309885) (lf 140751448555582) (lf 1243039678253408260)) (node (lf 100617327796375) (lf 1008900884732313624) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085556937) (lf 9298113876334496874550) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104396091621) (lf 882793497022201864) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14832378005) (lf 3178857) (lf 14832378005) (lf 14832378005)) (node (lf 9224227824150620029082) (lf 105557411610654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 8855446071655795523656) (lf 14564368585) (lf 14564368585)) (node (lf 7852679219) (lf 1098992667818098702) (lf 7852679219) (lf 7852679219))) (node (node (lf 15637815433) (lf 105564055535646) (lf 15637815433) (lf 15637815433)) (node (lf 141300197728441) (lf 100067101294638) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345441489) (lf 1004407180038225934) (lf 141302345441489) (lf 141302345441489)) (node (lf 9187586568371679461560) (lf 1071961175657136190) (lf 9187586568371679461560) (lf 9187586568371679461560)))))) (node (node (node (node (node (lf 155653) (lf 8389615723) (lf 127557308776552) (lf 155653)) (node (lf 1044936279761125512) (lf 116561319460894) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7121298999747529801888) (lf 113261241024558) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8302034753247350751392) (lf 1071979316391034894) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13490004101) (lf 3490065) (lf 1153024870511509552) (lf 13490004101)) (node (lf 131954281685164) (lf 1135012670153392192) (lf 131954281685164) (lf 131954281685164)) (node (lf 8560226109437932765320) (lf 1008908577555300398) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642343) (lf 1062965522348212272) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10268876933) (lf 3440961) (lf 1153051259730493502) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 918817891967942680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080978823360118984) (lf 131953610063926) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 139104127590605) (lf 1098966279136378888) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 990895282853200020) (lf 3342697) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 68723839311931) (lf 123151745138718) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272217) (lf 136352864600136) (lf 15101272217) (lf 15101272217)) (node (lf 16577880243) (lf 1153055654555844622) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1204363) (lf 141304224768237) (lf 936842191987621924) (lf 1204363)) (node (lf 1053944578863022218) (lf 131952938975299) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 46734412128261) (lf 1135007173199233078) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 116011228725310) (lf 1990887) (lf 1990887))) (node (node (lf 1417355) (lf 3440927) (lf 8707709977384637136946) (lf 1417355)) (node (lf 12416606373) (lf 1135019269370642508) (lf 12416606373) (lf 12416606373)) (node (lf 59928551710789) (lf 1117004865827602478) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899593) (lf 1044957721713770556) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893331) (lf 3424585) (lf 1153052362329145452) (lf 10268893331)) (node (lf 12953526455) (lf 7822257240352062128152) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 112162668904506) (lf 134704470204565) (lf 134704470204565)) (node (lf 13503516619794991923246) (lf 936856483759947784) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1351843) (lf 3539313) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 954865381221548062) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 136353267253326) (lf 1810635) (lf 1810635)) (node (lf 16712114419) (lf 1062939682751217700) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1220741) (lf 141303956250849) (lf 1153051257985663012) (lf 1220741)) (node (lf 26941189349415) (lf 918841538581725238) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302198343) (lf 13423181896) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 122609506484260) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597698182) (lf 3195179) (lf 140751448506424) (lf 9597698182)) (node (lf 846777896962130068) (lf 15033983072) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 14832738501) (lf 16107044910) (lf 14832738501) (lf 14832738501)) (node (lf 16846266603) (lf 130856850686062) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330573028832560971784) (lf 3539279) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1531963) (lf 9298077831044803428376) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 109964048269376) (lf 1777875) (lf 1777875)) (node (lf 1657386792662138928) (lf 114359947870222) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10846928735012479320070) (lf 3539321) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35738356146207) (lf 1135017065582231582) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389402717) (lf 136355548954736) (lf 8389402717) (lf 8389402717)) (node (lf 8121147447) (lf 828759099197292592) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10134610055) (lf 3260675) (lf 8707709972986590625834) (lf 10134610055)) (node (lf 34637770711055) (lf 1080966172666970147) (lf 34637770711055) (lf 34637770711055)) (node (lf 12101532535098123534404) (lf 1117024660526923888) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449944167) (lf 1004403883382341674) (lf 7449944167) (lf 7449944167))) (node (node (lf 82814444134824463330082835) (lf 3424567) (lf 8781713131959281877052) (lf 82814444134824463330082835)) (node (lf 93696104703966975552176150) (lf 1008889885857398808) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8781650092566125297862) (lf 105565330604086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68726792429645) (lf 140753462091886) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3959644179) (lf 3408225) (lf 3959644179) (lf 3959644179)) (node (lf 105016045559979) (lf 11543101470) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288981) (lf 131954281152576) (lf 6510288981) (lf 6510288981)) (node (lf 141303419347121) (lf 8707709957593427836942) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 15637815463) (lf 1080971123154092056) (lf 15637815463) (lf 15637815463)) (node (lf 1441187619047702584) (lf 1135023662652096542) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 1062972116733624328) (lf 778319) (lf 778319)) (node (lf 13872496543863466033208) (lf 114361558630456) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 155659) (lf 16980599019) (lf 17181573280) (lf 155659)) (node (lf 58827831894059) (lf 138549404860446) (lf 58827831894059) (lf 58827831894059)) (node (lf 9445602263833815416992) (lf 136350985551918) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 876645) (lf 1004407180440879124) (lf 876645) (lf 876645))) (node (node (lf 2885804043) (lf 3195157) (lf 8781505959779352690736) (lf 2885804043)) (node (lf 11289920813158002606098) (lf 13087801408) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1663051) (lf 918839882200645678) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 140751649767472) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14295441557) (lf 3547567) (lf 140751448604740) (lf 14295441557)) (node (lf 1515577) (lf 1134990677302951960) (lf 1515577) (lf 1515577)) (node (lf 696403) (lf 9150449853951027707962) (lf 696403) (lf 696403)) (node (lf 9298240007368016167084) (lf 936839991085285384) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10551960982613777399822) (lf 3309933) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 173731159187514) (lf 376862) (lf 173731159187514) (lf 173731159187514)) (node (lf 9150593986187708924056) (lf 116561923440716) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 68727597867123) (lf 936845489448812564) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 7158066364012550996100) (lf 141304224653501) (lf 936849888569131044) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 1409059) (lf 103915460059301) (lf 103915460059301)) (node (lf 117111747322053) (lf 954865387127341114) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 127558315409512) (lf 1925315) (lf 1925315))) (node (node (lf 1679533) (lf 3178789) (lf 7010609525898806263864) (lf 1679533)) (node (lf 16443220147) (lf 13826023502) (lf 16443220147) (lf 16443220147)) (node (lf 1495254455082893380) (lf 1080977167783411758) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16712081641) (lf 140750105501756) (lf 16712081641) (lf 16712081641))) (node (node (lf 12282159239) (lf 3342667) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 102264782405656) (lf 16711622839) (lf 16711622839)) (node (lf 9002984002601856041108) (lf 8265096210403906191418) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 131957436268774) (lf 1071971069651173384) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 160531180961796) (lf 3195253) (lf 160531180961796) (lf 160531180961796)) (node (lf 139101174472877) (lf 12482723870) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056415) (lf 9298167936022699835476) (lf 2056415) (lf 2056415)) (node (lf 139104933028053) (lf 114360350670886) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 13221798021) (lf 1157563659344281824) (lf 8707709970787567370278) (lf 13221798021)) (node (lf 34637904994343) (lf 1135007169977540662) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893181639) (lf 13691617356) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 140751649669156) (lf 15906709733) (lf 15906709733))) (node (node (lf 13825597574) (lf 3359023) (lf 1153055657374416952) (lf 13825597574)) (node (lf 1098981675118133396) (lf 16107044931) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1695823) (lf 7379535399074901999670) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 1062977069569114216) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715631349897) (lf 3490133) (lf 101715631349897) (lf 101715631349897)) (node (lf 67624193466427) (lf 8265096191712208519192) (lf 67624193466427) (lf 67624193466427)) (node (lf 1777815) (lf 9150503900445091135552) (lf 1777815) (lf 1777815)) (node (lf 132507192107217) (lf 1098966279539032078) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88859811120685952352403462) (lf 3391869) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691405495) (lf 1080976068271767582) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 1004384089891045384) (lf 15101305045) (lf 15101305045)) (node (lf 16712130791) (lf 114361021759536) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13356032135) (lf 3326211) (lf 1153025969620500522) (lf 13356032135)) (node (lf 91277957880799342247591950) (lf 12482723875) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912455614661) (lf 837769590141796398) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927751) (lf 1044957720505810986) (lf 7449927751) (lf 7449927751))) (node (node (lf 7748434236364146507923) (lf 3277113) (lf 1153055657642852412) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 94568200912920) (lf 105015777091751) (lf 105015777091751)) (node (lf 8781650092016033906830) (lf 8265060179407863906358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788191944845590604) (lf 936830095480487944) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1532059) (lf 3514795) (lf 1532059) (lf 1532059)) (node (lf 105015911276699) (lf 113261241024542) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288969) (lf 8265060189303468556360) (lf 6510288969) (lf 6510288969)) (node (lf 132506789224625) (lf 1153025967741452302) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416589989) (lf 10201096216) (lf 12416589989) (lf 12416589989)) (node (lf 106115691389105) (lf 1135030259721961502) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 1004392886386851854) (lf 1843297) (lf 1843297)) (node (lf 141303956300021) (lf 855787294031331388) (lf 141303956300021) (lf 141303956300021))))) (node (node (node (node (lf 1138821) (lf 1135045111048913082) (lf 1071986464424575084) (lf 1138821)) (node (lf 10994736881380117200906) (lf 548894) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1614019) (lf 864791195556511798) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 1062972117538930708) (lf 942187) (lf 942187))) (node (node (lf 1171595) (lf 3375385) (lf 1062963873080770608) (lf 1171595)) (node (lf 16308953267) (lf 1080973874818842696) (lf 16308953267) (lf 16308953267)) (node (lf 7181295691) (lf 1080969471201902638) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404873) (lf 1004406083345154104) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14295408773) (lf 3260741) (lf 140753059315816) (lf 14295408773)) (node (lf 66524816023577) (lf 7600878297068635340824) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728707) (lf 7822320309438543102010) (lf 1728707) (lf 1728707)) (node (lf 9298240007367613317292) (lf 936846588155150344) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 15100813465) (lf 3309935) (lf 15100813465) (lf 15100813465)) (node (lf 12953559227) (lf 927841584031383582) (lf 12953559227) (lf 12953559227)) (node (lf 778315) (lf 9298239989218691383372) (lf 778315) (lf 778315)) (node (lf 68727597867093) (lf 936853186030321684) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 4630585349) (lf 9335178535360133824700) (lf 8707709969688055742500) (lf 4630585349)) (node (lf 15906218155) (lf 105564055535662) (lf 15906218155) (lf 15906218155)) (node (lf 125908377247941) (lf 12483657786) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 17181597856) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5301723147) (lf 3309861) (lf 9002857885863061717048) (lf 5301723147)) (node (lf 12685090981) (lf 1117009268907638868) (lf 12685090981) (lf 12685090981)) (node (lf 14027432139) (lf 1008922871206674478) (lf 14027432139) (lf 14027432139)) (node (lf 1925227) (lf 116012436930622) (lf 1925227) (lf 1925227))) (node (node (lf 31337759301653) (lf 3457357) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711688377) (lf 105563317338136) (lf 16711688377) (lf 16711688377)) (node (lf 729111) (lf 116560715481146) (lf 729111) (lf 729111)) (node (lf 131407344877774) (lf 738678309348737038) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1315106069256880132) (lf 3342709) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 2072765) (lf 1008911876090232862) (lf 2072765) (lf 2072765)) (node (lf 1728667) (lf 9298276022413756923988) (lf 1728667) (lf 1728667)) (node (lf 139104664461525) (lf 792727003643379754) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4764803079) (lf 1157561459784024256) (lf 8707745999584586399782) (lf 4764803079)) (node (lf 61027123601455) (lf 13087719478) (lf 61027123601455) (lf 61027123601455)) (node (lf 13893165191) (lf 1080980470345105492) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 1004403883113906214) (lf 16443613413) (lf 16443613413))) (node (node (lf 149536802717704) (lf 3244337) (lf 936856487249608764) (lf 149536802717704)) (node (lf 34638441930791) (lf 16644333688) (lf 34638441930791) (lf 34638441930791)) (node (lf 131405666967755) (lf 8264979114614571089974) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 140753059340392) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7969822190145161576596) (lf 3424599) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064422427) (lf 116558433779736) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827015) (lf 9298086860234290741312) (lf 1827015) (lf 1827015)) (node (lf 132507192074417) (lf 7010528438015769264142) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 127005875298439) (lf 107212584501272) (lf 127005875298439) (lf 127005875298439)) (node (lf 12886466746) (lf 954876376337989662) (lf 12886466746) (lf 12886466746)) (node (lf 14832804045) (lf 1004399483054063624) (lf 14832804045) (lf 14832804045)) (node (lf 1117028513516142774) (lf 1098975076840013872) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 1677795333) (lf 3547567) (lf 1153051258388316202) (lf 1677795333)) (node (lf 62126769446959) (lf 918839888039215168) (lf 62126769446959) (lf 62126769446959)) (node (lf 128107132035269) (lf 1008906378532012078) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 140752455024682) (lf 16040927463) (lf 16040927463))) (node (node (lf 1243006692703223812) (lf 3195197) (lf 1044949475510779966) (lf 1243006692703223812)) (node (lf 105015642841255) (lf 918828892184739864) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085573321) (lf 113261912113206) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057873069) (lf 801728703729385480) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1269909) (lf 3260771) (lf 1269909) (lf 1269909)) (node (lf 138001260109995) (lf 136350985551902) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973286937) (lf 113263120072776) (lf 5973286937) (lf 5973286937)) (node (lf 9445818464106941382832) (lf 1044949472289554446) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 15637717129) (lf 107214597963806) (lf 15637717129) (lf 15637717129)) (node (lf 141300197744817) (lf 1135043453861691422) (lf 141300197744817) (lf 141300197744817)) (node (lf 193520556818524) (lf 1004400582968360974) (lf 193520556818524) (lf 193520556818524)) (node (lf 9445854497302812360920) (lf 114361961283646) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 1138823) (lf 14020088513050675216444) (lf 140753461575790) (lf 1138823)) (node (lf 837764100167843978) (lf 107214867365946) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 46734412161093) (lf 954863188104085558) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 122607358967856) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3490073) (lf 1153049059767681072) (lf 11476787339)) (node (lf 133603213631667) (lf 13423370312) (lf 133603213631667) (lf 133603213631667)) (node (lf 15772278987) (lf 1117002666804314158) (lf 15772278987) (lf 15772278987)) (node (lf 15638257865) (lf 140751649833016) (lf 15638257865) (lf 15638257865))) (node (node (lf 3691192343) (lf 3293511) (lf 140753864622196) (lf 3691192343)) (node (lf 12953526455) (lf 9297978751853001097240) (lf 12953526455) (lf 12953526455)) (node (lf 64327135043605) (lf 8265060181606887161914) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856700463) (lf 1153024867827154952) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 303139) (lf 3441009) (lf 303139) (lf 303139)) (node (lf 16980091067) (lf 1135007169977434142) (lf 16980091067) (lf 16980091067)) (node (lf 614427) (lf 9150539936938691559502) (lf 614427) (lf 614427)) (node (lf 13724918087124272316500) (lf 792723705108496420) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1122437) (lf 141304224751809) (lf 936856485638996004) (lf 1122437)) (node (lf 15906250925) (lf 376867) (lf 15906250925) (lf 15906250925)) (node (lf 8412634141899923931268) (lf 1008916279237279816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1004399484933111844) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301854223) (lf 3227943) (lf 1153025970560024632) (lf 5301854223)) (node (lf 16443187349) (lf 1117015863829921888) (lf 16443187349) (lf 16443187349)) (node (lf 130306155323589) (lf 1117015860944044078) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 122609506746436) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330573011789929414664) (lf 3408207) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526425) (lf 7600977376260437671960) (lf 12953526425) (lf 12953526425)) (node (lf 974919) (lf 9298276008120105762874) (lf 974919) (lf 974919)) (node (lf 62129856913457) (lf 828750301896310798) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1876133) (lf 3424633) (lf 1876133) (lf 1876133)) (node (lf 35738356244527) (lf 12885426206) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956932425629850) (lf 131956428636256) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040563618513108) (lf 114360619106346) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 9597689991) (lf 3195139) (lf 8707664936990316838954) (lf 9597689991)) (node (lf 61026049810471) (lf 918836589504331834) (lf 61026049810471) (lf 61026049810471)) (node (lf 40136939708425) (lf 1080987067414872160) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 122609506500646) (lf 16443547813) (lf 16443547813))) (node (node (lf 1204243) (lf 3277107) (lf 1062963873886076988) (lf 1204243)) (node (lf 34638307581975) (lf 94568200781848) (lf 34638307581975) (lf 34638307581975)) (node (lf 131405532717255) (lf 102266795671606) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792478797) (lf 140753326932051) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1269787) (lf 3391835) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 131951596797976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1630359) (lf 8855446067257749012544) (lf 1630359) (lf 1630359)) (node (lf 141303419347177) (lf 7010591488410552565774) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11208532105) (lf 878307490654584856) (lf 11208532105) (lf 11208532105)) (node (lf 35738356260921) (lf 1135020364117164062) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810637) (lf 114358336774152) (lf 1810637) (lf 1810637)) (node (lf 66528306077753) (lf 114361155977266) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 110511187370119) (lf 3375377) (lf 1153022671488221232) (lf 110511187370119)) (node (lf 12953460909) (lf 1008913531800387648) (lf 12953460909) (lf 12953460909)) (node (lf 128107668971721) (lf 12214255662) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 1004407182319927344) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876947) (lf 3326269) (lf 8707908142365311565886) (lf 10268876947)) (node (lf 135801968418983) (lf 1080958478770372632) (lf 135801968418983) (lf 135801968418983)) (node (lf 132505178579145) (lf 116560447045686) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057823949) (lf 114359947821064) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1548449) (lf 3211625) (lf 1548449) (lf 1548449)) (node (lf 9224227824150619963546) (lf 109955994992670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885013) (lf 9298167929425630068808) (lf 16711885013) (lf 16711885013)) (node (lf 111830139851395719213236274) (lf 140751448162318) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 15637880969) (lf 105557613084702) (lf 15637880969) (lf 15637880969)) (node (lf 141300197728433) (lf 102266124582958) (lf 141300197728433) (lf 141300197728433)) (node (lf 123709622460577) (lf 1004410478573158414) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445854497302006923448) (lf 140750240350270) (lf 9445854497302006923448) (lf 9445854497302006923448)))))) (node (node (node (node (node (lf 90119) (lf 8389615675) (lf 129756332032108) (lf 90119)) (node (lf 1044936280432230536) (lf 123156241842206) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 9445602264933595545776) (lf 116559775957038) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005191840) (lf 140752454795278) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13490135177) (lf 3522833) (lf 936853187909369904) (lf 13490135177)) (node (lf 1466419) (lf 1135012667535679552) (lf 1466419) (lf 1466419)) (node (lf 8560262138234951729288) (lf 1116994970222805038) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 1062972119417978928) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1253525) (lf 3473729) (lf 9003083069142965534782) (lf 1253525)) (node (lf 9076653869361651925142) (lf 1008889885857529880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1080987069898670284) (lf 136351656640566) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 139104127590573) (lf 140748226887688) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 34636696870935) (lf 3178861) (lf 34636696870935) (lf 34636696870935)) (node (lf 173727132655674) (lf 131948911902750) (lf 173727132655674) (lf 173727132655674)) (node (lf 16711885001) (lf 138551887888456) (lf 16711885001) (lf 16711885001)) (node (lf 16846315699) (lf 855771900063236116) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1335435) (lf 139105067245805) (lf 936845490522554404) (lf 1335435)) (node (lf 97318390292645) (lf 136350985551907) (lf 97318390292645) (lf 97318390292645)) (node (lf 97926681079912863791333380) (lf 12215222326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 122608298491966) (lf 1892547) (lf 1892547))) (node (node (lf 1679499) (lf 3473695) (lf 1153024870645727282) (lf 1679499)) (node (lf 12416606357) (lf 13691543628) (lf 12416606357) (lf 12416606357)) (node (lf 59929625468997) (lf 1135019264605519918) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712016101) (lf 1062965523153518652) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268893319) (lf 3457353) (lf 1153055660864077932) (lf 10268893319)) (node (lf 106115288719513) (lf 8264979098121896673304) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002018649834406084) (lf 7822347331036307374138) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192090831) (lf 1153029265873731592) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1368227) (lf 3359091) (lf 1368227) (lf 1368227)) (node (lf 1581245) (lf 1008908577555300382) (lf 1581245) (lf 1581245)) (node (lf 2056413) (lf 138552290541646) (lf 2056413) (lf 2056413)) (node (lf 16980549875) (lf 1098968479770247204) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1351813) (lf 141303956250817) (lf 936845490656772134) (lf 1351813)) (node (lf 34637904994347) (lf 954870335600754742) (lf 34637904994347) (lf 34637904994347)) (node (lf 6912811079) (lf 954875282731991116) (lf 6912811079) (lf 6912811079)) (node (lf 7852564549) (lf 1044957720103157796) (lf 7852564549) (lf 7852564549))) (node (node (lf 113259295359110) (lf 3244331) (lf 1153049060304551992) (lf 113259295359110)) (node (lf 1098981675520901284) (lf 1117024662070427760) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 15906480325) (lf 1135043453861691438) (lf 15906480325) (lf 15906480325)) (node (lf 15906726091) (lf 17181573203) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520954929289) (lf 3375445) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638710399027) (lf 112160387203096) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 7600977398250670227520) (lf 1827033) (lf 1827033)) (node (lf 1657386792527921200) (lf 1044923084010487822) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10847144912193109418018) (lf 3187075) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 34638576148511) (lf 13422362654) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 138554572243056) (lf 6241820749) (lf 6241820749)) (node (lf 7986896951) (lf 846773497706807344) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 1153024870108856362) (lf 11208351879)) (node (lf 61027123585063) (lf 1116994970222805027) (lf 61027123585063) (lf 61027123585063)) (node (lf 12101460469257547055112) (lf 16107536496) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986815079) (lf 1004407181917274154) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013707411) (lf 3506487) (lf 9003074060844199149628) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 1116976278524903448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191291231262545068174) (lf 8855337975369133785142) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824881924623630630988) (lf 720654014831771656) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3959644171) (lf 3440993) (lf 3959644171) (lf 3959644171)) (node (lf 103916399648939) (lf 100067101294622) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 9298276011418640646208) (lf 5973385289) (lf 5973385289)) (node (lf 132507057660081) (lf 1153024868229808142) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416508041) (lf 1135014318682636312) (lf 12416508041) (lf 12416508041)) (node (lf 1441187619047702576) (lf 14227767326) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778271) (lf 1071979315988381704) (lf 778271) (lf 778271)) (node (lf 113643491687329514818043960) (lf 1062950677867495480) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 548875) (lf 16980598971) (lf 1062977066146562152) (lf 548875)) (node (lf 10994520702000933650442) (lf 138551552344094) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 565315) (lf 138550008840238) (lf 565315) (lf 565315)) (node (lf 942181) (lf 1004410478975811604) (lf 942181) (lf 942181))) (node (node (lf 5033287691) (lf 3277077) (lf 1153025970023153712) (lf 5033287691)) (node (lf 11289920815357025861650) (lf 918844288233209928) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5302231115) (lf 927847081589604398) (lf 5302231115) (lf 5302231115)) (node (lf 13282196226605860044872) (lf 140752455073840) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1220741) (lf 3178821) (lf 1153051260133146692) (lf 1220741)) (node (lf 35737953558553) (lf 10200924184) (lf 35737953558553) (lf 35737953558553)) (node (lf 942163) (lf 9298023806540972556346) (lf 942163) (lf 942163)) (node (lf 8855504637150434525356) (lf 936842190108573704) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10551960982613777367054) (lf 3342701) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 173731159212093) (lf 837769590141796382) (lf 173731159212093) (lf 173731159212093)) (node (lf 761931) (lf 8855446073854818779212) (lf 761931) (lf 761931)) (node (lf 66528306159701) (lf 1153018271562596372) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1089541) (lf 9445872513900345131196) (lf 9002839860469435924516) (lf 1089541)) (node (lf 11611234469) (lf 1409187) (lf 11611234469) (lf 11611234469)) (node (lf 125907840344261) (lf 1008908582655885370) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 130856850292846) (lf 1925283) (lf 1925283))) (node (node (lf 112161729888388) (lf 3195173) (lf 7231970454783723536440) (lf 112161729888388)) (node (lf 12013838485) (lf 1008922877850550356) (lf 12013838485) (lf 12013838485)) (node (lf 1495254456089550922) (lf 1117005965339246638) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 16175145161) (lf 140751649865788) (lf 16175145161) (lf 16175145161))) (node (node (lf 819738705199775878) (lf 3375437) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 136901614297241) (lf 7527136356769936703512) (lf 136901614297241) (lf 136901614297241)) (node (lf 9003002017000365523092) (lf 8855392020763685584954) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1080995317913796814) (lf 1098992667415445512) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 160535408844834) (lf 3228021) (lf 160535408844834) (lf 160535408844834)) (node (lf 16980123837) (lf 918839882200645662) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 123159530176596) (lf 1826971) (lf 1826971)) (node (lf 16980582645) (lf 1071947981517602854) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1105927) (lf 1157563659344281792) (lf 8781496947082539794470) (lf 1105927)) (node (lf 26941189316623) (lf 1135014320695902262) (lf 26941189316623) (lf 26941189316623)) (node (lf 15503794375) (lf 1117005968829251662) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 140752454975524) (lf 16443580645) (lf 16443580645))) (node (node (lf 113259295359110) (lf 3522863) (lf 936853188714676284) (lf 113259295359110)) (node (lf 1098981675520786580) (lf 16107724912) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 12322848423038629232654) (lf 7527109351664846848054) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040943787) (lf 1062977070374420584) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307817394313) (lf 3539285) (lf 119307817394313) (lf 119307817394313)) (node (lf 33539064487979) (lf 8855392002071987912728) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728711) (lf 9298077853035035983936) (lf 1728711) (lf 1728711)) (node (lf 132507192107185) (lf 140748226936846) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282290311) (lf 3416479) (lf 12282290311) (lf 12282290311)) (node (lf 105565935583414) (lf 1117004865827602462) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101305037) (lf 1004392885984198664) (lf 15101305037) (lf 15101305037)) (node (lf 16712130743) (lf 1044931881311469616) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 936856486041649194) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 12483584058) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 864791188308672558) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 1062972119015325738) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 3359035) (lf 936856487383826494) (lf 1220629)) (node (lf 105015777091735) (lf 819749700382408728) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912858317001) (lf 9298077847537477845046) (lf 114912858317001) (lf 114912858317001)) (node (lf 13429788193594314358860) (lf 738678308946083848) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 12550627475) (lf 3539297) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610995) (lf 116559775957022) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120967257) (lf 9298077857433082495048) (lf 8120967257) (lf 8120967257)) (node (lf 141303419117745) (lf 936856484162600974) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879620745) (lf 13087473688) (lf 11879620745) (lf 11879620745)) (node (lf 106115691389089) (lf 15033171998) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457348696) (lf 1004393985898496014) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956299961) (lf 114361827065916) (lf 141303956299961) (lf 141303956299961))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1099008062188847212) (lf 1204357)) (node (lf 102815948431499) (lf 1597470) (lf 102815948431499) (lf 102815948431499)) (node (lf 1630403) (lf 900819992575541302) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 116009483894820) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1269899) (lf 3408153) (lf 1071971072335527984) (lf 1269899)) (node (lf 12550824083) (lf 1117002671837872200) (lf 12550824083) (lf 12550824083)) (node (lf 99740291179273090748661770) (lf 1116998268757737518) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145191) (lf 1004407182856798264) (lf 16175145191) (lf 16175145191))) (node (node (lf 1237015) (lf 3293509) (lf 1099008065410072684) (lf 1237015)) (node (lf 1405158271937331224) (lf 7822239225953552613400) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1990867) (lf 9298059835337991585850) (lf 1990867) (lf 1990867)) (node (lf 1957999) (lf 936849886690082824) (lf 1957999) (lf 1957999))) (node (node (lf 15101075617) (lf 3342703) (lf 15101075617) (lf 15101075617)) (node (lf 139101174472891) (lf 954863182198259742) (lf 139101174472891) (lf 139101174472891)) (node (lf 680011) (lf 131955086458956) (lf 680011) (lf 680011)) (node (lf 66528306045013) (lf 936856484565254164) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 2483200005) (lf 9445872510601273245884) (lf 1153024869706203172) (lf 2483200005)) (node (lf 11879686309) (lf 107215269134382) (lf 11879686309) (lf 11879686309)) (node (lf 117111747289221) (lf 1080969475228827712) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 17181179999) (lf 1876069) (lf 1876069))) (node (node (lf 2080497671) (lf 3326245) (lf 1153024871048380472) (lf 2080497671)) (node (lf 16443220153) (lf 1135023667417153620) (lf 16443220153) (lf 16443220153)) (node (lf 13758980293) (lf 1080980466318344238) (lf 13758980293) (lf 13758980293)) (node (lf 7449976939) (lf 1044957721847988286) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759301641) (lf 3490125) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515673) (lf 7822320290746845429784) (lf 1515673) (lf 1515673)) (node (lf 680007) (lf 123157785346106) (lf 680007) (lf 680007)) (node (lf 1974385) (lf 747685508603494414) (lf 1974385) (lf 1974385))) (node (node (lf 1417381) (lf 3252619) (lf 1417381) (lf 1417381)) (node (lf 16980091053) (lf 1080969471201902622) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 136353669906516) (lf 2056395) (lf 2056395)) (node (lf 16980549861) (lf 801734202898137130) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2617368583) (lf 9482761497348356702400) (lf 140751448358950) (lf 2617368583)) (node (lf 61026184060943) (lf 864793393975787578) (lf 61026184060943) (lf 61026184060943)) (node (lf 15503777927) (lf 1117009267364134996) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 1004406082137194534) (lf 15906676933) (lf 15906676933))) (node (node (lf 18254004238) (lf 3162419) (lf 8707746011679214305340) (lf 18254004238)) (node (lf 31339772698647) (lf 16644595832) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912858300559) (lf 8855274924974350483510) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 1071986467847127148) (lf 1941613) (lf 1941613))) (node (node (lf 7969822186296669536392) (lf 3490135) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 67624059232299) (lf 9150593950447406153752) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023647) (lf 113262583201856) (lf 2023647) (lf 2023647)) (node (lf 141303419363537) (lf 7010555459613533536270) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1035927981061849222) (lf 94568939978776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12886466742) (lf 1008919572671741982) (lf 12886466742) (lf 12886466742)) (node (lf 16980353237) (lf 1004403881100640264) (lf 16980353237) (lf 16980353237)) (node (lf 2039929) (lf 140749300826160) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4899151881) (lf 3383707) (lf 7010591507102250238000) (lf 4899151881)) (node (lf 7583703087) (lf 918841539252813888) (lf 7583703087) (lf 7583703087)) (node (lf 114912455598217) (lf 1080963973643681838) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 1004400585250062384) (lf 16577798375) (lf 16577798375))) (node (node (lf 1243039678253408274) (lf 3244349) (lf 1062963874020294718) (lf 1243039678253408274)) (node (lf 105015642841239) (lf 927836091439497240) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178595529) (lf 8265096208204882935862) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104127639757) (lf 846764700003172360) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1548443) (lf 3309923) (lf 1548443) (lf 1548443)) (node (lf 7010609527555859234970) (lf 1409054) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120901657) (lf 9150539933640156676168) (lf 8120901657) (lf 8120901657)) (node (lf 9445818463007429755056) (lf 1062963870799069198) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12416589961) (lf 107214866432030) (lf 12416589961) (lf 12416589961)) (node (lf 141300197744801) (lf 16643981342) (lf 141300197744801) (lf 141300197744801)) (node (lf 193520556818520) (lf 1004403881503293454) (lf 193520556818520) (lf 193520556818520)) (node (lf 9445854497302812360888) (lf 1044939577892864062) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 1204359) (lf 14020088513050138345532) (lf 140753864228980) (lf 1204359)) (node (lf 1053944578930204834) (lf 107215270019136) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 55531042054213) (lf 1008906383632629814) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876163) (lf 122607895838776) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3522841) (lf 1153051258790969392) (lf 13624270987)) (node (lf 133603213598867) (lf 954875284275494988) (lf 133603213598867) (lf 133603213598867)) (node (lf 13893197963) (lf 13422362670) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 1004407183125233724) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2080563219) (lf 3342663) (lf 1153051262549065832) (lf 2080563219)) (node (lf 1515703) (lf 100065759117336) (lf 1515703) (lf 1515703)) (node (lf 102762974726248130400632900) (lf 8855355991966666555450) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503521126143666995278) (lf 7231979435594699227144) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 319523) (lf 3457393) (lf 319523) (lf 319523)) (node (lf 12685107373) (lf 12214255646) (lf 12685107373) (lf 12685107373)) (node (lf 1007643) (lf 116562057658446) (lf 1007643) (lf 1007643)) (node (lf 13724936101522781798484) (lf 846766900637040676) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 10000343173) (lf 141304224686305) (lf 1062963872275464228) (lf 10000343173)) (node (lf 15906218149) (lf 1335342) (lf 15906218149) (lf 15906218149)) (node (lf 8412670170696942895236) (lf 1080973873275338824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1004403882979688484) (lf 7047258149) (lf 7047258149))) (node (node (lf 5301985295) (lf 3309863) (lf 936856486981173304) (lf 5301985295)) (node (lf 12684927125) (lf 1117015865977405536) (lf 12684927125) (lf 12684927125)) (node (lf 14027432133) (lf 1135030259721961518) (lf 14027432133) (lf 14027432133)) (node (lf 7449960491) (lf 1062972120760156228) (lf 7449960491) (lf 7449960491))) (node (node (lf 10330573028832560988180) (lf 3440975) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16711688377) (lf 7822338305145354944536) (lf 16711688377) (lf 16711688377)) (node (lf 581655) (lf 136351925076026) (lf 581655) (lf 581655)) (node (lf 62129722695729) (lf 846764700405825550) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15369347237) (lf 3449251) (lf 15369347237) (lf 15369347237)) (node (lf 35738356244511) (lf 927851479636181022) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810525) (lf 9298276029010826690656) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 1062942981286101034) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 1153019372550635562) (lf 10134560903)) (node (lf 34637770743823) (lf 918836583665786938) (lf 34637770743823) (lf 34637770743823)) (node (lf 57729259986953) (lf 1117015864433901664) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1071979318001647654) (lf 15369543845) (lf 15369543845))) (node (node (lf 1543675923) (lf 3309875) (lf 140751448539196) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 83565970964504) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 113813078204559) (lf 7527136373262611120182) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930661) (lf 140753327775852) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2080595987) (lf 3440987) (lf 2080595987) (lf 2080595987)) (node (lf 94905178115550791936065562) (lf 9298275989428408090648) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2023575) (lf 9150593972437638709312) (lf 2023575) (lf 2023575)) (node (lf 132507057856721) (lf 936849887092736014) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15637733541) (lf 900827138058944536) (lf 15637733541) (lf 15637733541)) (node (lf 35738356260913) (lf 13825064990) (lf 35738356260913) (lf 35738356260913)) (node (lf 2072797) (lf 116012436488200) (lf 2072797) (lf 2072797)) (node (lf 66528305946681) (lf 140749435043890) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 13490004103) (lf 3408145) (lf 7010609521500759752752) (lf 13490004103)) (node (lf 16174686381) (lf 1080969474624847936) (lf 16174686381) (lf 16174686381)) (node (lf 128107132035209) (lf 864793387331960878) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 950367285326413872) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268876947) (lf 3350935) (lf 8781695118660283990078) (lf 10268876947)) (node (lf 105015642742935) (lf 1116987275789402136) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353741) (lf 9150593966940080570422) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057823917) (lf 1044923083607834632) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1810593) (lf 3228009) (lf 1810593) (lf 1810593)) (node (lf 9224218816401005428890) (lf 112155286683678) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368537) (lf 123158724870216) (lf 14564368537) (lf 14564368537)) (node (lf 16577896691) (lf 1153049057485979662) (lf 16577896691) (lf 16577896691))) (node (node (lf 828759099600830600) (lf 107215269134366) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 141300197728417) (lf 105564659515438) (lf 141300197728417) (lf 141300197728417)) (node (lf 141302345441441) (lf 122609506304014) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445854496202495295672) (lf 114362363936836) (lf 9445854496202495295672) (lf 9445854496202495295672)))))))
set_option maxRecDepth 524288 in
private def p40457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22344748f0f08c23cbc6ee8f0d03da3c5c4468f2105aa1184797819f055e3bb404e8ee903e20ac402b8f291e2a122c07188909bc3219c46e4ddd834a0e0c10e91810562315e0b6837a935b099c13291a8922b08843678f2c91d307b478b888d1e423c3416a84611e5e067c1578eed04b20d240f882b11e523c5433580e3038e22468e08288911b118479782c11e3222347878f0d033e0abc77681ed1e2e07c41588f291e2a19ac07182d3069e0a2446c885f117646dc0e3488d88c23cbc78682af046e07b478b81a5008e07c41588f291e2a0b4c04c8eed1e2a038c335819f1bbe378c110821d0c5a1b4c367834506e23cb414488d910be22ec0e3848b04d2013c774802d01da157427280ce90ef0b0478c48718eca3cc2373c8d7138e23a22f7c28317fd14b61588f1488c33c34373846103e23ca2230c237237a3c540f68f1705aa3c841558f1908c220647958f3107ea2232230c1ed1e2e19ac3ee863b055e3bb4448868d08b226043d089ab10b622e40f68f170fba18ec1578eed0cd62244346845913021e844d88867122a1a2416c82d70f1626b402684611e49013620a804d0cbe10f2230c2af1dda11644c0823703da3c5c3ee863b0f1637846ee8ddf081e106c01c846108b610ac2a1895112aa21dc4388963127e14b462b91891e56129c2f78c591e6220ec629518993221cdc3358de10cb21c3c35a86c30d923cb47879189234a1c9424784ce98af08dc62b452d8a5e14b42df85d70b9a15f42f88dbe935b0abc77684a3135a3c942078039085526b60f68f1705aa3c841578ddf082a013432f843f0baa14ac2be85790e6e3cc41fa88549303146c28e8f25082a013432f843e912308dc0f68f170fba18ec8de8f15055e3bb44be885f11ea26244d687a10f36146c28e86151e4a1054026865f0882128c15588910dda3caa487c36b0e65224678c838f07b63cc4446c76505091b9e78691bd1e2a0abc776823703da3c5c0f88f290c761f74335888d0a3614747928415009a197c220843f09461164155868d1e3225f44c0885f10ce26244768f31238a1cdc3b287591e563cb440c86b70dcd223678681f11e5219ac0f68f170fba18ec3c582af1dda377c4488f25082a013432f888d0d121a3439b8459087e10f42ea852b0afa15e4487831911d6217c4d687a1102e3cc477e840310ad243e39b83db10aa3cc2446c19f12f625f442d885f117222342458001121d22460f88f290cd607b478b87dd0c76067c1578eed0072224439b868912f625f442d885f11722234245890f801203e2448c2af1dda00e40f88f290cd608dc0f68f170fba18ec0cf889110b622e40e391c511d6217c4d6890f0f41471678b831907b60a12487c237237a3c5440b890f1e5620648e1c2ab1e31243e32c870d0d861b248c44891881e18ec487897b135610ac34487a109461b8c40b87111e5521ae4358890a37f271c46151bd846e07b478b82d3033e1dec1578eed01c60a3446b885b12f623a40f88f290c761f7433583190d120f6c39b8284855f08dc0f68f17237e3cac32c81d903e20afc15782c31e1a3ca478c8f151e5e067c33582d30c761dec8de88171e621d9438686c30d923cb4787825d069e071c14591c19176272446c51bd8ef6068c0f691bd1e2d46fe0f68f17057e0abc1618f191e2a3cbc40c81a30ef619048dec1d903e23c3479482d30fba1e6c4d5885b1172235c2458009051946ee2bd91b98bb214aa489c9b7122546de12e8f2d236e1d6479851b784b23c8411b91b5850a46ce1f98efca363262c8d7c9b7116146b63228037036946ae36980a3044546a67748f2d013a469e36782208e2b17342bc860484830904388c7110c361c528d2c1a100ae096c0e451a390fa03364e988a08197032c00e80cca343014c33581c8a33f103c01d842b1e5e1474776519d814616f28cdc7830c9e1ef28ccc197074e465e198840ca32b151c2a2912ca32719f43618734a3230fa48c7c9bd137e24128c6c9c1124f2684493518b9e1a3c441228f0ea3133c3c12e8f2ca30f17a428985790ac145662f484f10932139a740c5eb22b139fe7408e7f0ac146161b582a10c5608928c1c62b043d46063688220a2ff0f5c721517da2ea1caa8bdc37f22f3204c4088634891719ac0e54485891615242425177882a149432d8440a2eb1b3436585bca2e712742de86cb09d945c62c48156a2df2b7c05f8ae2a2db05a40b5802ca2d716240ac516992ca1a464e789488d1f1a44305868ea2cf273c4b25165891e12aa8b1c49f09d9250e0d281a7040921ce4398942a2c3160427a844d22ae456c244849d0cea1abc396515f866e04340ab515d8bd6113424c84ef09cd456e2f484f522b311342755157889a17a427a84e6a2ab17a427d85cf0c05454e4078834a2a3126426547338d9e0892398c7330c461cc28a7c8a113a622521bcc7d30c69056e10e822102da1b4436985bc82a3056c2a6815086ef0de42dd8376a29b1af4374514b8cca1afc391514983721aa410047058c9e1aca37bc6f70e0a18d28a3c6f90e0e18d28a2c087090d450e2bb83130fc944ee1e1913aa2830cdc0ab513f8bc615942e085f2a27b170c2fa513b8246062a89cc5c3095544de7968f2b0e763c4289ac5e30ae217da899c5c32263178c897c5710bdd44b604b809b0b7944ae0d0826106920842894c19d0361) (q (ReplayFast.packedGroup 6 0xa9c15182a91dda3c6479782c106ca3c3c44683491e420f4479848dd9e4a01248f4436580163c240ce8f19006e06b445889b7131619244c086cf0d920d9446e49818132089246ecf2b1e5a44dc46bc6b70dd10b060058f09033a3c447768037035a22c44db88f71e1a0d1444688771e1d000646188b90356002c784819d05a20b0417481c50cc6182c308866f1e42000400380571e5a3ba40d88213115e3c3c4e486cf013a234c11283671e320f7c8e3827a911b230c45c8211041e184400381c890ef0d141b58f2107be0e1a437c8b1136e23dc1c3485b833a083a3ffc2251e1d1e7639b870a8583002c784819d05a20bac0e38f0c855f15ec2b042ab80163c24106c19d0359076e0ce863f0369003e0259176801706dc0078611144a076c78b800b1e1e0abc78882ab041a091c8ec8f2105a2462478a89811e320f8c46e42bf90de26d2155ca2500163c3c00786bf1e5a19f435e8f2b0d6a471c45e8c0a801f28940ef8f2903b63c5c1578f11001e199479682ab1e320f8c8ee887705623c848f782f5068a476450f42ab801e184c3058a2503be3ca40ed8f1700163c3c0d082ab057e0b0478a8eed1e5e038c3ee8c1123b20b44446828d11ae216c4bd89ab0f3a1a3a3fbc7f70a961ffa007d1f31e320aac78a800f23b20b444c0c00b1e1e068415f82c11dda3cbc071877b23c62602007d1f31e320aac78a8a2503be3ca40058f0f03420afc1608eed1e5e1dec31d898110b6230c4b88213001e185a4c0ca2503b63c5c0ef8f290fba18ec4bd89ab0d1a1e763ce8459130147ce51281df1e52076c78b82af1e220f8c8ee82b11e5e18ec3ee88771e420bd48ec8a1f068a47bc796873d04f61a2446a897f936e25fa8f7ca2505ea47640ed8f1703be3ca479787dd034a19f45ff8c0d03ae007c150862b0f0a471c3fb884718154766512800b1e1e0abc78881a523b121de0058f0f055e3c441238877143d47761578f11144a076c78b83e30706002c7878f15069e287c12388dd1e41287e0de82af1e2228940ed8f1707c6077c794800b1e1e068410888c310b62344479827b07121cdc39e873f102e3cb479586c30e1923760de81bb144a077c0058f0f055e3c440d2824b04923cb4774867d00ce075c50f8c29111a30c445e88dc911b28940058f0f055e3c441258f2d0cfa077c794873f111a471a50fc3cd143e45ec0b8c17102de00b28ecc24b04923cb48d4cee90cfa460e03381d6986f068445c88c30392001c1094c1587c609ea512c1b7055e002c8c58c1090b3231c43191a486cb206479541f390b20042005c00b1e2e0abc78881f307c23c841f18f1906ca06dc0d28915813208720f9c09903e63c8448a8f0d03be06dc1578f11034a476410e82210d921b3c7968773186e302c1e68257182a3ba248ac1f31e4206dc0058f17034a24541698f1506d608740f98f2100163c5c48a82d31e2a0dac16881b7034a00948c182a0922b02640f98f21036e0abc78881a5043a08843678f2d04a22ffc1e68bfa83e706dc0058f17055e3c440d281f310b622e448a8f0d033e093416a81c7038a19bc02b91a8922b289404c81b7055e3c440d291d9122a302a8ecc1df1e5206dc1578f11034a1cfc2308f2a982b019c110862303ad289604c81f310b622e48ee800b1e2e0abc78886c90d9e3cb43b9825503be3c340cf82d50cde071a0f9c1b7055e3c440d288d1013207cc39b827b122b095448a41f3813223cc0de81b700160abc78881a523b230dc50f8a251e5644dc39f86cf1e52088c33a86350532077c1dc8f171e1a0b540f98c14944b06f40db81a50d92088c3868345102e0e7451251d991e623441578f1123b247743678f2d226e095413d51dd836e47ba8ecc1bd036e069436482230e1a205c1a28397144b0e2478c48dd8eee0fdc77e48d982de0dea433cf3110bb19d43a8872c83e71f44182400b83e61b3c00541f383b63c340cf81f31e520abc7888f2d0e7a06dc15a82bb054a3c647978f150c761dec00586c91e561dcc40c8a2523b1002e00581b7068a069410f422d90ba0042005d1dd001608b242fc9b711ed08b60ed8f0d033e0aec15c8f2f1dda1dec071828e8017076c78682af1e220694005824f04a23ba4796809d0d9e06dc110400b80160aec797400b83b63c3446c885f1176067c0f98f290cd6072402b8ee9013a002c46e886712ea235c42d88f3034a18ec3bd86170d6a088411682311e323cac8f8c819071947be0d28220a3db1b442de51eb82fa3bf28f4c51b0a3a3c948f3c41523cb131c22051e390b6235c14651e19116477e4e388d6913f050c43ac875113d47761528f1487a30fc41e849b38f3e03e443589b2a3b7236c4db88c6a3b31adc33286e90c2e261c4e38970a3af0f44790482f905e169c41b51d580d215828e9c415088147464c989b0a39f272446951cd9e5a3ba404e8732931f21bc4c751cb938e22e245ec74b1e61218e43188bc92f3185c4378978a3931af410851c78e6e1cb28e2c70b23871b1436385bca37b213c79851b78d861cb28c4cf0f1e22462c12382f51e41377613d89ad9172271c46848e98c6a00b40ea8635005a1f4c448c12d061522363618f2a855f0764157487786920d648e18f1488c31b2411042af88c23cbc15788768a5b038c144448b84b226b478742af911a3c842308f2f055e0d1c29642af846e) (ReplayFast.packedGroup 6 0x3c641ee8349052231fa0e6c1ab05563c341b28067039a08a478780011e2e377c6f1823b1e3206b445788b1139226dc47588f704fa09fc01281d705a20bd417d82fd1e420f741a4826106320e2479687d71e62205c397885709c615842ff8efc804b019c0d688ad138e230c31281d10cfa3cb435f912b004a0312895c1ab00163c240ce82a1068a085404580c486cb0aac78681cd04523c3c774836504c63cb433e827f0e590d961148f0f011a0aac786800b1e12067411d8f1906ca0bd40d688ad138e230c107834504fa0f3a0d6c00b1e1206740d6436580163c240ce8f210692083c46389b7116206bc322823d1e550aae1148f0f00023c5c1558364918b015c12d819d118a07243058611035e0da477648c5833a22e445d89c7139222b446281af0c1a3bb21b2c00b1e12067479082d504763c6407589c7115a06b60d782c1035a191479783651e550aae000800b229a08a478782ab1e5a07340e0912b1e610aae0058f09033a1afc12e866f186e071c4e388bb115a2724462821300060aaa8a6d1b305a20f5a895c85d0409302e032856091f3264c47c41cd84523c3c0008f1700163c240ce86b5047a08ec7958f190c8a302c78681af115a271c45c88c3039a3c8461b8f2d2366377c6f183d506da3bf40bf91749ddb023412d8212986f09743378c36839b0b540e64c0b80163c2411e8f2b0c8a08a4787819d035e08ec78c86b500163c240ce88ad138e230c6058215068a26c2605c8b1136e23dc45789c911d6000478b823b1e32188c0d5808d1dd2019c0eb827d04fe0b4417a8f2107ba0d241c48319102e1f5c8de49b18d6a002c784819d042a0d2479082f51449245e4478993116523763e783ed8b0e1ac43fd42a383560bd415091850c4a00740eb41b5833a099c0e340eb9172230c0e6400185463cac0058f0905523cbc32480eb068a00040ce81b504763c6440c83ed11b912de00980c487db002c8958f08836b002c784912b05463cac0058f0905523cbc32480eb068a06740da88b1136e23dc1f68f0f06ce47c478c43ed916226dc4c588ad138e230c1518f2b00163c241548f2f0c9203ac1a28001033a472425b8f2107da0d8c78c828510321cdc8a64369a37e22b2151c0eb06d205b4151436981d600040058f09033a1b141b48375101e0dbc78c8f0f1e420a9c1548eed1e5e00dc32481b5115a22d44e389611186245c50f8f2d0e9e08f40058f091e5e192438687110cae128c8cf8f248547377c6f184c5054521c64b089168547000411e82a29057205c38586190e590a8e00081ab1bbe378c15186c90442028c2de88710e2220ac7984441a39622b2151c9b1005e3c3c075834500020a8c1be83ed050a002c784819d0ec21d3c7948f2d18161afc45689c71186084412e8440936302bc0458f0f01d60d14000800b1e1206744d887110ec21d3c7948f2d0d7e085446389b71162302c895c037054e3bb2605c00b03b63c224d8c0af1bbe378c2ef912c91bb06d4264c8b1136e23dc1c644c5897213242de44b784b211060f08f0c85d712dc2de40eb80163c241548f2f0c920a9c776803705463c6400081ab033a06d445689c71172230c46e80eb05420b4417482eb1e423c340e68f0f045224520e6c259069208441078611000e0732075c00b1e1206743248037036a22cc4c9888f03560374075829301f200ac00b80251bbe378c28d851d1e4a11044d88f0e888308a489591ab0c361b4422084c50b7926c628e8f2500163c240ce8649006e06d445889b711ee262c4d886571e5620641c6838f06920f6c8eb49b18a3a3c9428d802b002e002c7848649088247a42518f2b10321af437649818cee18d246ec00b1e1206741548f2f0c920a9c7768037036a22c44db898b05463c64000861d0c4a18ac0fc8f291e6226046058f2b11ba205c11e870c91bb00041538eed05463c641548f2f0c3a1894315877903f23ca47988c0b1e56002c784819d0c9200dc0da88b3132626c43cf851d11b9302e0058f09033a192401b81b5116226dc4c589811032302a895c2290445302e0058f09033a00dc0da88b1136e262c46b872d1e59235e39c88d69303002c78486490e6e1d643b28980936b114401649819e5a3cac40c88d687a3103c28e842880033c440008981068a0bac0d5800b1e120f440eb81e90cfa3ca4796863f0e7a302c787836706d63c6479082551369302e0058f09033a092c35f88778422231c4db88b1035d0f461a2800b1e12019c77482a31e320f4445688b1138e26dc46188f710ee3c3c42dc249011a216a4c0c00105d63c440d5800b1e1206743ff8981144a08947878c0b0c4a1e0c0eb8f2f00ce192477482a3066202340d78f19115a271c461885b0692475a605c1ab05d61ffc15082a3003e3c640eb81e9066219f47948f2d0e7a26d48eb4a258356188c31581d7003e0a8250fc6bf225526d61e883df135722bc8e7827a93030bac487c1ab121d1ffe0d587ff121f007401281d70c4a0a823ffc1ab121e075c00f806705423ba431582490ffd243e311867d044a3cb41258f0e80033c440d58f0d0002093c8c58251049a3ba47968f21013a243a000c001138e22b41e84183806e060c77643d180163c2416082a91e5d0d9632a800b1e1200bc01d80371e4a3bb420a852523c90b060ce8649035d00067868f110356002c784819d0002))) (q (ReplayFast.packedGroup 6 0x377a78bc5e302c617c44b189d302360f2478b4f299e5222826efc5710bc6058c8d4818a915322a46ef83e6a3cb144c2ea852aa3c7144c2954527885a149a8eec12311194766484848b0319475e7f183e31f91473e2898526a39b177c8d551bd92da25aa8dac1090a5546ce19187f8a3570ed441851a9a29e04fa8cfc11b1119462e2288560a3130c3c1f451838e2e1d128bbc5350be5459e341830d0ff9453603b8466a26f1e943d88634a2570a441bb4f2f900e0e1440e4f2d85220dea795c58b02a93ca64e989629e2f22840c54f118b16138a787c1950ba60612416c56b0a1a20b2786d13f07ca3c264b58ddf92da24221c4c5e9032a0e2261bc5870d561ff2614c12517ff049c01648498bd2160c4244b69901e26c62ed8701106526ae1488323060d252607781849247258c89f4915820e0612205c40b0fe21012487c109030921260cb88489187274c48083e481fb041407e802c917b17a41c448b9889a1222458c715103922764e789cc911b179c1df8163031521262e988490c0d21de235886f9292273c49148678a1a1594291885fa2d244fa416c523027e20ae4a489cf112d1ffe4a489cf11450e262c183888e9f20742f98715a2ce2732271c12902a912e61488306896f1e8c3d58634891725b445443898ba220ec303436d92d625b44e1436787ca0d9645089d312010d8e1e183111fc50c662f48714836300ec0d842ad8af6176429442618baa10b42944247862a15dc0a142418132469a0d9c6cf0e5906b64e180eb92da2272012c64d0e1d00060058025000207fc07581ad115a271c4618025000206ac0058f09033a06cc79082f5144a243c12082251dd23c3c1558f2d10ce0822120c1cd041106ce03681b31e1e009478880eb04820b443ff81ad115a271c46180010356002c784819d0692083c104808d039a3ba2120c0011e2e009478883e100163c240ce8de303663c3c12381ad115a22bc4e389c9118623ac469831904f61f5c39b8261055a3cb489b8a1f05561cf478c8ee91e523cc403380c90cf6193441686b30482113425c84e4855b09840058f09004a3c440d98f0f048e06b445689c7118606741568f2b0d7a084c0468ee905f7019c06242ad8cfa009478881b31e1e091c0008f1707c206b445789c911a609ec39b91b684c3009478881b31e1e091c000800b1e1203ac0d688ad138e230c0d5819d0052022c48782130d6a1af435f8f2b1e5a19f4104864d052a18d20d9c0011e2e009478883e10366026407580251e2206ac39982250d9244dc4d581ac836703ac0128f110356095412991cc81d7000478b80251e220d140758f2107c206cc78783671e3221bc0d641b585aa19bc0da41cd8cf6460a0d9c0011e2e009478880eb1e420f841a2800b1e12067412381b3035a22b445789c71392230c44688d304223c3413d86b50cfa471a0d9c0eb1e420094788824700163c241a2819d1e5a1afc10888c7136e22c40d640eb868a002c78480251e2206741b5836306de0db478781ad115a271c46180eb1e5a092c35f821081d7000478b8f19004a3c4478783e3035a22c44db88f7071222b44e388c31bbe378c07586b50d7a3cac45e84c5105503ae012800b1e123c3c0d5819d042a0844046918b231246a2012c1ab039a06cc48a8f0f004a01b68f58f18804b098479581ad115a271c07581ab00da0ab479686bf186e3c3417a806700490ab607581cd0e9e46d2036c2611e5606cc0d688ad138e230c07581cd0356002c784819d1bc63ba404688c51e1a0bd44d882ab1e5a19f43a781d70e5e007c03682a109ce187425c870e84c306b445689c7118603ac0d5800b1e12067435e8261003a022c04a82ad042509860e6826105f6098435e81ad115a271c46180eb039a06ac0058f09033a023446282131e1a098c17a8f2d0cfa075c00980ae84c31af40058f090c8a06b445889b7131603ac0e68364836703ac0e6800b1e1206741a2836b1e1e06b445688b1138e26dc461898b03663cac32286bd042a022c0468ee904c20d9625186eb0e6e46d20d9c0eb06d63c3c0058f09068a06b445689c711860db41b781cd033a377c6f184c50366083c045808d05f7098477441b39bc6377c075836f06da13141b58f0f039a06ac0d9801d012a0ab6774826304b63cb4786867d05ea075a0d9c2611dd2098c0d986c31e59098625b80ae8367098c12d8f2d1e1a19f43a7872c8307217c45840eb85f603ac1a28f21039a06ac0058f09033a060c78781b31e1a122c44689c7115a06b20d9c1e500163c24794863f03063c3c07581cd05220d1479081ab00163c240ce81b303ae19f479686bf04c221da0d9cf2100ce3ba412f8bff17f60f0c5b2418381d63c840e680011e2e0d9c78c83dd187103ae79081cd00023c5c0758f1907ba0bec6148bff07922da2075cf2101d60d940008f171e520ab479787dd00163c2431f8183115e27244be81b31e62002c784863f0e6e1d6434486651e5906ce0e682848307002c784819d030606ca075c1e51e1a03ac78c8f31039a1dac1fe828481d706ac0e6848b00023c5c16a800b1e1206740d688ad138e22e407581c71e1e19bc79686cf043d0d961fe8f3085f73bf42018f3085571afc131808d042507360d582291e1e0aac786836500ce09f40e68025804a075a0e6c1cd05563c341148f0f00023c5c17a8f210476) (q (ReplayFast.packedGroup 6 0x192c0d842a386d60a8a46bc63911ad25d60cf8eec8a5b068c2964973834247224b6c19d235924362bf915e831b179c0c641c5833e07122fbc5e30bed0a360d1828c8517068c145428f83460a3a144c1a3051107260cf81c8838f067c0e342138342084a107c1a1041d08560d08214842306841084427881e109a214c40f085110ae207842a835f06740d744cf8bca133a291c50d0a45147e286851e8beb178c2fa41918bce06420c4c5e70311063e2f3818e89a7179426944d18bca1342072c90d01c9247e4b6891e910b25b4442492992da24a2430c9b710c125564e48954845b272411649119392244247ac9c911e922be4e488ae92e327244c44935934224d2441c9a111051df64df877c925726fc495495b937e26f2496c9cf125924c64e7893092a7274c4ad491b93a6254a477c9d311dd23364e988cc91ff23fc48d486d91fe21b24b0c8ff132d257e47f8984923323fc48c449792c2125a225c961089521ee4b0887a90f3258443c48ed932623b2447c993111d25664e3895883e7271c0f9495d938e26423bec9a90ef9256e4d3877c8c2f25d430b495992e2185a4abc9770c2d25564b986168b43257c2d0495392b61682496c95d0b41150e4ac8542925725542a1491f92ae150a48ec9530a85125e4958496923724b424b444b923a112a444c91b089521b648f844a81cb2224072401190da0042432c8650021218643080108397067c0e545f18bc617c2958c1230317179c0c545278af6175429351438f8a450a89dc5e722754a062c59280a48306549204f11865e3c42156c5130559486e2f4921a839b069c0e642ab83420aaa46ec32d11b909060d48240a30306a48c051638bd6458a399c1a90e6510e620a8438887f105421f47898a2e1e22076c51901d9075e0d381d6843b06a410e46098bd21822303c5e90c0d18162f486048c0717a4301452f8a2614ba294c5130a51128620c84a08877105421d443d882a10f2273c5eb09cd08960d48224843f06a410f42238352088a110c1a9044113a62f584e889cb17ac27244eb8bd613aa276c5eb09d93c560008f14854306ac150529d8b024a728aac58122a94abe01680fd024a054a295c57d0bb2144c089852aa55b113c2b052ab883a119a954c6e322314a9e0c4859d099d14ae3d9852aa54b15c4897c5e3028647e489752458ae244fc44fc89f12dd1fd641c85df0f5e0ed43fa88310df64a2241bc5d90a26044c92246fb8df61edc41b52a38bd611342b052a18f161fea94fc0710836120a94ec5e90b9e13ec302493793a225b449b529b929a2742902c5e924094a6609481568be7178c2f95297828606b43f452958642492a949c5e70236062a948c7af0ff14a3e07791e2a51b03bc0aa528b8a6a2282944c80d101618d2943c5bb106924964df8924a50b47e409d52658ba24992941c5e90ba220fc30348db936e236a8d9c7cf0f5e46ca940c7cf065e1ff293fc7af24fb0cec3fb527b8f8a1fa28dac57f236949e649d89208a4314342905277817a301291fc5e7247d22862f383e9120224144e989bf114226f40c585410fd149d62228468a4e71d1c4de89bf133945de2be917690d300444b08868a3fb179c8fe51b58f7246d28d3c1a9234d49c608d813ea4df0f14608526d8a1a03bc291526b924e226a4a6c96d129949a606d8887921a221a49dc9d31275499e407839d0f5e20c2230c80f073a3cb20a2c1a908c104ee0a285350275499641f9226a4c7238c4805261913224128bbc51322ed149e289852684c3144c130499f9342267a92fc54d0abe1fe23fac7cd0d261fd292ecffd07be3fca8bbc7ad22ed496e313802ca36b144c2eb91b49d0320e44d848cf921a233a4e6c4f71d010d9e2f38366860b0c144e64365877e046c1f28365111947662f38273017647641f35259913a240a927c577249d47c691b87e4822b04548f852578aba156c1835255893216f2929c80f1e5948a628985d9245149460658df2a49f04fc0d687e4a49b04e406c4305939e26ea181c3030abe0c12905d20b0fc1492e08481290afe0552924c5a70b520dea923c50d0f2a148a922c7b90a55490e1c283e4a4831614904c1290642482291fc18b247b0d941f4523b89b6032a91cc29106420b2291bc69113751d3e2f1856f0b8a1d3a8ddc513237548d6286841d0a3d48ce01e80ae91c7274c471523193761f92487c5d9121d48be083922d82da48824a8c9d312a2150a461c3c311864772915cf0907d146e628991b8a45304242bf852aa44f17a428085810c05230e45083851185242e486890a9293240444a83e5027e0e0c4a45225820e4882911c27307d148862ef83b5030925064d08940a43f01dc0a1521d8666054290dc8430ba2181a90cc573242f1a1c3f45215879a0e5420252138a2e16f2908d12d0059483e3988e2ea41b202c418520b8a7a11a2904c10702a9481e3e787f8a40b173c27f8602a3d70e5c8f552038a7e04f2900c077027947fe20e8ffe8be315b42f851778bae14aa4b5c9011212274c4b688a112d645dc0c551fda25e046c4b7818b1157243445548e5937e23928fdc13f23f3259c44cc9bf113147de3719126a3eb1f343e58634a3e7174c8f151f1820600b28f7c5df101e0e8c418436786ce062a8f5c80f106147a6480890913a625b4450896b0316164c2f949af936e26ba6efc11d078e) (ReplayFast.packedGroup 6 0x120c2248c4b0dc64dbc3a347198b3a12ba224ca29144e116425184ef084e313c43880bd267211240c489570b3a1c642685055823a1e543c585c90e6e4b7409e80ef0a3a0b3c0dd81bd26ea121c24081dd27961c4482a8c4aa79713bc78b8c4ea6eb474c069936d816202f48ae8c4ea5bb01c409c9374a1e3110c2269339189d126e08e878b227e25bc44389671132259434883f707fe17249e0833126da04f4077851d059e06ec0de8b770d621fec3e687cb0ab6155c2a885c927821cdc5178a330c6a126c96e848103ba4f243888c4d20ab1b8c87882d520a94f2627793c89e2f02f4069449b946628bc35891d30bba126c25f8f1700fe45b48ba84e52793034c9e3c0bd18a14f1605e8188a6db01c409c936d25b942be3ca878b227e25a44cf89671132100c1ff93c5184604745ba813f0a3a4f1c34190af10321d1c13b8c0ca15f42bc23a90b0a78f259c44c811d027e03bc16781bd0376050c0388963127603349e1853d2672313c2268487091213bc8e953c588060ffc35887fb0f7e309c9e1c9671132258c471811d027e050c07780710592081c14381c105c91b7e44e86910b92147c291881d103600e41c386e30dbe23dc4898426a7834f0457c857118a54f062b5856515f54dbe068936f095d4efe89493bd923222da9ddc6ad0fed4ee632b843ca76f02f497e53b58a3e4b9425853b38b8e4594972851ea46f147c91b87e0a763201c48d539f92b6249449587e908d2045c186939ea75f0174064491f923e270a9bbd37703114eb6066818ca757196c21c53a98d5e14042444f5b81763d6a9d3c8ab13894e968de85f2a7470cdc0a853a192b61f929cfc07102b14e760948158a7371134272539980f6049c0a9539792b62494959534b8dc64d2c254539593a246f42fa539380f6049c9bd5391891e246a9c7c04908754e3621d8660a717157c0aa53898b161ab41a187fca5c717042b2841d25c54e1e2ef9286a70b019c0eb5287a4420ed49435383a2da061299bc445266d4bbe40792eea2a313cc8a8538180e20c340a8537f8a9215740ab48ff91fe00429bec6a70c69460e05880d1230613b297cc92512b64be29bdc58b0686055a9bcc2c523360b3a9bad3750a414dde29f84cea6d3041c9b453758836121a9b9c3c702c64ac2957c127255d4dc626984d10a7e4dbe2ce8188a6db106c290536b8d861c3a9b4c33b02a14d9e0308200a61f01dc9874877883a171c43b8520a6cb47c429153638f16148a9b0c04908794d7e28f935da536206a9adc5d902260c7c8f185290f7610f402689bf04114d6608d80bd027a4d5e44c9318a6ab14042e985810c094d4e22280bd26a24c62415c82b0a454d464928468a69f2494233520388d611a428e9202a69b12bc9a5c59b10354d2615e82b703094d1e20d80ef0a514c562ba878b0a5e106c235931508cd4d1629f8142a68707443e98680a6831f3c3fe533f8086022299ec6b10d4e10f2999c16d0746203c999533b80ba022299cc11b266f02f44cb53359282229a8c5c06523154cce41988310b7a1954363870ea4db1e2c93653318a821f92997c701076a26c437d85b70996012421f42958fa20a543c4532da25a02ba995c579106d26a62bc89a8a65318d4993c49d0e4e1392992c97112f94c8e97d910c923b143424484850886106c48e86910a3d06b697f81ad24f54c8601f8088a63f18943de531d88d621bc28f52d782564b5a98dc09d234d4c66452893f132d4c5e97f81ad22854c5629f87dd02854c4e29f8466a62300f4057801d01114c3e2b8868708d611a429f853d027a14743f0530d8dae1d0a947c78b251d13868ba84e1094149ee189927aa61715ec41b530990aa20ba983c3b510694c16053802ca6071074976530183ae080297fc11d0626050a97ec445099d4a864aa897c9e2f161c78b84890836156c950851ea5f7010c21d52f98f2a482e343920a934f04b44d352f78b06211430152f58b0620ec30152f3a3a6195c32d8834a5e303344b185f2a5df0e8c41a52ed8b821e548b4d13f22d2147a975c96325d303340c452e7883a148425492e5926a252a971c5210d2225942f9487390e6268a970c1130f794b7e3718742a5bb161c358913da27a121a96dc3c703154b6634187faa5af0a4c07652d58cb610f2969d2370a3d4b4624c84e4a46315ac3ca85c90a4620b4348854124614b3e2c192cd8ba6181222ec7c50ad614343ca85c9228626e44dd89510d22117428f52cb891e133a964c59d099d4b1e2e087950be645a429152c58cfa075a961c52f009a0b3a1a9c35312354b068d7820ca57f21a44ab40018002002c163445f88be254295ec65108794aee0ae85bc905720ac09e4891839e2242959d2b30fc14a9e343846aa35b256c8d692a708361e2c29752b983e6222a95bc795228547a60a1889923d14ad61b685f6a56714f423252a78d0e1faa8f4c9670bed472606689630bed46b6492895b0d0e119429e87e8a30b1a0c3f551738d0608228afc291060544f62ad87fa9e2f1ac42424eed8ca210e24e9c1bd0376474a4e7c7cf0ff527262268480938f1e2c40d49bf807e010c29449bd825a26de03185609353173430149a7825600b24d0c93b125d265e2f292a69327178c89e49918bc647a24b5c5e312d5056e0d4815a931315c478b48678b82219a4c2c5eb22e525de0d591848363)))) (q (q (ReplayFast.packedGroup 6 0x456e85ee98b3211c61b4add8f9e0ca456e8c3718cd2b764238c668bdf2ddc62d93c118c6000463386ab1872211c2e0811b0b0e0cfc56e8c370fee258c4b2855b0f160334348851f0836120427b8c2725b630e41ca811b187242bc2f78407077249dc0c74add8b8217ca36fcf29227d000661c81970002318a223c69b25110006580800121e2316c61c8001088e2b7489f896312de03344438c4500ee2ddc194883d075e465436f8c58a32b0f3462cc40704e2036a56ed3c118b22be457785c10be62b744b18123019a42bc5764c5998b243c662d913f12ce31a44ad892511324c3c6224c5996ee44d44b1811b26da310e2ef8c3b907a499a223c44718c52dbe3ca931691f709dc36cc0bb01b1111e5808c390002111c2c686d918b60ca45bb85c121e11b7e08d83b92526063c0b180bb17f91b6662d8b7711f644fa24dd37317f9111e2238b01187200049e086d90dbe31645b78c3b0b8a44d408d80770d0e259c4ad892511320c94234813d0a7a03bc1d387e10f16126a36fd3c1000244fc4b3895b124a22649878c4316d644fc4b3895b124a2264987896512c61e54066811b0dbe062405d8c008db31b6461d8c1d1e1701dc34381ac8db344fc4b3895b124a226436c930f18851b664ad92b7182e01dc97c444780024f0458092dd18b62ddc634913f12ca259c44c8925113a24c44b185c10bc630e419487cf088e046c49d80cd0a1a31146358a31145a30d403b933702c6201c09e91950312246c40d80f301e23c2c05980b70db223fa223c7cf18720ca422352dda5ba2dda9b6cc2725b7033461a816325b54b7689a88fb92c603346138821823642bc60844478b8244d44b7888712ce22644928965113a1a441a2811b188a31ac5188a2d00ee04f407980f1232a147c20f80d3016602dc43480db11f60e1c410881d0db21cfc4018469088e255a8cac78b25b2480a857c3cb145302ec0c743ff82c6258c06692b0800330e40008a292782318c58083310b0e31a462d858707fe2ddc2e09055075e177c2a3854502da203c1e6837d0b7a4654369822087ff2ddc89f896712b60ffc8a18c2687ff170489f83af0f160ffc85752538da6028c1104a2998c62c049e0800118720cc42c38a2918b62ddc2e08c3921e3415425cc54d0a960f3425c4a2998b631a45bb913512ce256c51492b718d5306e1e4818c9453046c89f8965113a24c44b180cd0b8211646128795183500066318c3900020cc49e08b011872316c51490c38b8230b482a8b76a15f47bc82acc351312304278fc16d24a530ce34e86a90c6930b60b683cd08c128a689a896712b6316c6168a291866309a625c86d002130ce3d78c32945344d44b3895b1452309c619d14318d130b61d791350f1628a44b3889912b6258c6168c270a1a1e2c2f1811d18d20c4c3e2927b25fe431409f89510d0601c40778443090e0b3c25f89d2985b0ebc89a878b14520ffe2018c270f160ffc6344a29907a28a2606c3b9031e289e05d8bfa8f330aa41bd40018002316a24dc2c9052230b44c48c068003000463544498606076416343ff92ce256c18987c524f61a0c9e140019602318c0008c3927820ffc2248b770b9244fc4b2889d1262258c06684590236289a224c3310f161e54224920716e911263cc87910f2a1e2c89f896f110e259c44c8963127603349e083310e6e046c1d390af18950ffe5bb8c3907fe44fc4b2889d1262258c06680010b924f0419884590236126c2248a278dbe4db40c44449823644fc4b388990b921e2c3ca87910f3230342248a27027930363c5811b227e259c44c813f144f03bc164829118662624606449ba27e25bc4438965113a1a444988963127603342e48f1f0a46289c09c849a944f44fc4b3889912c624ec06689650d62289a78fc78b11b900060008c62989f1ac43fe400196ee44fc4b2889d1262258c06680010b9230e49e0833108b2046c6278f1f20aa306e7858c191836062436fc59f02c61b7a82ac5c9227e259408d896712b622744988963019a116495b90549e3f0e9c08d913f12de221c4b3889912c624ec06687370f161e543c88799189743c48618449027a03bc28e82cf037606f478f87111896274c371910e9e3f3c7c0fa8f31097e3c9a78fd3751e3d112689f8963019a24ec878811b12ca1a442e492dd0d061122861c78b227e259c44c813f218a42dc077851d10320b3c86190c9037606f425e91d2989f42bc61385c9227e259422c8963019a046c44e8931189e4db605880bd18a23c2c8ae8c4ca15f1e2c514c6b10fed000663193c1227e258c4b2896f019a24ec443800114522ddc2e486910a4604e444e8931093642bc7858c1901a6306e05880bd22ba306a857c5c90d22148c09a889d1262116418990559e16312c9b68c4f989e063a78fd3cb0901126e2e4851f08361ac424d848127923134785c6e3269928a639b8a291099313e1e381890b3e1b7a514d13f12ce22644b1893b019a25943588b77144f1724348851f0836046c0a18071090e126e221844d26723142000cc3927820cc48578c270f321e443ca878b227e25bc4438967113225943488963127603341fb83ff27820cc408e849b16ea43c482a8683089204f4077851d059e07d40ef800108ea3c7c16a8f0a889344fc4b180cd127643c44b4899f12ca1a4449885c900e201d409c85210836) (q (ReplayFast.packedGroup 6 0x32c7024ded846637b47388eab047a0d2476c86bd0c8a06bc45691bf28de079472f4ded8bd637b271dc863039137b63aa8730847719bc0e44233836e08cc71d85eb019608ec6f6827d1c7e092471e423b9c7617ac0658ded1c7e092412f8e3d1c8645fc11d8e41a9620f5271fc5eb171a386605e8cb29b9f1cdca494233836e08ca4b8c0570cd60722119c2291c7a17ac11994bb0bd617a40688dcf1c8a11fc28487691c9d08ce11482350466390470c94a31bda52bc7238e4b0cca38f412b8e490d6e18e439f85eb0bd203446e78e4503ce38fc1f1827b11aa234c4bf89710d161bac22c84a30a0552be2f594ae9c3308a42f48e1904020cc4a5ec337033552be36794aea977032c6f654b98eae1cc2a5bc09d0e6552c62d785ad296152d60658dfea96701c478b54b185220dfaa57c67d0e6952b62f580caa957257c46054a98bd6529e39b8730a94b0da410954a38bd60274a50c067019d527e2c2860685c30f240b1949685bf0b842a082dea93b0b1c29282c4a93700cc89447138cb208c4a3e88410e25526623b804c8c17182c30886eaa92f02f48e4818ca92b1c7426854938d861c2aa48c57d0bae1eb48e7548f8e52114c27245d58baa126427986fd086a132aa46c47b0ca2010c21f513d8b0e44f29dac5672769522e2b69446a91315b42fb54878a6214fc2f98f29031552162b98687272d520e04c8224a9031a9c3fd547f8086194423d843ca8fb1b2432c82310e1d51ee0848528a8f3267c4b4547788b21acaa3ac6570cb620baa39c2cf28e3039c150546f84b20842a36c1bd0f6e0b1aa35cabf0d0e2a4aa34c4c30a0d519e198827d080d41b61a7906ca8cb221c4b741998332486aa31c08100f600b29c2c67d270951862e685790c0d517e2b785f2a8bb163c2f9545b8b8617caa2cc0d11e9d515e2b880770bee47e497f545592ce44caa29c4110cd2112c4c1868aa8a3513c28153cda79a10a2a27c77709b61dc2950d2a10d1551360d381a504054ae64b191348e5f186c39752b58bb2473a947c0312526063c2cc816102be014449580f908224ae290bc95b11324a3a1fdc56f256a485a130c57b0a4e09843c580ef07f5512e0cf81a305c9500ea018964a8931764a0854478b8a17ca2cbc8a7128222942f38596a4d715dc3438077028649ac2354597817a11144958597099d51162bb813ea7cf15dc785528f8aee450c947813e87f71f149f343f987f20feaa21d147106551062d385a906f950fe24f802ca87b15ec130543b8d8e1282a1cc0ed00593ebe1278faea86f01140248528a86b201c40e5433812a0322a18c597091e12444a8895700aa112aa17c68b12be22daa16c54d0aba121aa15c6df256150a631f912908820722a13c65b090d312e3348c4aa84b21044d85423815200b2a10c1c105cd507e26d8506a83b123c268541b8e0620ca9d4c58127515066407837a966f15a42b98b36a82f09f438851f18f2a47c29f2c5cf27c950563718807103d504e20e9002a3e347c428f46f18de20642a08c16d072a06129dac5c7083a4ed2a07c0d11e994d662229358a81b1f149f4540b8f8a3422a04c56f281146a608d91a92525012e02591d2a6b301dc9ac54098ad215dc5a6447d8b8e148a238c47d08e21582a03c6790cee1582a02c5c10a452d465a885711b55500e49884aea80306840d853ff835e4ff60c1838ea3f747ec89953fb823a04fa9fcc41d0a414fde3e28cfca7eb1f941b685f2a7e71f1458f53f18f8a340a9b2c79526c94ece20e93b2a7df13e430453ed846a05129f5c2190c690fee1fd8606a7d315a43ca85c926c94f9e08e924ea7cb13fc30453e38b02181a9f0c46320054f7e1e1812313220f929eec087065604a48b54111886604441564c0d981a12029edc98f0dd54f66380915098b30ca43e78c58a7af176c38084caa7ab0f3419253d38f2a1f929e8c5870d5612029e7c2770792423a903c329240d4f3648c8010a797027401653c980fe00b29e0c27701b14dd64bc807300214db637184aea1871ac428540019872065c00046f1a66a134a2f7c5a50c0500060008c390bde1bc46318b012186316a96dc16325260f246085195913204f2378cc631602316c8ca8b770de20ebc6338841227e046c4b180cd06620a0c20383b92526058c96d8c128de31bc45ba8b6716e6210489f91ef12ce4b763c5895b22851bc640783af0bbe319c42088330de244fc4b180cd25ba0ee408d930f831e02ec60852dd82da0df493bc09904414656633883d0f5e0cd49dd50f18bbe499a606c04323a523fe20c85bc8bdf4f042f78c0d1602318c5bb8c5b18d61704286811b0bc644fc4b189650d222274634879525da148c07780f301e243c420780cd145a23fc61a50f198720e540b683cd063a0a441bd82c920ab0b14408865d0f7930365808c630bde316c635913f12ce31a44ad92b7184d0c961928adc91ff058c40381891236206c05980bd016e1aec25288fe8fcf14342e483130f8a01dc3ca8143112a225c07589510d22270c28f845b0fcd208695b836d227d17be5808b7718b630e400085ef1042318c6338c0d0b824152606c84706520e541e68add8506101a513c96f110e0362410cb7718b6318c08d8c390b82319c622884700ee17c419f896312de0334443936d023630e41ca8821144e30342034a2784e2289c06c45ef9872) (ReplayFast.packedGroup 6 0x3b44762847f0a1100162f583db04be00147548eab1d3e191436794af0e6a0f5c0d78e570cc60b4445691cb038d00161ed85570ab20f8c00283d507ae0dac2f094af063e0c222f0c5e91d360034717425f87b617a41ef860d04be3762001c5eb0196000a12fcdd71c450036190819a800b17a47138ddb1bae3a5a001c233036a23440018235001a17842f48dd304be001413d83db1bd20f8c4ff88ad23960a2c6f149ff833a06c410681af058200dc31f864513fd37a67548df90c8a0a2c6f2c441035d378e6f58df71baf05340cd4005836a08cc4688003046a00342f08dd304be001413d8e5707b60f7c1f18e591b9a39526e9cdd91bca1cec13d83db07be0f8c6ed8dd71b9b0c7c1eb4005846606d44688003046a00342f0825f000a09ea12fc5eb0bd21cdc39d873d04be142423f8ece800b06dc11981b500060f6c0f581e70c1a00141f18e971c3e0f541b588d582f20b12002cea51d4637f422c80048c1b0f7c1f08e948bc302640d485af0b46094412b82550bc252b46e58e031bf237bc6fd803d0c8a01840d788b311f2381c1c3834529060f5431683f7005a04040c2400d846a17ac0068257019600cc10688b7131e17ac2f48e030e76191435b86eb1c0e149425185030a0e11643b48dfd1c0117861ed94ad1bf237bc6fd83e307ae0bb46fb45258bd652d2006c5eb001a0344a5a425f8e763b0a006c23511a2001422c8dfd015a00cc10688b7131e17ac2f485070e6e09ec068800d0c8a1adc37488171c920f6c2f483e30a4a21443b48e2d04be3a62292c5eb1c79003676787691dc1001605685eb0bd2140a001c233036a09c40db8243000a22b445a91cb237e21c4001800d0a4a37a42f5860d01a237fc04a80c7009e019c11d8e5c8aab1afc109452580e217ac2aa85e90a8e120c24384c30ebe141a006c00d0076192c36b85e108b237f429245e19bd21784306c5eb0bd2130c28145e18bd639ac6f186bf0556084c6ff808b275d149600684590852109c28685c71bd217ac2f085250d7e0aac10882130116024c04884af125e246c1ab8df9275e3762292cdd31cda11fc735400d8c1a1afc7344003800a0124263865723ce10f422c800d1bfa000a002c20d000a06ba001cde90cae0124263843d1b9a1afc8f388ad116646fc44782130006149408988d4801b11646fe8dcd0d7e00cc0068369041937f631f873d0cca50bc0d7400d88b237a4019820d116622dc447895f001a18fc6f9c73d1bdb19943454de98bd6092c12882571ca237c46eac067286500360068dcd9cda11d4735400d8a3600340898e1308ea3842306c5eb1cd2092c15582131bfa022c003823b2942396a292c049098e479c21e851b0a4a092c00645259ba611ec736400d8426003407c40058c9218fc325860f0c1a18dc0178003000a00cc01b85250496084c46388db1b9a3a847078ec105663a441a7828e9b9b131c21e88d5001e3b4ca3f8de891ab373423d8e1291a3067446a88d1235e46fc0d8820d035e000c01980370c6e183431f86490c8a27fc11a85250496084a292ce691c1239cc2638525009527fe6f68ece84bf0cec0cd41b584be08a40da428b80ae09a411d41b58466097c70a88ad237e06d42f5828b1cce27fc75c82ab143f032c6fd49ff8bd61cc43ac8eba851708cc70a88ad237e17ac135828107e60fd4065920f1cea0aac703426b9c820f5a12fc233036e17ac13582431cc6097c45691cb237e0a2c74482ab1be602540678067009e394c12e823a851717ac8c98e53118a4942135c1b5046606dc11a8e870c8a06bc45691df1cfa09ac1458dd51d1e39145d089ff1c7e0f5a145c3db07ae0f54168834506d639dc2968e0b02f23872135ca1f1d0e19140d788ad23be472c73e85eb1c960f6c1eb83d505a20d141b58e7705160a2430980090396394ca518df301822ab41354e4b9d0e19140d788b311f239f47258dd5868a3752725c3871cf538fe168826a943f39f471f82d1143e0f5a722c3f71c3938fe7438645035e22b48ef8e7d18fa29041358dd587aa287e70e83f71d1d09ae18f80990352155c2ac834506d639dc18482c50512073c02280dd005906d62d785ad077206d41be837b052208a41358c7d171a0f0c64d83311cf20b5472994a31c7e37ca135ca1f07960f045de83311cf20b5472994a3295e37cc1358e88943f2e7c2f58cf5018249420dac1b5045206d41198e7b046a3a1c32281af115a22cc8e588ed013206a411287330c4618ac3168e89143e394ca518df304d6375400f81cf054239dc1a38c8a9bab0ee42ab855903ae0b4418f83071cf20a4c1ee8317005a00f40228dd50272382a50fc5eb0cde099c0e4804f00ae033c6f941b5846606dc2f581b51cf6090c731825f115a46fc50f8e890e621d2c747425f833a15542ab85590a8e06c410682c11cfe00dc74584c7001e382a0dac2330bd6097c70a88ad116e472c8df898f12be39140da8a1f055639260658df8836b19142f481b51cda1ce433288d70d12205c3eb8e7510a2391e140884c836b07e40f28e65036a3942722ce45143e08f47374e15833a06c410681af006600dc31f86490c8a391c11e8ded9bca385476d8ebf0a4a523212fc2331bda097c2f5827f0e61391e11e8ece9c8b08f47544e3d8196381a12fc5eb1ce23b44755823d0c7e0d2476c81af0d7a22b48df821104be))) (q (ReplayFast.packedGroup 6 0x662767c5d125e93b0e454818c9d8313ac2748455287d38262f881bd92d2267c3a341bb852206f40dd8e08855f144c15744e1819a179c403888d02c614ec48d409f813e138275fc2cf058a1e0c3de4ebb80ee4f0275cc4151d6f1764755c1130a513a9624792fc9d470e14a0a43dfa3ae0f741ef8fc49d4320f474fc7af105d3a6e423840c9d33152c1844e978b964d3274ac1071e213a4e44e881a9cbf176472f4e9187721012747c5790b9a473a745c4151cbd3a2640a85bc9bd71e546f54e878bbe044c3dc92869cff17ac7334e7d8e5a13b273dc8310b76061273cc5bb106539de5678e758e3a2902739d46b157539c620a84170b12121a737c28308190dc61b885bc9cdb520c1214e698b12105420b86af2289399e2ef84190a2a39960b6880f0b79398e2798e61882a10649eb4e5f8afe51ea72ec5c3091e500c89f4e5b8e060ecc4174e59882a105c9e84e578b1646ca72ac57d1c9717642944e278b16145420b87cf0252158236fc6df0315388e728837e9c3b06dc13e82089c1b2aa454e841d1571382e18a94449c130c0c0e781d102e245e41bd4df9873237be0db82c69bd717249ae8522939313dc4e44dd38b9a14a26e5c7ad23dd32ae34d937c980b174ca4f4b658ade4b1a2d1c5a312c5287e8e4818e8b47033405e818e8b2316442cf91fc8aaf012432b91e685db01c406d426b84d60ee42ab426b8b460bb450f826b07e637aa50fc5eb143d28ee3ac8730947328e451d863491a302f465545a385da088400185eb187223441fa8b650b463b941318e748b4717ac2d148d185da399c00185eb11a22d9660280bd16c923460018221187217ac1318eb90b470a0c39842ed85da155c2d182ed1d75168e17683530806389c2abc0031822000c5bb800307920f2c61a8ddb184d0bb62ab83f307aa374c1768dcd11a10bb62ab83f31ba60f540ec82ed1b960b122acc0bf17b9155e71c822100060fd461c43538442000c61c422180060f6c6f785a31c9639542ac855706a60f5c13582911bf2073c04c8221058a18b44ffc045020200b21a9c3531c45155e72585a30ab238e44ff83db03e2383470585571c1138362d18e4b0ab227fc0ec8def07b60ac446845599c3a38343168e4b1bde000c2d785ad0ab21836110837e8ab3168c72585590c1a37bc1ed8e129c3b392c2d185590c1a0f6c04c826a9c1b37bc7258e550b460f6c6e58e1d1c1939562d785ad1ca706ac0d4837e9ca302649f645599bde168c1ed8dcb1c96151c2ac85e90336055c0f782c5052206ac70e80030b5e16b41eb837d013208843168e0c9c970e6c6f74e49833e46824d9c77b136538762d78559052e03b22d1cdef07360cdc18f83db0b5e16b42f485a307ae0dec1538e1583360612176c5af0b5a0bb41bd4def87b60f546f74e0d87b617a42ac85471b96066ca3181568aaf155c2f485470eca20a470a4def9c3a0f6c7068def1d3d38367068e4906a70d4c7134e499c1a0f6c7248e269c1b0f6c2f494bd1c19392618f8e029c1b38741ed85570bd215642a3860d0336372c09881571c1a380c721c1e30615383670e860d0aae15640f181fb06163adc0f78e0d1c860b3c16280370f060a8431f80dd2252245e48b80f48c1b18347244e119c2244a270ec0051c3a05f47134deba95a37aa724ce9f1cfa0f8c74b4e458736376a176c2ed07ad390635f82109c7f1dec1474e3d87ae0dea15fc2bf116d38b622081c49c3f058c9494e1d87b60f5270ac7fb10a9384e14883d69c2321e445a4e0f8c461c3a705c5ad0b4620d4704c5570bd2151c42888530ed61fea702c0bd1bd5380e6e88e0304662ef2701cdd119c938068ed828c9bf71af41094df98aae156418583091ba609aa6fbc11b252d37d606e91df051137c67138def800a378c0dac1b519350a96152837a9bc73444002c0051bc532b62f58b87017a32b26f4c0bd191d379e35b86ea9bc7322c1df8b8c9bb716bc2d68f2c9bb308bc1624dd788820a2a306c60d1cf60f7473c4dd386d60f521a9c3dd1c3d0d461a883529ba300145c683c318f9372e2f48bd9820e066a4ffce231c3a0f8c70f48d18b5e16b42ab855906f60c241eb45e183aa0c22292c2b10611097e029823a84670f1c68841b587922ef2001c3b1000500161e283bd1759000e0da8003000a17ac06885250196381439887571c0d002602981ca800b000c0da8271046606dc0028243001252b42f5825f232617846f882451bdd1786124824f1ca1097e73882491c0900260048e711d56379ca568e05118a397c2f585e903d63b4431f81af115a22bc8df88d310b60d141a783491d263ae417a83d307b609ec39b94691d8900262f580090bc2032c12f45e18bd617a4261874d0a0d097e7358dff118a3972004c5eb2325001611a8003036a08cc2f585e9013227fc45688af2396477c46980050bc200246f38ed911a2381412782531cbe3ae46e58bd90e6e097a5ecc2531d72093c72f82710bd602ec05f8bb11c5e07ac1fb877117b1372e1ed83e307ae0bb474d4009813217aca5780091ba2093c0658dca80131ccc36785eb0e6a198c39894af11a2002473087571cb900261a2824f049a37ec1b58df51ba6072c00482889ba70b4416983d7066237da468c5eb275d17862f58eab1bb252bc72b824f275e37e2002c5eb0bd2001413d87372952379c76c825f8e7e) (q (ReplayFast.packedGroup 6 0x1a2c4bd897d23be22bc47a852d22520e2c81b93b10562429aa80c30d00020a0420388411a11200e28685c308b21e545b28ed1081e108c401950129de2e7aa80c74f1621201608d8a2890070d142e187951da2108c207850d163e1d3e2b785f312ce256c3f087e50bc604d449586690d1625ec4be88f5070e1d3c401880514a22562a7fc3b529ad480e2b785c30be6259c44c892522d2107490184670fba14fc95254fd808e06dc05754fb823a47eaa7cc19b2459536e2bd9216a4d3170ca6d4b09a616155c24247139aca1c4c9348b08a43b064c083921ca9ef10748864e439c861012934c3a703260ccc40b87d7109a10341388dbd020e054403885cb0ade17cc934896ea9eb041ca7a54e5913a1a442e585690f2a147ca7287e2a2d310748b454f58afe4a1c487929722d92c265f98b091b7953ce27484ed089a142aa78c0772629508e20d852e96132c24389856f0b9617cc4b286912846537e0778113248e36caa11d4df16b90a4e18e83a704fa06dc44882c504860a4c04c9422a9df172c2b785f30a1a3b443ca94e6a9bf172c2b785f312c603341d388170fae2134a7494de99cf339c8f154ed80e253ae05d80d2a9d30c741e68291080e0c0c0ec82c4a9cf259444e89630bce172c0b1880712365396252881a96131c4c2e5856f0be6259c44c8b0901de044c5b28b4f19f24526189927096130cc42e58b0916ba17641d3856f0be6259c4ad84a3023634141899143242e1e2c673c57b258530862ec85130af60ab4088844d23c6196c8b687a9130a18d2584c5cb0ade17cc4b180cd161233e47698cb696130e9c2e5856f0be6258c0668ee518422c6c7698b089843205c3eb882119ce308413e81b71d7e4de430c91491c3a47fe03081d68e27371c8ff8712a9c7069416251ffa9c6064c193924b094648242c4938f0a1636048ff8db2a9c7064c2ef84a3020e24549129303866605440b4816b260553660b194dc8e272fcc5ae94e302360ebc2ef84a329b205b44078dbd1a0a44cc189896712b622648a1895310da51143c5868300e203bc8f78835245a0fdc200840306fa1c4c10454e3985a2d746de913312c60334a6f54e18272034aa6fcd3b1c3e0f2466254dd81760632a6dc463096153666de913312c6033469d93731a09535e2ef81130f724b0aa6ac9891989534e93894d1a3f244c2a67c1cf040d4e0e05483b1270553361e183bf19b9532e0b183851dc1532641a947d058d531e1c28364a75b15a423e8deb128e167c9d654c5817609d41e283e9120e530e44180d6a3171f741f448738e3a52fc4398742a2b713d42c085e922b64e6c2d8849f23160312a60c71d297e21cc96f54bf8e3a5072a5ed25907cd45862c0916109ea11349be94bb802600540625185862a15dc123813f00e203bc16282cf05ea1e2c8c28204a96b160427a88b8a47b3fb430090cea17702ec1e2923d031d3f8e7f1860121754a2e0b183bf2516527aa58c48f017a0624a57d335099d49ce93987e8a95b03bc3c582cea947445c84f5467a8ce3f12931c3e924c60b8a854d0a91fc13c461e1811b062a3c448a189b9138a033448594a2a953046c18a88e711c603ac2458901048e528e0c780d107d105060db811d0f8a256c472814122860b8c077878b050e0b32a4fc163077e48fa88bcfd10c0242527ccd1171f3214748855469a8d23fc2a46c7d308a6461aa3dc58109ea1134240848900864f22a37cfc728d742143009080a8d343a430090dca8cf41e4300907ca87f0efc08d8e1f229e091a755c5d30af23aaa93dc577062a1fa26fbc5771bed42a68588601216d42969e38b76860b0c1440d4ed78f8a3392766c10724f53a167428ecd0e7a3b5a835c31f036e07fa82ed05d20d642a41a790d0a0bb4294832834720b942961ac8349214950be20b85150ac150564e98208a5a715a496952519cbe15fc96a9250a55f15349575403852e4fb609280eca7af15142a98154a717152c9c553d1824e01ba9e0c1ab034e0c229d8cf9321b2147487653af88a201ba796c3bf1e594df6244848326bb19448e952879cbe17642bf9286a62f05ac0b48107066e0544981c03d25d94bfe0b481ab054218c48b652fd8c0e1814280884e8fc714342e3892c8c2f378430b45338fc614cc3f548778d0e21da969d2d30fd54bd60b193b09bd715a46f552ed82ee02bc0db89f5859e0b143c182a093e727cc4fa802ca5372834507802ca52f049c03e8152a50f494432d9437087924560b6839b122949ee04393a2a4a304248dc49ff93fe4882907c5cb0ade17cc4b291e7913a24c43ca8e96a3b317640b6839b23af044c0c251a18b0213d430251938b9610748f851458ba645128bfc5cb0f2a1074797929b0a3d45162bc811323c542be2e393f8828304743e2857712b62264472895302820b9c3418071038206dc1014f2d87762e7a78fc5cb28293c462bb93169dcb15b498141ad8aee06b204fc5a5013d21de2b388769dc30f148ec4e1d8662387276dc3a528cd1c4e36487129db318fc0d74b51a8122d42769c123215d3b462b292ec92a715dc93d486d8aee4bfa288c3b51e3d039628880e48a1f143c4a9477d8a1e1df224bc413092d1046208886c91131044444444b8822112a750c3a91d412cde2bb8b36843b027410e44b9863a12e20d8c19d0361374e2bc8dd2980b065460241998b0a) (ReplayFast.packedGroup 6 0x2e43898a4b1a060a0c1d3831d1b8621049858325081a483c0005507839e00b2525c0b90e26292c3c58795237636ba525d5071496340aa87d50b1129292e18e8d37158a292c4e5950b819a542a525c6af0506201c2e583a710361b5c631920f036e292c149550d8bce34dc0b188071b5e5394451950b9c3e54261e48cc0aa0f128c4aa8d02a9b71764a6d5505926212aa625c5d90a5d02e605c87132a0a312c5755505989615bc2e185f312c6033495d54ef8ade170c2f98963019a4b0e769937316054aee7698b0e989744cc4b3895b12a6450c2b787c5074e0c4c341878b05060cc49e14add98960822292c3c91c3d02e62928aeb0e261494a7780b90bb2144c1d384a3173e0c7496194d70f16128c4aa8bad17f20a0c40385c30ade0e9c18e85f312ca227440d86d712ce256c4b188ef0946255450b8b7715ba000c1dc81b7058a090c143820b29060d8436986d1257553be05c91bb0f164c2c2bd8eb9173e128c4aa831d074e15bc2e18bad17f2201c899896512ce22744ad8b7710360a0436b8add241f1abc0db82c505ea080256eca132a09149638980b90a4a2b7490784a312aa53b62b793978b8617cc9adc963019a2932907d13312c6033408d84a312aa540c141913312ce256c4b1893b019a0e9c25185d9063a4b0c3c594d712aa15bc2e184071006483c34187690eba1d443f087bf0a7a4ce49ad939705270e9c0db82930352090a9cbc41708321394556535b92ce256c3f08539186a3114a739396a41f4d6c4c48955241e30d29adcc11241f0e9c2ec831d25861ea43dd935b036e37642a582010032006c149920383a23a4637a86349bb338740db8c4ba6ce022256ec56f0b8617cc4b7888719d22c7c03b80d312b302ec63e4525817215ec8dd930b1d721e2c29284a312aa15bc2e185f312c603344ac8a4d965a53641e48b0e942b05a496b49598b8615bc2f9896f110e258c06684a312aa256470f83b905061abc50a49598d5e256250ac5c30ade17cc4c48965113a128c4aa8803100e206c36b831d074e304451f8a4c92b330d470e94ed1915149605c82ad23761eec2bd8eb90bb2144c2e1856f0be6259420d85250b862c7c66e898918f914960b689310b86294c89c9165184e123467a80030b7a13dca47917886970b141ba8242817314945f380b90a4a2f1c1a58aea8a4b14942e184a319fa25544ac4a118f16396a292c0b9142a02e450883a7189628441d3856f0b8617cc4b180cd0a4a2b744208dd900022cec72d878b22d1376608d950310820c9256ecadd1d220d2c6c34add9dca53bc68c4a15863a1492508c4a312aa14966748b1f069701dc90140b98696128c4aa852515ba11641d3831d09462554625856f0b8617cc4b7888712ce259428685e3175a28545758a131422285c5c68b77050202a4052840d10822fe43ca8b65241e201ca7286e50dba03cc078815d02ce02e496b87c30f8200b44ab804f10d1312e2b785c30be6258c0668c4b02c637641dc929329b1376614184049897258c0668b2d02360a0c20283b91bb1149629284a312aa2b765f385c312b32d5469a89891975255618e83a7079a23d418e83a7079a1d3a292cadd00022bac14085c30ade17cc4b3895b12ca227418e83a71426285ca8383cd07ee2eb45c6895517f2177c37d87031cb620cc94486950fa6029405487710e66269c33e8525048525565088a150a1a170c2b785f312de221c4b38965113a11642f1879516ca3b44403881b01e603c421194e50dba059c05c87c30f8225544ac897d115a1abc0db868b2252410a05cc95b0ade178c3f287e1027204d4069892b017202fc6255507942e284c140831d074e23d42038bad10822fe43ca880710361b5ca82d5050f7e0a4aa82ca1714260c741d387e10d06293256ec5c30ade17cc4b180cd15ba0004a8283b9079a536659694d9161d5416140831d074e23d420388411d232cb4a778b6295bb0a0c08d85c30ade17cc4b180cd063a0e9c0008add1d2253a420395038772540670f8dd89d230c741d383f7108223d44014add8236170c2b785f312c6033440b94ef15ba0ee41e68dd9831e02ec6454add863a0e9c3eb86af036e2b7437f8ebe95bb0e9c18e88f514de29c4526c1b70526292e16282fd040123d61488dd906ed1c6638c9292900735044c48cca8e9f0a441bb82c50132011c057434b90060d2c29e856f0b8617cc4b1893b019a4fcc5cf933919ea0cc435784f7200a1f6c7f2434b900633f422c85c306962c7c2b783a71a1248b4526828306623a421a5d20f0dca2c7c768840f16ca1e54286856f0b8617cc4b2889d0bc61d3c4038a4b29ca0d2c40e4803900614f42e1856f0be6258c49d80cd074e23d49f98d09173e210499c8cf506621abc27b90c50fb6445247ac0010502205c3eb83310d5e06dc70e8ebf040201fc30c81d6900733f440188f51a122c7c42085c30ade17cc4b3895b074e29341dc8add0fca1e2c72d800095bb0c3456e4a4d99ba292e2f98963019a387c5cf48f5900614342e1856f0be6259c44c895b12ca24c44b184590bc623d43f287e90f161e5c3c793b1163a2e745258a4d023649c4952892b0a3a19a4a1884aa91eb11641d388f50f1634249d8c84123dd23d61a285c30ade17cc4b3895b12ca1a443f088670a3e106c21284232a020fdc58f850d0ade178c09a892b0cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x4bd43ee90e3278f206488f52f581964f1c7c24fe987b602e40cb8fe891d71f5c40b8113057a0b0c15983a70c560f6c05c819701de128c97a951d18ce0294a8d952f11d654c65ae83131a0954be1e6921504520dda475c8eb27d236caa8dc27d2a1308941215383a70637ac6d952f5857a0e9c1ed80b9032e212c7374f6181964f1c7b04f898f0220524aac0bd099d00bea8d8955005e54241988197074e0b3c251881725ea54640db82cf0dc654bc3ca8fe70fba2be47c481f5201d54be3719016aa5b2d5420e8b3aaa1325540cb85d32822546ca96830d074e06140ae831d25ea548ca84552d805e0e9c97a82cf036e319aa91c7951b65546611f8710805f0cc4017462b8c3618ac3de5509aa12179c9c188eb0fca26eca728db2aa1315a42bb8b4e91d71f14682402f92aa174c0cb87d72a36205c1d3818502d605a425192f52a3a50440179508862f0fd480c402f902e0f6c25187d704fa02bc0178047007a3afc162861d0c6e0a841688c670dc63f9c7c4831711d622bc8948fa49f133e2409c8f00aa13065c3eb8817074e10142e9818502d605a4251941129fb53f475f9379058a080430e82f50541255619889552a32546c1d383db21970b3c0db800092ab0cc43eb951b102e128c97a951d07b60bf437195092192432c4aa9522a1971f5c25188172a3a1e2c8655367a6ce38728ffc20123fe0822a8cc3312a3154aea209410a9df1f5ca8e94ef203154a601e952784524d92a92c65b0092474aa8ed3632a39546ea92951aa78b046c9e255258af247cc6e9865b032e0c642ec84a3074e0614a1b936102d611dc23a8e1d015d461e202823704521cc416286d5035623a415043798af247cc3d48dd30cb617a4289873105ee0b140d2822f134e1b541bc9186926f172c258893710354e0e4038d3a85f3196c38893630e160eac31781852706545411f936102d21014162845105420bde17c82f70ac14b0696088f6aa370cc4a8483a707b60bf437185d925ea172c2518ce70f161eeca8d90c9219653a4a91cb5b2a430c4c68150cb8dc6172c86582932209432e1dc90cb02c634daa8dc5d90a26205c388870b00061b1c36285bd02ba05b414990cba196272c40d88071a6d432e066929316b5431e83e90cb0e7a431aa8cc4a3074e54241ed82fd0dc64bd440b840d2032545611e8710aa1b151c2de5509a5ea53be40b87d7109953b614382c4a763195432b852ea6c71874315870a9f8b09dc7e252f587b61cdc05c819710960e9c1988e6ea29f1e545aa4803a78e3d3a37dc5e725e902e638980b905fa2fbc37d88029cb71144244480381de044c4014a298f1611f2401cbe717f22104433878b1cb62dda37dc0ef02262d945f342fd817203bc38982fd0df6200c514914f02262d8c5aa93b1249f1e2c433514f81720bf437d80ef100653ba514c0ef249e200e0919133062647e4a2246fb96b61c4c05c82fd1006048c3e280ef062628a437d8dc294530bf405c80ef0626048c69b9373229e5112401cb5b02461f14077831327d2044ca228895019a3b4c65a42fd81721c4c17e8803163e1c4c05c82fd100628a49b18c2d16c50c1618287e4a6cb0264057536381de493e5b2811316a928a6a7688038ade170c077913312ca1a444018a29249e044c6848cfd26c64ec2927c3950ade03bc8998967113249c418689650d22170c1e68113185a0a441bb81a91b722b6c0dd85230f160b1a514c8030ade03bc89989650d22170c9238a29022633f2514d13312ca1a442b785c301de491c0b683950236259c44c813d00e249c418683cd02260a441bd83cd05220ddc0d48303157206ec14181d1058e08243279178900728a48998963019a15bc0778967113249c41d3811b061a0a0ca8185c3080e21044014a29a2662594348856f0b8603bc9238963019a044c69a8e1f079232ea17ecb5b0e2602e417e816d072a046c2bb80ef0226493c9b28d0119ee4ec440785c70f160acc291837b128e31d41dc80cd14514d966168dc2a49f02e4389811305fa05b41ca811b01de172c2bb93651a062b145618daf05220f343ca837b060620ac408881303a20a0c0dd807100ee18d410486a91afd1bee927878b27610bf6a8480ef022634dc1498dc30bbe21041d386fb023615dc6818ac5158636bc17e831d1c3e171c45188a50d222264291813d0f1601c48e682830d5e4a240e88206aa13044ca865365861a0c749f8936519ed0a4ea848d36817302e45f78293017254545ad83950246546c1989517114a5462a8fc0cd1da5547632a87bcaa370f2c66055199da63302a8bc3130f8a256c472914305c61e2c14382c8aa2b2d6c69b83130aee048c6319373114a256c44c89530286544e34180711c3954461f78ff2852702e41498beeaa1f090c4069482aa1717642de429381720a4c5ad54d787560ebc630520f8bd611341574a4b888a52c2508c0bb19810a4e05c871314960a4c68185770946255469b82fd863a0e9c2518dc31afe2104a6b8daf0b8e107419283b91c3e228c3488c631422147a149cd03241e0a4c08d85771afe01dca87814285270a0c90785771afe01dc17e950b0526248429e87db08d10bf603b83b91c3e330445380bb1106034a149cac5100e0c742e583a70aee542c4dc89cb18c606dc16782c50f161f8440d86830dae080417e8292a41f128c4aa8d369497) (q (ReplayFast.packedGroup 6 0x18a40d381a50d6608020b5c4a30a1605ac0b4802d0c3e189c73986b320091f7e017819309463f141d387df066610347378dad05063b349c78d7d0a1653da766c1931d9939be01781930666041c1d387df081a48747e283db1cde1c4c7b8878b03de0b3a7b8c6e3032636bc766919a9cdf0e9c01787df03260ccc73747df8fbe370a61ec4ed0eae139a604c09524351f7e01783330fae21341d3802f020e48747e284a30fae4d9c8cc83f5079a1f7c1679301007a128c057809518121e546294c0998a6128c04389d3181230f405d841d1ee1466e9da8d7e8fbf128c0839199032624542d3816d0fae466c3ef82b1045e0dfa3efcebf058a1bfc3ef530180f606dc75f93792601466e3eb84a3020e46641e68193122a169c0b6921d007a02bc9b2801d06fe0a64158919b0f7a4c0630c9300a8270b3c9e4c1b718c54eb6094830aa6cf00bc1d38fc50326128c3eb8283080a318c9b383d8a74f179c0b1880729c94d9e08380a50326101450a94fca43701740625199832610140a895292a553f160178193021251242ec8e8b0afe397c2518fc509464a1c0174fc582224a5c1d3890f06664a54a7a92ff034a527261fc331017309f4206402f805e02e47e28c3f0662065c90d8581108637ac1d784a323d609f462d9413188930fe61f827d18d530fe61f85d3032e4d9c8d08da7233202f40658f38a70711dc23a9414a6cf0cc42518c551b0e36e420e8fcb233309dc6654c55887610e402680430ca2082261fd199032e4d9c90d88430b02128c1d791eb050609f461f9003083a31529b3d1990506371a8ccc3312331496e03b8f068b4324ac2d051eba8ea10e28cccdeb1b8e212c8cc4deb832e0ebc421840c8f3305b41ca85df101e37ac20083ef0f3247aa7e2c3311f8937ae0b683950bbe48b41538deaa0ef11540164fc59f8a09f46314fc596b6496ca90925b1f8a0f6c17e8d0325da33041e5907d07ee41da92dd25b185a4d9a7e2d36707b60bf490a95211f894d9e1ed82fd1a6e0a4c9768cc11c3e02ec97352ed84ee3302973d4c3114d3f167e28cc0a57b05a4150525b805e370a8cac1b7059d461ea3982c6a183025406250b58c36187440a502f8bb214bc8dd93b126c10fe656e807f04110be62ec83a70226339a05cc02f0172065c8ec81130bb215e417c83f9032e128c18c85e90a2647cc6e981850cb650dc2dd8fe7043e387499643fd82260de62bc91f325aa374a17cc4a306f2044c0cb946107ea0ff4425857924363ae42f485d90a2647cc6e981850cb60be4a1b93610b7216ec0b4816b23424cb43d4918686f3044c1bc84a30af2065c90d85d918d60eac052818502d215e42ec943725d93f9e23b89bf08790de6089819728c2212c2bc921b1d720c642f485d90a26128c8f98dd30cb60be41d38405030a50dc9b085b90b7605ac99691a108da0de205cc113017137ae407837f06f639441f8883291e3028c112445188a20aba256c4ad0b1e12c205cc33101711c168a182a3a74e4dca05cc5d9005e128ca6b80b91b85060e343911481731ee4673402f805e060c9c18deb0662065c15183950f2a1e2c05c86e30e0a11249d68fe68fbf0dac1214705832e0a8c3ca80b90e6e205c2519515242a4eb43ca8cbb04ee519a151c1970f2a1e2c05c86e301de0cc438283a7020240bc13e81b7080a0b1c121828704160a8c0ff80711fce2d543ef83b90f2a23c469a8163100e0d82478c11b232a23c2817c79518b51c1619881970f1602e439b881709461f5c3889363075609f40528705080937ae0c18795270636ba49ad4590cae16f4409870a843f11d495e4183805e4e0ca0b819701721b8c10f90170946172c05c87370dc60cc410f83a7032e03bc40b83db0e2209f4202925b068a48542ab823f03064eb42b492471bd6252c2cd8935095d060e81790b521820e1c0c181b0a4b71cdc25188170e2202949b187d70e0b040408781b7058e06aca3882f503fe0804326870b0c4618b49e486b2862f15a4923421f81721cdc077881709461f5c007951d0c560e9c080810f05660b0c10f81970fae205c1d384a30e6e5474371870504fa4d9418b83768e0b174c0cb87d7102e0e9c0b684a30e6e54741988405242a4b9c052824303520dcc382820126ce496c0eb47058c5617a432787bd0c4a145c38285bd23421282973c16d0dc6128c9b2837f10024b9a9d6cb5520bb0c4c67e421f832e1b8c10f83170dc6065c10f83b91cda1b8c2e9905d08b246848008fa51fd242949d6505d8dc62cdc82e92e79bd6316a82ec6e30b96166c4038d3525ce346210fc331080a09f410f905d1869505e0178179005e02e43718737094653bca0b87d7102e1cdc42654178662205c1d3840d282e449aa77d383005e02e43718737102e128ca775509817609dc06b54598cae1b1c3855383822600ba7f4c03b0c964efc2144f618c461c2a4bbc6c9044923ae78394591fad02e6198811307b602e40cb8f610756546c47589772a463fa24bbc97707b602e40cb8f610756546c47584492a6125de7b0811311d603bc080810f07b602e40cb83ab2a364e0c36b80a50fae09f40db84052a12090c163861b0c4618bc316897705ea00b40ff820100fe1acaa8dc84b25eb0a042064f619ec2319a224c3cd242a0a442244f6191d60f6c05c85d3032e212c9f78609074e10343b3876d1ec2) (ReplayFast.packedGroup 6 0x1e5444d47eb9ab60a443f5489b8a1a15dc48f47eb8b02171c08d8577094635946b585010f2a48c4077952f112e226c43a86911106271428f87eb08361a0c4e484852966355aa97c577028601c4357831f090a274c162491f8a421f94221891e9343253ca9591450f1626842bb8ed70fca26e4a90c0cd2753339498eced3193526862c08eb91ad6172c6b291450f16046c2bb85e7193602ec4d087e51372270c06680eb0312050c2cc807112a2110c9d449a195163aac20d87bf0a7a30846ab848f099e26848b24c218226044428985812546456c09689a70e52025461052d38dae12b2749c80f02da0a44711494f809614e4251929f1d260c34189894f01de464e672914d85220b140db8c38929f046c2bb8d451ab6171c9fc894f10ea4802749c04b09464a7c08d914d1ab635142e385770ba610748c9878b25de1b5c03b84b11d26050a8c9c5770a3e253c43a921ea29b128c94f8d6b1ab635143ca85cb0aee10748c9851f0a7a252c493914ca53f044c49e502d82da174c2f4919d1c2524f62e98579286e0de229cc39b0097012c29c8315127914e602583150236527c13c811b00960c5429c902d24ca455e7e28cc4a05b012c18a811b287e3f14606c077193d292e27a844d0b023034a5a404b809634423ffc6570c9a1202290c5770fca26ec4e1869101d6147c94f8142854715dc4ad88990fd2050c34180712969012e29c82a306264cac1da830d02c6046c2bb85d3149640b42c08ce50096180c27a85208097058c02585219aae02f40c488a712825482025cd5b0b8e2a34545858102c6128c22684f5187206dc29087ff059e20d414a86f90e0e30cc02584808fff30e40db881710520f5464d83c921ee433c81c86e127fd148627a844d0b0216dc405880d1046455c61982cf01621204077818908361ffc290502d8aee356c6a285c7083a1a1c03b8877263a30e4077878b232912a636b8833076e30e2151c1630a72046c2bb85d3076a4cac525952f1ab6171c151848f017a52c40c4853d11462294453893112b622644a087e90fca5114a0e851d0e7212a2151cd5b0b8e058c40b85770946355c27a8c392a6240b476b8ce505461fa2816c1b7063e40b485493ff0f2e192c969553189ea11342c0811b0aee1a0ca5a848100e202140a191d3112a1edc32b80cd106a06242db86faaa5f046c6ad8d4524d710749354a4b949654ae9328d649497058c08d84a31aca20fc8f58d5b1a8a292c20e90030bfa4432525d265107e35143018a4b09f2355aa90cecd1935480e18a811b2a4114e690185392a530c54a91c11b1f8a332a901d2030a7154863e283c318ea53e648283e8a9df01dc05e844526ae091a97ec3c519154ba63718304a4070c54a63893c9d2721d449c493d82363f1464545399ad614e46888d5b274e228c7498e1e8a6f179c29b45398fae14e48a28eab0f761ea41898c39061a10542bc85130ba62a2c67292e925fa24f44278d65135213d46ab87310196326c05e871d1f0524f60db86af04fe24f49018200a5d31eec25193608a6f123c05e94b1031214dc49688a28a7345143c584a30a721b5c3718c391d5645143dd85790a26174c3eb8d6526c224f497e4e938792326a49ec5010762174c2f481b704fe1abc1218773290605cc8ba46fb8162455a182c5cb023615dc05e86fb0a7a0c143f2859f25d226e237dc0bd091e172ca5884cf0b3e3a4c49e4539a9de172c08d8577060a206c29c89cb13a2344406686fb01d6058c0c4848d091e050c0588d5700ee455c6a254ef900e3442a39c70325dd46768ce815a80b301640af81612333219444780f49ee31f1418887e49cdf2c6418888c3164d25264a48b5a98eb0c544ad889911ca254c8a18e0b048e0b8c173877b01c651ca630c3bf1cdd25264a48c61102e4c0418a811b005e46647b8834529f203bca228895113221d406688e3120a271494983e502be0e3447b88db18ea1f141718e3f228531d67e28c74929331842ef9301062a046c2bb802f29de05b428883b9033625240668a11031d53be980802f1ee3342c18a811b07aa505ca4f82711ee23302a39c28f23823922a0ac113260531869808315023600bca398c6103364764a0a94d718ea32d4a72c7951e21535e18a94c382363f12a0acfc5197d340616786551d7d20763ca881c98c34c04a399199062a046c01787d7079e5054630819b1ffa215c13f9417062a046ca63888d1a0205044525473a6020c5401787d7033651c64289459863e3faaa0bcfc51909318663094c7185d50561c18365076230ba709c37f1c260df29b3c19b23b14c0e3dd91b8a60300bc6b0519b8786225444c80cd11c624140c782e7049e0fa28ccc3c5078631d27e2c27321753dc60cd82731f913d861e28cc08f6b1ed438388349d9b0304a5f4e898182064499a94be9cfb25044a54e6f87863352685cd0b078a0efc6424d0b9a160f24649416b862a531a017c4a3005e064c0b585d32482041c1d3891526063c3a6d6c5b109d935f630c8f608fbf18c431684191d1107fe30f86270d6507360ff81cd041116be31384170c5a106473e416b805e064c25187df0bbe489448a93170946041c19985af1082064c91283af243a4e2c3eb81291c860fd40b545af875e064c20685df02a206149eb803d0b5e16ec996823d106505ae0c98151007a021c03d816b0c42))) (q (ReplayFast.packedGroup 6 0x1c48b04df7a4ca2cea34ad15b060a148402585d321e61a54901830d06222cb440783a302da11642518b552a5a2d7458f85c70d0e144414883b906fe2c3c58094c9017606dc3c5914f232615040c74695a1e615cc8ad8521009620fc34a84f9165a47bc3c58df68d2b20fc2e98ec90d2a49626fbc45916aa171c6fb525988b2128c592841d076a47ac88650f3a2b60c14290804b068a43cc92c830d24d549ce2b985c7083a147c3ee8464a4d72d545ae83b5160206dc8a78a4ca4b32d7413c8687251543ce18283bf068a11648ad85210096128c41f83b523d649641ea90f2a4b31164a965237891e2552901cb5d298a2c3a3ffc44d09ea160452584810cb61ffc41a51938ad248da8c8c3b510654616341878b0fc1456e99585208d2b0e8c40788730d29453e20e85c70ad2228c4528691290a52b49fc502d963a048c7e28b0c947f160427a86028a4314840258b62936b52bc0c746fb8a3e252c348892713764aca34ac39b205914860258695229e0c1402586fb136a172c5a58b5d091e02f413c86e30a4212ba4dac6fb136a16042e987d709ea213c301494fa3221f9237dc305136a012c28086fb169602f4580827f01962c3c1398f588df726d434a83050b96012c25186fb165a0e6c4a78a3f061a0c442c08b1f05221abc4e48a4b13a6196c1634a3f8b9616045aa856922b60fa448189050d22256c28f8a3f0a65456e1398b0e98430e141df8f2f24b20f9244dc6d309410fae13c83ea8d2b1a542e5830500963aac20d8b4b017a459449c8887161e09cc06b4695936a13d44d487d70d2a213a37dc163077e3cbc4e580cd0df6138234ac3050096226c4da85811d720c1402589eb165a1a5458f812306223f1458746958226174c0b691450f52160498185130bd230842af87d30d2a455e8bc85bc8df7123437d818c947f106c34189c8936b0c1402589b5147e2cea889c0b703e528fe51f914f166e172c6fb50bb84e60c4409190ba9bef2d545a5952d0b3239f428f4a3f9bee453c51f8b5c9bef13e46fb4e97852237e26fbc4a3160254b413f938f161e09cc8484c0d965a0e7c580453b817a123c2e585e702c60efc403818d0a6e228c29d892c947f09e437186870e8e266c4e2c89d12623a5a4dac4a3253d253e1e28b0e9137532c58747eb88363aaa2ccc48f276d0c160258b34854715e48f9404b8546012c3f583050b320d1418a811b1f8a09e4901926518fa203c1d1831502da144414883b906fe0fa418f890528ce256c44c8285044e461244bc3e924c2382a416c581089a13d424146a1aa0a21fa34ac49d291a18d22ccc7eb060a4994151831508fb046c8ab44518b323c42182c7eb0546012c23e85d30b021f5c39b884f0c0613d418a811b1f8a114434a811b062a3f1427a8ccb0dc60c146594451868a09e418a811b1f8a480c2c085e91d72451408993030f161ea42288d0925d233d223ec2a3062a046c02587eb1f8a226c34a847c8b330c5408d8fc50aee179c3e283c318ea480ca5488a505ce0b8c89d818f00ae1dec2cc815f017a03441478247035a237c44a866b0896254234ac82d199511f602582a30fd6226c18a811b1f8a15dc34a80ef1c16225c348847d19751a56151804b0fd63c4444d831502363f142518c7d02da0e6c2c0829125ae1a8416681a5008e29046628c110a02029411781bf129e45ec8e9869509011a862c085e90fae549460880a50152290451f8cc5005a253c280937d222612043df86a1137a145c3de49a19a121e5467e494f882e26d244dc315023616047e285e91d72451408993030f161ea47888c7d08a3044c1cd811102da28fc60880a505224b5c4d3802d08a21f4c31a821922f51fae15183150236128c3f58fc5253e327c9358cba8fd70a8c18a811b1f8a012c3f5880f0746174c44d8933862a247e08d8fc51821226e6628873907e506a3f5c2a3062a046c2518fc5253e332c18a811b1f8a1fac416c79519751fae2e585770fd6225c3488c9f246a32ea3f5cc0d048d14e6498889d2699148606b888712710a8e4a7853900961fac151882d06260c3439b816d023615dc2e984a31ab633941488521101e14441bf83b91936532405d82770f16063c45188a70d22220c926847c8a431cdc2c087d7109e35ac30186e309ea1482416c2a306260c3429c891f009512a67c18f790c023d2a151c9c50fd6253c29c804b0ba6356c4d084a90f164bbc36b82a30a43355c05e8c9b04ee21ca151c5d31ab62684254878b25de1b5c2e38581023615dc251844d09ea1ffc52586831d263b5c1518df724e62294499936e8953174c6ad89a1101e171c2c0816d023615dc251882d01de06142908d57091e02f444d8601106612a474984af1dae4e84499489b8236179c44d8ed7063e032c7af4521901e16040b685d3089a13d429086030f7e3b5c148831f22b60dfca3686cf10ba292a4d0c7370b021f5c4278d6b0c061e544d05113823615dc3f289c301d6050c038937d0092120a4e2c7eb0e6e253c2c085d30fae4c2c8a2884f0f16180c4d0c4f51ad64ba46ab491d8796326a3f5c94f0a72012c3f5952b062633941868313123e356c2e38581023615dc2f384a31aca35ac28087950d5e4534077882b00e2247424287db001e444a48fc11323251fae4a7853900962684a958d5b0b8e046c2f387eb1dae16046b28d6b0a02) (q (ReplayFast.packedGroup 6 0x1b8c633408f811e161409889b9021a0164679924119b90436086808f0b0a4b3427f82b6821b26e40478585026217b4086856900b24904679919519ae4a742e78107199a181434384f119a2111405e886f022e4c6419b88cf25f133ce3ca85c91e5e30844e589d1061a03344a6888d251a0c5a086c9b9011e161492082b70b9e18142788d1502c60e14461810d19e633e268ac2b7011e16142e7860509e24a744dc92411cfa3454693859719a539f615b810d811e16142e78605021a297625f8dd2856f023c2c292cd011e49042f682b702c60efc1c288c314ba00bc6754a5d8b0a17340868dd323c6196c7f3815302a2045c73e42b7937217b478885ed1372023c2c285cd021a3a2c6e991e30cb63f9c0a882b7250e10cc0178a5d29e946568ad8cce9e23456c68d44e1900e3cbc270888d06ba06341f3835b103e1e3435d811f011a09248ca828c99e7334c93a8cf29e17242c1f349b995f2023a02cc7950b9215a428685e70f8a0c441e181231ee247c49f489b9081e00e406688e312a244ec0c7944b00b12cde44580f4963b038c14491e101e9138e19084e295f3174c48a49ed842e0dfa4f4c0ad15f1108614882c5036e0a12047cb1d253a3c2c27f831923e6023c18a94c71a6a1e547888cdd063e3f92047cb3713da27a45aa8b3b165a17243ca8163077e3cbc4e589d1019a13844a6888d031a023c18b851f023e04842109198a3e72c742e78f0b09fe0c648f9831527f2046c18a8fc5197547ce0568b009e172c742e7929d07b61f5c998884f0c1213c478593b7062a531c68c91f31a554ede5ae8b4b1d862cb2785cb37284e0c547f5831f28c23c2c3ca93b7203d3c2e67e8f0b1af151866d994e51a09509e5a580bd01963d3a58bcb1711862c92a09c64b22514fe691893c981de4fc265bc11b062a3f1465b4ec3817a09e40b183bf070a3b0a93ac279017a0efc7614b1d87b61f5c58e8b47062a531c69293c9109e49d46c6923101de4fd62e993f1873605b40c25275863213e42809274a79351847f58d8d0f2a407c2e993b782da4d229d0c7d716ba2d5437187952032547480f537da25a1282454c8a903154dbe2b79446a69f172418b534d885a397a998c31928c213fc42752759ae247cc6c4486f8f2a1724222857324ea14cc186815502b203bc038831710de11a293ac5c90ae626ec4e08691124e0c5c93a80ef00e2054a981c54f0b790d9618a836491870c44461530184ea0f9a974c279017a3b0a36cc2730db14a3608b928ca5af13c430252b3a69e259a945c7c502460b8c47391bd09164a2a94fcf711372270c06691bd251744ec935c5930be5303e65380ad181d49664b088b6a44715bc9fa5203878a0f0c63d4597817a15cc3e283c30246165c0c751f3823653ba8edc535266146568ed8212963b17b48ad4a7f8236062252bc3c51995251e1e29222926f0c4418a8b1c8d2b0efc921421b8ade0c449ef402f8436251c8da821b0d2a251c251915b005e4a1c2c28109032a128c72f85d30c0a47cc32d8fe702a6049c0a8878b083610549aa8111122a4d248b68a5714fe2a1440386e3126d251e8ad8947005e356a4dac445136939f61868366928f00bc8ad8695043649040ca85d3122a30142c28605128e128c3eb884f020e46524a3c83f1ad61e5428084f91a8a355c20e85991cfa251a8adc695043649040ca85d3122a00bc1e981070b0a181460284a30fae456c4279195a62e48828adc4f9107e456c8b0c33706c5456e67a8cdd0a763422685c41d128d1bee2e3841d0d0e1bea619c337232928462e981951229251e2b485c70a3d23964728535293d23961df928a8d2b4c0410d802f094623946198d0b1afe34dc34a83d31a060c4409188c3293e370c13891b522c2107419b8c5521711a56472821b094604a434a832122b51a564728d7f186634dc0178d0b2602086c6d786950b8e10744a3878b020e0c841da9412928f058c2b9851f128e0334508818ca2b704246fb50f3876a4652619d30124d6086c92c8c33061a041c1cd829127920b12619c8e51afe4c0410d84a318664a1c6d74c338ae6171c20e851f0d2226ec3f2854121e52396980821b005e480c6858c3327e2456c69b8d0302c6048c9b9810706ce22941c188e518c60b8c0db833729d945c608b9170986730cc10d528ba93e15044a75203a602480c935cd030622048c87952598f1648e6083839b2471480e10d812902da2b14561810728060c848b88c63010601f48c9c0a5005945fe3e992aca2c346d46d749b5817a123c4da515b8622340a8a7c2791b7943ce7e28cc09d9b08bc9b24ec98b12021c19b81b726fe3afc1679379284d37de2ec857f24a226fc0ab4c33820e21ca21cc65708711bee2b986fa964309041be4949a2da4892467c07102a121ce0948087065645c23ffc3d31ff91a562b98dc322fe36ba290c109060b04a41908156843700bc4a4915b060a148402586951bee21cc901830d0622086a137c78b0dae4bba10dc5d3094627bc4f58b2d16ba2cec58f83b502da203c13c851105220ee41bf8b0f0416532405d87a704362d2c766871d128a233c137421b901e1ffc27a9161186607ec03f821b018a3d62439c5d300961484182915b0d2a37dc9328b21076a203c4398af29bef37dc1df834516ba2cec13c84a329b22c3c45380bb1282220c76680d91696) (ReplayFast.packedGroup 6 0x2d8a1b3c0591b8601641ed87d706ce214468483c307ae3ff21b3c56f00b20f6c3eb836710a211741a283bf09630f547fe445da7ba361c6a092951b72170491c83170f1645a46cd4451a34603621fdc0bd19610d9e02c83db0fae21444378b6282834b9c0c640f7877e15bc047d1c91c3d01661fd80f7028204c4047836708ba0164228802f062e362a22ec02f062e33b2228c08f028203dc1fd91d906cf0d9c188802f19da02b460f436782620d9c22885c90f2a01646108cd488a333dc4618d2c86cf31842288163070a1a541b389052452256c3c591da88a3456c68e80ad185d0fee07b8141011e2b145618321020e00bc50a81511b26020403d930481ef050407b82b7051e337452a8a53020e47640b6831719fa500c6788ee5184e33a405480a50b124a5c016428f856e15bca23896f1216259c4ad896311c603343e28311051d0c5e2ee8914851f0f0c091928b253e44ec17387e907d2063c3c6815f00ae19ac127828f2382072215bc8c3096103de0a0808f07b61f5c16884b1056e0a444288fdf026203dc0838f8a81ef14b407188df10d603dc07a80391da10ade16884b102820c8494a85c50ade29bc5388d35020e482450a879502a21624040807b1a3200b48b480a71a490a2613980d8828305040478289056e0c5c58c805923b22d3218bc11b062a476401783170f8a0fec0779231288a466c65a43fb805e47649f885dd29ca362a18bd1d919ee33b491885dd27910ade1448141062e2c7c02c82b6862f15bca2389671132258c47180cd0512050404783db0fae0c5493880ef062e21447f5839b23b24fc44d0901f05520f5c92443178ade046c44c8315028649c42f387c50786208437242898282023c18b82891cdd0c5e18b83fb09622c421fdc56f288e258c066821b00b244ec1c18b1702ba17648eb43178ade046ca238967062a531c7e28c6d02361f141e18c748283023c1ed87d702820c54a384289862a531c08d808f282d05060a0828905a2023c3eb83fb0ade1714a23896512de1a4448584b108ba146c18b80ef142a2c0c1e2827308a20fa41f385dd061a0e0c57880a504fe53f41ef44b18ade511c4b7890b12ca22744b188ef019a17140b183bf070a138222ecb250bb2044c581845192de242c4b180cd078a09cc1f38383030a0574a6e43fb964e532c583428985a2023c1a2829105123f7c5ad856f0b8a511c4b28691056e3b4418b803916390a2604783db0fae21420a0c08f07b61f5c2f388570282128c1fd845108ba0c5408d8577298e3fac25885c90f2a48c4144901e8963023c3eb83db10ae12c418a94c70aee046c2f3860f288e258c4b380cd11c62264a22824701de177430b87c507861b96a25928e8c2f334ca1e91ad1999183e3eb83db10ae31843ff44b1862a531c1ed8cd707861ffa22ec45d070a230c7f983b115dd11463eb83db011e215c43783fb02821f5c1ed808f10ae11442b7944712c625bc06688ef121611740b183bf070a201c1ae818d07ce3fcc12483b115d911760568af088a32c9c1c28ff307622bea1fdc14109461f5c1ed808f10ae179c1a284b108a215a42e48795203e0fec18a811b24623fac144c0f301e20aa415d8fdf1f52083445688b523be21c4144828f0f8a2dbc30791f108ba109a1fdc08f028212c41fd8451868a185c8ec80ad183a314ca2b84508c2f47644f444b182821f5c1ed808f10ae233c43783fb96b617749f880ef16c90ade8ec8b5482831f5c1ed808f10ae050428d85690f2a407ca8e901907f60adc2588a65062a531c68e929f199d12c63ca85691c661b8c8ad94471da24a7ca738cd6856f0adc3ca85691c661b8c8ad94471da2539c4378b2887f71f5c1ed808f10ae050428d8795203e547480c85690bce0d141fd84b10c2e0c5408d92311fd603cc07882bb05523ea47ef9525041a191480188ad116a477c43882890fce109a30bc059162512c61fd87d707b6023c42b81410a361e5480f951d203215a4371915b253e2c6c18a811b1f8a31da1fdc3450fae0f6c047885705a20a447ef83fb10de2d1a1fdc1a30fae0f6c04788570282146c3ca901f2a3a40642e4915b0dc61b7437293a1159a0c5491892230a5a1f0c3e086168283023c0a089b909622d0c53283150aee531c6678d1b1a3a044c3e2929f07f61e2c8dd8d1294cb2c4c4618b2289631f5c1ed808f10ae172c25886e320321c449b18a65062a046c2bb915b288e06dc4b392a51f522264019820d288a22cc44780f901ba038c1508fde94cb2c5c0178113076215bc7f9902f070a1e2c94f8b108963179c59f802f022615bca238f8b12c6259c066889909620c5408d94c70286335c53287c507864a3a4dcc1410fae0f6c047885713720ade5a1886f16462d040b183bf070a171415b4b43968605ac68f49b982821f5c1ed808f10ae26e459f86e320321c441d88ff3070a34d259fcd2f02d62d3a4dcc1410fae0f6c047885713721b8c80c802f022615bca23902f12ca1e2c4e249b990de12c659483851fe60ec457e41418fae0f6c0478857119e12c41cd91d928122cfc6c58ceb062a046ca2383c3188e259c4c8814107d112c63eb83db011e215c2e589b90dc64064388802f0ade511c4b2900d126206dc2858fa908b23fa425849b9a3b232dc5a7414184e20502467d1d916aa21be18a9458856f25ac9808b04821b)))) (q (q (ReplayFast.packedGroup 6 0x12fc977884d21be44641c5864111ee23f44d7898f0f3e185437642f992c60334684826b9da6332a116c011074e1f5c2f68c2d109a05e4a74401183261bdc135856f0022511c4b1896512ce0334498889d12b62494116833106be347c17c81130f16450c6758ce919e20ab41b1c41b06c50d7e95b8cf1274e3372116c56f0022511c4b187d70bda205c426826b032634bc1168cf30f16259444e893112c6033440b8edb10121c4437183631dba539c61a422d8ade511c4b18d2f0e490046135819307b644d44b3895b045a0cc41af801104fa00021afc2f90f161ee48a18d08802344d44b18967045a256c13583a703260f6c68e83310896450c66883b9080e44d44b180cd1a3e17044b286910ade147c207886701e203cc4b3892512b633ac8a1850d0236226447785e719e2337452884231cde058c414818916de02dc05981f310ca00444798de106be1a14208892b0f821f6c4bc81430db6034483d435f94a20d7c613820b0fb306dc121444ba26a258c0668d1f0a1a112c1ed83311111112e89a8969133e259c44c8963019a046c2b785e724e204f418987dd0fb201dc66e895102c6062406887450e8e19b435b844a91131e2c737422da26a258c1358d23045a1ee4679472587b61c92116d13512c6033408d89671a5e26542e083a7063a34a44b286910ade147c207886701e203cc286892512b633ac4b78887101228a4704822d2a12322a3dfc0bb01ad08b6342831d03260f6c2b785e702c62cfc0c48b6f148228f405b80b3045a222449587bf112233dc0004e6f81de432a704c31d03260f6c3f085330f7e538400088910176290467b4d298f1633cc18e83a703260f6c0bc90ca901332a459f8d2486bf1f843e187c1071e25e4146880906bd348e06684359a523502135c1930dee15bc21a944712ce2264492895b12c603341358d232286337459f8c7c9a4717743ca8d1f022650f4691426b8ade10d4a238967124a256c4b180cd0fae17b440b884d074e0c74697840704e238241358ceb1cde39f44ca943d1a323a1e59f8c9e9cfb15bca23896f110e259434885c5102e17743eb851b248e036c09c90cd1d3a431431584b502e63e242de4e6f8ade511c4b2869112c603342e280ef0226491c4ca4e09874e0c742b7944712c634bc20380cd0f161e544ca811323ca0b3c2a5854d03b20c2a697c3b91a5d10d621a81930def15bc9ad85f6886b15bc37b913512c6259c4ad8925228633ac21a8d1d19d24c2c6664cd1819a387c66e44358ade1bdc89a8967124a256c6758cd1086a362e3dc8ccc9a5f0334696c11b2a0110d621a8ccc99a333446c34d29967e332a693c7b908691bde2ee878b0dee44d44b18967019a249444c8ccd0226149c691d4f11a324dcc6744d1f99fa4dcc69a4d1d819a34740b18d409a3b046c0c480bb19951bde3c585dd199a044c2938435226a259c492889929e2361a21ac5dd022614bc21a91e50a9a152c18e83a7059206ac37b830b07ee346e263882e8def10542ee86f703a24a2237bc41503a21bda4caccbb167e34d2037c55b00dd1c9676d800088b717142b7850d248e3b444a880390c7a19a422d868b084e24444be444b819a179c4a88189017602f405b87250896265268ac0bd26e1344e0568c2499f317740b6851302260bac2974a158202285267bc179014a02a450a802c99e70c7417c4ceb80ee482a66bc0bb0e3a4dc266ad4e1027933465a18ccd83260f6c65bc0ad000132d605d8eba9963044ca784c778f2a1f8259fc163167d13be24c84ef273531860c780bb18d9314e03b80d8988f177c380849909e64544a47817d136251d49444c2f914e03344a0896328ba133a610c5eb291e2d3a60fcca9183b547c4b14c1b875e177c40788330e0626c46264c0b981602ec5878163075e306c9b9929307720c9463e4c0b82c615bc6059397168d302e2b7811b1816062260dc56f181703344b185f3227e170c5948d8c96df170c2f98963019a24ec5a645d58baa455a217c4f30932523c2f5844d264e2d3c37e842f22a12d3e31a917924252d3624780bd26ed2d0e0bc943c967f02ec60d4b29876a1ee4089902f105d2c9e3438e089647154c0939210963b0c8408381508e831a0c3a04a298356069416282c701de28a258dc65723a52c660b68e52846708cc6724b1795f63faa589c07108d127a61e189e8962319140d74b07839e01ba581c96b07cd2bee7eb83e31fe52be68d492710b265342578c96111812b3629492d523c529be1df92fc94cb4e9448446f7852a1bdc41a416f81fe05ba4f4c3c518f926e609183c3031d24de1a882e291bf073c9d748cf835606a41bb48c382261ee48178e8690df11948c6921890d701c407781508fff111423347e78cae19548e7478d928a22ac0c446e5878e183a34ac5c50ade0bf437185f30a72259230bc0691815183e2e291fc8b2f0a441e692488a5b1714a69445d8ad24f4a1b3c7950df50d8e2e5934a82df05bca01405980b20f6c22e834506ce34241e98363066e14b21b3c36700b24904296d52916c511761b3805908ba0c44296893715f2336a085c08102160542296c45d062a0d9c02c924116c513861e18123247d11761b3845d09c22be42c285ed00b2336c2e9802f0c0a348c27d84f11a2e165c69444e18bda0164017902d00b2046c7e28c0e88bb0d9c02c92412a46) (q (ReplayFast.packedGroup 6 0xe48a8864102c62234a4b818d0242047c55580b3233128a61df864093d702b462d49798cbe21cc21f415b820e0ed450a85dd02da203c7338e53015a029c0558e13005a056c2a28978886b10dc1c582fd10ca15bc4f58963019a1f5c2cb8435056e19024f5d447227e36e24d0c8731b0e0adc68c45978642041c2cb923907360a4482a460d90e634622cbc16d24720e6c148862b014e02b430644378716219417e8597236a15bc4f585f724521e2c72f841b12ce52146e382b71a760c8450a8e5f086e1054084857f07360a44053949d034a26824f5d34d0ade361c6c0944704f225bc44381090afe04a419082ed02ad165e43291b50ade17dc51e8967124a0bf4432934d2452397c20a838b13d610dc2b78173014e12fc5148a510bd6165c50a87a9102a18bc83b932694a334ac15b8da6947b05b44b3892510ca04249a68e5f082a0e2c4f585dd0ade05f40568a2918a210440d581a506420b12514ce5f083604242bf8129088a119c19082e093d702b462249b18f1650124d7c5450a322686016897980f60c12495c16d02fa02b459048fd967e326a47ac1ab29c5235603e802c912312fc24348898f8a048c4b18967019a238c4ad9373031e0b9c3f4838d00ae19ac71d88f690cb00443edc5ed03351eee08d8e0a8f3306dc162474f8b82147a2eac51d19f50e2e008856f0bda0e2c2cd83110786086c94f928b07061e2c143819b020e17522cdc0ad184d0e2e2cd838b002217b40cd91b50d2b356c89f8963019a4c722cdc01119c90e2e2f680110336041c2b7838b0b361d3c68483110786086c94f928b07061a523a7cce31a1e1c968e493728b370e2c2f680110336041c2b7839b015a166c612831107864a7c94586958f160a1c2eac3370591166e0088d6a8b2f177428982eb1cbd0e2e05682fd051e309a17ec011015a30e2170c07102ad08b647a874e83131abc24040118bda064c1ed80110e6e0bf42b78189045a0ebc4208b4713de27ac4d88c47101e2d2c59682e1161d08b60c485ed03260f6c008873705fa2d1c0c485ed03260f6c008873705fa15bc2f385dd13de27ac5b1944712c6259c066893b12b60e2c9f98b1f02464b0c0b6822d16aa10445a580bd266e265c59d844309fa149c216857b230a1202208c5130bd61264279948f0ba908b62b7944712ce256c4b2869112c61e54116438b8312064c5b184110715151e2f5925488b702f449d80cd0b3e166c9bb4411879a0e540c989eb13de0c74208438b8ade4d6ca23422d88b61f820c4c5ed03260f6c008873705fa0624420822d183621046058d24845b062400883af10821c046c5882e8313046c2f6819307b6004439b82fd0ade151c0c48cf11b36515c1898821288e35c41168d8c8313151c1d380110ade17742cb944712c625944b380cd0d22249434a8189071602b4a1e8c2728ae3b4c64f418987b20a0c198840703121bde6458ed319b90e2e2b7944712ce256c37b88210716450a37bc16d0ade511c4b7888712ce22644ad89650d22177408d8a5314aa33f44d08ed1269e106c37b81391e2e33d4379c5eb093213cca4791510dfa1bcc5a746f78ade0d7c0a1853319d201c434184fd09091a562e2856f01de044c296924720b9165e2a3856f05f217da2a3c3a70bda064c1ed80110e6e0bf42b7831d0a8e366c5538aa90b8a511c4b18965019a1a44404816d0b2e0a441e68ddb06f60c0c0e881bb0b6e204c5a782c7058a1eec07792471b19151e18e83a70fae151c25c83cd0d0b0a441bb81a902da0dec40884110c3e00a475c91810f7a37e22a3c5dd074e00442b78547288e258c4b380cd1a5e249419281890c8302b461a41898236058c59f8189016202f4659849922ba13cc61e8c9f09d2110c03b874b08ce106c8a845478ade17dc794843488230a440dd88d4845b536c4b34011832600445ae85ed03260f6c00882fd045a365c6829457062636041308db3227e258c0668ed3198908b6008822d0ade511c4b2869112c603343eb85ed102e21342e283a7198a2cfc69d94df29d108b6008822d1b8d0d7e03b91e8845b17b40c983db00220bf46cb8c2d1a76349c6d985c129a900460c9856f0fae17b4008822d06be205c2e29447109a258c4b280cd0d2210441d394e901de044c9238b5486bf1f5c0088193045a0d7c2b785f712c60334208d2bb163d0d7e1d385ed079a30b4148831d109a0c0ca74840703b203bc08982c7249e2d4a116c3a703260f6c2b787d70bda08b41af8547102e511c426896712b61044089844b22861a54678444b8fae17b440b884d0f1640bc8dd850b089510462b7944712ce256c4b2889d0b8a0f6c208914319e21b8c40d80010b220ee476d4547845a151c89a896712de256c44391430c2b542463e454786be08b408d801102da0e9c2b7878b226a258c4b2896712d203344988899133e0be42ef880f0f3247bc97783f70dae0df4a3e82cf01de49c409e83130fba1d1c13b80d10312164c2ce84af18e10d7e11683a70ade1f5c2f685dd06be205ca23884d12ce256c4928ccd022650f42a3914319d633a22a3c78b0a5e131c25f844ba1be206488c44118ade511c40b87950717258c06689a11da632ea1afc22d00220e9c1ed8ccd071615bc3eb85ed0bee0d7c4b3895b2286344a1c5c80f0f7220dc2a38cf886bf044c2ee851b09460d143c5852f098e) (ReplayFast.packedGroup 6 0x29be48e8a6d8bea29464498962923b2474672499799fa265c6bc4a3d8bba12fc2944a2987462da24cbc1230be302f42b685f1088a258c617893b132d26c614e8caa93431ab43fe499581062d824bcced312af3ca42fa48fd907a372a466c6990ff9222e8fc813c866b203ca1241bb866a06ea3edd1bd288d122e2b8830f27bd0cd62f683db0335070644a8899019a259c0e04325983a44fa136c5c50b8236d2105d1bd091607068988593252506ee0dd85dd010617b40cd8c2d1876341c5b08873257106ee192888b0bda066c1e6839502da0a441bd8813063a020c3ed81c116c227bc0dd41c192de221c4b2869112c624ec46680cd0bda066c1ca83cd05220ddc105831d0606070404188fd04da17b40cd83cd1c8a12e418e829124ae0e540b6837b0b661f3c2b0812d102606ec0148acf018a0cd42d78aac84db02ec6e2827719ae3aec1368da51b0a1c5c27748fd8ae223f44ab41bb85220c0c0e888cf037644dc1634957872a0f34148831d060617b442694e9080e03bc08981d9197226c4163488b81061f6c4b1888b11fb14ac65b43358ae2046c29589631276033466b80bd266e327c19a86b100e2387400048c9998a3b4c6824335823625bc4438967113233540a14325864a0cd2342c65b09950c962f6819b072a0f34342884706491a161ca83cd063a12e4342433581060cd43edc7db0a5644fc2fb85f50ae217145a9442f885e10446bb43358bda066c1ca816d0bba020c4b1888b108e0cd429588c9093213cc47f891911fa05e447a491990261c9c23248ff804600a420b80c509cd23f6a478c21226e1a7c3fb48c98bda066c06588c891ab03347698cb29193211c49d80cd1192048c7698cb3017a4cdc7be84fd193d232646483b90f7e0a0400048c9819a224c63988051629224e49d80cd017a063c0c6853f2591222e4398d069113046c0c74873819a21967698cc88fc315c4a2347db8bee17d42b885c516bd1efe4238335080d11962f5849909e64c0c96844359e1217da137cfc5195104863438b12810709bc04182b7076a048421a8865020e21cc19091b50ade1efc2e185f312c625bc066890b0fb629bc3f08163111a063429f8e87083a11923f0c56f0b8634648b4878b059e06dc61a47db8ade170c2f98963019a26523dfcd8d227e258c066880888cb44fc4b3892512ca1a442b7874f08ce1194068918a8dbf0efc692443584de020c15b8817024200442b787db020e46d444485c30be6258c3f080cd086a33744468337010e45c221ad4cd0ade205c8da88890b8617cc3f08cfd12ce24944b2869107a633a420e938f19ba058c19b948724e642e2137c08300220adc0908865020e203c0b683b50f7e177c1da8435101e041c3e1816d06a6205c2b787d70bda222c2e185f30fc209bc36f885510661b5c2c4856f0b8617cc4b28931095e12342de8553066e021c0ab46df866e021c35786de84df15bc2e185f312ca24c467e8ce9083a45a413784ac9117205c444cd8d227e33c43f0c56f02460c441e1821b1f8a222221ac5df02261ee481792ee8107020c00881211aa2170c2b785f3086a258a3e1c04925e51f0620e92a681070adc4328107101e05b41da81210022020c3dfc2910642384c1628719808e3b32041c2b710ca041c8da816f02da0ed44078e5300220d4c73385df024215bc76b8d511ab644fc4b289670d22256c70983d71ca202641bd883505521e2ca928d0b0fc2351434186df0106235236fc589285a055a1b1c0cd12621c6215bc011056e17b45ec4361863e082215bc121002217b40cd8361056e0d8c2b78ccb0dbe366c3bec5c30be6258c0668b3f1a811b7e190839b05220b140db8c6a8c1b170c9788b3e86c70d8c85d8d0886c7480c2b78ca718f6170c188821b111217ca15bc36106c618341908129056e34944d088731dca37dc69a460d8ade511c4b78887056e0a3c2258c6c86c70d8430683628c830f1413980bb1ead18362b7944712de221c1cd832105220b1420f844b84e61efa20fc1b718210d8e1b082b7051e1f5c2f6885119e20f5c63e8363078a09cc847827f184d0d862b78361083e258a21bc2870ef9107e066841f086b033447e8d10883f4ea4190839b22990d8e2b7944712ca2274498828f0b8a1f5c20f8d0507361b8c13c8363164e309c7648ce886c7397c2258362883f0a3c66e438b86220f0c1f44361a88e17cc2e18d4e85fb145447f42c982360c54a4f4121886a10dc43282fd071600443eb85ed0442056c32088550642041c1da85dd094615bc2f389eb0a1a170489f8963019a23bc53781210f1620bc41882c90dae2004143841f02c62cfca4b818d12360d8405986c1092e2324109441f9a76183413c8b26824344fc4b3895b12ca1a444b180cd0b8204c42b785230e9e103c01c841f02c622340c685410242047c05987e101ea18f4445889303e624645658687084d107e2b7913f12ca1a442e085230e9e00e42078969133e259c4ad8963019a34ec53682790c1a1a1c593841f0fc21d142a087c30f821adc36f818f12ae05840af80b710d1190621a870100220e2c43282fd0442056c1908107076a10dc2ee856f145228f43c580ad059e02ac4bc91510c82058ca4b8c50947b15bc1c582fd086a2194008822102b610dc38089eb227e25943488a2912c603342e081310bba148c3a7840f0836))) (q (ReplayFast.packedGroup 6 0xd1c1a78fba842b1af410a4dcb9bae44a2134c2691fa63ebc7a542699b96095c1348faa9b973ce41288f369b6f191489488ad237e1af44ba4d9f8e76379a3bdc77f0f0a0b32146c77b0519367632480372251232e46088cb1b17072400382129aef43e47fd8601221135ce1878b129a5f0c3c9fd4d298b02180a693c575243d348e42593ee9a3f20fc9f74d1da452397c32d81090bb215fc0ca81511fce0c6268ac10903265122689c0e301e9343e78e846321b133ee227848699f300a400d80ae99ef196c9b04cd78b0e160c2854cd5893a13b2668c73d0e7e4492666c243106a454c4068224996f264c657d46501ad244631e8e49084e244445d4ca7915e44a2639c09d044931b629a853f08d104de2ba853f026e11a2623c3af187705b47114c2f8ade17da3f2c577062a1f92612c193064e492a60ec5831837174c3014c0b8d921b141be4bd989ca13a422a80c496d3015c12781c89687177c40783a310652ce61d98e9e8bcb17942e19390885f4bc4769430794de258c2178306964f258c5554b238ba6065c3034b2188c6109a107c08d041d2c561b5873296270eec9214ad9868a0f6256ac15903c61012565c163077e0632232cacb08ca064ca44913f1a8a4d346ad4ab382521f3c5594acb92c603345658b3f08ca064c64d4acb814e11940c98d10956b0edc41a4ab3865e4f02298c531015a3142529c58b0fe9265e69583bf1aad14c62328193132e294c89f8ab30a620efc2958d5a9567294c89f8997014e14ac69a4aab831e063429a926a94a711940c98963019a224c5298b3f077e326a529c0a708ca064c4b18a53112529be49d80cd1a29294e97e8d10860f17d42fb858f060d27ae2e285f4932f119405380831a7e265c0418da4932f020c0c9899713d6294a52bc89314a7258c29849eb9126265e1df8d6892ab04c4232492b8042009c062439782da4bfa04fc5b9013d0cd61cb833492331594a02474f8aca1d3a478c567215d23562c4929690571b4c47845958b2a50c23d6c573273d1e3618992168e03159c97c46fd8bbe4cca379c5df265d098618982608d0b15ac415459b8b963a8a2cbc56d017a165a293c7ad0a4d13462be84d088cb17b40cd83db08ca32da2a3c0b32225134641e87ad240d1196295808309a211944b1913f1b6d1346041846512c652245a191351671119604180a70377033469f815b967e3322055c0bd017632ba053c0a70376064c0ad80ab014e203c0dd819307ae24aa135c499101e394c13542e18cfa06ca135c70109e6246437988350cb63082055c0a70376064c2cd826b0d2a13441d1880f1d02162c0b685dd0d0a02ac89f82e10a62367a170c3c319f902ae1d1880f12de242c4438b1308ca368c556827907d20c340b68e530bba05bc1a981070156036c59182e088cb0f0c67a426b8b36029c0dd8193010609ac0adc35302b509ae1d1880f02da17742f6826b0dfa151c232854f10aa4b4426188328dfb1bf44b1913f291214c46b9934d1b3914c605e8a6d0bee164c2c78531031a4cd44aa46fd912636922cdc0a7101e06ec0c9816d0bba020c6b4859b0d0b151c2a7868525a11a7e04e82fa8d0b0e8c40785dd0f5e130c41a459b89a20e8c4078e810b36258c89f8d5a860f14d4183459b9aae24ec0668d6519ae326a268c10922ed10be2c985f4860f02f43c684d084d70f0c1e28c78814f06ec041842f014e09ac34a8d0884d714ac1358db8814f020c183842f0376064c2cd85c50bea25bc2c5839b02de041c19d88f5015a029c055888718ce28cc13c802d01b6049c170459b8d2a17142fa952112c510be0568c6888233c2c4b743078376064c041859b060e2b6456d8dc9082210bc6d34597888a30ba217cdc90b1635ac46a832f14a510460b685dd093213cc48c86f318421a7c32d927c860f06ec0c98083085e0c1c37e816d0bba2b5c56a8da50822165a183c1290b8a0c1c2e28d6914da0f1466443078f9e0cbc1488307077229b2217c1bb032605b42ee80830d0a10bc2958997015a248a4cbd13f13d5248e4b180cd10e7309c7698c10885f2b5c56a8d071b4a1044217887312c51a162e284cd0d0a248c29580cb132d1a166b48d07078629b2217d13f288e2ad45598d9d0ada10ba2cdc1bb032605b42ee85ed10a2162c2cd88d502521f3c19793c115b635ac52986851b4d294e0948a531b72170452b8a6c94a7397c084934d0836055c6c380710ada1114959948891ab14ac6dc8d0904d744fc4b180cd04d51bf619787cf02524f042c5816d0bba02b4628849909e6246447f8c210d3e1bf43fd865b22a1166e0dd81930bda214434a859a8d0b17ac24c84f31232523c5a7869f0dfa1a143fd4695820e197e2c58129065e055c3e7839b05220b142d1c1dd0611166e0dd81930bda214446a85b7102614ac2cd85a30cbe048c1e189eb227e258c066818f015a02c41cd816f020e0cec47a80a70156429461e841720ed197e0b685dd14aa294c67a84f3291e30841cd8107067644dc37e82cf0cbe45422d1c69519c9166e0dd81930bda214429589230b3602b41e1812318b6168c89f49238b8a29ba46ac1bb032617b4428852b07ae2aac0658acb132e33d46cf88d51245265e1eb85c5132e44fc589c96313d2224a4cbccfd132e02f41e184fd1ed12946528913e959717145378d56955705b42ee892b08c9) (q (ReplayFast.packedGroup 6 0x21d62e9860890070eaca8d44cf888a107424787ff24f2133a379c11d062651148fc945e8a870ccc8f9438b823a150a0ccc199032e2ddc0cc925518d630e40ca838b10060f0c09185ed10ea2bf49328af30de62bd40178aff1d9e13e44da8af68de720fc932920509fe15e4379487590ea30e2401c1950bda286c50c8d0515de499441f8c1700ee200c7048c22900700bca1f8c191452304a1c5cc391006309c61c83110f8a0f0c091827921760e2ca4f890518ea2c02401c803184d22f69308d269007200c43ac30f123d200e4ec89d715fe20ec401830d088d200e0918fc515d9150e03b8575061e06b68528142833331ac92a81ad184e2ddc2c29283033230e445e922318d2319c3e2831104f248648c7838a835b31ac92a8b012446116445e85d10aea01dc4018b7516ce047443681ad0f8a21d4909883f1a3e38dc719854316d9200e93392570ba2347c0658802a4af488c45e9256a4cf22f4911883f24af31a46138b0127ce319a92acc6b24aa17b46089257187206640cb8b0116ee488c616802f186a31340b183c91d0e06446335257a4aa2ddc90fcc11243e535c580521f8bda00bc62683db182239bc0ca8c0509fe13c4139921f18a149567058c68938301dc34392191382270c49380eb239949462de84b52659346e3d38d1aa49f180484349a18f9e0cb44d052478f9e1ab419687fc88bf04743e2895308be21b2921c0b122450c9e193939c964716144258b2295ab2b548af49a18b0621144d04cc3874e330a911d223188948fe1398c10a44748fc2c092230ba64f8c8d0860518a230e413c8737243f3044a5c8285243e3f4a91fd35518cd48f63cb878f2541488e6228b77253a31342f68849005e31a2224c31d0722112290fc71d18cd48062ba9200a40702f4222811b26ae349a0c8c11b0176480c0c852178aea01dc9a9521396e62dd43438b6aa423069c0d28200a41711fc2855207812a2f62593c5db27b1165e05e859711262c9a349c7cd0d261ff2901d1a31d7510be2e1842e964300d459051fd804600ac097942ea3e7041c1d388f4a353058c8d451f1a3f234ba2a1c4450a850b2e7c488150f0e0b2a10fc4bf043d47a63289360a3cb04e40188078854710ec96a82a3159a142c28185490eb613b2175c66b0d1652ac8d241f380920bac99641a18342023402881f28e47257439151e38ede215a8ddc95f0d150f4601c83d09c7f11dc8cd808881c7038c71f51ad8ca24676024843d2376474a012c761004944b602193b89367407c4a4d0130fba3faa472c4590111230e388870f0bbe203489648a181c626ca137cc4d23c646b469280a9233a2f4c1378d9b15522a9c1648b47020e2524450830d00f60542450d1ad1a4a46745e982c9168e041c8f18aa901522a9c1378d9b129223546b892250b76230c6c6856902c60efc1db85df11ca22843c58687106a1c0c6cb51ada3c62f4c1378d9b245e46b28f1cbd3235a020c0ca8d9287431c0c1d051e1a47a434a8e7c077062a1a1c1f48905124a22648e6cc6d1a4d0ade40b82b684df205c1378d93056e2f4a137c26f168e205c0ca91cc84df0c541378bd2a39b01645e951c1876231328d6cb47062a09be08d826e8f1b04743c6519d84e632a28cdd251087539be0ca8e6ea333160427a85ef273546562c387cf065a313a8c6d3bd0361462e03a9374a30b00f4044517790820eb4a0d517582c60e144545171821215fc0ab43438b160d0a269c44509a50d0e1a18158a2d709cc1f34d1b90160a52594c5df0f72044c29783b51a362ca28aed261027541ee358907aa2b74c54077813b027a1f7409b428d823e0a328a8c459083a4e3c7ff514d8ae61e549d95123995e17d2889d0b92346112a866c11723b60c340aa50cb883a1ffa85cc3c529b942be03b80da888f1ebc1da882f239a37dc22387f68d9b044c8dc44a18d9a1282852c89929f1423629a944699af335c273508b8b0e4a8a844d2af02b141ee2c38488a0ef136c39843038356069c1814b218c7a2c826c5c66f0d7e09746c5505d847a08dc81f4975a39646fc8d2861112e941567ba8ee908c63dba816c083005d3f9e326870a9f7743ac833825d20a138ee09280ff1c753ee694285f29f5f07642024f8b8f5e390e19c93ba9987064c7214381835606a41c045398b8e1b8c22e87950a7226ea515c273198527c6515805913e1358e0178d629e6f041c9d14f2ba112423439c908a9e23049c4db4f0ba2ea13542504edd8ede0a1276dc16d06e64672721c1290666482490e854b1c85311e623922c9daf041c90e81ef05893b469e39122884f4efc21346f1888a02f437846e78b160d0c627428d86361b9c146400980660024764c44122513a8e12887229d3f173c96b4e9d842e00b2623c83d101e2d0c8f782b3188d1f6e3ed89d09d0f212c9f24b398e0620e459c4e81832a01626b9c83b0ba2499a4d5c7cf135529962e2857114ca35ca614c1931c8a02a40528c289cfb0d0c1f640a7814e0c5a737c585259939160838e3b86763caa15bc2b700b1388e41c92669c17160c41d91b28cef20c43fb87f90cee4a22419c12700fa45aa09fc11d062604fa1d0c80f074220ca704c5830fe926fea5e859a8b9b17344df83789bef1ec432687f68bcb516c2f2896290b321644ba4de1a76214bc8f184c70af64d826edcdd71fda0d1c1ac8fb89baf) (ReplayFast.packedGroup 6 0x14747cd42fd9ba60af474741d7862a0c444ed41878f8a04744a840c1954a29144f08821153d00ae50b802b151a2b5c4248186805700ac5388ad7030e17a40608e27155a18b4014861f0046075c39b80c716ce02f456d82fd15521c2c3718f771f0218047a442fd93de006c01185cf05fa13ec54e808900ee3b9c3008eea85fb105420c862d0c3e132c056870c83af268456740c181822952067ce6715b5030652080230c4e075c01480cf07860f6c556862d01820bf41e782251ea63d5412e87351ed50bf655680c107860f6c011862703ae00a40678187155a18b439a83d71ed63d4c73a825104ba0bf45678f571eaa09fc8c04187958a2dd456b8aad158e165c56d8a170b8a2aa452085e514ae0f2c52a8c59153a15b42f8818716dd179654683c514ad165e56380230052031c2f6802b155a105420b85970a06161c355848700e2308c2f28a0313ed28764b7888701a5179641c841529221794501c8391c0e399a2f2ca63227e258c4b78a6f110e1c5c06c82710bca28722cbc415292239642cb80bd1ede37fc7338a6114c6107452c4597902e105450189f70b2e280420e8ebd1ccd2b1e2f68507004600a40638aad0c5a189c3958c231cee3de2551c587090d1f7e03b90ca8f7f09cc1e091888a630a043df43af9e5227aa111c02b14e1048e1a98e668057048c0158ad683131e54557402b80560d1428a8aa303120ebc2f485d3032e212c74387df02ee30fc67c418984462a8c2988a170056210401783af0036008c0c481971d0e0224547925b13c117963818770875f2b14111caa3142e00ac5568ac71082177c041856f02c638cc1119177015a20042f28aa884470ebc7f98163068a18b401482231f820d24a4b4ac7942e14c45568adb26de258c56389ee95472ab45518a170a6227bc6178963158f03341a04aa3958a048c4f986310c3e2b1c3de8aa315732ae43ca8ada83ff27cc318861f0f7a065c2e993e303fe0cc44d94ac78056210c01581970246174c9f181ff20262b3c3438a9c954700ac0cb8aad0c5a189c3958e77203514c62988a1700562ab431680290c4e008c063872b017a064c73b8f4a93cb02f47a6453180562c8c5628a170e6e105472f816300562ab42b78b6f0a620ee41e389e48a632ab44498963227e14c454f4a9794aa2b144f788211571282e017826e805700ac5468aad142e2b3c05e8163077e09e40a049f184f20fa207bc31107d100ae0158e6913de2a344f88a0b01ee285a505c02b03122b12504c02f154100ae54e802b141127c60918ad68de30c3c693402b80562b3c0918ad7142e2a34015812303fe2ab454e85730de22ab40148023018e27bc3438195017a3d1a4efc27905911bc68cf88a71106046c0b183bf00ee02f4378943f26a6036439e8ac680572a3460b802b13bd255e222895680572ab42228123003600ac0148023152e20fc4f88a0b18962db41c28aa512ae4a6a505caa315a614ec5054c4b942e17b40178059032a27824f8c5d3068a14542f487df015a05cc4f84b6d86ca285a54bc5d30bd20d1400d8515004630140448a9716da4f940b987de952f2a5c60289ee952f048c5568a97062a312c627d2031405312e222841500ee255c793841d1d56281254bc4451546255c50549df982e2a340918a970bda28040178a8f16da13fc54c8e6f02d6277a60bca9d1413282460b8c4b1559291e20a8a91148d312e2b6945b12c624ec7528c23817e290260bca8d02462dd41378aa296eb02b45194ab18ede1d945ba4a918226312a504ca0914472a840568a229413048c55f802f141129262bd8eb893e715e475c4189882a105c2c085010311255e0b1811b2961102e2c3833f189d08862b2916882472ab41108123081514267f68dd71fb5102e4f78ac50a562ae489f8963019a285c1a0c1632789048e09183a702461424205810703260d041a2802b0c620b44150815103ea0b12205c12303260d041a2802b0c62142416882a10b16255c2af87fb074e3b5c1ec840a92af048c0c98e448247048c546450982462a341108345155a18b40148627004627944f98e270f9e255c06382250e6a2a442848a489523021c3588e7094933b146ff8e6b1cea098c65649f387722ab400d802b0052008c5248a5713e527966618a5492af211c9c44597882a006c015802900462814a48929a8a6f046c29b42218246212454641238442048c60b89ef07122b6a110c123142e305c5568221070a058c1df853b13c2382497489e48443048c50b8aad180a3b0c4228ace82472b1450b85970246058c1df85ed082a2b6ca4882211845048e50b89570246088452a49578b8a255c4464597982e27ba298caad0052008c05e85970a62031c89f8f45152213f45584c179a3e305a704c583108a481268fca1702360efc0b194c722ea183c1878ac514aa268463bc279159d31d69f09012982f285c8cf80cd12c614ac60b8ac5227e2ae2611cac5157250ac52a4c17877e2ab41ed83450052008c2c18adb1076031c8d980bd07a63db25bac4150832177426542fd8bd2174c0b682fc96db13fc73042218442389a5b3c5e91ccd2bf62d985ad0ac12bde35b86450dd246c4a4d4af597e602f46d14af38b5239e2577cd570e3a326a576c3bf1a7528a608d921694371bfc7484a198f9e21524ecc63b08c60f424ebc3a5187d26d62b3868718ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfcc0a58e0905d1052e1f983d507e6066c4f1814b065e2acc0948a6307e6066c0658499297617ac28a42e9815a0a120dcc3f307ae003406581b902da0c0430082e909b21d6426f85b7240d137e006816d09b21d641cd818101960fcc26f8e1309ca09fc92944d9801a0fcc427880f14f90ba6a5d8195267600343aa83f3108a278c142832d09b20bfc17444d982da298c53e436f8c32186c3964301801a0fcc0cd830110a2162c1978a60860352ec1f981b902da203c1d18a4485d306dc1024181801a0fcc2e985df10a60fcc0c085a90b4e169400680cb0ede1d645ec809d1445052e1f983d680d3468c47d400d87e60f5c860814b019617ac50484d7001a17e41f9875507aa13e4142816d0b7a15442a985fd00ce0174034823705d208120bdc5132a1500360bd83f3001905ee1f98a090296066c09483d502da032c26b85eb02f616f42a28a5883730fcc1ea414b87e6052c0f681d90372152c2a6830906de0f520dcc3f307aa052c0f681a50eaa282491d80cb09b24d0c52383f322f206e414284f9033604a41804a47804600a4062430194b2066a0a5c0cb141213643aa814b149e291c10282ff06022bf2527ca0907e6152c2a685fd03360cac53183d482972824a5d83f30196017454b814f01960fcca5d8a0900ba2a5c0a5812903ee293a54bc19b09ea022253ec3f3050a52ec1cc8a4494f715942174a6f8ace48d2536d22b13d505ee148817a948f0bbc1788afc946f046c03b8451031d22e62c480871171145604a817902e605fc28a85bc94130fcc1ea83d71412291c0cd85d30c06152c2a68291146d298e1b78a36948f0fcc1eb83d50522291a26fc5eb0a9e137c2de4a4787e60f5c5048a4714c304a452cc107149d29561378d98949f30240ab4a478252152c51bc3091443025417d417b82da04a42d3818102f60dfc04e873505f63a640ab4069873e02b40b694bb012a549c062837f00d22bf2504c3f31b991d5606583f314121db43aa8a21297628dc2db85b907aa0e6c522d5271c2528de504876d0eaa481c0654a239c260f52510c499240d28261f98285076205e41f981f907aa10841eb4a038cde00224fbc8af13cb00cc10649e38f9e0f5a1b8c37306e126063e8898087f702ec1fd49e180ee3c9a4edc011135f13e42e992f6935b1e5468545958052008c0628594922306dc8ff48ff9cfe0042474cc77150209dc51b48dfa7fa44a244dc09509b65282401c6390cca235c992868a8f831d6ca0f45db806a2442135c5db04d50d7e2ba835e8b7f09dc2df431780760c5a09fc577027d1cd604e921a8c8f065c40145cd8af217322d7d30b29fd08862e18220884f192c21343d18c8e0f42265c419099510d6096843480b3205c02c45958b5e004204fc5b1013d028e051889a8827104c2ca472b8ae633aa210c3cd08411c3608e95168bf709f46ec45f1860623a22f2c173262d0d2e1cc834a845b0e6c11645698ad21f0228ac515135d09ae731826a8b9f15c48fd43f98ae253ea009c01307f116fe05f94c08a5b15c457c44ffa70631521cec39d1d25132e47f8010889315c4938443580fe237a213c03b08550f9e43e8883019a25a4555439584f222a41f3853508690cd60b185c5070a2c0a18bc64b084d09ee3229128844709240468dfa83ff1914a4d41d784f626b40e3418997762ecc3ca8bb88247062456040cf836e4de2060d11522321ce488d40118022048a015cf770c023e02008c0cf0446285c0158aad0052008c0eb81ff0182031c56285dd0ade0044a0880ef062e4b1c19a91d913c50cd69b7896711321774008941101de15bc96387d70c62187c97083950a5a04fc1868a47242a0f342048ab110990c5e2b787d713ce02f49ac8f451e9e2a6427e884c8183088c50b802b062e00448ec80cf0c6200ac3eb861f0f7a285c18b8011155a00a401180c713ca285c0ff80230052031c067863100561f5c30f87bd062e00442b78223155a105422480c128b6259c44c8335156e279c52780bd229214747a14335805607fc06781d7142e0c5c11186310fae187c3de801108922a5a18bc1d7142e282401541ff83fe088c0eb80cf142e00ac55687d70c3e34540c98395003600a448a8107066616fc0578ebf045e51041dc8a6d141107fe1118193062d075e1118a11142e00ac2f6802f142e00ac3eb82230c62189c067861f13e61ef40cb85d308921f542f491fd0b02158ca0880ef155a075c4f09359151d075e3eb86310c4e187c4f987bd032e174c22487d50bd247f420a84190c5a3a1c056870d099617ec0ff4123819e285c01587d7155a18c4014861f0046048c0eb8a8914fa27cc3de8a7b0f2a00bc0638a77017a3e1442784ff1ef5075e0918a170056075c0178a2283af048c0678a17005600bc7408a17044600ac3eb80cf13e617a455686310c4e28cc19a87d503ae47f42c085cf015a313c54745cf815a278219ac6310fae187c3de8291066a27bc08d8fc514810cd61868df8824700ac3eb80cf0bda285c55680290046020c06380bd10a23d3a067c223142e00ac55680290046033c09185cf066a29f47338083018e381219ac841066a1794510902d1c72399a2f2c8410e062d0a091c3db0246088a067c62d0c4e1cac0678223155a399c73b8e2e8b9f2d9c11140cf8b9e205c1118ac50bd2033a2e7ca17010600aa2cbd127221e) (q (ReplayFast.packedGroup 6 0x65c7f94dbb9dce36ec7f98e47210a36f47abc7111d5e3acc052817f02e6471485a864d0b7a438c39e90eb1d22437a6ddcee721d23fcc72390851b863d4c6dd8dbd0e7e437c86190e29eab20ac8f64dbb9b76364a7a9cbe90dc62f2a6ddc6e3005e36ea723c2711c8d31266248c6a9e9b066c7f94f4396822b9462ec02f16ad312662e86e318913b9e1ea8ee686cf0d9c5fb46d18da2205276bc0770aea249444c8ed69e1700f456e4e478526100a1fbcb3f18210fc61f883f68ad315a447844019c8e10221f8c40107e254421fbcfe1216e0fdc8564eeb87260f342024e1981763862773c29321a53b866dd82771979100620090d29d4745e47514edd908e491a76bd31324011f4627b87d1241d3b161408847080d3a9605f8ea49d370a0474d436797f22fcc5e98367178d3b0e7b08bee9d831a0c93d4df9836e09fc1014af1a35e3b62527d0eb149e3d9a3f4c7c506221fa2337c2911bf1097635f80530cde09740e48af10e411976188865c88e311c43594ebd84f209cc662494f8f8a0c444a743998732286c13f81b7042e090a4a0c941114d3a8e9f5837c866b0efc19a48038e72200a74cc66f1d453a462d88e90944733ac76043b38f62288a0c0c3b303012ad631c8ab4930700cc0ed45ab8caa260a10fc049043d027e2d5809e88bf15dc22f4e978ae6456a461c0a5118530ee1cd8c3a9d27146c8a845fb866217ea223c339088d3a462d28f0a8bcb05b42f241878aee061a743c279239d2e1e13c8b86998749bc5bb4bdb965a0efc5754bc999960ef46a047d18ab61f44994494192823a925c4cb7f017e2f224c6cb89017e2f6a146c28d06b50e064c686ea840f0e0410386a319850ea620b841907513a061df88a89cff04b40e783089cfb2e7c1e08b8c9ba30f4c6e890d29cf320e47c54e779a76322c38e8d2a9ceb1f3c19187fa8fcf144c3f391c4899f159c2674e59883a43623e9c31f1d2d178672c82c68433086410b8635005a1f4c2f041818f6e06026fcc3991bf1383e1e08e0e9ce30f048b54e6b84fe24424e4c6ab0b0e2722734c32d2775399e3c593b486171f3c094830a9cc7147484c4789901e1f2c14c87889bdf0ecc6f74e61a0b6180482c4df9836e37e472cd26d058938be96c87469c1f0eec64549ed825a269c0b889ec978710745e14a2b84f228aa703c6190d4647fa702d0d307c242da470c27f11c137fe92e8fd6916322c4a234b8784e62e1a09bc13724012d4605f949494c309d43718a6091c31bfc3518776838709cc2bb8315078204743e2838b07d22d444a78901120a238c4ad889905ce49ec69781c30c76038c8dd88e089a71c7405f84d28f330e643cc4de78f164b626edc53d26a1244635689109bb308f480c4159824e05626ebc3ad25e912e639f9004872316dc2dc837a86670e4419983cd09713736a5d933a93e327c47f64403880642141f990d288070fdc20149f19fe60fd47e3465d8ade27c2185c58b065e1fec0ab81eb0615104620885f4880310047f64403880641fa329d1c91da50db61b68f708a63194c32e87fa875313b400843a590c2231c10a42b5874a14c2152c3a9063a20f43d7925f1b99081e1038203056a0a926e6c31d107a1f3c3d787f7080e07941854db583263fca4f8c5f71e1227c2208c279082136a60b18ee09af7028c1b84d279b4e1c746654427a31a109a68fc1971d0d34562b88fb88b5316a41bf477f8efe1f52685c5490a961a0267cc80f06fd33ae20b841909ca004246cc29711b1330e34b863494df171c5374caf8e06543c8bb429385262fba3d0c41d09590afe15f87a0995b186498f4c7784fa1012627c16d06f9308e1e48c22944f289c89a4ad5995e44d225cc4b902522b521cbc2c513ea061400f8396989705b453ec80f04520df2284c5091bb629f41a48fb682ab162441980fd02a9308e05d8163031a3ca46174c17847a2d0a304c6050c12160c4274b6f8b8a4e542cd4b6d81c63924172433d867a518c0a84b6792c6264a50eca1d227d21ae899811b25d515a6435856896a309cc1e092628e1b226438680ef027d2c0e343874492d7058c1df896b07c92be62ef92ee959f0cfc65587f6958f162c19d929088cf15d44928899268a119a558c05d09b62ac255ac7391bcd2ac604e80c8955b327c1e28bc69557186470747a39af610746d447898f461e2214dc29b0f112aa62be856085df0bbc2b04a9f96a250242b2856b16ad2a5e335885894fb376c7ec4359a1a6429c1ac90668dcb058c37247158e2a206a531c56f0aca36d2530d4bd103d29665d483bd1711293e9c29050948b096c131904e94470ce4a4049838a2e144c4c14a09859e20a4680498390521ef245cc3691bf50bd617a92c48aab092c2aa475590e226344c1860b0d1517e639b95188bb719ac5b4455180862c6a28ac63f0cd61a2a277c753283d137e128825e89b3118c2ed4301897e5492174c759109d06e62a2950c830306fc163414b94aa3542006c00d01960fcc0a5818109de1d6417441818196052c3aa83f30302066c60494b48303032c0a5844d030200343aa94bb0bd60fcc0ca858911721dbc76e81b9010e121c18082af15fa474c58d865b1cfa2ad442b430193c621520dcc12907ad052e0dc800d01960fcc0a5830107aa2154428816d04d70e8c13543018196126400683f309e20ba43ac92068297) (ReplayFast.packedGroup 6 0x1cb20a2c6bd21be17b428585030e6e1d6c26690eb0cca1c7a00ad0d9081e437c3228f1d006617b40d888ad116a22dc43c895f0816142c22c8fe90842005405480451f2612dc87184d121d61f048d38f67028a419a268c7391bd912de0f281f920a242dc02991e48843436486f85ed1e3a19140d888b712be102c28584591fd222d443c88ad081e00cc86f952720ce44fc4b788870bda142c22c827101ae051602881a100f203c40a2440b8e6e1db43ad90e321d6118c6f643f183ba41421f7cdf31ece43ac1b5c74d283d0cfe6c584d085e71f040f18f6720a20a164ba88ad03610a0e0fa944e8467195c9b041c981a23d9a0a2cf9302f23fca004c145046607240044255812a3d9a0e4c255050607241428c3883930a0c12a81c8850709542e9816d067e3fcc0cb828307e2233c27c83ef0996180c4708549264e10846104283868a065c1f884f9050623841794283832e0a0a19fc255210a3fcc1b58e05063e0cfa1b5c34506d61bfc179c235036e419c84285d3244e40dc9b090d9280222b48df885b1ece0bcc065436b87b60a0e3ec836b07ae0c7c27f425584fe0a0c61c827f1fe6095466190d284ab09fc2e983451d5e3acc0068edb1ece419c12a90e90ece437a12ac08d1822085412d88c720a246bc0f281d903c6438c81b8f1d0c72526a004c14500120954142c197232d09560049085028a174c12a8a3f01963d9c5e48b87050a46547c58a2a850b174c51f80cb1ece0cfc5e44255801242144748233028a174c0b68eaf1d6636ec2058673096e233c14282550b061f3c19687f90ffa193c34d91790b7a0dec24e89b0896f36ec47485d302da3abc75986930b0630743e7832d0ff21ff4327869b096e3d9c49584d722ad12de327816d1d5e3acc25b85bd06e2204c8bc90670e5a069c5228a34896f05b475985b7093a127c7488b19096e43ac7f3825721d21cec64a469384aa2ef2339cebd210913fe0bc8798850b2dec13b8bb684ab352c13b8b32801308cc0a28e4708163fcc004825505091086148839080130b4400481790841102e19f83ee87e3032c5e48f6687df0f5c869891d17790cfe1ed83d721a60ca64f48e7c84ab08a489541ed88b2140a0e4d23f210900260fb81ed03f2078478e903721c6414431f866b0011016e339805b039109362ed9050828b08cc205898d210a05147a686fd049a255c27f8273039909365c28273176905164c6824d028a0f342038329178105164c6824d028a434c203833f0afa0f2c0e6cca3005e32f20a2c98d049a3fcc0c9908507720fbc1f881cd0d5a33047ab906701763d9c0658735289e0274104823102890736842857d16820c4c65e80bb1eae3d9c83381cd18bd09369ea8b85210a1a4c8698253049a09545274693970a42147ab906717322dc41dc836b1fe6064c1f783f115ca0c4c5f58911036e1e643568693021e161c56e498d85061bf47f9800d1ece2fbc05d8bef05063d3437e8ca3005e32f44abc9e327111b9e0068ff2881708cc20586e7210a453c6ae827719251b9e20586fd1fe600343738f668dfb434c7618d608dcf102c37e80bb1e9a328c0178cbd21be278c373850a8dfb102c37e8be9176a31748748b431ea62fb2205c6fd12ae42147b68ee1067e101c1e6840b1ece33047ab9067039b1cd411781cc88170cfc84280d121be3c74285847f036e102c3e691fe92af09f437eceaf1d661bf4624471d8f62474a268c1e320a109966d0871d198108ce11984d11dce3dac4d08ff31dce3dac132895707aa434c36f83c5005e33224abc9a10ba6489c6028b2f1b1e34344ab82f389f2437a132c5d3180a489c5de83d521a6437c27c80cb131a3d9c3e7916f14b20c5485b82f320a209945c6498d9342032c7b3916f1d5e3acc4c68315216e2e0405f8b7d00ee437c78e85fd137a46125c0c0cb1ece45bc5c08bbf04e601dc84281f71e392f265e480bb1bd12f265d880bf16f522f608e830f117a0f924abcd4d1a86255c6a94bc19b2600bc6e0457d99da00bc67f44ff9a9200bc6af44d184662f2426888490526434c1ec8c5906523fcc0c983f31dba1ab42be90e318aa436427f8ca31ada02ec6878dcd1ecd13fe6d7841d1afd13464248bcb0526434c1ec8c5906522f047f983f31dba437c2be84ff09a12f267238bef1fe63e146e044d19cb22f82119cbc91b6a13447a68d631ba23ddc70583d30466434a7bbcbbd1ba3382c6e84d639b6a13446b18f771f163e6c6e2811b04f234fc740c1631d013e6e5b08f8b805e29527bbcd691b1f00bc6a84d63977a2fdc6e88aeb062a0c7c85b4bc3979e2f0c5f14d4b9ac6352a599cc8d005e325a597cb2f005e2cca62ec279047a42125a0cc5d1681134672384d096172c140178b0a8f472f4c5f3841d178d13465e48ff31eee0a4c869840307b2363c26887cf25da102c8f587a321b13dde7bb8ff29f0b40b46c94f778526100c7b68ee19b1e00bc7704d8f9b1e09dc6514f6d97d209dc5c24f57848a09241258a4e9b6b30146da8ee698931c4462490e89d9318fc7644dbb8a0a437a1b3c36717cd2f266dd8ff31eee42145e490e91eda3d5c5764f7b805e37127bbcbc92a2a43a25e4cbc91eda2bb65f98aed1ac92f261ea90d31eee3dec5e48bba9ef71b8c5e94f778dbe1b8c5e48d6a8dbf1b7c6a84f6d87aa434a7b5c3d51c06434a6ddcdbb1c8f))) (q (ReplayFast.packedGroup 6 0x1c8748047012707ec78e4047a06e19148758047002a4142023c007293622b48e5825f0516099c7b386e721a500560f28007a1be022c0498007002a002487490e30946037c31c90850e7e128c0ee90510cd6011c833822f0481037e87490e3210a43ac0ee905104a2199435b873f156a261c4ae87208127001c0fa8014808f1af412293db1195001e86f90e9210a40dc32280150012128c7568eb1007a12fc86c803b000e438c39f827b062e109c45688b3116e11648e5888f131e257c55a860b0dde1bac87586890b921af435c86bb20ce207455889cb13a23d9c48d894d0bb64d3c82880e101ea01840988088800f40dc01d90e9210a19147568eb10d0607ac828827b062e109c45688b70ace472c8df898f1b3e43ac0499067048a37ec02d81fd000e011c85b409380e23ab4758809915623d9c127805716d2016c0e2867108d224844a882dd05b6434c58a90a6802b0054048d0df0117130c004402586e2087200ad0df21d2005478e90850012128c25f90d90c860094871873f1a1e1d545904025a10a43a401290eb0ea619d42608eaf1d6603447f98f6709b605cc8be40478d7a190c45688b5116e472c8df8871131e07146fd897308561bb416c82d70122024c2e488070b41009625f90d90c86128c6cf89871316472c48984df164241440ef90e2802b002400a84c321bd005686f80090946421487490370c8a3c74019827b116e263c6cf90eb115a46fc00a80251ece088c1209066804b421498d889b20ce41441228c10802b02b4004c009002a0094023808b03de40da045d0df008e08f4012803d015e02547b3952720ce17b47578eb30ece04d4119951521c651d486c81e3007641443358ec92349011e0128047047e07d487181dd20a21964842803d0bda3abc7598ecd015e419c04a88c3048a3d9c39b85db1182258486f81f521c61964a4c81c921b243ac31e914b05d613340f64047804a437c81b9085007a1b5c2f6824d26ca02bc833808b012a011c7b390eb04921d349b5850b0e2251d422c80de849b17b436b823520ce011c875874d283e142c7b3845908ee092404680dfa1b250047f48317115a170489f91bf12ca084c49886c1095d011e02390e30c7e037c22c84771be643644be88af2801037e125804721c61cf4281912d099a43648a592592801011e3af920a804b3abc75980df004a011c32c90df046708f43b388c3015d009686f903701be08f42f687670a0e2aac8db8024828b51e4a2d40259e3a54542ef802521c608f40a2865528ea43b441890d90b6e53cc04a80af008a3e4c6ce93bd13b10516a8a85df047a3abc75981450e1d009611e8eaf1d6600940a2d1c302e63fca06fc14501bd07263a6936a828b011c11f90851e3a02bc04a81c881bf437c78e9085206e17b406f90e3028a11644c1863f116e257c06883ee828b40dc31f90850a161d34875823321b2343c6f9897d115e06c206fd037210a087c86c864b0bda1d7c28584590dae526c7f48317115a170489f91bf12ca03444988f67095e0dac24990eb0aaa394483340158012005406f81ef206e43a42f690df007a549c83386450d7a04d4871814508b211dc86c82f3036243ac45b895f09a1051609a90e30a161d6c8758665007a549c83381e304fe4144057885904a904d63b6920a81bf005400480df0bda437c842803d21d2526486c86431d9a419c09a845908fe102c8718f670e7e0bac1f84135807a3b34833908521d2142c28182831ece07d411190e3118e218c0ee824c81bf43a48429037002a00240a290df08b219147568eb108ee11fc86c90e3007606c47f4873f116622dc2b2913f111e263c4af896312ce1a2c347895b0c22199c33486e912a22d9422e813501be03d20a2d0df21d2421481b803d0bda142c28184cd028a09747b382fb26ca4c44833919b1cbe092486c8c071802107460142fb8bda142c28190e9007a421481b84cd028a1dc439384d504ba39b417d90d923362b741988f4c85f73d9c8719085206e06c445691cb0bb641440f3816d1d5e3acc7f9817902fe0d2c2de41458e6e51fc3a990d921d606c435b88ad12ba3a640f59050802b00540a290e903e2438c11b80472a4e02bc83380950d7a3d9c0ec8a9720a1051600a80090bda051486f90851e3a0bec22c81c9081743a48718639210a1cfc0238095015e08bc83386bd0816414444d90eb0ee237cc332824b0a0e25ec266872288170914335868b12be232a17dd08508163c7212ed4510a15051687490df210a3c740e485ed1e3a011c04a84ef015e43ac1179067028a1cec12e414583be414200acf1d21d2002481b8645002a42140ff88b712be051422c80d11ece0bec871873f1be6145487590511136437a17dd0df01a23d9c04a85ed09de43ac0ff80d11ece22b48e584df05f641420a2cf1d001200542f690df028a4214205c50b0a06513c0e44145801240dc84290e903fe437c45691cb0bda47a486c81451fd2146c28587370ea643ac26f8af720a2205c35681e91fe605e49bc4145a06e43a486f91e921b207fc45b898f1166223c32280090bda142c39b875321d61adc375841d006601dc7f9817901f63e4a00ad0e9206e191478e85ed1d5e437c0ff8015115a22dc10f804912ba257c871952720ce051422c846d09a243ac3ad87c10a0e3d9c4ba90510cfa3fcc0bf8173130a) (q (ReplayFast.packedGroup 6 0x6dc1664755867206dc3d78def0dce1e141f6472386720b3a38fc25701a51c461ae81bf8c3606fc37f8e6c8e1f03bca11470d91b6218c5b646fd836e381c0bb46ef8f161bb607782ce8ce3259c4ad831312a61a0c33846eb808638fa373c35d230d1b461ae89f48d970d7467346c1821a51a231cc10d2151134631c84d08d7b04b458346b986ba30ca349c35d29391a3e1ae912a8d130d743bd467d821a3c3a166c35d05990b3e1ae82ce858f0d7416342c586ba0b12339c35d11e919c61ae93c2843306a410c46678b9629821cbd3f1072d17861ae870c819f0d7406745a186ba384a281c35d29e913fe19c8e6a89e30d742f044ef86ba2822260c4a31d25124e1ae87c288170d74680417782ee3afa1dac10d23c10ec6086946e87370434a35438384ee1d1a176c7450d060bb4104435d876a05da1adc46712cd05de0bb840a866b34f40418baa82ef0434260839b02ee0ec461a4177866a05dc1d88492866b05dc1c183b10a562ddc62d8223877e0cd40b188070b8a159489f942b07de258c4b28791019a23bc44e888d15960d741ad881f023e380411144d98cfa1dd2260c3b118c5124e5bb82b718d110ae2e288b087df17141f742958f4a0a521f7c7db28690f961dd831107c90fae28685c912590e9e0668ed319110cfe0178b48821b0cfc424810c873f4eac77687f682fb3bb421c8776821b0ed41d3817d07d60434602838307de2d8c5ae8279073e2c021f7c10d180a2cd21f5c10d067e307427c8c05166a2d8c5a58aeb0a7630321d3c17d021a0cfc60e838307620e6c1d38c3918ce2ddc2608c34874f30e427c8c6b18a22ddc29d8c3486971f3c678417d82fa470219fc3a7067e0d2c21543658aea01dc955434b8bda05f47c583b116ed05f60868c05074e168419f834b02fa043460e84f10e6e0ec41cd867086970d940be8383069609e41cd84d8869701dc2ba831506950d96086915507060ed41d8839b06ca0ec4086915516d50dc6901916714510d961b28c4102d630aa1b2cd8306ca345a0bec17d1c1213ba0bec17d07060ec41cd84ff1ac905f6086817d27c90d2e1f589c10d0e376c48242cb8b920fba086c10d02ef0e9c19f410d86e20ed41cd810d1cde0b2c33383b507360dc408682cb0022041c0bb410d8706124c1d38371076a0ec41cd884f069605f42e986090a5619cc33884f109ea1c4497d8503021a400420e8c448ce736cc69a8b5509822f9a281cb470a06365a338c38316ee30d40b183bf18a24ba463342cb874e17a424985d30b0a06544278e9f07623914083833b0aa615742af803d015e4cb404a91630d963e2416581f50ff5199e2828459032a199a0bbc3b1074e213c0ca8e6f0926391471d833b0aa6017c0bb85d30bd200f49289305034a18bc16546678762488a2e6c0bb1e710abe2f48dd30b9a11bc15745378b96058c29b461195d600bc5a3460ba342032a184c3091ad1124e1d38493067d155608d82750b960f14530859f11511456197929889ff2dcc63283651861124e1a5881707b6124c42783b109fe15540ca85148b430ec45804555a6d20ec428acb0107620e0c13c851509662dda28ac3b1073630d2281c2791a4a12cc5e944ff892613be1d88c66873f0e7c5968bdb137d13665fb84b31a7d130613c84b2816b02d48c542ef85e20bba25dcbf1005e365225bc4430a7a3b0424444b382363a02249c3b106e2212c61c437186e22114215c3b118d110867798fcb08c63f3a205c3b118d50dc61b883b103320fc602c8b7687df172c6c643718c0239bc1d88b0106d724cc5bb434b8762066219fc3b118710c266c78bbc85f72cbc57042f389d613a42a485a50c090b76052916d02f250e2141d389186e087211ac23505050b6e47a913685b3436c78c846321a90b5e2ef8e6485070264919406f8abe01ba050c0a10e65022e0458fc684f7096400690d084cf116428541ff92ea22b40ff425f8e76024a12ec05f136d096e1278ddd0bb50956365872c849b0fec5c542458a262aa2120c675036508ee3688008846705fc9be8008844f080433e91fe8117022c79f421d9e1608220efc32d26810726a558e48826b269c18440c7818e475403280c681eb3ca489940e1a37e362a049c4df04a23772045c0d11ded0096128823a802b116421e400982fe05cc2de4007a1be022c0048007004a43a400a90e3012640dc07a8093206e076482890df0122419c25184bf21b2136412d8f670eb641da049c0931e3a078c828866b0122419c35e88591ece0174a1984db21bd024e2518983116a21c459090d9097e437a00ac007004a0054828809321d1011e01d8046812707c481b809120ce19140708f6712ea22b40ff809281c3024483381f1206e07e485b8093293622b48e580531fe60034869825905aa0712048c6cf01bd011e8d79412804b02448748007008e438c070802501eb07bc78e402581c243ac00484a3156a262c48989872396001c7578eb31642436407a90511c920a2c86f8fbb04ce3d9c25984bb044e009486940f583b2001a070d0eb0012128c55a898b235e261c8df91cb000e40dc4c18f1d01c20cfc83340e18012128c55a898b235e40dc4c18f1d12fe261c8e5873903520384828851504f60a2c0d88459006e3d9c86c80991f26017420a80fd267d038681b89831e3a078c00340df845249da023c00703e2) (ReplayFast.packedGroup 6 0x258c4b28967178e2f4c5d68b8d142624ec44e8925113201dc74b8ea5100e206c5ef81b70dae285405485fb1cda00b43b48455264d05660ac8be7178e3b945e941598ade511c4b18965019a1a44404815918464e9c65d41599a3226b469a4111815a1f5c45883db002601a405683ab0fae10041e6891106620a042068957077215bc2e28159056a0fb428981110af60294a23896517a6284c49889a700061c44089917f055a1f4420d916517bd0fb615a87d717ce2d9438880ef036e05da15ac56f288e258c0668d2d149905669ee801280d30eac39b87d7109a30fa018ca4d15d5004e00980311092341c00980310bda02b442d403180d2004c4248dc9006201a419880130c8e17b40ac80ad09762fe401793e71add05660cb85ed253a23d45fc403180d2004c0cb80a50662212415a8ad115a62d7c054858502b203f401842b580d2004c0cb80a50662191c1f68bf1141a283c57480a90b0a02b48448bd11a3a01c45f282b5178a21dc37d80ef0f161ae21f6c0130bda00bc03480ad1b3501a600983ed0dee107c1988647109236146e28bf700ee33240348ed28def004c05683310c8e174c42481972342107c33ecd991b4a37142df8cc8883f0fb41898013015a17b437b867d032e174c1d58331030a05a420f46f787da0c4c00980ad0ba6065c2f694110cfb03bca0681131b1a00bc5f343ed802602b442485ed07da184220fc6d1046e24821f6c107002602b42f2867c856b0cc405481970ba646844198011020e00c633e867322d9004e00980311a0503d607980f110c100c60098031173e31f405d8543163e03d4682827715a903d608d83ab06620f6c7628e9b077211940c780f519e108761d5826c80270ad401880130662211c14081310439004e01882b500262fbc6de8cc11da602ec45388831d7635fc3588e1d00e223ea17cc0ad1b250ad60098031025f2d6c5628ac31851004e009812f17f1004e018812f00260be41ec82b485f32eb440380311426285c6148aeb0a562f9c2e2833117e644d40db89650d2222740568bd30dc61bbc40d8bc70f161b9c3e583ec8027284c50b8c290a562f9c2b285c50662511c4b2827d036e1a442788297015a2f4c3778bc70d62387400980852325082e46a890e825f04bc17c820a825f082c37b80310a860cc40978281108e08760db8e6b0d5a233410e412f815a171410585710062150c2958003066244c44b18965019a1a447698ca9083e331465d84f104fa1b8c14b86ef193e161c358822723fe004c6be812f1d0a1db2377ca6f0dde4b8a105c0310a8614ac37e820a8a870eac1988193015239142a18e3b1d360294093859500591bf601885c507560cc44098e9b03261bf2409c5950a06064c0548e450a8638ec0528bfe8def17142b886e50ded1bf62e2850392f22c3a136c33118ed082e0568b53168a2ba453d8b0c806300c46e08503006237245b08d070ae22194a2340318062340c0188bef041600c419885e11981082e018850316b500c60188b9f0062204c2818b1e806309b42ec851b108200c437e9457178a15ec130878d28aa2f42018c11d06261f141d5833101063fac4268281080a0ee40e0820b0a5a21b44e188e701de00c44a9914305c6061431d815d0c1e2282420c56f0a062612409c56f04da17641d583310106044c8ec80a9015a06141cb881302ba08dc42046fd8ade1bf2136c26d1b8209b4681833104da140c5ad895917dd24ce70f8933031d256601780ad194617861e589611da509b62f08503153e341c13685f310cb258c066886517ed216642c8d988bc3140c54f89870bc2020c5cf83310dfa25fc5f246fda88e259c4ad88990df917864c38503153e0eac19885e113ae213414084051a120ee4a238963019a2e7c4ac88888bc30cc420083b90bc222944b3936f0be644fc2c9929317c9261e2818b1f0a062a7c4c2cb630b8a17cc4b180cd130910061988400930b4aec575497fa27e19c613e86708dfb254ca89886c8a07064c0548543015a1bf42ec8e8b0a051bf613e810703260eac198840d0dfa213238ac6e30e2a516a409cb9d1026336a1bdcf5504490a7e03f8e5a82e345e40b8802d06f60a7c751415980f60562020ce1d0662237402085fa92c317844524957882e10640088a471879039e16780e7058d19c63e2896725ba19c2466c7cd0b0e23324a6c36f09d924ce64280bb174d10062008404924304341ec8404923b170c2e08d8c92271c4c5e649118e26365a47ac02f1b352356084811111a9236e3898d9491b32fb40178d9091ab23548b648cba0da42aa461d0911cc63e32282c44f08a61412308c61116c123067c087391efd148e2b5852291632f045f748a997da36440178dbe9117265457542f9815a0be2224d4d108910be62b882f90b86366a42dcb9f005e33c242cc42f1991212e68389791991210620283b90c1d20c677b8f0510323c0240fc571023644ba40ec5710236222c898481399de183463d47f99da6321a3edced712cd1f6672b87af158e1f2c373925f03ea4dea1c9c3931d891d063c588190e821fea17cc2f90be51f0e3e289b48def17cc4b180cd0ded0c761ae8291079a0c748af8faf09e11f061ae88d8808301043ccc03f059d1e463d882ce8f0b1a0c940477b8356069416347779082375a319c1ab0c42069431987bd058d1db63e692ac8ebf)))) (q (q (ReplayFast.packedGroup 6 0x316a0c9c1950212488c0c98459127906365bb921f1872065c91184590319064e52e8318831b0c640898eab097e24f20c5c5d70f6905660d493ea82ab2ebc0418d4c825f03bc40e40b9847e20ba018c0bb11a1004e11e882e8007000c018883d00260eb419880b90bbe05541f987af054a3a8411c812e82ab00c4001883d075a0cc420381550f5e2ce47508d1b0ef6165437c8ace82ab02e41ec413f8b6616b4a0392888173000c62180318026065c0184069a512510a018c0b91b8202e45fb8031000630b4009833107b601a4232823b0b5e247205cc0b9015a22c205cc27d0006177c01883ad185a06dc6578003015a004c0c9808315d615bc1ed8595122617dc4b28691066202b42d781b7142a2e345098bd317ce09dc3778bc70152029456a802d016210d2018c03101722e7a097d20d0dcd00c60188197002500c605c8bf701722fbc0188577066219c42fb4031817200c457540b9825e02e400981971a0504be09780b90026065c6e0412f817200c40098331032e33042f08b5a8173004c0418d070026020c1ed846500d215c442c40318326004e0018013107a0cc41d680b88027000c198812f00262fbc0098bf700060eb4052801306621ddc40b83db17e600c4168859514262e3413b813f15d644d44b78969110e267c13683b9055a09f41c78a15015206dc47b802d05da218c02781cf0e36072c7d5413f94260cc43bb8bf3014a04a46128be7015a44fc5e9896512ce1a44492856902aa2f1a018c003002604fc01883d9245a02b40778bd3173e2bac18983f8827f000c10e922f07b100c61d6826c8027000c1d68013107a30fa009c00300260a040188331199234fc09f812f1b8104fe1168b3e806300c4017800302b20be2018c56f0006004c14083ad06621ddc1ed813f0bee062c4b180cd0062046ca81826c827f17b409f418b802630942b7800305020eb419885e70bee258c4b2896712d203343488925133e0a0c6458cbb02c614342e0826d07724f7452b94870316063464f8cb30a821a1c3d6856908d21524404849923050a0e2b785f712de221c47d807124390a061d68331079a05b453e921482b30eb44218c3e8027000c1d68331002637ac4218409182e0f62009c15900263702116c0ad019a2d9c6cc4159802602b46cc85c31095004e0018331002604be13e8dea802704bc2b78003002617dc4b7888706621ddc30a8d04827f1c4c0568d968027004c097c0ad1781004e00183ad0bbe15bc617872512c6259c06688991da609b41dc92b102ba164c0c280ef027e322c91785028007004c5fc8013000621242f680ad11ea3722020c4511111004e19880030c8e065c42480a9002602b42e98bf3171a2f4c2df8bdf23420ff41b3401384fa0104001819700260cc432383ab0ba621247758405015a0ee40978cc91a7e371433e8163234206446c2412f8ba617b40178d971a4a32a40b180bb04ee064479c860b1ae101060018013248221242f680ad0c21000e0978bf90082000c4238158808301040978bee80830a04001812f015a2fcc5c685710b8a17cc4b4899f12ca2274098822d0b8a004c5e98bad0dc6201c1c1881b0d061e2c0204281825e000c009859515d62acc6144003825e000c5fb415980260a043e783310d5a06dc141412f82b204bc6e141bb8bb202a40bc8acc825f004c0dd8159025e0cc41498c59108e14ac0988d7f198236bc03b80bb015a364c1cf841d1ee637347934293837608b429580130f9e04bc08d8159066202b41658cc11b7a0a4c69b8d9304ee24cc40381630dc6228c4538191113a267c6bf881b0e8e161c6f342ad880627c20ddc15900063702097c159025e05640018013157a2afc5ab8193142a041c052833c82b305640dd82ad045a35046658b3f019a4ae2156c003037637220acc0030376004c6e4822d16c630940568db90aca05620ddc2b5037608b429580130f9e17148988963019a02b41d58331072617148988963019a20244b4899f12ca22742f383af100e058c292834110d632ec6628cb301621f8c3718f1f091a0ab440d43af8b8a44c44b788871916542469d42b5837608b42a182b4845b004c19883cd060608b21c9cec5077234b215ac3af14990ab6a7987170e82152466b422d8026285419883cd072626ac3478595025a02a474e41bb8b8a000c0dd823b00260eac19883cd015a08b40bc8400847744c44b180cd1a7e149466441bb8006004c156828104762d840c9810709c6158ca2381bb12c50ab61d5884d00d230fa11dc01306624854034c1931115000e0018dc3000601a40dfc08317f1000e00180ad02ef1f5c4584003815a01a400983db0ade1714a238965113a0ab415a880707da05dc2898cf30f161ea440d86d70dc61c4c1408003075606dc121882b047505de1f682b500d202b404182ad081a0a0419887d701060eac5f38b6501de06dc0df8176881b201c2b7944712ca22742e283db12261b8c40d879517cd0fb603480ad01062f4a15ac06901062eb4156c069010602b40098331079a0c0c50a915f045a1a3c05480ef0226085c5b28a052a0d0446376920080d3004c19883db00d202b408888d90ade236c140921517f205666cd877d1995044605687d711620444056806900260eac19887d707b615bc2e2840107720f344888281081a255c0ac924b0bb2029415a8aeb288e) (q (ReplayFast.packedGroup 6 0xbc6d542a58b161fea149caad1a890a263818000831f0e8c0c742818fe22142121c2430001063e4078b18814b029400041838c321cba014c901121203348de908d031d008e00881a92795006e008882f1bee17442c1867680230a041528011082a000c056801b154a2a2472f8eb90bb227cc4f3857b15820c548998a9906be259c2a0895b124a226465887e48037004420a8e5f0036008c75c857b011227cc014800303360a24539818313b90a260018011082a397c4f982a50336006c0118eb90af60224014805913aa28040c1c95724b500a600884151cbe00444f9861f015a000c15280110052189c42b82891d7215ec14986b30a162a640c18ac88527004401484150036189c30f80230ac615ec04486b30a1644548868f3119d639cc2318717151e2a5413c8144851300a400188570c3e02b4316870b00222a2453b8a8125522924285412380062142008c59500220a2409182a500060a040148851157202b401482810c62187c3de8011082a444488e84f71c1905160a292de824718b4313872d0006048c14988e924860ea2152c02915ad0a4e14085c10b8a2ada091cb7500520a040018aaf157e048c318861f0f7a2a84149885100221054888841d223a13dc5494293954200a455f828102462b0400186310c3e1ef43168abb0e16215c8fb428180220a042ca828989f2132a140ca1711fe00a456b8ac514e2308c520402980522b144ed859480530a94001859505260a040088419082e2a745468077291625bc4438029187a02c41448a40805316541498a9d050201dc014801b0046022400884151e4e3cc4279852b1c190a962ca82a50052006c011829301120a0420a8adb292220e470689e115390a960088415164e2b6a149c011082a2722140c02913dd08ee05d8040815b02b40004121876e0002057c91d0be900a600885eb1c4e006c01486270b2a2dd427f80ae8007000c000c35d0001025e2b7836d26dd01563d88531059d00060008b0100aa025c89f89932912316c626934d188901565bb8963019a01541fb8c3480ab258c066800116022ddc04b816d00aa4894635812118d20adc61c833310e504860008b0100aa258c0668b771d2a21ca02ac09716ee015462d89650d22258c06680011602020c63488730676162c04b85650b82041c0948291060a1f3c2d184f080ab025c15291d88003025c2f681310476000402a936718b5015661c8097227e258c0668b770236330c98740018476015404b857102620f6c1408c5b00021704090913e850308ec8ec8b77054a025a11dcc35012e15c42fb8b7712c6033496d41f381a2287a0d1d1f1227d02d60cf81a305bd015611d8c2700aa31a461c830f023a025c1af8c4503e631342e185cf254a025c62686b1226625943488963127601c407785c30b0e04745188a2d146615c42f1852b0672316c28680f104c2121c67d913d0886113416d878b12a2314435a851f0f8e1f249658423016909864e99525059d07ce2ee805518d230e418780970ae204c42f681f318d6511c5328967186a22640b68d2f01de38520f9c097023a0d7c62285870a4e316c92280710d620ce43d787fb227a156c25f907a80ab30e4187811d146228b404b85710bda178c3eb87c504c2316c28685c1227e2084922896312ca259c4b78c6b00e2238c0c3893112b6226448585df06a601548a189531a5e117c3c5851d0f1e1e5c3418669188a0a040a582930a8a0ab42428b0903e620bc61a885507760f9439b82e3247a514c24a8350855b130c27e93088527110c44884b68503104c89c42618bb2025ca2b8c450af609843c6945504dd08ee04b823b055a0a4c6138c35050231ac3728b7685030ad462d85d90626025c5bb87051bbe1e2c0778280856b025c89f8963019a4dcc5bb429396ee08ec61382b50526316a15ac097056a44fa156c23b012e15c45bb82ad1826255460c860d17f50ab604b895505590ad64b180cd26e63b4c5fe42ad812e15c46269133085e258c066849a847708ec5bb42a581060a4e2958c688477025c2b8823b18d6248ca23423b823605b409880970bbe309c1498c47030a31a40778313288a2264089896704750a4e1ed80970002020c47e8c6883e705b440781f2850337849c3426d8bb20d748eb421d8fb652220ccc35d1fe5065e2ef92d322a5064e2b285c10e29063610e881a824309b44b2409798c60a4c0c68199012e03bc9a7894b124e064c1408c39032e488c2e9812118ce2c8c68f8d23160231343ef8c508243318c149818d0332025c077934f0d2226ec4a589270f2a064c1408c39032e488c3e1872b136a309c580853d0b0a0484193409798c60a4c0c682811872065c91185d3033250445bb8c35005e313468f8c67012e2c0403b8701114a0fda04bc2811872318c0cb810d0ba606145178a33012e05a419e429398c60a0461c884918d1064e63182811872065c91188490ace15cc2ba8c5b03262bfa141c6b114950a065bb8c6305022c0460881992996284461a428196ee0a0c6348281050631a463181990b92247c1878c271342330c6088c6704ea02ec44488a3114e1a444418cb5188a23743c5924d0a450a0e1b58c6303322c040ca83f08393072434542818a56316a13ec385096509b6348831c847744fc62d422d8b8a0e144b5421d8f16206471741cb80ee0d6ca44418d831a) (ReplayFast.packedGroup 6 0xb341678787067916be1ae85ae8c5b09fc10444b58c5a448488f873b2139128625a84a08c5b334484f87390e7e4282313c6210c5e1c2c0d2418d920226644e5818d07d1187e82390490c023eaa30acb4304560e8a305cf79001a40222fdc6a70cc1045605281150b6917c62f88f208017002c2f8d0ef08c643d22f7c6cf10b917869fb87952815175e79585d70e7e1cec87f45d78bae43f22eecf471e961ce47a442a5865e0a922ebc73d220515ce343857310dd159e0db80cf0411132e265909a875b1e2c223433d863e0a820cacde3036a0ef419e418580660eb2085c3370216043608386728217041c0ca85850ba604342f4818527ae4e2c0a8810b0acd06960d281a9048500469148e5f002233da2e6cd1b059516d60c2943705c516be2ef8834898b05fc8e184c5046505560aa8d488b5b00cc6e541bf837e37222d4c1791f51168e06d888312d2264a2cac4130d9e1b0c121456784ba0b8a1c7c7af0ef60e3a2acc1b70ddd150e03d802c81bf16d42d980df06fd14c6052802c817f177c73d403180622e1405f8bd685db346c176440b820e102a291ce1917be02fc5c6451f87ba421a281c57123e21f8227fc78b0d09028e051943b048513ce1dd88bc89b30c3c91544c191e24b943d0436390fa0d8c43f4425884a44e220bc547166d0636186818c81ef4dbc78480f687eb45741f443ed873a0f4a1c4d32b071106ee05681ba82431dec1f640138242004a00dc83b00350ba61fa82e8880f069c279420b8352082a1fdc1ab0f060ad21edc35d105d0e6618f8450872f0d741cb42dd81520b72013c02707310dd64a0888886cf169c2d4424d849a0fec2ac417d8cf613620b8cfcd1e8a034477e409d82e202741ed84f9021a06a4056817d0b6e16e4369809f1056486c34f827f1ca20d9c14c84071c790d9e3b9869709fd0cf62818cc882fb09fc27c8171013a174c05681a918121c6434f8bd90d9e52dc0b68367082e1d441014171845239440be854909f2174c301845308aa0f6c08681a9067a1d44274849f105602a43518a2302e228541eb433d89f215242e9860508aa153c2ae877309ba1b3c2e985e9035202a417185bd290606a4054837505b905f61ed84f9021a06a48ac84e709d616942db849f10561ca40be86030c0a1d643a58751015213040db817909e20f5c8ff83910f820a64154833d271a0562281cf8b171913068a294150f5205620bec4f909ce169497b91590bda16042bc858502fa17fc29185030a3e329464e84c11971149e13985cc8a4713e4275817d0eb217fc1398fcc82fb13e427385a525ee45640be85ed0b0a140c2bc85810a3e329464e8cb900ee10749918f308a3f0f6c5c6804b0295140e5858ade82fb13e427391590b4a4bdc2c285ed0c2213e48ac84e70b4a4bdc11485790b0205f428194c304e61e8c8494503862a140c28ec2731eb5140e5e1827321250f469de83d0821f043c080802c86f304541bc40238202043c01144ff87260ad4351877289fb13ac27485490bdd13ce04a80670059082e33a820a837b15bc3ee81bd28b513c614883cc89c71ebc39144d585220c8416242a58f9e0a92250c4d50941132e88c873b2235041608280fd1e220e0a156c2ad1b19023e2b8808e8747203c1d18c4e89871d1ca3c85f68977217c3a744b782da0d9a259c35d1fe100a61e280bb005245aa198c5310f620b1a10bc68f042e0cc21e9c35d0bbe1ebc8a94389965214ac42a40b98006359405c819507122fcc50892411a0a0f4c8b08dc4817302e41ec885489631f2c3e6831d059620d205ccc050171001e1ae800689370d7457d40b9817236f424d8dc5245e020c5f9449b9b8a2fcc5768083096102e6878810724fe0cec3ec4001817200021ecc3d900010f361e680008027004c0004499989600020c5c18b000105660ac8000837706ec000417182e2000224ac75f000111a63aa800085bb0b7400044659bf2000222fd473000111463378000888f1ae40004399873200021d0c3a10001086610c8000883f1f4c00043ab875600020c0c181000110666ec8000882f23840004415a1e60002067c0cf00010e4e1c98000882739b4000440da0ba0002204cccd0001101e835800085970b2c00044058df2000211fc23f000108e611c8000845f08bc0004237846e000211ec23d000102a60548000846308c4000422b84560002114c229000106de0db800088071bd4000427f84fe0002200c70700010ff637f8000842f085c00043f98e120002034c06900010fde0d581a5020e0cec16240b981720b320e4c66b03910fce1ae818481ef0f0407b43f182da48b41d1880f06fa506472882b315f10fb61d487fa87b3041c3d786b881c3472c07043cd836e0c7c16243b78a3a439a1d7c139075b384403c420b8d9e0ad2008c011041504fe008813e80d300440344159802205620b8c01102e10b7600882dc826b004409a439980220e62103c011040d08660088218875700444f643a9802247d21cfc01113010e4e0088a1a871f00442234383802242221b6c01114a50dae0088b4e86cf0044610435b80224aba19ec01128f50cce00889fe866300444d34327802232aa18ec01125110be600887f481fb004407e411580220452176c0110be10b8e008916c85bf00448bc42db802245ea165c011228d0ad60088634805b004401642ad97c2))) (q (ReplayFast.packedGroup 6 0xbc6b840a7831a360413580a71b090b2626c913485270f14402418d8c5a0a4c6bf810b16762f1c0c68ce9061e530c64f42938c5a06346748bc7078619746c2852b1af20c9464f418d800618b41498d87015a35c40c68d7f178e264c4b4899f056e3614371873710a6142c13c900d0e8e1e140cd418d815a000c31682c91a320a4c6c38279178e042c59d816d153635c42e586e3009636143e7858306e6285414883230152327c556833101760a5444485a1019a20040c643738526361c3168bc702162cec6b88555193d0a4e1648d1907da2f1c1648d190e6e18b46c28c9f29ae2cec085829285932f1c31682c91afe0dcc6c38163026a2cec8da8d79227e258c06690b9193d0b263168279178e042c59d83731b0e18b41648e0b1b090dce403862d070a327c1de866705b702b46b841d58dc6009209ac3bf011d01163e7829106460cc40b683f302020114052832305221f3c0b68531052a04d40ea82da852b085c148832306e60a541d58218842f085c4d5401b8f5e1dec00d46f9847a3f5a359c54f0b6238a475a86b31d0518b60018d44873b1ebc19c801a8527000c34a839d10aa2d0a053c2931afe14ac0538d871af217142b285f312ca1a441cc40a78a5635fc0538b3b1af233a4187811d248a01c4217c6ad067206dc31640a78a562f1c6bc8ce9014e15946b8842f193d0a4e13585df1c463612135c7d704d503de13980f684d7000c6c28d7f178e05b404182b71b0e48b407786f914aa09ac6ba829314ad1be615b8d870106264c4b388990f76489459d46f78b6e16ba298c0a90a611bd60018857000d1bc608e86f08ddb1f2c3f787ed05420b1a375c7870f020b32373c16d25791b960b682da8da706dc3914223870a088a367c0ad23391b060018d6a81ff049407f815688c30f1466083bf078a322c0b683c507860ee46648c7d056e1184665438f86720e3a1e7c003079d1ae60f281e10ff91ace00684e68d4f48ec7a4435d891e2d4216cc35d05b1189e1ae8626822b0d7408a46a386ba2c5a05fc35d017d06961ae81a481bf0d7406f459586ba1652008c35d002116d61ae85b48d3f0d7462b40a386ba028a1b3c35d06cd00061ae80008d1f0d7462744b186ba12c200dc35d0035065e1ae819689330d7424c418b86ba062a034c35d00d11a161ae883087570d741d5439186ba0e42340c35d19f10d661ae83588cfb0d74579450986ba142233dc35d181510261ae84088cef0d74467467186ba394a209c35d082519be1ae94408c8f0d74924463d86ba243a16dc35d05b518d61ae90d48c630d747b145db86ba40da26fc35d204113361ae903089670d747cf424386ba090a22bc35d219d11061ae8f92876f0d747f6437f86ba38821bec35d06f90de61ae908086ef0d7482542eb86ba40ca155c35d21610a8e1ae837e84f70d741bb425986ba418a124c35d21bd076e1ae90e283b30d7485341c786ba434a0d3ccd901062e3a0aac35d1fdd03f60d582cc81bb115c2b0806b0d01030e1ae8dfe81170d74045409181fa4fb2012c0ad06ba03747b280912106069c1179065011a092433880d11e36009487281f521c23fc436090e90eae000c283850b2932133422c90d70c7a077482680570bb622fc43d80c30cd625d4175897b04f21a343eb902d02a9069e1ae802521ca024484180dd1eca19c41218099094240d47f880d11e361b04874875700063a9c75480ad0a16116423b81790012435c7c888531fd2208c1db40dd86ba009487286c10ce243a43ab80ad283d02461ae84b3034e3c6c0ec835d01ba41348598053004a43940489065046e40d40e390e103b63d9400690d104b20b540e289f71175076e1ae828521ae087c86e41d983f20d740d38f1b046e40d4259802521ca024483280dd209a43840e3c35d130622b48e589751c9209ec7b241a786ba12cc01290e50122419406e904d046e40d40fd81f721c219ac31f81a721a200344628f64834f0d74859903504b20b546f281c681bb0d743388ff106ba009487281e31e36076444d8f6500a240d40f290e1130622d443c81e12166029405680a902fe05e42508f9123ca116423182a321ad00960db835d034e41340128c0901ba3c6a0d3ca21004903761ae81a7210619c481a84df088203720d3c35d03b63c6c3388025206a000c06e8229115a22dc832895f01c241340d3806703ca438431f866504fe43a4155868d0fae1b0442a42ab86ba025422c846321ae12fc024843b06f2142a0edc35d03f643841ae90350c7e00940d788ad03c64134070873520c900961ae8f650556420c01280d11e3503761ae8646804b0d741559083206a19c406e804f00c2413401288bb115e06c486b821f1db2438206ec35d0ce219bc01e82ab210640d431890e103b6037404441db86ba18d206ec35d034a00f481a8243013200b406e813101fa3e4401b81db006e245a338c35d21b919be1ae90dd06ba0aac84190350ce207ac03090e10c7e02b437590d7036222dc4af8df308b219ba338c35d0556420c7b29035209a015c01288bb115e0d740d890d7097e11dc337c6c10a1518d622c84770c7e37cc86b897d0076329a155c35d1eca19bc78d822920ca0aac463886306ba078c31a466f80e20d747b290351e36437411490650556231c8d786479306438410f81b121ad18d6145904c8c630d743b490e8867b) (q (ReplayFast.packedGroup 6 0x15343fd88290ff9053618e82cb260d01fe2f6814b0c222eb40258d3e809b0134083804d0bbe01fc0a683f30b7646d4249407f809a46d4130404d809a010c03f843d25aa4bec0c5880f02264cfc00f833c80ff177c23784790aa20134021930b23a6186430e86210f6e4c1c97785b3053e11a41a987d500fe15840528531021e03a4166429f808651fc026847708f24c2c8e9831f0f6e0b3c31080a5053e043a2a8c551261644b23d0c7c9033513d625e8b1a890b12fc8e9436d890a1e820ddc4f5014d02461b6908e810f042431e81bb014a14c4043809101d2055a1f0c89908ce4d1c09d4375817a16649018375128a0f844438c528fb33e7477780d11e691f4e782940f1fa91f4613f81b7082516262c480a68f930f549d647c798ea3c1a3b6c339058919e63e7854a8ceb19e433a84ea8e77401c804873b1f990a5e14b82c48be305b415142df8be2149a0dac2df0539001600281b50ed91f0e55180a68137026c25043d187a236723ddc52b0ccd121e24380a6809b013498589d28f6b28fc05347b18752048a3d6c1230d4519ae33594288f47028c8e245bd863e533a2d3c5a70b760fca16cc48505b2029a264c4c90361028e12180a3104a16f21f8c22b07e11e8623180a68f2b44fc4b28931032d117e2ef91ef08be13e20cbc221083a1e2c0cb478fa616029a3c6c12700591e1ea5a80a68dcb01fc0534295942a0a4414a86e489ff03bc27f40458b06174c022400789fa001a1b0c1b706c1176e3d99228889b113405344418bb204242bf93990b6907662ed844103b200dc689888f116608323c2d08b014d1e0e2c080a68b1f34a4053409d8b3a163c978913a8017002c04e8783135e081a3c1c0ad0bda1f5c184477d8fae052a3bbc34508251dd6298829705b9002e0db800b04fe090a001c0031be1065600181948503000c14047738006478a1c4c003071106d600181b48edb000c6f1476580062bba184c00306110bee00182fa8ec3000c576475f80062f2236fc0030dbd062600181888c13000c30447598006380a0a5c00302951d560018a188ea3000c4cb404b8006012a1a9c00306a51d3e0018a848e93000c53c474180062a1a39ec00315051cd600189fc8e5f000c4fc472d800628d2395c00313f5066e001819a8e47000c672471b8006338a38cc0031a8d1c560018bae8e27000c6a647118006337a385c0031a911c260018a748e0f000c6a947058006355a381c003191d1c060018bb08dff000c6ad46fd80062cc2338c00319c1199e00188568c07000c6aa45a1800635622c2c0031acd15760018d4e8ab7000c59a454b8006213a27ec00310a513e6001885489df000c54543d580060f52274c003193113960018c7e896f000c646449f80063242229c00318dd10e60018bb887f7000c5da43d780062e421c8c00317650df60018ba085e7000c5bd429b80062eea14cc003177908c60018ae08457000c1eb4207800635a20fac0031abd05f60018c9a81db000c6b2408980063582011c0031a21002e001808909f2002c3ae874909fa0f5c1ea829101da13942d285b70b72180c151854b05220c7c2788e7f004503b627c800b0eba152460d40898ba613e4005875d0e92466427e864d0c0615242c2932701da01740fe93210d2e07d404440ed80161d2427c875d0c061524272849f0b7216dc99384fd0ec2031403380ed18e61a7c14c820681db000c005874909f21d74301854909ca16dc347858525ee466405380ed00ee05f45ed8b3482fb13e4005875d21f503b600180ad0bda06547914089859e0fec162400b801616e42db84f901da30740568089296a26a421c80a70bda0a6c338817d0d1e0e4411587750e520a641c9417d800617b405684f9011252d405380ed135210e460e829b001616e42db83d702fa08d4118822b06c105f600585b70b7217b405684f9011252d405380ed135210e460e829b0ce2174c301829d072608ac394817d1a150a7600185a08537000c1ea81950be108d600182a306fa0a741eb400b89f203b42e986030a924c9c2a28875183a02b404494b5135210e405385ed291e139c49582350cb212dc00183d5032a002a11ac5e902f20024375839281db02243b280ed047e288410140ed89f20224a5a874b0eca13ac27482f308aa114c2db85b9289a156c2ae8549047e0ff42018845072606ec0bc853109de0a6c15e83fb01d9022627c803d046a1d2c333810b0111199e11a874b1812273211ac3fd04690226044933b08aa13aa320c0031aa108d60568235080608f408584f90eea1ca401e89a9015a292c0448021056a190414c86e48c83000c27c8c1d015a17b41ea819509f243ea08ac5d9022918b634287631df915560db831f059d149e24280a68a17180429344d9810e029a1b6d24f1f910be69cd80a685b70da4107426b836e08220c6c003192d029e001826b1afe042c0568b3b1ae22f1c053804b1b09029e5e3818d1b0209ac6bf80ad1ae2029c68c8a9b0c5a160c4d782f91aea14ec6c3426b814e34643168c9f05b60e141358d8685b72f1c31680a71a3236a464f426b978e029c68c826b167606346c08a9b06da36142b7860d05b509ae0538d19178e18b48cf80cd12c644cc16d40a78c5a09ac0534373819a0a4a135c18d1b0209ac6c289af193e000c5e3862d019609fc4d083d70c8109ae05685ed178e) (ReplayFast.packedGroup 6 0x276071801f07b234dc00f852b1a6644fc1d38962803f038c69b801f0afe20dc53583350881007e69b801f028e0f0c084838d11e6068c5348a671a62159489f942b013a258c4b2815f019a24c405689b91a4210942a341a381c634dc1688083244a02b42f2410981c6041c69b8d331a7a298c084414781c6041c69b8ba9174a15bc084d13f12ce256c1d68f70805302b400f80e3026234dc0848819005214ac0a38a5f14b636345d1913f10ce12ec1e18963007250ac066815f082e26e20a3c0e30b16007c40c8d3705a2264c371896500021a4469a8bad0eb212ec5378a5708360e0c1fa8d2a805334dc00f81091032025c40b8d211326258c06687f90051042669b8109028e34841478ba2828f042407181071a6e17142958d8d174644fc1e18965285622742cf89c7088d04260718107075a34dc4c989c512c9038e59680e31a6e125c0348071085e34dc071830f023a15c41af8069092e1cdc28180ef0fc2258c471896712b625bc48587bf190e03fe3e280970fd21e2c3c98495050e072417240e38212350202dc1c30f8a0474187835f0ae2178c286913f01fe258c4b388e312a2256c7b887e90f2e19a4345897b2396477c02d80e305c9042669b8109092e2cb2084c01f071a23dc5968e790e6e34dc187811d0ae20d7c3c78d35227e491407f896312ce34fc471895b0f8a070c23f40ff8aca068a00fcbad003e137c69b848b04362caa014cba9012e2eaa00fc029021246d4914801f05760aa4098828103b1007e014857f0bb20b440869437003e45c407f80a50f19007e2bf810d24521ea408494151cbe051c34986d10dce007c04341478afe042491482b109c611640a382dc89c717642bf94371cbe01f4270c0ad0029137e29580299a6e138427184df062234c41ec8d33174a00a464144e39a6e44fc4b7890b1ce2322a270cd351a6e3c341e08c8a89bf34dc592848b17491316483888301b50fd6216844d0869073e0db8a1506721ab410081cf0a61084613f8000835b16bc8d5828909f1057603881ac816b1ebc27e4075878609e418783e91202033444480b711c602d44828899120624c408e8fc509c205840af859d0b2605741c5821124e20fd42b58075098a02b469244c5895e12ac321840f279908462e980ef07e602b4692936d095e12ac32186db081e00e44308869118e23dc45a821122520e341cd8229046e137a24dc44d09d5125e000848984f2383c16443b3867a087605f844d014d05360db84e301de1ebc68d87cf0b9a05341d985fb017e106c10e4485889a13b2241c78b0aa91206053935d086511fe3f4870d1ee111f60db86ef017e0cf43fd447b889a139a23bc8070a6d11d60b984c488e74154293446d8f9e1bb211ac8110469085e33b821688b317642da4333814a0cca228c0490909000e1ea8002889f11642c6443f88b210fa21dc4590875029e24480a6886b120405344338906029a218c433014d10b627b80a6884f11d405343f988ee029a1f6c42d014d0ebe23680a687131abc05343838d56029a042c085014d0a8634e80a6850710c4053426f8d52029a10cc699014d074635280a6838f11ec053418188fe029a0b5c473014d01f603e80a681fb15ec05340ed889e029a05fc587014d00de01b83ae817304341c140698fc215c408e830f113d000605680690bda2fcc6cb8f7b01da02fc03880011a0a2fcc1e1806902162d741878077014e0ce435894b515ea08ac0658f5c80032854034810b16ba02fc03b80a70b0201c405c851b00020c7c07e84f1083e003c41680cb086a05ac319853082d70a4418f87cf0d620cc40a1c31f128606dc054820503a20a5207ec0011b8e01a40858b5d017e01dc05380ed0172146c5f98d971a7605ac29d8dc50286368a05fc0ed017201a40858b5d000202fc1878d051b8e2fcc2e4811b01fa34eca658cc48287160c3e783b3050503f627884ff083d02fe076806902162d7405c856b17e6046c0a18895019a0a4c66240b981da2fcc6d9800100d214ac2bc85ed0a9637144d4802f04de044c51e406981da02e40348bf31b7a0adc6e240b98002371a034cbf30a5636cc6de913f12c6033446480690ec20c8c3e780ed000213f41ea81c71ffa42f40cd87a107c6162c35c908e80d30c8c6de913f12ca1a442b285c108a100060768bf301722d740008d05061e11f2000c00101722d745f98cc529860c541f68dc48027346c1488181043100065f98001002617b441d8dc5015a282a009cbf301722d746de81351a75000621383db07f210045f985df23de46ac40580131b7a02fc11f800101fa01a45058dc51c1630742c184b1054214140748afc817f109c0098dbd17e60f6c1fc80ef14160e2405f830d0036371205fcbf3084e0f6c1fc80b916ba004c50591ef0ec20e3c69c8db10ad646a2009c42701722d748f7876117e617b40cd80bf002603bc24d852c884f02e45ae84970ae217b45f9811b0bbe066c213922d07e61d8433e81c1047a3f5c24d81f30285109e24b85ed0172066c0568b5d17e6046c3c580ef001e219c801842716861d840e0852d2402126c7f482371f51109e11f823d1f52126c2e78426892f2fcc24b87af1b89125e3eb802f08f302b40a54047808e231a237c4611cf911a64d28744887b153c6d64381892e0e0219ec6b1014d0a7e28080a684c313ec053418b8abe))))) (q (q (q (ReplayFast.packedGroup 6 0x6a619b84d904d505c62e8883f038105566b9801e821306ec00a40ed8f061134240400b8016000201fc03f11c9038614f8526816b162426c8156803b0074472409f8cbe007a04cc4b50ee20002049c75b0029015e18b8fa8809b0664326864f01690056806804d00ae3ef40aa801507720d2400f83a30cde182427e401581323f3402680151ffe015c0db8fa31f7a38a47158ff501c2402407680ad01263eb41428f45013e0b5c1ea4093802a024a076c2e9259e13f2070c1b71f4600547ff8057036222b47de80e11f5a024e0f281e301250266026809902124b3c07684fc82130264026854b01db06dc7d180151ffe192c01d8155102e237a04ccebd009b06dc7d180151ffe015c7de873704fe3f3412181b1115a25740269005201a1d2c804824b0d7e1994390404d836e015c13f82430eba403200ac1b700ae013400a8109013203b2084c4c7048503b60008057036e01343418fa31f7a09c40fd81e51dfa3eb401988c5041a22b407080d7110e11a200ac1b700ae0054121804d0ca201248e98319201a1dac99e84f8802b013432880ed009200541c440ed809a51fc77e865100ae06dc7d1815513ca01242ab88b3267a005428d831911f24744150900d0cce205c414838d20160424324879f03561de4165404d80ae06dc7d190050c7e05c47e682430aae195c2638049002a37f40d7900d201222cc3a5949323a20134a26900d01fa146c0db8fa3200a18fc40b84051052069c80580ed0f3e1de415a4171815a09fc11e90070002401439c9009201a0dbc024817123a60c6407e8a3b09fa11340d34171836e3e8c31f81550d0e012411e9007015a005421d865b0a36402c40c82bf058102663b5900c8127401477e836d1ffd015e0b882291f9a3944803822f1f46055402b81c907c60d147f2900d162222cc47c838d102e206480582bd27ea07ca02bc0571812026402b8229045e05c477e80011f9a032c062845500ce4c9c7d68203201a024c42e900882e308a47e68e51200e1cdc39d82410971015e11481a901323d147e68171045e39447d19007162222b445791cb11a607ac7d68057051625c40e29009200a07f47f282d305aa3f7458a8ff483d705540f381eb1fca12e460a41a981323d140d48e51200e08a47e68171049e095c129803d045e3eb48048ff51f46079c03081eb05ea16541138b11005a3f741a282d11bea22b20f9c3390245077e1c480008393007c0aa8fa3200e0e143228b11116e263c37486b5082504de2e987830c0904267de834f1fb902d680c8819203d02761b48e4080ff142403ac27b003d00a679d8fc301a23bd2011c3830001007e0568d25003e00a404e802300fe0cf405f81df065a02d44e7402380fe0cb419e827f2422073a00fc01f19ba01fc014802309462684000827905021b8c03f8e0b13420f540e4800503760422014c02300fe01d444c8967291234dc04e89a1005101d601180750053000413c802900ee322c0148bad000a08ea04ec01f19b901d600f807f03e609fc03a8683005215d400f807f28b62594348852b067206dc90886ef013901d60148077004604dc13c80750b4634da03ac075050301fc00f8280826f007c03f8001026e170c0f942819a82382c66e40758046172c09b86e300e904de00f807f000204dc0f9cd371342337209bc00104fe01fc356802900ee15d400f945b12ce24942358c6d08361074952813d061a03bc9088e55013b073c6694075805201dc2ba807f04f21d1c4d18929013a11ac09b841b083a03bc72a8d34803f008c03a807f0052007c18785d3108a002c0e08bad240634aa03acbad005201d469b801f0ae2194c2724075800200a403a802280ff01fc01141c1853e163a0d3c435009a029a03fc029034e34dc098807e834f00a469f8bad062a15c42f6811b08c226440e083e903e6091a03fc0ad00fd049e07e86cc821343dca8a908681d70f141b19508813b03ac49491cc810f17249af4081808610ea014cb2d0052042c69b407b879e032c3ac8f68805317b45968023013a049c03d8029021101ee596809d024e0fdc038807b09b20204a4482e312de221c04380ad00462e8c36c8c80810f52244b7888712ce24940d3832f07ee162c0118087174a1b6464141a78ada088420e878b08d61a0c1524127824e051c50a807b0a61051e190810c824f17b4011801f024e177c0d380a5020e290c1f9803d02d2150a093c5ed0046007c0a38cd8813b2cb404e8126828f336c15b8b8e824f17b4011801f024e069c79b4127820e120c0938b1d028e44fc4b7890b0252008c110858902ae0c345d680830501051e0568d2101062e8a093cb1d024e46d40a34281928e321a0a3cd3101062e92093c023024e051c6998d31056e2e92093c12700462c7419a8281015a3482140c2b7015a2e8a093c107227e25943488305064215642c4409d965a049c2f6809d0045049e2c585ed0212041c1824125824a049c298421b93a61e448e941d980020e0c1fa41c9800a0f543988e771aed068e2178000828f15fc29041178b161452084c37d003e2e3a071c65b087d00a6014809d9a6e02b4083858b003e0c149bd8ccf022e264c4b180cd0eb23182014c0ad067614ac1fb803d014a00a43e78a15005a01843e44029803e34dc6678cd31326259434881b70dde136200fc02901c6007c04e83d91755) (q (ReplayFast.packedGroup 6 0x1d4c00042258e9a0002102c727000107ce356800083d71ca400041d58d2e00020e4c3451029060e151801e82db05b400f41758522007a0b5c7370a9504b639b84f880430084120825c8033008400c88e4822b424c78984632139040e3c1843281bb097447240c983360052032c51300ca1ecc30b9407073e1dfa051c5790afe066a04ac27b03e5003e1528067053e00040dd8427001e180405180950a263b7c76a84510e72060c7714095812a019c00782a5037617a421383af07f205ac0db80cb04560bbc17b820512861af417f82dc81470a9403381bb001e174c14f82610bd205ac0514095854a019c0dd800f0c02174c14f82610bd2109c0b580950147028c2ab817902e611d48dc88270fcd028e2898556812b028c06580010e62025429188c0812b032c8928f83012a1b8c12640a380022d0c00287310595003e03385d3054a0a7c00081bb04c206dc0528103014603243988765025a045400793f1000a3fea007c5d3001e102406e8ffa825b174c28985b30925045603385d3054a06ec13085e9075e05ac11583d505ee05b46bd86808193028c08182a500ce06ec14f8261084e1cc400080c9049a072405d80bd0e05028e152816b00ce174c30380a5053e06ec13085e9075e0fe40db943b03aa25dc11e82d30a26028c0ba91b91052189c08a812d000a07aa096c12d0cf215820f5c0cb079e0b920e4c2f30e2a16fc38040a38a26028c3f34103854a05ac03385d30c0e02940dd829f04c217a41fc81b7020650ec0ea823d039107560b685570a260b5c3f341c98cae000413c801f12ee0b4c28987a302ea032c8dc808b10520e141268f38835f0e140ea4103854a019c14f80010376109c3988523019103761dc84990009032606585dc812b2e2405d80bd194101ae8ec80051ff9019e064806b054a05ac03380dd054a0fe403380950335037618f883723b20f3c3ac81231ff90326295806680d7019c29582a500ce0fb41fc81b7084e082413f85070bd6250c10284310506144c1d7816b019205a40ba82e3080e467403586bd03a61dfc2b040c9854a019c1fc8095033609b204ac337021a01be092917080cf0a942138067012a09fc0d4406788a2186405280ad060201bc15283af07f206dc0cd80c901ba16bc2ef86f708121dbc28384f904aa13b4062806703d503760cd80c908a20c0403782a5084e0fe40db80dd0d0a040c80890171f4e260c45b895f09a2406c3ab836e82070a941fc842700de0c040cd80c901ba040c000842d0ede032c045881904ae3f42081c19b0192037e39b84fc81bb066c27e842d0eae032c14040c988a218dc30d80a5060201bc0db90191f52407c0cc81af103222cc47c838d068a08947e0834907aa3ff204ac0c908a21884052804906020a9421383f902d60d6c0a980b906860a9c27c809520250326180819b02f2111a04ac0c900de0a941d7816b036e025406e80df15f20f5206fc4fd0456393c72682ef058d037604a80c9000201bc0db80dd01be09ec27e90450e7e08a481440df89fa001481d40dd812a01bc0db85af15f2203400f800508261334815834f0452408a04ac0c900de0a9431f8095102e0f6c2d78af909f21f5c00283d5035e22cc45b91d112be1a3433186130cca09543cd9106812b032406e82a5084e0ebc1fc816b036e025406585eb08a20294114861b018a019c102810301be0c7c1e740df81be0afa081c27b0392007a04ac0c9020602520edc34507a9040e06480dd0206007c11483d5039313f40e44103819203740b682a5075e114411482a30b6e253206ec0c900de0a9421383f9036e12fc121850708a2029430d8225059a2be4000817901ba136c27e84b481bb2be427e88ea819301bc152842707f206dc21684510196186c31b865b059a032406e81030ede16a2081c1790fb10376166810301ba0b343ad876f035e041c45b819b12be134480e410381ba1dbc0bc901881bb1cdc0bc88eb0fa61d5c16088b712be1a2c33280d0819303242098179068a022c3e987d9058222cc47c838d1032403a064c7370eb61dbc82181db1da2447c7998af72241025625f850680df195c228811300de025432b8451054a10b425e919d10521eea04ac557047a0a94218851300de10b42f584bd0cae109c1fc816b036e176404a84d70406101c0b48103238a05ec41391b8812b176428985eb11d605cc41b91c480df012427a8513036e0a940b583f9075e109c25e85070ece1d343b1804909ea01bc04a80c900ce080a037c8eb05aa0d4c0bc802108ea1bac1c980dd0cfe01ba16ac8eb02f240bc1a988eb02f211d437582e90ac2513416a42e982f2100c144855f0a5620543ba86290cee19cc178877e81a33d2c78180d11fa50b967e48ef901a23d0216ac12503350b4e2ab824285974404884873922090a9614582850bb20a940b6828f0cb648a4089819b07e50afe177822a854b0afc15281b7051e186c1fe8412857f09fc15242b582da0f52152c28b097e099a145c28b0cb60a3e02484e085174514142c049015a10ea071c7b901c50a061268f471e96200c7a442578c5a20640688f4884a710b4000424b86ce007a120c3a90a9508ee3b78000844f0b5c00f420d853e00020f9c01f03930d640e4807483d70ce419e82048393232c1a4834720bd071685e834920c1070603280c483570f3c3ac87330bad) (ReplayFast.packedGroup 6 0x23bc44e81a9032e058c0ad41a9856e341a0cbc10707f1045e05680430046025c00880e10a56045c6c68223084a33c208bc04301c2004401182b70b8a025c4c9896312ca0334477889d022e058c1df815b845a22341c28807051a3cba08bc097084a264c4b286910a5606a467e4023812e00440708107032e056c19a852b004610946844023866a264c4b3892512c624ec06685c302c60efc4468b4d290e34246d38db90a6a045c01180712555056e05680e1032e264c4b3895b12c6033404b8011020e002c14082890bbe056c04182bf270e169c9108015111a2b2c3c591910b72433405885490b120b8c0f6415b9a0e264c4b180cd02b60a2e083816d05220ff40ba822f03050a0600580e1002211840cb81bf020e002c1408271066e1eb2140c99312de242c1f493810b45065e056814b066a366a04bc011012e264c4b18965019a1a447698281035232ea04bc0ad012e14ac0a54097815a363460f913e802302b45e9899312ca1a44008852b032d00465fb856f01c2041c04b8011070a0eb41f74011815a2fdc14591b5141a06fc008428b815a15bc48e85f312ca1a440cbc0ad17a606a45f34097815a2fdc2b78097051624742f989651262065a0d4c3370ab206a20cbc0ad17f22f4c5f3819703510a2e0b6863d236a06fa04bcbf7020e0fe414080e1020e0a2c1d68096851702b45c98b971dca06a2140ce5f0afe505414781a884ff02b46544245815a002c2be41cd815a002c0e64231824a39120b8c00b01110386005808902fa0a64070820d02e2264a070c29901c208344c98963019a2cfc2128206841b02b432040e1815a19040be80ad0532020c2b780e1123a17cc4b180cd167e083437f82d70f16088410ec5892411083605682990ade038448e85f302e3258c0668ed30e45038605680830ade004431e872d0e1218340b640238b16094c01140bd815a17142e1855c8087156c0058b5b15d6010c5874081815a2d1a021c3c501760f9c225400b815a042c2e98043054a17b43088171041a03842f68081005e174c02182a5017a002c0658cc904e608447ac41718ba6010c15285ed01020384017820681c302b42e98043054a052a040c0ad0ba6010c15280810efa2f3a040c299041a010c005808102e21e0c5fc85cb043a01c40ef80a701c2110c20d9165125e24ec29192ca843b174c02182a517ee0c5400580cb171a148c77482731ebe07dc7ac40818ba6010c1528bf7062a083400a8077010209fc2ff8bf9229a2f9c1f0893f0461020605689a91e622f9c04094f6841b002c5ef85d300860a940058da5015a083400585ed005e087438c420d815a174c02182a50216002c2f68ae3067e2cf2021c10b001608345a5820d00162f7c021820d001609141ad8cf5061e530c6594245841a17b4122802f00163692122c0ad041a002c6c4421da9ae3282106c0ad043a2f4c10e810b15d60834122820d00ee08740058523099e2f9a122c113051508c67528b8c843b08342228043021617b405e821d246e00bc1ba8945115626e4118835b163d08c60858b60843b02b40a580ad0086083408582810b062d1c9018371061e0d2a021c0ad0c82002c382820d0086166475282f2808708340858945110e010c2ad80771e2d010e49f8925041a111408582310aea01dc1b287ff0fd60e42011c0ad025211342f5802303b208743e7832f139e010c122871c835308440ef81a8851715e42e9828b0a51117e104820100c2239221ac41b0d06118c3e3825d1e050fee783827b1dfd0ed61fd81f5815a07d438541d9817e07620fac02f03e90d160418cc8852f076c1da42678f0610d2127d0031fae3ecc7d490131e9e093c01d866a80431cdc01041ab868a06aa120c7370481073e39b8266803f0a5c00f4001839e000222cc7370a0d11461a28488836b06d400f41438286007a009c013003d111e39b947680f70d1403d40e181c20002049c093000105c60b88000887f17c400f4295852a007a21dc3450fa200020cbc197003d0fc61f8801e88631e5400f442f88be007a022c045003d001e39b8006885b18b40004427868a11b2212c695003d02861a280a084ab1cdc12a4235846a007a20fc7370de9085e10b801e86f70d141bd4003868a000a20bc615003d00161a28004832b0d140ca4413868a1652201c69f003d0ff626a801e87f313c400f43a1803e0e8400043f588ca00021f6c68f003d0f8e20f801e87a70f4c00f43a38746007a144c2890001063e0c7801e87ab126400f415982b2007a1e7c7c1003d0b8639b82e0875f0d1436f43ab8e6e11c21ccc399003d009e00f802700010ea63c4801e874f1cdc3f3439f9c8600021c9ce6900010e261d5801e87071a0400f436f8e6e0dba1bec3450eb10db657c801e86d71cdc8e243698e6e1d521b3cc3b003d0d6e4d0800086b30d1436843438e6e3f9a19ace7900010c5e33d801e86034bbc00f42ff9686007a17ac3450ea10bc61b5801e85df19dc00f42e9a7e2007a172d3f5003d0a7614e801e85c730f400042dd8e6e35f216bd239003d0b5600f873712690b3639b951c85971cdca8a42c7922a007a0b7c16f003d0b068ec801e857f48b400f42a78a22007a152d2f700010a8e323801e853f0d1451241b38e6e06ca148c80f003d0a06422800084ff20fc000427b8ed20002130c763000109763ab800084af))) (q (ReplayFast.packedGroup 6 0x249401e830d059e03bc09e8c6d042245ca01ec0ad002201dc00092a503960474388841d0ce10066008813100160324056803d0016009c0f685eb0046019c00881310422024c00c8077000215c405e85f312de221c05480d311ca02c40278043013607ac102822504ae06dc2098661049e05b40bf82f0808702b401380110262008c05488e500c6002c0008571017a17cc4b7888700ee034c058803d03da13b424681b7004e00440118077000215c405e85f312ce226449280430d0607f46368110808702b40088571000202f42f9821112ca24c404c86d7095e190201ec0ad0016009c0f685eb0046019c00881310422024c00c8077000202f412e827b04c200f4472806300ba0b8c66a85a5036e0804330830d0f62345402180ef0fe614bc2274097804e025c049800b0002009c008813103360054033821100ee15c401180bd0be625bc4438f07085a0fec7798efb09d21c7c21a4097802204c40058001004e066c00a821100ee15c401180bd0be625bc44380971de20fec779825b01a5025e0058001004e0044098819b002a019c108809700ee008c05e80a10726155454880ef103a0622050c0ad001600040088131033600540f6807704ba00f4472806300ba0b8c13485a50b720bcc09783f2812f002c0008027002204c40cd801505a201dc80f8f050476097413d80931faa406c8088fb10cca09440eb4093802204c403081dd03ce1e64472407f8002004414d83410c0501d6000875e804f00442b88001004602f42f98963019a05f40138b3f0531009e0008027024e1bfa013c0110ae2000401180bd0be62594348802707321c8a013c0ad0002008c36080110ae202f42f989650d2219044b3895b256e009c103405b815a00043204059800205c2011c2890b5e20342ef843b0601000600881310016066c0058001066a177c011816d05d210bc0c783330f6e1e9c159934905860e0c114815903a60754100402380020a2440b80590046009410881b70966191458888b7131e1ba435a877680b3084400080a50bbe0a2402c82bd0572102202cc0010512016440b9221270e0aa415d82430142076c00a83cd04f60df47fb8f871f423fe47fd88d7236225b2011c02300b6076c1ef405b80020a249c387b7244205a42dc85a7015202942ef8093046e08a40ed86d505da0e5a011c10100b200041448011026208440d28531036e005413d80230dca082202cc0010bbe0a248c8867d07b606642d382b326923f7c351834f04523f02000c00100b2016a034cad900fd016e056826d02d216e4160800b002202a40db8211002a003c75b854901fa01dc0f6805b18120b8c0ed80c280b73c1c13d82e3080e080a02cc00b002204c40cd401f801e07b407e8eb6800302b400f80110ae224742f98963019a000402c8293199501660008bf8803f025c000c0590016007c6e0801f00b2000400887e112de242c3df8cc8803f0004008801f00d201c40d1401f8002004408e830f0016056c2b58cc104e6068c1e0815c802f08ac03a4001815a00041a980110262016c0f98339042206dc0d192110402018407087a501ce005c28c8101003e239410d876d070a3cb456c829f0392076421d8475076d039e0f98339042206dc0d192110402018429840e181ce14c2013c1a303e60ce410881b70402018490886d3073e039c23e810f0f9a1f2c213802680b7000402c8d0680030044098800b063e0004108819b0f5900060f9832304224844000405980b605dc3eb80e100221f844b7890b062a002c02c827308de0fa202cc05902ee016c07080ff056e2de207fc0110fc2259c4ad896311c60c542bb811d28ae03dc07f806881c304ec02d87d70022002c0708117038607345c241178f8a004408e8315070a2c4c1dd84f31202077c471942107e903860bb87d7001609145cc405b8016370c0bb8d09015a088c0708177281600442bb891d0be6259c4ad87e5022e18ec6dc80110aee17cc4b3889910da01cc4b7890b12c6178c286805b030e06a42479452844702b43be40e1815a00442bb891d0be6259c4ad8177062a03848ed835e8353238c0088315023a1f141dd893707c905de3eb813b00b2084418f856682b7002c6d740598276004402c817702b601dc0ef821106c105de05680ef00220c542bb81310016066c46c891d1a2a17cc224807712c62f4449d85cf002a14fc1298bdd049a4b2a02cc0ef00220c5402c80ad0022002c46c891d0de611245ce4059815a03bc00883150fae04c4005923103360ab402c8503172d04ee0088071062a05dc077813b0016370c0adc011062a03bc0ad4177815a01c400883150aee1f5c0058177115224742f9881f12ce2f944ad8899248a21b48ed8483173905de00881310016066c038831500b205dc3f0806912ce256c44c82470a82476c22e878b0aaa2e5a0bbc0ad001605da0adc0ad0fae0044005813b24620ab209dc0ad0022247468a411780220c5493d85e10a65038600880771132119c37885d502750376089800f1c95010e056800b11ca07b406e805d0879008e10880a9036e117a008c043002206a408b80e102de0fdc083802281c303840ad800b299633020d4c0ad001622c20adc00b17dd045e056800b012e0cd445840978016370a011d3930a610046021801101c2002c04b80230b8a0adc08b846108f2264c4b18965019a) (q (ReplayFast.packedGroup 6 0xb141ac878b044203a405a401988f2008400c812d003e00dc04d82c90782303a01bc0370bb6034a01bc01f0042006401b8325181d007e0108019003e0eec09682c907b2020200fc01905a2007c1f883d90335015620b908e8043037c00fc027021611e40408019078604b4187838b07d2007c4808ecf112606ec073401980320084040810b01bd008608b8019010200848da80d30aca04a40a3812d08f2162c3e7832f020e1ebc73a8055027e0382093c209004d03862ef85ed235616bc03586d70b16273c341825280430064093809b004211e2057c163077e0762010c10b01c204a42958107015e4dec01b896f00e2221ca758c0e8033006423c80210432049c070852b049e034c2b885f712ca1a441cc8135006d0866056811703a302fc19187af0ef6273c10c81d1063a17342d7402188f2045c705801e8003008400040c1818200020d7c1af000109062658000835706ac00041cf84820002056c0ad039e000213bc001015a116213ac35d000109ce228800081d703ac00041a7815a069a136c44700010996056848081db02b40764007800e0002130c65d0001095612a800084bf2c0c000425d883e000212dc573000106560568194837b06f40004257815a50ea129c4c30001064e0c98000815f02b40574145828a0002128c0ad1151093e056891c848f02b44584245815a184211dc569000108ce0568f42845b02b41574225815a0c22111c0ad05f5086e1708000842309940004209815a0eba102c0ad046508061d5800083e7000405683a683db104400041eb9a4e00020f3c36f0001077e5b7800083bb0004056836a83b30e5400041d786d200020eac5390001074e05691ac839b3a1c0004191832200020e5c0ad068600020e4c0ad0925070ea8480008367000405682dc83531bec00041a39d1200020c3c0ad05aa00020bbc0ad205d05c605682cd000105ae00080ad0bf105a605682cb0001059e05686ca82bb431c000415b8b7e00020acd4bf0001053696f80008297166c000413d800202b46e7413ba79e000209cd183000104ce0d98000825f529c000412d84f20002093c0ad19dd045e0568cf082231b84000410f8db60002080c73f000103fe371800081eb02b43ce800081e702b48e940e7815a3622070c0ad1b21037e0568d9281a702b46c640c3815a1c5205ec0ad179502de056871281431d0c000409b815a2d1204bc7450001024e13a800080ff09dc000407582d60002039c0df000101ae096800080cf02b455340638e8e000202ec0ad18e1016e0568b0480b302b46514037815a2f42013c0ad17a5006605680190295008e0568b7e803302b40008019017e01dc2c185630a9209e400f8d930bee289c4b18969016224ec4cf827f09a6362427584e70f5e1c5c98686f6803f02b46cd4019815a366c76780ad0bbe364c5538cf1065a1ebc0a6869b139d00464ef80008017471c000c001002204c4005819b00b2008c2b8801904da16e4a23896f110e0054007801f1d6e094c2a4807701a602c417181db00d5006600080110262002c0cd82c0800302b402c80110262002c0cd80190f16000401b87150722088400a825300ea02b400080370e2a0e4402d80270772004402c81310016066c00c878b10ce088400a82530e0239742b88023288e259434889631276238c2e28a1d196e507496581330272097c29e839905ce0f5a02dc0ad0046000401b871500220164098800b033600643c5839110ce088400a82530e02397436e848f0976108c07980f10a1a1cd43978571288e258c49d89650b8a178c40383ef06a21f8c0b3805b143a507496580730cda14f428792be80b702b4008805900321e2c000803707221c5411081310016066c00a825300e900de02c80110ae2008ca238963019a000401b816306822cfc4038a7f0166127c00c878b00b2008c2e280110ae2511c4b2889d1036178c25d83eb0c861aec2528380806f02b402c80110ae2008ca238963019a00643c58001006e0ee452b860f0b2222240b0842b017602dc02d84b70022016400c878b0976103c43381310016066c0008221002a0e1c12988f70e9203d202dc01100b215c4011944712c6033401b83b9111202ec000849e806f000437f80ad00021904013c01100b200643c581310016066c43380ef0b4e100c15482b1079e12ec1778221084600542988253019601d40278f35143a00dc79e4023802204c4005819b00b200643c5800100b6264c011896312ce25bc00a80cd1276221c013873d0e820a6c2d08867097603c411080ef01e6108c129860300fe294478b93c5060e116c99c8e5d05d20ee403981610d6e19b429e82a3086e4afa013c05900b6264c4b3895b066a009c052805900b6008c00c878b0002017439583910442285405481df005a084437285bc80bb0164008805b1326258c06681310016066c00a802300321e2c000805d011e0d0437f82f50442094a02ec00b0bbe004402c81310336016c00a85c302da063c1d082bf047609ec077881d00e216f4199402380460004360404381fa392a01ec52b0dfd009e00c878b0002004410391430e45007e056800b003d008e3dc80198016006400080888033008c0008011017a009c03b80190bb200f468a870f039500f600c81b7061a044c1674019836e00640118027012e004403b80010ae202f42f989671132) (ReplayFast.packedGroup 6 0x6411285ed00861b0400c86d7040e08942b7945b12ca24c42f680430532020c2e1808b010217ac11f84af091a089c1bf8e171c6a16ac718864927fd008e2f68022811708942f6806b0032081c112856f28b6259414c80830b86022c0b185e70ab6023c00a81991c660d341a4800f125a3f0480184a51ca24062045c019040e0a64085808b03ea15bc392860d08a600641038299205a0872045c08b0032081c14c810b03ea170ca2f8967124a2594348902d00861d3c22080690b421c6c195823a8117006414c810b03ea081c81684ef08821bfc971808b01de169a045c0190bbe06a43c581ac808302ec03f8b3f0792229c0208071133e1e1c3418062810302042f6822481031c1400c80891326258c49d827502f901662c484d900b101a600c83c707fe264a033c4010f5616ba02ec0ad0f0a09da02dc277025e425a02cc0a7001e121a02bc89d138e01a2011c0ad002900661068023003101162c48264804f0c5444b4023804e0114083802300ae027c23c405780b6015c02c805c80af015c06f405b80ae037c2e2897904fd011602280570335016610689eb12de221c2254057804e11e410680230152160c09680570f9e0c8c0ba821706620ee402c827f00ce02ec14a80410c461894038832702850166085808080af09fc0858081041a530c187811680470264022819b00ae08341c2810b017a17140f683bd0045015e106838500ae042c05794cb00b1015e10680572996016a02bc20d025a09f2022c045102e005400780ad00e6015c8014045841a022c0224099841a022e0938385052d011623c85d3041a0ba4077808b025a0264069856b004e019c0228117061e34bc1e190a4813315e406e8318811711e404083f70461015e0db805680eb058c1e4819080d301cc3fb404d9bee03d2021c04300ea205c091806901fe4324096816920f9010e021804d1b81010e0348311062a01d4026802f011608cc40b81231732041c0db819708160e14021824881170134034802f06220c540d78233032e2e62034c089009b01a40ef8069011601344c98963019a2cfc0c6404d80d2201c0458075102e048c2e580ff28be259444e93a7103640b407f8817002a40644a4800f03660134801826d1fd205ac7d44069811601d440b81230132028407f881702da40b40618e391fd6005480c800f018e033c2ec81ab00d1033e37e817106260f8c33840c78c7a05c44d98107019d028610380998142026466440a18132022c4c98965113a258c06685cb01fe0284683829321722d842cf89c705ad02862e5897881330adc045c5cb0142517c4b2889d00ea03fc40b808b100e052c40d878b0312176408981668117172c050945f12ce256c4b286910ade026417980c71ee2022a063c0a10ade026440b812300ea0bcc07f812d04a61a0c0a287170f1606f44a490c9218a05740cd800f00d208e420540a19992026604c815b00fe172c07f899312ca25a4498899f0142018c38b8da5196e168c25780b124d2123424240998b96517c4b2889d0d220a642e5856f029603dc045cb9f07f20e640898be680eb172c18680990116024c063824728be25bc485807507d1031e123809901160c345fb8093078a29b204cc0ff102e048c1da8099040e1bfc061c5cb28be259407f91e68133205c00b8098816f04b403f817c8133044c02181772231022e660830d0b9604b42fa896f12160fa419c8075863e11ba034d2b51d1e02b407e4029889a06ec1334017802e07e400b864f06720d4c15e82bb055200a409180690f52176403a8e51013206aa03ac2430086082c120406980520aec15e80170c9e0ce465687bd03fa0cdc28b868903360294327812306a623ac0e08201002900a615d82a9057a0d4c00b864f0d060ce43c5830d0ba601a43158171195a1ef4121826d03fa07a418f85170d121e0405480a50f0602d410280c705d2022c30387d900520d1c2f7810b0bda034403a812d222e187c79c8ef30c8a16b203ac22300ea0a6c21c839107ae038406140759c3e22944ad85330e0e02dc23b858480d3005c19c82fd043e01d44d44017857a0ce400b812306a60aec15480ed00d219540b880f50d8a1b1c728817b01330ad404a40698246090c04c813300d2010c65640ed802e0ce409182bb05520c7c11481e1012a2b64091809502da092c21f83f30b6e00340768277015a010c2268cad04aa13b2076cf7d208241cc4629056808702b40078042802f17a419c80170caa05c407a86c50d8e144c004813e802f0ce400b81f701da029418f82bb034d03b605285d30bd205b417281ab00ea02640768069001e12847558009195a0952034d1192136040488a4017863e0aa415d833900d2051c1148016828f17a42e9816d0356080c121807504360262034c0a5063e0aa415d85d30bd20ce40348173028e069c0d5c65502e2144c0ee41a78356090a0a3c22915b201d404a4069863e0aa415d8339027e18ac0b88777045201a209fc2fd001e0c62076ce8d1daa040476f4037815a00da073c65501e903863e281d4816b06ec07640218f0606ec010409ba136410479881e51406415a02ad0790a3e0de201bc277001e11343e14021889a069a00fc019132625bc4858963019a17b4168812d00d60084164826107d20c3400f822b00a900861688328803f0b448ee8ae7020e46d40db841517c6)))) (q (q (ReplayFast.packedGroup 6 0x195c09685eb05a61764051817902e61b3c0f9882921350096003803d003200ac00a812d0bce00941bc9091204e103c325819d007600e4728905902f23e340d888ad116622d48df888f11f221c41c683bf02c60d5c0a080b30a8e084c08f8491111a228c45387e3110610a485780fa8073001c01e812d004a409c7418379002a17ac014d095048602940bc817302fe3e344b688b311f20dec1c64025805208f4012402f807a001c1dc83bf0746332a012c019005600bc31a82eb0c620094059810f045209640238212805f0054015802f207a3dbc88580b30032043c0bc82291f2e41bca52896c805f00ac01c8007071a23dc47991af237e06c40174039807a00ac1df81db1ed240e487b80b3036222b48df82291bf641a2014c03d016204b401483bf02c60502014c03d002a003401580390c6a0bac22b83c300520b6403681e506ee014c71681b0805300f400c8015001a115c1e182eb0c6a02c4096807103ee0364155887d1102033444c902d03f6006401d81b11166223c476831b0262046c53f819b02be00a420e80f9240100e6003803d002a0034015838d11ee23cc8d791bf005e06c4877803907ba07dc85f403983622794792402f881a08a44b99024805700f40038015078a00bc015803f00720104006903921de132422b4041807a001c0968379212213248134039807a0f1400a8039001a07c40f782de807300f401f8015025a42442079113014a05e411f8a21045e05840af80c51f1a42548239059009e00e40cf83a4807f00f40b19112805700f401783c501763da4015803d025a3d640f881ef08e500ae0ed802a805f106c01e80192226112c2c9859d0d4100ae01e8007025a3d647a8863100560e340fd88f715e23dd2015c0070c623d44774838d00664b02003c03d0032205c07f80070bd200bc049802b0ba6010c0b6803f001e42547418186807f006401e804302da001c2e9802f0056024c2f480ff102e00fc84a8e832122470c0e580e71d1e0104014841d17ce02ec1e28a370115010601e802b007e00bc04980cb0a463d6201fc019005e056c01f80cb17be00f4015802f000e142c28e403f803200f4021816d000e174c015802f012617a407f8817037600fc2fe8601294607cc8498e8d083a470c0e5811517ce302428e403f803200f4021816d000e174c015802f012617a407f88171fa2386c8e181dd039610840f380070ba6010c174810b005600bc604803f00c209a2015c019011e03fc11e8237008200bc003815b00ae00ac0438179009a374c7f48bd50376442a02bc019047a001c04780ff0212032c2918f48809b00f400c8229047a0104017809301fe015c0bc804d0f16271443f8088811f006411e804101fe023c0bc80991cce013204cc08f02f2001c0208dd317ce00f400c8007008200bc07f85cb0131023e00380411d5600f400c8041047a03fc800841d000e00bc2e5808f013303ac045408f8032010411e80ff200210745f3408b82163aac5aa402b803200f4017800701fe02ec1e2802b001a032c0dd90f6808300f400c8041083600bc04980ff047a08a42568057127224c444380899336035c131814c8083001c0078319050a04da017c03d0032001c07f8041035e02240bc812d294608dc114808700ae022c43f8931138a12b43c5841b1d1e1b4c026802e811700f409680db01ae0b6c4f24089803200f407f8041035e04b47e89007046e08a40078fa51f7e400401d9413115a46fc720820f0d4e4052043c019000e03fc8228601207d015e00c800701fe41d43009070809b00f400c80070ba606bc07f82e91f3218042cb4041902e06cc020804c805f006400385ed170600bc65c404d847a00f40038057025a013432b865907360e1404488ad237e022c7208e51010d022e00390a10c02425a044c0070112180484881b1204d022684981b12051021e730800680af00f4003804d0cae196440b812d02d239441d88fcb1f6a3f4c7ce8385013a06c2026c043102e03d40b681b30c5e1b240da4043803200f4096838502960014a5e40078086205c0034043902e01cc00c803d070a010c0b680570676021c00c803d01fe205c1158329220a0c5c0264087807a015c1c2819680af006401e812d01fe066c02b408185ee08aa02bc6f920310106361800a807b0064020810b0079010614c801900ae05f404586c102b61c1407f855b011e01d40204057803200f6043803d04e2026407f8089132625a44cf80630d06020419c808f100e170c02b896481331b04043c0870111022e277839d010100f601e808f010205f404580891076076c09d8298810f00642e1817d011e02041ec855b13120a6201ec019011e02043608807067200f404480730a561bfc0c9913f0f16259436987f70d2203bc478833c807b020401e80190216156c360808f100e03fc0be856b02b61c1404c878b010e107402082988133020404c86d2815f02b419e8036814f02e40bc81568143264c00c409f80e6426a04cc01901de05e42608108811f00640458089053202a4085855b011e1b042e580ff010205f40e1836307720f2c10b8722811f022c04081550111022e0be8019132625bc44381c30531020600c8299040e022c112856f0106516c4b2896f0d22221c040808f0bbe0afc18080ef00461e2c0e189190f1e127a047c019044a17b402186c08103) (q (ReplayFast.packedGroup 6 0x1c5bc4003820e000c011810d002a053c01940158216000c011801502ae162c2c4800503b602b403590fa804700e42fa896f121602dc186801706420df200ac54d029204340194003807217d44b7890b016e042c0528015000602b42c480230aa6157c094837d002e0c3426c810d020a0542011c10b002a02b42c480b7020e054c0388086801b00340128029005e00ec0348c7d001200ec08380230f5e076c1854023807602844b180cd0096008c2c483452411008e05680230002013c055403b80120a2c01d803d80b200242c5818f016e02844b7890b002e0c34019403b8012177c0038c7901060b1a019c0b701520294092808700e2029a017cb0f00530094050896f110e070a012c00d00520114012812f0422330403f80bb04ee016c065860b1ed100ae108812f03b609dc87c4025848e00940004029801a2d6a012c0ad09b202ba006c009001a20ec1c78008801b17b40858244801706ec0004009801a002400580ad0002032c03180731ef9002e004802500ee00a4a75800a805321f4066806500150026014800900ae04bc0658063095100960858024805301cc017802b007a002413b81b70076415c88c8029208209c458888b510f204bc88d80c1038e07e404d8f31218a00d4019805300f100ee00482771baa018c7be402f8056002413b8657027a015c88d402b807a08f40048277007a06dc820910d007609247658ec704e2446401f802b045241cc0d888ad1166472c8df88f9005e0d5c1aa891b10fa266402a807103c603546db905680ab09c4293868303ca025c6c59056807b002405b8277013d009e013803c803f015401e4007800e007c01e4011802200f200cc2750031021e2d18018810309cc01e406f88620062036c13500790196149803c80c7001c1264061929e00f202cc3290079015e00381ea80a3133c00c404fa05a0062026d19f0079012e565803c8093012c00c404783460062022cf610079010e0ac80188083107400c403f894a006201cc5c3003100de18a803c806b0c3c01e402f800e0e32015c4a7003100a60888018804b001c5b14021877a00f200bc3e90079003e188803c801b001c665400b800e2fe2004c03d001a0004007812d0376008409190930012002c7eb81791f1e09ac00b81b721460f44814400b800206ec0054021801200040dd8037001701c400c8007007a04b4005400d800200240dd844d046e08a401e80070032003c096805903360034038803704ba048c12884192006404c71b8e331f523f042e18993196e04442078035094a3fa44c1896312de014404688ad030a46fc0d08215023203c40b2835101c9003600c8007007a04b401485a301b62d6465f837310f9002e2d18dc2801300f400c800700021a0c09681bb089a0024114833d054209bc3b982510b8617d465b85a312d2267c09c85b9093a2fe400380190176331c51c802f205a3ff40ed82348013001c0048001030206ec19e812304a206fc4754009807a00640038001025a06ec0588cb7067a0942000c007007a0024096800d089a009406481370f0605e4054800b141a0004010802b2372074c5f2826503f6230a010c001001a00940648c090f0d000601e8019000e00240058a0d001a0094064813702f21e0c2e987b5089a04b42f5849b08f61c5c2d8848d093a00843c3826700e2106c0db80db10fe24c425585c717ca46e41418017039e0004116853101d20b12010c007007a0094004800b15d20324006813702f211340968683012e268c4ce888512b6036c03881030766074c5fa878b062a14ca005c00d004a03240108039093611ec33a849d001500e601e800d004a03240108683026e05e409680b101ae221c4d2809700c61c5c36b82f90dee00ac33981f9034900ae01e864f001a0094064812d0d0602c406b8887134a025c38b82f9093a029405487830bd6302405a806501890096006844d0b12009426c8432805300f40038019025a00a2012c00d089a009402484d9008900a62d18bec804b00f400380192452042c0968009004a28345f680170b4601c403740258f1e00360068025015200a414280e3245100a601e8019000e00340838e5f001206dc085812d00522f8420e86351f2e424481e8229047a41bc885896d116623e41c6834903b643ba014c03d0032003472f81b7021604b42e185f5196e168c4b28969016201c4348899f00521074377910d067601aa014c03d001a041c012812d00120cdc1ec937f17c613ac38b825e804b0034004803d0032001c085812d141a2fb42d18071024a00944868be4804b0064003810b17da041c1d68220801b0024064800d1d9e00940148bf6802728540b6829102ea0a740548389002500a601e85ed039a0ee40ca82a7065100962f68244801b001c5fc8009836e002411e8028801300f400a8029004a00ac096803902f200bc00485b7008202c4006814102c2010a004c03d005600e4017801502f200a4012812d001200fc058800d0282058c1f6403f893600fc2754009807a00542f58039025a00ac01786b3001205cc01284dd008e060c1f6804d01460202026c04903ce03ca023c03d025a00ac01c802f002a05e40b181410166076c021d0f720d240e47ca88b912d9010623d84e7007f0a3c14285490cb646e201cc2290053001c01e8025002a04b42f583791d06409c0148e51007a) (ReplayFast.packedGroup 4 0x1a006c5ed000f000c0078007001a020400c400d8006003c00680351a0500360018007001e0df405b80171202033402680151709001e004800705220f4c1b38009031e001c1d483d3080a00741438339001900761938006801b0024001800d000e0f4c202818f0bbe0a4403387af096205b4054818b0242151405f81b900ba01dc0008f15003a095a00ac00300fe005c48080cd0a4a2fba003c2470012000c00a800f000e00660368b9e802b003405b806b03360052007c00d001202dc064819b015a003c00a81d100d5005600486f905fd003e006819b014a032405681db000a3ff4712806b03ae017419680af00be04ac1818085005900360988003800600345754003801a0024001810b236a2f8400c800117ae003c03884d900620142007c0090006042c8da8be1002a2e6400c800117ae0084001810b0b1616245f58041088a003c3e2825a8043042c0018a07020e04948a040198216000c5038125021602b42c484d9020e450200ac10b0006281c0838a15002a02b42c4830500fa14c200ac0090516042c0018b850042000401540038012000c148818f007217d44b1893b016e177c00a8019236a0a2c083816f0a6204940e48087224601c4058937b000e2e5c5ca806f08aa162424393d103d200ca00ac00900060a2c0048003007a))) (q (ReplayFast.packedGroup 3 0x2dc5fb8037004e007c08e831f173d006600483d50012006415380588003002400d800105220e8c2018e5105520db2000c01b0002006418f837c800308f400380090006006c00e883b061a02dc0028017063e078448080cd009a00043c580150aee01845cf40018012001c0db8005016e4e1c30084c50452000403d90f7207241a40ff9052803b08f4004801b07b608a415480948037001c05b801d0036519c31c801f0452071200fc007000a3f8a00ec009000e02dc1d182bf1ca208a417f8601003d006e001800f006e005200cc007016e024200ac00519922fdc00180070236058c03a804700163692007c0090036) (q (ReplayFast.packedGroup 2 0x345ef8b8d0a46010a006c009000e000c0028155009200041dc80b7001a005c48084c5019a01dc444800b01550036186822b0012063c009400583b60006000800d000a05e47fe4005800a0062006c009000e003400c883b032a002400180071076006400d80110029006e00480070006006441d800101de) (ReplayFast.packedGroup 1 0x240018005031e0034000830d006e00d40078013173500060038003016e00041dc8017098a01dc00589011276)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40457 : (runProg 6 (evenMask 217) (s40457,get4 s40457 0) p40457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h63 h64 h70 h78 h79 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3105,(R Z7379 u16 16),(R u1 Z3 1)⟩,⟨(R u84 Z1037 84),(R Z4220 u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1670,(R (R Z5422 u22 22) u87 87),Z1670,Z1670⟩,⟨Z2481,Z6152,Z2481,Z2481⟩⟩,⟨⟨(R u84 Z181 84),Z3394,(R Z7654 u40 40),(R u84 Z181 84)⟩,⟨Z1242,Z4576,Z1242,Z1242⟩,⟨Z1884,(R Z5534 u87 87),Z1884,Z1884⟩,⟨Z2626,Z6468,Z2626,Z2626⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3614,(R Z7811 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1404,(R (R (R Z4965 u22 22) u63 63) u127 127),Z1404,Z1404⟩,⟨Z2092,Z5700,Z2092,Z2092⟩,⟨Z2774,(R Z6775 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u78 Z713 78),Z3797,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1518,(R (R Z5228 u79 79) u87 87),Z1518,Z1518⟩,⟨(R u107 Z2273 107),(R (R Z5813 u63 63) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2924 113),(R Z7169 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3184 u64 64),Z7414,(R u65 Z26 65)⟩,⟨(R Z1091 u87 87),(R Z4340 u22 22),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1746,(R Z5450 u22 22),Z1746,Z1746⟩,⟨(R u113 Z2510 113),(R Z6258 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3460,(R Z7686 u64 64),(R u65 Z237 65)⟩,⟨Z1306,Z4632,Z1306,Z1306⟩,⟨Z1939,(R Z5559 u87 87),Z1939,Z1939⟩,⟨Z2666,Z6576,Z2666,Z2666⟩⟩,⟨⟨(R u43 Z530 43),Z3652,(R Z7847 u64 64),(R u43 Z530 43)⟩,⟨(R u90 Z1442 90),Z5003,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2177,Z5729,Z2177,Z2177⟩,⟨(R Z2809 u63 63),(R Z6857 u40 40),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3830,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1554,(R Z5258 u79 79),Z1554,Z1554⟩,⟨(R u45 Z2312 45),(R (R Z5846 u63 63) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2972 u26 26),(R Z7299 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3305,(R (R Z7478 u40 40) u64 64),(R u65 Z64 65)⟩,⟨(R u70 Z1141 70),(R (R (R Z4420 u63 63) u87 87) u127 127),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1782,(R Z5478 u22 22),Z1782,Z1782⟩,⟨(R u49 Z2527 49),Z6316,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z320,Z3506,Z7752,Z320⟩,⟨(R u90 Z1351 90),Z4704,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u70 Z1984 70),(R (R (R Z5580 u63 63) u87 87) u127 127),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u49 Z2700 49),Z6648,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z589,Z3684,Z589,Z589⟩,⟨Z1458,Z5031,Z1458,Z1458⟩,⟨(R u43 Z2224 43),(R (R Z5752 u63 63) u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7060 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z936,Z3862,Z936,Z936⟩,⟨Z1577,(R Z5280 u79 79),Z1577,Z1577⟩,⟨(R u45 Z2330 45),(R (R Z5867 u63 63) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3002 43),(R (R Z7331 u16 16) u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3321,(R Z7596 u64 64),(R u65 Z117 65)⟩,⟨Z1163,Z4524,Z1163,Z1163⟩,⟨Z1851,(R Z5501 u22 22),Z1851,Z1851⟩,⟨Z2574,(R Z6400 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z411 1),Z3561,Z7787,(R u1 Z411 1)⟩,⟨Z1382,(R Z4927 u79 79),Z1382,Z1382⟩,⟨Z2038,Z5666,Z2038,Z2038⟩,⟨Z2746,(R Z6700 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u45 Z633 45),Z3756,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1492,(R (R Z5055 u63 63) u127 127),Z1492,Z1492⟩,⟨(R u107 Z2241 107),(R (R Z5782 u63 63) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2879,(R Z7136 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u84 Z1020 84),Z4092,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1630,(R Z5298 u79 79),Z1630,Z1630⟩,⟨Z2382,(R Z6007 u40 40),Z2382,Z2382⟩,⟨(R Z3073 u64 64),(R Z7353 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3125 45),(R (R Z7385 u16 16) u40 40),(R u1 Z9 1)⟩,⟨(R u84 Z1041 84),(R Z4236 u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1674,(R (R Z5426 u22 22) u87 87),Z1674,Z1674⟩,⟨Z2485,Z6184,Z2485,Z2485⟩⟩,⟨⟨(R Z189 u72 72),Z3410,Z7662,(R Z189 u72 72)⟩,⟨(R Z1275 u26 26),Z4584,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1888,(R Z5540 u87 87),Z1888,Z1888⟩,⟨(R Z2650 u20 20),Z6484,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u78 Z498 78),Z3618,(R Z7816 u64 64),(R u78 Z498 78)⟩,⟨Z1410,(R Z4975 u87 87),Z1410,Z1410⟩,⟨(R Z2100 u72 72),(R (R Z5707 u63 63) u127 127),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2780,(R Z6787 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R Z746 u16 16),Z3811,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z5232 u79 79) u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 Z2277 107),(R (R Z5822 u63 63) u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2942,(R Z7184 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3195,(R Z7433 u64 64),(R u65 Z30 65)⟩,⟨(R u70 Z1124 70),(R Z4359 u22 22),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1755,(R Z5454 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R (R Z6270 u16 16) u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3465,Z7708,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1337 90),(R (R Z4648 u63 63) u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z1964 u40 40),(R (R (R Z5565 u63 63) u87 87) u127 127),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u84 Z2670 84),Z6588,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u107 Z548 107),Z3658,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1446,Z5008,Z1446,Z1446⟩,⟨Z2203,Z5736,Z2203,Z2203⟩,⟨Z2819,(R Z6869 u40 40),Z2819,Z2819⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3837,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u90 Z1558 90),(R Z5265 u79 79),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2317 109),Z5853,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2982 90),(R (R Z7306 u16 16) u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3309,(R Z7511 u64 64),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1151,Z4496,Z1151,Z1151⟩,⟨(R u43 Z1801 43),(R Z5483 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2531 49),Z6336,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3524,(R Z7765 u64 64),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1356 90),Z4716,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u70 Z1989 70),(R (R (R Z5585 u63 63) u87 87) u127 127),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2714 113),(R (R Z6670 u40 40) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z597,Z3708,Z597,Z597⟩,⟨Z1468,Z5039,Z1468,Z1468⟩,⟨(R u107 Z2228 107),Z5763,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2867,(R Z7064 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z959 u20 20),Z3868,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1586,(R Z5285 u79 79),Z1586,Z1586⟩,⟨(R u45 Z2335 45),(R (R Z5872 u63 63) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u43 Z3019 43),(R Z7335 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,(R Z7606 u40 40),(R u65 Z127 65)⟩,⟨Z1167,Z4543,Z1167,Z1167⟩,⟨(R Z1862 u40 40),(R (R (R Z5507 u22 22) u63 63) u127 127),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2578 49),Z6424,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3581,(R Z7793 u64 64),(R u65 Z446 65)⟩,⟨Z1387,(R Z4935 u79 79),Z1387,Z1387⟩,⟨Z2046,(R (R Z5679 u63 63) u127 127),Z2046,Z2046⟩,⟨(R Z2756 u22 22),(R Z6742 u40 40),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3761,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1499,(R (R Z5212 u22 22) u79 79),Z1499,Z1499⟩,⟨(R u43 Z2245 43),(R (R Z5787 u63 63) u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2883,(R Z7146 u40 40),Z2883,Z2883⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4117 u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5303 u79 79),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6024,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3077 u64 64),(R Z7360 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3150 109),(R Z7390 u16 16),(R u1 Z18 1)⟩,⟨(R Z1064 u22 22),(R (R (R Z4249 u63 63) u79 79) u127 127),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R (R Z5430 u22 22) u63 63) u87 87) u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6212 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3418,(R Z7667 u40 40),(R u1 Z211 1)⟩,⟨(R u90 Z1281 90),Z4600,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u45 Z1898 45),(R Z5545 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2654 u20 20),Z6508,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u78 Z503 78),Z3633,(R Z7832 u64 64),(R u78 Z503 78)⟩,⟨Z1420,Z4991,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5716 u63 63) u127 127),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2784,(R Z6823 u40 40),Z2784,Z2784⟩⟩,⟨⟨Z750,Z3818,Z750,Z750⟩,⟨(R u90 Z1546 90),(R Z5248 u79 79),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2300 45),Z5830,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2952,Z7261,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3207,Z7453,(R u1 Z37 1)⟩,⟨Z1128,(R (R (R Z4367 u22 22) u63 63) u127 127),Z1128,Z1128⟩,⟨Z1771,(R Z5460 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2518 113),(R Z6286 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3491,(R Z7735 u40 40),Z300⟩,⟨(R u90 Z1342 90),Z4680,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R (R Z1969 u6 6) u40 40),(R Z5570 u87 87),(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨(R u84 Z2674 84),(R Z6599 u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z565,Z3672,Z565,Z565⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5015,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2212 43),Z5740,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z6873 u40 40) u64 64),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z3847,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5270 u79 79),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2322 109),Z5857,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2987 90),(R Z7318 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3313 u127 127),(R Z7538 u64 64),(R u1 Z89 1)⟩,⟨Z1155,(R (R Z4509 u63 63) u127 127),Z1155,Z1155⟩,⟨(R u107 Z1819 107),(R (R (R Z5493 u22 22) u63 63) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),Z6352,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3545,Z7772,(R u8 Z359 8)⟩,⟨Z1360,Z4722,Z1360,Z1360⟩,⟨(R Z2020 u40 40),Z5656,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u113 Z2725 113),Z6680,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z612,Z3716,Z612,Z612⟩,⟨Z1472,Z5044,Z1472,Z1472⟩,⟨(R u107 Z2233 107),(R (R Z5767 u63 63) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2871,(R Z7076 u40 40),Z2871,Z2871⟩⟩,⟨⟨(R u84 Z971 84),Z3878,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5290 u79 79),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2358 109),Z5976,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u107 Z3041 107),(R Z7339 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z141,Z3333,(R Z7619 u40 40),Z141⟩,⟨Z1201,(R (R Z4552 u63 63) u127 127),Z1201,Z1201⟩,⟨Z1869,(R Z5524 u87 87),Z1869,Z1869⟩,⟨(R u49 Z2590 49),Z6440,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z463,Z3593,Z7799,Z463⟩,⟨Z1393,(R Z4955 u22 22),Z1393,Z1393⟩,⟨Z2077,(R (R Z5686 u63 63) u127 127),Z2077,Z2077⟩,⟨Z2762,(R Z6765 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u109 Z664 109),Z3765,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1506,(R (R Z5217 u22 22) u79 79),Z1506,Z1506⟩,⟨(R u43 Z2249 43),(R (R Z5795 u63 63) u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2888,Z7156,Z2888,Z2888⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4196 u22 22) u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1658,(R Z5308 u79 79),Z1658,Z1658⟩,⟨(R (R Z2457 u16 16) u40 40),Z6120,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3091,(R Z7366 u16 16),Z3091,Z3091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3176,(R (R Z7394 u16 16) u64 64),(R u65 Z22 65)⟩,⟨Z1077,(R Z4322 u22 22),Z1077,Z1077⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5446 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6236 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3434,(R Z7676 u40 40),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1287 90),Z4616,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 Z1918 109),(R Z5549 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2662,Z6552,Z2662,Z2662⟩⟩,⟨⟨(R u43 Z516 43),Z3641,(R (R Z7839 u40 40) u64 64),(R u43 Z516 43)⟩,⟨(R (R Z1435 u20 20) u26 26),Z4997,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5724 u63 63) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2790,(R Z6850 u40 40),Z2790,Z2790⟩⟩,⟨⟨Z822,Z3826,Z822,Z822⟩,⟨(R u90 Z1550 90),(R Z5253 u79 79),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2308 45),(R (R Z5836 u63 63) u127 127),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2963,(R Z7279 u40 40),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3301,(R Z7462 u40 40),(R u1 Z44 1)⟩,⟨Z1134,(R Z4414 u87 87),Z1134,Z1134⟩,⟨Z1778,(R (R (R Z5472 u22 22) u63 63) u127 127),Z1778,Z1778⟩,⟨(R u49 Z2523 49),(R (R Z6292 u16 16) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z306 8),Z3498,Z7741,(R u8 Z306 8)⟩,⟨(R u90 Z1347 90),(R (R Z4692 u63 63) u127 127),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u70 Z1979 70),(R Z5574 u87 87),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u49 Z2686 49),Z6620,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z579,Z3679,Z579,Z579⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5026,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2217 43),Z5747,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2841,(R Z7056 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u84 Z922 84),Z3858,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1572,(R Z5274 u79 79),Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u90 Z2991 90),(R Z7323 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3317,(R Z7572 u40 40),(R u1 Z101 1)⟩,⟨Z1159,Z4520,Z1159,Z1159⟩,⟨Z1837,(R Z5497 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6372,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3555,(R Z7781 u64 64),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1369,(R (R Z4730 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2029,Z5660,Z2029,Z2029⟩,⟨Z2736,Z6692,Z2736,Z2736⟩⟩,⟨⟨Z616,Z3724,Z616,Z616⟩,⟨Z1477,Z5049,Z1477,Z1477⟩,⟨(R u107 Z2237 107),Z5777,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2875,(R Z7112 u40 40),Z2875,Z2875⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4064 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R Z5294 u79 79),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5996,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3056,(R Z7344 u16 16),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3357,(R Z7646 u40 40),(R Z165 u20 20)⟩,⟨(R u8 Z1221 8),Z4561,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1878,(R Z5529 u87 87),Z1878,Z1878⟩,⟨(R u113 Z2604 113),Z6456,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3602,(R Z7805 u40 40),(R (R Z484 u14 14) u26 26)⟩,⟨Z1399,(R Z4960 u22 22),Z1399,Z1399⟩,⟨Z2083,Z5694,Z2083,Z2083⟩,⟨Z2769,(R Z6771 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z3774,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1514,(R (R Z5223 u79 79) u87 87),Z1514,Z1514⟩,⟨(R u107 Z2269 107),(R (R Z5806 u63 63) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2893,(R Z7160 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4213 u79 79),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1663,(R (R (R Z5312 u63 63) u79 79) u127 127),Z1663,Z1663⟩,⟨Z2476,Z6136,Z2476,Z2476⟩,⟨Z3101,(R Z7373 u16 16),Z3101,Z3101⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3111 45),(R (R Z7382 u16 16) u64 64),(R u1 Z4 1)⟩,⟨(R u84 Z1038 84),(R Z4224 u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1671,(R (R Z5423 u22 22) u87 87),Z1671,Z1671⟩,⟨Z2482,Z6156,Z2482,Z2482⟩⟩,⟨⟨Z182,Z3395,Z7656,Z182⟩,⟨(R u84 Z1245 84),Z4581,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1885,(R Z5536 u87 87),Z1885,Z1885⟩,⟨Z2628,(R Z6470 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R u78 Z492 78),Z3615,Z7812,(R u78 Z492 78)⟩,⟨Z1407,(R Z4968 u87 87),Z1407,Z1407⟩,⟨(R Z2097 u72 72),(R (R Z5701 u63 63) u127 127),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2775,(R Z6776 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3799,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1519,(R (R Z5229 u79 79) u87 87),Z1519,Z1519⟩,⟨(R u107 Z2274 107),Z5814,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u113 Z2928 113),(R Z7171 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3185,Z7415,(R u65 Z27 65)⟩,⟨Z1093,(R Z4352 u22 22),Z1093,Z1093⟩,⟨Z1748,(R Z5451 u22 22),Z1748,Z1748⟩,⟨(R u113 Z2511 113),(R Z6260 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3462,(R Z7687 u64 64),(R u65 Z239 65)⟩,⟨(R u90 Z1334 90),Z4640,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z1943,(R Z5561 u87 87),Z1943,Z1943⟩,⟨(R u84 Z2667 84),(R Z6580 u40 40),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u43 Z531 43),Z3653,(R Z7848 u64 64),(R u43 Z531 43)⟩,⟨(R u90 Z1443 90),Z5004,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2178,Z5730,Z2178,Z2178⟩,⟨Z2810,(R Z6862 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3831,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u78 Z1555 78),(R Z5260 u79 79),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2313 109),(R (R Z5849 u63 63) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2973,(R (R Z7301 u16 16) u40 40),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3306,(R Z7482 u64 64),(R u65 Z65 65)⟩,⟨Z1143,Z4470,Z1143,Z1143⟩,⟨Z1784,(R Z5479 u22 22),Z1784,Z1784⟩,⟨(R u49 Z2528 49),Z6320,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z326,Z3517,(R Z7753 u64 64),Z326⟩,⟨(R u90 Z1353 90),(R (R Z4706 u63 63) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u70 Z1985 70),(R Z5581 u87 87),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2708 113),(R Z6660 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3686,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u84 Z1459 84),Z5032,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u43 Z2225 43),Z5758,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7061 u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z954,Z3863,Z954,Z954⟩,⟨Z1578,(R Z5282 u79 79),Z1578,Z1578⟩,⟨(R u45 Z2331 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3007 43),(R Z7332 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3322,(R Z7599 u40 40),(R u65 Z118 65)⟩,⟨Z1164,Z4532,Z1164,Z1164⟩,⟨Z1853,(R (R (R Z5502 u22 22) u63 63) u127 127),Z1853,Z1853⟩,⟨Z2575,Z6404,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z414 1),Z3572,(R Z7790 u64 64),(R u1 Z414 1)⟩,⟨Z1383,(R Z4930 u79 79),Z1383,Z1383⟩,⟨Z2041,Z5670,Z2041,Z2041⟩,⟨Z2748,(R Z6706 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u45 Z634 45),Z3758,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1493,(R (R Z5056 u63 63) u127 127),Z1493,Z1493⟩,⟨Z2242,Z5783,Z2242,Z2242⟩,⟨Z2880,(R Z7139 u40 40),Z2880,Z2880⟩⟩,⟨⟨(R u84 Z1021 84),Z4100,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1636,(R Z5300 u79 79),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6008 u40 40),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3074 u64 64),(R Z7354 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 Z3137 109),(R (R Z7386 u16 16) u40 40),(R u1 Z11 1)⟩,⟨Z1042,(R Z4244 u79 79),Z1042,Z1042⟩,⟨Z1675,(R (R Z5427 u22 22) u87 87),Z1675,Z1675⟩,⟨(R u49 Z2490 49),Z6188,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z194,Z3412,Z7663,Z194⟩,⟨(R Z1276 u26 26),(R (R Z4586 u63 63) u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1889,(R (R (R Z5541 u63 63) u87 87) u127 127),Z1889,Z1889⟩,⟨(R Z2651 u20 20),Z6488,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u90 Z499 90),Z3619,(R Z7819 u40 40),(R u90 Z499 90)⟩,⟨Z1411,(R Z4976 u87 87),Z1411,Z1411⟩,⟨(R Z2101 u72 72),Z5712,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2781,Z6799,Z2781,Z2781⟩⟩,⟨⟨(R Z747 u16 16),Z3813,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5233 u79 79) u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2278 107),Z5823,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2946,(R (R Z7187 u16 16) u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3198,Z7436,(R u65 Z32 65)⟩,⟨Z1125,(R Z4360 u22 22),Z1125,Z1125⟩,⟨Z1756,(R Z5455 u22 22),Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R (R Z6272 u16 16) u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3467,(R Z7711 u64 64),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u90 Z1338 90),(R (R Z4669 u63 63) u127 127),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R Z1965 u6 6) u40 40),(R Z5567 u87 87),(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨Z2671,Z6592,Z2671,Z2671⟩⟩,⟨⟨(R u107 Z554 107),Z3668,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u84 Z1447 84),Z5009,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2204,(R (R Z5737 u63 63) u127 127),Z2204,Z2204⟩,⟨(R Z2834 u127 127),(R Z6870 u40 40),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3842,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u78 Z1559 78),(R Z5266 u79 79),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2319 109),Z5854,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2983,(R Z7308 u16 16),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3310,(R Z7533 u40 40),(R u65 Z70 65)⟩,⟨Z1152,Z4505,Z1152,Z1152⟩,⟨Z1807,(R Z5485 u22 22),Z1807,Z1807⟩,⟨(R u49 Z2532 49),Z6340,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3525,(R Z7767 u64 64),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u90 Z1357 90),(R (R Z4717 u63 63) u127 127),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z1990,(R (R (R Z5586 u63 63) u87 87) u127 127),Z1990,Z1990⟩,⟨(R u113 Z2718 113),(R (R Z6671 u40 40) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z602,Z3712,Z602,Z602⟩,⟨Z1469,(R (R Z5041 u63 63) u127 127),Z1469,Z1469⟩,⟨(R u107 Z2229 107),Z5764,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2868,(R Z7065 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R Z960 u20 20),Z3873,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1589,(R Z5287 u79 79),Z1589,Z1589⟩,⟨(R u45 Z2337 45),Z5960,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3028 107),(R Z7336 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3326,Z7608,(R u65 Z128 65)⟩,⟨Z1168,Z4546,Z1168,Z1168⟩,⟨(R Z1863 u40 40),(R (R (R Z5508 u22 22) u63 63) u127 127),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2579 49),(R Z6428 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3582,(R Z7795 u64 64),(R u65 Z449 65)⟩,⟨Z1388,(R (R (R Z4936 u63 63) u79 79) u127 127),Z1388,Z1388⟩,⟨Z2047,Z5681,Z2047,Z2047⟩,⟨(R Z2757 u22 22),(R Z6747 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3762,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1503,(R (R Z5213 u22 22) u79 79),Z1503,Z1503⟩,⟨(R u43 Z2246 43),(R (R Z5788 u63 63) u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2884,Z7149,Z2884,Z2884⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4118 u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5304 u79 79),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6108 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3078 u64 64),(R (R Z7361 u16 16) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3151 109),(R (R Z7391 u16 16) u64 64),(R u65 Z19 65)⟩,⟨(R Z1065 u22 22),(R (R (R Z4250 u63 63) u79 79) u127 127),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5443 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2496 49),Z6216,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3420,(R Z7672 u64 64),(R u1 Z213 1)⟩,⟨(R u90 Z1283 90),Z4604,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 Z1899 45),(R Z5546 u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2659,Z6524,Z2659,Z2659⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3635,(R Z7835 u40 40),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1423,Z4994,Z1423,Z1423⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5717,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2785,(R Z6828 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z815 78),Z3823,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1547,(R Z5250 u79 79),Z1547,Z1547⟩,⟨(R u45 Z2301 45),(R (R Z5831 u63 63) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2957,(R Z7264 u64 64),Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3208,(R Z7455 u40 40),(R u1 Z38 1)⟩,⟨(R u70 Z1129 70),(R (R (R Z4368 u22 22) u63 63) u127 127),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1772,(R Z5461 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2519 113),(R (R Z6289 u16 16) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3493,Z7737,(R u8 Z302 8)⟩,⟨(R u90 Z1343 90),Z4682,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z1970,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1970,Z1970⟩,⟨Z2675,(R Z6600 u64 64),Z2675,Z2675⟩⟩,⟨⟨Z567,Z3674,Z567,Z567⟩,⟨(R u90 Z1451 90),Z5018,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2213 43),Z5741,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6877 u64 64),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z3848,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u90 Z1563 90),(R Z5271 u79 79),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2323 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u90 Z2988 90),(R (R Z7319 u16 16) u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3314 u127 127),(R Z7540 u40 40),(R u1 Z91 1)⟩,⟨Z1156,(R (R Z4510 u63 63) u127 127),Z1156,Z1156⟩,⟨(R u107 Z1827 107),(R Z5494 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z6356,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),Z3546,(R Z7775 u64 64),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40)⟩,⟨Z1362,Z4724,Z1362,Z1362⟩,⟨(R Z2021 u40 40),Z5657,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u113 Z2726 113),Z6684,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z613,Z3718,Z613,Z613⟩,⟨Z1473,Z5045,Z1473,Z1473⟩,⟨(R u107 Z2234 107),Z5771,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2872,Z7087,Z2872,Z2872⟩⟩,⟨⟨(R u84 Z972 84),Z3881,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1621 u79 79) u127 127),(R (R (R Z5291 u63 63) u79 79) u127 127),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5980,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u107 Z3045 107),(R Z7340 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3337,(R (R Z7622 u40 40) u64 64),(R u8 Z146 8)⟩,⟨(R u8 Z1209 8),Z4556,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1874,(R Z5525 u87 87),Z1874,Z1874⟩,⟨(R u49 Z2591 49),Z6444,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z474,Z3598,(R Z7802 u64 64),Z474⟩,⟨Z1395,(R Z4957 u22 22),Z1395,Z1395⟩,⟨Z2078,Z5687,Z2078,Z2078⟩,⟨Z2763,(R Z6767 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z3767,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1507,(R (R Z5218 u22 22) u79 79),Z1507,Z1507⟩,⟨(R u43 Z2250 43),Z5799,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2889,(R Z7157 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4206 u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1659,(R (R (R Z5309 u63 63) u79 79) u127 127),Z1659,Z1659⟩,⟨(R (R Z2458 u16 16) u64 64),Z6124,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3097,(R (R Z7369 u16 16) u64 64),Z3097,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3179 u64 64),(R Z7395 u16 16),(R u65 Z23 65)⟩,⟨Z1088,(R Z4324 u22 22),Z1088,Z1088⟩,⟨Z1731,(R Z5447 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R Z6246 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3436,(R (R Z7677 u40 40) u64 64),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1290 90),(R (R Z4618 u63 63) u127 127),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u109 Z1924 109),(R (R (R Z5550 u63 63) u87 87) u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u84 Z2663 84),Z6560,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u43 Z519 43),Z3644,(R (R Z7841 u40 40) u64 64),(R u43 Z519 43)⟩,⟨(R (R Z1437 u20 20) u26 26),Z4998,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨Z2155,Z5726,Z2155,Z2155⟩,⟨Z2794,Z6852,Z2794,Z2794⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),Z3827,(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z5255 u79 79),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 Z2309 45),(R (R Z5837 u63 63) u127 127),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2968 u26 26),(R Z7289 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3302,(R Z7467 u64 64),(R u1 Z45 1)⟩,⟨(R u70 Z1135 70),(R Z4416 u87 87),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1779,(R Z5475 u22 22),Z1779,Z1779⟩,⟨(R u49 Z2524 49),Z6300,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3500,(R Z7742 u40 40),(R u8 Z308 8)⟩,⟨(R u90 Z1348 90),Z4696,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z1980,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1980,Z1980⟩,⟨(R u49 Z2687 49),(R Z6628 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z586 u16 16),Z3680,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1455 90),(R (R Z5028 u63 63) u127 127),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2218 43),(R (R Z5749 u63 63) u127 127),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2844,(R Z7057 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z3859,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1573,(R Z5275 u79 79),Z1573,Z1573⟩,⟨(R u109 Z2327 109),Z5863,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u90 Z2992 90),(R Z7324 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3318,(R Z7577 u64 64),(R u1 Z104 1)⟩,⟨Z1160,Z4521,Z1160,Z1160⟩,⟨Z1840,(R (R (R Z5498 u22 22) u63 63) u127 127),Z1840,Z1840⟩,⟨(R u113 Z2556 113),Z6376,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),Z3557,(R Z7782 u40 40),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40)⟩,⟨Z1374,(R (R Z4732 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2032,Z5661,Z2032,Z2032⟩,⟨Z2737,Z6696,Z2737,Z2737⟩⟩,⟨⟨Z617,Z3733,Z617,Z617⟩,⟨Z1489,(R (R Z5050 u63 63) u127 127),Z1489,Z1489⟩,⟨(R u107 Z2238 107),(R (R Z5778 u63 63) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2876,(R Z7117 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u84 Z1017 84),Z4076,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1625,(R Z5295 u79 79),Z1625,Z1625⟩,⟨(R u109 Z2363 109),Z6000,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3061,(R Z7345 u16 16),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3388,Z7648,(R u84 Z175 84)⟩,⟨(R (R Z1223 u20 20) u22 22),Z4568,(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z1879,(R Z5530 u87 87),Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z6460,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3603,(R (R Z7807 u40 40) u64 64),(R (R Z485 u14 14) u26 26)⟩,⟨Z1400,(R Z4961 u22 22),Z1400,Z1400⟩,⟨Z2086,Z5696,Z2086,Z2086⟩,⟨Z2771,(R Z6772 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u78 Z710 78),Z3793,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1515,(R (R Z5225 u79 79) u87 87),Z1515,Z1515⟩,⟨(R u107 Z2270 107),Z5807,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u49 Z2902 49),(R Z7161 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4214 u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1664,(R (R Z5419 u22 22) u87 87),Z1664,Z1664⟩,⟨Z2478,Z6140,Z2478,Z2478⟩,⟨Z3102,(R Z7374 u16 16),Z3102,Z3102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 Z3113 45),(R (R Z7383 u16 16) u40 40),(R u1 Z5 1)⟩,⟨(R u84 Z1039 84),(R Z4232 u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1672,(R (R Z5424 u22 22) u87 87),Z1672,Z1672⟩,⟨Z2483,Z6160,Z2483,Z2483⟩⟩,⟨⟨(R u84 Z183 84),Z3397,(R Z7659 u64 64),(R u84 Z183 84)⟩,⟨(R (R Z1251 u72 72) u87 87),Z4582,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1886,(R Z5537 u87 87),Z1886,Z1886⟩,⟨Z2633,Z6478,Z2633,Z2633⟩⟩,⟨⟨(R u78 Z496 78),Z3616,(R Z7814 u64 64),(R u78 Z496 78)⟩,⟨Z1408,(R Z4971 u87 87),Z1408,Z1408⟩,⟨(R Z2098 u72 72),(R (R Z5704 u63 63) u127 127),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2777,(R Z6777 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u78 Z720 78),Z3800,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1523,(R (R Z5230 u79 79) u87 87),Z1523,Z1523⟩,⟨(R u107 Z2275 107),(R (R Z5815 u63 63) u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u113 Z2934 113),(R Z7172 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3186,(R Z7417 u40 40),(R u65 Z28 65)⟩,⟨(R Z1094 u87 87),(R Z4355 u22 22),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1749,(R Z5452 u22 22),Z1749,Z1749⟩,⟨(R u113 Z2512 113),(R Z6262 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3463,Z7701,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1335 90),Z4644,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z1949,(R Z5563 u87 87),Z1949,Z1949⟩,⟨Z2668,Z6584,Z2668,Z2668⟩⟩,⟨⟨(R u107 Z542 107),Z3654,(R Z7850 u64 64),(R u107 Z542 107)⟩,⟨(R u84 Z1444 84),Z5006,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2201,(R (R Z5731 u63 63) u127 127),Z2201,Z2201⟩,⟨(R Z2813 u63 63),(R Z6863 u40 40),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3832,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u90 Z1556 90),(R Z5262 u79 79),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2315 109),(R (R Z5851 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2976 90),(R Z7303 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3307,(R Z7485 u64 64),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1149,Z4484,Z1149,Z1149⟩,⟨(R u43 Z1789 43),(R (R (R Z5480 u22 22) u63 63) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),(R Z6328 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3519,(R (R Z7758 u40 40) u64 64),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u90 Z1354 90),(R (R Z4708 u63 63) u127 127),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u70 Z1987 70),(R (R (R Z5583 u63 63) u87 87) u127 127),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2712 113),(R Z6664 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3688,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1466,Z5034,Z1466,Z1466⟩,⟨(R u107 Z2226 107),(R (R Z5760 u63 63) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7062 u16 16) u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z957 u20 20),Z3864,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1580,(R Z5283 u79 79),Z1580,Z1580⟩,⟨(R u45 Z2332 45),(R (R Z5870 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3009 43),(R Z7333 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3323,Z7601,(R u65 Z125 65)⟩,⟨Z1165,Z4537,Z1165,Z1165⟩,⟨(R Z1858 u40 40),(R Z5503 u22 22),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2576 49),Z6412,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z429,Z3575,Z7791,Z429⟩,⟨Z1384,(R Z4932 u79 79),Z1384,Z1384⟩,⟨Z2043,(R (R Z5671 u63 63) u127 127),Z2043,Z2043⟩,⟨Z2751,(R Z6708 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u45 Z637 45),Z3759,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1494,(R (R (R Z5208 u22 22) u79 79) u87 87),Z1494,Z1494⟩,⟨(R u43 Z2243 43),(R (R Z5785 u63 63) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2881,Z7141,Z2881,Z2881⟩⟩,⟨⟨(R u84 Z1022 84),Z4108,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5301 u79 79),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6016,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3075 u64 64),(R (R Z7356 u16 16) u40 40),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3139 109),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u1 Z12 1)⟩,⟨Z1057,(R Z4246 u79 79),Z1057,Z1057⟩,⟨Z1677,(R (R Z5428 u22 22) u87 87),Z1677,Z1677⟩,⟨(R u49 Z2491 49),Z6204,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3413,Z7664,(R u1 Z206 1)⟩,⟨(R Z1278 u26 26),(R (R Z4588 u63 63) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1890,(R Z5543 u87 87),Z1890,Z1890⟩,⟨(R Z2652 u20 20),(R Z6490 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u90 Z501 90),Z3620,(R (R Z7822 u40 40) u64 64),(R u90 Z501 90)⟩,⟨Z1413,(R Z4977 u87 87),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5714,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2782,(R Z6800 u40 40),Z2782,Z2782⟩⟩,⟨⟨(R Z748 u16 16),Z3816,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R (R Z5234 u63 63) u79 79) u87 87) u127 127),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨Z2294,(R (R Z5827 u63 63) u127 127),Z2294,Z2294⟩,⟨Z2947,(R Z7232 u40 40),Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3199,(R Z7447 u40 40),(R u65 Z34 65)⟩,⟨Z1126,(R (R (R Z4365 u22 22) u63 63) u127 127),Z1126,Z1126⟩,⟨Z1768,(R Z5458 u22 22),Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R Z6276 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3488,Z7733,(R u78 (R u70 Z293 70) 78)⟩,⟨(R u90 Z1340 90),(R (R Z4672 u63 63) u127 127),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R Z1966 u6 6) u40 40),(R Z5568 u87 87),(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨(R u84 Z2672 84),(R Z6597 u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u107 Z558 107),Z3670,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u84 Z1448 84),(R (R Z5011 u63 63) u127 127),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2205,Z5738,Z2205,Z2205⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6871 u40 40),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z3843,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1560,(R (R (R Z5267 u63 63) u79 79) u127 127),Z1560,Z1560⟩,⟨(R u109 Z2320 109),Z5855,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2984,(R (R Z7314 u16 16) u40 40),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3311 u127 127),Z7535,(R u65 Z71 65)⟩,⟨Z1153,Z4507,Z1153,Z1153⟩,⟨(R u107 Z1815 107),(R (R (R Z5487 u22 22) u63 63) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),(R Z6346 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3536,(R Z7768 u64 64),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u90 Z1358 90),(R (R Z4719 u63 63) u127 127),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z1996,Z5654,Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z6674,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z608,Z3713,Z608,Z608⟩,⟨Z1470,Z5042,Z1470,Z1470⟩,⟨(R u107 Z2230 107),Z5765,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2869,(R Z7066 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z962,Z3874,Z962,Z962⟩,⟨Z1599,(R Z5288 u79 79),Z1599,Z1599⟩,⟨(R u109 Z2356 109),Z5964,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3033 107),(R (R Z7337 u16 16) u40 40),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3327,(R Z7611 u64 64),(R u65 Z130 65)⟩,⟨Z1171,(R (R Z4549 u63 63) u127 127),Z1171,Z1171⟩,⟨Z1864,(R Z5521 u87 87),Z1864,Z1864⟩,⟨(R u49 Z2587 49),Z6432,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z455,Z3585,(R Z7796 u64 64),Z455⟩,⟨Z1391,(R (R Z4952 u22 22) u87 87),Z1391,Z1391⟩,⟨Z2048,Z5682,Z2048,Z2048⟩,⟨(R Z2759 u22 22),(R Z6758 u40 40),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3763,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1504,(R (R Z5215 u22 22) u79 79),Z1504,Z1504⟩,⟨(R u43 Z2247 43),Z5791,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2885,(R Z7151 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4119 u63 63) u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1656,(R Z5305 u79 79),Z1656,Z1656⟩,⟨Z2435,Z6112,Z2435,Z2435⟩,⟨Z3079,(R Z7362 u16 16),Z3079,Z3079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3153 u127 127),(R Z7392 u16 16),(R u65 Z20 65)⟩,⟨(R Z1067 u22 22),(R (R (R Z4251 u63 63) u79 79) u127 127),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5444 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2499 49),Z6220,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3432,(R Z7674 u40 40),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1284 90),Z4608,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 Z1904 45),(R Z5547 u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2660,Z6536,Z2660,Z2660⟩⟩,⟨⟨(R u90 Z505 90),Z3637,(R (R Z7836 u40 40) u64 64),(R u90 Z505 90)⟩,⟨Z1432,Z4995,Z1432,Z1432⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5719,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2786,(R Z6833 u40 40),Z2786,Z2786⟩⟩,⟨⟨(R u78 Z816 78),Z3824,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u78 Z1548 78),(R Z5251 u79 79),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2303 45),Z5833,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2958,(R Z7266 u40 40),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3209,Z7457,(R u1 Z39 1)⟩,⟨(R u70 Z1131 70),(R Z4382 u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1774,(R (R (R Z5463 u22 22) u63 63) u127 127),Z1774,Z1774⟩,⟨(R u113 Z2521 113),(R (R Z6290 u16 16) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3495,Z7739,(R u8 Z304 8)⟩,⟨(R u90 Z1344 90),Z4684,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u70 Z1973 70),(R Z5572 u87 87),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2681,(R Z6606 u40 40),Z2681,Z2681⟩⟩,⟨⟨Z568,Z3675,Z568,Z568⟩,⟨(R u90 Z1452 90),(R (R Z5020 u63 63) u127 127),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2214 43),(R (R Z5742 u63 63) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7053 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z3849,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5272 u79 79),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2324 109),Z5860,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2989,(R Z7320 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3315 u127 127),Z7548,(R u1 Z92 1)⟩,⟨Z1157,(R (R Z4512 u63 63) u127 127),Z1157,Z1157⟩,⟨(R u107 Z1828 107),(R Z5495 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),Z6364,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R u8 (R Z376 u6 6) 8) u40 40),Z3547,(R Z7776 u40 40),(R (R u8 (R Z376 u6 6) 8) u40 40)⟩,⟨Z1365,(R (R Z4726 u63 63) u127 127),Z1365,Z1365⟩,⟨Z2025,Z5658,Z2025,Z2025⟩,⟨Z2731,(R Z6686 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z614,Z3719,Z614,Z614⟩,⟨Z1474,(R (R Z5046 u63 63) u127 127),Z1474,Z1474⟩,⟨(R u107 Z2235 107),Z5772,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2873,Z7099,Z2873,Z2873⟩⟩,⟨⟨Z982,(R Z4056 u79 79),Z982,Z982⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R Z5292 u79 79),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2360 109),Z5984,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3047 u127 127),(R Z7341 u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3339,(R Z7629 u64 64),(R u8 Z152 8)⟩,⟨Z1210,Z4558,Z1210,Z1210⟩,⟨Z1875,(R Z5527 u87 87),Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R Z6448 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3599,(R Z7803 u40 40),(R (R Z480 u14 14) u26 26)⟩,⟨Z1397,(R Z4958 u22 22),Z1397,Z1397⟩,⟨Z2080,(R (R Z5692 u63 63) u127 127),Z2080,Z2080⟩,⟨Z2764,(R Z6768 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3771,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1510,(R (R Z5219 u22 22) u79 79),Z1510,Z1510⟩,⟨(R u43 Z2251 43),(R (R Z5801 u63 63) u127 127),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2891,(R Z7158 u40 40),Z2891,Z2891⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4208 u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1660,(R Z5310 u79 79),Z1660,Z1660⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6128,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3099,(R (R Z7371 u16 16) u40 40),Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3181 u64 64),(R (R Z7396 u16 16) u64 64),(R u65 Z24 65)⟩,⟨(R Z1089 u87 87),(R Z4328 u22 22),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1742,(R Z5448 u22 22),Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R Z6248 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3437,(R Z7681 u64 64),(R u65 Z232 65)⟩,⟨Z1293,(R (R Z4620 u63 63) u127 127),Z1293,Z1293⟩,⟨(R u109 Z1930 109),(R Z5556 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2664 84),(R Z6566 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u43 Z522 43),Z3649,(R (R Z7842 u40 40) u64 64),(R u43 Z522 43)⟩,⟨(R u90 Z1440 90),Z5000,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2175,Z5727,Z2175,Z2175⟩,⟨Z2797,(R Z6855 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3828,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 Z1552 90),(R Z5256 u79 79),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u45 Z2310 45),Z5840,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2970 u26 26),(R Z7295 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3303,(R Z7468 u40 40),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1137 70),(R (R (R Z4417 u63 63) u87 87) u127 127),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1780,(R Z5476 u22 22),Z1780,Z1780⟩,⟨(R u49 Z2525 49),Z6304,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3501,(R Z7747 u64 64),(R u8 Z309 8)⟩,⟨(R u90 Z1349 90),Z4698,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z1981,(R Z5578 u87 87),Z1981,Z1981⟩,⟨(R u49 Z2688 49),(R Z6632 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3682,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u84 Z1456 84),Z5029,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2222 43),Z5750,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2847,(R Z7058 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z3860,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1574,(R (R (R Z5276 u63 63) u79 79) u127 127),Z1574,Z1574⟩,⟨(R u109 Z2328 109),(R (R Z5865 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2993,(R (R Z7326 u16 16) u40 40),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3319,Z7584,(R u65 Z115 65)⟩,⟨Z1161,Z4522,Z1161,Z1161⟩,⟨Z1841,(R Z5499 u22 22),Z1841,Z1841⟩,⟨(R u113 Z2557 113),(R Z6380 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z406,Z3559,(R Z7783 u40 40),Z406⟩,⟨Z1377,(R (R Z4922 u22 22) u79 79),Z1377,Z1377⟩,⟨Z2034,(R (R Z5662 u63 63) u127 127),Z2034,Z2034⟩,⟨Z2742,(R Z6697 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z618,Z3735,Z618,Z618⟩,⟨Z1490,(R (R Z5053 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u107 Z2239 107),Z5779,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2877,Z7129,Z2877,Z2877⟩⟩,⟨⟨(R u84 Z1018 84),Z4084,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1626,(R Z5296 u79 79),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6005 u40 40),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3067,(R (R Z7347 u16 16) u40 40),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z176,Z3392,(R Z7651 u64 64),Z176⟩,⟨(R u84 Z1238 84),Z4572,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1880,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1880,Z1880⟩,⟨(R u113 Z2614 113),Z6464,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3604,Z7808,(R u78 Z486 78)⟩,⟨Z1401,(R Z4962 u22 22),Z1401,Z1401⟩,⟨Z2087,(R (R Z5697 u63 63) u127 127),Z2087,Z2087⟩,⟨Z2772,(R (R Z6773 u16 16) u40 40),Z2772,Z2772⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z3794,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1516,(R (R Z5226 u79 79) u87 87),Z1516,Z1516⟩,⟨(R u107 Z2271 107),Z5809,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2916,(R (R Z7162 u40 40) u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4215 u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1666,(R (R Z5420 u22 22) u87 87),Z1666,Z1666⟩,⟨Z2479,Z6144,Z2479,Z2479⟩,⟨Z3103,(R (R Z7376 u16 16) u64 64),Z3103,Z3103⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 Z3115 45),(R (R Z7384 u16 16) u40 40),(R u1 Z8 1)⟩,⟨(R u84 Z1040 84),(R Z4234 u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1673,(R (R Z5425 u22 22) u87 87),Z1673,Z1673⟩,⟨Z2484,(R Z6168 u64 64),Z2484,Z2484⟩⟩,⟨⟨(R u84 Z187 84),Z3399,(R Z7661 u40 40),(R u84 Z187 84)⟩,⟨Z1254,Z4583,Z1254,Z1254⟩,⟨Z1887,(R Z5539 u87 87),Z1887,Z1887⟩,⟨Z2645,Z6480,Z2645,Z2645⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3617,Z7815,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1409,(R Z4974 u87 87),Z1409,Z1409⟩,⟨(R Z2099 u72 72),(R (R Z5706 u63 63) u127 127),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2778,(R (R Z6778 u16 16) u64 64),Z2778,Z2778⟩⟩,⟨⟨Z736,Z3810,Z736,Z736⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5231 u79 79) u87 87),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2276 107),(R (R Z5816 u63 63) u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u113 Z2937 113),(R Z7180 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3189,(R Z7428 u40 40),(R u65 Z29 65)⟩,⟨Z1122,(R Z4357 u22 22),Z1122,Z1122⟩,⟨Z1754,(R (R (R Z5453 u22 22) u63 63) u127 127),Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z6264 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3464,(R Z7704 u64 64),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1336 90),(R (R Z4646 u63 63) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z1960,(R Z5564 u87 87),Z1960,Z1960⟩,⟨(R u84 Z2669 84),Z6586,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u107 Z547 107),Z3656,(R Z7851 u64 64),(R u107 Z547 107)⟩,⟨Z1445,Z5007,Z1445,Z1445⟩,⟨Z2202,Z5732,Z2202,Z2202⟩,⟨Z2816,(R Z6868 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3833,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5263 u79 79),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 Z2316 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2979 90),(R Z7305 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3308,(R Z7506 u40 40),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1150,Z4492,Z1150,Z1150⟩,⟨(R u43 Z1792 43),(R Z5482 u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2530 49),Z6332,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3521,(R Z7762 u64 64),(R (R Z348 u72 72) u79 79)⟩,⟨(R u90 Z1355 90),Z4712,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u70 Z1988 70),(R Z5584 u87 87),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2713 113),(R (R Z6669 u40 40) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z596,Z3707,Z596,Z596⟩,⟨Z1467,(R (R Z5035 u63 63) u127 127),Z1467,Z1467⟩,⟨(R u107 Z2227 107),Z5761,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7063 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z958 u20 20),Z3866,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1584,(R (R (R Z5284 u63 63) u79 79) u127 127),Z1584,Z1584⟩,⟨(R u45 Z2334 45),(R (R Z5871 u63 63) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u43 Z3015 43),(R Z7334 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3324,(R Z7604 u64 64),(R u65 Z126 65)⟩,⟨Z1166,Z4541,Z1166,Z1166⟩,⟨(R Z1859 u40 40),(R (R (R Z5505 u22 22) u63 63) u127 127),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2577 49),Z6420,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3578,Z7792,(R u65 Z440 65)⟩,⟨Z1385,(R Z4934 u79 79),Z1385,Z1385⟩,⟨Z2044,Z5676,Z2044,Z2044⟩,⟨Z2755,(R Z6732 u16 16),Z2755,Z2755⟩⟩,⟨⟨(R u45 Z638 45),Z3760,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1497,(R (R Z5210 u22 22) u79 79),Z1497,Z1497⟩,⟨(R u43 Z2244 43),Z5786,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2882,(R Z7144 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u84 Z1023 84),Z4116,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z5302 u63 63) u79 79) u127 127),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6020,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3076,(R Z7358 u16 16),Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u109 Z3141 109),(R Z7388 u16 16),(R u1 Z14 1)⟩,⟨(R Z1063 u22 22),(R Z4248 u79 79),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5429 u22 22) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2492 49),Z6208,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3417,(R Z7666 u64 64),(R u1 Z207 1)⟩,⟨(R Z1279 u26 26),Z4592,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 Z1892 45),(R Z5544 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2653 u20 20),(R Z6492 u64 64),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3632,(R Z7829 u64 64),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1419,(R (R (R Z4978 u63 63) u87 87) u127 127),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5715,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2783,(R Z6812 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R Z749 u16 16),Z3817,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5247 u79 79),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2299 45),Z5828,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2949,(R Z7237 u64 64),Z2949,Z2949⟩⟩⟩,⟨⟨⟨Z35,Z3206,Z7451,Z35⟩,⟨(R u70 Z1127 70),(R (R (R Z4366 u22 22) u63 63) u127 127),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1769,(R Z5459 u22 22),Z1769,Z1769⟩,⟨(R u113 Z2517 113),(R Z6284 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3489,Z7734,(R (R u70 Z296 70) u72 72)⟩,⟨(R u90 Z1341 90),Z4676,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R (R Z1967 u6 6) u40 40),(R Z5569 u87 87),(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨(R u84 Z2673 84),(R Z6598 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z559 u79 79),Z3671,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1449,Z5013,Z1449,Z1449⟩,⟨Z2206,Z5739,Z2206,Z2206⟩,⟨(R Z2836 u87 87),(R Z6872 u40 40),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z3845,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u78 Z1561 78),(R Z5269 u79 79),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2321 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u90 Z2985 90),(R Z7317 u16 16),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨Z88,(R Z3312 u127 127),Z7536,Z88⟩,⟨Z1154,Z4508,Z1154,Z1154⟩,⟨(R u107 Z1818 107),(R Z5491 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R Z6348 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3543,(R Z7770 u40 40),(R (R Z352 u79 79) u87 87)⟩,⟨(R u90 Z1359 90),(R (R Z4720 u63 63) u127 127),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R Z2018 u40 40),Z5655,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u113 Z2720 113),Z6676,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z609,Z3715,Z609,Z609⟩,⟨Z1471,Z5043,Z1471,Z1471⟩,⟨(R u107 Z2232 107),Z5766,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2870,(R (R Z7067 u16 16) u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u84 Z970 84),Z3875,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z5289 u79 79),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 Z2357 109),Z5972,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3035 107),(R Z7338 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z139,Z3328,(R Z7612 u40 40),Z139⟩,⟨Z1172,(R (R Z4550 u63 63) u127 127),Z1172,Z1172⟩,⟨Z1867,(R Z5522 u87 87),Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z6436,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z3589,(R Z7797 u40 40),Z459⟩,⟨Z1392,(R Z4954 u22 22),Z1392,Z1392⟩,⟨Z2076,Z5685,Z2076,Z2076⟩,⟨(R Z2760 u22 22),(R Z6764 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u109 Z663 109),Z3764,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1505,(R (R Z5216 u22 22) u79 79),Z1505,Z1505⟩,⟨(R u43 Z2248 43),Z5794,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2886,(R Z7152 u40 40),Z2886,Z2886⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4120 u63 63) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1657,(R (R (R Z5306 u63 63) u79 79) u127 127),Z1657,Z1657⟩,⟨(R (R Z2456 u40 40) u64 64),Z6116,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3085,(R (R Z7364 u16 16) u40 40),Z3085,Z3085⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R Z7393 u16 16),(R u65 Z21 65)⟩,⟨Z1076,(R (R (R Z4252 u63 63) u79 79) u127 127),Z1076,Z1076⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5445 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6234 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3433,(R Z7675 u40 40),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u90 Z1286 90),Z4612,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z1913,(R Z5548 u87 87),Z1913,Z1913⟩,⟨(R u84 Z2661 84),Z6540,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z512,Z3639,(R Z7838 u40 40),Z512⟩,⟨(R (R Z1434 u20 20) u26 26),Z4996,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5723,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2787,(R Z6842 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z819 78),Z3825,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1549,(R Z5252 u79 79),Z1549,Z1549⟩,⟨(R u45 Z2306 45),(R (R Z5834 u63 63) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2960,(R Z7272 u40 40),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3210,(R Z7460 u64 64),(R u1 Z43 1)⟩,⟨(R u70 Z1133 70),(R Z4384 u87 87),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1775,(R Z5469 u22 22),Z1775,Z1775⟩,⟨Z2522,(R (R Z6291 u16 16) u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z305 8),Z3496,(R Z7740 u64 64),(R u8 Z305 8)⟩,⟨(R u90 Z1346 90),Z4688,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u70 Z1976 70),(R Z5573 u87 87),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u49 Z2682 49),Z6612,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z573,Z3677,Z573,Z573⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5023,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2216 43),(R (R Z5746 u63 63) u127 127),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2840,(R Z7054 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z3854,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u78 Z1565 78),(R Z5273 u79 79),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2325 109),(R (R Z5861 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u90 Z2990 90),(R Z7321 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3316,(R (R Z7556 u40 40) u64 64),(R u1 Z100 1)⟩,⟨Z1158,Z4514,Z1158,Z1158⟩,⟨(R u107 Z1830 107),(R Z5496 u22 22),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),Z6368,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),Z3553,Z7778,(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40)⟩,⟨Z1368,(R (R Z4728 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2026,Z5659,Z2026,Z2026⟩,⟨Z2734,Z6690,Z2734,Z2734⟩⟩,⟨⟨Z615,Z3722,Z615,Z615⟩,⟨Z1475,Z5048,Z1475,Z1475⟩,⟨(R u107 Z2236 107),(R (R Z5773 u63 63) u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2874,Z7110,Z2874,Z2874⟩⟩,⟨⟨(R Z988 u87 87),(R Z4062 u22 22),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z5293 u79 79),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2361 109),Z5992,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3052,(R (R Z7342 u16 16) u64 64),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3341,Z7644,(R u8 Z159 8)⟩,⟨(R u8 Z1211 8),Z4560,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1876,(R Z5528 u87 87),Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z6452,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3601,(R Z7804 u40 40),(R (R Z482 u14 14) u26 26)⟩,⟨Z1398,(R Z4959 u22 22),Z1398,Z1398⟩,⟨Z2081,Z5693,Z2081,Z2081⟩,⟨Z2768,(R Z6770 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3773,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1513,(R (R (R (R Z5221 u22 22) u63 63) u79 79) u127 127),Z1513,Z1513⟩,⟨(R u43 Z2252 43),Z5804,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2892,(R Z7159 u40 40),Z2892,Z2892⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4212 u79 79),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1661,(R (R (R Z5311 u63 63) u79 79) u127 127),Z1661,Z1661⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6132,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3100,(R Z7372 u16 16),Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3182 u64 64),(R (R Z7397 u16 16) u64 64),(R u65 Z25 65)⟩,⟨(R Z1090 u87 87),(R Z4332 u22 22),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1745,(R Z5449 u22 22),Z1745,Z1745⟩,⟨(R u113 Z2509 113),(R Z6256 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3439,(R Z7684 u64 64),(R u65 Z233 65)⟩,⟨Z1299,Z4628,Z1299,Z1299⟩,⟨(R u109 Z1931 109),(R (R (R Z5558 u63 63) u87 87) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2665,Z6572,Z2665,Z2665⟩⟩,⟨⟨(R u43 Z525 43),Z3651,(R Z7845 u64 64),(R u43 Z525 43)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R (R Z5001 u63 63) u127 127),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2176,Z5728,Z2176,Z2176⟩,⟨(R Z2808 u63 63),Z6856,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3829,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u78 Z1553 78),(R (R (R Z5257 u63 63) u79 79) u127 127),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2311 45),(R (R Z5842 u63 63) u127 127),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2971 u26 26),(R Z7298 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3304,(R Z7475 u40 40),(R u65 Z63 65)⟩,⟨(R u70 Z1140 70),(R (R (R Z4418 u63 63) u87 87) u127 127),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1781,(R Z5477 u22 22),Z1781,Z1781⟩,⟨(R u49 Z2526 49),Z6312,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3505,(R Z7748 u40 40),(R u8 Z310 8)⟩,⟨(R u90 Z1350 90),Z4700,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u70 Z1982 70),(R Z5579 u87 87),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u49 Z2694 49),Z6640,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3683,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u84 Z1457 84),Z5030,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u43 Z2223 43),(R (R Z5751 u63 63) u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2853,(R Z7059 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u90 Z927 90),Z3861,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1575,(R Z5278 u79 79),Z1575,Z1575⟩,⟨Z2329,Z5866,Z2329,Z2329⟩,⟨Z2999,(R Z7328 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3320,(R Z7587 u64 64),(R u65 Z116 65)⟩,⟨Z1162,Z4523,Z1162,Z1162⟩,⟨Z1847,(R Z5500 u22 22),Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z6392,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3560,(R (R Z7786 u40 40) u64 64),(R u1 Z408 1)⟩,⟨Z1381,(R (R Z4923 u79 79) u87 87),Z1381,Z1381⟩,⟨Z2035,Z5664,Z2035,Z2035⟩,⟨Z2745,(R Z6698 u64 64),Z2745,Z2745⟩⟩,⟨⟨(R u45 Z631 45),Z3737,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1491,Z5054,Z1491,Z1491⟩,⟨(R u107 Z2240 107),Z5780,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2878,(R Z7131 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u84 Z1019 84),Z4088,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1627,(R (R (R Z5297 u63 63) u79 79) u127 127),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6006 u40 40),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3068,(R (R Z7352 u16 16) u64 64),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3393,Z7652,(R u84 Z177 84)⟩,⟨(R u84 Z1240 84),Z4574,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1882,(R Z5532 u87 87),Z1882,Z1882⟩,⟨(R u113 Z2616 113),Z6466,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3613,Z7809,(R u90 Z488 90)⟩,⟨Z1403,(R Z4963 u22 22),Z1403,Z1403⟩,⟨Z2089,Z5699,Z2089,Z2089⟩,⟨Z2773,(R Z6774 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z3795,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1517,(R (R Z5227 u79 79) u87 87),Z1517,Z1517⟩,⟨(R u107 Z2272 107),(R (R Z5810 u63 63) u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2921 113),(R Z7166 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4216 u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1667,(R (R Z5421 u22 22) u87 87),Z1667,Z1667⟩,⟨Z2480,(R Z6148 u40 40),Z2480,Z2480⟩,⟨Z3104,(R (R Z7377 u16 16) u40 40),Z3104,Z3104⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40457 ok40457)
