import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s29870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 57349) (lf 57349)) (node (lf 123705863905425) (lf 8265042148516679974936) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738221977645) (lf 139651802185806) (lf 35738221977645) (lf 35738221977645)) (node (lf 843843) (lf 846768000148668454) (lf 843843) (lf 843843))) (node (node (lf 79790579942186610048679940) (lf 878285499884830736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831861259) (lf 756691603112132638) (lf 58827831861259) (lf 58827831861259)) (node (lf 15503843527) (lf 122608164274236) (lf 15503843527) (lf 15503843527)) (node (lf 16846266603) (lf 9002857878166480322602) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671497359) (lf 107214598045750) (lf 10671497359) (lf 10671497359)) (node (lf 26941055115281) (lf 8265042157312772997160) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858284177) (lf 1062972120357503038) (lf 114912858284177) (lf 114912858284177)) (lf 1117027413064843444)) (node (node (lf 954862087250813060) (lf 810727102864588816) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7986405427) (lf 139650191573046) (lf 7986405427) (lf 7986405427)) (node (lf 14564368585) (lf 8707628891700623392780) (lf 14564368585) (lf 14564368585)) (lf 3440913))) (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 819747494782369820) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 69823350956087) (lf 950352988990685192) (lf 69823350956087) (lf 69823350956087)) (node (lf 8929278100447367282850) (lf 7674593222366639472676) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454313395251101828) (lf 89620398833688) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416811) (lf 102265185058846) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490495625) (lf 1004417077119418404) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 1099008059235991600) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 123158389325888) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619602099) (lf 98967589650476) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728659) (lf 7674512142180183867400) (lf 1728659) (lf 1728659)) (lf 16712130805)) (node (node (lf 13745439023113) (lf 1116971880478769168) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120623157) (lf 123157785346106) (lf 8120623157) (lf 8120623157)) (node (lf 1827037) (lf 7674728317161321299980) (lf 1827037) (lf 1827037)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 837769590141796380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019321196298398) (lf 1004406080392364044) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443547813) (lf 7231970443788607258660) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 116559171977244) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723149) (lf 113260301500446) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551661581) (lf 950362886877184042) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 7674728344649111994430) (lf 17114718443) (lf 17114718443))) (node (node (lf 114909770817673) (lf 14227767331) (lf 114909770817673) (lf 114909770817673)) (node (lf 3557187605) (lf 954862082686713908) (lf 3557187605) (lf 3557187605)) (node (lf 729159) (lf 846751500763267080) (lf 729159) (lf 729159)) (lf 140204310388927)) (node (node (lf 2080612379) (lf 86871619387416) (lf 2080612379) (lf 2080612379)) (node (lf 8120508441) (lf 1117005965339246656) (lf 8120508441) (lf 8120508441)) (node (lf 6510321749) (lf 738671705970737172) (lf 6510321749) (lf 6510321749)) (lf 3244331))) (node (node (node (lf 2617368583) (lf 3342703) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663461) (lf 524316) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 950352989795991572) (lf 46734412161093) (lf 46734412161093)) (node (lf 16711999657) (lf 6936777503711955402790) (lf 16711999657) (lf 16711999657))) (node (node (lf 79174300680324) (lf 13087522846) (lf 79174300680324) (lf 79174300680324)) (node (lf 1062952877763625100) (lf 8264961092519480180776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8781650092566125265038) (lf 116011630624816) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13724918087124272316468)) (node (node (lf 83417800140907063963435012) (lf 756683904920027152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460787) (lf 100060658925622) (lf 134702859460787) (lf 134702859460787)) (node (lf 1826967) (lf 6936615359831718608908) (lf 1826967) (lf 1826967)) (lf 3285391)) (node (node (lf 1302559) (lf 98966247473176) (lf 1302559) (lf 1302559)) (node (lf 138001394393267) (lf 116561655005256) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 6936777493816350752788) (lf 1843297) (lf 1843297)) (lf 3277113)))) (node (node (node (node (lf 155655) (lf 3391821) (lf 155655) (lf 155655)) (node (lf 1008894837821472912) (lf 10201169944) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 95507501207548606221221916) (lf 9372062998708729348180) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1925349) (lf 129753110380592) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869320014209028) (lf 810727101253836816) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90068884532266470469812234) (lf 98966650126366) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 40136939708425) (lf 130856850292846) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 855787287454646320) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480967) (lf 1008906383028650038) (lf 10671480967) (lf 10671480967)) (node (lf 1369129474381414440) (lf 1144006672785178664) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101206729) (lf 1099000917779185732) (lf 15101206729) (lf 15101206729)) (lf 8523800631)) (node (node (lf 3691192343) (lf 9371765723749927010320) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841255) (lf 1116994970222854202) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950553) (lf 936825693676109836) (lf 16711950553) (lf 16711950553)) (lf 3227925))) (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 92364077334556) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705567) (lf 950373879711924232) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693605) (lf 8707628904894762926116) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 1008913529116033048) (lf 1138699) (lf 1138699)) (node (lf 33538124898317) (lf 954849988058808350) (lf 33538124898317) (lf 33538124898317)) (node (lf 7969930299079227113608) (lf 1099000915631702052) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1648378493627318350) (lf 7231979464182001549372) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10035389090457605750796) (lf 109964249628744) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133603213615283) (lf 109962706092076) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632900) (lf 936836692550746120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523833403)) (node (node (lf 88520954929301) (lf 116557896908816) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691323417) (lf 927851479636181056) (lf 3691323417) (lf 3691323417)) (node (lf 1810587) (lf 846764700405825550) (lf 1810587) (lf 1810587)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3260771) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912192706764834) (lf 12214255644) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 4362592305) (lf 1004410478438940684) (lf 4362592305) (lf 4362592305)) (node (lf 1958119) (lf 9002857874867945439268) (lf 1958119) (lf 1958119))) (node (node (lf 24740957921293) (lf 1597468) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059277) (lf 136350046027806) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 950367284923760682) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1958097)) (node (node (lf 936836693155233928) (lf 15033720928) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4094074917) (lf 12080218164) (lf 4094074917) (lf 4094074917)) (node (lf 581655) (lf 1062924286098276360) (lf 581655) (lf 581655)) (lf 1148553160883421374)) (node (node (lf 10671579275) (lf 756688305382555672) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 1117009263874179136) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 7231862348601457147924) (lf 6241820701) (lf 6241820701)) (lf 3178801))) (node (node (node (lf 10134610055) (lf 3228021) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663433) (lf 123151745384476) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115941660810297348) (lf 950367283447365652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16711983305) (lf 8707709970787567370278) (lf 16711983305) (lf 16711983305))) (node (node (lf 94567664820356) (lf 1008898686447255592) (lf 94567664820356) (lf 94567664820356)) (node (lf 12819193999) (lf 837761893963087912) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412365) (lf 130856849883184) (lf 53331750412365) (lf 53331750412365)) (lf 136905641320661)) (node (node (lf 99516071190675) (lf 9663905808) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 1116992771199598646) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002143725928598) (lf 7231790286609372577804) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3178761)) (node (node (lf 10551960982613777367054) (lf 100065759117336) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7010609527555859234970) (lf 1117005965339246668) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1013431976714764496) (lf 7010609506107596963860) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195197)))) (node (node (node (node (lf 1106053) (lf 3539277) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 136349643374616) (lf 352291) (lf 352291)) (node (lf 12685099188) (lf 139653010145376) (lf 12685099188) (lf 12685099188)) (node (lf 1925351) (lf 882808891795603516) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432581) (lf 13087408144) (lf 84122371432581) (lf 84122371432581)) (node (lf 102815948431499) (lf 9371765731446508404766) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135164195684672269221896) (lf 116009482977316) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 1071960072789655600) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 1144021519950659638) (lf 1187857) (lf 1187857)) (node (lf 11215908654132547092496) (lf 8265096200508301541416) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1008921229322158224) (lf 6936606350433440595976) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16712130743)) (node (node (lf 10268893319) (lf 9371783738148436525072) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974220161190) (lf 9371846811632964010042) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711884953) (lf 7010609501709550452748) (lf 16711884953) (lf 16711884953)) (lf 3375389))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 1144006672784883740) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551866551) (lf 1004384090159480844) (lf 140200551866551) (lf 140200551866551)) (node (lf 1941733) (lf 882795691481890852) (lf 1941733) (lf 1941733))) (node (node (lf 5033271307) (lf 92369915805724) (lf 5033271307) (lf 5033271307)) (node (lf 26941055082509) (lf 1144001175226941470) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 1004406082137194534) (lf 13893197963) (lf 13893197963)) (node (lf 16040943823) (lf 7674728343549600366652) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417992845) (lf 113262784528460) (lf 88520417992845) (lf 88520417992845)) (node (lf 6863008549520194945170) (lf 123156845821996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134705007206597) (lf 7674584199774221926408) (lf 134705007206597) (lf 134705007206597)) (lf 16846315707)) (node (node (lf 119307817394325) (lf 139647641436176) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362510361) (lf 13422362688) (lf 4362510361) (lf 4362510361)) (node (lf 1728715) (lf 7010609502809062080526) (lf 1728715) (lf 1728715)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 11342766215) (lf 12482723868) (lf 11342766215) (lf 11342766215)) (node (lf 532541) (lf 1004392886386851854) (lf 532541) (lf 532541)) (node (lf 16040911047) (lf 8707800041680603316260) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 107212987432990) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884133) (lf 94569274638376) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 1062972119015325738) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852679219)) (node (node (lf 12013707411) (lf 16643981379) (lf 12013707411) (lf 12013707411)) (node (lf 7852171301) (lf 123157382692916) (lf 7852171301) (lf 7852171301)) (node (lf 1827033) (lf 7674692286165279014920) (lf 1827033) (lf 1827033)) (lf 8523620417)) (node (node (lf 837756402512576650) (lf 92369177608216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576115755) (lf 1144037459110920256) (lf 34638576115755) (lf 34638576115755)) (node (lf 794719) (lf 7231871355800711905300) (lf 794719) (lf 794719)) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 2751766537) (lf 13825064988) (lf 2751766537) (lf 2751766537)) (node (lf 954873085387358340) (lf 122606553661476) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1646761) (lf 882798990016774186) (lf 1646761) (lf 1646761))) (node (node (lf 43432789811215) (lf 954857689941966892) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583335) (lf 900812289283194920) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412305) (lf 1098994319501459506) (lf 53331750412305) (lf 53331750412305)) (lf 136905641205941)) (node (node (lf 117108257235077) (lf 9371657637358869921808) (lf 117108257235077) (lf 117108257235077)) (node (lf 846776247694688404) (lf 9371846809433940754486) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5973385241) (lf 738667307924226060) (lf 5973385241) (lf 5973385241)) (lf 3326217)) (node (node (lf 8191075032088930599054) (lf 900803493190172696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224218816401005428890) (lf 15033172044) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1013431976446263456) (lf 9002857866071852417044) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 1008893184392282140) (lf 1400995) (lf 1400995)) (node (lf 35738356244535) (lf 1004380791356112904) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925315) (lf 936856485370658884) (lf 1925315) (lf 1925315))) (node (node (lf 92919001391241) (lf 878301993096364056) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417261) (lf 7600896314765679738910) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 950362886474530852) (lf 114912455614601) (lf 114912455614601)) (node (lf 1639370194458083372) (lf 936856480001851440) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 26939175854089) (lf 13087752250) (lf 26939175854089) (lf 26939175854089)) (node (lf 92484965266054652776169490) (lf 136350717116456) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 679955) (lf 7674485120582419595272) (lf 679955) (lf 679955)) (lf 17114783927)) (node (node (lf 10671546503) (lf 1116971880478670864) (lf 10671546503) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 9150512904345811009594) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679963) (lf 8781496932788888633356) (lf 679963) (lf 679963)) (lf 3490077))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 11543085084) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 950352989259120652) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 7010564478907416199204) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 107214597963804) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416781) (lf 1116979577060163614) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921869) (lf 1099000915765919782) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958119) (lf 8781587031169715273788) (lf 1958119) (lf 1958119))) (node (node (lf 114909770817679) (lf 1597516) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061901273685835922) (lf 9150404814656219037748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8117540287063797563540) (lf 7674593206973476683784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523833455)) (node (node (lf 972865490711134356) (lf 954846689523630104) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8120606745) (lf 622656) (lf 8120606745) (lf 8120606745)) (node (lf 1663131) (lf 8781496933888400261134) (lf 1663131) (lf 1663131)) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 113254932676636) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 1062972117136277518) (lf 1614019) (lf 1614019)) (node (lf 2040039) (lf 6936741474914936373286) (lf 2040039) (lf 2040039))) (node (node (lf 81000834017453136398098436) (lf 1008913529518686238) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1062952877763674276) (lf 7822230227550390878248) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131405532684431) (lf 122607492284464) (lf 131405532684431) (lf 131405532684431)) (lf 16846315699)) (node (node (lf 29139004497941) (lf 684626312492679184) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299797) (lf 837769590544482358) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023635) (lf 7674728314962298044424) (lf 2023635) (lf 2023635)) (lf 3195139)) (node (node (lf 10478164998020038606868) (lf 6715425574329711493144) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105016045559979) (lf 1117002666804346952) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843423) (lf 801722100888240148) (lf 1843423) (lf 1843423)) (lf 3277107))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342766217) (lf 16643981340) (lf 11342766217) (lf 11342766217)) (node (lf 1630279) (lf 14966587440) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 7231970447087142141994) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593097067841052678) (lf 1116999922052169780) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 130854635782310) (lf 1008898681950699560) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750363153) (lf 1062972120223285308) (lf 53331750363153) (lf 53331750363153)) (lf 1117027414004498612)) (node (node (lf 954846693886673028) (lf 9371702673355143708688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1098981675319459988) (lf 9371873831031705026614) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901705) (lf 6936723446222775697420) (lf 8120901705) (lf 8120901705)) (lf 3162383)) (node (node (lf 8191210140077751713934) (lf 1116976278525181976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026797) (lf 116562057658446) (lf 35738222026797) (lf 35738222026797)) (node (lf 827459) (lf 801730904363253796) (lf 827459) (lf 827459)) (lf 3260741))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 90117) (lf 90117)) (node (lf 88521290481808) (lf 9150485864056349065240) (lf 88521290481808) (lf 88521290481808)) (node (lf 35738221977629) (lf 123159530176596) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 93469226172458) (lf 942187) (lf 942187))) (node (node (lf 79791760605864921497911300) (lf 107212047613968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994520700901422022666) (lf 92369580261406) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893165191) (lf 122608298491966) (lf 13893165191) (lf 13893165191)) (node (lf 15906726091) (lf 7674728333653995716650) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124972175) (lf 900827140072210486) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605713) (lf 109962437656616) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206735) (lf 1099000917376532542) (lf 15101206735) (lf 15101206735)) (lf 8523817079)) (node (node (lf 1237015) (lf 98965710602256) (lf 1237015) (lf 1237015)) (node (lf 4228309031) (lf 102259682181178) (lf 4228309031) (lf 4228309031)) (node (lf 16711885013) (lf 9002776796880513089548) (lf 16711885013) (lf 16711885013)) (lf 3457297))) (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 837761893560287260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956063) (lf 122604673695752) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 765702099828031524) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793297612932) (lf 107212584878104) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124898341) (lf 9371783745845017919518) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564335817) (lf 1062972118612672548) (lf 14564335817) (lf 14564335817)) (node (lf 69826438324303) (lf 7010609522600271380530) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44533509398541) (lf 1335360) (lf 44533509398541) (lf 44533509398541)) (node (lf 100617462112403) (lf 100067101294636) (lf 100617462112403) (lf 100617462112403)) (node (lf 1744981) (lf 738678308946083848) (lf 1744981) (lf 1744981)) (lf 16712114393)) (node (node (lf 1677910025) (lf 9664299024) (lf 1677910025) (lf 1677910025)) (node (lf 4362526761) (lf 136351925076026) (lf 4362526761) (lf 4362526761)) (node (lf 1810643) (lf 8707745985290935238668) (lf 1810643) (lf 1810643)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 100059853537308) (lf 1368103) (lf 1368103)) (node (lf 4362592317) (lf 855760900584882188) (lf 4362592317) (lf 4362592317)) (node (lf 15369543845) (lf 7674692301558441803812) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 286748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059301) (lf 9371873817837565493278) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947140) (lf 1004406082405629994) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718415) (lf 9002893917958615629886) (lf 17114718415) (lf 17114718415))) (node (node (lf 720655664502898824) (lf 14228414548) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852171315) (lf 1116991671687970868) (lf 7852171315) (lf 7852171315)) (node (lf 729111) (lf 855758700152225800) (lf 729111) (lf 729111)) (lf 1148555360443678942)) (node (node (lf 3959660571) (lf 6641584554839210524696) (lf 3959660571) (lf 3959660571)) (node (lf 11511056562061215858712) (lf 13825065024) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 6510321741) (lf 6567779561946705330196) (lf 6510321741) (lf 6510321741)) (lf 3260715))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 2751782949) (lf 139646432968732) (lf 2751782949) (lf 2751782949)) (node (lf 55530505183301) (lf 1004396185324437524) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040037) (lf 7010609516003201613862) (lf 2040037) (lf 2040037))) (node (node (lf 774698310208405636) (lf 107213658521640) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819194023) (lf 9150404808059149271080) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092016033906830) (lf 122608700391472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 112434528969722038816768052)) (node (node (lf 83418980840614172431630340) (lf 900799095143366672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 927841584031465526) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023623) (lf 6272559594774731063308) (lf 2023623) (lf 2023623)) (lf 3293443)) (node (node (lf 10551960965571011592206) (lf 819738699360550936) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911276715) (lf 123158724870216) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517712) (lf 7010564470111323176980) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)))) (node (node (node (node (lf 548871) (lf 3440973) (lf 548871) (lf 548871)) (node (lf 123156108083344) (lf 113259898847256) (lf 123156108083344) (lf 123156108083344)) (node (lf 11658630518499585720364) (lf 139652204838996) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1990885) (lf 846774597218435122) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432583) (lf 878301992559493136) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550774955) (lf 6863008537417445982238) (lf 12550774955) (lf 12550774955)) (node (lf 44535120437257) (lf 1004393987374891044) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 882808885621522480) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 1008913531129298998) (lf 13892706439) (lf 13892706439)) (node (lf 1369121227708629008) (lf 8265069178910537269288) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709085524113) (lf 1099000918584492112) (lf 123709085524113) (lf 123709085524113)) (lf 16712130803)) (node (node (lf 3691241495) (lf 8264979093723850162192) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 12482773050) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272217) (lf 1062926485121531916) (lf 15101272217) (lf 15101272217)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 1008898681950502940) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216672799) (lf 1004417075240370184) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564549) (lf 801730896981262372) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 10939990040) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723179) (lf 1008893184392560670) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663051) (lf 950352991003951142) (lf 1663051) (lf 1663051)) (node (lf 1648386740300103758) (lf 7674701321951836094524) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 10035389090457605750792) (lf 927851487487967304) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 102816619585683) (lf 11543347244) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762089264516544363790356) (lf 6272631650169745866760) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816755)) (node (node (lf 84122774184073) (lf 123154966773776) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120623145) (lf 954873077803057216) (lf 8120623145) (lf 8120623145)) (node (lf 1827019) (lf 6936714440123032567822) (lf 1827019) (lf 1827019)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 10847144904496058220550) (lf 1144014369366392860) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 532543) (lf 1071979316256817164) (lf 532543) (lf 532543)) (node (lf 2023655) (lf 9002866882067200196644) (lf 2023655) (lf 2023655))) (node (node (lf 42333143965709) (lf 756694358199435294) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884139) (lf 9372062969021915398174) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114897932) (lf 1004410480452206634) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1941713)) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (node (lf 4094074901) (lf 1144013269854945332) (lf 4094074901) (lf 4094074901)) (node (lf 974871) (lf 7674647250169005228040) (lf 974871) (lf 974871)) (lf 9408965512754617893054)) (node (node (lf 12550660251) (lf 7822176175558769311768) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399027) (lf 14227767360) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241755165) (lf 7674584206371291693076) (lf 6241755165) (lf 6241755165)) (lf 3211569))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 2751782921) (lf 136347495530524) (lf 2751782921) (lf 2751782921)) (node (lf 97926681115943859833552900) (lf 1004410478975811604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16711983273) (lf 8781496947082539794470) (lf 16711983273) (lf 16711983273))) (node (node (lf 1171471) (lf 1008913530189774888) (lf 1171471) (lf 1171471)) (node (lf 16040583339) (lf 8264979106917989695528) (lf 16040583339) (lf 16040583339)) (node (lf 44535523155985) (lf 134155384815664) (lf 44535523155985) (lf 44535523155985)) (lf 136905641320629)) (node (node (lf 117108257235091) (lf 1143993478645252112) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460773) (lf 12214337590) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288981) (lf 8707529812508821061644) (lf 6510288981) (lf 6510288981)) (lf 3211529)) (node (node (lf 86441664369572064459407374) (lf 837753097870065688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029098) (lf 13825065036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8302034753247350751392) (lf 7231970434992514236436) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3244349)))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 139648178307096) (lf 417827) (lf 417827)) (node (lf 12685099180) (lf 139654620758136) (lf 12685099180) (lf 12685099180)) (node (lf 1990887) (lf 936852087324147772) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454789) (lf 89620398440472) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167038635) (lf 837756396404949022) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101460473106039095304) (lf 122606552743972) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1639370194860933164) (lf 1098981670956531760) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9346855575561) (lf 107214866481210) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 116559507521576) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 7231754255613330292744) (lf 1728595) (lf 1728595)) (lf 17114783987)) (node (node (lf 12282175639) (lf 900799095143661584) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220161174) (lf 1116994970222952506) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 7231970430594467725324) (lf 761931) (lf 761931)) (lf 3391773))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 900814488306286620) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819325087) (lf 87970326142988) (lf 12819325087) (lf 12819325087)) (node (lf 2007269) (lf 936838887815643172) (lf 2007269) (lf 2007269))) (node (node (lf 2885804043) (lf 94568939094044) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416805) (lf 9150485867354883948574) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772246155) (lf 1004407181648838694) (lf 15772246155) (lf 15772246155)) (node (lf 1958123) (lf 8707746011679214305340) (lf 1958123) (lf 1958123))) (node (node (lf 114908697059469) (lf 116559171977292) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929061901273753084066) (lf 136350985551916) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134705007206549) (lf 8707601867903835865096) (lf 134705007206549) (lf 134705007206549)) (lf 16846250171)) (node (node (lf 119307817394313) (lf 756688302966538264) (lf 119307817394313) (lf 119307817394313)) (node (lf 8120705077) (lf 113254932774976) (lf 8120705077) (lf 8120705077)) (node (lf 2056403) (lf 7231970431693979353102) (lf 2056403) (lf 2056403)) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3260781) (lf 11074183301) (lf 11074183301)) (node (lf 15503532199) (lf 1144016568389681180) (lf 15503532199) (lf 15503532199)) (node (lf 4362575921) (lf 950352989393338382) (lf 4362575921) (lf 4362575921)) (node (lf 16040911015) (lf 9002947946860493013028) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 900827138461597726) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 6715425583125804515368) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 1071972721200316458) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846332147)) (node (node (lf 7748434236364146507923) (lf 16644595832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852171285) (lf 9371954894725486215220) (lf 7852171285) (lf 7852171285)) (node (lf 1777863) (lf 8707709954294892953608) (lf 1777863) (lf 1777863)) (lf 8120967233)) (node (node (lf 33537050976269) (lf 9371702677753190219800) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 16643981376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 765693303735009300) (lf 778319) (lf 778319)) (lf 3162419))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 1117009263874179100) (lf 3288670217) (lf 3288670217)) (node (lf 1026930679425286276) (lf 122606687879206) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117019166727536808) (lf 936842186350526506) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 9961376916589078724614) (lf 954870334929666092) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040386703) (lf 92364077531176) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395977) (lf 1004407183125233724) (lf 53331750395977) (lf 53331750395977)) (lf 136905641074869)) (node (node (lf 117110136316053) (lf 756683906530738192) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098981675319574692) (lf 12214435894) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288969) (lf 6936714439023520940044) (lf 6510288969) (lf 6510288969)) (lf 3178765)) (node (node (lf 8191210140627843104918) (lf 83567984508952) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227823600260169882) (lf 16643981388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 9002947938064399990804) (lf 843877) (lf 843877)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 10603446300) (lf 1466531) (lf 1466531)) (node (lf 35738356244511) (lf 950340894362599432) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925283) (lf 1098992669026058320) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 107212584779800) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 7822257243650597011486) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512009) (lf 1004406082002976804) (lf 13490512009) (lf 13490512009)) (node (lf 15906726061) (lf 1062957271447273520) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361898505) (lf 109964249595968) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319406406334308386) (lf 139649252048936) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1745107) (lf 720657313366704136) (lf 1745107) (lf 1745107)) (lf 16577781943)) (node (node (lf 12282224791) (lf 9664200720) (lf 12282224791) (lf 12282224791)) (node (lf 4362526773) (lf 113262180548666) (lf 4362526773) (lf 4362526773)) (node (lf 1007691) (lf 9002857861673805905932) (lf 1007691) (lf 1007691)) (lf 3522845))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 1144008871808172060) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325175) (lf 1004396184787566604) (lf 17114325175) (lf 17114325175)) (node (lf 15906676933) (lf 7674647265562168016932) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 13086752796) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 10603823134) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162629) (lf 116009885630506) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718415) (lf 9002947960054632546364) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520417976457) (lf 139651063988300) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 765686706665242632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523800639)) (node (node (lf 972861642219094152) (lf 10200776728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362412057) (lf 139646433067072) (lf 4362412057) (lf 4362412057)) (node (lf 2056347) (lf 9002947934765865107470) (lf 2056347) (lf 2056347)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 127005875298439) (lf 116553870213148) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630403) (lf 122606285127700) (lf 1630403) (lf 1630403)) (node (lf 1892553) (lf 846767993437683750) (lf 1892553) (lf 1892553))) (node (node (lf 95117487743115) (lf 1116979577059827742) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062944631225090188) (lf 98967321215016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297862) (lf 116011093688368) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9224480056519836713138)) (node (node (lf 46731190542357) (lf 684626313297985552) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 102266795671606) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 8707800026287440527368) (lf 1728663) (lf 1728663)) (lf 3219847)) (node (node (lf 10478164998020038606860) (lf 810731500105793560) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105016045559963) (lf 13422395464) (lf 105016045559963) (lf 105016045559963)) (node (lf 1827023) (lf 846758097833033748) (lf 1827023) (lf 1827023)) (lf 3309875))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342749833) (lf 17046683676) (lf 11342749833) (lf 11342749833)) (node (lf 5302198343) (lf 122607493185586) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 7674692304856976687146) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365067) (lf 12080930868) (lf 87420906365067) (lf 87420906365067)) (node (lf 130853293572238) (lf 1116985074618204200) (lf 130853293572238) (lf 130853293572238)) (node (lf 12396644407632368042000) (lf 1071979319478042684) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1117027414004367540)) (node (node (lf 954862087250813074) (lf 6641602564839673528336) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 765688905688498188) (lf 5973286937) (lf 5973286937)) (lf 3293455)) (node (node (lf 88521357598865) (lf 10201071640) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738222026781) (lf 123159127523406) (lf 35738222026781) (lf 35738222026781)) (node (lf 827427) (lf 846766900637040676) (lf 827427) (lf 827427)) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 123156108132504) (lf 109961363914776) (lf 123156108132504) (lf 123156108132504)) (node (lf 35738221912093) (lf 9371954912317672259668) (lf 35738221912093) (lf 35738221912093)) (node (lf 106994141370981130044981282) (lf 846770199171924010) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869319544422404) (lf 878288798419763216) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994736881380184383522) (lf 9371702681051725103134) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8486430125394151096454) (lf 122608701145156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 846774590507466800) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892722831) (lf 107214598144054) (lf 13892722831) (lf 13892722831)) (node (lf 35737416572945) (lf 1008898681950797864) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573265) (lf 1004417079266902084) (lf 123709085573265) (lf 123709085573265)) (lf 8121147447)) (node (node (lf 1677910035) (lf 819734301314039824) (lf 1677910035) (lf 1677910035)) (node (lf 34638307680295) (lf 954865381221597242) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368537) (lf 846753699786522636) (lf 14564368537) (lf 14564368537)) (lf 3522833))) (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 92363272028188) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576148511) (lf 855758701561626632) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852630117) (lf 6936741473815424745508) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793767399558) (lf 927831143637172248) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 24741897609229) (lf 86866519392286) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399305) (lf 1071979317867429924) (lf 14027399305) (lf 14027399305)) (node (lf 69826438291535) (lf 8707709977384637136946) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44533509398537) (lf 1597504) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945179827) (lf 102266124582956) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045637) (lf 87970057420808) (lf 64327672045637) (lf 64327672045637)) (lf 136905708437720)) (node (node (lf 1677893641) (lf 9150512881256066826256) (lf 1677893641) (lf 1677893641)) (node (lf 4362526745) (lf 139650460008506) (lf 4362526745) (lf 4362526745)) (node (lf 1810635) (lf 8707800028486463782924) (lf 1810635) (lf 1810635)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137479) (lf 1008906378532012060) (lf 56628540137479) (lf 56628540137479)) (node (lf 35738356260913) (lf 950363984375562252) (lf 35738356260913) (lf 35738356260913)) (node (lf 7449927751) (lf 8707709969688055742500) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 1335324) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 116558836432926) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 950363986388828202) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958125) (lf 9002947961154144174142) (lf 1958125) (lf 1958125))) (node (node (lf 936828446616682632) (lf 14227767363) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 29140480991253) (lf 12080119860) (lf 29140480991253) (lf 29140480991253)) (node (lf 680007) (lf 882780298319101960) (lf 680007) (lf 680007)) (lf 1148555360443547838)) (node (node (lf 3959676955) (lf 6715371531134182948888) (lf 3959676955) (lf 3959676955)) (node (lf 11511308769138041061416) (lf 1144027563506122816) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 6510321693) (lf 6936714443421567451156) (lf 6510321693) (lf 6510321693)) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3178869) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 109956263641116) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336097181701) (lf 122605479002132) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876169) (lf 7231970444888118886438) (lf 1876169) (lf 1876169))) (node (node (lf 94567664820362) (lf 900812295390167080) (lf 94567664820362) (lf 94567664820362)) (node (lf 11476983951) (lf 100066832859176) (lf 11476983951) (lf 11476983951)) (node (lf 1712209) (lf 122609505796144) (lf 1712209) (lf 1712209)) (lf 13724904574675183108148)) (node (node (lf 83418980840616371454885892) (lf 79169937702928) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322573477) (lf 954863182198341686) (lf 134702322573477) (lf 134702322573477)) (node (lf 1630359) (lf 666609713886167052) (lf 1630359) (lf 1630359)) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 8264961083723387158552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 102816351084699) (lf 136352864600136) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890961569) (lf 7674647256766074994708) (lf 123709890961569) (lf 123709890961569)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 303139) (lf 116558433779736) (lf 303139) (lf 303139)) (node (lf 11658630518499183001628) (lf 136354475212896) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1876163) (lf 936846589766008882) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454791) (lf 107212047908880) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611234443) (lf 819741997895434270) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 950352990869733412) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772246187) (lf 936852081955274800) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892837519) (lf 12215148598) (lf 13892837519) (lf 13892837519)) (node (lf 1369129474381414416) (lf 9150512894450206359592) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027399313) (lf 1071986468652433516) (lf 14027399313) (lf 14027399313)) (lf 17114800375)) (node (node (lf 10268893331) (lf 9150422809263519252496) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322663) (lf 1144016568389730362) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 1098955282677366796) (lf 16711885001) (lf 16711885001)) (lf 3408153))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 1116985074618007580) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325111) (lf 1062972116733624328) (lf 12819325111) (lf 12819325111)) (node (lf 7852564517) (lf 846766893926055972) (lf 7852564517) (lf 7852564517))) (node (node (lf 1812045835) (lf 13087473688) (lf 1812045835) (lf 1812045835)) (node (lf 59926403964941) (lf 1116979577060065310) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 122606686961702) (lf 5302231115) (lf 5302231115)) (node (lf 1648386740300070990) (lf 8707718990081450033212) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 10035389090457605734408) (lf 13423108168) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133603213631667) (lf 113261241024556) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632852) (lf 738665108900970504) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816747)) (node (node (lf 88520954929289) (lf 136349106503696) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120623129) (lf 1008916274136809536) (lf 8120623129) (lf 8120623129)) (node (lf 2056415) (lf 6936723447322287325198) (lf 2056415) (lf 2056415)) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 102258876825628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592305) (lf 1099000914021089292) (lf 4362592305) (lf 4362592305)) (node (lf 1892551) (lf 7674728330355460833316) (lf 1892551) (lf 1892551))) (node (node (lf 42334217707533) (lf 819744752982736926) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 139648580960286) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 950373881993625642) (lf 1695823) (lf 1695823)) (lf 15973843152)) (node (node (lf 3422724115) (lf 16643981347) (lf 3422724115) (lf 3422724115)) (node (lf 7852236853) (lf 113261777895476) (lf 7852236853) (lf 7852236853)) (node (lf 103367511432038938879508502) (lf 7010609499510527197192) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523817057)) (node (node (lf 12550627475) (lf 8264898033328603856920) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399019) (lf 1144030862041055296) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305045) (lf 9002749779680795328532) (lf 15101305045) (lf 15101305045)) (lf 3244337))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 3288670245) (lf 622620) (lf 3288670245) (lf 3288670245)) (node (lf 117111478853765) (lf 1004417076045676564) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040009) (lf 9002857875967457067046) (lf 2040009) (lf 2040009))) (node (node (lf 43431850270731) (lf 11275624488) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040419471) (lf 102265856147496) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412361) (lf 1004410480989077554) (lf 53331750412361) (lf 53331750412361)) (lf 134706483601589)) (node (node (lf 117110136283283) (lf 9150296708473952649232) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460757) (lf 1144014369366474806) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973385289) (lf 882793497290637324) (lf 5973385289) (lf 5973385289)) (lf 3227913)) (node (node (lf 88521357582479) (lf 8264979098121896673304) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029082) (lf 14227767372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013431976714764448) (lf 7674692292762348781588) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 86865713807388) (lf 1351843) (lf 1351843)) (node (lf 12685050028) (lf 116009886015530) (lf 12685050028) (lf 12685050028)) (node (lf 1892547) (lf 1062952876890751036) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325701) (lf 107212584484888) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772115115) (lf 7379535385880762466334) (lf 15772115115) (lf 15772115115)) (node (lf 12101460473106039078920) (lf 950357388916310052) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13429720636300764741676) (lf 882809985133166640) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26939175854093) (lf 107214866579514) (lf 26939175854093) (lf 26939175854093)) (node (lf 32439284441139) (lf 123156577386536) (lf 32439284441139) (lf 32439284441139)) (node (lf 696403) (lf 7674476113383164837896) (lf 696403) (lf 696403)) (lf 16577880247)) (node (node (lf 10671546515) (lf 79169937997840) (lf 10671546515) (lf 10671546515)) (node (lf 1107986125593821334) (lf 12482871354) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761883) (lf 7674692288364302270476) (lf 761883) (lf 761883)) (lf 3440925))) (node (node (node (lf 2483101701) (lf 3539291) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 94563100622876) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 122606285062156) (lf 17114325179) (lf 17114325179)) (node (lf 1876165) (lf 1062939679261065252) (lf 1876165) (lf 1876165))) (node (node (lf 9597722763) (lf 107213926793244) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350157) (lf 109961766567966) (lf 33538393350157) (lf 33538393350157)) (node (lf 1053955576127045770) (lf 1004410480183771174) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17114718439) (lf 8781532987974186729532) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520417992841) (lf 116561319460940) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929043885775664726162) (lf 139649520484396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 6936723444023752441864) (lf 134704470204565) (lf 134704470204565)) (lf 1144052310303654074)) (node (node (lf 720660063086346376) (lf 83567178907672) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557105689) (lf 123151745384512) (lf 3557105689) (lf 3557105689)) (node (lf 1728667) (lf 7674692289463813898254) (lf 1728667) (lf 1728667)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 12282290311) (lf 109955995140124) (lf 12282290311) (lf 12282290311)) (node (lf 532529) (lf 122605076348942) (lf 532529) (lf 532529)) (node (lf 16577781927) (lf 9003074047650059616292) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136398098442) (lf 107212987531294) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304812884109) (lf 6862999535715749363752) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465358) (lf 1098994318964588586) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16443662515)) (node (node (lf 1220629) (lf 17046986878) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 136351522422836) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023641) (lf 8781496930589865377800) (lf 2023641) (lf 2023641)) (lf 211114286383168)) (node (node (lf 10478020865789331144716) (lf 6715389545532692463640) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558541550600218) (lf 1144050653250650176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1040479) (lf 6936741465019331723284) (lf 1040479) (lf 1040479)) (lf 3195187))) (node (node (node (lf 40133315338247) (lf 3416479) (lf 40133315338247) (lf 40133315338247)) (node (lf 92919941079177) (lf 14227767324) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 116009886548010) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 1062942977795948586) (lf 1925227) (lf 1925227))) (node (node (lf 9961593089371192508422) (lf 11544059948) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583311) (lf 927833887450071080) (lf 16040583311) (lf 16040583311)) (node (lf 44535388905489) (lf 1004417078730031164) (lf 44535388905489) (lf 44535388905489)) (lf 134705544077493)) (node (node (lf 117110136283269) (lf 8264898028930557345808) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675319574676) (lf 1144014369366573110) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120967257) (lf 7674584201973245181964) (lf 8120967257) (lf 8120967257)) (lf 3195149)) (node (node (lf 8191210140627843104910) (lf 927825091357048856) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548349) (lf 1144050653250650188) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 765702107344224292) (lf 876645) (lf 876645)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1144001175226662940) (lf 1351717) (lf 1351717)) (node (lf 69823350956091) (lf 122606285029384) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990851) (lf 6936723459416915230756) (lf 1990851) (lf 1990851))) (node (node (lf 6198790635083801870468) (lf 900809545872900120) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538393350187) (lf 8264979101420431556638) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027399365) (lf 1004407181514620964) (lf 14027399365) (lf 14027399365)) (node (lf 15906676909) (lf 1062963868517138480) (lf 15906676909) (lf 15906676909))) (node (node (lf 44533509398543) (lf 13086851136) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031301390908245950482) (lf 810742495222071340) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728707) (lf 6936642379230459625480) (lf 1728707) (lf 1728707)) (lf 2039929)) (node (node (lf 12282159239) (lf 1143993478645547024) (lf 12282159239) (lf 12282159239)) (node (lf 3691421737) (lf 9371873833230728282170) (lf 3691421737) (lf 3691421737)) (node (lf 614427) (lf 7674701295563557027852) (lf 614427) (lf 614427)) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 98960341893148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551833759) (lf 122604942131212) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906676901) (lf 9002812838871671652388) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403045515) (lf 109962102112284) (lf 10403045515) (lf 10403045515)) (node (lf 59927477723173) (lf 1144001175227039774) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388872717) (lf 122606955397162) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089199) (lf 8781713131959281877052) (lf 2089199) (lf 2089199))) (node (node (lf 114908697043081) (lf 13826023502) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074931) (lf 837768491838160948) (lf 4094074931) (lf 4094074931)) (node (lf 9002984002601856041108) (lf 6936741458422261956616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523735103)) (node (node (lf 972865490711134344) (lf 6715326495137909162008) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120705065) (lf 954876376337989696) (lf 8120705065) (lf 8120705065)) (node (lf 9224371956932425629850) (lf 738678309751390228) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162411))) (node (node (node (lf 1006706695) (lf 3244399) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 123151745286172) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 1004392886789505044) (lf 1663171) (lf 1663171)) (node (lf 1892521) (lf 855775192826642470) (lf 1892521) (lf 1892521))) (node (node (lf 95117487743109) (lf 1116979577060089886) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674252) (lf 6863008542915004121128) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8191291231262545068174) (lf 122608163455024) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007157)) (node (node (lf 46732801155093) (lf 9150269686876188377104) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995749) (lf 9371783759039157452854) (lf 103915996995749) (lf 103915996995749)) (node (lf 1827015) (lf 8781587002582412951560) (lf 1827015) (lf 1827015)) (lf 3227907)) (node (node (lf 85837127663780156267462668) (lf 7822230218754297856024) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399648939) (lf 8265069196502723313736) (lf 103916399648939) (lf 103916399648939)) (node (lf 2089183) (lf 882786895388868628) (lf 2089183) (lf 2089183)) (lf 3506487))) (node (node (node (lf 40134926016521) (lf 3178881) (lf 40134926016521) (lf 40134926016521)) (node (lf 92919873962120) (lf 6715371534432717832222) (lf 92919873962120) (lf 92919873962120)) (node (lf 13893181639) (lf 103364831109180) (lf 13893181639) (lf 13893181639)) (node (lf 7181262891) (lf 8707709972986590625834) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956875) (lf 13087703092) (lf 9731956875) (lf 9731956875)) (node (lf 130854635782286) (lf 11274813480) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085573321) (lf 1098994320172548156) (lf 123709085573321) (lf 123709085573321)) (lf 9150688575524852891828)) (node (node (lf 7822230218758660702340) (lf 774698305845559312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228309043) (lf 123157516910646) (lf 4228309043) (lf 4228309043)) (node (lf 8120901657) (lf 6936741460621285212172) (lf 8120901657) (lf 8120901657)) (lf 3375377)) (node (node (lf 123705863954585) (lf 1143997876692058136) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504349) (lf 136353267253326) (lf 33539064504349) (lf 33539064504349)) (node (lf 876647) (lf 936838893184614436) (lf 876647) (lf 876647)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 90119) (lf 90119)) (node (lf 123156108132496) (lf 1116976278525280280) (lf 123156108132496) (lf 123156108132496)) (node (lf 33538661785629) (lf 136353669906516) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 103364830920752) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869320014209030) (lf 756694357259911184) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10994736873683535806474) (lf 94568603549726) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1646665) (lf 129757338665068) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 936846584397054000) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480971) (lf 954870335600754742) (lf 10671480971) (lf 10671480971)) (node (lf 11215908654132547092496) (lf 11274911784) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027448465) (lf 1062972120760156228) (lf 14027448465) (lf 14027448465)) (lf 8523800679)) (node (node (lf 2080579607) (lf 100065222246416) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730988573316399126) (lf 1008908577555349562) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272265) (lf 882782497342357516) (lf 15101272265) (lf 15101272265)) (lf 3178773))) (node (node (node (lf 1597579) (lf 3539285) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 900812289282998300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216705591) (lf 1004407179635572744) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315693637) (lf 7674611236765148987428) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399556) (lf 954870333587488792) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403964965) (lf 927828389891932190) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564270217) (lf 1098994318561935396) (lf 14564270217) (lf 14564270217)) (node (lf 1648386740300103782) (lf 9002857882564526833714) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10035389073414974177288) (lf 139651063988288) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816485367955) (lf 11543248940) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 846764700003172360) (lf 64327135043605) (lf 64327135043605)) (lf 2056315)) (node (node (lf 10330573011789929414664) (lf 113259361976336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8120705079) (lf 109956263641152) (lf 8120705079) (lf 8120705079)) (node (lf 2056413) (lf 9003074034455920082956) (lf 2056413) (lf 2056413)) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (node (lf 10846928731713944436742) (lf 1116992771199516700) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4362592317) (lf 1004407179904008204) (lf 4362592317) (lf 4362592317)) (node (lf 7449927719) (lf 8781496945983028166692) (lf 7449927719) (lf 7449927719))) (node (node (lf 42332338626565) (lf 548892) (lf 42332338626565) (lf 42332338626565)) (node (lf 130303739125925) (lf 123155906297886) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 1004407181917274154) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040960209)) (node (node (lf 936836693155233932) (lf 14228676692) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64324987412517) (lf 109963242962996) (lf 64324987412517) (lf 64324987412517)) (node (lf 679959) (lf 936823494652854280) (lf 679959) (lf 679959)) (lf 1148555359906676926)) (node (node (lf 10671579283) (lf 756688304577249304) (lf 10671579283) (lf 10671579283)) (node (lf 11511308763640348606488) (lf 1008922871206674496) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 6241820749) (lf 7010501419716539875348) (lf 6241820749) (lf 6241820749)) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3195253) (lf 13355786375) (lf 13355786375)) (node (lf 3288670247) (lf 13422362652) (lf 3288670247) (lf 3288670247)) (node (lf 97926681079912863791333380) (lf 1004407180440879124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876137) (lf 7674692302657953431590) (lf 1876137) (lf 1876137))) (node (node (lf 94567463469188) (lf 900827139132686376) (lf 94567463469188) (lf 94567463469188)) (node (lf 16040419495) (lf 9371765736944066543656) (lf 16040419495) (lf 16040419495)) (node (lf 44535523156041) (lf 129757338239024) (lf 44535523156041) (lf 44535523156041)) (lf 13724918087123332661300)) (node (node (lf 83418980840616371656237060) (lf 1008885487810871312) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322573461) (lf 1008906378532094006) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023575) (lf 6936642381429482881036) (lf 2023575) (lf 2023575)) (lf 3350935)) (node (node (lf 10551960982613777399822) (lf 9150404799263056248856) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001260109995) (lf 139651399532616) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709622460577) (lf 9002812830075578630164) (lf 123709622460577) (lf 123709622460577)) (lf 3178813)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 123155503644696) (lf 319523) (lf 319523)) (node (lf 103916399665325) (lf 9372063005305799114848) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876131) (lf 855787294031331388) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370119) (lf 10939924496) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772000427) (lf 100066161770526) (lf 15772000427) (lf 15772000427)) (node (lf 12101460473106039095364) (lf 1004396186398179364) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 9224444023324234301610) (lf 1062952873400696880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600770206283894702214) (lf 13087719478) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369129474381381648) (lf 113260972589096) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 15101206673) (lf 1099008066416705644) (lf 15101206673) (lf 15101206673)) (lf 16712130791)) (node (node (lf 10671562903) (lf 102264245534736) (lf 10671562903) (lf 10671562903)) (node (lf 855784546461073558) (lf 109963645616186) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564270233) (lf 6936777489418304241676) (lf 14564270233) (lf 14564270233)) (lf 3424537))) (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 11274616860) (lf 99517145063557) (lf 99517145063557)) (node (lf 105015911309471) (lf 1004380791624548364) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778560549) (lf 855774093315014692) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 107212987154460) (lf 2885787659) (lf 2885787659)) (node (lf 33538393350181) (lf 10603724830) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772278987) (lf 950362886608748582) (lf 15772278987) (lf 15772278987)) (node (lf 17114718443) (lf 8781505966376422457404) (lf 17114718443) (lf 17114718443))) (node (node (lf 79724190736521) (lf 13423370312) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213598867) (lf 116559775957036) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704738771141) (lf 6936714436824497684488) (lf 134704738771141) (lf 134704738771141)) (lf 17114816699)) (node (node (lf 88520954912905) (lf 9372062961325334003728) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362510377) (lf 1117002666804314176) (lf 4362510377) (lf 4362510377)) (node (lf 1826971) (lf 846754799298150414) (lf 1826971) (lf 1826971)) (lf 3260709))) (node (node (node (lf 11074117765) (lf 3195245) (lf 11074117765) (lf 11074117765)) (node (lf 12282306727) (lf 1008908577555300380) (lf 12282306727) (lf 12282306727)) (node (lf 4362575921) (lf 122606285078542) (lf 4362575921) (lf 4362575921)) (node (lf 1892519) (lf 8707745998485074772004) (lf 1892519) (lf 1892519))) (node (node (lf 42334217805837) (lf 878301993499017246) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 774711499179786280) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806735) (lf 1062965521945559082) (lf 61028331806735) (lf 61028331806735)) (lf 1990771)) (node (node (lf 10403094675) (lf 16644333688) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 116560312827956) (lf 3557072917) (lf 3557072917)) (node (lf 1777875) (lf 7231970428395444469768) (lf 1777875) (lf 1777875)) (lf 8523817025)) (node (node (lf 12550627467) (lf 9150341748868272947224) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 15033172032) (lf 33539064487979) (lf 33539064487979)) (node (lf 15034196180) (lf 6936723450620822208532) (lf 15034196180) (lf 15034196180)) (lf 3260721))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 139646433067036) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276696404162) (lf 1062972117538930708) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2039977) (lf 846770192460939306) (lf 2039977) (lf 2039977))) (node (node (lf 43431850270727) (lf 13087604776) (lf 43431850270727) (lf 43431850270727)) (node (lf 12819161231) (lf 9371783751342576058408) (lf 12819161231) (lf 12819161231)) (node (lf 44535523123217) (lf 1062972119552196658) (lf 44535523123217) (lf 44535523123217)) (lf 136905641205973)) (node (node (lf 99516071190661) (lf 86871082516496) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 109963377180726) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901717) (lf 6272631652368769122316) (lf 8120901717) (lf 8120901717)) (lf 3293449)) (node (node (lf 105014166282383) (lf 102264782405656) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150619963546) (lf 1144030862041055308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976714698912) (lf 8707709960891962720276) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 954849988058529820) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 1004379691844468744) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 936853186835775550) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 878288798956634136) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633913990596238000266) (lf 837756397210255390) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027399367) (lf 1004400584444756004) (lf 14027399367) (lf 14027399367)) (node (lf 1639370194860736556) (lf 1098982770468175920) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 44531361898509) (lf 12483584058) (lf 44531361898509) (lf 44531361898509)) (node (lf 32439150206995) (lf 9371954888128416448552) (lf 32439150206995) (lf 32439150206995)) (node (lf 942163) (lf 6936615357632695353352) (lf 942163) (lf 942163)) (lf 17114783975)) (node (node (lf 12282159251) (lf 1008885487811166224) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220062870) (lf 1144016568389828666) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 680011) (lf 8707709956493916209164) (lf 680011) (lf 680011)) (lf 3473693))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 927836086473162780) (lf 125906229436549) (lf 125906229436549)) (node (lf 140200551866527) (lf 1004392886252634124) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876133) (lf 6936777502612443775012) (lf 1876133) (lf 1876133))) (node (node (lf 10403029131) (lf 100066497314844) (lf 10403029131) (lf 10403029131)) (node (lf 59927477755949) (lf 9371846796239801221150) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535388921925) (lf 1062972118746890278) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 8707800054874742849596) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059465) (lf 1335372) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061900174174208146) (lf 819754092523339828) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002018649834406084) (lf 7010510420318724866056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2089087)) (node (node (lf 7969714099905612644488) (lf 900803493189877784) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120606761) (lf 136347495530560) (lf 8120606761) (lf 8120606761)) (node (lf 2056395) (lf 8707709957593427836942) (lf 2056395) (lf 2056395)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 5100797980) (lf 15503646887) (lf 15503646887)) (node (lf 565315) (lf 1004406080526581774) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 765703199339659302) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136196747268) (lf 954870333990141982) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 846771849111306380) (lf 810740296198815784) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929432590) (lf 1099000916034355242) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880243)) (node (node (lf 46730922074131) (lf 17047249022) (lf 46730922074131) (lf 46730922074131)) (node (lf 64325524299813) (lf 139650057355316) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777815) (lf 7674701293364533772296) (lf 1777815) (lf 1777815)) (lf 3187075)) (node (node (lf 10478164980977407000588) (lf 94568200896536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105016045559987) (lf 17046683712) (lf 105016045559987) (lf 105016045559987)) (node (lf 778271) (lf 7231889370199221420052) (lf 778271) (lf 778271)) (lf 3227955))) (node (node (node (lf 40134925950983) (lf 3359103) (lf 40134925950983) (lf 40134925950983)) (node (lf 11342766245) (lf 15033171996) (lf 11342766245) (lf 11342766245)) (node (lf 1026937276495052932) (lf 122606956314666) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976939) (lf 1098971775351783466) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593097067841052682) (lf 13087637548) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 104465014505614) (lf 954855485616947240) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750395921) (lf 1062965523153518652) (lf 53331750395921) (lf 53331750395921)) (lf 1117027414004498644)) (node (node (lf 810731505810817156) (lf 92368640737296) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 113261912113206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288921) (lf 8707601870102859120652) (lf 6510288921) (lf 6510288921)) (lf 3293453)) (node (node (lf 8191210140627843072142) (lf 954846689523925016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222026805) (lf 17046683724) (lf 35738222026805) (lf 35738222026805)) (node (lf 942181) (lf 90170691289124) (lf 942181) (lf 942181)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 810740295393411100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356211743) (lf 1004392885984198664) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990819) (lf 7010510435711887654948) (lf 1990819) (lf 1990819))) (node (node (lf 7379382255801213173892) (lf 900827138058944536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 9150422816960100646942) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 1004410480049553444) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307833233580) (lf 1098992666072973360) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 26939175837705) (lf 116561319460928) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319405306755432466) (lf 810742496027377708) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1990867) (lf 7231790284410349322248) (lf 1990867) (lf 1990867)) (lf 991349)) (node (node (lf 1253401) (lf 109960827043856) (lf 1253401) (lf 1253401)) (node (lf 3691421721) (lf 116560715481146) (lf 3691421721) (lf 3691421721)) (node (lf 104576584825608356753915930) (lf 9002866868873060663308) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3473761) (lf 2483200005) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 12080021532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 1004400582834143244) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 7010609514903689986084) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 113260637044764) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 9150512888952648220702) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 950357389318963242) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958095) (lf 9003074060844199149628) (lf 1958095) (lf 1958095))) (node (node (lf 114909770817677) (lf 1117009268907638868) (lf 114909770817677) (lf 114909770817677)) (node (lf 3557187621) (lf 102266661453876) (lf 3557187621) (lf 3557187621)) (node (lf 9003002017000365523092) (lf 7674611221371986198536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 115457101795695841518534718)) (node (node (lf 972865490711117960) (lf 711652308303462424) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8120705049) (lf 1008919572671742016) (lf 8120705049) (lf 8120705049)) (node (lf 1810525) (lf 801728704534691860) (lf 1810525) (lf 1810525)) (lf 3195179))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 136347495432220) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 1004393986301149204) (lf 1613893) (lf 1613893)) (node (lf 16711999689) (lf 936839987327270950) (lf 16711999689) (lf 16711999689))) (node (node (lf 774698310208405636) (lf 10940039198) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 819747495453573160) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297806) (lf 122608297689136) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 66528305913909)) (node (node (lf 46732801187861) (lf 83572547584016) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995733) (lf 900819985864589366) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023647) (lf 9002947931467330224136) (lf 2023647) (lf 2023647)) (lf 3252619)) (node (node (lf 10478164998020038557708) (lf 9150395792063801491480) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 103916399648923) (lf 9150512912042392404040) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826975) (lf 1062930883168043028) (lf 1826975) (lf 1826975)) (lf 3178809))) (node (node (node (lf 40134926082057) (lf 3277185) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 6862945487022662680606) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 116011094507580) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 8781496949281563050026) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 878304194132918326) (lf 9731956871) (lf 9731956871)) (node (lf 130854635749518) (lf 1144006672785080360) (lf 130854635749518) (lf 130854635749518)) (node (lf 14027448521) (lf 1004410481794383934) (lf 14027448521) (lf 14027448521)) (lf 1103514964915290292)) (node (node (lf 954862087049461892) (lf 94567664025616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691405351) (lf 136351656640566) (lf 3691405351) (lf 3691405351)) (node (lf 15101272277) (lf 7231889365801174908940) (lf 15101272277) (lf 15101272277)) (lf 3408145)) (node (node (lf 123705863954577) (lf 7822320290746845429784) (lf 123705863954577) (lf 123705863954577)) (node (lf 33539064438813) (lf 9372062995410194464846) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 1062939682751217700) (lf 942183) (lf 942183)) (lf 3375433))))))
set_option maxRecDepth 524288 in
private def p29870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c115cd2108a63cb206bc215067608b411583c905220f9c14c8289047e00543b98d5f01ae3c4416382d11a9634fc1e78d508ee70cec1488215051208fc0298d21009e345401783e7053225f46ac8457045a18ac1ac8d5105860b4469f8d5b0eee02bc26082871e421dca144c3e70c82357c1448d15059e3d62144c3e705320a4431e82891a7e356c3bb8623067625f46ac822d0ecf02bc26086518d2a21343ab87bd050d0f9e148833b1a8e085411d82390c7a013c6ad8f6110a90a46116822b07920cec10a82910ca2352c3b38d5f06a60f9a3b3c2151e050f9e690805302a2090430583368523215c6a5822d04560f2419d82150522356c1688d5106960d346908d5f02a23c42148c3e71a7e0a6442b8d4b052235441678d15015e19e4116876690af08b414c83e7045634fc1e78d51059e345405782d11ab634fc33c87679e7e0a1a1f3c2c31aa20a446158d4a87cb1d9c42b4291852205447aa4291845a08ac1e4833b042a30a212dc8710f6908b619d82150422084c69f8d4b1e8a3c1411682c31aa20d2c1a68d211abe054478886d505220a4c1f183e707ca096a782c2131a96084469f833b042a3c14690805302a209043058641066e3d6c6af4f45842234fc19d82151e8a0a2431e82c704753d161098d4b042234fc10a82991e8a08e2144c0d710aa0a246af422b8676351c10a822b1e8e0a6411d82390c7a013c6ad8f61857234527a3c33b045608547a3863d047608fc16880531aa23d561a58d209e8f08ac06b8d5f10aa0a2469f8d5b0c4a3b4c42687570f7a3d024bec21500ae190c11f485581ae357c19d82150472014c1a98d208eef035c6af8d5b0676351c10a86770cf2357469f82891e1e08e46ac804f1a2a0bb43b2c4c112f90a261618f5881af356c19d82150c8208ec11f802f009e015c0298d151ab2348406b86790511035e6ad86270982115c34a885110aa1d7c3b287f70eee11ac0af80d7015e0a267a38d3e8457351c12f82891a960cf41a08343185619446a88d211abe34fc14c822b059e0b447a08d151ab61ef43df86790eae1d6c3e4884d0f6e3d541848695073617cc1248f5f84ee34e23dcc75f0f713d7602782408ca30cec10a8341068634843288d5e9eab1304783c6891ab130ae19d8215067a0d041a18d511a42357c161865180a6190412044d988b601b426c865109090a2619d8d47042a0a24690805302a230ac120860b0c7a190419b8d5b1abe3d547ae82a1056e3c1c69f4f5d84be0c243e487570f7a3d5c69f8f5b87ba3d661a68d509eaf19e41424f558512348410a833b00a630ac120860b0c82357c0a883371a8e0d346a883d70892355a7a9c7571ea31f241844f4f8d021a0c2de4c2b985634fc7a087bd0eae1f247a7829904be351c7a88d5107ae3d327a8c29904be3cec6a34f4185323d046a34f4f851234840a8833b042a3c446af834d082235427a6cf371aad30ae1448d2102a20cec10a82c31aa230ac614cf11185130ae1618d51045a0f8c1f383e505220a4c61586d518513d2e1848f498f6a21c43e44c2b9aa20cec12d8c29869a357a12dc2151d9605440298c291856096c22e85bd0a6605fa12dc621005a096c310802d0e3606741cb4289851234fc7828f4785860d2c6a84f05842a0cec7824f45809e34540098d47042a0ad415c8d511ab63c961ee8f249e871b5437c4f3b88a60c22144c2891e753d0679e82851a2a19e41698d5a85130a641a58d51059e0b4468a8d5b015e19e41448f3f8f7a1d5c3e4825f1a8e11541844f3b86960d4c6a88f3b1abd3cf6057829f05053cee12f833b1a8e08543208241002a013c7888d1507ae02bc14f8d5705063ce63de87570f923cde22483089e6b1edc799c8730f7d3cc61e683d11a960d746a84f2f829a0c623ecc7610fb13cb60e980af055210241418f2b9e421f9a794c45900ae190c2394f2788b2015c32184749e4b1a1414b4f238b0614f2790c8710f793c7e3db8f1d90e61f5278dc2130012016c18e837b04b93c66004831c9e2f155c1cb4f15906e1dda789c86d0fed3c4636a83369e1f085402b864304793c364288f0b90da1eb2784c629007e089a783c3dd1aa13c161a5834106a635446a58d5f07ba3c0e32086d5066e005412047738ee61fcc06b815f08d525f668a8d19028a04544be4f018b9a15fc2f54eff842201841254efd8efa3bee43c879c93c715343d0886f105527161de83a7077e27121d5c3ab0782278a77cc6d50c661bda2f3c5d90bce1d0c2db84da900b218c4024ef78bb2146c2bf85689deb17642c485ec99c3338c6708568988b311462385689de70fc4778c7330e621882777ced103f23bb60e4802c8d13116429a863f08ed1a1e34486870b793bae2c781bc9dd321d44104ee78392030a772c5c90a56075c771c82310de1e52770c5c503ae178c76fc79310ea20ea76ec4ad09893b662c385d909fa3b642d285e89db711f42704ed988fa176427e84dc9daf1cbc3a34ed58b2206f2346c7a5108221ea1f5c1c307fa0f4a0dfc68d0b7906d60df855703690fa61f585bb07d13b4e33c86929da306540e381f89d9f175c0e089e69673072c0f949e7883e02ea4efc9df16722da41cf8b4293bf27e44f3839b13bd2ce61d883a5167102ee0c581e4816f02dc05d85bc9d9b08441e682849d97054419a4ec9841a088a763c04d01c1) (ReplayFast.packedGroup 6 0x904027897b05d22b3c6ab497b9a2a17ec06b8d471a32051408a897a959f058413b8d390bf6097c6a38449159d2c7e107837f063522266a382c31aa2113c2fd816104be222417282e91a72355c567c3091e92215a444cd470586354422782c51a2a058411485fb04be035c68c8145022a222418387c90eae1ed47af898190ae01846ab8867049521ae107824904960e140308d5705d234622fdc6370bf5219e32382eb1ab9215e10783830492091c32380611aba0bb468c4855809e039a3b9c2e31a7117ee14c8d470ee617ea3fcc86d10a11dce14c87731a2a1fe402780e7017202d469f8d190d3e19fc6ae8d4702c2097c13b8d390c8e115477f88539e920c3a3fcc2990ee63454088804f01d11fce22b862b0a4e11aa3bbc21500a60da412047738532351c14f86511a7d1d9614c869e82c3351c10a816105321d9411e804f1a2a0a7c15c8d3f0ca2356a3b2c1610532351c31e85fb9ab60ae41508d151a7e013c05c80e6881321c43e94167888a0f3420441658fae21b43e0416182ca35440b08d5f1a8e113c3b28d1502ce1dcc2fa85fb0c563564787897d058e34fc05782870f7a1d5c3f387891a420d8c3bb47899a2a354406b81d308191e1e03685688ee7059c31e87651a2a351c0b28d51089e05846af80d7042a1ddc3c3822b047e0b1c1b18d3f1a42084405781d3081a1f9c3f587570ebe1ef443482870c061b963b986e48f0f1d9468a8d4702ca354422781611abe035c02b80531ab234840e98527081a1fac3af88690e3e1b9a3bbc1670c7a05940b082151a961ddc115823b00a60dd23bbc21302ce351c0b28d51089e035c16387771a7d1d86038856882cf1e1c4be805708b2351c0b28d51089e05846af8d5b0c6e18943b28d1501ae1d8423b852302ce0d8c6a586d10dca219c434875b0ebe1f2c3f5840d01960c320b3c5231abe189469081d30072103451787eb0ebe1e24434816707821b9a3b0c78712fa351c0b28d51089e05846af8d5b0c4a1d9468a80d70fe6352c1b18d2103a610343b087ec8fe705846af8d5b0c4a035c36887f310a21d7c43487e88fe705846af8d5b0c4a1a623c3c1611abe356c31287651a2a356426087870ec31d8442986988f0f35643b28d151ab605846af86251a8e05946a8844f0c6e035c3c38d21042a014c11f83631a961b4443587e98e3e1b823c3c4c1007a115c31281d30a4e10342358f130fd51d966a381651aa2113c06b8215009e08ac1628d3f042218dc11f87651a420d8c6a58777879e3d04795840a8ecb013c0b08d5f0c6e1d943b9c5230a4e35643b3c45908ed1d966a381651aa2113c027822b05a605846af8d5b0c4a0b1469f86790422035c3b28693109a21443ab875f0f7a1e2443482870dce000c00683c102c51d960b08d5f1ab6189433c8d470dc71a4c18482398512213a115c2150455059610a8165009e0b3c115c63704790596115835d1a960da469081611abe035c68a803904723c3c6ac84570c56149c1f3846b02ca13046ad863d0ca31a1434f41659a2a08e47878d5902c2357c315822b06d2348401c84570a4e035c1ae8d4b07ce11ac0a686d11a8e34fc32887570f0e1f24432816302ca1b8c06583c1077e0c1a328c0af04560da4690835d1a9605340b08d5f0da2084c06b8d470f7a1f4c79e8287063a3cc433d837f1aae35741788d3887cf053436882130fe61fe43ab87610fa61e2c43583e7063908e611583691a4200e41ae8d4b029a05846af86d10426035c16182d1046608d469f8d5b0cf202bc31282870f7a1f043ab875f0f0e213443287d7063a08e42608d5908b211dc29183e78dc60eb40b142398d2a356a115c1611abe035c4be8d590c5608ac31e8d5b047234542608b1f058608b469f4239842a013c1678238845b19e41088766845705846af897d1ab218ac22b8215047608fc16182cf05a200bc0298d3f1a2a356c6908211015e19e42608527050e11ac3de88710fe5058610a8641045605846a8836b058608ea0b0c22b045a0b1c1628d1507ce0584145865082c3035c6a3836f06ca34846a581d30072113c109814d08121f9c3f487eb0eae1d6c3af87d30f961e24797830907520582328cd151ab6035c4be8d5909822cf21f3c22b045a0b1468a82c71ab6190406b8d47042a0f241f3897d047e356400a84c11e22352c1e58d5705d234640a2811513010f9e68a8d4706ca352c22783cb1aae0ba41718d19028a34e408a826712e50a463ba828990e61f2a116c22b0c82035c6a382151e1e08ec11e836f06ca004c017804f1a42352c68a81d3089e08b468a8d591a8e08541e483cb052e355c34282e90eca356a116c213029a10243f387eb0eae1d7c3e987891e5e05841d48ace8457190406b8d47042a34fc108822b047608f41b7836506d6013c6908d4b1aa2345422783cf1e5908ae69f82110c82035c6a3821504560a246a882dd045a013c7a0823f0f7a1f041b783650eae1d7c6908d4b0f921f5c227830d1e5e04441bd837f1a72193c070801b04b90a2669f822b1ab619e4108836b059e25f468a8d59015e13043138650845b34fc320821507ea0f3c16e8d4b009e0d9411f422b9a7e190410a82d11aa208ac1e483cf1a960d947888015047d08ae1698d1505a2354469f821101ae351c116836f045508b61698d1505a2354469f82110c82035c6a38215047e)) (q (ReplayFast.packedGroup 6 0x192c310447f88fe00b2372c67b1d99180e3d58289061117ee10d800b1a620a64158829b0566345469f8d5b01723c9223bc00b1a6200bc021803f1ab2348429a815102fd103631c800b1a6200bc021803f1ab2348422c853508ed0d5e106862d06ae08821e2c6770d250a063de87b5050a0a0c2fe8007049509160058d3105320a6c14b8d3e846309b46a341cf8d3618820b3c00b067e34c2038c07104b9058602a86888017058413b800a81af073c0e6802c801708c469c8d3f042217ec0b0825f01ae18dc122800b1a960dfc12487b70eb61efc3ea81671aa20f3c58f86030509059e0b382311a7e08442fd80d7042a1ddc690814d063a180c36882871abe02bc1b58f5d1a29059e1188d3f04223d0442383cf015e35441678d148017058412f8d390016355c1c18d47089208c469f8211048a09243da87570bf63d42005c6371a8e085414083c50016113c6a8835d04820bd4027897a80170a04122800b046234e469f85fb02c2097c06b8d470dca354458e822f06c634843ba8d5b0cf21dcc3ab87c90fce0c1c0b3840c8eeb1b141e2cd5d1a8e08c40b083c50bf6097c69f8d39048a19ec7a9877384221ed43de824b0ebf001c14346e586ba2c721e2c4551a8d0a0612282311a7234fc10885fb02c2097c6a382811aba19ec1e2824904963bfc1bd80071a320a1c3de87bf0eae1d6c3e4885b1112113c6a88d2907ae07bc22087370d4d0f161188d3f1aba19ec10885fb02c2097c6a387b50f6e1d5c3ad87c90f7e0a1c0578d15059e0f12140c2311a7e08445678f410dca0a043b946e5846234fc1088acf0bf60a1c33c86c51ab518064398774878b3cec6a84245846234e469f82111a8e17f430086471aba0f14372837b06fe09141c18d4b1aae1dcc3de87c10eae1d7c3e4875d1112113c6a882cf166e34540a58151015e003c01c8d208ee708c469f82110bf61e22372c161078a34e41188d3f042217ec12f8d470dca001c05782471a2a1ed416787571e063542372c1611a72191c6ae85fd046234fc10885fb04be351c14387bd0f7e1d5c3ad87c90f6e091c0308c28878b34e43238d5d0bfa05841188d3f042217ec12f8d47078a013c1178d1512f602bc17a82871e72355a1e2c5ff02c218dc1188d391a7e084412f80d7042a090437283c51aa20d743bb8d4b1a4230ac0a680070ee50f1637281611a7217f41188d3f042217ec12f8d47089e0f1414380071e96091a1e2cd47089e1b9410a81610c6e090469c82311a7e084412f80d70f7a1efc3ab875b0fbe1edc1e28247000e30ac6a583650e3e357a372c2310bfa34e43238d5d0706355c69f82110bf61b943ab87bd0f130a1c0598f048dcb351c10a81610c6e090469c837f1a960d746a8844f10ce348400585fb04be1f243f383070f12059e08881d301be3452005cb3d1a96002c0098d390bf6058412f8d47042a18dc120836306ba34846a8844f1e561ef43ab87c90fce0c1c08886e50c8e35740b38d19022a03a468a47899a8e113c2fd80d70819059e1188d3f0bf6035c6a380b505ea34546ab81d302cd1b966a38b3d1a96004c10a800b02c218dc120835d1aa2113c11885fb04be3cac3de87570fce0d8c69086e51a7234fc77f8d19016a1e22795c6e5015208c469c8d3f042217ec0b0825f05060a1c79885fd0cf6355c77f8f199aba3c1617a8d188dcb2cf46a5800b0152004c1188d3f042217ec06b82150f6a1edc3ab875b10ca1efc14385f50c0619e46ad863d04820d8c1b28d210dca357a59ec00b015208c469c8d3f042217ec06b8b3d0f6e1d6c3df87d505060a1c1e786030cf235446ad863d0eee34840a6837f06392cf60548c2b04622cf2615c2311a7234fc10885fb02c2097c06b85fd0bfe0a1c3df87c10eb61d7c3db87d71e09002e05482311a7234fc108816104be035c0058d4b108e1efc3e0875b0ebe1edc3eb8c2b0bfe3c161bf8f19048d30ae11880a90016352c42387bf0eb61edc59ecd391a7e08440b0825f06fe0922423c2311a7e08442fd8f41050e0f3c33c8d5105a2356a005c0a9046234e469f82110bf6058412f8c2b1e0a002c6ad82dd0cf202d41438d19017b1f043dc8efe80173c146158d5102c208a40548023046234e469f82110bf6097c10a82d31a2a2cf4124824b1dfe0dec0058d1906620cd405e83c90e620fbc36786d505060bd46af87c11aba1d7c33d88470c0a18ac6ac86711e512cf60b082311a7e08442fd825f1a8e1ed43db87570eb61f243df8f41050e0f3433d8d571aba0bd468c844f16793c166158d51015208c469f82110bf6058412f8d470bfa0a1c3de87571e071f2479d4c2b82c202a401182311a7234fc10885fb04be351c1688d5b0cf20a1c3de87bf0eae1d6c3e487b7166e0dec12482470c8e01846ae8c299a320bd47a64b3782c208a469c80d71a8e085419883d71aae11241c18b36959f1ef43ab87c91a8e1154444c5fb02c2097c1848d4690cf0d8c1bf8d4a8ee70c7478f82468463058412f80d71a8e222456782310ee6113c2248d511aae1ddc1b5835d1a42357c6a5814d0da2084c6148d3906fe0c743ea875b0f6e219c1244c299a8e1dcc22482e31aad1dce6148d570ee6083c6148d570bf6058412f8d4705d234647a58980985330a43ab87b502c2097c42b8f5e985317ec0b0825f1ea2351a59ec115060d2b3e44482150c6e) (ReplayFast.packedGroup 6 0x3d8e2b984f90bc51fee28d87fa8f4f1fc43d34f6188720e4a3c7c86f0f1d3d7e387870b0c4121a643688689e4b1aec26d479d9e4a1e727aec72d0e5618827adc02301cd3d6628f872b0db53d562e884f30bc53c8e28d8f229ea7146c29d45378a3614da7a8c1c307f607623c6c7930f191efe0e081870f7e07927a6c1871aad029e2ee843f0d7a1d22052c0a50022029a7a3c663159d3d1637586f10c413d060ad8d218a2a34823d2c3150f4a0fac42087e49e7f0c841f44f39862a3a8a798c32107d91abe3578f2f8d6a1882795c59103713c9643c88389e33066c0f94f078b222602782c1c901f607c243bc87910ed3c0608981d69dff1c440cd8d5f86420e4a6aec2950c41356e217819b167110c612b8398848b10c41224d578bae106c0e281e49a7f1254410c8211a7321d4400482390de208a698c82110ea1e32694c82110ea1e7a690c52d1a33208c437879503b12c763248742959f1c342ee86590c421cb435787429303064c0dc486b90821e923c9c8750f25215e0c9871907251f4e0e08ecf0f7f07643dec79d10f21e423dac18f16711eb62ec8f008ee71c343afc6f30eb3160c3924657839207ca111c0430445180e04185fb8f6a21c43b443458cae19542b442458e5e08c638c874480e3085c32b807082cf03a46a5800b1a6208346a3824502ce0a6414d82b3056234fc6ad8d150d0a02e42068d21007e0d140a682310bf608943d488710fa60c7c3688c2b1abd17ee6a3800b1a62059c1598d5b053634fc14c86850c461a7a2fcc6310d3d103602680e685130a3c310416782ce351c2fd8d57001634c413684490c060a220b3c0e902ce352a1c2c0b901bd0c5e3df88730f960c32122cd47001634c41368d4701d2352c18b8d15001634c4158840d1a8e17ec6ab80e91a960f4469f824505ca346418b8d15022a002c69882b1068f1eac43987cb06150c5e2fd8d5701d2352c1e88d3f079635441e482c9082509162fd8d5701d2352c1e88d3f04320f246a3800b1a62083469c838504c2091468c82ed1aba191c12487b510e21ea418b8d151852356c31482b3068d0c5e0058d3105621d7a122cd47001634c469c826101d2352c2fd8d57070a0f2c6a883d11a7e0f2410680eb00c20bfc123868b0f6a1edc43888730f521d641228289062e1dcc68a803b0156088c2fc800e8ee7086405c82c9052d091610c800b1a620ac412280b91a291d7e0748d4b001634c419f826305111a2610683d1054e3d5a2fdc5fb0463002c1188d308bf703a46a5800b1a6208342fd8d3905c60bc41778d471a7e357468c829b12f61f0443687ad08190d1e0748d4b001634c414483471abe0d14690820d044600bc0218f068bf703a46a5800b1a621a2419f85fb1a7e002c698828911121ea468c887105ea1dcc6ae46898bf634fc0058d310536351a2fdc0e91a96002c698821905d6351c6ae864710d61ed443887a90bf60ac415782b31a2a35446ad83d9185117ee0748d4b001634c4206c33f0513002c698820d043e08840178043007e18b46ac8d210d12357a074c00b1a6208346a3826d01d22c742fd840d0f5221c43da82891a721d7c6ab87bd1a7e0ba44c08d188f7b1d7c6ab82891a7203a458e85fb081a1ea4438800b1a62351c136877311123c623afc2891a7203a458e85fb081a1ea443887bd0f6a002c6988d4704da08341c188570492091c69f85fd0ebd1fae2c6872485130a246ab80e9163a17ec20687a910e21ef40058d31041a0b8c17882ef159e34fa2fdcd47001634c415785fb1aa10a266a3844901d22c740058d3104da086c10682891a7e0b9468c87eb1a2a30a46ad862905660c2414082208fd703a458e800b1a62351c13687ea98531a1405c82cd052d0a266a3844901d22c740058d3104da0a6c14447eb85620454206847785020c1a144c60308190a0614487aa81d3002c6988d47079203a46ab844908ee34fc1ee8d5106920abc14087ad10da1fac20547e78706191c3f344779a8e03a46ab8449001634c4136829b08ee3544301828088ef03a46ab8d47001634c414d8449079209b41068477081a1ea43d5887110e61ef43e58f3d1eae0c1c68a8d5b02220b5407244779a8e002c698829b04da083419d834f06a234846af84771852088c3d488710f7a3cf47ab82851a2a356c33a82d5185718e434f4c29801634a4698440d850235440058d311a8e09b46148c2a8503002c6988d4704da0d2420640e98792002c6988d4704da08341f183d71a7e354414d8349081a1ea443887bd01d2357433d828481d3002c6988d4704da35441a48d3f053610343d48871041a0bc41408d3881cb039400980e89d9b16440dd4d298c5e05846ac4c2b801634c41068221043e18b423b8d5e9853002c698820d06c20d7c6af8d210c5a00fc1124b3d8dae15a259bc56703752c760058d31069e0d4469088671abd2b56260869490cf086c43347738cf61dca567cd5d1a3225ee33d8846881b002c698820d08192226030820d1112092c2f985fd04421f544234889841a1ed43db887110e61ea43df82210bea211a206c22106ae087c3148d5f081a356a2f3c5530aaa179a3f6c85f0fd9219e0a883671e21211e05982868ee7191c3b947fb8b9a14ea3f3c20d04c60922235c457098211aa3eacf210f511e2641b87fa8eeb096c3d4475b95ae2b541fd8a1e8eaf))) (q (q (ReplayFast.packedGroup 6 0x404e0758126a0231674262500f809a037a806c4391f51402e38a83250db540263109007895e1ac426d5005839607e2801c047013d400636184de9fff1254410c8210a513fa60cb8fe890ff1e8440b887e9ffb3ddc3a14ffb88f6134a7fcc04b08e13fde05a80e69feb16242f44ff3830e07040f14ff188c23edc2618fef901a20927e4c5c708c23f247db4d39891e34e42614fed832a00b27f5c5b909c53fa619181528e0318fc23946fb8e02182c37d4fe78b1217c223bc4771d913f962ce84d29fc706540a94fbb9052207a418c4391f751d8e3b188309fb7161c2f44fd58c6a11ca698cd31034d3eee12782fe9f53093c1cb4f6b8b9a15fc2f444d1895a13427b1c36304ee0e527abc5c51e213d06190838e9e7b14dc7a9817508e53cb629b8f2580aa11ca78dc24f071d3c2631a846e9ddf17342f64ee5808e012c29c419d833a3b86033856890ff174c7ed48798b0a3f5243ac5911f9921ce2e48fa88f7f175c3df48718b923d021f3c34307cd21be10b8f1a90db084479648638bbe3bba430c5151dc917462e88ee090bf15b47dd422d855a08b242cc4ff1e49213e2ed8f6a908f17447b142238c5e088a107c20f108d11ae313846a87570ef41d5484b84223cf2424c2111ead21061068f0883cf175c0f34247841e091a18ec21306390c6e109831a863f084c18f431984260c62125c20f049509261078248850f0844143428384220a0a142c2110509119e22b846688d3115c2344221841a0882113c20d044d134e2e984d28a5b145429645298a2a14a20f5c5d703d5078e2eb81e283d3175c0f4473f8baa1cfa26bc5d309ad13462e984d089ab174c26a4225841a089210fc20d043d1e664208798801f21b4007476d90da1db23fac8730fe91eae43987aa906f21cc427480d90c620323c1c8630f051d76437875c905b21d4416480990ea2022417c879105d1f8e43c87e28fdf1fbc430481d8fde20723fec7ef0ff91dee41b877a8edf20dc3b7484590be21fa3f0c85f0fc11e2e42f878a906721c4419483590e221623bcc8710ef118164248604906721143024831909618122cfc8350b3d20be418859e905b20cc2cf454d905a1532415c82f0a991d76415854c801f1d74007424d841e09327f0c18b03cb175c0f24f118aee178e2e885e293cf175c4f34b1d8bba2c7276dc4ff1db5195e2ef86568fe701043f9497b842225ea76bc21b1e21352e2ee8ed684830854120423f842a08fa237c45908dd11d622c84748db7147c36d41538a42054a11dc215047508f610a823c84bb085c12e45ef8bb217ba2f6c5d90bd917ae2ec85ea8bd317642f4453f8a3614fa29cc51b0a7114f628d853c896b117425a447188b211c2239c45908e513762ed84dc8be317642f8448588b6121214bc219052d137e2ed84de89b7176c26d44e18bb61382271c5db09c51d2e2ee874a8e8717743a147478bba1d1a074c0e91a950cde10d83368673086c19c433584360cd2198c21b06610cce10d83329d97086c7654fdf83263b520fbc5df03ed07c62ef81f09673177c59c41f38bbe07ca0fac5df03e91d162ee87448e9317743a44f89885e3e227acc7131eb130a610c8c289da3177c7684fbb89ea3eea7eec72b1e8d07e62ef81f89fb7078c2ce84d29fb3011404e4b1d8e2e2c72325c64b0ce53f5e2e68f74814f1c340534fd5837206f40b58f809e0b177c7824fd3893615a23fcc42f03360e4a3fbc7f90fed203e420880e9fa311ec76e84911a7334e44044fcf832606ea7e6c70d0e4a1bac7a34fcb8dba1c927e4c821091d3dbe0c78f6e9f8f07f40dc4fc583fa356a3dac5d903fa1ed27c2c1731f093f0e2eb818703c93f062e4815b1ea13d962768fae9a9b08547b2480390de200a295c51502b63d44771852a8fe301fc6a6479b8fe21e6a76dc6bf1db53e4e21f8f929f7f0db40dc47d790da1f5a7b8c729084e3dc27b9c5d903fe3dca7dec5dd0d761d0c2b181051ed53eee03e8461092908c62ef843d04613ee640987fe9db7177c0868eda9f6f14542954fb58196076a7d9c5d90bda17a47d8c50f04053ebe23d84929f5b204c3be43918b960e42690c5c91a413eae2c887249f53057c6904fa78e1a1c927d2c15f03b11d8e00788370ec53e8e31886209f43026c28681488177175c21580ba848b17741224f2588fa3c927cfc7930efd1e163f88784902721e44094f7b8bb207f47bd4f9d9eb23d1a7c9c5dd1f253e6e27885c50ba212b47cb877d0f0621e44318813107e134c2a085e29f3314542b7815f0dbe17242964f97819613ac0944f958af201f423d84ef09253e4e35e87469f23155c2b387249cbb15a433684849c5f350c72e82651c5d3e3e080820a81f7063c2ef81fb03e206f40dc80fb02d23e027c6c15b03b114ee28d853a9f1705d40b6802c9f13177c0cd81cb03f13e1e2b2856307250e4606581d6871f0e3c2b383909f0b064c2c281b89ab7177c6ad4f838bb23dea78cc5a90b423c62775c09b1dd53e06048808b00593dfe28a84610a513df602280e29ef7162c2f646c18d823dda7bcc47b105321e4414854c9eef1c4c38b86209eeb176428485870bd1206643188189ee7143c2f74f71862a0faa7b7c5df086e2ce229dc1730a7535767788d5c9edb147c2de4d5d885a0fb41f7832d1ab93dae28384e09ed31c443924f678a92069a7b2c6370475) (ReplayFast.packedGroup 6 0x43c0978c1e9e070184125825b1e052e760988c7096f344b461b8c93059a328c16480b90532157c2ee85610bbe0a2c5bc8b9d194a0bac1738c9d19160e5c1c18a90973b17742ef8c9b053219dc42e8c8b05c632742228ab096f3324c6518c370172176c2ee8b79173a2bbc8958ca50cee217464582e518a203c42678c712272264242ec5db0bbe2172895c5db0bba2e7417682e718a203c46388991027609f25bccca3193630dc2ed855f0bba1584895913b194a0bac17682e7193a31446458425088a0184123825b0f920c1c078839716f144ee05c85db0bbe19dc89d8c8b10bb191c353885d106a1ee43e4824b0616016c0308111021e314289dc5db0bba0b8c172824f193a31442128b7918e203c42678989227304fc65051378c8e444256ec42b15b944d60dd820492f316bc2d68978a25b08a4895912d226144ce2af8551225d44c62ec8b14a25f1c9432c8f44a25b1d4457e51098de64422895c5dd1635422e2b5908aa2531884893c6b30d1d25e619083f092eb25e44ba875112e544961bf8ae4a247018c0874cb79a1a0bc465b51178cf60cec14c85db0bb215842ef8551222e02bc0888115023e0a1c1038c4f183a1f040318f0b021e004c8908c7106d208a40dc809ca24300ec10f511f8bb2177c0888207191144761a5834f1c91446e2c685910145446601a8ec8a22f02bc88ac67b22270c2c799828685230a44069511186163d2412549358be617f434a4933926a24cc016510f8ace1d0c17887449c771b5419a4e2b808a04bc8734de5869e0d047154dcb9b9637941a78e3a9b970cfc1a08dca8d6f1adc24084daa21b12847fc51098b2205cc884853ca0f313ac83c479d8a5a3b8c1c845418a8215242f1879d03c9442e6c28e2d057e3a3a884c1930376441e0258635094211ca42ac2c510a9441616390eca207005c01280dea18313cc860510186f2054419c50f1a20243c46be82a71ae543c615690f0a203365c72282a51cf943fe87f82a9057638a287fcd81054635da87ec013004605e287dc011003a05e287cc63d047940d62b59034830315ac0c050f787fa21ca87ac0cb025908ee320823aa1e7390c6ca82b11d1943c615f8e24a14b42943cf4edf9dbe076a877c02302fd379e6f38e3d06a6370a6f3c351069e379a876c63d04751656026817e83bf172c06781dc83ab07542ca81dea1d71d1c3a487171eb943a602890e7816a0382872c0b901c1438e02980570a71165e3d188190f42175c078847b0eba165c26950e18a6e3d4c02a8176a1bf169c2d483eea1bb0a2c16c50db8d7a1d243a385550e2e169c29c8f530c7e3d7286cc4b10059435e27084df0aca16e40fc50d5809a014429c4eeda19a07dc0fa81991dd9434e7bb874881ff03f407f802ca1a3024c046802c8d831d143608746a183118423d85c12181433e0e581f4a19b071c0ca81f28ffb1ff42334fe3838e3f8a865c9e9062a27ba864c04501c1431e06584611ad1431614583e89fdb06647f649ff8ade15e44ff50c3820207da7bcc5d31ef1430676e880b217f200c24748058b0e142c2f8454d900a15327e1c1c11f8542f625a85bc8bdb155c2f650b7a16e42fc85e8e6f057635ea85fc29b05620abc6be50bd85460a946c250b7a16e38b46b882a91c4542de85b8d6f056a389285dc29b05660abc73e50b985460a9c74750b7853e0a746b94e779d2636341548e76a16b014c3208240a16701543b344a3820a052224bc4a3092e15a2500c56b0ae215b450050b1820607c2857c4611f6d42b635f84daa157140c2f750a985160fba853c2930c413cce79987caa14b1e4c0ed50a38d7a1d22850c7990fc906063ce908a82f7060400a817aa13f13dc06585d0a13b19bc5684f018cda2ca2698c187038215c40ad85c91a6214b440f88271df61e6c78081e2a13720bc3c84ff18ada3fc284cc1e51a5214b284bc04f01bd425605f802ca127043427150918b4a17a2847c6d50df9423635787429a971af46a5412b80fa04aa845c5c10bc5422635d84daa10f1184758508584aa00b2841c7450e923e9c396872b0c9218cc31050819eba1d0a83fc25104f940a677d9028a0fb19fc310503181e240c426a507b852a0fba83cc0f1024d41de07881e2a053071481447fd8ffa1eca83ac63b08e541ce230815f10c141ae3a187450d42105c83584d6a0e3070405d506f83820792836c4850ad13fbe0788ffa8a53171c76e8fef0a5141ae40d87a703cd41a63c88efb102640ce81981e2a0cf18fc237506583220282831c72f0e9541860c981bca0bf11f426d505d9e0a21e282dc1c103b14166256882ea0af1c2c36d505580a211c2829c5670371414607881e6a09f11ec268504d83f2412e08381090059412635186e2a08f1e742f15045813206d2821c70d0e8541062a98565037519ae33586208c87190c3b3503f89ee178a81ec3711df20de281dc567037920fe40c883ea073063c0de5035a06a14b281bcfb7206b3ba441d85e2a06715242694fe1884a07147f050318b3a078a777c57f1ddd40be2c385090be140b621e81f2a057117c2624d3f88c2171c69f8fb6a05310a47e1502780a211ca812c0b501c5408e2b381f2a04311ec078902110fd34c6698852ca043200c2494f67892a124c2938f66a03f1c6421e874aa03b132480dc80d0f2d406621b90178e5e1d1280ac8190f45)) (q (ReplayFast.packedGroup 6 0x25d2048c49f01220cec14c808522421eac3e5821d018a0b6c1e8828308890f46039833b22421ea42048f2104b617642b085df0aa232f460c83d1226a31e224fc09106760a6404291210f621dbc3d4877904b600ec207849f171a33a460e8cad196e0b9462a4cb78bb2177c02e81130102067c1028c78983b017c7814a7f8bba177c22082e306f629fc6564b8d971a0bac66f4b8d8bba0bb41738c55195a02ac02e811301e629fc215841f0d1310945c6449f81220cec14c80852242047c344409186760a6404291210f561f2c2ed85df093e307404880a9061604448918c2c983b1a245cec5d90bbe04441038c1c81230214062821d01221a4414c82db093e0a345ce4c2d8bb2177c6164c898bb2177c0698c2d822204541038c4e973b0cec89087b11e2a00ec2ed85d90bbe2e740698111022a081c8918c4e973b0cec89087ab0f9612fc2608b9d220e34125cec4a51e95127e042803b06760a6489087b11e2a024464487a904b6176c2ae855f0bb215842a88c23197a2e7461684bf09823394670849f0a22050463c4c2d8bb2177c61680d2973b001c0558c5505da0b945ce8ce899131a4410e86e3818a09fc16d40918dc6339c04286e3109202bc19d829922421ec478a803b0aba157c2ec85610bbe15446118c8901a631e410282070122026c0a08ce5097a41d467043d186760db41af8ceb19b20f441be86d1063532262ec85df185b04441038c7891130e0c124484999ce0b2c65e46e386760a6404291210f561f2c2ec85df050611143448111040e321a344c7ab0f960a64185444585320b2c644428386760a6404291210f561f2c1418f37053244843d587cb22810d1e2ec85df227d0a0e04280af06760a6489087ab0f961ea4790825b081e17742ec85df08820dec88b82870bfa09241858111223e081c1788c72810b0a6419d84450506021437182d5059221243d4825b1e421a2460c8347185a3344680862318b222244bd8cb6983332f46838cde868f0a6416a88490f561f2c3d48f210592322433c8287016602a4185811101c200440228347183132262ec85df22751a2619d8c890d1144ee1858111040e31da644c33b17ba21261068223043e088401f862d10912f763d587cb1e6d1a266118ce7197a188c314867918aa08843ea86888dc70a6461e86e30f561f2c89d43478bb6177c0548003021e087c08883468d1302cc1434085991230f4644833b088a0a6401a821f0f523c8412d828305aa0b246738cbd1a0e337c33c8629067600d410f87b307ca1ec43b787a91e42176c2ec8287000e1a543448cd906be31940d280850102121c0888bdd0a223392644c33b088a0a6401a821f0f561f2c3d4825b227644f48a0830b0bb617642ef81110232081c62780b505ea0bbc0878c8918e6016c78151418bb2177c185913f8222081c641513d867600d410f87ab0f961ea412d913d0bb617642ef81110232081c62780b5021e016c0358c730706091a89ec44d060d44ee14c830b0bb2177c0888207186944e602f824ca22b17742ec874f182f1d4c6084add88a633ca311c5db0bbe02d460b435799620b8c67942838532111414183570676188c56e9114909318a442451158532111414183570676188c1848283089e17642ef8207190142ce3d983e50d253d2e2ed85d915ba1442624c67b050d2f762ed85d909ee13ac27a8bdc982f04bc8914add82220c2a311c20d05321f343e48f0b1e42088c10f8221000600d401f86230bea18b43148849059a0a1c6658c6319ae14d485943578506111414c83568dc7087c371822086af310419d8add0dc60d5c10f46e38c5a31343178c49006a00fc60b86e318612b76620833b04420d5e3d587cb1e750a0e141844505320cec66e8cdf15ba32f41ab87a904b63c84683cd0719d20bc417a8cad11123152683c67b12f60a1c62a800705de2e767818cac95bb0a0c66f8c3d088a0a6419d82cd19ce18a411087a904b60ba417182eb18aa32b467486e580c23c0a141c283088a0a6419d8c3d059a339c31482210f52096c3728cad070629fe12482470c8e018467482ed18a91b9614c833b059a339c31482210f660f941738ce905320f12142c5dd0bbe29fc56e8aee8507111414c833b19ba32f41e683570f52096c79086e519d20a1414185fd000e02cc1258c5505e632b21abc20d0aba157c2b085510446087c1ab8ce1007e33ac0b08c64909330b46378d0f1a0e1b8e29a910c888b44b461b8445109232946498c8f0d8a328c33c82990bba177c22a83090f9a1f243dc8f21050a0a1c00380b318a20bd41798c9d0dc6322c5588425048d212642486a10bb6177c17e82f9016a01ac5ce810e9093323c6498f4b05de314405982990bb2177c42491149e970a6464985dd0bb2177c64586471e96103c220837b0492096c3e4830b109304444244f4b8c8e324c14c85dd0bbe326c89c83c908a611041bd8f4b049144e6647867b05320a1479087c91e76326a895c6cb19413c0e323824a96f3110464e4849840e31c2371cc9d0892157c2b085df06121f2479088490852109c5408fa9151911168968c3705320b241668c9b1946324c5bc844519160b9c1718ca50e7a3272222d12b18a244e465282eb193a111478185f30bfa1b8a89cc6471e0544ae05c85db0bbe0ba41768c9d194a111432383090f9a1ee4125805b00be) (ReplayFast.packedGroup 6 0x814103839306ba0d841af8f53037644340a0813b059211145c18aa508522eea222c44504da339425e8c3c888b30dc25e8ca0859315742af85610aa2327c1368ce0845b059420b85db0abe17642b085df0b421544164820507260d841af8f530376443411682070282026c211841d153a2a6454d8a95152e13b42308d04845b15442b085d90bbe08140dd822d028204ec22485a10aa23d4c2ee8ceb18ca338c6728c3d0a4e12f45f742c9889a31e2116c5dd0bb2177c1038c79060a25c420d899082cb17742ef8c1902ca0a0c113c6891561059660c85dd0bbe2a345b6803988522d62002c40f0bbe17743f68441010a0a6419d8165007211146498c3d05aa0b246738cbd0c52089c618837b05de0bc41c48c5519d2001466c4227807230f41648cbd05aa339c0b28c93081e177c2ee8441010a0a6419d822d19d60bbc178836d18aa33a4632822712f51116042826d0889089e3e08f0b10810016368897b0f823c2c3eb8227000a0c72222c7ed007205940428299186e0b541648ca3191e11143128c2f05de0bc46288ca512f61f1c1f28ed2888b1fb40b2840f007230dc16a8ca30592323c2ef85dd08820dec0428299067608b465482ef05e20e241b68c51194a325c62e897b029a1f043e387d707ca0c742fb8ed28073059420785df0bba11041bd80850532176449987d5045a0bbc17182f1071221246168ca918a2323c652827306da02cc4bd8c1f18ba1f1401c8f151912441c6388c9f040e12f42224c2d84da0212424c2990676324c66c8ceb10923154674803b06da25ec63287c1029a3c2c3eb822710df17dc18e47d582ca103c2ef85dd0882021419d80c504be0a6461882ef05c60bc41c4825705b61f54616826d18a2329464b8c8f01661b444bd87c10f8a1f5c3bd886f01ea133c89547d5992632f462a8ce9007618b44bd87d5044d30c66178c9304c632b2617c26704da322a499c0c502ca103c2ef85dd088202142af85510d220b6c171822d0dba0b0e392840a845b157c2b0839506c22e746754165881e177c2ee844106f60a6419d85af0b56157c2b085a10aa2085411982c305a20d741b58369059e0e5418f81531ea60bc412a80c3005a11640b28ce718ca33ac61e893319c505962d085511ea605946268cd71a1e3424313822c82cb16ac2d780c30ac2054c0b28c6319a230ec66589338a4e1304499416598b2311461f8c31189605946174c5999de34346378c5902cb1b440a6897b02ca0c72622c0af0cf20a1c3e087c50fae3c54622803d09823222622cced18d61b440a6831c8fdb02142ae855f0ac216842a887ed193a0b0c168836b06d20b3c66f8cc71a02340c7a98c4504e61894613822d221a33fa3f6c7ed010931ce6598c2718bf193c62bc06504b9313e33c82868fdb09b466f47c384ce317a205c5dd0bb2102c88a8c130ea23032205c5dd0bb22f5c5e7874d17a50f364bd87c30fda102c1e683cf19be0e2466c4bab84ce31ca5cec26719712e362ec85df04092b762d785ad1e6129fe02380a0893f2c643a68b14888b0504650435782260bae02e808084a3018489b40918b4215441b183651ea502160488251088609448968091010a031414c833b05ae0a2c22282eb05d2127c53f844f1936315c56e835694ff324c53f877522412b7689087750dc911165c68250888711242218cdc84a32bf4222912d012202140628299067617642ef82d705160a3456e8a2b040a086c2b08551013206ec13e815102de093c12883390c3a00b256ec5db0bbe31c463c91210f561f2c1838111023e30b48918b9c888b111457e84450bb22f3c22285dd15ba2f5a5bcc57317552b76222874d0cde2f4a222c0910b5e16b45bc844507da2b7460cc5df18322a2e2118421083a2a2a60cc5dd0bbe30645ae841b152130662ee85df0832107c5514b8d81222b7656e8cde96f344b40488085018a157c2b08393072a0b8c16b4a2b8bb2177c10344458b5e16b42ee85df088a11024bacc81089e31e242ec5d90ac2177c2a88205040e022c0dd46018042188224fccfb089e33a2222c28b07e10f4622a8cdc868f04d47c0828d01850a163a88b1481e728ac3a88a308123021414c855f0bba15842ef840f01e6024411482c305a20d7457e831f07260d1c142841b083a2a121a3c31f19be0c7c6638d01068e02bc33c9112863f157c2ee85610bbe11041778394812303cc048808519260c7c64e82f505d2329488b8c8e863f02446498455081e02440798c93010a031418f8c8f05b6445c3628ca4863f0a642ef82cb051a0b941768ca31916329433b8647061221743e687b904920a0e2158427152503ce042809107a23144055840f05320cec2ee85df19260a0c6168001000a00e462e845506da0d7c1838ca9192e1f343e486d10fae1de418e831f01e60dec2128b7887a308a41b5913115fa15442af87530e4a2c62141c2830122021414c85d90bbe31446498c1f015630b422a83070f9618046388205040e050404d809919422bc457c84f301a50a0e0488085053201cc1e880ab02260a0c3b5876f0c021f440698445192611541834445810a17642b085df0b421544119823505a20dac1b481bb1ea608143b38c87098232121e8c0910bb215842ef855118a20da40dd8205189d0a0e0398091010a03142ee85d90bbe01740898081033e08140a18c710452)))) (q (q (q (ReplayFast.packedGroup 6 0x23454e893302760b22046c005045a2c9c16185d90bbe02341038932811b00141168b2705861114049808d0bb22be42ed8af50bba2bfc129885d09da2bc43a6866d15f5094e002822d164e0b0c222813f12650826028863b0ecd024e002822d164e0b0c222820919ba324c15182bd197a024c6734209800a08b459382c3088a082464d829d056e323c0498ca2841300141168b2705861114157829b1082330c049cc29085a2b72046c005045a2c9c1618933000a08b459382c30126023410487c304a50e1e27a8bac84a715842a88a2b037908262ec85df041224ca049c5dd0bbe11040b28a9a811b023420b82c3000a08b45938093013208b40028b270586024c2d083130bb6157c2ec85610aa209f412181bd037604fc1b3885d13d62a5454c870903160e1c3ee872510d626fc8388a5c812717642ef8205126502362d08329064e023410d82c3000a08b459385af0b5a2a6c1f780b9052a234401689790126094c13e48d18bba177c49388d1085624024bcc02d0c4201343198378811b0b0c046907e8b430b0c002822d164e25e42d082e304fa2a7409d8932953b0b0c002822d164e28ac4994a9b993a33cc1578cde9533176c2ec8b6316ce13a45b04a958bb617642ef8aa7155613a455249eb8bb617742ec8bd1178a13a45dd49bf8e9a2f042748bb690bb217465046158d721acc31042c3937e27ac16187c30c2925e6002822d164e16bc2d6855f0ac20fc454a8a99072605946798979198d2a662af85dd0ac2177c220824f07292a562d685af07e200141168b270abe17742b085df0b422a5454bc39508810b0e1b7855f0aa20b0a4f5cc79000a08b45938c8113d60a7463b8855817221522d0c5af0b5a0fb42d04a95800a08b459385af0b5a17742ef83f10b42093c22045a18abe15841c9816519be168467949bf800a08b459389bf047a013c02980490c2a27ae63c8c81056a30d24dfc55f0aa2190416149798552311a24fc49f163525d63478620926731e464082af18e1244e030911090db019404e485d99ca0abc67a48498536326a420ccf919ba0acc64d47ed809e43e22d0c2b7053a16823ebc6370fab013c11e45a19a0230a46634445888a30f462082af186d11162228c93056a326a222c2b105763372205cb310ea22cd2116c40b045a16843ea855f0bb215842ef8551040a1f0c22247d58bba44c43a88b1a888b11140dd45a1845a17642ef82050b4200143ea8c31059216ac21684128fab00142b0855106d218040dd47c38bb2177c10387c181320812344c5792181180631b86008c2b17642b085df0aa244d2300c27b0bef012411e45ab84f2317a2d0c44b08aa337a222c36d0585110e041876f0f61102e22a8c7884b30a3c14682590c0209721e8c65304b90f3e1b78724879b19b405042c98592324c1388c22859309cc1368c1e81fb12940504091827e0382042c5ad0b56449a002c40b0886177c2ee82c901fa337c220800519ba02444ba808505320cec1e88c3105c60bbc1e640fd88860b2404280fd08160f3c1e8c005012225d4164844507a2320a222c0910bee02121e8c55f0aa2095c12a82e305de0bc43928233042a16bc2d685ab06de3fa44928f45005a1a3c16980c2879f0014048897508860b240428c3101fa085c1e882e307120b6413680051936325c64783cf12261a6c89943d184da327218fca5d14be1d345314091971a0014048822d88a20f4207ec25f0bba177c22080fd19bd024604282c90886097c2ee85df063e024422080fd84ce09cc6394091810a157c2b0844504360c8c116839704da09cc12a8c9d184e02441b2836301fa443448f8d0318ce149c67f44458abe15842a88395042e09542d081bb02d211122d0c5610abe0e5412a82170b5e06bc7f48445924a03f2116c0850ac2154410d8389064630bc048836506c62e740dd87c3221a08b41338cb4863f0cec14c8085000a0b2422185dd0ac2177c2a88cdd19be110418f821b07120c8c618809106ca0d8c67581bb18ca4434671822d8a4e247c116431f8bbe177466f84410abe15841ca831f05c60f361788c55197a0f34674422d845a28aa221c5ad000a16bc14583f108860d8c22289790792021412f833b0c2a0b742d08c8118ee316c4368c348b4317642b085df0aa22e3410381bb026a168230ac44305a616b400285af05160fc41b185d90ac2177c2a88615171a081c09d81ba8c2b16b400285af05160fc42218235088a0ca410d85ab124a44a4042864f0bef2eac63c42598c2a096401645a18d8a112417d855d8c9e0972222c0050bb2177c222820512e91126032806305f511162d680050b5e0a2c1f88327043625e4042825f0bb215842ef855108860d8c0dc81bb040e217409a822d0276185416e825d0d8a0bea221c5ad000a16bc14583f10652086c4bc808504be0b6461886310c9e097401081ce859300142d785ad082e42a4002844305910d1e14690848593177c55782c908522e2a07ec5af0b5617642b085df0aa20814103822d037605bc016828d01fa036c061422d8b5e16ac11642c98bba2f5a116c13b068d0016042855f0bba15842d08551081e001420b8165045a0b241c9836106be3d4c0dc855d0892298c5e6844513f915762ef8a15155211144df4449885229345c289eb088b056c62d42c982ca105c2af85dd0bb215842ef85a10aa2) (ReplayFast.packedGroup 6 0x2f9a84cc3b121130e7c5b5508597a6420e3a88c12a0c710d4831507f8d7a410a83ac2b91ae540c61eb83969fcb18e437f4d3f8a42147c19a45499a7e1b820f4c8131df603c40f481e70a923f926aec42d20623572280c565072d11f6280847ca0d3199432d862082530c0c094505b89e22ea2829c32b02a5414612b82f8a09f03ac670468d8d1a261a818c25705fd135e07890310a92135a249c07d092540fe0398fcea077170c81f4f6d8c423bc47b65037895a40ce07890328d1b0e844c141eb8d1a07aa81ac055095140b62aa903aa0570ffc593502982aa3eda218c42d086114b60ad852ca03b005c014817695af02dc073453f9ea614fc2c08f28876f2b5c4e383b713b52b5e1dc83c115ad406e01a8629044940560a8901380a605fa7a4c2e9025e0b5a29ac0550a691fbe1858f49048d1eee3f787ba8e0314e43808f5290b720dc42d500b87660ef41df89c2864f05a41934ffd8316107c0f44fef8436085c1cc4a9188462a42684c3211a113fa61348c1c970b3bec6ab447d88fa2e121f4c21b04320fa27eac4051a713f2608286bf109d124623d84e709213ed617e8fa980d609727a5c63b0c7214da3b1c04d02f1078e40d87a703c5119623287629e831af43a14f31895a40aa78bc6bb17653bf6376900a9dbf018c0164ed3830e062c4f44e55819611844304e31838221826ddc0350449363653a8a6708c229b26b2c9a9133e11844d14327839a0c9a6a5c09502de06d269fc83310c934e62e580cf03b5329665281e69a1f18340164901838a2402686c0c903b53426216840f2189341e86a80e09a0b179c35d85030b4a169c26d85630e85340e273904e9a031abc6514cff895a406c2624cfb8d7a328a67ac40314a11a1e2de8687096933be07884ad20d2076a676c28b05b533ae28785f099d3032c80e8b5893b30e9c1d983bf13b1339e1de83b315b500e6215803899cb1e144134cd181e212b46684ce38c7611ba64ec5871939338635f84de996f3ca465b847299a307a480a8cd099bf13ac76e4cd99d6213046ca4cd788f634e2668c4eb09a5332e27a84ad1fdd331e2ac8742998710d46a547fb8afe1fea65ec58708fa13f4254447f88b611fa65cc4f5025932de31d82d89883093c6204cb588be1542659c57f21aa3202656c7190876428a654c24f04f9329677e81288bcf1aec28190ab0bce17a264fc5d7193d328e38c8742993f12b407884eb188a078c2a2882d0f3d327627e85e899371af417d4c97895a22da649c4ad102620bc2a284d098bf1aec62f461f8c1e187c37c4c8f809e318a39ac34504b9186630e861908ba1cd2645c193072d190e02b864282af055c3b14c8980a608fa643c22906f1321688083729907054419b4c818afe1fec380855098f31a1414b44cb842a086416b44c7898e164c2654c77893a3f52639c63d047d31be2aa8557072531ae031809c98cf182430b86f6832f0e3c1cb8197066d319638c874898c7190411f4c5f8a0e137a62ec6390ded088e35d822295d701e45754c5b8d7e041426f4c5988f6311262ac28b05f1088e11185b7095e19947fe4c518c2a0bfa626c5551e2d0d1e17f834705f92f16039901289ff13fc5e24c4b81e241aa623c06501412d7677281b69523107c20d8b5c95172a2c5488aa2988b12b407881e3202a134a620c42d1e8130fe32e86671eb930f671a8add1ce930ee5a286df179530de114827c986b116c28e85689863036c06e802c864f0c9c0a94c2f9b1a149c6b24153831a054a616ce8b1c620af474d4c278aaa414a251c5070945308e10d82170729307e2ac851f066e0e5260cce8b1d26149c6ed4bef9d163a3425d8e8e9523106c5484bcd80c6011405048b78a2a171c4164821917222dc01640899042123a043c087000202225e2c6bf20bd2eee21d871903263ea2466c8cd119e00b25d5c8df11c200b25cec433219d2ce62198b388bdb07d40fb85a90bd9292e20e841914952e360cd843903ed2e1608286c309c12e0e28285eb0aa6155c26e85b903e12d8e2e390ae9523106420e8a9096b3172c7da4aff8ada34fa57ac56d1f910a0e21082828b83170481a435386a6447256ec29b217126fe2e2905a8c7f17744df45358c7e14d24ffc57d13fd2a9e2c48fa690b3066c81642238bba2162106c20d044511ae01e846a953b15ac2e090368aa315fc2a84a9b86de42d254ccef71ed6142426c4a9589c2137c24190d8945707ec0c781bd1e0a3e024f5c9250ea6254a4dfc51d08b61644386856892f325e41a68ebf06a239124bcce5506923afa49fc0f11b7524ce2bf85cd0a6d24c622c861d0c1a161429c853702e61be239ac7350b7924ae2b68579127d24a66f3833f1b9921c62868870924f40a440f491f843a43c415e90fe8b4317242d045db8e32176a480c42920a1234646884e909e624aa468c93109da24a2438c45908b6026c2c784a890bb141c420484989ce421a420c45d08b642223eec5c11dbe422a3e1c1c3058519ae2c185388cc3164428e845b0e22176e0c985688b5f063c7954181830207922d0c15f038242622b0c40302be17243e9455f923a118448f45518b9a14e229ac53508e9111621a901685d7198433542c38ae221c2129c5890e1a420a049c11905d50236046809319860abc6474093853a2122046ccdd19260a8c65e4005845a001459382c3088a)) (q (ReplayFast.packedGroup 6 0x23c4479840b154e162431985d9116a22cc33685e70cde3d1c7e68a35146628dc568823b0a3e139c88748f5803e0094087917891e728ec478cb2b166a102c2f3840b154e2cb4780866d1652139c47a87730dd623cc4788f4691eb102c2c4866f15a22a9c31985d9222208ec47b88f5221f19643868f5d22d6388488787618ec2445a780cb2d08162a9c36e85cb1e0202262b6846109ce11ec0444ce582b601ec5b18ce521e940760e082c29cbf005c80e8c80937f3dac3fd893300aa31da0f2c1c1137e1ef40f241bf837e0fca598c6d5226d102e598840b164d388672f8e3304ce388272fc26304da397a3c6c78d034d474e05a8ec696632c9c59888f511ee1af48af4b2187622c8285fc70d2145205e85f8816a3a31bcc0bb51cf88c23f428e6c05508e1472e10090c090d721ac7f051c99ee2070c1fe87e50f323e928e3c07f02b62bfa8e2c6330dee470e3098672a38301f404dc5c701352c962878f6b2276275c5928a39233e2cba8dfcb350e9e2cca85cc5c9217146f62e58cee9e73106479c51bb8a062cb27d8ceef1f623daa8dcc5790b2d2cc659887531665179e2f386bb236f169c82151b58b86178a8d9c635204d46c602b8c769a1f161429b414d829a343a8d7c2990c010f9e293803d07ce11aa8d6c70b066946ae30b86fea353185c34f51a7853203928d2c1ff2341218e8258862a0bf05cc3fd44fd8b0e13f4848905ea34721642dd8230a34304045c650058416081c0c79004a33f17240ad841b07f61efa7f6cfed0ad13e763868f9c8f6b10cc3da4fb782b63eda80bc70d202d46760e585bca3371724296515b819617342bf8b590f2a1e3c0d3815522b632cc6885079819633fc3be9078a33310cc8025197803603820ebc5c902b6075a8cac5cb0196337a80cc70d2031426e2ea85c90a2a070c7e0872921353e2e7c58f52a3273bec83751918b2203ea89dc20122a140de2759036984f309c7d54f81831e07ec782913b1f01463e0398ecc99df070406584eb19dd463667f8790a3170ae46a95189813206ea5cec1011739461e0c68f2a9913158c25446418c8232221c7c21b042e0e3a21bc1cb0e5e10dc1f751858bfe0932668c423030e33427d6c4ad1f5a134a3a5c43f021a1d2c2db85bb09c615940fc518389e6422a8c0c7110b221c9431984d4a2ff06340b48f2a984f309c816815500e62bfa8bec113034d45ee20b90a29dc3063c0f845db8bba176a0c8c1911dc136ee1568e22893312642b44c3b98762f4a24cc49900ce1212316c62d1b7545e610b821905f540fe0aa903e9dff10bc77f51778e221d7a8bac5151f8220ae3cd882aa22b1134707483f9a0615cc2e1883e95bb445485d8add1cdd44567168e45054238922d0c571030e44541a685a0a2e7005419c517186860d4471b409b89ea11847ff408b832606ec1cb808b0136445a5c2c543170a1e427d2c5c91f4945be2c8870d031e177c0fe8f830b46169c2d48569208613640f8516d83fa45428b5c6c922bd45a61ee8336a2cf1c441c951659e0e3f7c023817ea2c7140c366516182fe06ea41fc83f0bc5357e3888d5ea2bf3d1c3959042a2bb3b94380515b8b9a3b94640515983363e3e0f98f8f03f1455e18487cd0f721b92815c3fb205502f605e820ea2ab1c343a449758a3a147c2d885b312e9454e25d848b08cd45462c585f0a27f01c412e806f0ad127ae4f5894a932f128489f4387870e265a8a7cbad09de2efa8a6c01b0026028287fce0704c23802878d0f121fe0b041558d6ea2973a2c72082611cc91f16368831c8ef718b41ad803f044903d6059897b01ea1dec3e24d0f86fe343a8a4c2630449451e8748e2b095145162dd81f8a28710fc361810d21ad450621187bea27f18d43394fdb8a163f6a23fc2011f05023e2c7847f005a023c254513d8d7e1b3289dc137038e07c267fc8131df6070481b4b838b961fec499815508be33fc0ea45058a0a2e0a832c1b920ca06d289cc2cf0fad44de1b38eca829f053c0e85135842a44ce10b827ca263172c5f84d0f84b6102489c85ff063923e631f88f8847f0854687823ea25b0124895c637047d44a6290851b02fd2d762c2817116b9449e36a833299130dbc644510b9f161fea83acf9902be209c3cd81d49d4f442c83a4e4983fe40ba29dc5850a75249e2b885c90e3e249c296488984ce222271ece491c7a0d247534e49867a0cfc724512382023e2237cc6ff0cd61be288fc0ab01a5447603282750145442e88e910b055e0ac46cb510ba23a362c15d910aa23b0af415f82b31b0941d688e90751ae20b048855075856e41d288ece351aee0ad47225117868a41b288ac1590f7d444e2e985c320b13eb67d68f96a223146c28f86fea20304040fc81451da2066461850f98e321d2a5c1c103170607fc2d285a909ba43de2b281f083ef063c0fe81f6a1b3005400883350c260972862c1c321ed43062878fe681f703ec0e38a2aa173056c3df4d01838a106c0f34c2383261c4461146699eba340232fc6690cbe3d7285acbcb0ea2302a548c8131df6135a095c30502552a2e5488a8a970707fc5c15053839a414a5b1c56d16c52f360978bcc9cbb196472e4259842e09627b3c57b1ecd1e762e4879c8b2f13bc2cb4fff8ada3ffa839c56d20e53f462738fd089ab1b5437f41e381e2078c26a50af8e5e410a855cbb10ea2) (ReplayFast.packedGroup 6 0x431c481489b8abe254c0d389190b122ffc51c890f111b0e94456455f9086254c46884590032009c010866d01c2223448e891b1176032c47581fd11363d9404f807b0abe344a475c88d123a032c22c8eef0abe35b2468c7851241210e4a98b21107f252c3c2c1a712a6210c41f81a70f0a1d4448e483f8cda234449e86a1107e23aa421c919215e234a3c2c915088a24ea093c8430f0a049a46cc1a712311116386844491a724943a889569153143c7b548719cf639cc1578e26834f23644548925034e24f43a988c911f2242c47c83bf123e17241fd80190056009c010850911a621c48b68891127233bc5d5491f9216247c7eb88a6923f24c44a3490b874e242a47cc8d30a3a116c2c785db115d23560fd818f11a923860fd818f1dd523660d3895291ab10fc86148cd83f6430a454c925034e24f4454892f1192235446648d782023b8246ac50f12723dac495913b115a3dac4a385cb08c214aa466c9531272233449888d2910322041d2888a91a70efc45648cd83860fec4488b590f2e20344a38461232922de2e58ce8915f1d3c4ab48a9834e27aa44bc551153624ca232c0ed01de118c2324885915a01ec497488397fe242a3e9c9290686379a37cc4590c3a18341b886f88cd708ec48f90f08c7f38f41a691708c33411c83741e5803200ac01380211755069e0d3892483a3061c64f41a7834e22b40e881e50bb2198448741d1927a069c30c81d103ca22b449c81c513ce19ac393907f0c7d19ae8e5866d095a07142e9879f0f4622dc49788191192332c1fd85cb135211642a885cd02aa11fc3e9888283cb07944a5461983ca069c49e8619129623242c681fd0c7e19ac59088908cd7070c1fd8019004e24e408885d3095a172c5ac80cb01c21e44619882e8c7f1ca44ab461991522c843368f65112a2204451889f114e0fec0e18b5908c21e5c406919483a324f40f288d9034e225c01580190042009c2ec8661119a1c741e484590a3a19b48e588d511a622140e888af0b96032c1fd81c303b61e5c406919508c2235c2a88eef0b9a05cc0d48619073623e20f2cf4d11c23ff420d81c50ea23f5431f81e512ad18fe0c081830c7e255a0f2c63f03061c3420d84591e82251c2d3866b119205541fd81e49ffb069c4564f4d8ea2255c0d388ad0b1b063c31f41a79e9a40844a58f4d034e23240c187510b1a3f043c9883b21163f5649e84ed11d719b4497458d8bbe255c3868c350b06251a0d3c1a71e9a40844a5875112ae0ec42c6894691cf1e4c7ea458d8e1a1d7c47e41a79e9a40842b88ffd17fe16344648fc102b617243ca87930a560eec3c7883b034e19bc47588e70916422a810c19f1eca16245ff8b210cda208481083a5120540861d28907111621844824821803200ac0138021074a20827a6c19f11c23d347b288c9233e251a7a6cf4d1df620e449e894b0aee24e4806c4e9236928d60cf900d1eca232451a8946a01b1d444a54ffd874a243a7fcc6dd154d3d9622c8019005615448e88932965f1bcc59749318b9a24c2597c585165d24a66f3834112513c3613d912c97ff1c442ef819b186916b62d985ad0ad11ab62b98f648d5719dc31486931e1a44622fec6ab0bfa1ab25facacb17ea46f45ff4c1781e21df47cb4c0f982e42146074fb98d421b3260bcc1717ad3eb6871912a9f1b04fc07241cf8d3a073a7adc13101c918b61a8862c99cb12b4417879116b1334623d8461095a12447dc84d2984f2034262454d88f615342484861838615ec23080cb02b6218259ccd2f04d238720cec19d1dca02722a4d19b1f6e18ac2a44b35887a066c7c785bb19f52cce22f9194965f05cc29e4b2d831e07ec59c4b2b8de61fea594c4eb20f12a1e40384c89473063c59c4a338eea44624ebc04d1eb605e211dc23b0e3a28cc8df8b2692ff01ec2bc8187204114a6287913a88173fe46d0423b84762ccc2058b21150e2cb42058fe709ca3bbc3368b2b14722ca44bf8b2f166a275c61380cb0a512cb62058b21150e07f44eb4b2183fe4302543ca870cda2c9c5958a39165225fc59784f508aa3392543c40b0cda3bbc7b581ff0a062c9c5958a39165225fc59685cb019615ec03d8fd108be24cc3798b208a531b74230856d0a5128ee0cd8711201908ee5998a8704762caa39cc1c110e516662cb875d0b3241da11dca3b164e1ce44eb823b08163ec451c8a35165d1ce620591cb12fd151637989be83c7172c0e085d5095a13ac622907703c615143cf8739105928ee3368a3a872307048c6839094772ca411d840b09ea28ec51c81c101962c9c2118b2d0a063fd42d2845519c203ac6524b35881646ec7f34b258a063f9a51dc4f51996206c3c28b2701e204ac84e4a3788f6334251ac5c902b611448a04a338d7a28d4519897e946b102c51b8a350bd215548318b271ee62c945434a33881628dc51a85e90b1615543a485ef022228ca51ac40b164e28dc7ba8d05165a1394287897f165628ec51a8b2908f62cd41df89d69e0310f46324b35964e102c6828b2d03fa28e454385cb19de03c42298fac9647032c0ea87970f06115487a4a3b8e6e08ec2058a371f06275c59983bf164d28de2d38ca316462c9c1d38a358e6e08ec5994a33887e080a45ac705116a3ff247bc447194923ce2e48f8c91e3172c06581c1214a279a45ac18b0b2d22ce22890b88477))) (q (q (ReplayFast.packedGroup 6 0x1dbc0438f5b18a50036610803504da01840008cab042e1474290821f0f621e243b7800d010e314c03580b5005a01346308093034a0c62049c51d0a42085c03580b5005a0134630864f00aa333c31488d905e633244ba84690c66149c66a408780ba0464041400d984200d4030826d043e1ec43b780011956146c243800d18c2279c026819f08e233242458ccd00aa333c3558cd305e6024c629400d984200d4030826d043e1ec43b780011956156c2a78155034a06ec18d8cc909163334006811918a60bcc66980550d56333a02ac2d51f1900362458ccd027e146c4d4846112b5002665d826d00aa01840008cab0a3630e401d82b1043e1ea43d887ab08121dbc3e580d11842047c043848700123c2466440098076018410f87b10ede1e2478a87af0f161ea42048055001a069404080070012034c2308162801b122c66683f5182a144c63080b106da0d7c66a8cbf001a11ac3658cce801b1224246852508c2034c003800d015a02043e281d903460e044154087823e021c04181a5001231841b6835f19aa32fc3e283a5060d03463278cbb18720ac410b821d0a3e147413c8ad1039e0b6a02ac061000232ac02a8c6105ea30840688cbb04da146c13c8ad902b6287a068c2f518420154630803f00c20004655851f0a3632ec1368279221a16ac56c8cc906f618bc293822519aa1ebc31987e101a21bf217ac05518c2018428d855b0a9e01cc13881a50376277417a8cd50ef6149c3d88cc90ede32ec18d8c39023e021c2438f088637146c028847118ee121c18ccccd024a021a17ac0610a9e01542ad8073037631840d28271138600fc0008cab125e333c80d87b10ede0c64629805d05ea020218cc2170b6616c4179868f0a3e147428d82eb121504e616d823a80ab018428d817b033e156c2a7852102fe011c0de8c2104e20154664862f048630e401d82250f621dbc78a841506ae314c28d82991976047c0408087000e122c0698ccd08c204e2030c33b06a2018466a4243809a44a2030c63322210006121800100c20cec1a4833f0636227c66083d7197d01861318319000201841bf8cbf0a3e0dec290833907ae33043d587cb1976113c157830885eb046465d406186321ea412d800104c60924123864700c2334c17a8c52878f146c290804706ce05fa1c1c1af18e9034638e83c68163333428d80d101b202ac05884c11136314c09cc13913510c6618c82630a361fca000c2630486146c2ac855b072e0c6c00087b70f560e0c3f9c62f0c5233246678209187244841588cba870700043db87ab0ab2156c121839706360c668a4802f006a00fc6108c61146a31d2000c5590ab6090c1cb831b198a0e0c131851b063210243d48001049a17cc8a48043006a33248868c208003146c000805f2292308431785ffa21a332218dc33b067e34fc65f4319998a0e0c131824906323304662838304c617fc18d8cbf063a0024123431b998a1f9c66983830ab2156c121839704c6147c290821b066a0d7c1b08c6119aa1b143bd8ccf0f621e24123851b00c2017c6298c21221a2eac6648c3909821fca18cccc5070615642ad8243072e098c2da85b30a3e14841fa834907de0ce465f83cb06320c6c00491849757011428e8521016a3b7a51ac51b0a4206bc0bc49e78a3614843b149538f761aa249ec1fb028d24ee14e8d96855b24ec1568d7b05563612156c2c1055a39ba49dcd8b1cea0aa4747493992720ac415c829f1c5124e649c8d770536360249cc2a1056635ba498cf290c8214da497c63922211d3638e8c0f123a1d345e7492b8ada3dfa494c15516c5248648e8bd28e83158c3a084da923f169426d491d981e1d443a78c0c92371144758435396aa1d3c5ab434d869a0d4c6e283511be124665d88461179524563a78a7a92232d3c2308b46921718cc37e434d86a60d241a68dcc907f083441f8eb2850f19ec60e8f35050d1d5e38a8756920f30bc6c34905835e465c80145a18b9216823fec0430ff90d5e01883568113171c04449038ae23eda47cc62722a523ae2299114913f148444f482185422082316c2710c59236609990e891a315c48cd48cd8092447245dc5c522611fb616987ec90832104015485d90ba00aa45cc02b1cb922be8bc8d5c868f45e41a348a78ba6324a451c4eb1889227e2ad8c1e9137171c7f844318e3610c21dbd00b076d22662e68cb28073108c01c48958f7a2d6230cc5c50c31223612b8396911710146864885808a4092440cea705c208ea421c045017204f406f47fd8c5e1ff4106483f8c523b22410c0b3189d206e30491aa8f4f18a488c474b8d86063c21f810d0e9607e42b18fea805700ac46c8925198622ba3c2c58b040514b629b836f0a7107960c788cc834f4014867402b805607940d3892488b315c42e4879f1dd23fe429641a792a620fc0d385d90cc219bc45683bb11dd069e4a9883f034e24f422c88ff0f0a330c4884785920a19b448187a70f0a222a3d3d1cb146a22623c2c42301e2332c40d87a71172157e0e081e688b320fc4a9893d11923b3c3d1881908b222448e5888c88b319b449c8ccb125d00ae3c2894b0abe210c4a9893d113616245ff81fd11023d940158895114e19b42e488a3113e032c230856d110a3f42015c58917fe20842c48bff110200640158f6502f2116401383a5120e19b40ad80e1120a) (ReplayFast.packedGroup 6 0x65c51f81110e5e2cfc1fd841105622a2420d8e0f040e34145a491bd16990ac60cb80a716aa0ac43a98b508563065c0538b550b4e3dec1df89e084833cbc86941f3831e07f40f9419785d60ac40cb872f0492104439582cb048210ec18c83b121960ccc70543198562065c17585a7040a16247d942419c1e08141cd83b113d222b4455824085970bac39784170596106c1d889ee85d7065c158872f06320bac20b82cb0836107c42b8b5a86331644386872b0e5e16dc2d985dd04360ccc641843b0cc2064c1208f070376081c0a081352002022a175c1970e5e092420883af0632383c21d839b121a0bac57243198e5e065c1d784110b221c3439585a70632085431b82eb1f5a1bfc7d542eb8e561cb45dd82eb0736243a18cc5910e1a1cac39685a70bba0c645dd835d035e06a461a913305d50d7631f86f90736243417543198c7e18cc39588ef11da2b3a167c05322550b2e158872f15420924208872b195a0ccc79c8a8e832f0ac4397819705962a8420c8a8f0e3245ea165c4170e5e106c20f82cb16b5065e15881970e5e1c9c18c83b317460b3c21d8b7f0f4a3b3a167c72f07662e8c20882490e560d5c16783331e722dfa167cbbb059d0d5e1d88a10863746f45bb431987662b22183c2d705eb42dc11d42d185b22b7411d42cf875e339c58c42b1856210f4165c71921450ac621f872f0e560ccc165824908220b3c168872f04923ce415842d18e5e1cac1998f3903fa2df43a980a716fd0b3e39782ce85971cbc2dd885905960b3e1cd8b5a85971cbc39585bb10b20ccc12484111c160c54165843f03e50b2e0c782b1876227a20cbc72f049210443958a51032e0ccc5248419062a3a8c158843f14350ac63978a51062a10641248727038a0f4c43587e4832f1c64397872b0876065c12783af145d09261fb8cf4848310ec12942338b223da2115c42d1abd08a685083d2843b10cc8264213859608ea0d1c2c7047505f633b8ad482c7086428f851d0d0a3e8a0a6cf150fb502c6133837f015b191c12440618b66331a02ac23304750036168823a8003146c0008c8d001a01543008f0d221a0b3c168836b06d20d746648c39199e33546308cbf0c560f9a02acc210002323400680ad18c206942a7855b037632ec139851b00aa30e40308277139602c41b58cd50a4e190c66440b1987200340008c8d1a9a25f41688cc9199e13044e440ad8a361484029836902fd0186655805f006232ec08f8273001a0694040876900c202b465f8341029902b628f85210ab2156c19b90310669018665d8273001a0004646833b06ba053465f40558002323431b8c21197609cc00685590ab6153c02782cf227209043bb827706760d7463081bb19560e5465f8033034a053402f837f0ed21f7c4ea808106060f0a006c001191a08542da85b3198202b4058800d06c60fc402a82d3045208d40be81a30c9e0bc44ba405580023234056800d06de335438f805500c2058c660823b07fe29e202ac06100023234056800d06de3354058851b043a0824664862b08ae0d8c65f86d104260cec10a851f0a3a1c7417586e104ee015433a88651956334c3238832843b330465d8ccf056e08ea030c0610019058e0008c8d015a00341b18cbf0b6616d41f885590ab609dc7b18cab06fe2d6a006c0b1015a330465d8001191a058c66782b7089e2c9c1148cbb0002323410a851d0a422bf41338273195630840328bab1862314c006899a82c702c40008c8d0fda02b46608cbb0ab2156c227816306ca32fc10e827519560e541bf8b6a843b31846608cbb089e156c2a78c21037606944fd4163998232ec22780b10a3608246648001191a0b4c630855b0a9e335410e852713ee058c0dd421d8a36069461085ff18ea02c40d28c210276067c66a8001191a013c0568cc11976146c293821d199e0adc11d8229013a2c4c0328267195508760008c8d0162069461082d30c01068e65f8cbb0ab2156c655839504ce44920beccbf0ab2156c662839306fa0f2c5ad41638002180464640d3845208ea068c25b1fd102c665d8cc118720ad40568001191a02c4119844f164d02c628d8521016205e40588cbb198230e415a80ad0002323410a85b50b6214742908c6103a6113c59389b5045206945128c2118ea099c6558065005a027409a80c28163330461c80b118c2074c65d82b5015a000464682150a3e14742278b2705ba08a451282671956193c0e740b198720e0c0008c8d015a32ec66082b5089e2c9c1148c2104e62bf2056c001191a146c2909013198202b461c8cbb089e31841a581d3147902b60008c8d1e1a0004646804f1976113c28d8521184202b40be8c61034a0d2c4ed40ad8a3614842ad854f22c1024e28d8521202501860008c8d00a608aa02ac64900c100263a68920800300046608cbb055e09b400487ab0f960152030c51f0a3a18c483e405599763cec660400d8222045408c811d18723084666804500ca09e407e4009997609b40008cc1055e018410f8221001218a466740098a36010c01d8cc9041230e2000cc7519760024006813b234e04ec0008cab008a0194136851b00aa09e48868ad10142332416a84a50ffa333c25d8ccc80ab00046558065008a04ec2438279014100360048cbb04da0184610800d006a146c14c82b3199e082402a8cc9199a18bc24582250f62)) (q (ReplayFast.packedGroup 6 0x1af43a4841720de3bec41c8949125a460c49b44e388b60064015885d10821aec10386cb2146138c83282e906da0dbc2d6c2d910ad0a962ee8c230cc221d2081c66f088a040c54182a511be21d2152c3a3119d040e2c886590e1a19b4337858d10ea007c0128017042a086447285ad090a1aec08190430e9202842db903903de137c07086cb054916b62c688750432085400b8025031e1c347d585910bba15a42d690430d8a22940fd88a0914b0384152c2a5027122867df8c7e88b323fc22c8c32913b0eec53e44598b121c3445081e11f66169c3a28417113a11647e148a1919622762f3802b0b1219b45538fcd0dba229445080891139279636586c5236e3fd2465c0a70bce00ac2c4866f1f9a0eec46548ff986632b462d870d088a3d043958a0111fe30bc4f28523115a319247fc70d0a46467c1d28d310dba11140148f4111fe3f72630c4551c0d28065008c33832e41fa500cc5b195a30cc2228c6113cb19bc386866d14021b7480e8f410e4e07042eb85c90a2a428c20b81791da61864837879f0f2620b40ed84b9141105e60bc89e498671c342918f4118661cac632c0291e8d31861fd8c2f074a2d6a619c85d112127366198a0e82f30e8c4e640298436005c014821502f20dda62dccad014e305660a89c090e7125c3b043cb83823e941e5887298b3260c2b089868d871b0c01586ae98a71c342ee818f22de45b47bd85a3092d313e7ae90428bff10fc2ff4c458806272261ec5a903e12e160e085c903b22e146904bff87f62e82129c5890e1a066c21e8bff1fde094a61cc3a5130d30d61fd898e98670e945be4c2f87f627ba610c4031511307e2018b50982b0e945474c0f887e07ce7bd85a903e52f1e6038bcb077e28325ddc24f1e36197433383250c420a3c47e4b9d87f62e7a57dc18f23312b8e0e183fb03b52b7e202823a95bb07fc5ce4ad984c2390a257c4af0d1d2b5687282d895a3073c3664acf8a0e316a543c011232d291e06585cb095a33fc5434a3d89ea059a4f3c4eb114d15de2bb84f313cd28d64a1894709e613a45f0822317f11b06078847b09de41aa120c2410d8104b60ea8f9f025928862ef8c230cc2464250fcb7b1fc22b124f3c66d17c1277e3948c0a845f08bc04a827c93bb46041c949d588062d3a4e7c4e3005510de207828b086d272e7af856892ff301c3a98bca926313bc4bf410383f6040a48bc5891f9914fe296853e8c3f0e2c1c687608a5b3ca4296453fa1c624c4631853e8c1f183c30f853691d3162c0fe818f036d239648b88c507f6248a443c88711ca13e447449c987022d12198c5df066a0cc469f86d92339271685b82d715a1270e027912a936b141c8a14381947e0fec59f415d870205744da428595fa0a1458d495b8ea22d5a49dd0b5178d24e633780088207040c28384df109e16e487b43b7876e277a44fc78b0b291f963f2826104ca242a44dc5a907e121c6438889f0546226a44fc89f1c8524be30591c2924304fc6fd490f8022006c073490b9a820a8c69d478988ba1e22484ce8b1b0e0aa473848fd8c2a0be2477c5f30bea1aa244fc871053a38ca44dce7b05363a3244ac89511360a8c1578e02913737dc14e8df4912b37ec702886b8536381a42cc45b08ba136c015485784760aae56e885705560a7415b8e28855738d41558e2290af2b7485d82bd18790ab6156823a9067116c22e802b0a0e42b215fc0b9057d20ae2e3892a901f185436647f38c921b323f2c7e51cb20a6c72d47e5855e0a8c72b478988b61e2401546158d7e00ac30a47e191a234a47e147df8ba6325a3edc4f30c311ebe73b87af1b360a7c74047af856a0a746c147a5828a1e6617686cc855b0ab43cc87a5053e24ea3d2c7991cfa0ad46c04799856e0ae41508d7c8f17008c00a80e68f13141c26e417f803a00440bf4777a0963bb215fc04501cd0a9649c82a4854f10a485c42a5854a0a9c15f8dba854f35c41538d7a8e9b164436e8f688e5f1cbc1a7833f1bb11cbe6f28dc08e5b004c87743438686325237fc1af008e05da37ec19322cd0c6637e83191bc51bf619f83411b8d1be623084f315391b8e145823a8aef061c2bb86188d5737f419f8e0c8bff1c340cb87448bf70ca436d45b5912a41c22d8c18b18b116be2d3874283d7136c26e86a101d607ac39f43338666449c36b8faa824f049c84541b5837606d40c78206854b24e471a8e75054a362a2adc0cb0f32203c8088b588ab31d841ca454f94420ef452340b7816e10322a1c19b0872413229bc9331e4a1fea292c1fd0b5d1476201815f1f4a144e7718b62891b12344e389c5139d12362468adf075a2bea246c3a5138a2b8a238c0810bf63072235c5830ad1113e150811910421066799830a87cf085c10c82f884831cac396824087971e442a1919287871b8c1ea4383984624221c0c15f02b227da1b4c34507310d962c1835c82bb057452d42eb8c663e420cbc6bd032e0bac492892322bd0bae0cb82eb0d7a2f4c1d08b6b06bf10ec632435d8c6a18cc29b4319869e38e2175c19716890b2e00a80a0856317144234197832e0ac45a888fb11fa1cac3a98f4716a90ac60cb82b11306169c7b981970562260c3978b3f147e0fec544841b151228fc29489e11f6242e45a742b1832e1cbc59f8a3f03860fec158843b087e2cec5448ecf0f3e1e4c5ac8b488563) (ReplayFast.packedGroup 6 0x1c4489781930cb20c1430a89bd039e0a3c36689750a0612624dec23b082603940648d849323263c5c791c1172924ae2e4897715da2c1c58180cb12563b8c57148e7820608a43f088ad098e1e04541866d2396110447389910846148c331846f0746261c5b7830508c23a524c8cb7315de268a473c2290fc222b42638781150607048e5866f12ee2b945768b0707f616d23c0c4c70fc222b44c887810ea207040c985d517fe2e8439482330cda1b745f18b8502aa3b3403984b917e11e06114889d1159131e3f088ad045226f4541822b0cda472c33784c7130e2dbc5b98ae50ada13d4230807d060a43d43c088030929131e3368ecf0f3e1e8c404881911ce2bbc06583a3160613d42308ccb098e282c5874aef9d9e062c384851517b615b44f1859708f22fac551c5030d7e247c7fa48e7874625da202c1c11d9e10143cf88e713452a0e33691cb12de2aec55a8a210cde08cc54186dd238128863378a20937b1f841158991995622b63f08103045226f42c88c8f115a472c3368aa31966064c33782330dba26445c28155037601cc5f38bf7013626c225cc5c90a2a11844958fff103e209c417879b0972076a4c8caef17222e5c8e089909967323c5c08bf716eb23c44d84b0987462c22551c66d239626f45518abd12e22adc0e18b590cde1e5c5428783197522b608187e1137a323c2c885c916ea22b40c98c11046619b45d28be70dba2e140aa81bb00e62fdc23084f31ffd323e1fd8ba4915b22b45154b75820608a45664ae787b20f741c949bd8a4626f45738b71885a2772573c22b13792b1e365888094171a44502c503227926260e08ae716ea26245b88cb316b127067af912e937b2e04456c66f07462c6a387c70f0e16073a44ec751158d1f861148103198a1d4408182290cde33142e4889d0e2226f42c4866d1f66196439285a50dba27040e084230fc222b450288ab141224ac28e8089103e27845058efb1e8a140c2af86b1139b03ac26f49c193820eec54149bd941e0eec58a489d820608a43378cc50a2a27342c4866d1f66169444e8c8f13d228142b689e308f211ec50585032159227644e83a51381227644e89bc998b2b34509844b82b6112a660c3b112b532fe1d28a2a993f15845be4c8d8196144a4e8c761021a3b424abc61508ba424c015422993a208a4292c18f03fa3dec2d481f1205e2c842c8852520720fae031866f14fd08a64e88103191a08a41f589570ea215ac5ab8ba502be070c84f8bf692af0fac3a88b571362057c0fd81011f42327c5fb43eb988a063c6088ba116a2070c394841d23923e945be87910e221f8c1f583131ec108a64ab8c8d13a21d440c78bff1742252c4a481c30e5210748c889ab197e2df4388843907262fc4189822916b132fe33783a3162932ee1828c9699670c147cf8c9692af2744646810319662e941fd81c312aa16444ab80fb136229f45fb4cb382063042646c9d10a46323477f842f13b932561cd8b50991b32344e88103192a32ae3378751162a0e8c5be4c959732325264fc6f917cd3256608866f15f603ac4d88bf718022c6c1828f9a99272fdc3a88bf0991b2cb44e8cc8d192a324c3368b21193e19bc2c487110e4a1b744af8a09140a47044e84c9f8cde27a41d189d0992f13d403e90f499271624649866f0e223f2c46888270f363f041dd8aec992b325464b8c8c8a27144c0ea4c978cda2c843378a09014a17244af8a0513a2032c2b6846109ea0c1403e8fd11416140c6a34c9599263bfc33783b107762b6a649c66f191f0e941dd8ae4991b040c6468751141e0eec3378b14991b284c33783bb1635320e1d28a0e94572e044e9c75116f922ce3a88a0e8f7f0e941d189d28e9b1d341e54559831e177c2c881fb145615640e390b0889722cc22385c908961efa431c43907260e5c191825510c531fe2c4818f03fa14947bd903922fe011c2d4904b03e131d62e4852301962444262422b832608aa632c1cb086642a25ccc10d15f5288654183a3151d15660c785910e222884783916511c214840a88558972710e48ac4af59a322d8a4f1c7090baa41c40c589e293bb1c440c989dc926f072c2198f8e9117065c7c947bd973246f45c94103995a040a202c1c11d9e1ef44454103820610146618a00880b040c5bf840502062bd449b89ad1592316e4788bf2926f303c49b4af5880a14a449b4a478ada3952500c3fb174511f62e98ce4883f07f47b744059402040c2028b7f15920704767818b083e3bec0c08839148e26b42b58bf3230640345f2847d17f92b4e2aa856723112a9e7da8c5494fb13dc06587dc948f13dc5f94a0182063032202c93702063034202874b005610fc46a894f0d7a090434e86cd0cca1442202c9370e962354081823b080a330c4d68bfd1746032427881c30fb9279623d84e715e9049e0398126926f32b40818a11020624b61d28b7e91ff082c8d145e78e921d1c2b3914488b310fc17e410388b2179c08148df89d6291a467c045229a03822f3c5e7186522961bf8ad28bcf179c015852910ea009400b821504322794452410382061162465c2d913860b72081c1031865215e00e818d20d9138e16c8c8f05b9040e15281030e1a3eac2c8866f0cda07847a085b709c621d4486818b10ad2286103906490af1c342c8866f1f5619b4152810303c23d042db84e310ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c2a284110c560e7c0c48b47169201ec2bd915a87332d6c5ca8b9b01960e7c5c186f3167d08a62e68f75191e2e945098b8117ee2f9c0e1818900f615ec2a2841122b506762c485cd1eea0d947b285df136230d44c7895f133e10741cc87110cde10e41148977033a10443f843999872257a0cec51b03390d962e68f751eca1624386877306ca065c7d38e5f0dd2423219bc711033610e411483650ec214dc1cc86e910ce0cdc00a870084531c440cd84391fde1bcc11481750ff5094e08182eb070610244d48b9f141a2e741e9841102f62d3c0ac8253073e2dea129c2530872302c20e8de887a72e7c0e1894512822e742c4833b014e2fb42368c0b13be172c0658b5917f210743c88797095a13ac3f189e7098e203426284c907a61a8c35285170a32189c30287d9074a0c72236c503021a4244670440988da17347bd846d081217347ba85b903363e241b281090ac214da2dcc5450b9a3dd472f8433137e1ba437786150b72191456f823b01ca10540648d990e7a3642322c6ef0dd218542e68ef508660a2c17c82fd00d607b42b0462b87622cea2dcc95f130e0e7c4c145618b9a3fd42818f750e4219642428ef688db1ed4506846d16f63bfc1d88b4e88db0e9450644098f6a406450984091ed6139423685cd20323dd42a28be716ae100c0ac807b16460ec45a54409a032302a1c1c4090ea20e0c08182eb081219142c1851b0bbe15840c785b90c56274c388843907260e5c119866d13a23b5a315c7370dc116e664a85b90ac32ffc2c1820b0ac2220c4e98711033610e451d8b8d219a195c78c8fef0212412c77285ff0822383c693841d13162bac4f645ff8b061bcc7c5456186f619f450743838812040c17587510c8a15842ff838316fa150e5cc802b0b061c440c7842f07260cac1cb851b0bbe15a47c481cb1732150c28e8761012e41022ffcc950b73063c29545618e6e082c6ad8c83145510262b084090b7217fc31586e112b619bc383c3af16351b868848a2a8c5717fc0c78561081214ac1cd8b568bff158420485ff1456284c337917716ae0ed458d45ff8ac210243158a128b731584608840985d616e447f8773032e410c35d802b081116e60c7852b0bfd158608180a7181514ae0b98b2f220e3b3228ec16b02e2412a236d01913610cc6236853c85d72c8417543158de60d7479e42eb8ac2040c17586450a561cdc2ef851d1166063c0fd8f05062a1524515431583f63114208837b11ae16a42dc81c70662382c3a88ba1062a2d4228ec6450a3a22ca295c751165a283a175c1030ac20bac0cf86450dc214ac33e46e18c8a45dc33ec737197d0bae2b087510206158489186451296067c4a482ea8c8b1cdc2cdd0b51805158659080a70206158460888d312aa166c5098cc1142645dc515862b8cde0ea458d459b831e07ec82e42eb820210cc49b81990cde3e4417586e90aba31422b0d0b518091526611866110f114ae0cd87110b06040421c8b931da216a48708ed70725054e0b581528813160c7d386ef081114760c781fb02e63caa26ec4dd0055128e1d283bb15c111f67028dfb10d608ea204c1972086160c7d386e90d5e23ec455839f12190f2e10b821905ed08a60cd871110c507ae2018b56830b172457a410383d6040c251859b079617541168229030a14a42e4851514022b244d68ba317e61ca48de8b5917fa1e442818efb105e079c255904e820708a40c2916d0a0607ac2518a010a52040c2e48515182626b45d18bf317fa070c394847c830b128c11481eb081214741168203205e06141d8895d1406281c06590728a3b0614291833b02f6100c0af859b094607ac5d18a110822107449684391bd106162cd84a303d62e8c508894d12a20612204c1eb081208a416181eb159110262258a10830b0e940c242c38a1e04047b981ff0b5217c42ab81f0830b426c20e872903860fec7e087910fc60f5433e82c307a61b443ca882310ee17242b8852b0c561754370854910ca1c1c204873f0f8a19140c29174894708a42b085290f6a128c20181eb159226b45f981c10a3a46f45f2874d17f9158625181eb06ad128e25181eb16aa11442cd81eb04521ed4564842303822fcc29489ad11e22d648de8b7f0f222ff4190842d1df6140c35f8f870ac2079a251c1eb16aa28442518c4107762c623a6c6bf09f9166e0f581031825165e2b684e719a1158607584e0894707ac0a4c92d1421026682281690132352c89a84a3029203fe01580fe8abf24a447444c78ba641621e5c41d08462a7a116c1c103862a7a114c103123a07ae11487e1115a08b426391cb0e9a070421181eb08060f2c7d286dd0f2208cc77d855f01d6100c0e08fa50f22204c77d856118b22dcc81b851d16ee3b645b741eb8e9a472c29181eb167619bc5b8866d1e1231142088b4913062b6c48883051d1507ae21191cb0e123b3c0c58b49130619b43cf88090f4207042ea8515168e15b427a85970eba31d45a684790b3612ac28181ea8e9b2a24201815f23962aec4b780cb0a2619b455a44c7915a08a43f0822d113a1d442118c1f098e1d345a844c7993e2d4225cc1930e2212662168392845b22b42ea87e10452131c3c091cb0cda2a0c0e088e7032619bc11986dd125626441fd8729170a05547668073045a268c25c899e845b472c11986eb0de2164411686611846) (ReplayFast.packedGroup 6 0xd4e0a7827f03fa2b341e989b11ed6140c5fb91bd180109fe045874f04fd0c6e21c8bba84ff053c50981f7877e022a0dfc1cb0b9a15fc2ec851b0642066c217838f037e1cc477e41db868a23f20ecc5630e2a40220dfc1bf0e360da20a7c5cd0afe34147eb8f6b0056143c0a7852d03b207f429d81730dea1bb42a8915d0e02117c7e78017002a1abc0fb833904fe076c1fa837083b708b45608abb154246542e580cb038620443cd81da84ff022c1d3898683ef2cdc83141d9829e07647d8414f9ed6143c682808b032e07dc0fe814f19863114346824f874e07e2116c08b03f21c144788ecf03162fac8dc8bda83f32a3c18d8b72829f3f5c682857f0b9a176428d82450bb6328c35a84850022006c640814f0d0d07de0458fb103f227620eccd05005608b2081cb5b1d9e2a82045c103025a022c60341498e263d02045c1d9025a022c7b585031dde05240fe8a01040207da116c43f0d7a0f9c0b641e3887e09020b6c43f0d7a436c0b685e683b308b4661808b1dde3dac0ec812d0a062fcc5bf814903fa14ac0c58c1303c62ff20a4c12d03b20522116c409011507de269852a83d7103c63241d9820604b4603808b03b2093c09681f7087207ac0158cad129e08b41ab8352849f022c09681d903ee10e465691a5025a2fcc09689ad011615fc2e68f751dde172c0658c13095e2e8c5088be503861ca420e8ae30af601ec3c88fd1098e117c6218c250a724354482422d9f12042408381cb0872066c2e6851b0bb20c8488586ed0dea10c20fbc43903d600ac0cd85cd03fa07dc3d690cd1f0a2d74284860f209507ae08686bf0a06435a0ecc4c9025a32b40ec852b03d6100c56f8d0906a507ae045857f0b9a17a4281812d09a50766045857f0b9a17a42818f75195a13247778203025a08b41f184a308ca07645fa824f17b22fa428b81ea849f1ca420d812d237a2d645ef87910f2e3bec3f188770f0634046ab83d501d6152c13f873f0d4210ec64b824e88770c14127c2fb049e2c320ecc08b0afe17342f485031eea32b409689a1135e26942e5872908761e440ec851782aa45747e744659572236c46e896d15962acc55f85cb16b2175439484ad0f221e5c4f3882f1026203435286a30a2e146419b84652329135e0b590528947128c4c644d3935a2fcc8de8bfc899322a4045443d8f3e205426b41f983361c6421e82311e0216ec54c81f8881322a420444af8b9a15fc2f4850317f9128e3de8a9e83d7240407884ef08f61e7c3d1879310323d442c984d2811704b4606812d020625fc0969085011607ac096874b087e00ac251894f21b5128e04581eb02e6222a204c12d1359022e09684c9011610245008ac916fe316c4d644098116081c0f58f850812065c67d4409825a420a045c1eb081212bc04584a2895f102409681030ea232b46044409825a10245aa839b16fd1026257812d03d6151c2958b7f1d9e3bec41c840907462c62204c00902e619c45698be51e8215cc2db8409159e2ff22a3c8d5001112be081812d12fd10ee77d84c70a8e355a045c5850a36177438c843b19f616dc0cb8acf02e6022a149c6b1052612ba2bbd0d521c60b6a295c12d15910cde2568336899304b42648737001113260968cc3182507ae0f584a3825a247223fc60d0c3a255a0f5ccad03d510268068bf287c704b450041eb825a05220cec43f0d7a04042f3416d82ea05b4825417988b611744e7412d820606740bc85d90b1211fc8e584a30a3617347b582a51eea140c4df812d0e2219bc0c98873072a14fc32c8561072e215c008801b1dae03841f183d7060d04b67b5850309ca17347ba82a5025a28840f581c10812100c5a48b3b169a16c45a34409838210242da831a88132dcc1cd8b4883d70a948e584090736260a096c12d0cde17347ba82a5239630cc0f5898916ea2c22096c2a518423dac28184e50b9a3dd415291cb0cde30cc55e8971156e2b0c54280cb00fa0c1464b812d0efe05544048b330aa1128e23f91cb1352128c337866d158a13244ea822b173913260e08bed16b21e5c3c18b1319762f82251c47f158a19bc8e589a917da2dec5898ecf060a1e8c3368783192e2f8223fcfb10cde28341dd8b12886310c40dfcef1037e1882204c5cd08fe261a1e9c5cd08fd0bae2e58bec84531d444d84179845205e417587510cde2c541d78b5085d70bac33783d30e0e256a1e9cb53075e2c5a1ccc02b0a0e21621c1c68f0b4a3cb47a9436585162a9a19bc4e71ff505e61149177045205e4152c6f3054905e611482eb02f21d44515866f0f7d05e633784a302f10bae3b98c32854b3e4429542538d86418a114c1030452300c61990b48453067408182291806094c15290b484a7300c5f68253158a2e7c506841b0aed094e11482450b3508a61148c030b8a2fb45cf90b5128e287c4a18efb10ea20e45068a351e2108a6222859a833b0e0c1758103033a07f47778c53135210245ce81fd128e250c5cf8c0b0386277c2ea8ef5164a2fb463f85bf17f22d6420884ad0f3631f42cf419d82060bac1c1840904a63d942e6851b0b12177c7ba846d066e06741b28229073230bc4f789e91412070c5ac85450f2227843f18f70873306742c4846d0b9a3dd41cc83fb188a2e545c78b9b0de6172c065807b0af624cc22f8fd0873306742e68ff509ca16242368f750732)) (q (ReplayFast.packedGroup 6 0x34d433b86270812216c0be475d9cda39942938dce893b190c24e8f6a8e9b11544b947459a22354c2608d4e80173444091800a8b63047c6cc8d970b6235e2380c7011a22045468b471b88aa2982156c2dd05591c1e8c58d108e03046408f8d608dc30284052859103211a265e78bd317962ec45e18689177101a6034810e8d6b1c4c3a146a98d522c62358c1191a4d1abe4d6875313551aa63a98b148d4f34f46a988211a2d00be01786a711020244440860d005f1a9c716802f04e23502353c02f11021a9c354826d04ce3872354c5c90d991a9e01786a704e634ba353c26d005d1a3659c826f04c234d2048c13b1c0d00be3668881012200bc6a0804505a202e4346402f805e1b32306c0450c191a3e1748eac805f02441688881017200bc6aa80450d1b04f4070402f81222204017813f027a349a017c09105a2220405c868d05320384017804500a234bc6a9883f0cee18a4859468d84760e1402286879a5e0acc6a9467d8cee42ca32bc2e51cd1024644080910d99191675b8e45024a00d40418487091646cc759460f824a04646da460b82623802140c3570502182a048c0910c1e182c302462b8c8e254c60e460b8c1608ec159862a8b6319dc2d8460f80be0d5c14c82811c5a3a4401a883f0f52096c78142818532191430786571b72391c2c98035050220fa32bcfe90f6e096c3d587c90f4e164c6d546459d7a39147f480350eea20fa307c2990c1e390472386270cee3fa43db88370d25183e14c82d1006a20fc3d487ab04b61f2c7f48f3705d23aba2f6c5ed1c390246048860f0c572484072460f8122181411d82b30c17039409f8e148c0b3e3470345ed9cb60acc73440918532182c0488e5b1c3a39a46d685fb0f4d024614c835705a202e417180910c1e17b4317820d0f660f9430283c48c1f36cc6d78db117ba08321e2ce8f078a3a42306d0e505a1182e14c82d105ca396c70e8e690f4e1eac3e58f3705d2398a048ce2d1c8236ac08c80370b2601743e6876d010206946e28dfb009a02422f6c0351d663a2c6d9862908aa17b2302c20d0bf71eac3e585928bdb046423b45e78fee119a2a5c631043201942d582e5008a30a406b88ae894f018c2a5409d80ca17242d580a1013a126c25381930ad21c544074239823a244c18582391269172603282790b750e063c583808b7f29ac1de8a568b77011409e80fc8b7312ec3fe45b19fd21eec204459382320c2a2a5c137014102be0578c488a8f18ec813453b92c226cc03d8a268a732594514807d14c914ae281810e8a3310fc35e85e681c70a640714517808a31aa210c5171496294c2108a408a2f293453184271485134e2d485a7087e408c3a2447f831e11fa264cacf020a1afc42785a50aa63eca257c95913e201f44e34451895a1142214c42908462e2a232c08b0b962ee2225c58b089511462eb882d0f3e2054819444b831e3f1a223c60b235110168de8bbc87f7391419f8ea487bf05442ca43db811603240678994877f0a3417e83d105ed0ece4cd8c8d17610d4e8de8bc285d70f6c1ef8392849f093c4b9807f1325093e03d807915e1071e38a832d0ff1065638d888c820706540e38f8e81170d4c045874f020507c66a08e8d09163a2a081c10303e232b4608424b9a82044c6d741f1820607c4045421d83960872116c67b03f3017c323824b0f761a9a0fbc3d5016a425c13e41f1874e2df20a7c8171a0504b62e482ea8207022c3a781f70a52040c4478891011607dc0a784650382175c09685c90ade14546828cad0d7a269c4c389a30e0a3b3c0c584050f3e1e843ae823b0fbe11ec393899f1e82142432d871315a1053e0fb814f025a022c2b785c9020614a44d8896f1a0a063c0fe89a71ef645b44d1902f0b521394256899f1aca07c40758ffb0b2e20540398ee9205223a20fbc1f7025a112c0458a13195a0e9c4f441f783ee07e46568c1483f307e40fb81ff087e04042f641f983ee040c4af8cad187107de0fb8103025a26c45668a13174a056c7e08795104639245f38b6317ed07de08181f7198611920fbc12d03ee112c6618a1283ef040c66189b115ba2b32081c1f70766330c081830508a607846828cad03f208b44788671160d040e0f08d05195a093c1fd810317361e8c07887831f2e2e52127cd0503c2093c04543b3811607dc0968bf703820ecc6478b59237a1e5460088230d7e1c7c27e882b17cd0ece04583b316ae0efc62083bd16350efe04583a7170107de04581f7077e32b41d38a8e877f303c0458cad077e0e9c04543bf877e27a20fbcacd08a2022c09685c90ade07dc50981fd22da40bc2818bf717ce30040658c8d08c205542238fd089570554223c07311d104b60a7812d178e111c29489a8888f053c22381c118162fb468280cb17f246f407884eb08a623da251c4ab1399111e0a7812d178e111c562447f987a3dea232c5291361111e6078c0a87670ecc045443b9e6215421c8c4eb072110c60e088a28813191c354438190b22a52124c2490701100e2758cfe87cf116c23f43e38e6217ea1eac12f11090e3e2e4890286d300dc47c435780a231da1a9c753011504b638e812c829f053c77742d98b9a15fc17082d904ff02e4683414f81161d3c0a741d98e3607620a7c14f04fe07f456681c107a626c47b5835309ca140c5fb844708a6300406580f11949) (ReplayFast.packedGroup 6 0x220413d80ab0d92097c7948511099a03540be84a681ab3a3c6a080d51d2102ae055888081ab19dc31540ab90ce002c253406781be07dc05582c5004219bc03386cd02660bea055c0df03ee0a640108671022200bc045825f236602ac097813301aa0c443e68f0b1e261db4107805f0c8a1e9c72183691c8102ae06f81f7004219c48d980dd01b60a64017808b015604f409d87a1177102ae33891b3022200bc045825f01561b2406a83110f9a3c2c3b6820f00be19143d38dab1c86390425d8238841f083c69740d59d1e38b46a08e8d1d16122c2dc40ab8d9a02ac06a8d53052234ba055ce2d015635020fbc1f710aa07dc02780e7004219bc05a84be83ef037c168883301721ecc010866f0f16019c868823b04be098c06a86050d99037e233804f21ce008402780df058a19bc25f40df8cde07dc06f80b9097f326c0044467804219bc16880b908ce011406f8067004219bc4f587b3001230fc16886670e860a3c7bb411b82363a32233c27d00410a4631486c906ae35546a7867d04190a1e1408519040d0a061438e0684c71a1c6a0420f841a353a0b4c04918c502a60458afc8043008405486bd050902a601080a9005e022c3d9813791c6457c14240d591020a0436640ab9d1e18a474886cd0266039c6d7829914661b92054c02101b1024609d8e1480831c843918fd30dc100860488021008202a430082990092396c734802f011603546bc80ab0d9a399c25f820f0cda2e9c5da871b09da3c5a055c111026e31dc6d68e6501560c3401e84c10521035609d8e008153220470e813b21fd0246020808f9cb609cc69a40678d7a0022020c8650042099c1318e2d1d1e00bc04580911b0a02a45dc402190b6023c2338d35009232c46578e690f6618dc3008f0d05320cec020871d0cda029405086e1054a00843908f5f221a39b433a86250d26214443487e90dce1b443ae83631cc1010642d808f08ce34d40208dcf0c8239b40048cad01a9010630082990c6e39a403382c502d239643f98679132e19cc7328649090e189c02040678c6e01246588caf041e129405280a10c96380403381b288cf023c1398e5a808301042f38694811f216c047846704ce0ab443287b319b6337402486370c0219b405086e100421dfa233c08f10b6219413387b319b6337402487d70c6e19b41628bcd01421b840108f5f0d660bea1e2c99b00fa2ec2047c85b011e099c432820f19b633740248637094a0294050864b00ce06cc703420f805e022c3f989970cd5023e047885a82d31f5c36485bb058a1122047c08f10ca012440880e0811f21943f986cd132e0f1413387d7058a0a6424389c300921ecc7478e8d1d1639bc31384bb0cf21a5442688511e423c4c10784671b5e010405a8c6b1bb605a404788410a71219e6a08e8d1b0a0484253486584ce09ac6a0485b90b6396c1368e1c90b7098c1338e2c84cb1a341328e2c8063017c018484f9af209ac688483f82ba276a416c4c1177119ae3358bb8904339641358d3c902f35e469a81211ccd20562ee80490cda1b82408c4a522991ff6142915501b11fee25387fb09f213bc5fd47fb8ff62ea42788bac8ff72f943a98be28ff3198c2c889ca8fef25ec6d547d98fb235523f8c75317d11f863838e3706823712383c33f069e3782335c7071d6e19ac6cb47df8aaa32223eccd3d12f6345a235c51b08d51efe230859a8cd712f475942df85be19aa38dc009077a198c33684730e0f336425f84bb1b2511be2bf853e805f00bc35e8707005e1b247b5871b0d52198c336846f0f7d1f1e48a8a788f8b266c4d6874f13611efe6c68e8a8e0f1c1c01747bd840a381a3ddd0ab17c509961328d408497092c6c2411b823636ba079c0f3144906ce0d981ad0ad11ece10a821905a11e8670a8e110976384a358c6b101c11e1e00d801301451e0637487588e0f1af42d8400b87ca002a358c04504f91abe5308a790ea629da354ca7914f61d3c53046499cce12ec7324229933608a44d5460f933624ec3c084f5210d16fe2ef8fec8a73234c4a5416582ca33ca253c6af13350f96092811f1b290f1632486370ce50c7e3078d51023a345a143c6b11b510646024886c8153130425f8e8b23623a32017c0a90cda19bc01786cd0e363a3c7488cdb19ba08548d88e8b050e143c28185890056457c18f8d85055a130429c8a6f1a821cf40248601014a02842538e8908fe0644145871108810c7e74786271d22013c42a831f0fad0a1e017871b1d1e1b348d88e8b050e00bc0548215009e1c1c013839901c10ef66498bb8863f03847378299016a36bc4bd87c707ca0f12054c31f005e18dc366871b1d223a3c2df83bd0a1e142479486731d16193c2608e5b1b0a233c6a0826b01510ef618f83bc8b7f16fc51443bd94c21aa41de8a78863f1c6c01786711e523a2c13b8e5b04f6350412f86cd1d223a3c18f850f01520a1e6c284c114d902a6027885501ca0384737829901520a1a18fcf291d1619dc18f8d85098229ac52b875314d10c7e42a8e6f045a1cdc315831f099a318409f851081b31aa457e40d58e3e2f4c58c83a316fd000e06a800301b101a608780690f0d00c6018808288ff07f423f4781a1562eb23bfc28f1ebd1c1e8af85b194c2102653b875114f509466c98eb51a9e3acc6d982b904d209420bec5b11a22354c6aa87071a9e))) (q (q (ReplayFast.packedGroup 6 0x84047828b0d0a086416b8027017202fc08b806122be0362030c02700c2177409b86310d963ddc0a387430e563d74834864d03661e1a16bccc318f1045e1458cc302f208ec010808f05160864614915f01b2129c18082d10d9636bc08b8e8c858f0b1c3188685043219bc32c8f5f220a08f43108f4500260f8c63c428b811e00841458291858e0b5a145c0090516008404786cb0522059418b82cd220e0ef48a584bd05a10c5e01082d78d0a17e2168cd851af209846b9428b826e0a2c148c66f05090a2e13e828a81eb03d41488e8d07ca3542148c12102463502145c137093d03d66c283e51a2102be1cf8080811f03d404780af042a0a2c148839922bd0a46386806104f62052145c0f5011e01240578215004214e417d80630cde19b432c86011e1a028c0e7870f0dd63eaa132c66f0799023e057802101ea18f410a866f0d96196442c8c4f011e0a12131ce8b097a3a32116c29f1a7907e66b38d930a4e366a047c865011d002e0058d411b0a048474640af804203d400480af04c60e64145825f0e6e18f410a827b01aa099433a869b047608b414f8e591cfe07e469e422d9b3235e46be822d1a210a2e07a802105f6013c1698ff684cb099472d426385f602bc0048737004203d413184a704be09ec365800b04ca205a131c04f05a64092057c02101ea00243f680d905f6098c145869b0d5e022c14c8111052204d4703830d0f92099c7908e6b1cb202bc6bc429180421abc0458bb9042a27ac31e8f770e861cac06c87ed0d9641a4794884f10ca399c25e8e64851703d401080d90fda18f411d823d00920a2a131c215004218f44f5824101b21fb425382910d363ddc3a185b70e561abc0458bb901961b2c8348d9504c61fea148c7ed0c7a08ec11e8301009235046c281210d963a32145c8651042213c14f8e5a84c7136c3a08481210103d607a866f04c60c1c07a802100120bec0988631004211f41cc869b01aa1abc045892285032eb42738bbe84cb39bc748822d1a8103567bb80d484c703d418382fb016a1ac2128cc9919b60a6c000424b8936451a07ac0f504960e6414280d911da457a125c0f5138a0bec010828501b21cdc12586cb0cda3ae47338e7b179a08b46a8424ba0861cac27288590cda221c7a340f585f20bec09b80f51e9204bc17a41659d1a2b6473340f581ea0b5c09b8e2b05f504de132868d1cb503d617d823b216e221413287e51c3902767488e6f1b5e3a3426780f4805f19547d44021804204dc017827705ce0b42017c137004200bc17382ac805f04dc35e813700420b9c16889c3000a1f5c14c804f0502008409b82f30d9200bc04582170d66185435f851f0c3a02740888009050a0ef43368f5f204e2fbc0b280650b56233488d8193117105961398250813b147c4e18005009e00bc0458021042e266c04e811b863e046c6a04137805e022c01082170d9a193c12582ad110209dc31b82e5052205e4131850d0ce646c409b828b0042220413b864f0c6e19cc3dd816507790a2e13b864f0c6e19cc2d58f0d02822334783836f0465059601082170c9e0ab4440827705c618dc017808b0e8a01fc4fd8591050e0a2c1478f5f0c42147c0b28233032619040dd416582ca44fa143c63704ee08f400880531f9e1572131c021055a2204172802f01160964107899a84b309dc2528049188d092e13183990d9a008410b825922d6143412582910a0e0314017808b05c61d243a385550b4e0d7434442599272008410b802f01161b34140864f04c6143433981370496215409f85c904b246847ef87bd1bf609bc6934259849600841718217005e022c36682810c9e098c2868673026e21541cc84e500e21574008801d00de243c12c90dd051e147c38581650ff211ac3dd83bd13f6471c2cd426384c6092c01086cd0b92085c172817922d60a1c253429185ca05e410b82e30481098e49c82630503198c004426384960084017808b0d9a0b940bc80b90b92193c10b80e5150e0384147855d009a1d5c310851f13360a0410582070326177c24b8ecd0ce5092e01086cd0b92193c017808b042e0b4413b804f0fae18dc895829912ea001412581110732143409f81330ce6457c09b87bb04c627ec03f825084c73f7c2c8902d227d09466a083170d4d092e168804f21ce008416882770d9a1724017808b05fa266c140820708722a1c2ae4239808208ca0bec4a722be08a2033c24100110086033866f0041019e010823900ce09ec4404067847201140338e691cb600bc045802104be09ec33386711c3a17b4314817d022211dc23980431cc905f6010817d0473019c69a8e691cb600bc045802104be092c4408d79023e0ae433883110f9620dc11c84c11e523992125c02100ce34d472d827d009e092c05a82511cce04cc0704251824a182c253424b80ce39a472d802104be36b422788551cb108e634b85f50d31083e380824a83ef214c7f4417d84f6183209ec1a51bdd037e2b987da81ab30fc3a140ab819641d2033c0210cde019c440802104f6019c010866701560ab43d980d50d920e6406f800905d2090206fc02100ce02ac33888811e52035436480df022200bc045825f04a20c3c3e687b9027a2ee43a284c11fd23af209ecd111fd2366206fc02f01163a3c6c2882d1d15035633888811e5200bc045866a8157019c010866f0ce2) (ReplayFast.packedGroup 6 0x2edc08883f514be032c0e18b590f221e543cb879b10461e0c1cc8021175e218403d8bc71ed627e42bd8bb714be172c1fa84110a062f045c18fd106da32d21ccca5f0baa27e41cc8fd7178d0e6606585cb0a2a0e3c2cf84c708be12dc5e08ed9178a32f206ec28b13f60a2c0df83f508260a645eb8a6108ca2e2c5dc87290386032c5ac87910f2a1e5c4018783101a0e645e38f6b09ca142428182cd063e0e7c25691951f2a229c06e846320910e66530886107820e621cfc07b197106fe1458bd3051627ec14581bf05070ee45a241bf85160fd45308bb9019606fc18f85031ed60a0c5e341bf85162ee453080cb124a0fd427591bd062e0e7c5e38b830dea06fc1d5c3ad16d50e7e53080cb05050e6657e867105990e4e332880e8717064c439839487030714526436f88f615e42eb818b0e0a166443f43698af203c445a435f811627ea1aeca7901162f4a18fca7101162f0a18bcaaf0116286a16bc6a901162abc38f901c80732a2c01c42cd97622f9c3a78be485232a4439e81e884cb07040c3826483ab06240ea428b81161f1a143cbcb17622f0c2cb8bb8850727ec530815b0a262ec41e0867115f907562b8815b0f1a0752132c57111e6056c3c6426387960efc01642519552022c50b42399326022c4b1422d968a42644fd422997aa0a9c5c4422788be11e424484a9175d07c60cf83ab07522da20bec1c1152500e601c822716d9046e5eb8429155d00e601c811a828743343bb411b85062a3207ac3250725036e0808142805f07f401740778b8e473a033c3ab091900be2c59038804f17ac2b2891e804326645d784f5176d006e03b80270036019c035821705ca0bbc01083070c4604bc5d58517179a163c0178009195a428c2b38734805f04bc28b8217175601143118229032608e2010c0270036019c03b82ef0042036c656802f2145036e31e85f70d360124639806b042e002429c911b138101de013801b00ce0bcc10b802105ca0bbc06d87ed045a0d7c00487fd0a7219b43dd80f5023608ec03b807d02f9046e010801b004e0bbc06d8067045a0bcc1af87fd01ea002433687bb0d961c4429c8257042e073c1de854703e2002422a87810c1d03d6004866d0f761b2c09881051fbe0ef42a381f111d60a044fd807f1aa1036e013801b05ca0bcc0108307045a0d7c00487110236036c336875f0f761b2c79381f101ea11544cd40db823608b4013801b00ce0bcc1af82e5060e095c00487110a720bbc10b802121da25f40e783bd0012008433687810d96036c307411b845a009c00d806705e60d7c172830704ae002438882ef0ffa008408282630cda1d7c3dd86cb1e4e07c422a82510476046c03f89fb0b220a1a128c539004e085c128802084c7006c082822d004e019c179835f05ca0c1c12b80090e2214e41778217004243b44be8251839e0ef400480210cda1e04365816501b60a04758422d8036009c033822980d615720b2c0d50779046e1168d4080cf006c01382f305de19bc10b80210c621b2c42c8066822f181c1ae40dd838622da06dc3bd0c860594226811681ab1efc3dd401b8036009c01086c50d960354253811b0b560d7c00440d580421b140bc80d50c62009c327801b042e19b406d8065014a16ac132823300920114183868505c6188436a86fc81b70084365811b004e085c362817922be006c11440d58036009c01082790d9619bc08d84a680ef0a446a0401b84c61e2416b80d5004e085c010864f0c6201dc6568f5d0aba1d0c008801b0e26073c07340778012098c3c48027042e457c03b409d815228ba03bc2630f12008406a82d70fda009c10b86cb0cda0a14145825500ee152c022813b22360bf4051838b1e0e08cc29a809d01b608ec04682510702187a06dc7bb01b60ef443c87be813b3a2c1368e4080ef1b2c33687bb0b62022c03b823b0bf21a143418871077a2b3c1404077822203741668cb7013a07c403b826d1a5d0a2e08887ed050a16ac327825d00b61b2c2d8808b121e027614c82cd013a0c343e48f210fb209bc14542d784c605e406a8027042e008418b8cad063e0b5c12082e3060e08f4008825d06bb184434f42d78c0e18f412e830700360b5a18fc263004e008434e8179042e0c5c34d8f770e86193c7ae422d845a344218bc317004218c436581450c0219441834317804200241318179004e085c387866d0f760ef406a82850d361a7432786cb039e05143c091070f7e05941368e41119a3c342c889c085a3022c20440d581aa098c3c48027004209dc318866f0ce2194411d80210d9621c431880270c9e085c004869f04823d743a186830e821abc0458bb905030a0427984e917510a4669e829b1a5d0356010869b0d3a098c3c48027042e035449c428b9c8e1fdc7124147828e1f040a24027804e098e362802083670a7c6ca416584c6361208bceab1b2212f4754408f88b6117426e4027811e0084148828b011e008401380bf022e1a7416b4027804e0084047828b04321a140bc80618c620352013c021004e1a74145808f022e05e410c86851eee1d0c166872b00c216dc62f915f01b204dc16886cb20d2441c0b2914b097a2f6c5dc8bf109da1fc208bc11713d60ba48aa411784320ba487540618042009c34e808f05161a1410c81791eee1d0c2db872b22be05e406c86cb20d2059426f87fa804f)) (q (ReplayFast.packedGroup 6 0x28c23084e700fe35620eec0290112008453681e11f62143c68286bd0d9a1a4453c8bc714e2299c6c689ff0b8e12b42738cd6805302240f08fdb0b4e3ec428780211a0a00ac66186bd20fe104c7a086cd0cca1c4c34d86f700523dda0eac0211a0a00ac04481e10d7a075447a915e83ab02240ea8021195a34145308a7914e225a453383691491075604481e101363dd42d385090042341401586bd08263d0438b871311ea2b4204dccc30041022604d8a1b205e00846828eef14da02240e8c50f1e1236345388a6709ce3862044c08901bb303c01040898042134c044409b813607fc50d40a5995a008204dc021143607f404485a71f2502260108a6d11922314044816d14e902264dd89691a0a3dd418f8a670a3201ec075859680f320942ce8c2680db01e429d807d136d008604d808b17ae01b404d808907ea022c01080a50a523ec40ef8bcb0252079c045831705062ec2052c41508220fd43368129014a074406e81d5137e1ba47b585030b9a146c2c485d90e2219bc0c984d708de1584365838b150e45a416d40dd96e203720e8c52316e20752052c3f50252022c1018fb1164a02941288405135102961fa81290cda02920c2c825104e20343cd84c50b3a0772036c08908221ed4044806d013604ae045822c814b079c095406d8042026c20a84111f8a28ec336812900da02942e68228814b022c5a089f7076a2bda036c19b0b123f147c48b210116176429181e702f63c24052846d00d902960528c1b18d2093c23089f08113026c0108089030a07441fa91cb025207560ea81c10116266c2da8b6a83ab022c55741d18a4a00820c2c089013600840c2808b07ea3ec433689fb011607445b2866f07522bda0e8c08b02b6075411381d1075219bc540422781162a341418b5e83ab022c5b08aa503a310ac85c40dd811609444d48bed01ba2d920dfcafd07522daa0c2c089013611940458021164215140ef818512b227cc065866f13e227cc4ac84f513ee15b423080a5138e01f47e889f50a06345482a8d58830b1514590808b17960fd4337808b049e056c0948185191a25cc1d48984830b022c11c8b5f01960752095c08b076504a60458bb8811300842c485d90e221c94375836106d60db404485290326308c3308fcf0dfa0e5413c864f04560b8c209866d039e233c16d40898042026c09587110b121c941b5836d02521b748bb808b0cda06144fb89f313e2022426489f4830b45dc2c4871107ea1c9436e808b1796022c80e8aae8253080c38885890e4a1b748bb808b0cda19bc5928185025227da0c2c0a50406022c127808b1a36348c692815b04da2bda095c0210e22162439283610e22066c7b0412993e227cc04489f48137298404d8529004219bc4dd83bb145d01de2b6807681cb03c40f4877d019a04a204dca7b12d206fc53680210b1229844dd81851436108c0958a710a0619b47b58a6714ea363427a80e50822026c2208f091d81026e119819301360db48c740e5825629c43368a6709ea140c7b58d8d0846039451f8b7107362922072c40f01ca08ec0668d9d1b420f5c8e690670c860dda095c4eb01e20a443be866d14ce04ac3378a2e830b45b42848184805f45b4252802e837f25a40cf8a6d004216241138411082615140df8a5b14c614542b885d50cda295403d84610136290c38481890a9a2964592846d0405026e38887250dba026a0dfc19f059a06fc1438a5114ea080c50d81c50b8e2c940e88a70859b19bc1dd8a30850f294453a841d0b1219b4143846d14e10a1e533807b0ae22314464819f00ee165c08a83a514920c6c21c80a51a85089e530822714f5099621982fc845310bc28d85890bd2140c7ba85d90e22066c7c487611dee136462a4227833e29b401082270406286c8178b2514ce28dc53842278042089c1d88a3e844f3bfc1d28a4883bf19b40104079833e01e429d406d8e2215a403688b8837f1ca4528418588fe112c1f5802e8043077c354808b004226640c288a917910616354808b03be00844cc8bb70a5227e41fa85230ae2143c0c28baf1c9206fc5568c3b0e722d0a0c2c15b01160b0c0c281c1155906fe2b8851503be1aa40458bd50baa2edc010899907ea39242c38aad038242e40c3822904ca23cc39d840f00e61e44414823b044e06fa141c1c10309079e291808b02b620fa0efc6a901162f5c354808b00421f14294850f1ed62f1c2328bb907ea27ec0ad81e7059a24645b1881f03be2c9c1438b8b081e0a0a143c5150116070c3948927098e0a1c55741df82b62d8c412880d0116033c0ef859d0382131455784e7050f14145e141e79c920b5a0efc461037f056c1c78ee303bd0086010828b17a50086145802117ad02ae0d7915c80430a2c01083f501563dac77781fd14c22ee4557850306a503760e085b481571c0c2ea828b00420fd406e80ab050e29840968bb917162f2c5d88919037e1ca40e1851509ea2abc08d91bd0ab62d645e1887b0f22140c39f8efb105e1a8425181e6850f037414580210b1604441fa840f164e039453083db17722f2c5d8891909ea06fc55791bd038216d42898bc316d60554281840b1f9d06fe8b6847f005e140c0758073050d02ae5308bb9179602ac5a240dd851600841fa8a6117723dd428485a522da2abc8de84ff1785008614580dd17aa06fc5c4872913f2) (ReplayFast.packedGroup 6 0x3c41b7414da23e053418e4235868237e20e9c2b91d19061e17082dd046a0a220b7c01d059503ee41e878f10761e4c41c8efb0382056c0c38ff322fa075a053c0fb1986029a07dc0fb01162e2a053c08b1246029a0b6c15f0df1029e2f080090cda05b404580a7133617841a387bb056220e4409816e814f05b42f08347165a029a0b7c0a71732022c5e18afb01d62ec419b8bb882db029c2c8865911a6006407d818f01162e2c19381cb0866087405d816f13823d1411b824281f703ec1e485e1068e0064472801a81f717841e4834703a603ec2f080a7054a27ac0b641d3814e03ec2f083c9068e04a6152800881f717841e4834701f615d438e85e10386022c5e589eb0012145409484a703a60d845dc903b1072088c5e191130e4e3e4a0e9c0fb0e3a178400c801b205604a4253808b179615d40e182b1107620f477488031772217c84f882b01b2055411f41298bc200240458bcb0032006c05389b51772238434489190502074c54e40fb81f60d743368361056220f4401812881f7178400c801b014e022c07d899a8253022c12881c3014e063c094909f12322ec40aa84f71d9a01cc24a423f8dba09d20eacad505c107460c781fb1e0a177c0ea866103a103ee1e4808b06ba23941fe8591168a249407d419b809208fa095ce1706fa3832053c19b014e04aa132c10104c9066e2f0819b126e029c2f083478116089c00d89c906630ff45c5420b89162e9a053c0a70bc2082c19891a3068e0d4c1ae83ad06bd0d1e19883470ee60daa1a3c35f06d204a2198c5e10012022c4fd899b068e178419843478b8a17848bb866d0b361eec0ad84f900f6211c2e0883d10061e3c7b340a7833a029c2f08008814f029c1a3436b81162f2a1b4c15b0df219b41b0c08b17610d1e1af85e101160d1c85a917706610d4e0458b6a868f17840ad83bd0df219b43dd433196d619bc1d482848643022c1ff8b8a81571614055414f89ce053a072c4eb01c90c6e6118542862b006464241f1877607c216dc5cd08dd0b5e1a48706859b127479442938e660a4a13ac019190d064613a8190854f1c2c3c0428780323cfa141c01906e9090e00c8378845b00641b9422b80320dc2114c0190829089e00c841083ff00641214005803200120f3c609070505e60bc834683cb0f9c0b641d5832615220e8cc230ab107262908856838b006481e41278b060c52044c08b011100ae086802b209502ee399907a809713cc4c940198042077c00c804b017600640258bd682372f5c05dc08b14f5012e3a881c5003200841fa804b0236103c11d800914c22abc0e0822b16d602ec3cf879303c9046e530804b155e248c49281c5003200841fa84131716046c3948009054a16445e5866313821a6c35986cd09ca08b4113818b06d608cc5b5404b838a006401081c9081e072c596832717322bec219823b14c2266c18f80eb019213c40048925031e248c826816f00963b340938bca83930064010800914c207244cd8b8b038607141fa82a5179629f45dc41c9924624940e280190042464400441c58ea20064010800913f607145b5866f07522bf20e2c019004200241fa8711124a248c4fd8a6103922abc0e28b8b081e0c84216823b1f0e31bc0ff879310763d5c272866d225e401c5d884ed063d071615381c4839329844fd8923124a1c4401083f503363bfc5c98863171616a40e480110bfe2f2c5dc815b0f861be436e87eb176107168bb8bca837f2d9c0458a44837300842d84181943a022c558404b831e1bcc0b98b2f1d9a08a4025904c81eb1c5407a401f9556022c50c4019803200840f3801e803306e4386801f011600840df81810b2219bc00c8fab0cda0db4450885d118a21d20c0c1d5003e022c0dc81bf1376103c5288a1b038a061c20d88c9118a1c343b98f4114ea197c0c08a6709e629b20dfc0a70373007c052c08b0149007e0e881bf0cde00842c8870d0cda3eac1b6801f0032228442e892310e9006600b801910e9007e336866f0b22063c2c681b9037621d40fd801f002e028213ccddf1d36149c75042518ad62de2120ce1f04e234da116ca61062e2f2c0e08180844f422c41c87e303860f0c3ee41bf995a27ec11381be8453086c10a8376844f19bc0e8c1d117a507fe0e081e59a722ee20e8c02103a2077e0f38bce83a31d4c2ba81e503be08ec18b840f14c22e2c0e88cad16d507467f0818b084a3bec30c8839177213dc806899b03a22f0a0f2c02103ca022c53b875303cb07940108bce83cb077c5938437087e0fd42ba8a61171617140e181ff0e96079418f899b09e2178c41d879316b22ee20ffc02113f62cd41d541e7811629da0efc29903ab330c20941d19f7a16dc56740dd89f213dc5d340a580421aba04dc581066100a62d386c08043026c014808b0042248c0ea402186ba00a401083f5014a03740cf81df03a103760f0808b1f622f1c4fd8d050056022c85c84170782248c120866715f9029605280dd062d0296014808b13f60294014808b0755077e682808b063e27ec8de81dd8a52266a0eac0211a0a00ac48b41d1825200a6014809b813610420a7c4610ada11ec0a74029805207544028eef14da008468281d08113153c1d183a7145900a604481e114da0084682802b03aa08042878fb1005207742c48fcd1e1219bc00f8017117a230445f88b11126)))) (q (q (q (ReplayFast.packedGroup 6 0x40c10e8059012a023a081c1cb0bbe14847f18f4f07c242f2061c0210b9e089c109800d00320d2c1e681b105960aa425a83b30c2606547f28ecb0686050a047c09b004201c4006804b003e03041138b990a22069c08480eb14720f3400c807302de1bfc050808f1b96388417990d9038e128a060c433044d023e5828b011622165c5854071803e026c03882270426006421981cb01823f9431c84d50e620fca038c01f0096084c006801906960084113817b0866072c49b81a705fa01c436383be80e3089c2198021034e433c1e680190282372c038837306ed007e113851b0136177c109834b0866072c00f8afb031e2e642c281090286184c3988485167a0fca00fc1cb0866026c0f0804b042600641a580211f1e2e4c0818557037e0aa404790e11c760fcc369861505fa007c08681ed0a2204aa047c0210866072c7c7819902062e4c10982d500320d2c2d285a707e638ec06082fd05ee07d40d380c30d8e0f4404781448183008421981cb1f1e012c00683cd020204340f685111c360d446fe409b84c6160428d8227039610cc2ef821300320d2c0608afb031e0fac13285a707e6050c196832f0135050e15481db039d026e1a5821d1c76026a060c2a90596160428d8227039610cc2ef821305aa00641a580211f1e2e4c08185650ace066406083870b4e0fcc71d817701360dd40a141778b0205dc3658368870f072c2ef834b0cb60eca131c227039610cc2ef8019069600842e782cb055209947c78b93020605ec0cc80c10766184c7f2838681833b6c21984b5002603043388262870f003400c83cd066a1f4a132cedb05520b2c0e584330bbe084c00c834b15f6063c2c78107096a0ecc30986b911fa128c1a285b31a7e0fca038c6bd08b1012e0528071004209941ec838709ee012a132c0210d8a01c41658bb5132a0e5406e4071804201c413280a51769099605284b6803f00841138265003d12de36284e504260b5401083d9050204140a282fd05f616ac216822687b31b1416583958696008433683bb00121cac35a4147869600841e183bc80e3084c362822704ca139416a8021072a13a425b842d063e04147e483d9028e01c225bc21305fa041418f439580420d2c11382cb05520ef41cf9062837340c41ca40a5814a022c0dc416b82d600b2052c0a5088b111411342ff87b2110417f43d985f60f6417f44a78d0a1d92251c34b042641440e743cd80320f345a244478d7a0f0a1e6c08b003228fa123cf1f048d0dbe5c3808b149d0c86190836e81b707ec1e680da87f31af4366436f94c20fe452842998532111a11dc36f04750b7616e823a854b0a641524017802e08ea0eac1d50475127e61b823a822f0a6408b449d85323df2131c26304750afe14c82be892f0a64881448985321f52240c299201d11f614c89d685270a4c11d41eb83d608ea1b2c365047511ce676823a85b30b6411d446f8aee08ea1f3c3e7047511ae465823a88cf138c11d446385322b5a22ec2991fed116e14c889e889f0a643c5444b8532243a05bc299016d110e14c889687ab0a641ea4439853231e221bc2991085073e0e7823a88570a646a6442985323e3220ec29918550efe1df823a882b342411d438585320e120bcc17904750eae1d5823a88270a643eb441185322a6a206c2990819103e14c8f0e85a70b4c11d42d585aa08ea162c2c504750a3e147823a851b0a3411d423d853208f2165c69b0475039e14c80e6852f0a6414b42a98d3a08ea114c2990451061e0c3823a8343139c23085c70a2a01dc76e880710163de441181a116c50a8e20188df237a03c43be82b71f2d000600082a3053a0a6c64c42a399b60a8c6484279881e09e415a82b71b46369c2938d6a83f31ebc1548c1903f20a7c6ea85271cf109e613c82c1120d0aa615482cb120d103e60c81f9057237bc75985271d7d102e75b8e4305663a32170c44304490ac61588e151bf60acc70342dd85ba0b820c3c2dd030d102616e866882870b740a1426385ba098a163c2dd058d018616e8060880b0b7487543ff85ba27020ecc2dd03b1078e16e81e287d70b7428e43e785ba1c3a1f2c2dd0bfd0f6e16e8f5e843b0b7410e41cf85ba073a1e6c2dd1f010f2e16e8f9c87870b748af43bf85ba44021ddc2dd20d10ece16e8f6c84470b7411143ab85ba30c206bc2dd01ad0e9e16e8fcc87470b747a2439f85ba3dda1cdc2dd1eb90e6616e8ef087170b74779438385ba1882016c2dd00590df614e8d2a86f3100453043778ace155c392800886eb0b742b485bf03da3b9a11ac375069e08d21bacdbf067e36f21b9c63909a90d0e1b98343194d0dce19f835119e10dc619f88a486df0b7432c81ce86db14cc2e74369808e40d21a5c923011623121a3c2890fc10bd610c821509960bd21a0c2dd0432425219ecb45011628fa193c18b01bd0b76492808b11910b5e3ad82dd01160b5a18ecbb5011629a2170c219214d0b7651283f714450b5e1fe8ae885970a746b185271afd0aa615a82a91ba6149c738408f828204d404790d085630ac415782bd1c110ac66fb82b71bfd0aae07f82fc854b3a9c1c282aa81ff041407f428985ae0d2c19e8dc284eb16144be90e318c6343a128c56f0dbe057c3ce423f8ce2400a012c24302a208b200bc025002e0384265401d9a7e0bf417b865307a244fc00e91ac846f) (ReplayFast.packedGroup 6 0x437c7b58c9d17962ec40cd8078842713ac10940798196172c5238b6308c201e2149c8d11dc6075a148c215043216b2085c40b02160adc1578e5083ff07fc6c442138b96032c1c8840302aa201c21d42058426081211cc58b1f9d06c603681b112be08e4045807f0a750a261a3822b06790a1e2db86b707350996045823f04c909f6512808b04cb031c51842638b220ffa12bc22d067904ae103812b15f109568a784f920b508de11b899c84a708dc4ce808b12d5093e345867f0b5908fe11f8c32848337ac6f684bd1acd08fe2c4834b074d08ee031802c846f08dc4cd808b0ea2259a11bc177133508d65b583ad13f508be13b8412843727dc04589b88427242414f82b51cf10816484829d1afd07fe74682bb1c6506ce73d81b31d1907d604482af06fa34b20f8c243069a0cf20f6c63d00a608f20f1c29918b906862bd81a083b713bc11b41d98262474a084c2170211055e1658292817710b41f4839907da02ec1968382824f086c36a8382821b13ac22840ef80420b62076c503021a076a063c737018e19b414540c78e6e0a2c04580c70b9a19bc0938a2f075e28fa063c08b14ce05bc39b828b011629d40bb84f508c2076406381e3063d031e256808b02ee231c46188c50ada11842e384f5004219643378a2f00fa12442cb80770ffe200407580f101de03b406280cd018e204c4048ee9062e05cc68184c310562d8c23f86cf0d461a943128157137507660458a3f08c205dc27a808b076226ec0ec81e314e207b418b81fd08fe063c075859700e63b520f6c56d08c213d414887ff091d078e01085031e12246a0ecc47908f62a8c18f4113904a203440f881308c2171c66f8113066d05de045896900420764590850f0a523dac264808b14e219b40458a7514da3c240df8d8d1092139c0bb41db8d7e050a0ecc737051505de2298e9882e7073c0c340ab82e605dc2e6858b0a5a02ac640822b1f9e45ca0e3c5a7113502264858d2c80db04440d8808b00d9019e246808900ce07c44fc41c5838a0de451f41c58116101c5a241bf86c2299a0dcccad149106c612784ae834f10b4143419b977213d45d84199811625a20cac5e90f0a17ba0b7c08b14d9058603e8a3c8007140c35f80030285042e0858e9c804f05840b780271a5905be15982b71a5d05866a48d33055e354a085c2bd1c65009e15e8d40800704140b0800301861a1435f8631004d030e01091a71d4d009e28187650d99000e0b0810d05ca0ba4082810b0d7e140c682802104320a3c3718003164a162433682031ed61b3433782a907fe277410180390666009c4e482d7018638bc1338240804f3a8c7448e3f1cc609841b840038dc604340b7802702c20b94174810502161afc0018503032a1eb48a8827d047e07120cac203093e19c411781af190207120bbc6ed20bd000e682803904be140c3388f6b0d9a3c2437d8c2900060a2c61d416f804e0a3c10c865d02de1c5417482e50a0205da001cd9f1d2e392c76180031d8905de17482e50a061afc26d85a50a0631342f4416f8cce0e0a013c10d05ca0ba408286bf043205bc8b181770406140c15481d9189a009c1cb41778a060aa40ec8c8a82df05bc37181610d7e140c7b584fd125e471418a416f8d7e458c27e82a90a0619cc35b85a50bd2162c1db4161817e1afc28181610d9a10e40d141618c6e1b8c14a87651409051e6d282b71b11050e27084df0aa64242095c0a71449042605a806b0059041e02f86031fd1040e06b83f081d32d9c0538a4281b718c425340c3a29a05bc19d819b14fe0d3476b8288810b089c0c987110186021424c40c3801a064c3888ae7003219bc2c880d90042081c06080c305920182061c193001a2b9c06081bb027207fc061856902a210b47c340d98c8205a40dd40c3832606e4573800d069604e412a83aa818304ec09c408587c20cac36a871103260bac0dc8ae70b2200641a590611e0e459403280470a660f1c377802d0182095c36a800d06960212060c5bd068a12cc1c140a99c762cc48c340a598e20cfc63d4085810a0e0a04ac3cd075e0ed44fd4003824600ec31784bd041a11dc3d8808b1e2a000a030c0a900c101c61e68021040e08d2030c0a51449016611a83cc803f3284636835b1a15003600f801901360032025c2fd07120bea006c05900e6012c006834b079a008436586c500e2441c1e1866d0182051c3dd859b02ca2bfc1a78e4c80b3007c18982cb009600341e680190d9603a404d805904e60182038c01f0d8a008403886d90dae0252038c6cb009600341a58021039e193c32e807081830f9c3ac409b85520d2c36a823b1e85007e365801e811f0e641f9401f803e012c109800d05aa008404782270792026c0b080c10186081410381af0222059c06c8d751c4e212c139841881b309bc18587cd0f923c2c790820d1d06212c6d040c3801a012c35583cc81830f34719833f1d0d026e006804b1b960f3204ac74300110186362834b004202543378061001102561a5802101b20f0c142408f86960084047800907ce19640e786db0e62089a047c2a905960d2c7ac839f04a6089a038ce2101b1007e00f80a70696008415481e30b61016671983511d3d007e16a834b00e2007c06d81011279007e038818f0136007c67185df001a0b541a580210182089c2e781cb034e28e45cc81070186)) (q (ReplayFast.packedGroup 6 0x10e1bd824c80630034088825f1d1e00c472288810cde199c3388169204e3adc759862f0086039c6a9848b027e04c46db805d010e0b843b587f508d2148c0b5c00d067625e484783fa827f003470a40e7801a00c409f40d180a2039a057c13d1d6d00c6006827b1aa602bc1568d971d1e097c088867104ee3ca47348eb302d23adc0a2848b05da00c475e80d10ed105a6006813c8267003422a8e8e815f0034747813308aa02ba0abc00d012104f6287801a826700347478455001a19c48d98eb304ee39a48d78d531d1e097c08881f71d7a1b2475b801b089e122c294844313e21d8c09e40af801a04cc747825f02220c4406987cd067a1db4338827b04ee46cc6a98e691d66017c01b80af0fdd04ce00685ad110202e47228e8f04be04443338671204e3acc317804308ee0afc2068d53026636dc02e800d1bde010c31781110036143c29488991d6e057424582e08267003444085ad02661e620a9c1311c2904fe0488880827300340a98ebe822f003408b90f2811b003431c8411011a129c1834117801a07fc15782b51ae90236006804d082218e408b8001027e04e43b2808d0d02118c8d3850f06d904fe00686390822045c000804d0272023420e868108c6469c073836d0a6644ec87e4001801a147c00082190d0a0e0a09cc639094d04ae09f80a881f32724124807081d3003444a40dd801a07c206cc00d0c7e095a061c00d009a07c2060cbcf01ba266a054c00d05610296006801a812f00344404019855a00360b880191866003204ac045016a08ea047c9fb1166284a042c2e5028900565158b6a801b19bc006801480e30cc4530405987460c94116404180a20e12010c6d50511007e020834b0042016414c8117003e18ec1c18685060e08247eb8546803f016414c8041004201c4183801f1fca22a48d3401f9266116c00f407181b60162037d1cb02f5016602080210b5a2204030804d00a20162030c0b901cd016602080210aa2007c40d80c30a1e1fcc331812705110106337842a80470a9486a8880803f00840f8401d87c60e0a00ac021012a0a12006c00d003a008c020400d803a19bc00c801f1c760054631912707ba0164114800d1c7606345988591015203040dd4059803a006400f80230042081c0544023803a006400f8061224e08a400685910cde38ec598805901b200840da8023219211ca030c01f0032460418d822680b3007c00e801903a207ec054402b85a22aba00fc01f0cde00ac030401f803e00740e8804184520212015c0e90799007e11384b9003a19bc0108591003e06d432084450cb200641a58229001a1b8c09c804d150e09740158595031a06f410384330cc6023a015c00d003a19bc32086e3027212e42c8834b0dd21bbc0b5802b0c2a02d417f401f844e006400e866f02d2007c02c81ad079a1cbc22286590696008412980711fc610cc5cc821d0dfa0c6404b804518ae113412a812b1c420c043658472803f006400e866f02d20f340d581af008e44a40528040803b00740c28227045216441a580210cb20f2c331866d0b620b441cc905706960e0c0ab82dd00421eec1cc800d027203141de88bb050203e42cd861503cd0076336822707ba0614114800d027246cc00c8233003a3c8c1538eca803b0064114822707ba0614006813907be19b42c8865907ae405c119866f079a00840c7825d18ae01bc7d48a87036e0d9435f801d027e007c16882810779063e1e68021050a16c42cd816502be37746e882611b910616113866f0b220f3400c802112fa06141eb9017050a16c4336818f1e1a0b3c29e859b02ca057c6ee8d1f04d237420c7c2330cde006486c912a830b16443378185003225f401082cf0a7a173a0c2c01906960f2c01082d10b62196411482270cde0f3413a859b02be18dc33683990f76415c1c18157077a27945e140e9875e0e745b5403981d200e207cc3cd07ea057c230818516c503a6210808b014e03a45e8842706dd03de0538a60800f03dc00380f882a73a4c15c8d9a81af0d8c80a408f81ae023a015c6e308662bec0e5815307e600ac2d3846e81b316440c780d882fb07a40e1817c83d30e0450a4171804207a4004416b82e205aa0f4ccc3044d0776539808b1791066e0458305145d056604585b1018e29ea087cb4514c208fc1ae819b1ed62f2c37d8c3b02be056418f81dd07fa2e2c11b899b03d237cc0bd872d02fe107c18b810f127d08de5a2823f06ba14a411b41dd847e0d740cd8f6b1796056418f8a61168a057c61d86fb00423aec6f8817b03ba07a62758bb88337341411f835d032e2d1418f819b17961bec61d8237047e0d745308f99103e3bec77484e504a20c5c0e08529133607a421e9077082e1a8487c818b16d509462c58f99103e204c2728021083e2e2c1fe83a119fa2dac2ed901f08f21a842688bb8833708fc1ae85cd03363dec11f835d168a0e845b58251053b341418f42518a3615fc0cd85db08f21c6418b83d3133629840e084e5032e312a0cdc23716890566682850314c2066c0e083170a0a266c8b6815883372ee45a28a61033608de1dc89fa833714a4128823682b3022c4fd8b4502b200847b58bcb02f615c414e8b8b07fa43146f68c3b0cda066a14ec08b13f60aec5a2815905390aee0458f6b17962d1420b85a1062e10bc844429d81162ee401080030a06) (ReplayFast.packedGroup 6 0x8120b5c00d0481055e006824e82a7003456340bb801a02ea013c00d004d05460068172829b00340e34103801a040a0a5c00d03f1042e006810a8293003413c4017801a005a0a3c00d05e9051600682a4828300340c3413f801a0752005c00d001504f6006820e826f00342354133801a119a08ec00d10e104660068c2c822b00341834107801a0e2a07ec00d1af103d60068d9281cf00346a740e3801a39e205ec00d1d1502ce0068e408163003469740af801a37aa056c00d1a39027e0068dec812b00341f74091801a396a042c00d1c59020e0068e8c810300346ca406b801a3442033c00d1aa101960068d3480c700346c2405f801a350202ec00d07e1016e0068e7a80a3003469e4047801a011c0e98d94808f0b040a340419d3a0ad46d2403f801a363c15c8e848077162c0db4037801a0e2414440358e560522019c1991335008e00681368037469c04b400f976626545db8aa5174e24c44f940078266001c007899a800f003400d80070d923af200dc00d1d1e3adc0918d97023a36dc0928e2b1aa5001e7dc800d0046354c747801b023e365c08c8db7016a001c027800f01c1006e0068e8f0036003c3a6800d0046354c747801b000e04cc13b81f71cd1008e003827b001a00cc03180230b760ab2019c00d0046001c007803304b239a2019c00d1b6e39f433d801b000e191c8d780bc8047003401980231cd100ce003800f04b1008e006800700460b146cb8e8f0036191c0198db7022a244a019c00d004600cc12d87c91d1e006c1748f371d5900ce0068e8f0c8e006c44486e51d5a0ba46db4023a35e001a00dc00d000e008c0278e8f0036097c350800f19ee33e413982671aa639a401881910b56311c17e858f0326126c1c68568804700347478007042a003c15680231aa6099c7348f0d235e06442d5864f05c6064c07a81868037003400d8d53004700341398e8e8037097c003800f00c6012405084a504be006c003800f009231ac03180a10b1e092a00dc007003600346cb800f04be012403180a11d1e0ab41728e69094200cc759401b801e097c003804900c603f2003c00d1c8a001c00d8023006a354c031888104be16ea01ac00d04de3a3a011c00d0036001c7228e8f0b5a220401a8e690c8e0ba475680231aa610dc46c8eb3041a1ea412d88888047003401a8e69027e006c011800d0852220201ac00d000e0b942d64023801a2204747801b1c8a3fa43ba805a80370034722801b04da3a3a00dc00d000e006c6a980411c8a003c01b8def007e010c01d877b006a089475f862f1d664434298852f004500ee006800705ca39a472287a904b61f9c3474037801a00dc3d485ad001a006c6a98047000e010403182e5068239a40a581511d4a0dfc05687b700763c744374037801a006c6a980070082096c02182e51cd20cf40068047000e00dc1b38ea501623a3a021c00d0b5900de00680630696009401b403b801a3914110822500760f546cb4041801a018c72283fb069e0d2c6f7804702a200de1a0809505bd00d60068e45041a087c7598979069e128401b401b801a3a3c00680070b5a195c00688811c8a09bc75b8125006a041c243848b1d6618d4028808708e9001e0068e451b6e025c74785ad0086354c01a826f00823adc26780070b261f343e48f0b106a23bc88c4007801a3a3c6db80b900ce003475b84cf0232017400d80811cd21da43b78779106a1f4400385fd061e108c1718eac808300346db8e8f0086354c08c8e4504de00d402e80970b5a02e4007805f033e02043b587ab00b60104759862f044a0d3c032405f801a36dc74780431aa6046472280970b5a02e4007895f00be019e006800f034a01962408dee80bf0034747826f0bf6016e00680668087003474780971c8a3ee4021805b00ca39a41308f030f6e1eac02f8067841a0d5c759405f801a01142d680b9001e038a021c00d1f72025c02285ad017236dc7478291005a00342dd85c904be39a4227845522ad00f6022809f0ce23f6201bc5351bdd00c620982c4803709a402f8470801f0034747800d007a354c0338eb302d201ac01b84570036085c0188111008636dc0a2805d0d9a0bc41738ead1cfa16b422682110166104c18683ab0f9a052c0074043801a05a401e801b02a6010a035c00d027a003400d806b00b600f46a980671d6600dc0888eb709163a3c0a2844b04e6020c3b787d10615019e0b4808500a218d40334085807a006c0b4804280cf021c3b34043801a0214156403d801a00f40a08e14807b0034021801b042e044475b864f220e16ac759837b02ae365c44082ad097a00f40248637235e3c3417182e5051e0e0c0bc833b064636dc367814b029a3a92021c00d00360b9c04882ac80370034734801b1aa6010c8838eb2808700340b48e690036354c0188e8f006602446cb4033801a3adc25e826708aa2bca00dc26b001a00c408880330036121c0218eb302d2021c7844043801a122c0574033801a017c01b803500663acc7228def12fa103c1b18ea51d1e0dfc3f7401b801a044402f80830ede1f443b8881d006205a475b801b0bc213ec02182cd0c6e3acc25e8d9709120c2c7474043801a044400d852902d2021c02f80830ed61eac3b4825b006239143168ebf0c66010c132866d15e1010e0068e4502d6452403385f30085021e0068f6b0035))) (q (q (ReplayFast.packedGroup 6 0x1c7c1ae403f828e0e0c36781270df600fc19d837f048e2c7a040c0330d96018a02fc05f00d60c0c06480cd14ad019e02f82b900d501960328091023e03f2031c0670102020c09080628103049408f808080cf017c033812300d50216050805f04e20212050c27304da02c204ac10b0566122c059406f977229842328aaf00de04441c8821302aa0dac045803303c2025410381df09ee422c2b5883901f63bec4fd8fe10b1e26045b5409586d614540e1808b0006142418f88df021a1a4439483f917ad01be001831e80bb051409f404994c627f45fb818102b61184718403794c22ee401b89fa801700cc03781be8007281400180490141000e28186c50286041400180ab001607bc02e811503b202842d2809509b5028628186c5028602ac082800b03de065202ec5030d8a050c08280ab001607bc0ca85030d8a050c00582ef000602ac0f78f6b1a0a16942d385a909b615942b180a101ae017454b40a18d8a140c2d284db0156050c00581ef020a02568208202811302240bc80b105360142005c00b0a061b1405580ad0bca16942368acf0405002e00580ad00921b1428185a509b6159405585e50375002e28180ad0b4a1adc36284fd0c62002c339800d0a061b140a180ab03b2169426d85630bca000c1e781148017140c3628143020a140c36281430156076405680490b52169c0198003012a045405080f90015028604a811500160c8406940498d8a140c2d284db090602ac27e81431ed604d402480a1035e400a050c27b015e0372024c5030d8a050c71580ab026a169426d848309fa02840248003022902be337827b1df20612056c5030bd2154c0768fc9032902ae2f885ef0aa6247a01bc4f5006d027e1ae831d0ea62ee204dc58321f60372049c66f09260272046c5730b863d5201dc0471eea169c11840298806305a007c047155e011c0078fb10a5200cc7778a61047e06fc0e0829d04262edc0ed8b61048a1c6436080ab032d003e6828a61008e06fc007802904062abc18f858b006604b411f803b03ba2fb40ed8b29072240fc5b2403b806602345dc402994c208fc0df8529178e0a745dc852913ca056c4fd400f9a0a08fc0df800f0a522f1c18f80711771003e0238aaf1a0a0c7c0198a61025a08fc0df800f179202345db400f837e11ec5308033038204b402381db1262003c594843107220234039818302aa00ec10d400f8066341411f81bf001e2d847c1871900510236065840308c2201c66f407199d6143c0a785550bde1a842d74047811a011c6828071047e06fc5e98bb9063e15e42e9847b01262f2c48c814f0d423c045b587050136303c4fd409b8a2a06247dd838e8127043c1a581e4811b2984038c08b0372022c0df804700e20e944dd40719a0a0c7c53681fd08fe14a477780eb12d229d42cb80730226157a023c0710116011c38e86ae80e303dc5e7406f80fa0272034c4290151011e21f90bf011629e201bc15b00f10086041805f091602f200fc01f089e045200fc2990672007c14c833901b1007e0468184802700dc1c48020802304c4074400d8cb2198c33680110696004c04b811502a61a140b183db0706007c2ec858900063f9c7b58725001a05ec0bf81a920d9007e05280110026045419e801f008e10041fb86e314a1011e0088013022a007c0a9866d067a295c52a8a5d09e6045c3718070803f0cf4045840707fa1b8c5c540138cb219b43378011067a0d2c06280130116007c052840707fa2f3c0df8bb91716029c27986e3155e15cc09b81c102da1b2c0e785d117961ba41aa83591ca5007e045866d037e2ee433691b30b12007c023806901160cf45e5815f08c202bc1a48dc880d31cb40378ec6808f3dac2e689330d96143c13f8132802719bc619801301e630cc13e401394c200b4009816e805b19b40df401380222984009866d236619bc619802d119e0b44019807d02c20c143658d4501de3632016cc330222039c61982d080270cf400f81928023004c00880470cde04dc3718190802716240098f0d0b121764008834b0cda01a4049817b0e5a05fc029806f01c200b400c818d0006026c2b4864d039101a63378011008e01a409b809b808e0d2c147866307b501a633685890022011c19e834b026e0a3c371828d058a198c32c838301f2147c04d850f006604f403482e903e6066a04dc7a5001600ca008c09b1e1a004204dc09b0b12004e2e68f750cde14fa008c1990136011c169866f18e600440098053013e23a48e58033001614ac09e409f833219bc63980530026026c02386430cda1624169834b07ce30cc19e819b1f66168c03480330a1e02b4073815d013e05ac10580ae81cf05dc08d40ad80ce039c056806b02ba12f40b740698bb20444005813d0a0601a20cdcb21006606c4056805f033605720ccc66f008e0cf4619809b029a2ee407c83c90bc2068c169871d12fa31cc336805305b606643aa8bcb123221f40af8f211ad237744258dd6833330cc530814d818e046a04dc047186619bc05282d10b6203e45e7866d18660ef4639805312fa068c19e87bb02da166c2c1853f1e46026c0a64047803e011a0c9c4010149011e0e280a48083011c0208006832303e4052418f881a08aa010c08d01b100360068020830f00341484185801a0a22044c00d011105e600681f482e700340d94171801a) (ReplayFast.packedGroup 6 0x140088a77047e000c817835d063e29b40df8eef03b629d40388032801300245304005800a00cc009800a800b2984002811b002a04440638206802b002c0fe80008027080400040058002002c0fe831714c20d2c0018cc3063e29b40028a5080231784000400b9376001c52483a514c100260638000800f00045308cad0299001620d8529006603c40728d010f46206419b81bf1eea14242d38f41006a1c5c0e783928003000466181df000a1abc00380a7000232b40198005014a0d7435788e503be15d4045835317162abc212818b0c3203042788223063d001e0008cc3000200240ce80050d5e022c1ae80a511ca077c1a980070aea0c5c18f8b8b0316109430c84e9013d00266568000800f1aec7de85070d9a18c4143400580020d2c2234001877a002433782850cda06fc00680a50b620b44232800111ca077c2798573011a20f440180051786001c0198fc9159e11e424185a50962123c1f280d4800f077c004866d037e16c4053802b011a20f440182d102fa15cc279866f050a01f404984950a8203548bb8038800b06fc2b984f308f61ab4247807f01aa04a41af400185a216c41de80090cda06fc32c866f0cc6001c00686e3082a000400a8215000a0e6435981eb06ca00ac20b818b01be2f3a003c009001a02940088219000e1a140058320800f001c008c009002219bc0218413003100460048013002219bc20787ed03da3c8c0a5859a8027000400440118022002400686f3014a19b433784131e4e05940b840118012003437884a7000f0024006800700220a540024011842a002400680a50cde1964163803100221bac1908140802300243378031058e0034009805500a6015c00840138c6e002433782850cda06fc10a800d047a0a3c1ed8263011e01fc00981550eb2166c1de8aff09e6077a009c637001219bc1428215001a08f41478263011e1964163803102820a0c19283a90029004679181490b35001610a86370009002e31880058cb2002a000c00d022a001400880010086004c1548a8704c6005c0ef8033007a1b2c337866d037e01b427c8166802f04540008005001a010c00982a9002216241ff4013a34e0452008c497002d002e1d183db003900160088001022a010c00286310d8a004c6568cc3006a007c0df834b080a0e0c20b864f163a0bec2d381310bde002a00fc0430d8a000408a86710776027410b917911ca04bc0114013822a00141ae80c505160024001852905863ec45e38013037e006e338809d14c20f041af401386ba15bc14580490e060c7c4fd81a11771001601680110002045402184870c6219bc362809d0026001410b9179004604c44728fe719860b44491400580861b1432c866f0c620034002800107460f0c1ed826307060f8c28f80590036097404d913e80370bec17c81010881004e0068045025e11248bc82630145004636580428017002404f86af033a0d4c0ef8327062d000602186110c36185c0e781150002004400940018002055c17e843500350006009800b02ae184408a80430596112c000825d003d000649c866f0c2e000400986090a520b0c7d886f701b9007e00882fa8003186c30b80430c220454000844f039d0006308861b0c2e055c0218115009a004c00082ab086a073c00dc00b003e010a000c01b0012186c02186170c22073c2ec8157022a013430d801301fe0bec00580430d02185c30886090002112c05b801f04ba040c28785cd066a11f410080988037010c0ab8115009a186c00980ff05f6002c30882cb089619bc12e4013808604548d382ca8017002c0ab81151c560bec17e804300260b2a005c6170c22182430d8409008632a400d800b05961b2c0048f6b03c5006e0ab8115003608b401282430096013430d80b501fe3b1a00dcca9013a02140ab86110c12045407c80bb085a073417c82fd01860422005c09d010a010c00686170c22186c0d38321039d001e04b8043000e009c05c80210939001e0218097017203440038043012e02e401f400780e6001c00583210086025c05c80410de61bd4376801b081a154402781bf0036061c004850d0d861f7c831404f812e122c095810a808301cc003800b0082010c04b80b90cda3be40c74041837e122c0858069012d00fe2068242804304ec054400b82320adc08c82af1c9d001e005800700420824043800b000e008402085468043001c00586c50042013c117885508ba0bea010c0a500a2143c003863100b606fc25380210112047401f848b053602ca02dc00b014a014428780071ed6113c89d87630cda078c06e4051a34e002a020c5090149001e00591a702d21b340208043000e0b9c011867101390106003800b0ce2104a003c169000e002c0df8041009e3ca401082a100c200fc0284041837e002c8d98027000e0254010403f81c6122c02d400b814a00fc287800a807f017c0df8063007e001c03380410042122c15c80f480bf00fc00c800b00be1e92031c063007e025c338840e80c700fc794809680bf002c28580a4807f1b2c06d81150c7a002c14c80a51ed614a4166803f037e19b433886f703da052c5e3403f82e6008401f848b00d60a7c028403f81ea0a7c071400b806604f40408019017e025c003805f00c602948d886370a12110c17281bf0016019403e80750cde1974041813918ce0a5c1e4803e8107)) (q (ReplayFast.packedGroup 4 0xc18f800d00162f2c5dc800f0065002e2c485cd16561bcc7ba81750a6e14b47a5805c80130c5c003871d00021784002808b0eaa21143e78bb900060c7c004803300522ca415183090cda0f12004c005011600045dc8003063e001c2948fb113f62f2c0ad89e50059001e003811b000a022c1a5835d00222f3c001831f1772002c287852913f63dac5e5815b05860c5c49383b913ca2e2c19e81bf00123f6c06280cf0b52199432d86e302a20ca4083400b8066002c002808b00222f3c0038bb90196000c18f835d02360c5c0e0840307222ca41098791100e05540398bcb03ae465428a856f13f6117c48c858b0a1208e42548b6b08f2278a005c005011600445e7803306ba002c2e68bcb002606fc81781fd0035004e002808b00222f3c5dc8003063e003e27580cb00ee00dc2558078801700140458011179e2ee4001831f006613ac1ae8f7b1eea27ec0df857d00f63ebc3ff88131a060cdc1d683c10d4203ac5b588310139001e00380008013001418b808b13f607047d88bcb0e3e0a4a003c007006608fc1ae8005011632b42948234800f002400380050116330c0378b8a80130014045800e800f0014045800700762daa003c047005e0014045837b047e08d41ae4005800a001c18b80090236011c8178000800f29840ac80071492) (ReplayFast.packedGroup 0 0x1c01680050116001c00080091642))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29870 : (runProg 6 (evenMask 217) (s29870,get4 s29870 0) p29870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  intro h16 h28 h62 h64 h78 h87 h88 h92 h96 h102 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z821,Z5024,Z821,Z821⟩,⟨Z1530,(R (R Z5852 u62 62) u126 126),Z1530,Z1530⟩,⟨(R u49 Z2497 49),(R Z7311 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z162,Z3976,Z162,Z162⟩,⟨Z1062,(R Z5198 u96 96),Z1062,Z1062⟩,⟨(R u107 Z1827 107),(R Z6260 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2712 113),Z7603,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4476 u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1213,Z5385,Z1213,Z1213⟩,⟨Z2082,Z6616,Z2082,Z2082⟩,(R Z2998 u126 126)⟩,⟨⟨(R Z511 u78 78),(R Z4830 u102 102),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u28 Z1364 28),(R (R Z5707 u62 62) u126 126),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u107 Z2270 107),Z6967,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,(R Z5076 u78 78),Z905,Z905⟩,⟨Z1579,Z5978,Z1579,Z1579⟩,⟨(R u113 Z2521 113),Z7405,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z190,(R Z4090 u102 102),Z190,Z190⟩,⟨Z1099,(R (R Z5266 u62 62) u126 126),Z1099,Z1099⟩,⟨(R u116 Z1879 116),Z6328,(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨Z2787,(R Z7683 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z366,(R Z4572 u96 96),Z366,Z366⟩,⟨Z1281,(R (R Z5441 u62 62) u126 126),Z1281,Z1281⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6758,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u116 Z3080 116)⟩,⟨⟨Z567,(R Z4880 u102 102),Z567,Z567⟩,⟨(R u28 Z1417 28),(R (R Z5745 u62 62) u126 126),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 Z2313 109),Z7016,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,(R Z5127 u78 78),Z934,Z934⟩,⟨(R Z1621 u96 96),Z6068,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2557 113),Z7454,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4166 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1115,(R (R Z5296 u62 62) u126 126),Z1115,Z1115⟩,⟨Z1962,Z6414,Z1962,Z1962⟩,⟨(R u87 Z2828 87),Z7797,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z397,(R (R Z4685 u62 62) u126 126),Z397,Z397⟩,⟨(R u28 Z1310 28),(R Z5611 u96 96),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u43 Z2212 43),(R Z6820 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3255⟩,⟨⟨(R u45 Z622 45),(R (R Z4935 u62 62) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u28 Z1433 28),(R Z5771 u96 96),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u45 Z2330 45),(R Z7190 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z990,(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),Z990,Z990⟩,⟨Z1742,Z6182,Z1742,Z1742⟩,⟨(R u116 Z2663 116),Z7513,(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4248 u62 62) u126 126),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1147 u88 88),Z5358,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2047,(R Z6466 u88 88),Z2047,Z2047⟩,(R Z2968 u62 62)⟩,⟨⟨Z480,(R Z4752 u78 78),Z480,Z480⟩,⟨Z1340,(R (R Z5664 u96 96) u102 102),Z1340,Z1340⟩,⟨(R u107 Z2237 107),Z6892,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3324⟩,⟨⟨Z724,(R (R Z4989 u62 62) u126 126),Z724,Z724⟩,⟨Z1499,(R (R Z5805 u62 62) u126 126),Z1499,Z1499⟩,⟨Z2435,Z7239,Z2435,Z2435⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z828 u96 96),(R (R (R Z5034 u62 62) u102 102) u126 126),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1540,Z5861,Z1540,Z1540⟩,⟨(R u113 Z2507 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z167,Z3997,Z167,Z167⟩,⟨Z1067,(R (R Z5245 u62 62) u126 126),Z1067,Z1067⟩,⟨Z1841,(R Z6284 u16 16),Z1841,Z1841⟩,⟨(R u113 Z2719 113),(R Z7652 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4494,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5396 u102 102),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u120 Z2092 120),Z6648,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u43 Z522 43),Z4848,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1397,(R Z5714 u96 96),Z1397,Z1397⟩,⟨(R u107 Z2274 107),(R Z6976 u88 88),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,(R (R Z5080 u78 78) u102 102),Z920,Z920⟩,⟨Z1588,Z6006,Z1588,Z1588⟩,⟨(R u49 Z2529 49),Z7419,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z4104,Z194,Z194⟩,⟨Z1103,(R Z5271 u96 96),Z1103,Z1103⟩,⟨Z1885,Z6344,Z1885,Z1885⟩,⟨(R (R Z2810 u23 23) u56 56),Z7769,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4592 u102 102),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1287,(R (R Z5479 u62 62) u126 126),Z1287,Z1287⟩,⟨Z2176,(R Z6773 u16 16),Z2176,Z2176⟩,(R u45 Z3121 45)⟩,⟨⟨Z592,(R (R Z4892 u62 62) u126 126),Z592,Z592⟩,⟨(R u28 Z1421 28),(R Z5754 u96 96),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u109 Z2317 109),(R Z7059 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3771,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z958 u23 23),(R (R (R Z5136 u62 62) u78 78) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u28 Z1630 28),Z6076,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7459,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z261,(R (R (R Z4184 u62 62) u78 78) u126 126),Z261,Z261⟩,⟨Z1129,(R (R Z5310 u62 62) u126 126),Z1129,Z1129⟩,⟨Z1967,Z6422,Z1967,Z1967⟩,(R u120 (R u116 Z2872 116) 120)⟩,⟨⟨(R Z404 u88 88),(R (R Z4702 u62 62) u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u28 Z1318 28),(R (R (R Z5630 u62 62) u102 102) u126 126),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u43 Z2223 43),(R Z6825 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u109 Z659 109),(R Z4944 u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1466,(R Z5776 u96 96),Z1466,Z1466⟩,⟨(R u45 Z2336 45),Z7195,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3845,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z995,(R (R Z5167 u78 78) u102 102),Z995,Z995⟩,⟨Z1755,Z6206,Z1755,Z1755⟩,⟨(R u116 Z2668 116),Z7535,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4294,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1188 87),(R Z5363 u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2051,(R Z6484 u88 88),Z2051,Z2051⟩,Z2975⟩,⟨⟨Z488,(R (R (R Z4766 u62 62) u78 78) u126 126),Z488,Z488⟩,⟨Z1350,(R Z5669 u96 96),Z1350,Z1350⟩,⟨(R u107 Z2241 107),Z6910,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3351⟩,⟨⟨(R Z749 u16 16),(R (R Z5000 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1513,(R Z5820 u102 102),Z1513,Z1513⟩,⟨(R Z2482 u128 128),Z7257,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3679,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5054 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R Z5868 u62 62) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2511 113),(R Z7363 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z178,(R (R Z4044 u62 62) u126 126),Z178,Z178⟩,⟨Z1076,Z5257,Z1076,Z1076⟩,⟨Z1859,(R Z6302 u88 88),Z1859,Z1859⟩,⟨Z2734,(R Z7657 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z353,Z4512,Z353,Z353⟩,⟨(R Z1227 u56 56),Z5403,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2097 u102 102),Z6722,(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 Z547 107),Z4858,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1408 u92 92),Z5724,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2278 107),Z7001,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R Z5087 u78 78),Z924,Z924⟩,⟨Z1611,Z6036,Z1611,Z1611⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7427 u88 88),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4126 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1107,(R Z5276 u96 96),Z1107,Z1107⟩,⟨(R u109 Z1931 109),Z6368,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2816 120),Z7776,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z381,(R Z4624 u102 102),Z381,Z381⟩,⟨Z1301,(R (R Z5501 u62 62) u126 126),Z1301,Z1301⟩,⟨Z2198,Z6787,Z2198,Z2198⟩,(R u109 Z3150 109)⟩,⟨⟨Z604,(R (R Z4903 u62 62) u126 126),Z604,Z604⟩,⟨(R u28 Z1425 28),(R (R (R Z5759 u62 62) u96 96) u126 126),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u109 Z2322 109),Z7137,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z968 87),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u64 (R u28 Z1638 28) 64),Z6112,(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,⟨(R u113 Z2613 113),Z7475,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z268,(R Z4216 u96 96),Z268,Z268⟩,⟨Z1139,(R (R Z5325 u62 62) u126 126),Z1139,Z1139⟩,⟨Z2017,Z6436,Z2017,Z2017⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z440 65),(R (R Z4723 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1322 28),(R (R Z5645 u62 62) u126 126),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u107 Z2227 107),Z6850,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z665 u78 78),(R (R Z4950 u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1477,(R Z5782 u96 96),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7208,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1003 28),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1779 u102 102),(R Z6236 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 (R u116 Z2673 116) 120),(R Z7571 u88 88),(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩⟩,⟨⟨Z309,Z4346,Z309,Z309⟩,⟨(R u87 Z1192 87),(R Z5373 u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2058,Z6526,Z2058,Z2058⟩,Z2987⟩,⟨⟨Z500,Z4783,Z500,Z500⟩,⟨(R Z1354 u92 92),Z5679,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2246 43),(R Z6934 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3359⟩,⟨⟨Z772,(R Z5012 u96 96),Z772,Z772⟩,⟨Z1517,(R (R (R Z5830 u62 62) u102 102) u126 126),Z1517,Z1517⟩,⟨(R Z2486 u128 128),Z7263,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5068 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1573,Z5960,Z1573,Z1573⟩,⟨(R u113 Z2516 113),(R Z7377 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z184,Z4076,Z184,Z184⟩,⟨Z1095,Z5261,Z1095,Z1095⟩,⟨Z1870,Z6314,Z1870,Z1870⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7667 u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z359,(R (R Z4548 u62 62) u126 126),Z359,Z359⟩,⟨Z1275,(R (R Z5415 u62 62) u126 126),Z1275,Z1275⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6742,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z556 107),(R Z4865 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1412,Z5735,Z1412,Z1412⟩,⟨(R u45 Z2308 45),Z7006,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,(R (R (R Z5100 u62 62) u78 78) u126 126),Z930,Z930⟩,⟨(R u87 Z1615 87),Z6050,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2553 113),Z7436,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4144 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,(R Z5289 u102 102),Z1111,Z1111⟩,⟨Z1947,Z6396,Z1947,Z1947⟩,⟨(R u120 (R u87 Z2820 87) 120),Z7784,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z388,(R (R (R Z4644 u62 62) u102 102) u126 126),Z388,Z388⟩,⟨Z1306,Z5595,Z1306,Z1306⟩,⟨Z2203,Z6800,Z2203,Z2203⟩,(R u64 Z3213 64)⟩,⟨⟨(R Z614 u92 92),(R Z4915 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u28 Z1429 28),(R (R (R (R Z5766 u62 62) u96 96) u102 102) u126 126),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u109 Z2326 109),Z7142,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3501⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨(R u87 Z981 87),(R (R Z5150 u78 78) u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6156,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 (R u116 Z2659 116) 120),Z7492,(R u120 (R u116 Z2659 116) 120),(R u120 (R u116 Z2659 116) 120)⟩⟩,⟨⟨Z273,Z4236,Z273,Z273⟩,⟨(R Z1143 u88 88),Z5346,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,(R Z6452 u88 88),Z2041,Z2041⟩,(R u113 Z2937 113)⟩,⟨⟨Z471,(R Z4741 u96 96),Z471,Z471⟩,⟨Z1326,(R Z5653 u96 96),Z1326,Z1326⟩,⟨(R u107 Z2233 107),Z6863,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3319⟩,⟨⟨(R Z694 u16 16),Z4979,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1494,(R Z5793 u102 102),Z1494,Z1494⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7227 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3559⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨(R u116 Z1025 116),(R (R (R Z5190 u62 62) u78 78) u126 126),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1784,(R (R Z6248 u16 16) u88 88),Z1784,Z1784⟩,⟨(R u49 Z2688 49),Z7598,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z325 u23 23),Z4460,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5377 u96 96),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2067,Z6588,Z2067,Z2067⟩,(R Z2994 u126 126)⟩,⟨⟨(R Z507 u78 78),Z4798,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1359 u92 92),Z5692,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2250 43),Z6950,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3382⟩,⟨⟨Z776,(R Z5018 u96 96),Z776,Z776⟩,⟨Z1521,(R (R Z5841 u62 62) u126 126),Z1521,Z1521⟩,⟨(R u49 Z2493 49),(R Z7296 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z5026,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1531,(R (R Z5855 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u49 Z2499 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z164,(R Z3980 u78 78),Z164,Z164⟩,⟨(R Z1063 u23 23),(R (R Z5206 u62 62) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1828 107),(R Z6264 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2713 113),Z7612,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z335,Z4480,Z335,Z335⟩,⟨Z1215,(R (R Z5388 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u120 Z2083 120),Z6624,(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u43 Z3005 43)⟩,⟨⟨Z512,(R (R Z4836 u62 62) u126 126),Z512,Z512⟩,⟨(R u28 Z1365 28),(R (R Z5709 u96 96) u102 102),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2271 107),Z6969,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z906,(R Z5077 u78 78),Z906,Z906⟩,⟨Z1582,(R Z5984 u88 88),Z1582,Z1582⟩,⟨Z2522,(R Z7411 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z191,(R Z4092 u102 102),Z191,Z191⟩,⟨Z1100,Z5267,Z1100,Z1100⟩,⟨(R u116 Z1880 116),Z6336,(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨Z2801,Z7697,Z2801,Z2801⟩⟩,⟨⟨Z369,(R (R (R Z4582 u62 62) u96 96) u126 126),Z369,Z369⟩,⟨Z1283,(R (R Z5452 u62 62) u126 126),Z1283,Z1283⟩,⟨Z2155,(R Z6764 u16 16),Z2155,Z2155⟩,(R u116 Z3092 116)⟩,⟨⟨(R u28 Z573 28),(R (R (R Z4881 u62 62) u102 102) u126 126),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u28 Z1418 28),(R (R Z5750 u62 62) u126 126),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2314 109),Z7018,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,(R (R Z5128 u78 78) u96 96),Z936,Z936⟩,⟨(R u28 Z1626 28),Z6069,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2558 113),Z7455,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,(R (R (R Z4181 u62 62) u78 78) u126 126),Z244,Z244⟩,⟨Z1126,Z5297,Z1126,Z1126⟩,⟨Z1964,Z6416,Z1964,Z1964⟩,⟨(R u87 Z2833 87),Z7801,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4686 u62 62) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u28 Z1311 28),(R Z5614 u96 96),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u43 Z2214 43),(R Z6821 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u45 Z628 45),Z4939,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u28 Z1434 28),(R (R (R Z5772 u62 62) u96 96) u126 126),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u45 Z2331 45),Z7191,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z991 28),(R (R Z5156 u78 78) u96 96),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1743,Z6184,Z1743,Z1743⟩,⟨(R u120 (R u116 Z2665 116) 120),Z7531,(R u120 (R u116 Z2665 116) 120),(R u120 (R u116 Z2665 116) 120)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4276 u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1185 87),Z5360,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2048,(R Z6468 u88 88),Z2048,Z2048⟩,Z2970⟩,⟨⟨Z483,(R Z4759 u78 78),Z483,Z483⟩,⟨Z1341,(R Z5665 u96 96),Z1341,Z1341⟩,⟨(R u107 Z2238 107),Z6904,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3325⟩,⟨⟨(R Z746 u16 16),(R Z4992 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1503,(R (R Z5809 u62 62) u126 126),Z1503,Z1503⟩,⟨(R Z2457 u16 16),Z7240,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3674,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z5040 u62 62) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R Z1541 u62 62),(R (R Z5862 u62 62) u126 126),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u113 Z2508 113),(R Z7344 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z172,Z4004,Z172,Z172⟩,⟨(R u87 Z1070 87),Z5247,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1850,Z6296,Z1850,Z1850⟩,⟨(R u113 Z2720 113),(R Z7653 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4496,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1224 u23 23) u56 56),Z5398,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2093,Z6668,Z2093,Z2093⟩,(R u107 Z3028 107)⟩,⟨⟨(R u43 Z531 43),Z4854,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1403,(R (R (R Z5715 u62 62) u96 96) u126 126),Z1403,Z1403⟩,⟨(R u107 Z2275 107),(R Z6978 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R Z5083 u78 78),Z921,Z921⟩,⟨Z1591,Z6008,Z1591,Z1591⟩,⟨(R u49 Z2530 49),(R Z7423 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4114 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1104,(R Z5272 u96 96),Z1104,Z1104⟩,⟨Z1890,Z6350,Z1890,Z1890⟩,⟨(R (R Z2811 u23 23) u56 56),Z7770,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4596,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1292,(R (R (R Z5486 u62 62) u102 102) u126 126),Z1292,Z1292⟩,⟨Z2177,Z6780,Z2177,Z2177⟩,(R u109 Z3143 109)⟩,⟨⟨Z593,(R (R Z4896 u62 62) u126 126),Z593,Z593⟩,⟨(R u28 Z1422 28),(R Z5755 u96 96),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u109 Z2319 109),Z7073,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z959 u23 23),(R Z5137 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u64 (R u28 Z1632 28) 64),Z6092,(R u64 (R u28 Z1632 28) 64),(R u64 (R u28 Z1632 28) 64)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7466,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z262,Z4190,Z262,Z262⟩,⟨Z1130,Z5311,Z1130,Z1130⟩,⟨Z1969,Z6424,Z1969,Z1969⟩,(R u120 (R u116 Z2878 116) 120)⟩,⟨⟨Z406,(R (R Z4704 u62 62) u126 126),Z406,Z406⟩,⟨(R u28 Z1319 28),(R Z5631 u102 102),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨(R u43 Z2224 43),Z6833,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3263⟩,⟨⟨(R u109 Z660 109),Z4946,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1467,(R (R (R Z5777 u62 62) u96 96) u126 126),Z1467,Z1467⟩,⟨(R u45 Z2338 45),Z7196,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z997 28),(R (R Z5169 u78 78) u102 102),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1756,Z6208,Z1756,Z1756⟩,⟨(R u116 Z2669 116),Z7536,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z300,Z4296,Z300,Z300⟩,⟨(R u87 Z1189 87),Z5368,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2053,(R Z6488 u88 88),Z2053,Z2053⟩,Z2976⟩,⟨⟨Z489,(R Z4767 u78 78),Z489,Z489⟩,⟨Z1351,(R (R (R Z5670 u62 62) u96 96) u126 126),Z1351,Z1351⟩,⟨(R u43 Z2243 43),Z6913,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3352⟩,⟨⟨Z750,(R Z5002 u96 96),Z750,Z750⟩,⟨Z1514,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1514,Z1514⟩,⟨Z2483,Z7258,Z2483,Z2483⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5056 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R Z5872 u62 62) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2512 113),(R Z7364 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z179,(R Z4050 u78 78),Z179,Z179⟩,⟨Z1077,(R Z5258 u96 96),Z1077,Z1077⟩,⟨(R Z1862 u52 52),(R Z6304 u88 88),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7658 u88 88),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z354,(R Z4516 u96 96),Z354,Z354⟩,⟨Z1254,(R (R Z5406 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2102,Z6724,Z2102,Z2102⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z548 107),(R Z4859 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1409 u92 92),(R Z5729 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),Z7002,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R Z5093 u78 78),Z926,Z926⟩,⟨(R u87 Z1612 87),(R Z6037 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7428 u88 88),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4130 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1108,Z5282,Z1108,Z1108⟩,⟨(R u109 Z1936 109),Z6372,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7778,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z383,(R Z4626 u102 102),Z383,Z383⟩,⟨Z1302,(R (R Z5506 u62 62) u126 126),Z1302,Z1302⟩,⟨Z2200,Z6789,Z2200,Z2200⟩,(R u109 Z3151 109)⟩,⟨⟨Z609,(R Z4905 u78 78),Z609,Z609⟩,⟨(R u28 Z1426 28),(R (R Z5761 u96 96) u102 102),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u109 Z2323 109),Z7138,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3814,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z969 87),(R Z5147 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u64 Z1640 64),Z6118,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2614 113),Z7477,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,Z4220,Z270,Z270⟩,⟨Z1140,Z5340,Z1140,Z1140⟩,⟨Z2018,Z6438,Z2018,Z2018⟩,(R u113 Z2924 113)⟩,⟨⟨Z455,(R (R Z4724 u62 62) u126 126),Z455,Z455⟩,⟨(R u28 Z1323 28),Z5646,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u107 Z2228 107),Z6852,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3283 64)⟩,⟨⟨Z688,Z4951,Z688,Z688⟩,⟨Z1489,(R (R (R Z5786 u62 62) u96 96) u126 126),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7215 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3553⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u28 Z1006 28),(R Z5180 u78 78),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R Z1780 u102 102),(R Z6240 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u116 Z2678 116),(R Z7572 u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z321 u23 23),Z4348,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1193 87),(R (R Z5374 u96 96) u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2060,Z6572,Z2060,Z2060⟩,Z2988⟩,⟨⟨Z501,(R Z4789 u96 96),Z501,Z501⟩,⟨(R Z1355 u92 92),(R (R (R Z5685 u62 62) u102 102) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2247 43),Z6937,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3372⟩,⟨⟨Z773,(R (R Z5013 u96 96) u102 102),Z773,Z773⟩,⟨Z1518,(R (R (R Z5835 u62 62) u102 102) u126 126),Z1518,Z1518⟩,⟨(R u49 Z2490 49),Z7281,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1575,Z5962,Z1575,Z1575⟩,⟨(R u113 Z2517 113),(R Z7386 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,(R Z4084 u96 96),Z185,Z185⟩,⟨Z1096,Z5262,Z1096,Z1096⟩,⟨(R u116 Z1873 116),Z6316,(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u120 Z2764 120),(R Z7669 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z360,(R Z4556 u96 96),Z360,Z360⟩,⟨Z1276,(R (R Z5417 u62 62) u126 126),Z1276,Z1276⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6748 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4866 u62 62) u96 96) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u28 Z1414 28),(R (R Z5736 u62 62) u126 126),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2309 45),Z7007,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z931,(R Z5101 u78 78),Z931,Z931⟩,⟨(R u87 Z1616 87),Z6052,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2554 113),Z7438,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4152 u78 78) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1112,(R (R (R Z5290 u62 62) u102 102) u126 126),Z1112,Z1112⟩,⟨Z1955,(R Z6402 u88 88),Z1955,Z1955⟩,⟨(R u120 Z2821 120),Z7785,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z390,(R Z4648 u102 102),Z390,Z390⟩,⟨Z1307,(R (R Z5596 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2204,(R Z6806 u88 88),Z2204,Z2204⟩,(R u64 Z3218 64)⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4919 u62 62) u78 78) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u28 Z1430 28),(R (R Z5767 u96 96) u102 102),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u109 Z2327 109),Z7161,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨Z982,(R (R Z5151 u78 78) u96 96),Z982,Z982⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6172 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u120 (R u116 Z2660 116) 120),(R Z7503 u88 88),(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩⟩,⟨⟨Z276,Z4241,Z276,Z276⟩,⟨(R Z1144 u88 88),(R (R Z5350 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2043,(R Z6458 u88 88),Z2043,Z2043⟩,Z2942⟩,⟨⟨Z472,(R Z4743 u102 102),Z472,Z472⟩,⟨Z1327,(R (R Z5661 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u107 Z2234 107),Z6870,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3320⟩,⟨⟨(R Z695 u16 16),(R Z4981 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1495,(R (R (R Z5794 u62 62) u102 102) u126 126),Z1495,Z1495⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7229 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3560⟩⟩,⟨⟨⟨Z159,Z3885,Z159,Z159⟩,⟨(R u116 Z1031 116),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u43 Z1789 43),(R Z6252 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),Z7599,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z328,(R (R Z4462 u62 62) u126 126),Z328,Z328⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5379 u96 96),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R Z2075 u56 56),Z6592,(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R Z2995 u126 126)⟩,⟨⟨(R Z508 u78 78),Z4800,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1360,(R (R Z5696 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u43 Z2251 43),(R Z6959 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3388⟩,⟨⟨Z808,(R (R (R Z5019 u62 62) u96 96) u126 126),Z808,Z808⟩,⟨Z1522,(R (R Z5845 u62 62) u126 126),Z1522,Z1522⟩,⟨(R u49 Z2494 49),(R Z7298 u16 16),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z5027 u62 62) u126 126),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1533,Z5856,Z1533,Z1533⟩,⟨(R u49 Z2505 49),(R Z7323 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z165,Z3984,Z165,Z165⟩,⟨(R Z1064 u23 23),Z5207,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1833,(R Z6268 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R Z7634 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4484 u102 102),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1218,(R Z5392 u102 102),Z1218,Z1218⟩,⟨Z2084,Z6632,Z2084,Z2084⟩,(R u43 Z3009 43)⟩,⟨⟨(R u43 Z516 43),(R Z4839 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1371,(R Z5711 u96 96),Z1371,Z1371⟩,⟨(R u107 Z2272 107),(R Z6973 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z907,(R (R Z5078 u78 78) u96 96),Z907,Z907⟩,⟨Z1584,Z5997,Z1584,Z1584⟩,⟨(R u49 Z2527 49),Z7414,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z192,Z4094,Z192,Z192⟩,⟨Z1101,(R (R Z5269 u96 96) u102 102),Z1101,Z1101⟩,⟨(R u116 Z1882 116),Z6340,(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨Z2804,Z7701,Z2804,Z2804⟩⟩,⟨⟨Z372,(R (R (R Z4584 u62 62) u96 96) u126 126),Z372,Z372⟩,⟨Z1284,(R (R Z5462 u62 62) u126 126),Z1284,Z1284⟩,⟨Z2172,(R (R Z6767 u16 16) u88 88),Z2172,Z2172⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u28 Z579 28),Z4886,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 Z1419 28),(R (R Z5752 u62 62) u126 126),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u109 Z2315 109),Z7023,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z956,(R Z5133 u78 78),Z956,Z956⟩,⟨Z1627,Z6070,Z1627,Z1627⟩,⟨(R u49 Z2587 49),Z7457,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,(R (R (R Z4182 u62 62) u78 78) u126 126),Z247,Z247⟩,⟨Z1127,(R (R Z5301 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1965,Z6418,Z1965,Z1965⟩,⟨(R u120 (R u116 Z2867 116) 120),Z7806,(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4687 u62 62) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1315,(R (R (R Z5615 u62 62) u96 96) u126 126),Z1315,Z1315⟩,⟨(R u43 Z2216 43),(R Z6822 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u45 Z634 45),Z4940,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u28 Z1435 28),(R Z5773 u96 96),(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨(R u45 Z2333 45),Z7193,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R (R Z5157 u78 78) u102 102),Z992,Z992⟩,⟨Z1744,(R Z6188 u88 88),Z1744,Z1744⟩,⟨(R u120 (R u116 Z2666 116) 120),Z7532,(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4278,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u87 Z1186 87),(R (R Z5361 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2049,(R Z6472 u88 88),Z2049,Z2049⟩,(R Z2971 u62 62)⟩,⟨⟨Z484,(R (R Z4760 u78 78) u102 102),Z484,Z484⟩,⟨Z1342,(R Z5666 u96 96),Z1342,Z1342⟩,⟨(R u107 Z2239 107),(R Z6905 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3326⟩,⟨⟨(R Z747 u16 16),Z4997,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1509,(R (R Z5814 u62 62) u126 126),Z1509,Z1509⟩,⟨Z2474,Z7242,Z2474,Z2474⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5045 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1545 u62 62),(R (R Z5866 u62 62) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u113 Z2509 113),(R Z7347 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z173,(R Z4012 u96 96),Z173,Z173⟩,⟨(R u87 Z1071 87),(R Z5248 u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1852,Z6298,Z1852,Z1852⟩,⟨(R u113 Z2726 113),(R Z7654 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4506 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1225 u23 23) u56 56),Z5400,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u120 Z2094 120),Z6692,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u107 Z542 107),Z4856,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1404,(R Z5716 u96 96),Z1404,Z1404⟩,⟨(R u107 Z2276 107),(R Z6980 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R Z5085 u78 78),Z922,Z922⟩,⟨(R u87 Z1609 87),Z6016,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2531 49),(R Z7425 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4116 u62 62) u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1105,(R Z5274 u96 96),Z1105,Z1105⟩,⟨(R u45 Z1892 45),(R Z6356 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2812 u23 23) u56 56),Z7772,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4614 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1293,(R (R Z5492 u62 62) u126 126),Z1293,Z1293⟩,⟨Z2178,(R Z6781 u88 88),Z2178,Z2178⟩,(R u109 Z3145 109)⟩,⟨⟨Z596,(R (R Z4901 u62 62) u126 126),Z596,Z596⟩,⟨(R u28 Z1423 28),(R Z5756 u96 96),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u109 Z2320 109),Z7086,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,(R (R Z5138 u78 78) u96 96),Z960,Z960⟩,⟨(R u64 Z1634 64),Z6096,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7468,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z263,Z4206,Z263,Z263⟩,⟨Z1131,(R (R Z5312 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1996,Z6426,Z1996,Z1996⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨(R u1 Z414 1),(R (R Z4721 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1320 28),(R (R Z5636 u62 62) u126 126),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u43 Z2225 43),Z6848,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u109 Z663 109),Z4947,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1468,(R Z5778 u96 96),Z1468,Z1468⟩,⟨(R u109 Z2356 109),Z7200,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 Z1000 28),(R (R (R (R Z5170 u62 62) u78 78) u102 102) u126 126),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1772,Z6212,Z1772,Z1772⟩,⟨(R u120 (R u116 Z2671 116) 120),Z7537,(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩⟩,⟨⟨Z304,(R (R Z4306 u62 62) u126 126),Z304,Z304⟩,⟨(R u87 Z1190 87),(R (R Z5371 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,Z6508,Z2054,Z2054⟩,Z2982⟩,⟨⟨Z495,Z4781,Z495,Z495⟩,⟨Z1352,(R Z5671 u96 96),Z1352,Z1352⟩,⟨(R u43 Z2244 43),(R Z6925 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3353⟩,⟨⟨Z755,Z5007,Z755,Z755⟩,⟨Z1515,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1515,Z1515⟩,⟨(R Z2484 u128 128),Z7259,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5063 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z5903,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2513 113),(R Z7366 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z181,(R Z4052 u78 78),Z181,Z181⟩,⟨(R u87 Z1083 87),Z5259,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1863 u52 52),Z6306,(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R Z2757 u56 56),(R Z7660 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z356,(R Z4524 u102 102),Z356,Z356⟩,⟨Z1255,(R (R Z5410 u62 62) u126 126),Z1255,Z1255⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6725,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z551 107),(R (R Z4860 u96 96) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1410 u92 92),(R (R (R Z5730 u62 62) u102 102) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2301 45),Z7003,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,(R (R Z5094 u78 78) u102 102),Z927,Z927⟩,⟨(R u87 Z1613 87),(R Z6040 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7430 u88 88),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4132 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1109,(R (R Z5283 u62 62) u126 126),Z1109,Z1109⟩,⟨(R Z1939 u102 102),Z6376,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2818 120),Z7779,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z384,(R Z4628 u102 102),Z384,Z384⟩,⟨Z1304,(R (R Z5508 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2201,Z6797,Z2201,Z2201⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z612 u92 92),(R (R Z4911 u78 78) u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u28 Z1427 28),(R (R Z5763 u96 96) u102 102),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u109 Z2324 109),Z7139,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z979 87),(R (R Z5148 u78 78) u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u64 (R u28 Z1643 28) 64),(R Z6124 u88 88),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨(R u113 Z2616 113),Z7484,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z271,(R Z4224 u102 102),Z271,Z271⟩,⟨Z1141,Z5341,Z1141,Z1141⟩,⟨Z2020,Z6442,Z2020,Z2020⟩,(R u113 Z2928 113)⟩,⟨⟨Z459,(R (R Z4730 u62 62) u126 126),Z459,Z459⟩,⟨Z1324,(R (R Z5650 u62 62) u126 126),Z1324,Z1324⟩,⟨(R u107 Z2229 107),Z6853,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩,⟨⟨(R Z692 u16 16),Z4954,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1490,(R Z5787 u96 96),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7218,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3555⟩⟩,⟨⟨⟨Z148,Z3875,Z148,Z148⟩,⟨Z1018,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1018,Z1018⟩,⟨Z1781,(R Z6242 u16 16),Z1781,Z1781⟩,⟨Z2681,(R Z7574 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4362 u62 62) u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1194 87),(R Z5375 u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2062,Z6580,Z2062,Z2062⟩,Z2992⟩,⟨⟨Z505,Z4794,Z505,Z505⟩,⟨(R Z1356 u92 92),(R Z5686 u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2248 43),Z6940,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3373⟩,⟨⟨Z774,(R Z5014 u96 96),Z774,Z774⟩,⟨Z1519,(R Z5836 u102 102),Z1519,Z1519⟩,⟨(R u49 Z2491 49),(R Z7294 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R Z5072 u78 78),Z883,Z883⟩,⟨Z1576,(R Z5968 u16 16),Z1576,Z1576⟩,⟨(R u113 Z2518 113),Z7402,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z188,Z4086,Z188,Z188⟩,⟨Z1097,Z5263,Z1097,Z1097⟩,⟨(R u116 Z1875 116),Z6320,(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u120 Z2773 120),(R Z7674 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z363,(R (R Z4560 u96 96) u102 102),Z363,Z363⟩,⟨Z1278,(R Z5433 u96 96),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6755,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3052⟩,⟨⟨(R u107 Z558 107),(R Z4867 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 Z1415 28),Z5737,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u45 Z2310 45),Z7010,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,(R (R Z5117 u78 78) u96 96),Z932,Z932⟩,⟨Z1617,(R Z6056 u88 88),Z1617,Z1617⟩,⟨(R u113 Z2555 113),Z7442,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4154 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1113,(R Z5291 u102 102),Z1113,Z1113⟩,⟨Z1956,(R Z6404 u88 88),Z1956,Z1956⟩,⟨(R u120 (R u87 Z2822 87) 120),Z7791,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z392,(R (R Z4668 u62 62) u126 126),Z392,Z392⟩,⟨(R u28 Z1308 28),(R Z5600 u102 102),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z2205,Z6809,Z2205,Z2205⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z616 u92 92),Z4925,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u28 Z1431 28),(R Z5768 u96 96),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u109 Z2328 109),(R Z7173 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,(R (R Z5152 u78 78) u96 96),Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6176,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u120 (R u116 Z2661 116) 120),(R Z7504 u88 88),(R u120 (R u116 Z2661 116) 120),(R u120 (R u116 Z2661 116) 120)⟩⟩,⟨⟨Z285,Z4243,Z285,Z285⟩,⟨(R Z1145 u88 88),Z5352,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2044,(R Z6460 u88 88),Z2044,Z2044⟩,Z2946⟩,⟨⟨Z475,Z4748,Z475,Z475⟩,⟨Z1338,Z5662,Z1338,Z1338⟩,⟨(R u107 Z2235 107),Z6871,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3321⟩,⟨⟨Z696,Z4985,Z696,Z696⟩,⟨Z1497,Z5797,Z1497,Z1497⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7231 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3578⟩⟩,⟨⟨⟨Z160,Z3887,Z160,Z160⟩,⟨(R (R Z1036 u88 88) u92 92),Z5196,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u107 Z1815 107),(R Z6257 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2700 49),Z7601,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4464 u62 62) u126 126),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z5380 u62 62) u96 96) u126 126),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2080,Z6594,Z2080,Z2080⟩,Z2996⟩,⟨⟨Z509,(R Z4805 u102 102),Z509,Z509⟩,⟨(R u28 Z1361 28),(R (R Z5700 u62 62) u126 126),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u43 Z2252 43),Z6962,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3392⟩,⟨⟨Z810,(R Z5020 u96 96),Z810,Z810⟩,⟨Z1525,(R (R Z5850 u62 62) u126 126),Z1525,Z1525⟩,⟨(R u49 Z2495 49),(R Z7301 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z5033 u102 102),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1536,(R (R Z5860 u62 62) u126 126),Z1536,Z1536⟩,⟨(R u113 Z2506 113),(R (R Z7334 u16 16) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z166,Z3986,Z166,Z166⟩,⟨(R Z1065 u23 23),(R (R Z5220 u62 62) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1837,(R Z6280 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2718 113),(R Z7637 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4492,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1222 u23 23),(R (R (R Z5395 u62 62) u102 102) u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u120 Z2085 120),Z6640,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u43 Z519 43),(R (R Z4847 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1386,(R Z5712 u96 96),Z1386,Z1386⟩,⟨(R u107 Z2273 107),(R Z6975 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R Z5079 u78 78),Z908,Z908⟩,⟨Z1585,Z6000,Z1585,Z1585⟩,⟨(R u49 Z2528 49),Z7417,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z193,Z4100,Z193,Z193⟩,⟨Z1102,(R Z5270 u96 96),Z1102,Z1102⟩,⟨(R u116 Z1883 116),Z6342,(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨(R (R Z2809 u23 23) u56 56),Z7703,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4588 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1286,(R (R (R Z5471 u62 62) u96 96) u126 126),Z1286,Z1286⟩,⟨Z2175,(R Z6770 u16 16),Z2175,Z2175⟩,Z3105⟩,⟨⟨(R Z587 u16 16),(R (R Z4887 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1420 28),(R (R Z5753 u96 96) u102 102),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u109 Z2316 109),Z7032,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z957 u23 23),(R Z5135 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u64 Z1629 64),Z6072,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2588 49),Z7458,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z260,(R (R (R Z4183 u62 62) u78 78) u126 126),Z260,Z260⟩,⟨Z1128,(R (R Z5305 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1966,Z6420,Z1966,Z1966⟩,(R u120 Z2869 120)⟩,⟨⟨(R Z403 u88 88),(R (R Z4688 u62 62) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1316,(R (R Z5623 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u43 Z2218 43),(R Z6823 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u109 Z657 109),(R Z4942 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u28 Z1437 28),(R Z5774 u96 96),(R u28 Z1437 28),(R u28 Z1437 28)⟩,⟨(R u45 Z2334 45),Z7194,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z994 28),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1754,Z6204,Z1754,Z1754⟩,⟨(R u120 (R u116 Z2667 116) 120),Z7533,(R u120 (R u116 Z2667 116) 120),(R u120 (R u116 Z2667 116) 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4280,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1187 87),Z5362,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2050,(R Z6480 u88 88),Z2050,Z2050⟩,(R Z2972 u62 62)⟩,⟨⟨Z485,(R Z4763 u78 78),Z485,Z485⟩,⟨Z1343,(R Z5667 u96 96),Z1343,Z1343⟩,⟨(R u107 Z2240 107),Z6908,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3328⟩,⟨⟨(R Z748 u16 16),Z4999,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1510,(R (R Z5816 u62 62) u126 126),Z1510,Z1510⟩,⟨Z2479,Z7246,Z2479,Z2479⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5049 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1550,Z5867,Z1550,Z1550⟩,⟨(R u113 Z2510 113),(R Z7362 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z176,(R (R Z4042 u62 62) u126 126),Z176,Z176⟩,⟨(R u87 Z1072 87),(R (R Z5256 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1858 u52 52),Z6300,(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨Z2731,(R Z7656 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z348,(R (R Z4508 u62 62) u126 126),Z348,Z348⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z5401 u62 62) u126 126),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u120 Z2095 120),Z6696,(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z545 107),(R (R Z4857 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1407 u92 92),(R (R Z5723 u62 62) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2277 107),Z6983,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3434⟩⟩,⟨⟨⟨Z35,Z3724,Z35,Z35⟩,⟨Z923,(R (R (R Z5086 u62 62) u78 78) u126 126),Z923,Z923⟩,⟨Z1610,Z6032,Z1610,Z1610⟩,⟨(R u49 Z2532 49),(R Z7426 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4124 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1106,(R (R (R Z5275 u62 62) u96 96) u126 126),Z1106,Z1106⟩,⟨(R u109 Z1930 109),Z6366,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2815 120),Z7773,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z380,(R (R Z4616 u62 62) u126 126),Z380,Z380⟩,⟨Z1299,(R (R Z5497 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2195,Z6784,Z2195,Z2195⟩,(R u109 Z3147 109)⟩,⟨⟨Z602,Z4902,Z602,Z602⟩,⟨(R u28 Z1424 28),(R Z5758 u96 96),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2321 109),(R Z7109 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z967 87),(R Z5143 u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u28 Z1636 28),(R Z6108 u16 16),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7470,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z267,Z4208,Z267,Z267⟩,⟨Z1138,(R Z5317 u96 96),Z1138,Z1138⟩,⟨Z2006,Z6434,Z2006,Z2006⟩,Z2893⟩,⟨⟨(R u65 Z437 65),(R (R Z4722 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1321 28),(R (R Z5641 u62 62) u126 126),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u107 Z2226 107),Z6849,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u109 Z664 109),Z4949,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1471,(R (R (R Z5781 u62 62) u96 96) u126 126),Z1471,Z1471⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),Z7206,(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1001,(R (R Z5171 u78 78) u102 102),Z1001,Z1001⟩,⟨(R Z1778 u102 102),Z6220,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 (R u116 Z2672 116) 120),(R Z7569 u88 88),(R u120 (R u116 Z2672 116) 120),(R u120 (R u116 Z2672 116) 120)⟩⟩,⟨⟨Z307,(R (R Z4308 u62 62) u126 126),Z307,Z307⟩,⟨(R u87 Z1191 87),Z5372,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2056,Z6520,Z2056,Z2056⟩,Z2986⟩,⟨⟨Z499,(R (R Z4782 u62 62) u126 126),Z499,Z499⟩,⟨Z1353,(R (R Z5678 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u43 Z2245 43),Z6933,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3357⟩,⟨⟨Z758,(R (R Z5010 u62 62) u126 126),Z758,Z758⟩,⟨Z1516,(R Z5827 u102 102),Z1516,Z1516⟩,⟨(R Z2485 u128 128),Z7261,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1572,Z5956,Z1572,Z1572⟩,⟨(R u113 Z2515 113),(R Z7371 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z4056,Z182,Z182⟩,⟨Z1093,(R Z5260 u102 102),Z1093,Z1093⟩,⟨(R u116 Z1869 116),Z6308,(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z7665 u88 88),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z357,(R (R Z4546 u62 62) u126 126),Z357,Z357⟩,⟨Z1260,Z5411,Z1260,Z1260⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6739,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z554 107),(R Z4863 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1411 u92 92),(R Z5731 u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2306 45),Z7005,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z929,(R Z5095 u78 78),Z929,Z929⟩,⟨Z1614,Z6044,Z1614,Z1614⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7435,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4142 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1110,Z5284,Z1110,Z1110⟩,⟨Z1944,Z6388,Z1944,Z1944⟩,⟨(R u120 Z2819 120),Z7783,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z386,(R (R (R Z4642 u62 62) u102 102) u126 126),Z386,Z386⟩,⟨Z1305,(R Z5588 u96 96),Z1305,Z1305⟩,⟨Z2202,Z6798,Z2202,Z2202⟩,Z3211⟩,⟨⟨Z613,(R Z4912 u78 78),Z613,Z613⟩,⟨(R u28 Z1428 28),(R (R Z5765 u96 96) u102 102),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u109 Z2325 109),Z7141,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z980 87),(R (R (R Z5149 u78 78) u96 96) u102 102),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6136,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7489 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z272,Z4232,Z272,Z272⟩,⟨(R Z1142 u88 88),(R Z5342 u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2021,Z6444,Z2021,Z2021⟩,(R u113 Z2934 113)⟩,⟨⟨Z463,(R (R Z4732 u62 62) u126 126),Z463,Z463⟩,⟨Z1325,(R (R Z5652 u62 62) u126 126),Z1325,Z1325⟩,⟨(R u107 Z2230 107),Z6857,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3318⟩,⟨⟨(R Z693 u16 16),(R (R Z4964 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1493,(R (R (R Z5788 u62 62) u96 96) u126 126),Z1493,Z1493⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7220,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3557⟩⟩,⟨⟨⟨Z151,Z3880,Z151,Z151⟩,⟨(R u116 Z1019 116),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1782 u102 102),(R Z6244 u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2682 49),(R Z7576 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z324 u23 23),(R (R Z4364 u62 62) u126 126),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5376 u96 96),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2064,Z6586,Z2064,Z2064⟩,(R Z2993 u126 126)⟩,⟨⟨(R Z506 u78 78),(R (R Z4797 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1357 u92 92),(R (R Z5691 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2249 43),Z6942,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3378⟩,⟨⟨Z775,(R Z5015 u96 96),Z775,Z775⟩,⟨Z1520,(R (R (R Z5837 u62 62) u102 102) u126 126),Z1520,Z1520⟩,⟨(R u49 Z2492 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,(R Z5075 u78 78),Z904,Z904⟩,⟨Z1578,Z5972,Z1578,Z1578⟩,⟨(R u113 Z2519 113),Z7403,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z189,Z4088,Z189,Z189⟩,⟨Z1098,Z5265,Z1098,Z1098⟩,⟨Z1876,Z6324,Z1876,Z1876⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7676 u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z365,(R Z4568 u96 96),Z365,Z365⟩,⟨Z1279,(R Z5435 u102 102),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6757,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 (R u28 Z3065 28) 64)⟩,⟨⟨Z565,(R (R Z4874 u62 62) u126 126),Z565,Z565⟩,⟨(R u28 Z1416 28),(R (R Z5741 u62 62) u126 126),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u45 Z2312 45),Z7014,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z933,(R (R (R Z5125 u62 62) u78 78) u126 126),Z933,Z933⟩,⟨(R u87 Z1618 87),Z6060,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2556 113),Z7453,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4162 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,Z5295,Z1114,Z1114⟩,⟨Z1959,Z6406,Z1959,Z1959⟩,⟨(R u120 (R u87 Z2823 87) 120),Z7792,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z394,Z4684,Z394,Z394⟩,⟨(R u28 Z1309 28),(R (R Z5606 u62 62) u126 126),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2206,Z6812,Z2206,Z2206⟩,Z3237⟩,⟨⟨(R Z617 u92 92),(R Z4927 u96 96),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u28 Z1432 28),(R Z5769 u96 96),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨Z2329,(R Z7177 u16 16),Z2329,Z2329⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,(R (R Z5154 u78 78) u96 96),Z989,Z989⟩,⟨Z1731,Z6180,Z1731,Z1731⟩,⟨(R u116 Z2662 116),(R Z7506 u88 88),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4246 u62 62) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1146,(R Z5353 u96 96),Z1146,Z1146⟩,⟨Z2046,(R Z6464 u88 88),Z2046,Z2046⟩,Z2962⟩,⟨⟨Z478,(R (R Z4749 u62 62) u126 126),Z478,Z478⟩,⟨Z1339,(R Z5663 u96 96),Z1339,Z1339⟩,⟨(R u107 Z2236 107),Z6872,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3322⟩,⟨⟨(R Z697 u16 16),Z4988,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1498,Z5799,Z1498,Z1498⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7234 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3581⟩⟩,⟨⟨⟨Z161,Z3890,Z161,Z161⟩,⟨Z1042,Z5197,Z1042,Z1042⟩,⟨(R u107 Z1819 107),(R Z6258 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2708 113),Z7602,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4472,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5381 u96 96),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2081 120),Z6604,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z510 u78 78),(R (R Z4811 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1362 28),(R (R Z5705 u62 62) u126 126),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2269 107),Z6964,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3393⟩,⟨⟨Z812,Z5023,Z812,Z812⟩,⟨Z1527,Z5851,Z1527,Z1527⟩,⟨(R u49 Z2496 49),(R Z7303 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29870 ok29870)
