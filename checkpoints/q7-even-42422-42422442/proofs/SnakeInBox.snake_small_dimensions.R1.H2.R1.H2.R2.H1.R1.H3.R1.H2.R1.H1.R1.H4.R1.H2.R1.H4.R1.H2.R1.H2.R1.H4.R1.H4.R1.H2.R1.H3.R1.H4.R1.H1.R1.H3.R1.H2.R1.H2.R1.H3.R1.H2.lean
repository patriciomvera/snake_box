import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s39391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 6936804525309719674918) (lf 57349)) (node (lf 8486322021408760414342) (lf 6715326490739862650896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105015642808479) (lf 7822239236948668891180) (lf 105015642808479) (lf 105015642808479)) (node (lf 1876131) (lf 936823496263729160) (lf 1876131) (lf 1876131))) (node (node (lf 92919001325703) (lf 3178861) (lf 882803390479368242) (lf 92919001325703)) (node (lf 103365704237220) (lf 927820696397660176) (lf 103365704237220) (lf 103365704237220)) (node (lf 99135164195684672269221896) (lf 7527172407557188288576) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129722466349) (lf 1153019369732063244) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7600842271574514024582) (lf 107212585271320) (lf 9445669822222513602628) (lf 7600842271574514024582)) (node (lf 11289920813158002606098) (lf 900803496679899160) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 44535523156041) (lf 1071979316391034894) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507124990160) (lf 9445795893325266255886) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 119307280490633) (lf 927841589735833654) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719529) (lf 7822338308443889827870) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023641) (lf 801715503818178568) (lf 2023641) (lf 2023641)) (node (lf 141304358985975) (lf 6567806592340562624548) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1335435) (lf 3522871) (lf 9002866883166711824422) (lf 1335435)) (node (lf 7046897705) (lf 8855193839290336739344) (lf 7046897705) (lf 7046897705)) (node (lf 532537) (lf 7600977387255553949740) (lf 532537) (lf 532537)) (node (lf 7047258149) (lf 738671705165299724) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 3506557) (lf 846777891995222072) (lf 7379454317793297612932)) (node (lf 25841409253391) (lf 711652312329994264) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893214411) (lf 954868682440998976) (lf 13893214411) (lf 13893214411)) (node (lf 1080994217999302828) (lf 1153025966801928204) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 139273) (lf 954852741804097566) (lf 1153051255569743976) (lf 139273)) (node (lf 4094107669) (lf 1143997876692549656) (lf 4094107669) (lf 4094107669)) (node (lf 7583965257) (lf 1004407181514620964) (lf 7583965257) (lf 7583965257)) (node (lf 134706416615636) (lf 7231889370199221420052) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1302559) (lf 1080969474624847936) (lf 1302559) (lf 1302559)) (node (lf 16845873323) (lf 7379472340983537303592) (lf 16845873323) (lf 16845873323)) (node (lf 729161) (lf 8707529810309797806088) (lf 729161) (lf 729161)) (node (lf 8658083953) (lf 9002812838871671652388) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 8707691958588081111082) (lf 11074084997)) (node (lf 96218878664843) (lf 7527055287578597376016) (lf 96218878664843) (lf 96218878664843)) (node (lf 1630403) (lf 7527091332868290822190) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 846766893925957644) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121270329483274) (lf 819744752043212816) (lf 7231979464182001549372) (lf 9887797121270329483274)) (node (lf 855780147877691534) (lf 7527046284777389129752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323595) (lf 9371900864724097204300) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507191861423) (lf 8707529813608332689422) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 5704458261) (lf 878297596391964716) (lf 5704458261) (lf 5704458261)) (node (lf 93694038668630720082395158) (lf 8855211861385427648542) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855378520966094717072) (lf 950367284923760682) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17248985273) (lf 9445561709443177447444) (lf 17248985273) (lf 17248985273))) (node (node (lf 303139) (lf 954875284275494988) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 7379562412976084877352) (lf 1581245) (lf 1581245)) (node (lf 2056413) (lf 9445480638052814864392) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 8781496945983028166692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 9445831937515448074282) (lf 13355835527)) (node (lf 59927477723179) (lf 7822284257551779889168) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412670170696942895236) (lf 1144009971320455214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 828755793682972684) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 774708756306296856) (lf 1071960072790016060) (lf 96216999387271)) (node (lf 3020234769) (lf 7527091320773662916632) (lf 3020234769) (lf 3020234769)) (node (lf 12322920481182758551566) (lf 116009482878988) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211049) (lf 8707664921597154050062) (lf 7584211049) (lf 7584211049))) (node (node (lf 12282175639) (lf 878301994572759086) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 8855256897381701435422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 1062972120223285308) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926889558125) (lf 1062930883168501780) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1026915284316102818) (lf 5829855753602429288464) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953575607) (lf 8855392010868080934952) (lf 12953575607) (lf 12953575607)) (node (lf 1810637) (lf 828737105206640648) (lf 1810637) (lf 1810637)) (node (lf 3424537) (lf 8781587017975575740452) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548875) (lf 3178801) (lf 8781478932684030279718) (lf 548875)) (node (lf 31338833174565) (lf 7600770206279531741200) (lf 31338833174565) (lf 31338833174565)) (node (lf 9371810785588483047582) (lf 7527136367765052981292) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892515) (lf 9445669789237164769288) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454789) (lf 3342701) (lf 8707800049377184710706) (lf 92918464454789)) (node (lf 129754989961380) (lf 1080943083728535568) (lf 129754989961380) (lf 129754989961380)) (node (lf 114912455614601) (lf 900825486912454720) (lf 114912455614601) (lf 114912455614601)) (node (lf 110016824881924623227781164) (lf 1153022668266995724) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1140973581) (lf 878294296917508126) (lf 9445795923012080205892) (lf 1140973581)) (node (lf 1089971177395601554) (lf 8855355973274968883224) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5436465225) (lf 1004410478975811604) (lf 5436465225) (lf 5436465225)) (node (lf 1990771) (lf 6936714443421567451156) (lf 1990771) (lf 1990771))) (node (node (lf 972861642219094152) (lf 1080971125167358006) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416639145) (lf 7822347315643144585246) (lf 12416639145) (lf 12416639145)) (node (lf 1728663) (lf 882780298318807048) (lf 1728663) (lf 1728663)) (node (lf 141304358887615) (lf 7231889378995314442276) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 9002947947960004640806) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 6715389541134645952528) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691421881) (lf 9371864818334892130348) (lf 106115691421881) (lf 106115691421881)) (node (lf 7852564549) (lf 828743699054886924) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3441023) (lf 9445579743632896262200) (lf 1006739467)) (node (lf 61026049777679) (lf 6715371531134182948888) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893197963) (lf 1144019866925105216) (lf 13893197963) (lf 13893197963)) (node (lf 62129856700463) (lf 1062963868517138444) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9731948680) (lf 89620801880094) (lf 9445831973799331790956) (lf 9731948680)) (node (lf 7852204053) (lf 7084306415907579953182) (lf 7852204053) (lf 7852204053)) (node (lf 114912858317001) (lf 1062965521542905892) (lf 114912858317001) (lf 114912858317001)) (node (lf 2089207) (lf 6789203541226405904404) (lf 2089207) (lf 2089207))) (node (node (lf 122056462221454) (lf 1144019869408149568) (lf 122056462221454) (lf 122056462221454)) (node (lf 104466222563498) (lf 8855211866882985787432) (lf 104466222563498) (lf 104466222563498)) (node (lf 1777877) (lf 6936714436824497684488) (lf 1777877) (lf 1777877)) (node (lf 8658067521) (lf 7231952429390097743908) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 8707709972986590625834) (lf 13221798021)) (node (lf 11745452171) (lf 9371729694952907980816) (lf 11745452171) (lf 11745452171)) (node (lf 97926681079912863791333380) (lf 7600923345159537033262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 90166933094412) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603766799) (lf 900827137522073616) (lf 7674728343549600366652) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 774702707113295896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629957) (lf 9371900865823608832078) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452495) (lf 7010501416418004992014) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268876933) (lf 918828887084204067) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091763) (lf 7084333437505344225310) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 1071972721200316458) (lf 696403) (lf 696403)) (node (lf 140753999134904) (lf 846758100785922068) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 35738356211759) (lf 8855301938875533361192) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056403) (lf 8707628889501600137224) (lf 2056403) (lf 2056403)) (node (lf 3227913) (lf 7674701308757696561188) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3473761) (lf 9002839868166017318962) (lf 1122313)) (node (lf 7315234853) (lf 7527172381168909221904) (lf 7315234853) (lf 7315234853)) (node (lf 13893181639) (lf 7822284278442500816950) (lf 13893181639) (lf 13893181639)) (node (lf 16040960235) (lf 936842186350477324) (lf 16040960235) (lf 16040960235))) (node (node (lf 113811198713999) (lf 819744752580083736) (lf 9003074060844199149628) (lf 113811198713999)) (node (lf 7583670289) (lf 819738703387082776) (lf 7583670289) (lf 7583670289)) (node (lf 131405666967751) (lf 122607492284428) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194665) (lf 846754802251038734) (lf 7584194665) (lf 7584194665))) (node (node (lf 12282224791) (lf 918841538044854318) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 7527136360068471586846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 1153037515835310142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 114852675792889672658419804) (lf 9445795896623801139220) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 30239724216359) (lf 6715299469142098378768) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691372719) (lf 6715398563727063498796) (lf 106115691372719) (lf 106115691372719)) (node (lf 1056861) (lf 7674692286165279014920) (lf 1056861) (lf 1056861)) (node (lf 3195173) (lf 1153011673151111204) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 7674692302657953431590) (lf 1204357)) (node (lf 2751782921) (lf 9371657637358869921808) (lf 2751782921) (lf 2751782921)) (node (lf 4362592313) (lf 864785694777147436) (lf 4362592313) (lf 4362592313)) (node (lf 1990851) (lf 9445795890026731372552) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111941) (lf 3449251) (lf 1071954575231877170) (lf 110512261111941)) (node (lf 3154468879) (lf 6346391613663047041048) (lf 3154468879) (lf 3154468879)) (node (lf 972891882211819716) (lf 8855355995265201438784) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 132507057823917) (lf 103361072824332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 139279) (lf 878297595452440606) (lf 1098992666073170000) (lf 139279)) (node (lf 7852204083) (lf 8855364980474223640600) (lf 7852204083) (lf 7852204083)) (node (lf 5436465169) (lf 1004393987374891044) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 738671709728833556) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850651272) (lf 900825489529700416) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953526425) (lf 954849990743326750) (lf 12953526425) (lf 12953526425)) (node (lf 2023623) (lf 1152996279987568648) (lf 2023623) (lf 2023623)) (node (lf 9445881521099733975230) (lf 9445498667844487168036) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 9445795906519405789222) (lf 2483101701)) (node (lf 101166412513416) (lf 7600833256674315042832) (lf 101166412513416) (lf 101166412513416)) (node (lf 106115624304824) (lf 9371873825534146887724) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676933) (lf 81370839941132) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 734170311808974864) (lf 8707800052675719594040) (lf 13624270987)) (node (lf 131403384971431) (lf 7822176175558769311768) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 8855365006862502707272) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735787) (lf 140746079141900) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114358941237384) (lf 774711505823563816) (lf 114358941237384) (lf 114358941237384)) (node (lf 7852040213) (lf 9371702681051725103134) (lf 7852040213) (lf 7852040213)) (node (lf 114912858284177) (lf 950352991003951142) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880247) (lf 7674647256766074994708) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080579601) (lf 927851487487967304) (lf 2080579601) (lf 2080579601)) (node (lf 137451705614506) (lf 7084333443002902364200) (lf 137451705614506) (lf 137451705614506)) (node (lf 1777817) (lf 8781388844198808289288) (lf 1777817) (lf 1777817)) (node (lf 141304358904001) (lf 8781478931584518651940) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 8707746001783609655338) (lf 2617319431)) (node (lf 3020251173) (lf 7600878292670588829712) (lf 3020251173) (lf 3020251173)) (node (lf 125907840344261) (lf 9371810776238875213870) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129453998121) (lf 1153011673150554124) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81604190059559036492267526) (lf 954870333050617872) (lf 9002893916859104002108) (lf 81604190059559036492267526)) (node (lf 7583686701) (lf 7379481339386699038744) (lf 7583686701) (lf 7583686701)) (node (lf 1062970472298815690) (lf 1144046255204171888) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9372026984762366017710) (lf 9445471634152094990350) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954846693886673028) (lf 954870334929666092) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091751) (lf 8855220868584682405918) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 1062972119552196658) (lf 1728659) (lf 1728659)) (node (lf 140753864687800) (lf 9445579723841686962196) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1351717) (lf 1080980471888609364) (lf 1351717) (lf 1351717)) (node (lf 69823350956079) (lf 8855337967672552390696) (lf 69823350956079) (lf 69823350956079)) (node (lf 761941) (lf 6936777487219280986120) (lf 761941) (lf 761941)) (node (lf 3195149) (lf 7674728330355460833316) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 8707709977384637136946) (lf 40134926082057)) (node (lf 33538124849165) (lf 900799098633388048) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893165191) (lf 8855337975369133785142) (lf 13893165191) (lf 13893165191)) (node (lf 16846282987) (lf 1153014971685486604) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955783) (lf 900827138058944536) (lf 7674728344649111994430) (lf 113810124955783)) (node (lf 7583834129) (lf 7600923333064909127704) (lf 7583834129) (lf 7583834129)) (node (lf 131405532717199) (lf 122608700391436) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584161873) (lf 9445579720543152078862) (lf 7584161873) (lf 7584161873))) (node (node (lf 1677893641) (lf 95668451377198) (lf 1677893641) (lf 1677893641)) (node (lf 3825655833) (lf 864777998195752990) (lf 3825655833) (lf 3825655833)) (node (lf 729111) (lf 1153052361456877678) (lf 729111) (lf 729111)) (node (lf 114852565098911132447113276) (lf 7010510435711887654948) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811120682653817520134) (lf 7600743184681767469072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200686117039) (lf 7600842279266732589100) (lf 140200686117039) (lf 140200686117039)) (node (lf 876645) (lf 9002857859474782650376) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 9445831934216913190948) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 9002857875967457067046) (lf 1204359)) (node (lf 2751766537) (lf 7379454313390888255504) (lf 2751766537) (lf 2751766537)) (node (lf 4362575929) (lf 7822320301741961707564) (lf 4362575929) (lf 4362575929)) (node (lf 1876069) (lf 846754799297871884) (lf 1876069) (lf 1876069))) (node (node (lf 110512261243017) (lf 3391869) (lf 9445831941913494585394) (lf 110512261243017)) (node (lf 7449468967) (lf 7379409281792660979736) (lf 7449468967) (lf 7449468967)) (node (lf 972891882211819656) (lf 8855365002464456196160) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1080994218402152620) (lf 1153024867290284044) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 44531361882121) (lf 878307491057238046) (lf 9445795929609149972560) (lf 44531361882121)) (node (lf 3422855189) (lf 954846692208443416) (lf 3422855189) (lf 3422855189)) (node (lf 44535388905489) (lf 950360687451242532) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 6936723450620822208532) (lf 2007157) (lf 2007157))) (node (node (lf 14765490324) (lf 927847087293972544) (lf 14765490324) (lf 14765490324)) (node (lf 12819341483) (lf 1144001175227432990) (lf 12819341483) (lf 12819341483)) (node (lf 1777753) (lf 9445372551661757775880) (lf 1777753) (lf 1777753)) (node (lf 2105473) (lf 7231925407792333471780) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3408201) (lf 801734199140040746) (lf 2483200005)) (node (lf 10994736874783114616866) (lf 9371720687753653223440) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 140750441922744) (lf 1080958476891324460) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369543845) (lf 747687700647411724) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 756694357259911184) (lf 8781713129760258621496) (lf 42334217707533)) (node (lf 105015105872015) (lf 6420241640352802766872) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 8855365009061525962828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058063) (lf 1153052355081388044) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 927848736896958504) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930803) (lf 7379472335485979164702) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178579089) (lf 950357389318963242) (lf 132505178579089) (lf 132505178579089)) (node (lf 17249001717) (lf 9445534687845413175316) (lf 17249001717) (lf 17249001717))) (node (node (lf 4362280977) (lf 1144024267454660680) (lf 4362280977) (lf 4362280977)) (node (lf 68723839311917) (lf 783718702461075496) (lf 68723839311917) (lf 68723839311917)) (node (lf 1007691) (lf 6936723444023752441864) (lf 1007691) (lf 1007691)) (node (lf 3195139) (lf 7231970443788607258660) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 1153014971685994538) (lf 11208302727)) (node (lf 33538124898341) (lf 9371765723749927010320) (lf 33538124898341) (lf 33538124898341)) (node (lf 125908377247941) (lf 8855392014166615818286) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 91266444738572) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87420906365067) (lf 1144003925214478352) (lf 8781587031169715273788) (lf 87420906365067)) (node (lf 4362461201) (lf 783709906368053272) (lf 4362461201) (lf 4362461201)) (node (lf 61028331806791) (lf 1004400582565707784) (lf 61028331806791) (lf 61028331806791)) (node (lf 9372022478413690945710) (lf 9445480641351349747726) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3691241495) (lf 107213927448620) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 7379517371482252951582) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 122607895380024) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114816747) (lf 8707745989688981749780) (lf 17114816747) (lf 17114816747))) (node (node (lf 95119098552453) (lf 131954482577520) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216672799) (lf 918826691282436136) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369941) (lf 9445534681248343408648) (lf 8389369941) (lf 8389369941)) (node (lf 3162383) (lf 9002893903664964468772) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605869320014209028) (lf 3211625) (lf 8707718984583891894322) (lf 79791760605869320014209028)) (node (lf 103915460059301) (lf 8855355968876922372112) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729796874309) (lf 8855392018564662329398) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 936846584397053964) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600770206283894702214) (lf 954852741401444376) (lf 9445804926912800079934) (lf 7600770206283894702214)) (node (lf 11216124835161132302352) (lf 9371810764144247308312) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 8781650092566125297806) (lf 950352989393338382) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419363537) (lf 8781587005880947834894) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84122774184073) (lf 864791194952532022) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 7822320294045380313118) (lf 4362543145) (lf 4362543145)) (node (lf 12618104419557378146326) (lf 666607512983797768) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 14093889002893577470062) (lf 8707610890496253411364) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 127005875298439) (lf 9371630615761105649680) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114325175) (lf 7084369473998944649260) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 8781505937789120135176) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 6789203551122010554406) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 7010591501604692099110) (lf 90117)) (node (lf 8486322024707295297670) (lf 7084261372214724771856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551833775) (lf 8855256905078282829868) (lf 140200551833775) (lf 140200551833775)) (node (lf 1925351) (lf 8707800026287440527368) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370119) (lf 3195245) (lf 8707746006181656166450) (lf 110511187370119)) (node (lf 129753983303844) (lf 8855391997673941401616) (lf 129753983303844) (lf 129753983303844)) (node (lf 99135754527527676485877768) (lf 7600959383852160712768) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68726792233005) (lf 846777889042399244) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 1144003925751349272) (lf 1062957271447568452) (lf 1187857)) (node (lf 12282388627) (lf 9371846792941266337816) (lf 12282388627) (lf 12282388627)) (node (lf 5436465229) (lf 950349691261059092) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731837136) (lf 6272631656766815633428) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 119309428007061) (lf 927848737836482614) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719513) (lf 8855355976573503766558) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777815) (lf 828737101985054728) (lf 1777815) (lf 1777815)) (node (lf 141304358985967) (lf 6789167521225479897124) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1597579) (lf 3178809) (lf 9445588740936546369574) (lf 1597579)) (node (lf 7046766601) (lf 756683910557270032) (lf 7046766601) (lf 7046766601)) (node (lf 8657575993) (lf 7822338316140471222316) (lf 8657575993) (lf 8657575993)) (node (lf 7852630117) (lf 747678904554258444) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793767399558) (lf 3359103) (lf 8707709980683172020280) (lf 7379454317793767399558)) (node (lf 61026049810471) (lf 9371657641756916432920) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 9371900858127027437632) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 1062957271447273484) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 954870333990141982) (lf 1153052355081388136) (lf 5435957257)) (node (lf 7852236857) (lf 6346436652957855711262) (lf 7852236857) (lf 7852236857)) (node (lf 5436416017) (lf 950373881590972452) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 8707628896098669903892) (lf 2023543) (lf 2023543))) (node (node (lf 2080563215) (lf 1080971125838446656) (lf 2080563215) (lf 2080563215)) (node (lf 12819259563) (lf 7527046293573482151976) (lf 12819259563) (lf 12819259563)) (node (lf 729113) (lf 6125057697579801018376) (lf 729113) (lf 729113)) (node (lf 8658083905) (lf 9445534696641506197540) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 7231970447087142141994) (lf 13221568645)) (node (lf 129204361732267) (lf 7822203192758487072784) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663171) (lf 7822239238048180518958) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 855774093314916364) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797121270128132100) (lf 878301992559493136) (lf 7674701321951836094524) (lf 9887797121270128132100)) (node (lf 1071961176664260774) (lf 7600833261072361553944) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 1080976069077368908) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485263) (lf 9002677718788222386190) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268876947) (lf 819749701120606252) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855654) (lf 774706005648179230) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080978823360118928) (lf 950373881993625642) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16443449529) (lf 7010609506107596963860) (lf 16443449529) (lf 16443449529))) (node (node (lf 319523) (lf 1080976073842098252) (lf 319523) (lf 319523)) (node (lf 1548461) (lf 7527136365566029725736) (lf 1548461) (lf 1548461)) (node (lf 1827019) (lf 6936741458422261956616) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 9002857874867945439268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 6936804531906789441586) (lf 11208417415)) (node (lf 59926403964941) (lf 8855301925681393827856) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670172895966150788) (lf 7379562420672666271798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8255283307) (lf 846770192460890124) (lf 8255283307) (lf 8255283307))) (node (node (lf 113809185431687) (lf 878296495538143256) (lf 1098981670956892220) (lf 113809185431687)) (node (lf 7583670313) (lf 7600878297068635340824) (lf 7583670313) (lf 7583670313)) (node (lf 12322920481182758518798) (lf 122606552645644) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8657969263) (lf 9002812826777043746830) (lf 8657969263) (lf 8657969263))) (node (node (lf 10671546515) (lf 864786796906020910) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 819742001921966110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 1153037515701092412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926889558077) (lf 1071938082557460500) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 8412490009117514285188) (lf 6198790635077291409424) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 1080956277868068904) (lf 12953575599) (lf 12953575599)) (node (lf 1827023) (lf 8707691939896383438856) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 9002947946860493013028) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 9445561719338782097446) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 7822131135164449013776) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 7600923344060025405484) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1062924286098735112) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499205) (lf 3342703) (lf 9002947954557074407474) (lf 110510650499205)) (node (lf 1433647) (lf 9372026932528314974224) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 9371846814931498893376) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057873101) (lf 855787287454646284) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898509) (lf 774708756708950046) (lf 9445804930211334963268) (lf 44531361898509)) (node (lf 4094107699) (lf 918817895189413912) (lf 4094107699) (lf 4094107699)) (node (lf 62127843434569) (lf 1004417076045676564) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679219) (lf 7010501419716539875348) (lf 7852679219) (lf 7852679219))) (node (node (lf 972878684850667668) (lf 107214598537270) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416639129) (lf 8855364983772758523934) (lf 12416639129) (lf 12416639129)) (node (lf 1827015) (lf 936823494652559368) (lf 1827015) (lf 1827015)) (node (lf 140204578824383) (lf 7674611236765148987428) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1062940778773151782) (lf 1089541)) (node (lf 101716168319113) (lf 7084324422609508073488) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744829) (lf 7822347323339725979692) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852564517) (lf 846758097832804364) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885787659) (lf 3473791) (lf 9445588750832151019576) (lf 2885787659)) (node (lf 91277957943849737030778894) (lf 7084306412609045069848) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15772246155) (lf 7600977402648716738632) (lf 15772246155) (lf 15772246155)) (node (lf 69826438094895) (lf 1098992666072973324) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114358941237384) (lf 107212987924510) (lf 114358941237384) (lf 114358941237384)) (node (lf 4093943829) (lf 7822176178857304195102) (lf 4093943829) (lf 4093943829)) (node (lf 132505178595533) (lf 1062972118612672548) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023655) (lf 6936777493816350752788) (lf 2023655) (lf 2023655))) (node (node (lf 122058542669974) (lf 1144021520621748288) (lf 122058542669974) (lf 122058542669974)) (node (lf 137451705696434) (lf 774711503206318120) (lf 137451705696434) (lf 137451705696434)) (node (lf 14564368537) (lf 7231862342004387381256) (lf 14564368537) (lf 14564368537)) (node (lf 8657969217) (lf 7674674287159932289060) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 882795696851320965) (lf 3457359) (lf 8781496949281563050026) (lf 882795696851320965)) (node (lf 15772016811) (lf 7084369458605781860368) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115941660810297348) (lf 7822284274044454305838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1062939679260966924) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 918841536031588368) (lf 882808888037507132) (lf 43432789811215)) (node (lf 3154485289) (lf 9371720692151699734552) (lf 3154485289) (lf 3154485289)) (node (lf 8707854109071898132676) (lf 1080980467123880020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 7231862345302922264590) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295441557) (lf 918828892922937388) (lf 14295441557) (lf 14295441557)) (node (lf 101717107957927) (lf 7379481342685233922078) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 1098994318964588586) (lf 1745107) (lf 1745107)) (node (lf 1153056760913395896) (lf 8707709960891962720276) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1368227) (lf 954876383787122766) (lf 1368227) (lf 1368227)) (node (lf 35738356211743) (lf 864783495753891880) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 8781415865796572561416) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 8707718976887310499876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 9445561725935851864114) (lf 22541666230281)) (node (lf 4094009357) (lf 7600959357463881646096) (lf 4094009357) (lf 4094009357)) (node (lf 15503794375) (lf 8855301946572114755638) (lf 15503794375) (lf 15503794375)) (node (lf 16846266603) (lf 93465468026892) (lf 16846266603) (lf 16846266603))) (node (node (lf 96217938911371) (lf 878301993096364056) (lf 9445795918614033694780) (lf 96217938911371)) (node (lf 4362412049) (lf 9371765728147973521432) (lf 4362412049) (lf 4362412049)) (node (lf 114912858267791) (lf 122607894986764) (lf 114912858267791) (lf 114912858267791)) (node (lf 8657969261) (lf 8707709957593427836942) (lf 8657969261) (lf 8657969261))) (node (node (lf 12282159239) (lf 954858789453594670) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 7600923336363444011038) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 1153044112905076798) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658419772) (lf 9445831925420820168724) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88858040197222780681601030) (lf 7084234350616960499728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691372703) (lf 7084333445201925619756) (lf 106115691372703) (lf 106115691372703)) (node (lf 1056849) (lf 846751503716155400) (lf 1056849) (lf 1056849)) (node (lf 3227941) (lf 9003074047650059616292) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 846767996390572070) (lf 1335429)) (node (lf 7046766631) (lf 6346436645261274316816) (lf 7046766631) (lf 7046766631)) (node (lf 532543) (lf 9371810775139363586092) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 9445804897225986129928) (lf 1990819) (lf 1990819))) (node (node (lf 92919001391241) (lf 3187075) (lf 8781713126461723738162) (lf 92919001391241)) (node (lf 7449468971) (lf 6420178589958019465240) (lf 7449468971) (lf 7449468971)) (node (lf 7969930299079227113608) (lf 918839885421969472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057627309) (lf 1062952873400696844) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5435957263) (lf 819744752982736926) (lf 1153035862406922320) (lf 5435957263)) (node (lf 4094058533) (lf 927825094444171288) (lf 4094058533) (lf 4094058533)) (node (lf 62127843434513) (lf 950352990869733412) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 8707601874500905631764) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832607381) (lf 900827140743299136) (lf 14832607381) (lf 14832607381)) (node (lf 12416524441) (lf 9371900839435329765406) (lf 12416524441) (lf 12416524441)) (node (lf 1630359) (lf 6051171642093026263048) (lf 1630359) (lf 1630359)) (node (lf 9445881521099197104318) (lf 6789203550022498926628) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 9445804913718660546598) (lf 4630585349)) (node (lf 101166412497032) (lf 7822194185559232315408) (lf 101166412497032) (lf 101166412497032)) (node (lf 1153027620231151800) (lf 8855392013067104190508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 1062930883167813644) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 878285499884830736) (lf 9445669815625443835960) (lf 13624500363)) (node (lf 105015105904783) (lf 8855193843688383250456) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535388872717) (lf 1080973870054113352) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090831) (lf 1099008059235991564) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13959831688) (lf 878296496611885096) (lf 13959831688) (lf 13959831688)) (node (lf 11363716799950966112276) (lf 6420241643651337650206) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 132505178595473) (lf 1004407181648838694) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114783975) (lf 801722104512135188) (lf 17114783975) (lf 17114783975))) (node (node (lf 253977) (lf 1080973874818842696) (lf 253977) (lf 253977)) (node (lf 1548349) (lf 7379481348182792060968) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 9002749773083725561864) (lf 761931) (lf 761931)) (node (lf 17248952513) (lf 9002839860469435924516) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617368583) (lf 3473749) (lf 9445615764733333897258) (lf 2617368583)) (node (lf 4094009387) (lf 7822239221555506102288) (lf 4094009387) (lf 4094009387)) (node (lf 112713432342661) (lf 9371846805035894243374) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282160193960349040712) (lf 765703198936973324) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81605370723237347941498886) (lf 1080971122617221136) (lf 9445615774628938547260) (lf 81605370723237347941498886)) (node (lf 4362461225) (lf 7527055291976643887128) (lf 4362461225) (lf 4362461225)) (node (lf 1062970472097464516) (lf 1004384089891045384) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855513644349823500462) (lf 6936723447322287325198) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 1080958479508570156) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 783713204902936606) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 1153037515030003762) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 8707718968091217477652) (lf 2056315) (lf 2056315))) (node (node (lf 3020234789) (lf 1144030864524427348) (lf 3020234789) (lf 3020234789)) (node (lf 69823350956063) (lf 900812292772921384) (lf 69823350956063) (lf 69823350956063)) (node (lf 761933) (lf 7674647250169005228040) (lf 761933) (lf 761933)) (node (lf 3244301) (lf 882795693897973796) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79790579942186610048679940) (lf 3228003) (lf 8781496953679609561138) (lf 79790579942186610048679940)) (node (lf 59927477723173) (lf 9371846788543219826704) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503777927) (lf 7822338321638029361206) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 828760191729549324) (lf 16040943819) (lf 16040943819))) (node (node (lf 113811198697607) (lf 918841536568459288) (lf 1062953972912685118) (lf 113811198697607)) (node (lf 11215908652483279650832) (lf 7822284261949826400280) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 131405532684431) (lf 122609505796108) (lf 131405532684431) (lf 131405532684431)) (node (lf 8657969233) (lf 7674728318260832927758) (lf 8657969233) (lf 8657969233))) (node (node (lf 31337759285257) (lf 107214061666350) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 9371810767442782191646) (lf 35737953558569) (lf 35737953558569)) (node (lf 974919) (lf 1153055659186454644) (lf 974919) (lf 974919)) (node (lf 114852675792886373586534460) (lf 7231871364596804927524) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100617059377319) (lf 7822104113566684741648) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117023) (lf 7822203208151649861676) (lf 140200686117023) (lf 140200686117023)) (node (lf 942181) (lf 9445579717244617195528) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 6936741474914936373286) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 9445579733737291612198) (lf 1335431)) (node (lf 7046766629) (lf 7527028265980833103888) (lf 7046766629) (lf 7046766629)) (node (lf 532541) (lf 8855337969871575646252) (lf 532541) (lf 532541)) (node (lf 7315726437) (lf 936826793187459084) (lf 7315726437) (lf 7315726437))) (node (node (lf 6198790635083801870468) (lf 3416479) (lf 7010609525898806263864) (lf 6198790635083801870468)) (node (lf 4228243471) (lf 7526983234382605828120) (lf 4228243471) (lf 4228243471)) (node (lf 972891882211803272) (lf 927847084676726848) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8855504637150434525356) (lf 104460584468492) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 139277) (lf 900827138461597726) (lf 9445804936808404729936) (lf 139277)) (node (lf 7852154917) (lf 9371900836136794882072) (lf 7852154917) (lf 7852154917)) (node (lf 7583965261) (lf 1004403882979688484) (lf 7583965261) (lf 7583965261)) (node (lf 8389566549) (lf 8707610881700160389140) (lf 8389566549) (lf 8389566549))) (node (node (lf 1802428) (lf 927848738507571264) (lf 1802428) (lf 1802428)) (node (lf 16845889725) (lf 6420241649148895789096) (lf 16845889725) (lf 16845889725)) (node (lf 729173) (lf 6272559592575707807752) (lf 729173) (lf 729173)) (node (lf 70927023841393) (lf 7674647265562168016932) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 8707664936990316838954) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 6715398548333900709904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140750441906360) (lf 9372026947921477763116) (lf 140750441906360) (lf 140750441906360)) (node (lf 1099008066820014244) (lf 765702099425329164) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9887652990688889487364) (lf 878294295977984016) (lf 9003074058645175894072) (lf 9887652990688889487364)) (node (lf 131404458746023) (lf 6715389545532692463640) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827885064449117683724) (lf 9371873843126332932172) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192058031) (lf 1153055653616320524) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 107213659013160) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 7527046288075924013086) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178546321) (lf 950360687853895722) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577896633) (lf 6936804515414115024916) (lf 16577896633) (lf 16577896633))) (node (node (lf 204817) (lf 1144024269602144328) (lf 204817) (lf 204817)) (node (lf 8389107757) (lf 9371729708147047514152) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 7674593206973476683784) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 7674692301558441803812) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 9003074050948594499626) (lf 13355786375)) (node (lf 24741897609229) (lf 7379562399781945344016) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172896167502018) (lf 9371900848231422787630) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960348811304) (lf 1062940778772611084) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 96216999387275) (lf 1144021517400522768) (lf 9002947960054632546364) (lf 96216999387275)) (node (lf 7583834159) (lf 9371729699350954491928) (lf 7583834159) (lf 7583834159)) (node (lf 61028331806735) (lf 950373879711924232) (lf 61028331806735) (lf 61028331806735)) (node (lf 1974385) (lf 6936741461720796839950) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 1144008874291871788) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841255) (lf 7527091324072197799966) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 116011094048828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089211) (lf 936830093333495828) (lf 2089211) (lf 2089211))) (node (node (lf 125905692598437) (lf 1144046259834699888) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216607263) (lf 9371864816135868874792) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369933) (lf 6936804508817045258248) (lf 8389369933) (lf 8389369933)) (node (lf 3293455) (lf 9445615761434799013924) (lf 3293455) (lf 3293455)))) (node (node (node (lf 84122371432583) (lf 3228009) (lf 9002866889763781591090) (lf 84122371432583)) (node (lf 130303739125925) (lf 918813497142902800) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120437257) (lf 1080963974449463350) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 97863514603532) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 1080953530968047640) (lf 9445831948510564352062) (lf 7600842263877932630150)) (node (lf 11216124835160998084624) (lf 7527172385566955733016) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 8781650092566125265038) (lf 1004407180038225934) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347153) (lf 9002947934765865107470) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715094462613) (lf 878307492667850806) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 8855337962174994251806) (lf 4362543129) (lf 4362543129)) (node (lf 1777875) (lf 738665108095467528) (lf 1777875) (lf 1777875)) (node (lf 14093889002893577470014) (lf 8781397866791225835556) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 6715398561535624495238) (lf 6198817656675055681552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819226783) (lf 7379517379178834346028) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 7674728314962298044424) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 6936777503711955402790) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90119) (lf 3408175) (lf 7674674288259443916838) (lf 90119)) (node (lf 1384489) (lf 7379409277394614468624) (lf 1384489) (lf 1384489)) (node (lf 140200551833759) (lf 819749698503360556) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990887) (lf 8781587002582412951560) (lf 1990887) (lf 1990887))) (node (node (lf 110512261111943) (lf 3244397) (lf 9002893911361545863218) (lf 110512261111943)) (node (lf 129754989961386) (lf 954842294161932304) (lf 129754989961386) (lf 129754989961386)) (node (lf 99135754527527676485861384) (lf 7822320312737077985344) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 110016382146554406048989228) (lf 1062950674377408524) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9346855575561) (lf 1144021517937393688) (lf 1153029265337155652) (lf 9346855575561)) (node (lf 16308953267) (lf 7600977376260437671960) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434573) (lf 950352989795991572) (lf 62127843434573) (lf 62127843434573)) (node (lf 140753663541456) (lf 6567779561946705330196) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 119309428007049) (lf 954863187500105782) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526455) (lf 918821193724297246) (lf 12953526455) (lf 12953526455)) (node (lf 1728711) (lf 846751500762972168) (lf 1728711) (lf 1728711)) (node (lf 141304358985919) (lf 6936741473815424745508) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1335443) (lf 3195197) (lf 8707745999584586399782) (lf 1335443)) (node (lf 101716168335525) (lf 9371702673355143708688) (lf 101716168335525) (lf 101716168335525)) (node (lf 8657575993) (lf 8855355984270085161004) (lf 8657575993) (lf 8657575993)) (node (lf 7315693637) (lf 765693303332175884) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399556) (lf 3383707) (lf 8781496956978144444472) (lf 7379454317793767399556)) (node (lf 61026049810447) (lf 6346436649659320827928) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980235) (lf 1080969472007602240) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574799) (lf 1098986069003108364) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 663569) (lf 1080953531370700830) (lf 1153055653616320616) (lf 663569)) (node (lf 3825508373) (lf 6420223629252828135454) (lf 3825508373) (lf 3825508373)) (node (lf 62127843385361) (lf 1004417077119418404) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523800631) (lf 9002776801278559600660) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228112399) (lf 105564056027200) (lf 4228112399) (lf 4228112399)) (node (lf 16845889707) (lf 7600833269868454576168) (lf 16845889707) (lf 16845889707)) (node (lf 5973286937) (lf 6567779555349635563528) (lf 5973286937) (lf 5973286937)) (node (lf 8658067569) (lf 6936804524210208047140) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 7674692304856976687146) (lf 11074183301)) (node (lf 11611234443) (lf 8855220860888101011472) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 7379562416274619760686) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 882795691481792524) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797121270329483268) (lf 864780748316999696) (lf 8707718990081450033212) (lf 9887797121270329483268)) (node (lf 1071952929991475342) (lf 7822194189957278826520) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323589) (lf 1144026463994871884) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 6125057700878335901710) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235091) (lf 864785697394393132) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 9371720695450234617886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080978823360086160) (lf 116009886089258) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17248755897) (lf 7231970434992514236436) (lf 17248755897) (lf 17248755897))) (node (node (lf 352291) (lf 112163273277516) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 7600923341861002149928) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 7010528434717234380808) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 9445579732637779984420) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 8707691962986127622194) (lf 13356032135)) (node (lf 4094009381) (lf 864770301614358544) (lf 4094009381) (lf 4094009381)) (node (lf 1630279) (lf 7527136373262611120182) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 855777391849848844) (lf 7315742763) (lf 7315742763))) (node (node (lf 96217938927759) (lf 783715955561054232) (lf 1153024867290644540) (lf 96217938927759)) (node (lf 4362444817) (lf 7822239225953552613400) (lf 4362444817) (lf 4362444817)) (node (lf 131405666967755) (lf 116009885581324) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211025) (lf 7231970431693979353102) (lf 7584211025) (lf 7584211025))) (node (node (lf 12282159251) (lf 878307492130979886) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 9371765731446508404766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 1153044112770859068) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926889492541) (lf 8781713109969049321492) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1026913085091496068) (lf 6346364587667236257808) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575583) (lf 9372026945722454507560) (lf 12953575583) (lf 12953575583)) (node (lf 2089183) (lf 9445561702846107680776) (lf 2089183) (lf 2089183)) (node (lf 3522841) (lf 9445669804630327558180) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 7010609516003201613862) (lf 1106053)) (node (lf 57727112241189) (lf 8855148803294062952464) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592317) (lf 7822284272944942678060) (lf 4362592317) (lf 4362592317)) (node (lf 1925315) (lf 1152996279988322312) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325701) (lf 3482023) (lf 9445669812326908952626) (lf 92919001325701)) (node (lf 3154468903) (lf 1143993478646038544) (lf 3154468903) (lf 3154468903)) (node (lf 119310502109321) (lf 7600977398250670227520) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873069) (lf 882808885621522444) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140973577) (lf 878296495940796446) (lf 1062963868517335120) (lf 1140973577)) (node (lf 3825623077) (lf 9371864807339775852568) (lf 3825623077) (lf 3825623077)) (node (lf 44535523123217) (lf 122605479460884) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 7231862348601457147924) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822186296669536392) (lf 1144014371850010678) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288604825) (lf 9371873817837565493278) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023647) (lf 74773770108936) (lf 2023647) (lf 2023647)) (node (lf 140204310388927) (lf 8707628904894762926116) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 872488965) (lf 3178821) (lf 8781713119864653971494) (lf 872488965)) (node (lf 101166412513444) (lf 7379472327789397770256) (lf 101166412513444) (lf 101166412513444)) (node (lf 141300197744825) (lf 8855364991469339918380) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 855765297221763084) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 3506559) (lf 9002893914660080746552) (lf 2885804043)) (node (lf 105015105904807) (lf 7527028270378879615000) (lf 105015105904807) (lf 105015105904807)) (node (lf 8634004080183119200394) (lf 7822338331533634011208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110621361578709332567834670) (lf 1153035862406725644) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 114358941237384) (lf 1144003926154002462) (lf 114358941237384) (lf 114358941237384)) (node (lf 7852236837) (lf 8855193846986918133790) (lf 7852236837) (lf 7852236837)) (node (lf 114912858316945) (lf 1153037514090479652) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023607) (lf 7010564470111323176980) (lf 2023607) (lf 2023607))) (node (node (lf 122058542669966) (lf 918844288233209928) (lf 122058542669966) (lf 122058542669966)) (node (lf 137451705696426) (lf 9371720700947792756776) (lf 137451705696426) (lf 137451705696426)) (node (lf 1777865) (lf 7674584199774221926408) (lf 1777865) (lf 1777865)) (node (lf 17249067249) (lf 828752498369429540) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1105927) (lf 3375445) (lf 9445579735936314867754) (lf 1105927)) (node (lf 8633859947400709554314) (lf 7379517363785671557136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943859833552900) (lf 8855301942174068244526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1071946878649925644) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 927848735286345744) (lf 8707746011679214305340) (lf 43433863553039)) (node (lf 4362461229) (lf 6715398552731947221016) (lf 4362461229) (lf 4362461229)) (node (lf 990906280989769924) (lf 9372026969911710318676) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773255855) (lf 7674584203072756809742) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108257235077) (lf 918841537910636588) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 7527055295275178770462) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728707) (lf 1153037514493132842) (lf 1728707) (lf 1728707)) (node (lf 135256306548920) (lf 8781496937186935144468) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1400995) (lf 113262784905294) (lf 1400995) (lf 1400995)) (node (lf 69823350956087) (lf 9371810772940340330536) (lf 69823350956087) (lf 69823350956087)) (node (lf 1126021967398977738) (lf 9445498652451324379144) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3326217) (lf 9002866882067200196644) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 7231970451485188653106) (lf 40133852274697)) (node (lf 7315365933) (lf 7822320286348798918672) (lf 7315365933) (lf 7315365933)) (node (lf 13490512007) (lf 864791192335286326) (lf 13490512007) (lf 13490512007)) (node (lf 15906726091) (lf 1062942977795899404) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955787) (lf 864780748853870616) (lf 9445804925813288452156) (lf 113810124955787)) (node (lf 7583834153) (lf 7379562404179991855128) (lf 7583834153) (lf 7583834153)) (node (lf 131405666967695) (lf 116011093688332) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194641) (lf 8781496933888400261134) (lf 7584194641) (lf 7584194641))) (node (node (lf 6715326495144419672198) (lf 1080959579020197934) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543159) (lf 7822284265248361283614) (lf 4362543159) (lf 4362543159)) (node (lf 729159) (lf 140752454680680) (lf 729159) (lf 729159)) (node (lf 114852675792889672658288700) (lf 6789149506826970382372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88859811120685952419553314) (lf 7379382255796850196496) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200686117047) (lf 7379481350381815316524) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585337443753328720) (lf 8707709954294892953608) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3309861) (lf 9445795905419894161444) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 8707709970787567370278) (lf 1597573)) (node (lf 57727112241161) (lf 6420223621556246741008) (lf 57727112241161) (lf 57727112241161)) (node (lf 8657575999) (lf 7527172396562072010796) (lf 8657575999) (lf 8657575999)) (node (lf 1597603) (lf 9445831918823750402056) (lf 1597603) (lf 1597603))) (node (node (lf 110511187435657) (lf 3219847) (lf 9003074055346641010738) (lf 110511187435657)) (node (lf 4228243495) (lf 6715326495137909162008) (lf 4228243495) (lf 4228243495)) (node (lf 936859236700815496) (lf 9371864829330008408128) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 1071960072789655564) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1140957193) (lf 878301993499017246) (lf 8781713142954398154832) (lf 1140957193)) (node (lf 4094058517) (lf 9371873814539030609944) (lf 4094058517) (lf 4094058517)) (node (lf 5436448841) (lf 1004396186398179364) (lf 5436448841) (lf 5436448841)) (node (lf 16846315699) (lf 9002749779680795328532) (lf 16846315699) (lf 16846315699))) (node (node (lf 1540244) (lf 918839888039215168) (lf 1540244) (lf 1540244)) (node (lf 864792845495894168) (lf 1080950780309930014) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023575) (lf 6936615357632695353352) (lf 2023575) (lf 2023575)) (node (lf 9445881518900173848766) (lf 6936777502612443775012) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 9445831935316424818726) (lf 2483134469)) (node (lf 1400875) (lf 8855211853688846254096) (lf 1400875) (lf 1400875)) (node (lf 1153027620231151800) (lf 954857687324721196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 1098959680723648524) (lf 16443547845) (lf 16443547845))) (node (node (lf 111062084075659) (lf 734173610343907344) (lf 1062950674377801784) (lf 111062084075659)) (node (lf 131404458746027) (lf 756688308603781144) (lf 131404458746027) (lf 131404458746027)) (node (lf 59928820162573) (lf 1144024264971616328) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090799) (lf 1153051255569743884) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422724115) (lf 864783498371137576) (lf 3422724115) (lf 3422724115)) (node (lf 11363716799950965997588) (lf 6715389548831227346974) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 132505178579145) (lf 1004410480183771174) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114783927) (lf 8707664924895688933396) (lf 17114783927) (lf 17114783927))) (node (node (lf 253969) (lf 109962102538312) (lf 253969) (lf 253969)) (node (lf 4362575917) (lf 7527055300772736909352) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 9445471630853560107016) (lf 1007709) (lf 1007709)) (node (lf 141304291786944) (lf 9445561718239270469668) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 9597689991) (lf 3490133) (lf 8707800044979138199594) (lf 9597689991)) (node (lf 3020251149) (lf 8855256889685120040976) (lf 3020251149) (lf 3020251149)) (node (lf 125908377215173) (lf 7822338317239982850094) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960349040680) (lf 846767993437601804) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 81605370723245044590043146) (lf 89619862355984) (lf 936852083566051388) (lf 81605370723245044590043146)) (node (lf 3154452497) (lf 7822203197156533583896) (lf 3154452497) (lf 3154452497)) (node (lf 1062970472298815684) (lf 1004392885984198664) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9372026984762365821102) (lf 7674593210272011567118) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2080579607) (lf 1080971124496269356) (lf 2080579607) (lf 2080579607)) (node (lf 135802505339063) (lf 9371729702649489375262) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 1153044112099770418) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523849851) (lf 9002866873271107174420) (lf 8523849851) (lf 8523849851))) (node (node (lf 6778331173) (lf 1144030866671910996) (lf 6778331173) (lf 6778331173)) (node (lf 34638307647519) (lf 9371846801737359360040) (lf 34638307647519) (lf 34638307647519)) (node (lf 1024093) (lf 8707664918298619166728) (lf 1024093) (lf 1024093)) (node (lf 3293453) (lf 8707745998485074772004) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 9002857882564526833714) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 7600977371862391160848) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486430125394151096454) (lf 8855355989767643299894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 855781789896425484) (lf 16040943787) (lf 16040943787))) (node (node (lf 113811198828687) (lf 927831143637172248) (lf 1153025966802272318) (lf 113811198828687)) (node (lf 11216124835161132335144) (lf 8855301930079440338968) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 8781650092566125297862) (lf 129756532932620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419363565) (lf 8707745986390446866446) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825410057) (lf 1144009973803499566) (lf 3825410057) (lf 3825410057)) (node (lf 35737953558553) (lf 7527172388865490616350) (lf 35737953558553) (lf 35737953558553)) (node (lf 581655) (lf 1153055659991761012) (lf 581655) (lf 581655)) (node (lf 2089087) (lf 7674593222366639472676) (lf 2089087) (lf 2089087))) (node (node (lf 127005338443943) (lf 8855121781696298680336) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292335) (lf 8855220876281263800364) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 7674701293364533772296) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 7010528451209908797478) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 8707718977986822127654) (lf 1597575)) (node (lf 57727112224777) (lf 7600815242275805528080) (lf 57727112224777) (lf 57727112224777)) (node (lf 8657575997) (lf 900814491796176940) (lf 8657575997) (lf 8657575997)) (node (lf 7852597349) (lf 1062927584632881164) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3441021) (lf 7231970454783723536440) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 7822131139562495524888) (lf 7449600047) (lf 7449600047)) (node (lf 1663051) (lf 9371873836529263165504) (lf 1663051) (lf 1663051)) (node (lf 1080994218401956012) (lf 1062953972912341004) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5435957261) (lf 918841536971112478) (lf 9445831958406169002064) (lf 5435957261)) (node (lf 7852154901) (lf 1080947481775046680) (lf 7852154901) (lf 7852154901)) (node (lf 5436448785) (lf 950362886474530852) (lf 5436448785) (lf 5436448785)) (node (lf 16443662549) (lf 9002758786880050085908) (lf 16443662549) (lf 16443662549))) (node (node (lf 14765490324) (lf 954868685058244672) (lf 14765490324) (lf 14765490324)) (node (lf 12685041835) (lf 6715389554328785485864) (lf 12685041835) (lf 12685041835)) (node (lf 5973385289) (lf 6936642379230459625480) (lf 5973385289) (lf 5973385289)) (node (lf 8658083965) (lf 8707664933691781955620) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 9445534699940041080874) (lf 4630814725)) (node (lf 10994736873683535806474) (lf 7084333429808762830864) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 565315) (lf 1144008871808827436) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 801730896981164044) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 878296495001272336) (lf 9445795916415010439224) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 7084324427007554584600) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 8855392030659290234956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735759) (lf 6051198666989325418510) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 945853788350218387) (lf 1144021519011135528) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 34638441930791) (lf 7600833264370896437278) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823360118984) (lf 950362886877184042) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17249001657) (lf 8707691946493453205524) (lf 17249001657) (lf 17249001657))) (node (node (lf 532505) (lf 927853686511222860) (lf 532505) (lf 532505)) (node (lf 1423205656265465900) (lf 7084369471799921393704) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1810643) (lf 747672311913824264) (lf 1810643) (lf 1810643)) (node (lf 3252619) (lf 846766896878944292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134610055) (lf 3473751) (lf 9445795908718429044778) (lf 10134610055)) (node (lf 59926403964965) (lf 7527136352371890192400) (lf 59926403964965) (lf 59926403964965)) (node (lf 7822338331541218279556) (lf 1080959576402952238) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960214593576) (lf 1153012772662198284) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 113809185431691) (lf 734173610880778264) (lf 9445669817824467091516) (lf 113809185431691)) (node (lf 7583686673) (lf 7084369463003828371480) (lf 7583686673) (lf 7583686673)) (node (lf 12322920481182758551622) (lf 1004417075240370184) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129856946281) (lf 6936777490517815869454) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671562903) (lf 1144021519279570988) (lf 10671562903) (lf 10671562903)) (node (lf 105015642742935) (lf 7600878300367170224158) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 122608163815484) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056435) (lf 9002947938064399990804) (lf 2056435) (lf 2056435))) (node (node (lf 125905424130181) (lf 139648916504700) (lf 125905424130181) (lf 125905424130181)) (node (lf 11732696719620923899950) (lf 8855364989270316662824) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 14832804045) (lf 7231952413996934955016) (lf 14832804045) (lf 14832804045)) (node (lf 3375385) (lf 936838889426518052) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92918464454791) (lf 3309929) (lf 9445588747533616136242) (lf 92918464454791)) (node (lf 130304812884139) (lf 9371864802941729341456) (lf 130304812884139) (lf 130304812884139)) (node (lf 57729259970569) (lf 9372026953419035902006) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 1062947375842476044) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7600842271574581174410) (lf 1080971123154092056) (lf 8707800059272789360708) (lf 7600842271574581174410)) (node (lf 1466419) (lf 7600959361861928157208) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 1004410478573158414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837136) (lf 8781713106670514438158) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 101715094462601) (lf 900819991971561526) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825541145) (lf 900806795214782494) (lf 3825541145) (lf 3825541145)) (node (lf 1827033) (lf 747672307484426248) (lf 1827033) (lf 1827033)) (node (lf 14093889002893577404478) (lf 9002758795676143108132) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 8486322024707362447522) (lf 6346391609265000529936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114325167) (lf 7527091331768779194412) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 9002893888271801679880) (lf 1990885) (lf 1990885)) (node (lf 3195179) (lf 8707664934791293583398) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548871) (lf 3440943) (lf 828753597881057318) (lf 548871)) (node (lf 2751782949) (lf 7526983229984559317008) (lf 2751782949) (lf 2751782949)) (node (lf 140200551768223) (lf 7379562415175108132908) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892547) (lf 9002947931467330224136) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 3309933) (lf 936846586007912498) (lf 84122371432581)) (node (lf 1062952877763674276) (lf 9371900831738748370960) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 110514274869385) (lf 8855337980866691924032) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824881924623630434348) (lf 1098979471933243404) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1140973581) (lf 756694358199435294) (lf 9003074065242245660740) (lf 1140973581)) (node (lf 16308920467) (lf 7822338305145354944536) (lf 16308920467) (lf 16308920467)) (node (lf 44535523155985) (lf 950357387842568212) (lf 44535523155985) (lf 44535523155985)) (node (lf 140753663525072) (lf 6789140490831622602772) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 828746454143238280) (lf 1080963977066709046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 9371864810638310735902) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023635) (lf 855758700151930888) (lf 2023635) (lf 2023635)) (node (lf 141304358953199) (lf 7010528450110397169700) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597587) (lf 3162431) (lf 936839988938145830) (lf 1597587)) (node (lf 92919941079177) (lf 6420241635954756255760) (lf 92919941079177) (lf 92919941079177)) (node (lf 1056833) (lf 918828890305691692) (lf 1056833) (lf 1056833)) (node (lf 7315693605) (lf 801722100888010764) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3408255) (lf 9002857885863061717048) (lf 1138699)) (node (lf 34637770711055) (lf 6420223625954293252120) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772278987) (lf 9372026958916594040896) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574767) (lf 1153029265336860684) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697059465) (lf 1080971123556745246) (lf 9445804952201567518828) (lf 114908697059465)) (node (lf 7852204069) (lf 6715371534432717832222) (lf 7852204069) (lf 7852204069)) (node (lf 7583965201) (lf 122606553202724) (lf 7583965201) (lf 7583965201)) (node (lf 2023667) (lf 9445498659048394145812) (lf 2023667) (lf 2023667))) (node (node (lf 105014031999119) (lf 107215269625920) (lf 105014031999119) (lf 105014031999119)) (node (lf 16845791403) (lf 7822194198753371848744) (lf 16845791403) (lf 16845791403)) (node (lf 14564368585) (lf 6789140484234552836104) (lf 14564368585) (lf 14564368585)) (node (lf 70926889525313) (lf 7010591500505180471332) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 846770195413827626) (lf 13221666949)) (node (lf 15772000427) (lf 783705508321542160) (lf 15772000427) (lf 15772000427)) (node (lf 46734412161093) (lf 7527136368864564609070) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 936838887815544844) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 878307490117713936) (lf 9445588753031174275132) (lf 1171471)) (node (lf 1071961176664260750) (lf 8855211858086892765208) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960662733) (lf 8855392031758801862734) (lf 130306960662733) (lf 130306960662733)) (node (lf 131407411798191) (lf 6936714440123032567822) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 14295408787) (lf 878307491996762156) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407757334) (lf 6715398556030482104350) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080978823225868432) (lf 1062965521945559082) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 140753999134936) (lf 7674692292762348781588) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 417827) (lf 1144026466477916236) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 7822284270745919422504) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 7674611221371986198536) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 7231979450987862016036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 8781478939281100046386) (lf 7305658333200028598407)) (node (lf 3020201997) (lf 9371810759746200797200) (lf 3020201997) (lf 3020201997)) (node (lf 5302198343) (lf 7600923349557583544374) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 882798990016725004) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124972175) (lf 878297595049787416) (lf 8781713131959281877052) (lf 113810124972175)) (node (lf 7583834157) (lf 8855256894083166552088) (lf 7583834157) (lf 7583834157)) (node (lf 114912858300559) (lf 122606955347980) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 7674692289463813898254) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546503) (lf 900827139535339566) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651826838) (lf 7379562407478526738462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 1071979319612260414) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329366077) (lf 9003074038853966594068) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1026915284114751620) (lf 6420151563962208682000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114341567) (lf 1144006672785571880) (lf 17114341567) (lf 17114341567)) (node (lf 1826975) (lf 7231970428395444469768) (lf 1826975) (lf 1826975)) (node (lf 3178789) (lf 1062939679261524004) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 7231970444888118886438) (lf 1138821)) (node (lf 3825541159) (lf 711647914283483152) (lf 3825541159) (lf 3825541159)) (node (lf 4362592313) (lf 8855301941074556616748) (lf 4362592313) (lf 4362592313)) (node (lf 1925283) (lf 9003074032256896827400) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 3252619) (lf 1062947375842918450) (lf 110511187370117)) (node (lf 4228243499) (lf 6198817661073102192664) (lf 4228243499) (lf 4228243499)) (node (lf 119311039013001) (lf 7822338327135587500096) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057823949) (lf 936852081955274764) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361898505) (lf 783715955963707422) (lf 1071971067906293840) (lf 44531361898505)) (node (lf 3825623061) (lf 7822347312344609701912) (lf 3825623061) (lf 3825623061)) (node (lf 7583965263) (lf 1153044110086504468) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 7674584206371291693076) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878684850667656) (lf 1144021519950659638) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526441) (lf 8855392005370522796062) (lf 12953526441) (lf 12953526441)) (node (lf 1826967) (lf 1062924286097981448) (lf 1826967) (lf 1826967)) (node (lf 9445881521099734106334) (lf 9002776810074652622884) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 9003074048749571244070) (lf 1409359877)) (node (lf 92919873962120) (lf 7527046280379342618640) (lf 92919873962120) (lf 92919873962120)) (node (lf 141300197728441) (lf 927836089560449068) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 882786895388639244) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3539327) (lf 9445615772429915291704) (lf 11476787339)) (node (lf 96218744414351) (lf 7600815246673852039192) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 8855355999663247949896) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 129749620686860) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13959831694) (lf 1144021518340046878) (lf 13959831694) (lf 13959831694)) (node (lf 7852236821) (lf 756691607138664478) (lf 7852236821) (lf 7852236821)) (node (lf 132505178595529) (lf 1153044111160246308) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114783987) (lf 7231925398996240449556) (lf 17114783987) (lf 17114783987))) (node (node (lf 999903581552427150) (lf 927851485340483656) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 137451571396778) (lf 6715398561528040243240) (lf 137451571396778) (lf 137451571396778)) (node (lf 14564270233) (lf 738665112659066888) (lf 14564270233) (lf 14564270233)) (node (lf 17249067201) (lf 8707691955289546227748) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 9445588743135569625130) (lf 1006706695)) (node (lf 1417261) (lf 7527091316375616405520) (lf 1417261) (lf 1417261)) (node (lf 117111747322053) (lf 864786794288775214) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720617126) (lf 1098968476816801804) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 43433863667727) (lf 954852740864573456) (lf 8781532987974186729532) (lf 43433863667727)) (node (lf 3154485265) (lf 7084333434206809341976) (lf 3154485265) (lf 3154485265)) (node (lf 1062963875027697860) (lf 1144030862041382996) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9372026984762366017742) (lf 8781388847497343172622) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14295408773) (lf 954857689941966892) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669491) (lf 7822203200455068467230) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990867) (lf 1153044111562899498) (lf 1990867) (lf 1990867)) (node (lf 140753998905528) (lf 9002857866071852417044) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 1466531) (lf 1144027568137027662) (lf 1466531) (lf 1466531)) (node (lf 35738356146207) (lf 7822320299542938452008) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810525) (lf 6789203534629336137736) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 9445588739837034741796) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926016521) (lf 3162467) (lf 7674692309255023198258) (lf 40134926016521)) (node (lf 7315234829) (lf 8855337954478412857360) (lf 7315234829) (lf 7315234829)) (node (lf 15503843527) (lf 9371810780636921724982) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 1098971775351734284) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911367) (lf 878307490654584856) (lf 9445831947411052724284) (lf 96217938911367)) (node (lf 7583637521) (lf 7527136356769936703512) (lf 7583637521) (lf 7583637521)) (node (lf 113813078204559) (lf 122608163454988) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657969257) (lf 9002857862773317533710) (lf 8657969257) (lf 8657969257))) (node (node (lf 1253401) (lf 1080971124630487086) (lf 1253401) (lf 1253401)) (node (lf 3825655849) (lf 8855301933377975222302) (lf 3825655849) (lf 3825655849)) (node (lf 974937) (lf 1099008066416705644) (lf 974937) (lf 974937)) (node (lf 114852675792889672121417788) (lf 6936723459416915230756) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88859811084653856798556166) (lf 7526956208386795044880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691307167) (lf 7527055302971760164908) (lf 106115691307167) (lf 106115691307167)) (node (lf 843877) (lf 8781496930589865377800) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 9003083054849314373668) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 8781496947082539794470) (lf 1138823)) (node (lf 3825541157) (lf 7084306408210998558736) (lf 3825541157) (lf 3825541157)) (node (lf 8657575999) (lf 7600959372857044434988) (lf 8657575999) (lf 8657575999)) (node (lf 8929278100447367282850) (lf 738668406630367244) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261177481) (lf 3375485) (lf 9445795913116475555890) (lf 110512261177481)) (node (lf 3154436111) (lf 7084261376612771282968) (lf 3154436111) (lf 3154436111)) (node (lf 972888033719779464) (lf 7822347334334842257472) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080994218402152652) (lf 1098981670956531724) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1140957193) (lf 864780749256523806) (lf 9003074071839315427408) (lf 1140957193)) (node (lf 7852236851) (lf 8855392002071987912728) (lf 7852236851) (lf 7852236851)) (node (lf 62127843418185) (lf 950357388916310052) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224480056519836713138) (lf 9445471637450629873684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1802388) (lf 918841539252813888) (lf 1802388) (lf 1802388)) (node (lf 12819341491) (lf 9372026940224896368670) (lf 12819341491) (lf 12819341491)) (node (lf 9076798002143725928598) (lf 7674485120582419595272) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9408965512754617893054) (lf 7010564478907416199204) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3375433) (lf 7231925411090868355114) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 774698309066784784) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 140750441922748) (lf 9371900847131911159852) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547813) (lf 1153002877057400844) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217674763) (lf 878288798419763216) (lf 1071957873766760504) (lf 42334217674763)) (node (lf 131403384971407) (lf 9371702677753190219800) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 7822347340931912024140) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735783) (lf 1099009158747635724) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 878307491728326696) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 7084324430306089467934) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 122606687420454) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577781943) (lf 9002812830075578630164) (lf 16577781943) (lf 16577781943))) (node (node (lf 532511) (lf 109964250021960) (lf 532511) (lf 532511)) (node (lf 8389140541) (lf 8855220874082240544808) (lf 8389140541) (lf 8389140541)) (node (lf 1007699) (lf 6789149491433807593480) (lf 1007699) (lf 1007699)) (node (lf 3187075) (lf 7010609514903689986084) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3539285) (lf 1062942977796407338) (lf 10134560903)) (node (lf 7315234859) (lf 819734305340571664) (lf 7315234859) (lf 7315234859)) (node (lf 117111478853765) (lf 7822347324439237607470) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807456308923179341512744) (lf 855775192826560524) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81605370723245044590043142) (lf 107212048400400) (lf 8707800054874742849596) (lf 81605370723245044590043142)) (node (lf 7583686697) (lf 8855220865286147522584) (lf 7583686697) (lf 7583686697)) (node (lf 1695823) (lf 950352988990685192) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 8707610878401625505806) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3691192343) (lf 94568939749420) (lf 3691192343) (lf 3691192343)) (node (lf 101717107859607) (lf 7084369466302363254814) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 1004417078461595704) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816755) (lf 9445588731040941719572) (lf 17114816755) (lf 17114816755))) (node (node (lf 88255274378863047984037892) (lf 131952335093872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 7822338313941447966760) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 9002812823478508863496) (lf 6241820749) (lf 6241820749)) (node (lf 3326221) (lf 8781532974780047196196) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869320014209030) (lf 3178857) (lf 9445579740334361378866) (lf 79791760605869320014209030)) (node (lf 59927477723149) (lf 7822338300747308433424) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646665) (lf 8855364996966898057270) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 882803388063301644) (lf 16846250155) (lf 16846250155))) (node (node (lf 6420178585566483398790) (lf 927848735823216664) (lf 9445795919713545322558) (lf 6420178585566483398790)) (node (lf 11216124825265393434640) (lf 864774699660869656) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 8191291231262545068174) (lf 140752454680588) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107217) (lf 8707800029585975410702) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84628054252196339615170568) (lf 1144021519413788718) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772715033) (lf 7600959365160463040542) (lf 31339772715033) (lf 31339772715033)) (node (lf 974871) (lf 639585914816921608) (lf 974871) (lf 974871)) (node (lf 70927023726655) (lf 747687705076613156) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 127005875364007) (lf 684626316519211024) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 783720901484331052) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 8707718961494147710984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 8707628905994274553894) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 8781505954281794551846) (lf 1204363)) (node (lf 3825541129) (lf 7822176171160722800656) (lf 3825541129) (lf 3825541129)) (node (lf 8657575997) (lf 9371846803936382615596) (lf 8657575997) (lf 8657575997)) (node (lf 7047258181) (lf 1152999578522468364) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454313395251101828) (lf 3473789) (lf 7674692312553558081592) (lf 7379454313395251101828)) (node (lf 7449468943) (lf 8855148807692109463576) (lf 7449468943) (lf 7449468943)) (node (lf 5302231115) (lf 8855392024062220468288) (lf 5302231115) (lf 5302231115)) (node (lf 1067481769849749676) (lf 1098982770468175884) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5435957261) (lf 927848736225869854) (lf 1071986461069115496) (lf 5435957261)) (node (lf 4094107685) (lf 9372026936926361485336) (lf 4094107685) (lf 4094107685)) (node (lf 62127843418129) (lf 1004406082002976804) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443547861) (lf 6789167512429386874900) (lf 16443547861) (lf 16443547861))) (node (node (lf 14765490324) (lf 954870336271843392) (lf 14765490324) (lf 14765490324)) (node (lf 16845873331) (lf 7084324435803647606824) (lf 16845873331) (lf 16845873331)) (node (lf 5973385241) (lf 7674512142180183867400) (lf 5973385241) (lf 5973385241)) (node (lf 70927023841345) (lf 8781451909986754379812) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 6936804527508742930474) (lf 10000343173)) (node (lf 11745468587) (lf 7379481334988652527632) (lf 11745468587) (lf 11745468587)) (node (lf 1614019) (lf 7084369475098456277038) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 828752495148040204) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017446539126980612) (lf 878297594512916496) (lf 9445831945212029468728) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 7379472332187444281368) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114897932) (lf 954875279510765644) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735727) (lf 6936642382528994508814) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 783720904101576748) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 7822194193255813709854) (lf 34638307680295) (lf 34638307680295)) (node (lf 941365585509941392) (lf 950363986388828202) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248985305) (lf 9002839851673342902292) (lf 17248985305) (lf 17248985305))) (node (node (lf 532497) (lf 954875282128011340) (lf 532497) (lf 532497)) (node (lf 12953559213) (lf 9371765736944066543656) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 8707610875103090622472) (lf 1810635) (lf 1810635)) (node (lf 3318163) (lf 8707709969688055742500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 9445804915917683802154) (lf 11208351879)) (node (lf 33538124898317) (lf 7600923328666862616592) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412634141899923931268) (lf 9372026949020989390894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 801734195516096524) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365063) (lf 878288798956634136) (lf 1062952873401057340) (lf 87420906365063)) (node (lf 4362444841) (lf 7379517368183718068248) (lf 4362444841) (lf 4362444841)) (node (lf 12322785372643846045710) (lf 122604674154504) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7584211053) (lf 801718805977251854) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268893319) (lf 819750800632234030) (lf 10268893319) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 7822239229252087496734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206549) (lf 1062965523153518652) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056427) (lf 9445669795834234535956) (lf 2056427) (lf 2056427))) (node (node (lf 774711505958748292) (lf 139651063988348) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 11732696719620923834398) (lf 927833890537193512) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1810645) (lf 7674674271766769500168) (lf 1810645) (lf 1810645)) (node (lf 3408153) (lf 8707800041680603316260) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110510650499207) (lf 3342697) (lf 7674728338052042227762) (lf 110510650499207)) (node (lf 130304812884133) (lf 8855364976076177129488) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 1144014369366966326) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 1098976173398310924) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7600842271574581174406) (lf 89620399226904) (lf 9002947964452679057476) (lf 7600842271574581174406)) (node (lf 7717969971) (lf 7822320290746845429784) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 1062972117136277518) (lf 1712209) (lf 1712209)) (node (lf 140753663541484) (lf 9003074035555431710734) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 101715094446217) (lf 918841538581725238) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511056563710617518104) (lf 9371846796239801221150) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777863) (lf 765686706262343688) (lf 1777863) (lf 1777863)) (node (lf 14093889002893308969022) (lf 9445480653445977653284) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 8486285992611741450374) (lf 6420178585559972954128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 7600878308063751618604) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 9445615746041636225032) (lf 1876163) (lf 1876163)) (node (lf 3244331) (lf 9002812839971183280166) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p39391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37ea07fc28b039203fc6fa88231bbe08946dd8299052e38146cb8675015e09341cc88259bd20c5c703827b1bd23804701838f0dd2106c7018de90e82382438387651949208e0e4830b061e0c446f48d9f1c0e09e4350c0450c6e079a1dec44100c213cc323847481ff0a2c0e4829d052a0a6c7028dbb1b2e19d411280af1bbe093418582791bd101360e486a11b3e0114026913103ce17f43198637225a38047018e070dd203fc41183bd05160d6c12683a3015e37d414d8d969047095c136855fa2e6371a1dec20505ea202440587b70f761fec412837f1b8e0e746f4876707790dfe332823881ff1a846cf81c9008a01340f385fd225a0cdc31b8e0701fe37a41ce83971b8e37d48d2840f1bbd03fe191840d1bbe0d246fa404d8d42367c10281c9049e01346e3837f1bbe08942ae8dbb22be380419b919f0c8244b43fd87fd0ffe181430587090e221d743db87bb0f7a381c40487f310e618740f780ff000e365c2fb86670cca3814701827f1bd20eb415f855f08360bd22afc6db0dde1b443c48e0886ff1a846cf81c906fe44b43888e07064646d21bfc04d1b8e076c12786a11b3e04e4022820519b6337419b835b233e1fec3db87cf1012208c8d9827f1bd2362c19184190156381c17a86db06fe05bc0a885610abe37ec01b80c3095e46e634b91b78cd619b42e651b3809a371c1ad919f0ff61edc40491b3236b0f0c6f451b39c06093c102841905ea46be3748e0086b7371c8af828f06b637d28d1c1930b9915768d18dc6809b1a846cf827b1c0609e46f481db049e04e4022820503920e8c1d3823f048a091c6fa840d0aba184438880291c0e01341918ddf044a36ec70082950c821ba40f791ab85ea1cde3f88893101115766f48df5081a380c0e4912d03f2381c19187671bbe08941c08dbb052a313a0fcc1c9225a37d409c804519b633742ae81f9088617342af872083f3185c01481f90c2e00a439b816b06cd15760e4912d0272011466d8cdd044a0e041a6834f070e36ec0a882950aba25942cb861708e600a2350c2050d42371c8b8824f04f209ec6f48e030642377c1128dbb1c02190430d86e9074637d414a840d05ea20343de887b0ca945c68b88ddf073a37a41978e07071246aa8d4cd8b04d645ca350c6a122d309546c546a1a2d20cdc8d491ab1c0e0ca46ef8e01046a08948af91af0c6618e43508e031bf612dc6c551b190120bda8d7c1c903ce004401580490612362c6fd860b22da12bc25b869f1c0546ae0e486370e22079c0088308a35308d4102824f2352377c1128dbb22be380432091ab1c06199430d86e904721fec8d6c7b710ee19528d5c24f04fe37a46c5832f2322381c3fd87b710121d0470486ef083a0bd28d0c41d1c1145a611a820522d246a48d08ddea353093c10283211bd209fc6c58e030156199411e87fb0f6e21dc4408e010c361ba434284af096e37ec8ca84770cb5469e1b58230a2d346946ef8321065237a48b48e06a34b08d48d1c205234308946dd915f1c0219040f687f30f761ff48cfcd8b232302ac12a8236a2d308140e486370e22079c00a802b0092362c6fd8397015609546fa828f046e1fec3fe87b70f7620243f9919d1b7608946ef8e01081e0bd48b486db0dd212bc8c8519d83da18f432191690c2e381425b86691c05466e44a87fca33307240f35197a31e1f3a8cac43f009218e422f5193887e012431c8460a3230a84701518f91261fea8c6c66f0d35204e44a8812a317005c12644d58b060d9a267c4d50b7e133a8c4c4a509a1461e00c846d02a216bc24c5185910e460e43087d4a303169c8bfc5df0acd45f63e9917b911e20c28bcc1c903bd45de0e480490c72078a8bac88f0fd5252e4a5830f0632377c6d681e703c208944a48e00a2e70e746f4517186420c3c6f4839d1ba52fbe057894b03ce17ec319824d1c060adc3748701184925265f78dbb04262e8c1458949005607746c5852522da371c15b8e050dc23094380916f8cde1a7a8b6c0ab22d245ae3db87fb046d45a63e780c297df36ec4a58bef1bf3457c14b82991b2e3814057867504991a8630c86331c06199437482390d3b1a143fd8893110114966c58d97025a042451742a18d3a17ec35040ff838a014c15081ee81fb03f400b80fe8a2736b46f4832b1b3d1436289850d1bf2145c2808a7e8a27144c6fc8a6f0a0a29aa289c513195e141c65845138a3e144c655450d8a4a14642868cb89bf329d453c850b14d1372e028864103dd37166e28293051e37e26e2cdcb053a37128b3c57d0af6459605985cca2c702c42e651618aea05da41ec88d1079457e6dd828d1b8d457606f81a8a2b70bc416c8ad69b5f084c1038daea287178c8a151598562455e33a86d28cef19dc1265155875e126e3af875d0c2d125624d857f0929454e21f85610c6a118a8a8c1c90c72079a8a7c6730ce217328a6c5af0319452e2d7818ea293219432ec89b109d196e32e85ef0cb5451e44d8864a28b178c23484a10a5213da8a1c46909f545063ad8792a27f128426546d787c60f9c5aa46d58dae180c36a513d871644ee2d8818e8323093433b86790b99061e0c88583030d44e60b181aea26f0af4101513582ae05040bb51338b22160404c8496a263183c2fd912f808a079a896c139061144ae0e081d69b1344ac01a80311b1144ae722802d1b55) (ReplayFast.packedGroup 6 0x70412882930cce08e43ff888f0fd6075c01c912d1b3d25261a58889839e00641844885815a20c23e1c34b039e181438882031c0e017c6cb88851b8e0e743e14885800e36b431581c10522094405682370ffe223c3f585128013199c31f800890e7222420687e903c20bd21eecdbb07ba457c14a83a31be90f760038dad03820f7444987e710e62212289c51303ad220600388811b5922260038dad04ca001c6d681c1110b21ec0eb88818c42380243dc0071b5a144e01a8d8a87bb36ec1ee8512904702a408480ba87bb209c3fd87f1000e36b40e0833710460d240f5863d0bde17d43218df5000200140298e051b2e21cc0eb823b0fd2371c44a8675056e202c1ce8de9081a0bd41ee86db0eea1b42439c0071b5a157e1338d8a8a2736ec0e780071b5a144c18487111c0e157c0038dad038221cc6e3839d065a37a2439c7fb0fe208e411b85f5000a07ba289c7fb027221cc0038dad0a26157e13282510abd144e0038dad038208e42894873800e36b409c87fb0fe236ec0e085f503de001441885139b8e0e7428948318382094411b48258db61a5a411c0071b5a070419b834b1b76081c0f648038b4e165a3f2c06504011f5632685968fa3011c8a947c38396001c6d68de90a260c4c1968dd31c0e0d2c388912c8ea30f0c14247498e9216043a84009847600242fb47c1901a1efe447887a8f7b046c6c547bb912a1f423dcc3ed0da11ede157805f049a180c10146a18fe2224c40482f280171ee4005469d8c661a622aec6e10ca9149639b82f88993072489744638992130c2e644198f861f921d3c5cb09a10dfe31981e5839207921adc43f08c509e6032859683f3017c0ff41e78fa2078644a880a83bf18dc026c1c903c1001e026800683bb1f0444440ff91261fc2026c1c3038a071c6dd8dc71ba601341128ddf01fe076c13c8de906420c8c20c8d9f1c0e1c441228247047e0e8c1d381f881ff070c6dd804d044a377c0e38dd3038a371c0e491711b3e01140f386371c0e0e741918de8809b07146e381c901fe0134319827b03c103fe0e38dd3038a46a46e3404d809a077c07f8e06800f072400381dd049e37e40f041dd800e0bfc6fd81c903ba18cc0f081e504fe09ec0088015005601146f48d8b1b8e367c055832f06420c547038ddf1ba61c44184833706b60d2c8cf8dbb0ff61ff43db87bb0fe646741098e0083bb001c0268e0703be03fc6e381dd1c06188c17f8dfb1c021ba46c580ab096e1a7411e42ff8392012431c81e483bf01347038e03039245dc0f081df1bf617e400680451c02362c2678d9f0dd212dc6128525063a0ca44a487011ba6377c1a5913683bb01347038e030392197c33086651c0a371c07f917703be37ec007824d1b16133c15b84b70a4903fe70181c904f237a46c58323062e0cbc6ef8dd31b3e01140f285fd0c7244b47008dfb099e0d2c1a4823f096e36ec0ee8df4809b380c0e4863703c20794008802b009201146c58dfb099e367c25b80ff009a19946e382791bd20c8418a8ddf1ba61c4418483a3047e0d2c6fa8dbb1c0207761098295176903fe8d78e02809b380c31284b7087a07243428885110e1ef43df88310faa11340a080c30156371c13c8de906420c546ef8dd30e220c243a0838b0e0e2c22003c04d1ba603fc0038ddf06160c3c18888230d4237a46cf8e071b8e093c0ec827f233e362c70187fb0cca1edc4409173235e1a1430d8e00800f01346e981dd000e09e44124007a36638041128dbb0c8203fc0268dd3040a371c2ae919f05fe1ff43dd87f303de001c4018e030c360dfa401c2251b763804320820501fe07746e3919f0ffa1eec3f981ef000e001400087ff0f7a21cc3fd87b70f9e01346e9855d05fe07640ed91b304fe37a46c58315062e367c70388031bf6454c25780c2900720243e7861f0bee197c3338e051006252c08d80be929712bc34b48038db61bd48d082f483bb46cc70082251b76190407f804d1ba60814401802b009207740228d8b1bf6367c21e861f062a37a44a58dc7234a46448b682ff0ffe12bc25b87bd1c0621cc2fb865f0d3d252e6fd861f0c82252c337869907321b6c6fa833f03da2fbe8d687f0929737ec6c58e03099e12dc4a54803a36638041128dbb0c8203fc0268dd30392079c30c86330c7218dc7018dfb1c0e10f4385837f1006371a43ac7bd0fe9200e0e481e70c7237ec3198e031b16133c25b8bef0a490dfe1bf8665100617dc3e08874a36746cc8b4d1691b8d46ce1278e01044a36ec32080ff009a374c10281c9236638148da81e70c3218cc31c86371c0637ec703826d0cc210f43858de90bee0e644388df50f760cfc3f981eca36b46cc127804d1ba607740228d8b1b3e09bc18e8e031c0e19bc34c87410e0946ce8d9824f044a36ec07f804d1ba608140e48675049a0adc15a8d971bea014c19f81eb0fe21fcc3db87bb10ee1ee48da81e7005601240228d8b1bf6367c054843d026a002a8dace01044a36ec32082050c3218cc70186e90ca946ce12781c9001e079c6fccd8b0c6609bc70140ff809a374c0e4828b01fe093c3508ddf044a37e46dd46a183920c3c1888d9f0d42381a07fc04d1ba6072407f8dc722be08946ef8e0106160c3c1888de91b3e381c022863703ce09fc6c58e030156186c3748665047a1fec3db88810d0a45ce25784b722a6)) (q (ReplayFast.packedGroup 6 0x6d45528a130b621d2c2ca872d0e561c9c0c5818f173a052c03d912d174e08045d5871b217e40d419d9098a3f724cc40e884f23f61d2c2c191f2a3f747d449951f982ba47ca8fbc53309f52e6e2f387250ef61de41e383d70d4a2e6c5d280f5035947ce2f391f2a3eb16342ca91f387ca06aa40ed1d1175a24cc1c88385154a2e7440e87990f6610b45d48bab0eaa17542d18725037606cc5098b230bce06b407280e717362e941eb850f23e31dec8f7d1c10bd920764998385173a0e4455291d1175a06ec0d98a131646179c40e83c707ae06b40728b9a903b47445d6884f12660e148f58391154a06cc5918bab0eaa2e740ab872506d61dec4548891103a0d141f283c1218e0c5c87d51ed865a3e8a8f5d1d1175a1e745d551e9868a4756448881ca3a722443f051a98e561c9c30b519f828e00a25cfc5790fba229442c4933973e46a45cf91d5173e474c5cf89311266467c0df8a12a33f179c0ae81a90356457406c919d0312021c014919f0329479e38d8ba6a3a347446cf8b9ea3cb17941f981aaa3c71d643ab8616a3c3153c3ab8716a3bf17943ad83ff0f2d477607384f68acf152c2ee8566a3b7152c2b34563889e158a8ecc5e10a5a128426651d78a96158a435c86d10d547562d891d3837a2a928e8c5e5036e06f45918aa502ba473e1ff81aaa39b179420386bf0f29029623685968147028c00680a4a39704fc0a58ba70a92166c2ad51a18d8a1b2c30b484fa3962c8c42791a1173d213e4278d9f175946864278bad0bca46844988933037a06fc5528a1302ba45740d480d9233a06528e5c84f175a46840db8b9f0f5e06cc55291c9872210ea8e3c6b10d6e185a8e2c5b1031546b6353877c87d7179c1f58e04904f16c4413515d82ce4572437c0d90351213e4278b9f10de46a28c8cdbb0ab5208641588208feb0edc3fa4dc78b5a1d3a427d1ad174e166c2a491a10e3246440ca813f0ab647146e3884ea38b21bc59181b3154a0e448d08bab0eaa1e748d78b9d07c210c28e1c66f0499470643191bf914a228a8dec725079a1dea437c86f175546ee2f381ab0756058c0b4830890df46840cd91ad174e46448d0879d0a921c642cd886f10ca226c427855b236b04fc0ca486f8b3617043aa85490e3217b443791b51146229442688970bc2155c3b484b1174521be2f3893103560eac0b1816910dd46d61e383f70ef61c945ce51ad8bbe46b28d9c14b033146be39283d90ef546b68d0819aa35306dc59151a58e4a0f346fa51a1926224cc1e08b9f037a06dc0df8aa51646284c2d8815d0bce45740d581a901b246740c480870052467e2a88397027946760a48143005146462ec8baaa31711a424c489991362262428c8510eda224444e5173890a45a6427889b1071454e2d883911109451e44888509c0f0fdc702c169035537d63aa879f0fea1dec6efc8991b8f226c4534dbb909e226c3ef4d9f8eb61ca42f287af07ce1e42442c15d031521ee8a38898904f05840c547fd8a961c7c8a786168ff7058439a83628feb1e7c3f8c7550ed91fae0ae81aa83af16a43a5403d807a075a3f2c5a70bbe15923f1c5dd089e15923eac0750f7b1fc444987c48eef19d4368455f8eb61cd43c843df839619343f2439f8e561f5211cc60f0c0601640ff4039800e36b42af803883ab21b43f140398f7a0e7c6fa8413073e37d414580091ba6001c6d681c107be365c0ea8dbb057a0abc7028dc70cce08e43fe8895101600e20eac33f040e0bcc406888f03aa1faa1efc39f1bea0a2c0048dd3000e36b40e083df1b760cfc103805305e61cdc0f543df90f6377c0048dd3000e36b41ef8e0906361d0470343df873e37d414580071b5a1fd440488930ff6209c4428dc7056238143bb81a507bd1fd614580071b5a00e601c82f283ab17bc0e087f503aa07b266dc24f0d3121ee0048dd3000e0c346d6439f873e001c01c8dac8fd707043f587f503ae00040f5439f873e371c14580071b5a070466d887b1b1602ac08d80bb0fa61f3c44788930fd61fec0eb85f10475336e8b4839f8012374c0038dad06260e646f441e183c21fa2004c0091bbe001c6d6839f1b8e0e748b9439f873e46446f4439fa31637d4147839f000e36b412880091bbe085c0e08325064e367c703887b19b6075c3f388930ff6467a66ec62f0d3d336e0038dad19b633748a951918012377c003831f1b59462e0048ddf000e36b41cb9173863e37a28a9c62d0c4e37ec701804708c6454a8b8c6490cea462c101516d8bc213328b5c60b0d31457e0b0913ca25f16540c64df98b621ca43a642a58cce0a94056823a976b03dc02e8596929705444a4c5df0335220621e84b7089921ce0e7886f8e220c22419c1cf0e2a0c22418c86110651f0e2df819a8e13073c2fe83088a2717f4305869e889711b401443dd887a15542254009800e36b4004803984363802004c0071b5a07041ee834b0f860a2c4398dc704a2220470080390e12144c3f388930ff621bc4188009015a381415e8d968a27001c6d681c10a2500e60038dad04a20a2c0e781c1225a252c6cf8e0500720af40eb8d970fce02b48b5487387ba1f0c14580071b5a0ac4156839d1c0a37d46f4826510e61b8470047c38696073c0038dad0f86252410186491c02381431086e11296371c1ce83a31bd237d4132829d10e5252e0e780071b5a) (q (ReplayFast.packedGroup 6 0x226c42048299052222a42ec82910fd20d641488348fb721843ed47cb90c21f2a3ecc8930fb117de43885f68af321742bc485b90b615e242fc85f0af107c60e181f082771c4409d834d0611158e2d385dd0ac544b62d8921ea16716bc91148278716209a3f2c54b0fc90a960e282a483f3072c0fc50b18bce4572802c64922b119de0e686769ba717948a0445b887e116a230c43f08c11c5e2a78716827b154409e41e38392078a100c1cb0401080e0e5820283ff072c0ff41fd839607f20fdc1cb03f515ae2a5856a8acb152c2b245698a9615a2256c4430959117621f845c88bf10fc22f44f78bc613da23ac44108e909360e6824c89f3178c27c44f58bc613d227dc5e309f513f62f184fc8f2f17943cb478f8bca1e3a3c9c5e50f2536b60038dac801300246e94309839e0c226f1c1cf225906a62f381a88f2317943c847958bca1e52452c3f723a1228e39791e09033179c89c45e9805246740ad8188835b025409941ab957a207492f81b303762cdc51581ab0bd617a440c8bf906ee06b240cd24324cd06b640e9269180e01c42f3915d128a2fe40d68583035203945f581fb03d240140938db6835b30443cc85a30f3a48d46098c0d0e5215243a58719226a05048c841ab835a2af40d98b37037628ac40e837d03551f862d6874c8357179c8ae8abd103a06ac3f08dc7180e01c46f147e18bce457440e89450b2a1cb439581a917f20804072900b03d22faa0d5c5e70b461eb46088c130baa1d5440c8bf90e5a05a40d581a9078e10040738beb18161aac3be88a3114a218c44b85ed0a12301c2d692450fc120663d68c1318221d542ea85a302ae495445287dd10c6225c2f68819180e01c428a926090331eb460985a3248a20640348177215f04fc0cb48198b5a13fc60885d5093216443f0d23b0766066a0d6cc0f035a1e9460841ad957a20741be8abd037628ac0d98b370bce457440e87e117f220646038071035a378e6f280a1007e010c920925d241e42ba40cc1b3166e06ec51587e117f2055c607920d0b4620742d68de3216614dc60485d30bda218c452881924e248ca6f1c1b3166e1f845fc881d243a06b23f0cc0f0bce20740b481ab080248620d6c1b3166e06ec51581571822303c90685e70b4617543da85ed10ce22443f08177027e497460482a10cfa42c46f18127243606b290ec1bb145606cc59b8c0f241a168c034926d1812174c2f688651136210490e8c10a4e3179c392920517d603941fd81aca43b01a49368c090ba616b4607920d0f6a4874937c59324ad49b629b8132a4d705a420081af8bce06ba934c7990b5a1d3c394926798261e74608526588d6165a931c5330a72302c6048467088e1202930cc0902ee04fc92e525f957a06cc59b8e070729495645188190bce055c392877b240a0f1c92a8beaa4bb17840cb525b981e30447af853718120a8433e8f68a4b3146c33e9118a4af485c6058499092e14dc22292571811485e23485310931483628792172419495e33e849f0971495607281aca4a700fc050925180320542927c4a109a149360d98b36a4970394924c3fb248f179c0d652438bca490a922c5bf0bc2477460485031815490e0b48405035549062ef814f032d48fe2ca818aa47b178c2348596a4771e643aa876d0e321d3291cc18b0b2a1d3291bc32906623e9291ac5a90f3a48ce60992318e521d3a917c18b031e05148bf486f8bce21ba916c7ad182521164368844a4572154450522981b2037c01452278a760254912c1890b261262909c509242520ee448883aa447057404a8188a4432294451877aa43f1cb41c5874ea3bb179c234853123b9487660785e7103a06ac90dc40724330b5c5f5521781ce302a90ac847106d15662a48558a427119c24152118e521d2a907cc09088e3032906c51b0a42143c6048c07228a302a905c7291825157e2f2855ea413164c0c4485590da2152423c8a5108d481e17682eb1469470e0e691c2a40b0f5c8f252038ae215bc1a345638a96158a3f1c54b0fc5480622884cea3ff1cac3a347eb87fe17943f551fd8bce1faa8fdc5e70355479e5d48862a3cb07a41a351d18bce05a40d751cf894217321b0c4890b2d0d7e1af859506c1472e0a581610b56062a8d9c5c10755381e2f38e068abf0fe42af51ad89da03f2702c5bb1c09460604a914aa2ff021c03d8028a27b152c8c04bad8a92111c2ab4bab8eaa46ba5d4c8a510312e9e2ef91b28d8b1b145d04ba388ce216645288590af12e8639787330c2d2e762f291e507e616543c84b9b8a9645fa425c88d10952c8e2c88496954b179c8e74a1387b646b2499c3e1109f0f04218481d909e24cc5d585d50f662ea43cc881d17362e741f58b23036606d45528a1302c244f4413809502962e845d38ba50e36219c8a391ca9737213c4998bab0baa47445d687550f662ea43cc91e716462e6c5d188a30b5a22945d088631749479e4278933175617548e88bad0eaa1ecc5d48799103a06cc0da91af154a284c45188a5109a218c5d28ba1012a479c0c34ba58b4214842f64ba3909e24cc5d585d523a22eb43aa87b317521e645cd88a3114a213443191fb154a168c0dd85ed1426143c290851b174a2e845d180e7228947ee5d585d5103a05740c591e78296479c8e551eb8a9e1732498c0eb0051213e8fd8b2323d6207442789310366) (ReplayFast.packedGroup 6 0x1e9460685d1174a219432e859b245a111c9058c08a45b1c6c2ab520b981a17442cd8c11246649725fcc3050e2d224e392877a8ee318e41ad457582ba06a21a3c945128e05549378893010602545158c0d0ba2166c608834702fe48cc8ce865d228e1c6c432889d0ba2166c2ba8c090a3a17b43cc879d2416371a2bac5e10a6a12940cd84d1076619ec91687710b0e16343a985cc868f49bc0aa8893012a28ac606925d18121474608808f0106026440e85af0ba2166c4138bf9248a14bc605849f036a2cdc0ae91fd0352062c063836b068e218c2f6879d0fd6304a1a3c3c71752211c26f85750ae60d1c0f483fb17d549160aa88271456302428e881d0b5e3034922849122ee0d6c2fc863504021c6c8888fe3041a40a2922c1551456147440e85d10b36164c0da8b3723fa06a40639245108e218c2f6879d1826101c16a8beaa45b05542d7922ca54f16540c7529d909621a2912c15d031d224e0aa85af181a17442cd8c11112630249129233109a19744238865253a13fc29d85ed14561e643ce81b518262cdc394815d03521d1c06387d1248a125a94ecc0902aa16bc60685d10b36126424a859108d21f4460587470a061e642f6522582aa16bc0c4815d166e489429d929ca44b05542d79224912705544a289470a6a17842d7925d0286052424c8495112600a42c2858b08d6114425292a589361732937d26f18194a760da8a2aa4df303c9378a2b0a4e17442cd8c110f4a17b4432865d113248cc92e8c090cfa4a74951c77307660652950c15f0bd14a7e2348542a53b1c6c608529ba37e211c3aa86a50ef215cc271526f82aa0254937929989fe04ca937cc0f18221e940aa80950b5e17442cd85ed10ca210432e923324de0622919c13f246506b629b81aca2e7164427e4abd888e175c8b9855882ab055451581bb15794a5e0ab837102ed4a569158768a4771c6c3b4522d9b8e48ec916529381e206a2948c52f24ed120e41d8482a51f011c0cb528d8bb20504919528b8b96134a944c04301394a1e02a809ca50b0ffc941c75b0f21029602e80a4a5031d543bc527f8b221d3a93ec5b90ef149ee25386b309e945a601f809ca29f12148b4855689e3453c27884aca4ef11a427b524588ca11a49225275894a1332931c46709bd495600382328bef19542fb8878a48b4914605520d808611726e5c62f0d3106ae25185cc82d705ac6e5415582aa13fc0d58abd241a302428a8503180e302c04b9255026148360d5920d02aa13fc4a2894724c6301c2848c0b233f04cc03e8089233d498e0d5815524b713fc92bc097026549368a48556a41b2af40aa8c0f241a49328cfc4a10bc24764268812f032e1a3c06e919f08c14956073924ca45f025c2d69216a447111c2ac922189721f76421885282ab2af40d98b37245e488c09381a902d22fe4923815500d2495460883c70b460dc41ff817718261f743aa879d0e4a4882911d255157a06cc59b90b10b4648bc4a28947182249d492d9223181a053c0a3802901b204a2911cc090baa49ec605849f24ee3024605849f0baa303c29e87a50b5a17b44318865108e210492b859308ca488c0d4525b957a48bc0d98b3724aa49d46048c110baa168c91b8c0d24f6302c92d817524fa14ec9318c071072111c90f527d9812304460782a10cfa368293dc5d50a6214cc6038c0f088e1e9493cd2730ab1496e6048c110baa135c24f925b24ef14ec603844708ce156442688530cba211c421886509ba12e42f686a30cf61e6437f525b9812304460782a10a7a19f43d2925b1e7a1d0438d8f66a4eb30442ea85a3128a251c29c8c0f0f4a17b4432865d24ea48cc60652758bc2066c92e90b10bce152c0a781470052129406c85cd0736491a92acabd027e48dc92a52738cba49c643285eca4d3058c014477b8eaa1dea90cc5ad2432125a931c53b24c6301a0aac15302aa06a459b52678c6a117a930c4a109e9497e35484e2a4ab050460641e1a256078417d5245893e137a917cabd03662cdc8588945128e48bc6069241246e051c01480d9025d48de2ef8196a46b058c09e522f957a06cc59b90b1035625144a3922f0266022404b8c07025e039c06c8c0b0052119c0b18549182217542d18e07154a1c6c5fc8c130ab6055c3928859109948ce38d855aa45f050455e52278c92080a911c0c709bd487e32e8558a43b07cc1b351518092454290dc49f09b948662c8874ca41f011c22f5207894213da902c6a707ae1dfa8fbc1f306bd478626085cca3231d5450951878e5a1d328b8c4690921457601f80430ac9456602d8596a28311648eb51398c5e18c43a391378b22124289ac0450ad1372e0b280289b5f141433e883f89721374423883e913716c491c47fd8e3a1ff244ac5ab245d224e0069186832307340c848918b5e489a447c725240922362cf913491170cbc91b488385be481a440c5e323ed00f6316803c8f6f07343db487f8c4a2202438c1cd22e121b61088dae905708546e546d787ca1b5a0f5c1c303d50c060e591368477071c18041ef838607ba0f6c1c303d907160e2823a846f071411b423d838a08f2224c43d0891113621e844c8ab715242ad45578a92155a40bc82b102d217e436885e8f93223c3e445f7912a17da005c895001520be44a882e8fd322543f44861912a220a421c88d1085216e448885a9083)))) (q (q (ReplayFast.packedGroup 6 0x4fae2459194a337199c14982f7233607129f4c05327d1079e15b824c817f0bdc0f380bea7d319049f3c29705ee1cde39b81ee8bdf17bc2fa8684a7cb20d43e64f29a7ca3ca41958f92a7cb0c541898f06a7c70fbc66453e18d561df29efc4670a12137a9eec6a90a1e13829edc1b3036e2bca1aec5950f1e1e4432482bb06ba080a658ccb1195e142465c53d9a7b20c941878f9ca7b33ebc18c90649957146c2878521195532c6281851519614f5e3348696a7ab049c2a352598f4a49629e9c05702f209c29e8c6b908de13d222cc5dd094214ac347845909951f762ce87dca79f18bc3a353cd8b4214242f653cb8b424f262ea85eca78f2bb42b18aeea78b143c35293c30ef215bc2b985ed253a13729e1c8ab115a212c43584dd0ada17b29e0c5a10a4247c29dfc66f0c6609ec34d53bd836a2a529ddc27b27414ee60a58564a76f086c10982231b4542268448fbd04ce3a42844c26b04ca39227c2c6bd0a7e1c1a138c03f0141097e12f82711cc60974720427184c63e1212fce931f7e096c824425984b2097c1388f8c84b339b412c8e4a9cf341bc73c827721112ace55981b316594ed615881fca7673eec1338e8e9f0b09d47c253b19f1e095c7f553af9c9e09bc7f553ad86363daa9d5ce5104de3fb2855d0ab061a3f3a827d04f04aa3a829d4d3a904ae09447ce53a9a07609a47c053a7a74e4ea47d083291e094ea619383251e6d4e9e8348f2906623e4a9d2c25504a238f29d1ce5f04ce3e029d0c63300990c063248300a73f4e7c28e852716114e7e4fa851b13dd4e763c987950e66478a9cdc5d30bd94e662e9851b0bd94e5e2e985150bd94e5607880ed00514e4e38384ed0dfd4e460e581c9045d4e3e02280490ac94e36303860d0da54e2e2fd86d2a713080c39986490f2d4e1e0448132a70b177c8eb53838d7a14cc38253818bbe4cd29bfc5b909b94df601f822e92634d4c91b91fb248e053c0b38930a6f717041d6537983ea193a9bbc46909da12629bac39f04054dce2c9816709ee4dc62548028a6df164c0d747e38b4e1f8a9b6c66d09591c0e12686750cde1c0a0cfc5df029e067a914d3532452491a9b5cba10f294da606d80e100514d9e044807d00514d968f186c58f221b143c95363878210da9b0c09702614d7e32b935d90ba1fba9adc049092d4d661f28436a6af160c2c98496a6ab14ec5be532b812e4caa9a9c16323f54d4618b8344a69f14ec099534d82c647ca9a5c23f05094d2631081e0a68f195c03a93458f9621f29a1c4ed0a854d064238503267f127c270533d8b961e4a934c16724d14cee1f283bf086d3326072924698b733243548c5aa67317045ce533781ea491a99ac3c103311f762eb84470fb94cce0dd8a0e902b1d643cb43338ab620541995331a23a423418d8fe4a65f45d43e9532d8d061dba995c53b09294ca6994825104ce09947315329a65238ec1358f84a65309541298e40a64f09441338e6ea64b04dc0b65251801a4942991c045264318dc8cc531f801e007c0a8531d856a1bfa98dc04706b54c6639291efa3de1dfa98bc5d70ab54c162e8855aa3db4c1498b91ed20ed4c5e18b831b1f894c167f8930521dd4c5628d91f0a62704e40a85311888e1562915d22b0fe14c3e0d98b64a61b1c4c6f1530b8e22378a984c3ab0cee0ea2983c00f049908de0568291046d4c161899098a6070f8c980c23f07594bfe2f0819a915f091c30b4821904222ba40ac85510294bf639291e9a3d222a28cdd19b10151f96234852f0931115e22b814f0fc94bee35f8794a5f30e1439692e2a5ef4a7427152f58b5a1242979c53902594bc6007809ca5df0fa421952238b3a488a976c0af00511ede05787b6a5d719d4158824c8d3b19bc34e52e989fe1c1a973c51d0a463052972c6bf1ba54b8e3d98dc6a5c31af427a52df888e432296ec595035d4b6e8f1878ea5b307cc11652d78c5e19a430b52d583e608c2969c7af24214b1639a86c925894b463ad83aaa59f17840ce52cd857a1b4a965d17d08914b2612583aca58f17842e652c587da478c3c852c38d921b0c30b52a98c62117a609c0ed0351304623a85968fbb155c3ee84be981f18d422d4c0d894a134a1a3c15f013d05561a381551817052c91b4c098eb61e5a603c46909e92fae0b0818e966f0adc8ab4a2b812a061a1a3c3471821251e29c84d0928b1c9c38b4347981204fc9548799181e0d1c6038c0d0ba2166c3ce8c130e521c6c2ad884d108e1d6c3c786bd128a1424605494582aa25144a386a30d7a1afc6058beb08ce138c06780cd166e48cc51552c18b0216540c452bf8b620e4c91f92aca57718d42304c09a5521e646078347180e30342e8859b18221e7460987290e3649746048515088e155c426884725764af63ad878ea5771a8c35e8c0b2573119c90d52ad8b620e4c3a752a9868e4aa49568c10a56f17442cd8515088e49e295ac0e300514ace1c98748a55b04fc6038c0d0ba2166c0aa92ad0ab6197443285ed09fe148c28485151456302c6048149256317848ec84a1255f118431884d0a55b1c6c60652ab81d603bc014430180be0c02954c347180e30342e8859b18224974604922d8a2a111c2f688650cba48b289fc52b227d49be3d69230a4ab11e423e9254a48b0e4c0498186a467057443790b12339482e394878e981f0d1c6038c0f1822) (q (ReplayFast.packedGroup 6 0x6dc0df89e0a8ef038403e8128a7d3084c9f453c58f424f1294dc79b253513c62df84f0957b167455e5431871e08c2658c3db286132ae6558cb0a40b1c94902546f82c606a22bbc3290aed4c0e1df9302a3231e6c8c849478bc2251a446c371111941ce2f29072a8db1744a3b53fb8c6a51ba9dac75528d94a3632493b486bb018c1ae527580ae4fea43fc5e124e907062cf928c807b070401e4871806e21fa38ac2b110e11c4e389860b0c0a1b4c38a8796a6ff1a949bf877ca6e313ec27c847126e11e4e399872f23c6471c3c948038a96200a9efc50908ce1372951c54b0bbe42b62e684f1816213c241fc49f107d36be24f85db1b5d421624f93dea0e7153422085b10e52165a833d0a31d0612dc84e438d87820e347fcc7b308750e361e092ff071a10fc9dc80150bfe079430887210c1a1a5c144894d1adf35bc7fc8323065a3eba7fcd0a321d20c9c7df438d878210fc9dc86110bfe1c84969860d004e181c00e809322be10ec21883090f660f8c368820303361784a5b8ff9297e0e3418890a31d064a8c84e438da0e641c436f838d13b13fe6303843f277218442ff872125a6183436890ad210a0c8c7fc906520ce0a6436f896ea15b0c5c18590aca97f10fc8688e97254643a2842c43f210a39fc9519094a15b10fc9dc86110bfe1c8485d90ad1d0e4a8e1c684b7138925364a68959138a1a044ec4d6fa1763fac18f90e89aa33544695831b1add274621f84430bc214e426648518e3621442ad49b3872210c24d6c5db254525562d49384871b52c44a683c5032a04fc144843f002a17fc9dc94bf03ca0e34049843108760f1c3cc915f2432066c2e78955138627244bf89ad0eaa1c949e049558cfa274495b89b2929b253433e868312a925364e1867f129952c62f094b0a97f00542ff83c5051207941c694bd87ce10c29dcc5df277152ee45394b991321fc2969c3910b624b4aa59c59b296552de30685ff0d2e178434c94b5878a066aa59c71b252952c621f844309a5443e88686df221d52be29b84cca95b4e9c79f830d1e2952ae36884fca95306cc0da88b2a94f1aa43528976a94b14eca4d486da76e21b47bb82191b79528e21f84410b5e125aa50d357229509ce0e8825f04e609623eec5190fb9527e1288269208152761c7843a937b3b941489042936326f42818515136126f64de850913594ee62d593b890d3210c434549b887e110404a85af092552662999492a92f140496f54959d0a095c7305493888611049705491802a007405093398a76026a908c43f08824bd20b6c7a10f561e9430b8799134e48444ef816d2672065a0b6c5e5087e1ca40b694898b52177c2b2416d92561c840b685b1036624020b6d48902d9523e2d4856482db15340138441003a165c3a5839102d948463d087a50db61e64908548d8b621534220872d02c2165a908c617002a009c4ef87292422052c48081bb0366235c49583f30f2a491c9f180e7271948463908151072216c4908548b87224712a44c3850e95521e0da88c6a90b06cc48c54838e5a1e527cfcf9f29063ec418990a4a9070c341858fc09f3f3e7c833831f20e552061f18436a8ff265c223899ea8fb037425484f6a8f71eb49055479a7ae1a5c335878ea8ef166c2f652958bb24a542ad54758a5e45c2a39c6a30dfd51c60f983f506cd51be2b08460a8db1e7c8de477387fa4a0a3b5c76b0b6a1dca0f3c0af0cea079aa35c1b3159151a65e68b2907b22ef2a33c1b513d5519635d86b50c2d518ea228918a8c306cc578545f836a06cc4fc4d01834a3402a2ec00d001e04024b8c97112e6185aa2dcb7103662bdaa2cc1b31555515e0e781cd075d1c5e38b8616a7cf014c9f3482b838620aaa2ac0590135514e2c7857d03115146301824ca89f4d7432a4a8f837a2a3aa26c1bd1521353e6a7825b19ed33bea268cef04ca338aa26c26704d6347aa25c7a318794fce3e587ec9a4f09549f94cdf896e3052668c7a319a1335666a8cdf0432349a66ac21b19a951263248200a88f0fa42185445836623baa21c05900aa0b12a20cb6d088e2d9aa1fc0590401199633281c499ab088c66a543d989e32a43558c9aa87706d45b854398c9207f2a1bc05f03f5317e3ce8c5ea86b31240658a3ca8671984342543187a60f6461f542f8f3a3142a16c03f013d50ae02c81fe9a6f01640fd4d11a856344410d8d36a857084c1038d26977f50ac59883d5177d50ae1ed83d7164d50a623b853c99f750a414e8cfaa853340414d8d66a84f1684642532fa65e02eaa12d183017534862098d20a8030abca004d3380a2505267dc28b053e0a6467d94011a65508e32481fea8430cf40f641f180a207c2a0fc5e30bce507602a8100a837199c0e254198dc218fc32b541780a60aa4a0a4737800a1cdaa0ac64303dd504e36d93d6a82319040f7540f978a140c5e1540d8cae502e42e87f8a813015407c54078a06286aa02d405151e06ec4fd5405836606d44f154038c9207e2a00c5e30bce02bc6acc05f02010d0e1a18d590436346a9ffc5b10e9d15de19083251f850d0e10b82211a4d0d061a1857706814ff62d685b101414fee0bc9324a7f302bc157824ca7ef00dc224917d01794fd6018912aa6bf18fc9af53f38156466a9afc62126be4fc2966c6690c921bdc27692cca7e300d489553efa32a117c9f6c0430465) (ReplayFast.packedGroup 6 0x19fc3b754f78e5a53dc3a645678b52159ab13c3db27c156b63af86b30bc6128429595ad24c156462819590a8fb14c4a3e55898eb65622b12c58306d1588e2848b00ac4317543b7561f8a22320ab0dd61b14b6149c643561d9f223fb41318e50aad71becab5561b8a46148453154718baa1fc21c3c38728e1586631a84d289f303a429684a109f1585e2e88556ac2b128429584d088b3152c2f184a10a5611628e7c5e3239d533e25094cea27f178c250852b27a244fc347868b23d5584e86e8767223158464178878ac1f01b401c560d8bc64f448f5527b90fe03da228c52b09424f442f1846924f647ac3478451227d47ae30b849b23d50fb639a83ed0f294b86250852b25c1582e29992e0ac1311a4af355f98a4257e2b03d29d279958169b48128ac07036c8ce56018a1e320aaa6c5d32a9957fe0a58186aa2b146ca8a55fd9146471a953c581254d1e4e3c98790abf7148428d8c80abf3142464c55f78a2a3112afac63106b557ce0d98aec8ad745e417f814f0ad54fee02393faa9e753cc56b82cd158d20a641487f8a4cf159493391daabe301148bc52b18a5a4ac2af7c1290266031c27f84deabdb084469955eb839e07341d455e9808a54d2af3c0e90d822202af2c69305114a962f184a108b311649e892a4abc71cd41fc8c0906d240141d855e188ce140424055df80be08028f2c15907aa4792aeec6310c5e475aaedc6310d31481e2969206abb30f6c622533f8a06033c99f55d783662bbaaeac0930265574e1e092feaba3176442855cf87da10e2ae6c86b2799572e33d826f2929497e233925eab6b0eecada55818bb25602ae4c537089e1332ae3c50315e15716097813301b6015401455c38b5e14dc24c55c18a7204caadfca8514e2111c53d52afa55e1332adec2cd05ca291aaddc093046556e629c84ceab6f17fc01454ef8a7204baa76c4a10a5a13424d6c8991359220e44194ef29da2882601c6830cfa300aadac67f0ed556ce02f80f6a573140495c515ba2b6279c16d89f4ab63113c9dc55afa4a245a2ad6c5850b9956ae22785a7089601fc24955a9889e1252ad3c69309a1562635f958889d313a42cb55a58d9a5622ad1c5db0ede16e425c55a18a761c1aacfc3c30339567639a83f91811566e318845aab330f0c0ca532d8bb60ee49965597a0fa3d5c18c8fceab2b21d43e955938cf212b2972c3fd25c956462b9921a88971104225558f8cf61daaac6c6310921562e3dd87c6ab131cd42018796ab0f1cd420192faab0b19f43b455838e6a1e3aac0c14110a145968b281908fab20ac02887d4aaff17040ce54f18a62450a282c505019e53c2abec84b10a53dae7f88f6b06324262abdc13309da04a2abcd0a706563eca794cf291f4a418c18c8f3aaaef4d5c0c44eff82223bfaaaec5f92ab952ae30384410c1a110ca55557582c20d9aab9c05501ed0fc61f892faa69f02549a74d0f9a5e343c18c8d54aae32ac403789f2aadf122c119877180921dc2ab6c45d008e06529f6c45d232a4fb2ab5c6f70f1d55a602281e4aacf0114aa0556588e2165aab1c1fb03fa018c1cf45b388da200a25fc1c9039a0a0225dc4bb0b6612faab0c75b075919b6318866d0d2d557e3378696aabb180c34b555b808a0542aacc7672241555e2c0858306c555562368085092d554e02a809aa1732c6c2238b02a16b42d437090b8a7b34f6479e8f13061a3cd2aa8c57d0b99553e2fe860b0d2d553624f85030d56552e9e1877eaa931aac066933eaa8f015406d94eaaa8b06ec50055438a064e6aaa0c63323314ad606e92b4aa7f03a4097553d848a0eb2a9dc68307761daaa9cc2ff092954de2fc81e4aa6b18dc0f254fb8df604ba89ed13d29f554ce2ef85ccaa63178c23488028f630fb43d88436aa5f08fc161552d87ce10daa95c5150a3a27b2a94c3c50329549e0da89f6aa4b1a3430b4f859f0a1bfaa91c1bb142154760da951caa431c649264a4d8a2a1474526551f837627faa8ec1b313d1546e1f39282aa331a0c05c84bca99f14bca675517a46642caa8ac5031931544e35593c2aa23039c0d4550f8376295294fc497253e1252a86c1f70c9d542e3aa91f0aa132dbc0d98af4aa0f18c498d547d88d251f2a82c0e90591540e02c809ea49b1454223924d0bd9540627c84fd08d2151aa7fc62f102b4f5c40a8696a9fb17943ad9165075953ee8ca856aa9f3145453754c58e32359e2d594c487030e044994d019a02359aa7bc5810b0651c2a7ac3c3033553ce16d82e7157153c6354933ea9df220c172881ca9db0bb4173881ca9d7051c0a78028a9d30ff43ad94e787864c02a72c4410a9a165aa71c1c114c153869dc85ab24ce5312950c5832541537e75d831b1d014ec69d8826904a2416aa6ec26f04aa414209ec15b027948fe2c0923e80cf057c03354db8b82065aa6cce3304d23882a6bc1cf03960d92a6ac12f0df20b1a904c57f2411534e210841b2151426e21084130836426aa68c1b7037e283a03cc1bf036e282a03bc077000201e2a67c6c1180d26364c7898d233953360b0809329970e1c0c7521d88061cd40b083872439532648989150051531e0af8083031153160a58b9aa9870fec8fd527781d214c493b472f8e6a1cbc184440182d210048fd53618a764d82988c5d7262153060b38137005152fe30481cb039a183c36782c2a96f))) (q (ReplayFast.packedGroup 6 0x406a79dc59d252935beaac912491173cec4459578950f0cb47c94a85862e41a2541ca8306220c9c7ca4a839f4a0c6c8314a7787c2378a536c447229d1ace3598c0694c314eca9c886c94a701ec04a817d1821290e27980fc94670e848b246af85321aba50fc847237e486c2b98778941705841b149f3870624ca21ad6e314c2367c54396ef2dc629841e081952dc6298453b89f3072224cc21a48cf8bf21c843a64435adc6298453b89f3078247e450583911b3e2a1c529872507b22a1444988a923aa233c21a83e314862344a4e8a1e91a30dbc8f248cf94a65b8c5308d9f150e0f0453b89f3150a47e450583d91126229c44c85d50eaa1c941c888d1119e1ecc54193c12c5229b4519914b233a09140cd85c10bc20ebc142954f1bc529deb718a6111a2233c0b796f52dee5be498f8a850366282c2f383e52d1647ec9a691f50b7a17848d994c1061229dc4398045007e1814b7d87b31506553c33e8d6f071e5b544368a1eadf75b8c9ac8a60adf30654b7bd6e307822982b7ac1b31c0e282ab79c3ef086d5bc61f7843087d30fa421c56ef8f3a2a12b75c6ab093e4f0c9f0563383e64b64b198230adc75bbcb718a87081601e40de8e0713e647f4b75815d20e95bbe03c81bd13e65bb60ae94c2adc706dc50587eb2dc55bae5298a4307921e8c5428893114e22642ea88d1119e01e40ae85b10fea1c6416982cd143e28cc1c983c3110a063c3a6814902860154393872b00520c24b60824503b64552b74c4e110c55b9e1fb91fcadcb0fec1d5514b82be020c8a556e3837a27ca96ed2dd0f2d5b863478616adbf457493356dd8eaa1e6c3bc56db82d247eab6cc2f5101a21d4a0b56d787c60932b20c789057e1b52ab8d5712c8201c40358a6caae355c457f56d58b060d5c03156d38d26133a031c3df0402018c2cb5075835210227d0c17f03293cde7d090752da60cb41898f369f435b547d08fc3063a3e527d0c315065e3e82b6acf051e120c5c78a56d3a0ea3cac18d8f4ea0eb0cc4195831920e9097e00b800f0135096612f825904ee098471d53f380664fcc03a56d183de00140e255ab8a6e115c3f1844f10fe051cad594eaa66f0fbc99b537fa37e211c35284e1034a4dfab5ac65d2d6952de09381a8868f062c1a38186a703052c9c0546794ba06dc5034f419e820c9418c906a9e833d041868f38a53f5b2c94f8546a0ef52dca338a969ea33d4483b8f17062a3e8a83bc32b06263ce27a8cfc51ea20c6483b56cf9be611f486956cd88d6125ab65c5ad0a8d5b2600c801f01f55b1e37086e9224d5b1600796c4ad230f8cb4856c5815e593a9f9d3f300795b0e3539682ad8308cc11696bf80b2080ab5ec3ff2506374c2ca81e7035d4f9630f847d00ee4f9422456bb86fe0a148bc56b9914256de435946ca1eb0724adb81e4a047408c10990f4ad6f1b943709112ad6b42bc98856b38bc21142b58c04f005a041403a56978c3e20ac224882f0fe55936b4b964ca843083ca105069ad623e8483a831f20d15ac6b588fc3061a429ab58c30b06263ecab57cb65036a2962b56c1b514695aae0da89269aa758d46a956a982920652270c847237e1382b53d1fd033210a44425591a37e211c35595910ef15a96337866b07595a8e00b81fe8e9716c43a556a1a91e1c82b4fc21b27e15a76029829703dd5a6e02c822701415a667d682131ed93c1e783831d1f655a5e134826504ce3a4ab26d69704da5932b4bce4b04d63efab4ac39f18215a4ea3286fead230efc21845298a5245c2b47c7250f4647c285cd0b916195a362a5968caa6348f4a98968d8a9e1c82b45c3c103351cd639a879689c3138c270857324f95a26181834b0052076411756878b2606a2b42c38323015a0e1eb81e9203d59ee1a8967aad0300b430d84b72cff11f4224567d84f65502b3dc2b9044a07eab3cc05d00c2165c0c185a924a13cee79d8f3f065a3c1ab3bc39127fd59d639487ad255959ce2ec96718e3621442b78df48cf319e4126566f83662ae2b36c1b702a959ae0738bf0acd3313c3d28c4caccf31ac3d28c6cac2f25e4982c1610e5a4c12a6bc79d18d94c161c594d6999f4c143d187a9199d4c16650879d194532d665a879d0f52322a8a0c71f0b52450289cc5ad22712fe62cd93048e63166cb0b466d8e622fe2261c4c30cd94c462ce9310a98f16bca63519f8a5a467a9e0c7a127814dce0b19372a29f16748a751bbabd646ea26ac4d50e9d576eaed84cc87e31ca43d783f0a2e745cc3ca56658e0a131437f56638e221c8293fc57f24fd4bbe1c292eeacc30eac1d782b30811597e02184610c6a1d32b2ec86327991d46349823f0ea1596e66587ab194132d664487a3196959661bd837118d9595e1fe8c08acab1afca3d56538c6e1c82b28c3890e9953de1c494f6ac9f0a141bf8280ac530eecb14564d84de3902b25c72b0e9d592638d95b4ac8f17542cd8850a97352e44325645804e00540a856438272556ab20ca1f00da2f3ab1fc1f5046158f61cb8366ac7718bc39056398ed20c8c3b756378eaa1dba26ec6a309b9386e08b8e1aac6b15442a78308ac67010499044f98d9a13e2900c53724014dfe3bf857326fd58c63d6855eac5f092405a562dac5a32a43d28ca6ac5b1e843ce8ca4ac031e7457b437786ee223aafcd6012bf2321ab00c5212c0158ae296812cac53) (q (ReplayFast.packedGroup 6 0x4446ca4c399c7e094473044df88ce111c24f95e1242a137a5d9cc39154e01b45d94c3980d601bc5684c358f66472260ec71b17f120de38d83328af3119c2a4844710b215e441b884b2bdd25060ae9510927f166c8f8413b87ca04ec49f924b128248a40079353066e0f0460e8c2fa61209343058308983b0f04b7e413b903a0cdc14583e52e6e5d0460e87af03d20dbc16b9003085e4034145944b23e6491c4ab80d926120bf409d8341204247543b388a9203a224cb528c3b049a1bd47fa8293203d309e3898308983b5d043d7974107ae20743d982d71875254e02080a0927f20744a991f30b2a072c40e944b24964a141f2893f12b60f5c81149538c1e072c30487b30f5e254c4ad924b07ca24fc36896c2980b0574b8a4bf7a79a119c97b4b438a1e1a94b744ac987ae553251bc537025d255e51b8c0512ae2b245fb8b43037a0fac0aa4bf792ae51aa51bc95715925cd44ab8ac9037a06ec0aa8a3717ee367c61e4bf7a7c62fdc39283d727c62fdca2595d307ca491c61380e72a9a30ba4abcc1d16865dcc4ab81bf146d30764ab976892b31ecc896495792ae3074bab815528960e446058c351136574c613489b8ba21684a90889a92af5d5c0aa839128965d5c0aa85af012a256409f8c0b186a255c5a192a7242e30bc9718c390a1e51b443188650cba2fe438c92d326fe30f24acc0952eae05541c8818692af5d5c0aa815d12b2255c919948aaeaf25644ab9757187a06dc5a1815d249620f4b73951117ee309c6028c2f0e4a2622babc7eb2ead5de62d48b9aaeef0264b535695880e3322924c0f5249157beaf080692bdd0d769c7932084f30d7413c9694a5cf4b9c517851514595dd62a885ccaee747e40aa57618bb25d82bb8c15f031d453639587272ea944ce2ca913301321f448a657558e0e4b5c382551b87ca10e21bbc15706ed512ebaa944b02aa546c3cc976f878210eabb6c1bb144d5dae05496f6aeb706cc562406788e2019abaad75b1b3e05543cc87292a364ffcbaa5769836a28dab3fc0332cfd4ba633d92e8aecf1c84bb2c5a90e9d5d8e10d9006aec316742ad575f8cba2fe2baec53709a15cb639493feaa371e64b9687290ee65cb4a8d8bf72eb71ea4ba857598bca50e4ab197338b92482aa8dd72d0e525ccc40e87992a360b4c0aa5757836e2d0abaac1bd15915d4e3cc8c76aea3367c0aa574f8b82066aba6c2bb28715d2e1a89438ae9300fc0a85747808e1172b96d72d28960552ba2c17f0fa2125aba1c1b315755cb61c8972d15961e74564572dae865cb4ba1879d2e695d0e3cc974187ca4d8a22cc5dd08b15cfe1e09480ae7b177cb45573b87de24c2b9cc18302f6165ab9bd437248d36ee6dd81768ad7077c2b5573583662d0ab99c38f072605540de9732a8971ea4a25573382aa1ea45645731828231e2b97c5090a063052b96c1b316895cae9e7869ea92f11dcacd9496ae53013c23e8075268a196aa06c2152819196642e8658a81b190423e80330c4a5a5c415868128190f7601d83dcae4f015c0be809aae4b122cb89809cae4719045f7572180864aa2b8fc60b0c5e1c842ef91b6ae3b16443a3571b8e8e1cb43938308ae3312cc5345611ac22196ab8bc47701395c5604996a6870f05841c35713a9c21172b88c72d07121d3a63ccc79262149ae072926aae1f49a42cb56a78b625a9aaf7c467093e57ba25dc0b90d0612eab86c09302515c2e0ae9072aa33127ca8c56e9add251b2b53c393031d543e3948746a96f16c499ec7290f5a1d1a901c77b0a3a22a48f891d5240549f632e8730a2e7177c0a585ab2d4d31f69e686ab10c6211c8df8c7ba4fa4f7a63cc84d108e4ae263bc729250531d6394928498e34cf48b94c6b8a4647c25b0c15d296d2b9e1378dec94ab1c7438f91a093131e8c1e8954c90a7214c63d48518bb2167442849878ce612b2429cc7710a631ac4c389890baa06dc0de81bf16c22b9c52a9517107a302c6388c7518f216849164c7790a61ea4635485390a62b9c5ce81b316c12e764298ae7130e26241f28c770f3231ec3ce8c7d173a374c3ab87592a1e47ec2ca8583248e4f8c91480e724821b4cb84c5f90e421d1a63bc85315ce543c1e083e5248e214c57385a325fe039c4a48c7518ee31e42e985030bda31ecb83c8652e0b19740e056eb8b5a48f2a5ac5d30a065baa429d1f916c2214c0da8a54a4e31784a5a4853aba60e442d8968b0bbe31ec63c871b10a631e42cd8c750ba649346388095230228ac2c9813f262e126432e84ff24e14586950818e90a731ec3ce8d9f18f920f62f09233032d120622385152622214c42b883d0832458424057038b5a1262b80c4ed0da95bfe2f094f4adfb4dec0cd56fb839e072c1af567f8c3e59fab7cc75b07fe0eb2b7bc11501755b46321866705465b425f7cbef03dd3bce709912308fa442a6cbcd9708fa3bca6c4c0331b115bd6876904d0546406a9b7c40701ea1e5c2e5936f09f95bbe3ce8a66adc74aac1599352adab017c15781faa527057c949489ba56e04fc44d55a3861a4252abcc5db0b3a111c2ab8853228e0654421889d0766568aa16c0592859556609f95d0aa7305240cb488391060554a9c8bc905d2285aa9cc2e105c6298aa60c0b101f545f68be80c2a3eb057c8ac51e5840205f41cf50638b2e3e96244805b08e908268548fc50412) (ReplayFast.packedGroup 6 0x234e3d9838507c210e20d1c1b70366227c0d190731355068e48f81b3036e23242bc86ab0345232694d89928af3265c97b88f28347168423381b30af21ecc46488d310c6211c84281a31c3a5cfc4b04e1da37e1c948d785b710b115e62d081b7036610fc477897b277205643928579133d212648f889f109206dc70e8993132e168495c884710c65b0caa14e1d836641cc70e929ba5ee23c2839d2f7120938760d988c911a6218c42391bf09c24f7c0d285b90ef9234e2d0939b27962712464c79d11774bdc4804849923e247448d892f0ba64ae4423886310924f3225cc91f04161a8c25c891d1236174c95c884710c64f34b7e8d9f125e21263ce892a897312e40db88bb132d12e648f85d30416127c35189b1087e06cc0db88bb132623bc2d092b927722124423899f28fe210432e886309721cc42f68761134d22ee30686070f66367cb9f86d881970e1c1058023003a22ec46480f911a6032c70e8d9f036a3c1a70ec6a3041614440da891d125624bc3ce8755143d032e83980cb036a24bc44fc7290f5a4af2421c15529d226aa065c0cb036a1d543ce85110c1a17fc48e8a1f0d562444981890d0d3e1a0c05c8e1c8197144406594af123a24ac3b985d3125e1e743aa929b143e1a8c981890d2a321a0c05c88431d6a227c3d9932d1231287e2e9849f2786287c3bc88630ade17b294dc0cb12561e74a5785110c1a17fc34f929b260708fc16383e31e0d4a6e37b86f502123ab2469c8d30a86007401180f9041622ec288860d0bfe1a5c94d8ef72d5606d4963c91d0cfa24aa94dc0cb1e0f06fc48c48d38a86007401180f9041622ec30686071b3e1b3c46980cb123a249c77cc92f1a03172449548d38bfe183434b85111dee3be436f96aa91930e1c45d88c911a647e478348d3870e23244d38387037e22ea464c8c91176082cb4781bb037e23f447988ef0b92367c48248c99176008c00e88c9037606fcb2288ee919716b424b48c9804600741f283c1248e5bcc07d48bd877e4d2a45dd4ad119622ec46988bd1b3e236c3d9820b0a0610fc45b94a911ae0f049dc879d0eaa520421a946d117e564443148bd918e52b492648bb8416232c46b85c911b6367c463929b249917262e9849f0eaa4f121c3d2c72962235ca589769070e493446343878baa52c4bb488b70416367c46d879d0eaa528c46183e11192218c43291bf1132589c45f94a902c25234220872d0b6217246cf88db0eaa00542ff8387260622ec0f288bd2c52074c46987b31a5d2326a5888db003a008cbb480f9116e082c3068607279a06cc46488b32422523436788d30d4a3402a51c79d0baa10fc5d588ad10d606cc9e688b3119248449dc94a328da10d2bb4d4b1295b235c94dc023003a59142ea820b00460074a5688b3118e168c6cf83e511b6491c1e0879d018e03ecb7994a311a617b494d8862a58f52c4011801d036a06ec0df92c711be23bcb7f83e50782238c92380fb2de60ba447e56f38f665bca963d4b100460074963964512314b1eb7f843f27724b1c2f091f9266a24bc491890d027e24ac3ce87550776591a63dc72518f51dce39487ad0ee552be06594aeaeaf1a943928778a42314d49084c7b8d4a31eab9bc91f12dd523e2ee948eae6b1ca43b956fd92561ea448c498b93161e744c756d38e525a949c691dead875b0c3d187a913bd5b0e4d3879d13555a9639487ad250952c630685ff13a252c4b7f8698a58f1d6c2f284430a9a4b1ab47c023003a59162ba96ed01f557be4329542aa432714a5a89dea95f033448854ad837a4e9aa51c5110a1e234a9d3c1bf11654c260de88fca5ab3fb475a825b20b94b4e4e888f2a49b06dc0df88b6a3e703942ba51d1836e24728e6c5392da545b61e391fc880b10148e85073836a24aa5cec3eb17393ece2cd924c9e0f06ec480493992724e9c188831b1e0d3cfe21f84430bc252ba1f4c38507d109ce28496e884b309cc12c4f1da3e63e1c12a8e42950f41a478e8a8715053c7683483231505273e04c94a2939b1ecc95649cb8e3646924cdc1bf0869260e07d81a8923f14ec90848f787124b52466c7290f5a4732105c8cd11ee082c0de899a919b082c4cd88cd139e41cc0ae891e919b27342d8820b133623344c1872d2a42247a466c755087e4ee44e585d10b36082c4cd8443079a5a3c0df84ff119a45b4969491f836e247a49cd3a7295a0c3c18c8fb28417082c4c183852e7a24e4b22838d07d63c7249cc20b130624e441388f6927317fc308973d0e42272c4e6871b002a050449c8f152a52466278ed309123d24e61058983070a5cf44e589cd0e3617fc308872102823cfc18f83c11e9d082eb9e89cb002a184401386070bfe007419b95ef11ee05440a0859f06e22734390871b03823cfc42b838f083224e410081e5252e3c741058f14abdf0e44011801d071a57bc48f815d23fa06a41f780faabdf06cc0da88f7071a2332a92c72d2a43179c0b494e4a8d704fc4135309836a233297bc39107194b4e27f949b136117262e485c50b2d484e2d09212a42b022c09951f384ce094473251d98cde4fe2811c3c10751408664e86a918a1407e2ff860d0d2d4076348952487bb187423e83dc9b5f119c2238daea01b18dcb315003845654d27fac2a10cd21a642fc863123b21b4a730c1bb086936ee2ce8dbb262130f6a9a87469877))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c69c50278b7a065a804c04f021a01d269fc5870af61d3269ec31f064e0c3469e8d4b1a720e5c69f8e291a8e339413a83c3078210440aa50078b7a066a801c57b2aa102f63dd80bc9f67136c7c6d4171eef1fdc3ed80d29e9f094c7494f3f849e095c2648e249dfb572ca4a82552081392e725826704de09547c64e4b9c76392c1288e6c9c77095c1348e3a9a53099c1378d289df34654af491d69ceb0c9cad14e358b3e4a52714c62f2d1938762fc85fb0da132be2918527195d36f62a595329b6f007401180f6975b16745d64a878bc24aba3c6c5910f1a13d2542ca851d4e440425a910889df178c2c284ef0b992a16542911909663ad2542c4b1096e3ab2445c0af01ed15de4458db70aee3c241938f4e95072a145419068950b2a145434db7911615dc18f83231e2936be23b92a89b131cb4394840898730e942e64965805a046403a48e79872099c12a8f82917f22fc6c488e712c9244609f92b691cf032c0de81b711ce25044884d899b12244445f81b325ee239a6c4c8bf0ade032a45fc8bf1b1206ec0da88e723f224426c4c8bf037e259225cc39309713406019969698fb00cc9f246a98bb61aa2638c7b3293929fe133969e93bf1bbcb6349db9e7e56aa4e8c5d31f6502b612b80ac8d3b09ec34e49cf85765d2a359c0691b11129e25386b293970104b4d49c9a956032a278c5c709e127160209002938702ccac94679816619e24ddc5dd228126dea4980ca93635264065498f85b20b3c0aa498b93a2467a4bfc75b2bc50fb696283ec92ef55bc9f649738bae488a4b7c79d28e125a62ee95c892cf1cac9ff49618bf218143959766927b1ecc383466d8eba19b249dc5e10bbe0d6a332c2bd280502b614880ad0cc924de7cb82671ce924ae18c831d1fe12426484820704263f72484d02704363dd247ec8fd1212088410f8dbc921323f46db8223200d23f6107821104263782475c8eb040e083cb4c48eb91d6085cbb148eb9eda08847bb48d38bce17342c491fa919319bc66e48bb9e2e3884789826f2895216e2818a7e9093182c2fd8720908702bc92348399c5238d41888e268f033fb47b48319212d189e31393f48d53141ca8c45b78b5e023c0c445b58b6a40b414f8ed68b6b0a6414b8efc8af328943ce8a228ae711dc23a456f87ca15b6073924689c3101c36680f518e24dbc3c092dc897316c49124439a3be1654552420b8bb2082a1c3c7b3086d0dce3d9948084170edc4e541a381723aa2065c3870196068c25c843909c2082cb52891f1376168420585d3087e06f448293b913aa5b0c91689de841712e42b684e10416183430389db0d9e492ca5389770c2218542ff860d0c0e05b42f3801d1c0e263c10181bd120a16c40ae8c0529ca24f41b981e920121cf481944e18416127c30686110c2a181c2ff84e10ada276c4d5816d23f20f949f19247120a25dc06385a327ba4a749cc456da4965b4a270d6a513560f943d9936288731dd41c380cb034612e410584e10ada10e4703898a8adb1e74355924b12e510e619b879d0c1a181c3cc8775003a492c36c820312e65b0c1f2968312760e3c21c44e18a06174c24f84e10ae61c94aa5872509c215b428185d30d4a15e42d181570bda47c443185b710b2119c925856e8af313842b685790b42119c28185d30bda47c443188670b6e211c842885b018e054c2ba81af07f6239a2bcc5792dda23f448f88f08af3239c4b794a512cd15ce2b68e0724962582270c3c70ada140c2e9924b248e47f447380c70b4617b4431884709c24214352856fae6e259a2b6c5030ba61aac50f875509c6553463e83c707ae491c06384e110c626dcaa185ad0b4654948fe88ea89c7140c2e9856f0ae617b494e921a8973082c2bc8e07249625fcb69896913921aac1eb87250b6a12e43bf88ab115a212c43585ed0ada168c27188f3018e15d22dac79d138915e6105850f1362247c4e144b98b6a1754a9041a381960e1c0d184b90d5206cc0db85788d5317fc30683870196068c45d88390e521dd410584b91b3e1a5c35496570d462324424843f036e210c9dc899f1b5e264c4e782e3126d23266cf88c88d53367c1058023003a04049c686a9119306dc4d346a98cfa06dc4b280cf0d523bf245dc8390972367c0db89a2907312e441c81b7134606cc97b88fc91370f8c42748398c1a181c1058503097210fc30886150bfe05b441c81b3036e23bc4d593b926fe267c431946c909306dca224839897220e40d990729073082c2e481b3117512e6105891d124e12e4493891d04162464424889b125e1ca441c96570d52244244dcd01124d20e64248027002a007401188392992082c48e8503124e183430385ff0e52595c34b92c71222080c88a902d0a7a06f40f488df139e2422424c60d0c0e249c36786d30eb60ff4a7382e7121920e63068607124e082c48e88391232226c36785e51091226eace8ef8909352340de88de9073249c10584b99b3e3be20d1c0cb070e082c48f89b1097221240d1891d113e24bc3558911123e246c00a80270046007441c94c9113624643d9973e91371c942d085d30f460f348f88755125520e648f891b087e234c48c81bd0f46237c1c593b91136248a0d1c20b070e032c48f89b10972212421f81b3036e15e446485a10346234c477948d2772457c2dd899f28fe01a4b5a88392bc1) (ReplayFast.packedGroup 6 0x42629d2d5ed1c4138f671e826f1f3942fea4c8fb5063642fa9d1d3a527455e0ebc188e6af0b50dc69b8128af070c341888f8eaf033acc18e8e7cad035914b40577f8426352614b85251a914d1e0288641268d5df630e8beeaef7412c14f8edaae5300ccb94546588865192bb9c5bf01695da635d86b902011f063e082f89fe7467c7f95763aec641341358e70aec709541298e989bcb36341614217842e3ed410f8db4842f086410b8de4ae971f6c40757378882110c27a80ca9d0b5cdc135826d1d095cde741826f21455c766c68704ad8f110422180cb0a665b1ab7ec22b08755b1eb6384f4ada715fcb8e56c783ce1b0433c84f6ad371bfc38a822c975b175c5d64c17ae5e308428a8c16a8cb1104b4d80ca97af14945eb4e599cb209941358e509cb33a641338fc49b1b1b0406594649afb35f410982111b1935f66be82231cb13d3eb6396d304aa3d3ab69d6c7209209ac73656c784da09bc12b8e62ad570a5c7f9569fa2f20104094569b8a6613dab4cc0412a813e4e7c9826920c95a5e9559246ad1f1e849cc568580824c843a45683862239bab40cf2304de3892737ce6f04de416ab34c2571d65591612a82571c65475eaa08efc86bb0d748eb549f84a2099c7384f83a93e3e0a7c7ce4f04aa3e3a7c1cf8304ae3eba9e2d5e104ae3c4a7a0cf41278a3c5a695c26f1a55590604c8232ac53394412a8f90ac4f09bc7d74ceb99d6099c68d55ed84aa3c0aaf1c04122f1578679182691e05576e12a8e36ab97127c4b955c9871e08ca70dc123021a386aad5ce9d04d2390a9d5d3ab04d2099c75a47338d961cccb2b55a38e52371aacac39f2855564eaf48748ab23219432e91b517f155be5108a1b0cfa288a419c3a910660eb2834c7290f212efe3d28be6975f2efc8348baeaaa3021c0c34fad843e08647d6554ba4ba0524958553388be15a2a92c5af242d54869209228aa331974af754e58baa1e94b1454af82ba0622a56c75b076152ae17382df176d526618683111fe141de83b81bb293152a62d6933ca94f1ecc3a4914d0e9d52961c78748a94719f43d3876aa93341dc0de81b3140552561ff92d0a8670adc02a84ed024e520236ec6dd2865524e31280370891520605780fa9a670e546e34c5398a60f441e98b4a98a7314c1e78b7e8f7b01cc3de8d32817b02f43e354718c420874895544582e201caa10c1b716f51f5601687d4a8375a343a34717839a0e8c38b54038b52165a9fad5e903294fb675681151c114156b3487a90f5631727efd0551d52096c7ef536581961b4c9b286ce84ff18cc13f84c8a6d70abc09447598eae1d648d0936aa7cb37c46f987611bd9471e3ab8759238e4daa9e2cfb5061e3e8a911d5e924454e362d4938c9b6f110406589b11b6e1af427e538d8e3e1d1a9b7c87b0ed14c0e2c1874e8907120c43352f78022027a96ec1612d094b5e140932928952fbe0298641052e2fba963c63723c54b168bf8188a53729543a09482a45b191c23a52258b3e0cca911c2ff0c6e5a828a0c633045d41ceaed82a08ff70e2c3fd4f4382823d0a834cbbb07b22c925ebc29917ad356e084829f05ed31f614c8c7c9a9718946a3c6df0cc212dc3424d459a3a086c6ad4d418c920ac4a154d3f8426352269dc2132b2a352269cc2970d4134c614a94209a2713b437c96408abb18fc30e82210ab934161a882b9286d33e632482bb040533962a7854d25ad335e113942a98fb083c19d8bd78c8607b2400c5ef284a20022f7c2932835063667c8d13031a01042e3854f0a9615442de8d450bde35046728bcf1a9631f4819822b1a0a0dfc2aa8d4709a612dc5eb8213063a34c469c834b061131f667c8d131a7e2f3e2a7854b2ca517be2a58cf91a26464c0c6848b0ee2401c2e385bd09a209fc8a8418da00e33e46898cd7031a34ec2f7816f1a8a2f3c111827f19ca351c08b8c7d1a820e4c17f4c7d896e31f266fc8350fae03122f7ccf91a26401c66b8d450446339408b8bcf049e09fc6a3861b0dd2337c6a0847d2d0212dc418888710fa17bc32b4cdf99f2344c2e3854b0aa216f43b89193009213440a885350a6e34144fa814108692f3e6a28cf91a26335c2c2857b22a2350424b847d19be38a4ab38d4b179e341266fcd4119ca171c2de8d4709a609bc66f4bcf99ae33e4689818d1a7645446a0847d0446152c2aa83dd179e3064416838f044a03fc6428d31059a20aa0c6cce51a8a335c67c8d13200e0dac8348d0502e615ec2c4818d0a96161408b90730ee2464c8a8849904fe14d429b8d470dd227d2839ccd7022e351467c8d1306d641a46828173043e350463e84b71a8e0ca47148d4aa0d3152c2a885890af601140c781509a9b18dc3a64d498c825a726a1c0432be934f6310820d0c82195a67ccd3d1a7633e4819902699f3335c67c8d430062086483487ef10ba45046a24cf999ae33e48398d4499f3335c018821920d21fb43e5900919f2339408b807500a234c46a28d4d049e07446728283259a3524370935ea0e735340e890730505486e03a91df800a02ea8cfc2992bd9450610c86f108fe196a839c54b08ee11f46a084c52b3541a66a6824f225618846a250338a961544816c17f2e91340623e8d009a9b34f469d902d1a9638a46a3826928961d046a6502da05a099c672502d9a7a34ec2a785511a8a086c40e83890612)) (q (ReplayFast.packedGroup 6 0x5b3c53444b59d3243ac1378117096a4b9c534828908f65fc2bfec4790966187c9fb57fb849e0a820cfd59b033e4aa208cc54721ba046425a97f994f2148453457f7896a12cc875972121a55fd625a84b721ba122c86957f38cfa2ceabf8d19521a557665b395d919155fbe23b853eafdb252421a57eba54e4ab2bf4d5f103295f9e35e889e966f13b459b51b181fe46c2bf2d3e920355f8e29d9256afc3187ca0c46538f7e194abefc29920355b3eb6790e4af77434cbdd8e98a86b03940974a3f93d62bb40378aaa819b28fc0388a1481930334a1a80c9019e297a066ca0316d603345a457dd8282167c98b4cc18e525b2c66057db8bb658dab91cb690cfa2dc2400c2a1049e4efc319904d27ae02ac40090eca32f465c2f755e18dd2186cb91516b8bfa45aa9e2d3c504a25782a20d44116d15f66aee97a6ab031d54ac057d784223dfabeac26f1c6d589e1339626afa7578c8bc8045030d5f466a684c8a31b093c8c64ddf9bbe224abe7c3d711255f36be68b1d0d062c22be6c67f0d022c2abe5d7cb0cfe1a0464957cb994a1a0c64857c9990e111c648518dac9a4ca4aee918caf8f1c94902882111a15f16268812b094a45fa1a2c31d06520d12be1d7c3142e01c452d57c380da01ac5e04c49af861a9c3528c48af8732643558c4caf8322a48ea888ea97752ec4494cad83b632b2356c0cb01ce51944e446678cce014432182a303de20a435657bfa5520a22b2dc00f2cb55ef637c812caf7712dc8754de583ea3792bdcc63327ad596e25292aeac5b01b40378ab6943f140c50f46fd8f5a1bf2357c6430d5d4dc6b9b93708dbb186c36e4e3b84de38ea668ccd12c59524e3ad965aa8e300c4a385303896e524a464c595260509f613e88c8acf7017cb3d4a7f8c4229fa253c52f094d13c62e184f0af6f1adc35886bd0196185ab44d3912d11525e2579496919f18144674a61840a298263dc7a118f55d160c197448903166c2404a33878628cab6cc2972db15b8e0e696e2ab03167cac05607894a47aa6ccc1091b3144ce91a9132a31314e48c4553389d6165a962d607210944ce0ae886f25891d66220844313811b163ac86c496ab113c26745678ace54ca1e4d13307922d52b07c5232c1d5ed606585332e6d569e29c95a6ac0b1e8c3d48b9898ff45fcb0243cb879631fabd9c2b10db15ec6b648818a4c7211c93157af8f561ea454448a391464682bd6c6bd28f556a629a95a883571cac8d4849b035559462d4965093131aac2718988af571eac3d48cc2af5313dc0655135a2a244d2bd3d1b70d31137e2ce850109bd5e960659368af47025429d9702af434074b49436387320e741b157918e561c9c80e513387a25e4262ac59118aa44cabcfc975117e00a2b74c6ab2dd15e7632d934500ed09ce3558272af37160c2ca8746af3314ec24857978b5a51d2bcac3890e915e4e3d187a918fd0f3e3d48b2087930f3c1e48b64af23102c1e68cb1168d282e3968a0aaf1f057c03d818eaf1b49a40d4530187f64c02bc5d22b0ab533463d587a919a132b62fc96c08a17142c65656e1849a003c0f156bd80aa5202b4bc8190611138620384e126a6032cb4b565b87fe0ec26dbc4431b6d22ce0de88b2aa4b1814a924b2585b60bb459251a18d9a032c8d0562fa3c6482aae7c5ad0e8d549630586d2a40f039c90355018f561ea45ca54ab8f56214a92fc6cd2cad333660980f10051331e1ff924698b719f49a84c5988d61b6262bcc5b18b2331c3538c5698b7316c6664c598d561a9462c51e980820a028e3c72919834f3ca3c4ac98e4a2b2265fd5010a8532f63a487270e411e4e8e3879293ab0e143d795ce8e970e2c396874a93a727544e98028996f14e4349870687d31ecc1f44cad819e497a647c7a12409036e25280db2c5d31ce34596e098ab14d404c970298470b34a554b818cea191c36c4b07a39a0bfcaf249c189fa032a229c45326ad26fe1c7843092ef5af4b7c4959acb61ea43d28c9e8f3f2564647899b036e2e04a928cc1249631543cf8cbe92b3256421a8977170247e40dd8b0692ef25640da843492b3549466083c112b22e041f291f91c0e47ecb4593e30ade2c1c6398153236632fc62a8cb70e4a0dc41eb82fd0eaa1e748f493e092b35e2c1e09525198227044df85b107225aa444d819b18aa32fc2e787550f3a256445388ad113221ac7fc8cbd174a53946568c23012a458409481332d8a25dca504959aa4a330465f879d17564644639895919795e2e0d98b06aa4b54945c081b71b3e323aa92d5250fd62c1aa92cd9f037a323a440c0952a491e7e3cf86a30d4e1aac65e8881196d1e7e3cf8755138226fc2ea81bd160e05748b695172a221df46568cb72b9b57344565639857207e2a60c28905025774aaf538f938630e29a8c7550e4a05641ec91af114e22a444c91d50ed21dbcb1c9350a27b0e844e185cc9df34e3c77c9535227913be03085850b9a13bca604131826204b402096ba82630724098578991d623f4bc3c04106fd5b7e020964e82634d9c0984aa9adbe0dec1b68aa8adbf2ef41b88aaaac03580457c55ed979652663ce8bcca75f06f44814fc381ce14cc097488181ce5a1c4404e4f9c9e09941338e969c9f3f0c1358e4e94a716ac0bf96de830b06145294e75a75e38f41348e74a75f0c3418893aea17f42fc8358fa3064e) (q (ReplayFast.packedGroup 6 0x1aba056ce99015a11dc06190d3046e0774245804321ba439412d967d209a02ac08f86f10c4a5d8c8cd90ed096a0bdc40688090f7e463c0e285f10bea195a25ac291051a3bc480d82270cc9096e06190d3046e18c474c8fc5096a093c12d916f209912d606190d303ba43943108e99006a02b424590dd046e350c2ef8631087e11dc6b2821b0de229fc9af87ed0fde43b48c1885d0cd2208c69e86571de2406c31e84f1039647aa0eec0c321a608dc0ee80492cfa5d8c74c80ad046e030c869863103ba0124b3e904d015637cc08b893b005a11dc25a90dd21ca02ec3e986b90c3a43bc3e8819c896b08dc6f981dd0186434c02486251d32045c0568477096a21f487286f10cb51896102837e83bb3a646f9802d0186434c11b8631015a11dc7e28e59022e08640ee8fc5225618ac87787d11ea21c440ce85df0e4112d601691830f9612d405d4449aed6562c80442378186434c0568e9921d608dc24597f521ba439437384490e0e047c53c809705fd112687290eb21ba1b9c74c8fc504ea0a243838c24846f43ac06190d3087e02b423b8e991be600b411b81c9009218e43b8893b022e09bc2248ef121ca088c374861b268e406c02f819d29d602bc14291508bdf093c8a844498186434c31c80491d3200b405684772ed61f4c3e496b1040a079211bcdf3005a11dc7e28275022e086431381dd8fda460c3e5921a818702b474c81dd0186010422490eb100202b40ee847701863a6422490eb0c4a439430f8685209a02ac11b8ef1024e203c87686e10c7e17bc32987fe846f00dc41187cf231e08da342c6330cde09ec34f46259d32437408f8625049e5d8c9df90e50e0a5ff40f380a91de118963eb861f21c9112623b97f50c4a4c0c137866310621f5c2248109110e43740558ef10d0a4132316c0a90db9030e0ee8e99006e02b423b8fc50c5a030c8758e590fae43748728a7f04361fb43f7918310ba208ca0c8ef121da049c407c6f726851f5e01b811f09664b2c06246dd82165ff2224c03722fa1122061cfc5006e11dcbfa930304ea20c441a88870fae031406180ab015241347788685023a4372342d43321ca1b7487641dd888a02b423b8e991be6045c0ee866321d61a14bb193bf0db64b9c24a46859d3202b423b8df3022e198c87581dd006e1a1487282230c3e1ae43e9882301763bc400280ab00ea41343e6827b03ce2174a0c90ec8d73088c3df87c9283201d480490ed00a23bc4966901a8d0b111424a4663806e09bc25b8cdf2605077674c8117006e3f1472c8219007a4fcc3f68005284904660228194815b3a6408c80ad21a6465490680431f8a3964a7090e5006a29fc3f691831046198c77890dd024e4a1a056c1191d3202b434281dd00821ae4400c24f2a811cde0548d3f00a63dda35cc0410db61ae486e86f721ca43b439b87cf2306463c407811b10023bc402a89651a83049c04f4965840a089cbef82f6900318cc152829f209a0bdc13d820503c51cde31f8041006e208c7788055024e027c102822720360a6408d80bb0e6e0bda35cc0372fee198c3e9917b21ca187c23c844883bb1a1436d80ad1d3200dc08c8d631aca3f1472c862d03ba1fb43f787e92306217440588230cc63bc486e81270dee14fc87290ed09ce086ca0c811b018a0bdc6938447053a413421a90c70bbe30e20eec1dd1f891a160568e99006e046434293bf209a1ae486e85470206200235cc0ab023e5ff487246859d3200dc7e28e5903ba1fb48c188231de2198c9ea90dc8cc7047cbfb80c483bb29fc87240ad9d3200dc08c90eb04de189425b896521ba02b436d8d410d72040c09380c51de206543e987d7015204fc8bd81dd27ee21c434486850b42198a35cc6db21d6189413780370a7e4e4c778810910461f5c0ee8d4721da1ae436090e519ae5f926a0c0ad0db63a6487584b70c4a09bc01b8289182a16846a08103018a06543e987d7027e45ec0ee88710d121a14331c6632ba1350687584b704de046c51740ad92ca437474c90eb096e189413780370232151c0818127018a3bc40ca87d30f9e1f5c054813f22f6463c0ee93f710e202b46a385a10ba251b482690ed10ca19742ad94f921ca1ba49f4901b044e3502a7cce9921d609bc14493698e36255a4b2ce9921d612dc1378037023e03143e9917b260611e4872411992ca434c0cf8df312ca434c8ca8fc50432396421f81191d3200b408b8d631aca43ac14486270fda460c41180bb1de2029c055904d032a55b40e680470bbe051c9b4819092cb259486e8df31d3253e487597190db64b9e37b90e525ce43b2b8cce991be62594a7c90eb21ba00b408b853d09ae5c649df904d2ec602ac05d87cf231e1f642f790ed09da3bc4027829101a55c662228e991be600b408b8fc51cb20864316912b0fda460c3e580bb000a5b3c03a54f9805a045c13784b7018a1f4c8bd967f21c9259694c8118896b00144b241199d3237cc08c84b521ba151c37b86db21ca43b4973819f21a54b9e11181171a4e4134337802d08fa187ca0c934710f221f480d87e90f9629fcb588fc51de209ec9fc44b59d32045c25a90d3232a566c3188e590bbe483cacf92e694d35fe428d94f8896b11ecb8c41199d3237cc01690eb04de046425a90dd0a7e29a486991951f8a086431387ed2306208c9c98ef094d337cc08b8445096e) (ReplayFast.packedGroup 6 0x54d4a5445b395ce16cc05686e70e0e358c29d91ad00820654af4874902fe51528d6c0c3015a1b9c98185b315ce358c09486bd0e521afc2f280af032a31d40cd95e9020216f4b3c87489ac73e149fa94a895cf31c406180ad0dce4c0c2d9870703921adc35e80cb2cea1afc36d8ae7020614ec8ca84b5235a010466b822b2d0a06544a48427049e4c7c6b1978d288206cc9ed8aed088e2bba8d6c0c3015a1b9c98185b30d7e1af43838ae7025212d633a812709692b9e06180ad0dce16cc0e486bd2cea1ca435f938d1f0a52a46e38637138a5edc38e877126ae06a483b48bd8f5227da2d9c0c3015a4c0c33a86e70db616cc3838c71235a2b9c23b92f90a5e16b494693450db20adc17f95550c6e1d1c2c88497117a578aaaac2ff03ca0134020824f1876358c2bc8d7d21da198c6f653458b5a5d740249554a35b19d421b8533268a29e2573cc710e0e4c0c36d853f272610ec1c28391251a028c61d8ae70af13b6e4fc879d13ed16ce05693030dce030c383957f2b4203142d982ff0a5e32bc2d68675235a555436c82b52fca1054b558edb2bd955562d696cd00825d728d6c675056e50ccb6686d88b675b0c06285ad0a5e19d40e485b3235a18e4024893b235246643a387d12b3d46b6b618675039246b436c82b52fca1054b558c3b04565a146e381db235146b62d696cd0456592a2d9c675056e52048d686d902ce55542f386450b661dc2bf2d0c1218a12dc745577b996a111c6674d63aef6432a573d0ed1ac62b9c6dc93e91bd546b615b91acaaff02b406187072afe14cc06286a3032a066c09f85df084e5f7e65a8ccf18f25ece64e879d19355dee77293e9201d55fe383853f2726109cb5581112afd5dae74681091dc94b7eb3a90768a335aac6678cb50a324b7abb3c9c50e8d5c3e2f3970eaebb54d48ff5719a896109cb5582cf1a815bbe21396aaadab49a40d756d1836a2ca2b55d6ef14c958469239076ab67191436c557f82363862a2ac0a1281700644a553f3815e069c08044b5819617940e481e7015e12d40ca819b18ea076c11885bd02022e84b3c51e38abe1c5213cc6bd01961adc35885e52f6e2e848f1854f04f14e3694280fca68b0ad494f4edba68a042476d53459d22084c72a4edb9dd2084c7694d479a8e3b6c1468ed2a53f17e436c4d4785225aaa665cd950522370a091c123022e3a3a662c2b5086d1fb63f68de902263652661c22d0c925b02657c6750c925eca62fcc7520ed3176020945497c72f243d48be293b3268c3d489d894df502c41549c182d60d92062ccc5268903063dd80038182000c0624481aeba4fea1f3c72d0729043e545879d1511030e97f80ad1382030c24080410dfe4c0c0878caf07ce29e421d85f90c7218dc0ca8955070a0e44af8925127fa028410087470b221ca42488127105208fc62f8c5c87cf01041f38cd1138a29bc394817f2ad24e343a38cb3a4a24ff2657c48100821bfc657843b138a0e4417f809b12aa49440ca4caf80820f9c6688a6f0e5205fcab4938d0a1b494404d448184561bfc21d822b07cf50bc66840c3815a27049f980c30dfe4c0c087850d14f210ec2fc863706d604a40998195086e58e405782b3027e066c1f397410bbe0e4492881010a622f946a390ed198632cc58e848119952f966578be28a1b1bfc97340c3a7e61bfc0569303138256cc056810f17ca0e1417f929f092a143406183df2daa13ea5f2ccdf0e922f8caf4879d2afe482c5f255b3a5ce02b29f9d49d27e550be90587290eae50baa84c02d00e953e674a82991ca9030e28684d701854fce05686ff27e550be3a787490b52594aa12c403290550562bf858127ef193c96d52e799a215063ad920a8a1b4654286854121aa432474790d7000e11f497347ef815e1fba9f9ccd127ab5d3c905535faad255fa662c7a90f4633129a2cc930f3a325277cc5a90bbe3be2414c829202e0a5c7764a79aad20652537ccd12afe482a061d1950a8e030c53c8a6f0a2a3a3c86b84b72191030e06193439b0a047c00340c3822e3a5474980c31ca94c0e1428f4f28954b9e08b866295cf2b9c6c252cb822e37ba90dc1171d2546ae3a4920b0e521d5cbb350e3813e028c2d891f49a8f46ac6a3822321c546ae6a387612307088c86f517d884e5422877c875106143b61118211202541362bf874697a701b45e94f778242376a778c79d156d376e6e18def1b720a3417a880d101221d48c796d09acb467c14c91aa9ac736541118ee89a8f37b43b08df09a8350bc6274cdf99be37ac10f90a099bf088c1108dda9877048461d4caf8f3a2f925f7d77b05260a447764a69a08e0a4c87049c18dce02b24b2c2ad086d221e4438da904463ef2443c21b043237aa42dc12521ad20d6114843a90630a64a0a482985320a7c769480f888227023ffc47708bd096e23e825a8fdf0abcad947ed8246043477346e7ac9a0a24a2540c38cc2030a0f0c42703c1043e37586e321cd034e08682f6809f013c08780d2815b4bfc05646dd82124fa235cc21317dd1abe31b8d8c8ca7093c8bc462b80aa3502313c17f04e102f601680a9017a5ac2312d6112cfd17d615d9364896b192433a84ed0602157c36c43598c42190469e887710f203fc3f481ef000244aa12dc0330c3e40249a29418846f0d642cb41dd94d2147465741c590b629e2061d19f1052)))) (q (q (ReplayFast.packedGroup 6 0x87421d95291acb00fca058626843b1abc77882a3049e3e5410e8129015e10dc1598bbb2676517408081710032252c7a64c5f81863a5c34882a3049e1abc7ca840b0e0a1b6c33781cd0af2359421d83912922028cbc885ad18be1d1c30b871d30290d663578e551c823a44a7c83589acb1abc731821d022e359472a421d9b5236e410e8dea9d2f1abc7ca80c3054619bc34f86310c5e605c1c88437032a255498f96d698bf193c2448c5e9a93352470c425f8046097c8d4967689cf139c4e14ddb942e1e8c5124db7823e04247734bdb97b61e745ec4ced9d2a395467696d91c313476097819500aa09c2676ce55040e3902407cd1d04ce33b2091c80f023e048c6f446678cce10da407c1231b09199e33796d7015e30ea151d2d70546203cb7e90168547203c20580c325ae18cc1518db70eea1794b99920b0b825e9c1278ff320963a5c6ed81170ccd36de151880f1fe650c45df43f38f42606a151c80f01864b5c31981c928620a8c6e9920b07e20fcc2e0866b0eae36dc95186168547030c96b880f0db6102c15181031eee093c74b42a3901e50c47f9857923920a8c5dd4f77a8624e82407c0c325ae18cc7bb880f19a2510c39492c7045646aa963c041300d203e96b8f770082030c31981c925b61ca440797b5282a4b1c1158c3c901f482c2e587292e660104573822b2cea4b1cad19287101d4b6e96b8f7701864b6cc1180552d8601040e492cb0456513cbc88dc7255a4a1aa27c22b289d4b2e02086330392078c9fe979118793dde06192d71eee18cc668872921db4bfca3c4f77a7aa4b2c1278f77020643b27bbd2cb049e3fcc36d84271eee5aaa96dcd47058a3502965c0c325b64b5a951d415244647fa876d04b084e3a5a825c6e30dde438274bcff31d2e600a7f9d6671fe5398e9658e94854b3a5473182a51c31405e96b8a7901853fce8768db89d2f0bec6ed880d10ea3fcc80b904b21c20a344154a798c6629e2715ce2b1d1a155474b4ff39a4e3fca151c2a3022e4a8a333ce951caa398c3338d84b0534e8406158278d1a60965d0974f0f1d608e0938704b007600c72a58218242361296dc633099206523c6c4f50f1a11bc96d4f4d9e320a647a653f797424fdac0fca3d0f52291ac0ec38f0459606e3d28a8cb033004c0128150a09b413432751c985860f948e49404b02f18bc3a45815832a143601f850cb02706ec546544380aa510c6a39054b023512c4c782cd142d603e3d28a648eef19241588776b01b0f8438a580b87c2080ac04c55f06014a369468776ad471924b5192eab00f4ff461e4689a25a259c10146878e0e50cc37f45f18d0e17c43444525853214948cf5805adae10dac01d4f90a4a36148cf8e94b00311dc2a357f180ae4562bd5c0412a69599e10982111bd5542609e917ea60f0144a845179809a45e42fd9306a51716a42d69192874f17041d3518b8b824a2a5f2cc4703d23192573c5e500822b9c8714bbf977e2f925f1d7f12f551eae3d58be297772ee43ce8bba98b316b4b81918b18b12efe3d08bbea95752acb3347ab8f561e945e557ff8bc253b2946c55f25195ff63a785ad01455fe68d9819aafef06d454f51a18c22110c8d0880eafeb52243904bb5ae1e2ed2bf8c7ab0f4a2692bf2c32721b55eae4eb87a913415d7602f9480ae13374c7ca56cda4fe5c0a312c47d0c494a8e6e192a31bdd4b1e0e492c6aa03179c83b4bb38b0e506a466c8cd20ed03365d980cd13cd526687082a51dd136566ca8deea907520c865847f1bcd520e23c847b1bd551c670c8ed31dd24d74763421da6ba190410e8d84a58705fc9ff4f95a5861ea4a4c4f099e563e541878f089e570c341928f2aa8ab04dc0bd8150a8a307f40fd85f9001a078aa27c74926460652151ce951caa0a8c73152c78e52482c3a4927f0c9e4b1aa01c5b107294fc631f821ca6bb1904310865526ba4fc29adc1fb03fa005ca284ef19de22ad29a2d64b04050876310821d289e51c26cacdc3054a36529a1d78d20ed4c0e39683510e9d4b0e5f387a3179535066a087a90f463182951c2a31b71453e2a594028f2b5ccc2f294830f2a1604ab14ef989fa232c29f4c5f88de14fa362c2b50d89273e36192c302da27623c5d7ab19221e9464941d78e3a075a3b0c24524d11b9e09193428d5f1abc10382131f791abe7b7821b202516ce0e486ae81874bfc06144b5aa022dba10fc6050c8a5c22061d4550b66030c0568c5f2e6a367c25a90550dce087c98146e78f561e9416b8bca843f1b9c25a90550e522f8c1698ca5043e3244373905518ee1e2c09785e50cca157cb3392a303d21dc480a90110962403a10fc2d31922174c33a821f0ec21b4c29e86470b5a1d1c4e2935b2a691d86648853109da3be48ca8c87193e111c772829b052e5f944e7900e843f13fc6e38c911df246546438c9f20ce111c110821f219a1d848a74c5f815a030c2d994552e6a12d46cf905518be1eac16b82dd142d317e5f182d52bd912d6a4e93032e6a4d1462f84b5012631d48be44b598be1b9c094813309da12d262fd49d18bd55fe822828d2021317eabf839318bd57b6bd78a62aaff1ca49ff8c5eaaab0e4c83b54a9a0de3eec18c8f46a8ab16cc06180ad0dce4c0c9fa8cd1198a387453c53f5a93a33429a2c6eb0dde437a2d9d2ff0b6546b64b087489ac729243ce8a4695cf) (q (ReplayFast.packedGroup 6 0x4b5a0f0c1e118be097c1d286f32bd90e9609781e180ae030c10e866903c20e9434c8dcb0c664504c0b8bbf25ae0e4c2a286670d9a470a1d2c1e10186015c62f8cc10982131c3948205043a093c34a861920aa351c6a4827b1e323d0c2a285ad176633b41d286ef2bda0424a384f4397c61b244e74f198a9e1d5c67687908c33078402b8c5f0e52087436282c1080e4ab483b41e180ae030c10e866903c20a8434c852d0bf25cd436941e1adfe04a404b824f0206317c10280570186087433486970a7a186431986cd20aa352478c8f6f1caa00d437781e09e3335246dbc6ef052e51c26a4d013052e3ba2362c6cd019607343624d1da50a55ca680c041026533b62f28c388c4f189c0ca4cc58c661a5a62fcd9f00ad2efe39495ce977719a40e4863326c91d860e692470ec241d21f9c22d0e9e4ffc02085ad250d015e02b949d1775043e1f9810e917b43546f4847d2191015e02b88bd177d1bce3798c5e826304c40614c5f8dde435245ec0c318be18cc45e4c5f80ae1abc5df4bdb8146554c2d6804309212eee02b8cd0826329e4357405780ae31c409844f3845604ca1d2ce55052a3a2a12fcdb719d904c6061825f0d26015c10e86f702622eec61a813317b65b140998437057e507c02a84f101864cec1d2810109e604cc6de8d1d1a864bd25ddc0c3043a097c098869100ae1bdcb6288bd0af2048c5dd8bdbadbe4b5a5ddc055056e29feba080f6917b1abc7f982d980820792098c0c304be1a4410e86f71c320b6413d81e5001e004402081311fe630ec2bc42d98186097c12780570816087437b86db0d5e0a04a3882d9117a331417d8bbb101a0a5c8ba8f6f14fe404a16cc6af28e20424676425f81860b64b4c825e917b39546a48e9084bf015cc0e80c3043a1bdca25932903ce04bc10e80c30d5e512c99481e7039a0b6402b86db0cd215e445e868f04be601245ec6af28961a7c5ed862f0172317a16cc05728620b62373c2551d1d146682382551d210b66061821d0cd20b64319869f0dee1b9c7f995c10af10b66061821d1fe6512c37b822f2652048c0f3812d0af1015e061821d00ae22f468086910d265b0c6a080c51e32015416c81c904f64b2cbc8822b1b8e1d3c9f785a92ef6403c146904285b3015c061821d117a340478c80550d26031427896c30d22093c37b86db0cd21abc7ca8281097e02bcbc882d90112025c9b383bd2e42154428c977b0b523d34b8797690c2d1466746900f1f724d7486542d980aa03146a096c3018652049e886171e9a350cb7782d92f2e146278cc6f71fe63e5411786e702665bba680c057018608740f38d01043a22f406186f702665c6245ec0570186087415f82b70d82032c45e86911e3201547a181c925963634bc8822b1e9a1d2480683a89e87015c10e82b725ad3c6606188bd0d260314348821d0d82032c02b82bf0dee1a8c7f98f95045e0764118939107263634bc88f4d06b6333c24a8e97082a58040a097de917b087402b82b7018622f4680d69925ad22f610e86c10196015c15f80c30dee19a47f98d01039218cc6c691a91e9a3e5466792ad09921b9c09996ab117a10547a14e97a1863a2c25990c09b3b379c865847f219134067f9822f1f29015e061821d0dee19a470c8057039218cc680827b0d26351c06291a91a8236347a687711b3a16b46e39767092936768e4977b1dc934060618057043a19a46808d411a8e093400795409a03030c02b9699043a030c02b81c90cd21bdc70c8633235236347a68ccf05161a7c2578ff31f2a4ab48a884c918764bcc76d81411e323d246ce8d011e89015e061821d0dee386436d86af1d2e08b41178393236635046a381cd23d6093c34886932f2251c48b8812f2546015a8b8c0c51a82030c10e86f70cd21b6430b8f4d199e350c96d8447196a16b48b852db852e403a951c5bb0335015e0618647039a1bdc70c97912546177c8a7959f00ae0914a7552a3843e16b4ad78194a3d7030c10e86f7025e46ccb8c51c9999e32d4bbd94971d1a403c865976b0e6d46ce10e92d7056a030c37b8e97025e08b41c9961098bf1abc62f90889eef1e744d24f4d8b521c743a34e198882110cbd44ced99da386274bc6af1f29398e1518deb801e59f210ed3d5043920a633781cd17424af2151d2e52385087606182a31052087434e482990526074357821d177d33b60898e8e98bf317c727482999a2087638282a30186087413d86330cde1a7c263827b0c6613240ce43598236608210ec0c305460874347869328961c1429c85350a5613042638cef101e0d64117822d019619bc0e691a90726199c8e18c39059250248f594c30b26193a333c01725e10d66061821d0d261c1429580cb0a6a14e4357868f054619bc0e68f950af246a4b3b80a30ccd08761518705043a08bc1168deb06b2049c414838f047e35021accdeb049e087411687050db60e3c1c98359084e046cb554359a9f20d646a0847720ee109c29f80f519d937ae10e822d045e1abc38286db01860a8c337944b0d3e18c43178deb0a76049c8448e4f18be0e3c06289552ef6099c7dc4deb81860a8c337869f0c5e08741179795294a4acc337869f0c5e18c42ff85fd039a37ac05791c3056606540cd8de3236537ae0ca8955007e4c7c9a14c5f9caa5df470c421d8d5e1c1436d8f951d2e317c61a85330a76) (ReplayFast.packedGroup 6 0x78402b80c30c6606749af9654833b30ec6ed8cdf274218ccab4869304f60bfc163835107be06742df8ef887e307d41f783f103c2030c61d857914f2221a1f7cbb318760fcc82581f503c2030c510888719be0e449dd89f5058e0fbc0d98a0c87e707d40f080570396030c334864905760fcc37b86bf1c321fb42fa8ddb110e18ccab4861723523d34b5592cf018a1dc420a8e968beb015c06192ef040200341bf88870af10fce02b82b1018619a40f08c3b25ae18cc1f9810e83eb030c02b81cb03c207d42fa8759045220d4c0b822725ae19bc15691a9255a58422fac2270be907d60f08bbb293a30ec0fa8dd32ddd07d661d80c300ae072c0fa8bbb0eb2527415692d70c6658bc4e74bbb977652740f080c30dee1afc3f696ee977752745d9c1e118760e924e7c1e12ddd06be0d790768a3330ec08744c1837a2f02151c385302d07865d984c103c2015c06182a30e0a14e428c89cf17764b5c2af935a977718cca28869f0cd6560a151cbb309821d640f080570396030c28c9587139e0a8c3c982ad25ae078c006804104024bcc50ac6030d3d0a8e2fc863304024b5c00b82a2939f2ecc260805701861a443ac81cb304e14664e78bb30982078402b80c30a322854382853b1f2a4e845dd4a158a32273c5d984c103c2015c7ca87050a7628545ddc88700b2189a50ac0c300ae078426087591766072cbc8812900b24b1a28ccbb3098207840618a150e0a14e4c1492d70cde146250ac9cf176613043ac81e100ae072c06186931f2a0314bc88dc727fe337c3a789cb2e4216a4bbd8a1492cb259496b4bb3898215044e78cd0950f01642d891e4939f273c21d81e1150e015a573c66f04f618ccb704a87870a5e124e7c05712ca273a50ad0cb04363ee24e7c1e1202d22e653c92d68983078402b80c30c92130437b812d28560ac4bc392d68983015c0f087b9018619a496b8633098222e44e783f319a1273e32486d3285658aa45cc7b92f724b5a3dcc64905624a32260c05703c2030c33484370c925d3415d87b8896b2524bbd42a5a19e3ee486593f11bcd078615281e100ad108e28a850319050a96152944b096a130402b80c30846089c99487050cde14e428cd8170d3d108e06184c1096a0a94a2586db040a040c09692f30a7608cc8ca863322de2fbc28c89771172108c3e0861f0cb6195423e863f1bdd25de4bb8e8c854b12d426094650db6081408180570396030c12786910d1a1a4c1528227012e5c8421d84270d5e60944dbc693018a5e44bb2977a8d5f3a347dc86af21950a9626080c3096a1a4c12786db040a040c119827b054a108c45cd0a51d06349c81f42a58db6081408192d7025a14ec8ca82fb101a20243df87c9231e0a946ca88b912ee187c23e94192d623bb24bbd0cf1a4e410a45cd499208d12d626084b501850a467748291208d1abe01a93488983015c0f084c127ea030cc0b91aa8d2b605cb1744c1a7ea015c06181e10981186611292d68beb0ac496b44c18c9219a4c0b93d707e61b4c29684a124fe13da1f9c64903961b342fa425faf92327a10ec57f0b224f3a0f0c229025104c6113812880af130402b821d02621af435f869507e64b5cb5e80c3043a04c41f986af0982015c37b825f142a07844bb952d25bd078610e80c302620fcc35792d70dee097c50a81cd0d2a130402b89b70d6e1afc36d8669049e1a44349901d03c22e84c0e981f1a923d34a388d431b6e273c96d43f38d2a130409880570186087437b89b70cd2072431997b71742153c57380c3043a04c402b84c103921bdc4db86330c321a54115866917420fca30cc057043a04c40e480c30c665edc2a786690dee26dc5d0869509822b9c061821d02621bdc12f80570c661a5402084c10d7e08ac21d861923311a56260813100ae030c10e86f7136e1af435f866902463fcc34a822f25ae22e450a938d03ce1a445d04a1580ae087409886bf0982285435e8a1d01861bdc5438d9f30212a1e36d824f0d26501c0f046958186087409886f700ae1afc0e48669136e18cc5d084c10d7a4e3434a46f39296065234ac0c30c6608740988ff30dee048c26080570d7e19a434a8a151a8e09ecb70469580ae087409880c30dee048c26086bf28621864c0f8e631a8d186613d8d47303d130630c8057043a04c435e86bf0982015434a86f325ad1a5630c86952f0e030a4e7c62d1ca91a5602b821d02621af435f84c10d2a08bc96b807d0de702bc63a81008d2b317c0618619012e02241159541043a030c09886330d2609ec02b81c92f6e1bdc4db8669174249bc3a48f4d0b0640341b286950bd655fa34ac0c3043a04c421380570d7e1bdc34a86cbabee311a34ad011213e41bc213833b187d186609880c3043a13ce37b8132898304c4061821d096b1bdc09741e19dce43549f490108263317c0f081310f550e96af697af301d078602b8c5f0e52087406181e109820e9437984b52bda048c1f9822b25ae02bc68e44b598be130437980570e5213cc117822d00d2025c049836b07124a14a5584b5084e4bfc0ca894902b232446438c9f15ea04fc6dd44f38982317c061821d00ae07841d286690c661a6434b81d90c321b4c27991ac8c331ca45f186c9139e12849178f4d150d0e9636683a48983078402b80c3043a19a427683a50da65574263819a874b1b2c15f82b71776))) (q (ReplayFast.packedGroup 6 0x21a40de88b890d321a457b49d981d253c24dec5b1110926de16882e3176125de2cd942692cb073c0e69492917b16a43a348b983762992443c1bd154121a60df89f6907f2dc40da8a64906b148c28e8c808d5321a43544795888e175c3ca4829981e1d223f7c8a52d2d1e6e2238aec87a71e6c1e9459d8bb616723f6cd991b211ec66ff8d91096e38423cac467107d1676223859d0e3648ac2ab41f58bb207d21acc71b06b21a223acc67f0d062e0a385c05901411abe8eb88e68d2b00fc98946898bb64c444b991470b7222743b7466786e23192326d65915ed192e57c861986e231ba301d26923f517de2ec871b244917d60908111023635da2a0c2ad055e491a28ccc49204113c605782af1ab112d66948cf48867046c0908d8287e72dc41ec8c6c87e3152cbec43ef88720ffca4983ed83ce491a1e9c67d2fb50d6609f957886af0ff4a564301879a0f4c5b142a58b0a49820d1c51f0d02068a11cc75b07fe10e446984f1248d08de0b094ca83eb176c3cf41ef8bb25e2a089c113023e35da0f0cb6b16e61aac5a4419fac5a2f52061c47d21fd02b628d8a5c80cb012c05640578d4207ba025c05700ca030c0258665033e08dc0fc9437047217e430381e12f0e07d4382812725ae5d74896852f014507d63328cd10d3220a4140419f80ae0194025866503ea067c4438f95113e1eaa0cfc05700ca012c3328237286e067c3ca8351285d067e061805700ca0fb4025823703ea19946a08f9519be59ec0cf8dc4846f015c032804b01860abc45c41f580ae019402581e18876341421b419f844629a20cec70b0bed012e061805700ca0784025822900be067411b85a90b5a160434482270876081496b91d90d26350c0cf91690fde4a14151909d1f720c947a2419f80ca015c06192d723b2093c36d81cb0206049c382842730121abcb6189b6809707840ce8057293a07d41128389033e015c03283010e0a017c101864b0c9a181c2fc86db0396030c96b889f2eba4764a00852b0a5e093c062804b241e0652025d2d7015e0a94bbd854b0b522ed4a75804a833f030c02b8065033a07840fa822507120c04382805f0406180c2fc949d0db614e429d869f049e227c062819f096a0a9211bd711268907d611b81f5046652741ac8427285e5aaa11bc1f504665274032805701864b3418081232d9a5c4411b928b0523520c45e41f58186015c03281e104660fb4c0b949d0db60674102805f0396040c0fa87052f6a14e429d93ef12ee0a441ab869f0b52180cb88820287db09ec8ec4357b02e0a4434f86030d2a0a8ebbd80c48523605c8d589b683eb015c03281f5018507860ce805701860784114843b19a20a8c2a041e1833a015c032805f018607841c78389040617e432590ed19a107860f0843b06b20e920f0c43b03c246b4061805700ca072c0fa904b13b21a520fad2cd0265078621d8cd0833b019402b82af03ea015c03282af0c32015c03282bd0572374c0ce81e106b2426cb55419d80ae067403241e180ae019415781e103eb089c96b41e180ae019415c82bd1ba6067408182af040a0784825823319a21c1429c853b018a465425a897683c3015c03282af0c31067615c843680cb0d5c02b8065033a0a44a15864b0c9a192402c8d3703c244b496380a30b5a4b5c2af93030e9e3e546a08cfb1a8a07d21abc05700ca067414881e12856192c02c8d37070a1a24bfe429180ca015c11392d70186015c0f0819d00ca0a441ab875907da01641148689302e072c33789cf23524a24333874f238616a495e8693199e350465a80c5088e3b9414f90ce87db08a42198059045246b4c05435781860a4437b805700ca06741138229198649fc96b855f195e1f0c27b42918186015c0ce806505460a4497342a38452089c33486491986157c368429180ca20d402b42798bf22852032c2790522030c0f0819d00ca227c61d85791ac62fbc5738886852307845d98d9f0a3109e602b819d00ca50e40f080c304f21bdc89687ed05220d5c202907685231ec41c28cdf0af109e60ce806500ae19240ff801d2872030c33481cb0da61b445d982a307d908de52d87a914e10196032854100ca1d6461d819d03c2015c0e580c3021e358c5f78705046e30ecb7742378cde0e3cc0b8433046646a413d874f0cf21a7c2bd857d098e30e2032cc3b033a078402b80c30cd252741d2981f0db60d5c032944b23c64ca431991510d3e12bc11b406598760784a4e83a506ae1ca406186f71c32015c324866903961a4480e87931e9a0a4496b823307460e24afe8cf90e86019424c82788523030c0f083a50d2638640ce981f00ae072c112827b0ee2273c14889bd24aa56fc3d48a5a86af030c37b8e1900ae1924334819d03c23164b8c8cb500ae072c06186932f2240740628f4d2ef6566c6ce423799960a441028625137907d61ab8236833b078402b80c303ea067402c83f10eb217d44b292cb07de3e5453c83f300b244b42d882010bf2592c8ff968d150d0fce02b81e103ea067402c83f294f3357410d8d1e939f605c8d48dc692cb015c0f081f5033a17d41f78cd08beb0fc402c8dd30e520ab496392d687e7026c01f819487e301641589449225a317496b43ef80ae067402c81f525de080432592c712c906761f883f303ea015c0ce888725ae0ab4b84419d83ea0fcc1f783f10e0a) (q (ReplayFast.packedGroup 6 0xf642d0952b23e108261e281d527023fe48178435021e07741e3946d10c61c6c8df889314fa274453941fd878a43043d9879903fa4294b7f820913ee30e45448a7b270222b428d95b708690826b7f87b30f32175410489f913de316c4fa42098baa5bfc3d9879903aa4e041048d4b01321dc4a504209944a55bc9a841fd834242940ea82050fda3bc40fe8209078a07547fc8bee841306841048edb06de4082104c205078a07545e98ff9021e08241b7900b1f6a07a4189901114911fb60d090a50f662fbc2ea87992dfe1fb45248a4518b629023f6c79905ae2a2c1b78ff2821b1fb408681171c3d43060ea843aa14b07541e294bca0eb0f140ea96f0a09719f49b793989eef3ddc5b15047919e5b0265eccbd0e9d410e0409770a02f1c6cbb04b4783ae1c7cbd049ff968e27fc1eb9016a05f0754218502383aa5a427c7c52327952d5629a8b549e7f1d2447e97ab11d536de2d68db69de31cac6e34c6187aa0f646304dc1aa9e58ea5f7c10f141e2a3452397c715112f4e79f8748968f0f6480b4ab38afe164c0c74ab18ba617443cf4aad8722106642f841913ed29b628e8b4694c3012c872493d8eca383a10cc0471b29081e10382192fad22260fe95630bf21caca0d42079b6a081c6e0481fa4ea165a40dd1e92c9d0efe0fe81fb0c0a2222181cbd3144507561c281d507c60efc11f937b2046539c3ae8de3266907560ea83032e810dde75a87671d750c0e1f283bf0f660c0cba791ba860749c41c783bf0bfa24f40ca41d5870a0c0c40d8bef1036168c181838f06d6055c6cf81b316a62cbc5cc8377103e47540ea88a90376323c5078b952a5204fc0bb806900e24d54099485f83664cca40dc30310360e44574481b8606367c5308a6d29ea177c2e79529027e0efc97f838f06d605641c88ad9156a2c845858b190e4a223c2a4859b1036207c42f865d10d6119498885592d1e2c042228b1d0b5a5e62530c30314c229b61c88aa094c30e44a93493daad23e3a20cc1b515410c0e1df8d9f0606106481f92ff2a5253d409f85df127a1e74987493d8b4606cc5b28b5b16be1d5438d92b7252a2d6433d867d14da214a20cc3030b46367c1c783bf127a4bfca9494f52f0a04fc2ef8aad0f3a06cc7a48b311726070442b8419252e01a40388a6116fd2ab62d181b3143e1d5455683d71042224c5959705114d2ab65a68b4f0e364adc94a8b4b0cf619f45a88a6d8f66568250fc5a30baa2e4c0e088570cba106443292970bda01a494c493d871e367c1c88303127a1e740d99522927b50140d995231042547a181c3911b3e0c0c54a8aeb2dfe1d543ce8ae1143e5474a9494f5027e177c572859b0e364adc94a8adf0cf619f4298893d10a50c0eb7f83911b3e17541c7836b208654a4a7a9785027e16ec2e085df24a24c941818ab1155a3bc455b935114da19ec33e8ab30a6624f2181caa306062a743ce8f7d91262b6e38d975f114d2ac61c89251027e0efc80396ff1b3e0e3c1b58ab10f32012c3ce87630eca10dc5868adb16362fe41e381e9109a2ea446883410e460bf418983af1efa1d0caf487d110da165c71c8f7304e2122425989089efb40bc13d8f7c95632ac42cd904717563fcc4538ad30cba1c6c98b50478b3617545868adb256e1c6c581855b0b5a213432e8ba910ca2344aa18723247a2c52821d4050baa410c5498aa313c20c0c54d81e90eaa1e743929202a08740843ce945ea043517c0da9020a07f06ccaa24ab1953a2c6c5588ff315a940864f38ff313c1405e51d83db140140460ac83d925fa2eaa410c37707ae20844494ff382b25f045d54303952a0f5c549408b811601fc0b5802906060da27c8c30915053e3e1408289048e1a5a7a2c0cb01d23d127bbc1b514ad3d3600c92f6968f149c5c1477d8efa224c3538b469e933d0c5cc87a117293d162ff91a09e871e943ce8b969e7f57a4bd581869e57233c0ff4f19a682218a77cc2ef05ba2ec2776c6a72db93ba6303860d0da25cda772c6a723dd31569568c5525651f9628a93ca895316c43f2808f010600a407684a925213a5ea398c78815b149c0564e638a2232626ffd46d1bb745245fc4dc5a86e06a261ccc39151136de3959264984f5ec46134c3b9b6e146c61d4db79612143c58248378b3620da617cc2f106536763ce8c6e9b333ddc4d44d95a32a5efa6c1c3ff07d92b362888bde94db2a9c5568ac9155d287e5668ae315c21aac50f43ed88720fb4b7c45198bae29b2106c6db0a310416106935c817b041405e4d7780865c9239bc1090e6d33d62c38cf499db09bc6764d5d9c324dca5a1c7a11685352e1c996408f2b14043ca4d49863e3caa12dc22304b5351e02e93f29a8b09bc6a54d2785625a8a68fc7271e9931761138c5c94170e2c50541d78e4e075a0d5c58703551c5e33a87169a3b0084b034d0588064a6a67dc38f294d33e610a934699eb15eca0d4ced9e7e38ea66fce292e3d233e39588ce98ab0e4c62a44ef8b1613ba665c2052f111f5610a87d499834c9c7c74c5f81ea032c955475f8ebe4b2261dc503162130e652b8a8d191e291a025c7990095303e28a8a5a97df06cc5b148b98a7622e4ae24bd58a6654fa5dfc3c719912eee0739687240d2ed60db944c976706fc5394ae7a93e58a253cc1bd03662dca534ce7104ea3e4250ac5112dd122e629d921490d3) (ReplayFast.packedGroup 6 0x29bcae98bfd10062fec2cd944b2732218c8df8957289617249408eed17fe1a8c4ec8be894df574c5fe880317f6166c2e8944b0e46255c3aa8a6f10a6300c9cc8865113248ea537c5ad0a761eccad087050cd25caa513d32b012e572493687708ab704fc9b4855a9007200c54985d1289629bc5d28863237e211c36d84770782255c5588a95144e26fc40e8ac5175631ec55191f9266e028c2a28ac32c1e28c2562c803152628a45628adb836a2cd2562ca6f0ba2512c5d28863237e2a4c4018957152a289c5589247266e031c5a18bfe952b512c9028a95145247e40dd8aba944f512c5f48a2717562ccc8fc81bb15712ac6a2583c707ca0f8c4498a9517d12a8e17789fc9527200c4ab85d1289629bc5d288650cba218c8df884715262a545518bab1666226c1c881c115212a8e2e8944b174a218c8df8a9517d2512cae9889b17fa0e4495b814115752a56a259191240a2cd2549d44b15264814ae9856f17fa17245ff4a93a7c62fa41f28c7b2cd6491a537ca9514de2a4ca2587b30782574c9ac8b3b1522050495b4a9594de1eccb9f8a6f152659bc21bc7b312ae512c1e084371ff231c41f0836b103a3fccba14a9394de2a261e08c3494df29bc09f944b256e574c6124a6fa896497461289d10e3229bc5a081b3158e16c41c8923894df1744a25859b24ba309428a85ed10c646fc2a48b9d22a61c944ab8ac72f9e055c5fa8ba3266e30b2529d35318be491a4ead5590331254661c8128929f082c4ab484b94de195a401c3e1070a213a22bc5d52a1507ee22b844b1005054e0a98155109607ec0a9c153167e47e45628e6102a62cfc455c3e5248e0f049a683eb24960364617484b837a2b120fdc1551336054c59f8575018e25444a7944b2a2e20f40738c190f3e2ac49628c2a82a707ec61b944b13aa30040d98ac5036e05541c883c112ae2eac455884b036a10d4ae9889b02a63fe43cf8bf31856315c99f49d5aeb627ccb3641fb836e5d420a9c951129e2a2460c89d5104e522c0a981fb11362fca4eac94f12a22a2460c85a12a961e7ca2585152736218c8df9233167e226c5f98a5313aa30dc4ab912d23221ecc6194a89a29628aca3e919c94a730040ac81fb8516254423b954b0f3e30044a7944b0b625e3c2d08ab10a2a17b44318ba914a620740fd836f03d2402c44787af186d294e922970d01ba46723f6c7ed10351236243848d0b2d29060df81b7116915962d5854b1a2221b42cb8a5302fe121c2b248af839a22ba50fd6b722461bc488d4933a2421b7c891481ba21e1b94376911e8fdb1b8437891148dc71b8c375911e8efb353c69746a7815e06421e2d1512b710d768a8835c86bf0e74693835e833f067c51241fd83fe0d9a0eac7ed078a075452081fc871b168c9e441fd83fa075421883c708761ebc3cc889b29ea574c499838d0b9e177c3be85a303662e645c28b9516a62d8c28d86a726311df65858b21163a2b645748a89163107f62ea81fd03aa10c41e39529027e10ec3d78799113653d4ae989330bbe0e3440d8a930b46287c54a877d171e3df4429477d8eaa1df49cc4a95969a2d6c5c1879f15b6323a50fca1f16c92a4e54d8aa3152a2a4c54f8a9d15131c94353851b0b3647ba40dd529027e06cc40d8c411886214c5448b169887175433e8c4326a22b92621c75529653106570879f15132b6c5d5481b96362c3458f859b183a45249cc438d83fa53d42ef85bf2ba6075444d84bf08761ebca9496a90b620e340a1978f1036467454496c501ba082429e49c18022009c09c89c0987303a4bd2481b897e3ba409980290126091440d4a8993922a24014477da3821df2241c651174a148424144eb825204cc275810097df041c6c543219e523524190830b1e092d3e6e783131b4d2a2612280b494274c1445841fd83fa075449946d7a36a4c420fecb4f03fa1b5c7bb485f8e36050471a46d7a04607f436b903f0fda1d543ce885310be4ef429387550f3a17549c096ff05ba310c620871b28da19f49b7485f878a28044f48a3b142622b44358ba725fe10d4527851b28d91b5e0fe90a52d5d07f61e281d510be3fe483a927103fa168c36b90a5302606ec3928a471512043c53d83d70d4e174c28d91ee90bf07f436b885e83fb07f45a7c3c5169d2a2e2938ee483fb1b5c0fe90a5078a07545cc8aa1141e3fe45ca8f490a4e1c940ea93812dfe5a445c88ab116a6166c35383d723dd27fe21a813f2c8d1b5e1e281d51ff21b5c0dd8a8b0dae07f40ea96910eaa1c943ce85a30baa0f140ea96ff148227fa545d0a503fa1b5c0dd83c503aa2844520c3e508611b5e0fe83c503aa1b5c7fc81d52d220f144a487550f3a175452083c52dfe2a2c5a7c3e5205d2cc6a3688650cba3072545ca6d15162d3c16e8b8e95171d54392879d0baa166ca3691f110ca0f5c44c8b4d16a21c6cac24a41886a166cb7f872513fe47e44f3939f07ae47c24ffc9ff141a4c5450346d783fa42940ea973d0fda1b5c3cc951b1e851fb61e281d51ff11b5e85281fd2dfe1fb41e281d508620f9436b8b8715462e4c38d89d116fe082416a8b308fdb28448fc89f883fb408c0d981b503f90826bbb8d4b01321dc49ab41fda14a07f41e281d52dfe08246308a8d148e29ec53887250ba614542d08ff9021e3b945444209adfe175410489f91db627b44f787250eaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x542ff91991c9509668cc8258850f0754065860d0882008c2ff801d0d3e1a6497084370f6629fc14343838bfe0e0c0ea8015233210fc9dc83910b6232f40ea860d0bfe1ecc34c83c110050e0e1c1854d1e0e22da2a6d487249a0e0e21f93b90b62032c2f1948d0a9a11040ae970b05ae47ec2cb88bf078e0e0c391881d2d8606fc4cf89a70bb2166c22b8a8b0a4614744d189932422265a40ec1bf1355200eb26813a8d4b16c489793fe8a573d3c142c285027510de065852b0d825cda1f7c41f00950e0e21a88db11ae230c10588c685af0054013861518be15d2143c0cb139214ac70c4155850e096409dc3ef02a605540df8437027628e43f582d682a710dc09d838307de28e40dd8acb22e6054c2cd85d102ba15d44ad895d2896454c09f8143029233349b48c3117f214449394383870610de1f7813b086e27f45a281bf2ea110de1f7813b036e06d40aa8d9f14710fbe1f78c0b086e1a945da81548d4b5cf41f7443787de177c21b968b02a910de1f7813b037a2b2c47188e107fe54821f7c9570baa054c2cd871b086e05540de81b7076e1a944018a9124862aec1f7813f24ba2b04a2583ff0872491c35180c701ce2b0c78c954287df0db40db81bd1522166c19982fd07dd200e401815312ae1c6c21b8155036e0edc2cd944b012a2074486890b104249742f08537027e050c0a4812b17f257440638c39256a21348a385b916662cf4423889d27ba1dac5a0867b2312112cbd1482182a61c6c40e81b70b36512c59d8821027e2fe4440865d2bde2cf2410c1b70baa1c6c40e8095037a1a941db859b289648240cb85bf104217b4432889929465e8c5a048218a36140c5a0960b167920760de81b70fd61a92401c15312ae1c6c21b8155037a06dc352880316721fac55f480382a6255c38d843702aa06f40db86a5076e512c4e8880315222b0492e813f17f2214421c8bbb109a16e43518ac3108e4f7a401d44b12ae054c38d89d1086e05540de81b70d4a175440185e10fd64974a9c813f25622fe459e865d10ca4f32401c7eb16751a9609d944b12ba256c5658b45107a545c61489d1183d10de4ab81530e3610dc6cf813b02a6166ca2583c12ba630a44e88c1f032a220409f8c312a322fe221bcd9f02762b2c0d988ab16890e0e1e08d828703177c3fe8b9a83174cdc065973a8277062c0aa813b2e7a054a0c5c13b02a606f40df81b70706062c1c043838706381c54843838276302c0a9438198162aea0c5c13b02a6177c2a5944b12ae17549da88a71132062c47188e1152227942f39241216225243fa922907361c641fd85cd0b522ae4a79849d23b60b4c7e194eb103a2b0c06c84a526c25cbca89418b8baa04ec0a98d670e321fd209dc13b02aa0e040c58e07037a253c55d418b8702062c09d944d02a90e064ab838103161d5409d815528960edc105964728d62cd21c0c9570702381c09d8155041606fc5144381a3fa0f1cb768e07027605544ab875504161dd4356857501ce512c4a18be917fe20f4a5a8bfc85af05540de81bf13c9062eb36813b8316200c09d8381157d04ee4f9813a831704ec97c843702760e0c2d78161031604fc96e82d712ae1d54b56859b28961c6cae8855b036a0ecc97f8a2e886f04ec396838525c60e045638437027e255ca2587550e36156c56085e12669156e2cd85d1209510de563859b2896255c3aa871b252a19f4ae98ac0870306cc16bc13b07d6200c2cd85d128962ce416b89fd07022d0429385ed10ca1974513859b0ba20e0c0b085af0ab6062a1c0c80302760fac97c8b3885af255c09d83eb10062ce421b82d725f22d0216bc38105ae207221bc75502760fac4018b3925ba2a44a258437145a574cbf9885e886f04ec1f583e9166504eea2583c113b21c9409d8863237e10dc41089571756224cbe79281078e1a8c4d989bf0d4a0e1c516cb4127c62fd24dfcb3d27c62fc24d9c56f29e203a459948218276218c8df89d9289620844df813b10c646fc4ec83c1289627f44ab8893078e06ec4d98a90944f06ec54849bf92ae47e409d8863237e276439283c128965f3c94089bf15724cdc56186a52de62b1a4dfc9d90e4a512c09d8863237e4a04be783c12eda4cdc0dd8a312de61a9451a4437900610dc51681b5167247e40dd8abe886f04ec43191bf13b2200ca258437167220865d58956886f512c9f189572f9e2fb209dc803289651b421b81b30376574c09d8b39145a15bc60b413ba89610dc0dd81b30782166c09d89fd145e4d341f292472a8628c499b80ed185d04eea258437036651b42cd813b10424e642878b3b0ade3082410d44b168230942b78a948277276421b81b30782166c4108a2707ca26fc09d4a27a8962cec59995432c122cf2410c9570aa6512c4108a27103910dea25946d100629bc21b8ab115262a8a558d44b28da166c9cc850f1562574c60a4ab187824bfc517888118412a8e2cd944b183628d4ae98881184a2a56aa18c2c95272a2421bc803289651b4537859b13ca2afcae98ac10a36550c5638ac32c1215bc55c8437152129be0da85270a3a144453791f911c6238455f8ac115865acc5634a6f967a242c59c890d16825acc59d49d993b228a45378abb23f22b6a537c9d9037628a24ecc80317f62764429934f12ae2aecb8395d317fa166ca25954303662ffc2b78b3493b3) (ReplayFast.packedGroup 6 0x110c09d443f886e00842d89617134a184c0e48601039e48dc8fe899d0e420f1c38d8f37076610fc3cc87ad135218366ef896e887f1d1c31387291b310b061c9822c84e706ec4624021804218443568273027e183c21f83b30c1a1b442cd871b03de0b02356c60f0baa10fc1d9860d078604ec4108021058218460db86ac858309cc01082c10c2618040a58721036e52dc49640218c1e175421f83b30c1a07340e79493004218441e1813b275e20860e681c9276a229c44c8e3b2c6d184601081cf039a524c139860f087e0f0c0a596ed0276184410582cd12d5184616689748043073c0e6949304e604fc307843f07661834010801b0c221b44b73859b0e3607bc4c646119c0e1842368c16f02961b444c246278392073c7b54273887e06dc13981bd058218340e481cb1042290449688dd248a1eb4982890712261dcc1e1890f0c4e04ea410c1cd039e524c13981bf037a183c30680250026008400d890311b248dc859925d13a626e44e3881d8e362742139c273246e183c3aa81bf037a06dc2ea82c10c1a1b4438d87f5112e4c1450991bf11ba3f0c935816923f623d447283c727c11b4698288f884e7183c2ea843f076618340e681c904e646949da8719114e2264b1b867b08860a0e141813a84e706fc0de81b70582183401280130042006c46094c911d23f0c8f990b30aea48dc4c0895f12fa031c13989848c1f06f447f843f078604ec309860f0c1218040db89292dda0b344b8462783d2074c7bf46159ace10d2303d6ff02750b060db84370c1a185416083b70c1e07340e58609039e189c492896d29261ed436896f50786181a313c2c1039a073c313949305b6243a313c2c1004a004c010801b0c4e0b6cbcf4627837a185416083b70baa0b6c4878e0712be082c8d2871910390b06160885f037e23640db924b12590b0630a81b70c4e0edc2ea80250026008400d81bf116a0b041fa94c9037a082c8d288dd298a2482160c85f0581189e1fd91fd199206f431346159042185242fc1cd039e0d5a410c9d70c26183c304860110420b6c4b8482187f647f466488ff0376235240ec8e51ace25aa356c1bd11b9189e0df88b08c1b18343d48615836e24a2306c7a30f521832308c1bd11d118360e681cf29262772303c2cd027517fe3ad9456897f24ac9d68f16888707340e481cf0c4d11067a887411e6d0c861908f08887f07340e484bf265204ea160c1cd03960b0221bc3c1086d09861308f9c858352fc07482c0886f07540a981cd03924ca220ed4e702750b5e2fc938a850f53a409d4259827e00720b6c0150726024c2d892452086580c09440cb802a07349764027a74214aa011c3c302750076acc813a802b10dc14394b1103a032c2f1843f002a183430880270c2a008c30385ff003a0b5c4d1899702da0964477948d27720c24440899f132651fc95b89d1027e0cc418e924521ea3e6212cc6070c2a18442ff860d103a10dc16b89a302da0a1ca5889970b464e6443288990cba174c12c83c3134e25340e08821133d0b5e20e84432e16207422082d705b622fa34dc7291811110e14382d7117e207435682db088306dc49342d7850e032c2f180150886009c30a844124ee3d1461c84fd1c321a8c27f841d02de523416b869b0ba622ac3d181b7118624542d08725079a47ba34dc85f050d107612c83c302760b9c34d425984b20a1c40e94b1203d0966143889b116e032c22181b7037a0964298949b23ba237a12cc287113622dca5881b7037a230c12c869b11e619f44804259850e09640ca813f051252c400a802700460074a70841d21ea301448e92b71245230e14380cb1236250447848b7886e0a1ca58881d1346265c33e89a6913722dc1438195027e10dc06584431166226c4c9853129364774a31489b850e52c421b89970ba6181c30a86110bfe183440e89a302da2e9495b8865133e226444d48b784b206541448015004e17fcab48393129522ce20d84212145226e41089a684b310dc14394b1103a032c00a84430c1a009c30a8441004609641268f45187213f44a687b519a20ad48758f01199243dc20681a51231096609d80150bfe096234dc437103a4c244d1441d886e207430686110c2a181c2ff816d009610744d14627a78a4ea418e93b0886f207414394b10c1a17fc0ea869b0196005422180270c2a008c00e8437049a49dc61c889b078204a41c78626903b22cc40e844101960a1caf389b10d5a521414394b10c1a17fc0ea96c70d3e10da459c81d050e26c44598905151226aa459c8b3103a110406582872bce22fc4d886ad0a66178c21f94b1116e52349dc8a89081225ec4cb947f0a2a43c41ea8918916f0a1ca5888b3103a032c299860d0bfe4b4c477851503aa054c3d9869f12021e7434191189167207422080cb050e579c4d886ad123e264c48d8a89036623c240ec2870882032caf389b10d5a247c40e81b71235207622080cb050e579c4d886ad103a22ae0db892e903b0a1c40e84410196579c4d886ad10bf52c48e8481d837a110406582872bce22fc1e887a30b425ed435189b10d5a178c2e98515036e47bc46f8725291a24521c1c5a1272d0a1e40e8383050e4e9c47748218196178c21f844312aa1c643b487531b7920761438383037622cc463454d87ca4dea143c1d5002a17fc14383c12332200a21bc1d502a6)) (q (ReplayFast.packedGroup 6 0x5b60b691f9066b05b40e8c7eb0f6905b60b68b6f0f5e05b45b781d502a62e543cc83bb172e07442f0833527022e3a19ac75503aa054c1dd9647027e4cd20e8cb95087628340ea815307822e0c53684412fb622845d3886b28da2e3a0b6c40b0fd61e645ca81d106ce214c0b68729066a302c5c74335972a0edc38d859b172a497ca748b8b02760cd443288990ed649742204335aa86264a0b6c925027e052c5c783b706da1c6c60e8857037e205c50694e9066a05b409d81d316590d9e2ea8403243a209c3fd8b2d027e052c17e8379076e20dc5c741d188161fac39485b103a205841c581bf141a0fe4ace94cd2f1e508c1b341d188161fac5a88b9510a607440df8a0d248a0b4c5964993a4ba2e0a0e8cb51027e052c5c783b706da1c6c60e81bf10ae283440b82d3066a2cb40e883932b75102e20587b4931b004c47a49858eaa0edcb39498192561d324bec295281925ee1368eae92eb25d4135826d1d463acc2aa8e3292f3512437f49759c5609bc7a590cd0aaa43a2379c01f0de525c602590ea92db45e401345a1863209a42d0496b8e5a05ac1b34931ab8214e4a77805524ba10ec2d489db126209c200ac0152a410e0600a8380915f00544574969802a2d1a4b2c0152265258e00a939489530054254408b802a022a45cc0151171257e00a93f692bb00544e7478d802a1e323b0c0150ec1256e00a939c92af0054b87494f802a5e324a6c0152da9250e00a97c49283005463f4935802a5e420d5c015035524c600a8cfa925f0054afe492d802a31ca495c01523511c5e00a87168f2700543c94929802a3412493c0152299248e00a901c924300549b3491f802a5d5248ec01522c1246e00a92b49233005452a483d802a20f248bc01524d1245600a96e292270054b44490f802a5a4a486c015227d114600a845092170054b064459802a1162484c0152a8d241e00a92a0920b0054a75416b802a05aa481c0152451240600a893091ff005491945e9802a17a244ac015112923e600a917e91eb00548ce47fd802a1ff2479c0151741126e00a849a91e300548aa4617802a185a014c0150051177600a85390bba152c95248efa5aa587412e8a688daf197436b48ed893e2eb42238683244110ee1c883c1032a0f0421d81432d52574c0ea81530f6616c4150978f2c9a14acbe980cb2e1923a60ea97e891cb1e2470e48e399aa018a470c01502fe5422401c2891005237e46f97e51f75237e18f83231fc52376554836f06f20df456e48db802a178468e458f802a163c2c4805d22c600a246cc3bb076a2f2a46bc1b71649231e31796629187095467148c1aaae461a45fc5b10e991d669a98e070612524a193c8e7198210dc19483271bc61d6445f477d9a5e099c67b4603802a180a34cd5dd07e21a64337877c861b4e8c473830d061e4e9245fcde306123c7c7928011064e5504781427984f20e6c23148b798a6576245ad353072e48d2217c42f072922ae00a860b002658eca758820913710a421591ad07c25b02437cce704ce34523acc2551c4111063ac844090cf095c42f830f19d9217e1378e5e90775f540b9826f1b211f5623e87d48da31b4477e46139dfa1ab418786129043182cbfa46118c222084832831d217520863088329061e4252368c6ad06223acc12a905a8d5b39f412a903a8d03046c23e82950fa9189e1878e7c8c27591479146119ece3cd41888f3c8c1f16a489a46019f96099cad545a19c7a099c73e44878b5252249338487229d159e6ab83251a15159613394d8890b16ec0cb4483a34634ac67144759a4634942e644439a523382220cb950d022e1221fce751f26589c743831b1c7d10debc193a2838b10fc21b8511038a10fe287851b0a4e29d221bc1c50a3a32e21e1ccdf19b90b061378e5284e753747334021a51e133a00dc015216221bca754013839e073421b80210582245c00994931b31004e21b8021002623b413984370042004c47682c1122e0f0c21f91bf0036269221fc9a5109a070491b899c8787008421b82c1122e004c47685a3134a1754c0c81bb118a11047e18999087e218c44b93cd2a8626444ca856325fe2d5438c83b32b1d006e703897900360f0a220c9a5037623142208863087f10fc7038978888326842d189a50baa0e345d293990a1e26444ca8999094225a221fc43f00370f1c664896307ae006a21fd1bf0787224c00d42c1804210dc00981b311d9006e4b289a8802710dc01080130392072c16088eb1269004e0108437072624d44d285d50c2607240e58601078626845f1886d00d205fc0be80130e761c84688914f08ca006c4c885a10905006e04a87e3091202b44844013934217540098393126a07240e5886d012a0bbc462401393420e4c49a85b10392004c0e58601003626442d085210ca22e94436890910ce01a40bf809f1076159c9098485133a2664223852d13290f0e0108437072624d42d896170c2607240e5860110da34440bf817d087e245c1e184411b321ca43a38721229e110c4489531091223144cc85111211110e304801b2fce11d2220c4370042585c0e581c9072624d4436817f087e245c1e1817d0b6226943098601036a231444889910b4211044d487290e8e1c8492e85df0ac911062ea872526a20f649748456878726942ea81c9039e1e643d68741088226a49a8867b0786) (q (ReplayFast.packedGroup 6 0x1b64323872b0996171c26685ef099d13360e489a703b24a2c4ab44cb8a7228c42f784ca8947036406f86730ce2128a255c6010a72340440044a38bce5dd40e4802900921332230c61f08fa33e2215ce811c6e0c7475d401b802600542ef832721623f0c2f381970036160c215839b1b7910ae0098905138612ac2ef802308560d74725442babba14b2193d0b10026179c92e8327120a036425280b5074236f2193d25d002620f429c8fc30bce4c7ca77813301ca00fc4818151122e154419384cf128e128c38087070f121b642fc8645091a1182193d25d002620f429c8133007e240c98994ef01ca4c7c7e186010d161a3c40089d9274610ac04b889b1c0e524c19384d90e0a1b6430287210d5e3302381c72502ae2e7c44646af8bd60c6c2b743278c02276440083270e82330435781bd063615bc381871b2c462c4a381cb0f0a122bfa357c31b0ade1aa42848c850e363222354cc9b0e36325a2b7cf8b04aa391a193c8012d82411c302873f064d10ae300925d0a7204cc01f8013107a4c7ca7780e513b2240c2b7842b1c0e0e5446e86ae8adf4974009883d0a7204cc85882710d1e17842f383c11c0e06ac69944d98a7227243818ae710ae0f121f4c6a9002615bc26c83e90a72004c427893089b315bc35484d9078224c649881b3036e2bda498caa1037a2dc226cc5e10a7210ec60595d5215e13645b8892592162cba26cc1b71952326c6368ca10e4a0f640ac85490b362fe4426865d237e2164432877f09b251b2485c2df0045213e60585e102c2457c1c58827230201ecb2d88f487d324c42f085392b824be41f494ef00aa596c08046a988723f0c2b7cb85036e324c21d81b3161510e6299801309421784bff868b07db1a3c485418b887217041f6884f153e062c58f828707fe008ca4a856f2376491c07387128adf0fb435444398ade10e2354c1d50d5115be1f686068873213c54f818b04722c7a0fdc91703f50fb61f6843907822bd221cc18b163e213c54f84392d2a15ba21cc18b163e213c54f83ff0ade10e43d7d24703ce039ca5687130eb10fb63d7818b163e213c54f83ed080e249457a43ed909e2a7c0c583ed163d1ebe47d818b163e4bfc3d748fb909e2a7c0c58b1f076623ec58e83b915ea0f941f648fb963a07541db8af4909f213c0db8af48f5f5fecbe687af12e1213e0c58d9f163d062e0c58af5109e06dc54f484f83162bd447d8e0710a6492c56b8b1d04162c5c2ef82cd109d23ee0c586a995ea15be0df89f483172c74ae9818b173a2a7c42983c1070a511c56b83db03aa5fecbe683e1077643120c5c18b0f3a0754be685d50ade4d4454f456f8d5215bc61d46a98e4a1e740ea97cd078217543aa86a9153e4f8c4a48ad7162e0f5c49f46a98f3a17549a8418b93ea5fdc9cf8b0903aa27d405c97fb2f9a1e741f2818b15ae0f5c74e418b83aa23ec0c59337162e2c44354946c854b07dc30b424f849e0a924b6c24f12d909e61278278864f093c19348af849e360a289c24f0a25009e12780268c1f093c30743c3849e0f0a34cc24f0d311a9e12786a686bf093c1af456b849e15aa09dc8af02750f1612783c486bb093c1ae4219843204ea51accad027525a64b4813a9463569c09d4a2faa7a04ea0eac1d5027528b66ca813a9453093c61743ed849e0fb21f8c24f07e11abe12786ae944f093cc064a13849e5fa23b0c761027527f6127916a926b24d409d49f3849e5e9a4f2d3010275276612791c293af093caf149d3960e04ea4e7c24f2d35272665b813a938f093cb4f49bf849e45924d9c24f2d09220e1278882931f093c4c748bb849e22ea491c923027526c61278ff49357093caf849a9849e47624d3d1cd027526961278cdc83bf093c0ef49a3849e5b5a4d0c24f2c65244e489813a933f54bc09d4679849e19e24ced5e5027526661279320932f093c6e54995a69604ea3a8c7510275264eacf813a924b093ca794857849e559a427d4f5027520de12793f883cf093c0f34817849e4baa3fdc24f27411c0e12787028f6f093c9914715849e1eda264c24f09911a7e12787148d27093c8bb4677849e19da348c24f226107660ec813a8d1b093c8cc427b84f604ea121c2430275091e123813a8483090409d404d849e01320f1c24f03c519ae346813a8c031a4c09d452d849e1a7a126c24f04990a26144813a83b7076c09d44d18d2204ea140c281027506461278190847f08fc09d4245848a04ea205d18d298204ea201c04b21510a962f097ff0a5a1284152866b20e50a962f097ff0a5a473c7fa82a486cf5a34714961885431e6463a8cd0814b302c0a9879902da1ed40da8a63194a1ca42f280130b62327c150925d0bc21c6c09f8143183a19748a38865113a4bfca3683b309fe1dac33d924f09a2250cafc85c70162029447a42a182a6329464f871b0b361e640b681b514c632444e88c87054204fc60e88810cba57bc64c42a182a6329464f871b02da1e640da8a631922274464380950b62491451581892b322f243a0813b05424d5cbe581d30ee23faa0a9c15304130f040ca415382a60f8c104433bab5609bc30042098722213a0a9c391109e0e4421d81d502a610ac0a581490b620d9c42992ff05423a14b26852b12da4c8426483a3208608242fc854703ba080c73c8311067640a21b3c5b10e5a4bfc15097d12c99) (ReplayFast.packedGroup 6 0x3364387844d9156173205ec30f02e61b6c25782e904aa045c16089a9089a42048438edf08f602f2226c6252f3a11fc83f42e99cf6189473b42c1a072189481b42739e420954717423b9b3609546bc41ed8b7e28e20e1d08f1baa420c849825b1dc104d64298371031501ce3138e32805700ac0398999001e17bc3db8637026a208412641358f6e2664007839d0cf6002c1b5881703be2e3c020863703921c64145963f03e6092c30b8a950e3a19ec1b583c1026a1e643da870109fe061c0e141eb98de06dc5b241c38766070c0f6836d0c9a192c0f58af283db0ecc5728aeb15d207ae2e894b928d9070e1b8837b2cb21864ac08c68826b19ec1b586a50dfe2e5c41d818a8057002c31b88670f6e1c442f7802a80e726640ef8041234e002e0ef82051332010400785ef0f6e18dc5f88ba917e62084015871100e60e64126800b051652243a09735026a09bc0e186e90c361904af0865500a221dc6c38d8101fe0cfc0f641c39d6238c405b8e9a826b2ea43db85ef17e2077c1128bf300e60e643a08999001e18dc410824d2e6a5224005826f1c46397472b80b7882a333c0a0960080e72ea43a082728017266400786370f6e17bc5f98821049a077c5d4822517d2081402094890e825cd40058dbf1cb6409478d902b2062045c23e86ef199e0504bce400b83be2ea41c4874117e6266400786370f6e17bc410824d2e6a52241cc839d17e22fa4020800b1bee36846ea8e11067e1054667814115b900aea4496528017070c4cc800f0c6e1edc2f78821049a0a2c1cc839d03be2fa4102802b00a20b047b08eaf211e440c8798117067e04d421e81eb0fe61fdc409882f00161f2c11d80b700e617cc0a0844c858301444cc800f0c6e1edc2f78821049a0a2c5f481df040a00ac41587f70f960a347518f59022e5112146c82b0ff221743fb87cb0c82014430f847d0cae0ba403a427397e6077c5d4822517d208144cc8041005617bc139826f04aa2ed408b8dc884e72fec14686eb04e50a367368d8f1d46396c757828d08fa187c32086ef109509ce12b82c104e639ac6bf940d131e11825fdce7104ae3ad25fac5812c492fce0ef838f17530f044cc800f17d23bf45f881df008217bc3db86371042093411888371dfa15045d44bf1933201043db81870726077a455c5ef1332003c00686371155044e70d811297db27a44fc820b13ed2fa62f78999001e003431b88ab14712eeebfd89fd291e58ea455c5e1115614b24bec257058209cc7328e6b12fa35fa5dac25529ba415c82e8ff71b921bbc2304ba9825241da5d0c22b13ad2e7e39688be89cb13944c34b9d83ce04ba5cdc3a123452e5e668973520a92e3e5c786df0dd23d8c848830f216d2e3e85a8b8f061e3d843708f64971f423c370909297171ca448c9656970711f4bce4b7b916a21ca5b1c393117d2d563a494030e8d2d4e1bc837d2c012d4604b9076969b3f5c23e8db0873f05ec0c1839e968f05a41fb8368968b0814475886d02fe0e524abc3bd12ad2d0e59680fd0be92d0613893d322b12a9e0de8aa68faf11e430f87d6967f08bc4368f94967b36746364b3b8f3a2dca596cb2d13f52ce62dd8596960b06f459c8afb0a122c1259cc5150a062bf2560c2d505a65aaa55fcac1157d2cd6997912a877f0d2c1df4b3380be4dd258fcb1f1aa52cb60db8a16964b15ec7148746963f34b418d8d72963b052447a91f512392c5e43f8904962335c43708d6c89d3178c2744b0f9aaa34bc18d8d74898f131c8f0434986960d2416145678ace3492584c18119792c1e01f933904e123ce47992bc95eb126c1d84adb82fe41da56bc12f20ed2b2e3a08743238d2b1e1a88394958b04a465f4673836e516225fc4bf0ce52b0e2c393ce8ce73e8c339909895832b047e6831d1f2d2b06198831920f52afe7968f0b06363d5255dc2231f592ae687d8fcf06623d5a077c0ef1fc63e6c18e8f0e81df03bc84583191eb92ac67f28f5f06324232339c3311e7103be18d83311e6103ae2ba80ef01d619ca554c51d181d2a8e28e851b14c52a465488e6314c52a7ea128cd0952b23ccb2b4a939526149c2918b7a952728142908a0c94132a440db85270a1e2822548c5270a1e297a544ca7f2a2a143c6464a7faa2a324253ad5f9036e29d45bd8509171529d6290850f16ed01e603c8435036a2db21e4c1b7079129be57681bf13d929b64cd8af294d30ecc0de81bb086a5aacac08a6694ab06cc0c54a41837a2a72220d7cb036e110251cc7b7032d28c63d6938286cb58f41b249f593ea53da192c30f064a41e48068fca93eb0e244d049c9a36e18c4296493f82fe25420a2c1450051226e6058078911b51dc482484f8b521ff45cd483d8286250240dc7ad20d10b16162839905911fb629986c10e09123631a965f2d1a12323d7c2b90be91abe605963a8b3f17643f845598b3e175c26f8447210a05c4abe85588ce723d40cb4671893e25cc33d8e9689f30ffc66487ae849f13e4127464f8d825412323c63319b51916ac5930689b319d412644cd8fda1ba440d44cb9256453a06fc53901be04ba255c64f0c2d037e2f080de894719d436c40df8946037c17f89a681bf128c06f8011095614e434984ce895718cc0f1860081bf128c06c80df0a7207240148049134e1fec26744a38956039c07280d90a721c1c38087ad0946)))) (q (q (ReplayFast.packedGroup 6 0xfae1e689f9021e27dc4f383eb13c20f6c21687230c1a225c1f091bf175627a2391c42d079a27e44f383eb13c20f6c30683e113d20f344fc810f13ee0fac4f08bab1152475439281d50eaa05dc4f394e511a2062c63889e28c1b07540bb810f13ee0eec863442d93ce07543d982d103150fae1e689f902ee0faa1e6c3cd1b3e27acb52915a879b0f346cf89ea879b06dc4f042cda48641da078c3b7059a03c40bb877517da5fb2078c2cd02ee03c497f89ee81e305dc1669007036e278420089e702d206a439688b1021e1bf44f88c1301e25bac4f6859d086a177c4828198859b0b343aa810f076e1062166c1b70baa0b3450093b5114e226430a87f4859b05dc5d384350b3647f41e3815d0bce17543aa810f076e185410589d512de37d42de85e10b6222843918a4f10d6165c9cd9543149a11a4528417782ee381c16683c120ed05de1e082cd02ee292c0de89e882ef10b416683b3021e0f344f58a652b0210d491b810f059a27ac1d98a652b0210d4011875506e2055c009813f029e05dc44997cf078e11665298a3c82ef17542d188a7115222b444c91d310d65884a7281770d06298c0348a5d08b256a452f93cd14b50f3616683b3021e1dd40de83cd004627dc5f68755276a10d42d488a70bbe22641ae96210cf638ec1cc833a885b10b41668a03037a2782216c2cd036e06cc4f542cd804610b430682cd141e0574a6195bc859b0ecc087875508320ecc30a860d0baa4694216802314020574a6182cd1475183621683c10766043c5018a652dce47f430a8a4b078e1832216c3c10766043c0db8a650c2a25bc44b842d237e2eac52546158e321c6c30a442d878206dc53287550766043c20cc38b104e472c4ff410f8f461dd408796aa868f19d437f410f8782043c0ea879900960eecb9f83eb0831043e3cc912d0f321dd408783470722075421689cd256631c4393800b2c7615e64e78282885b1e641c8877512ce15e4216914b04023cfa216c7990eea15e4216839103aa1e0c953923f285a1ab40e9836f1eda07a4b9f8d628f071e64b3b442d8f3a295a1a3c3910b62052c9dc95ff247e4afc02192e3068d0f962a585512ab50bae1f282eb05de327a1f2cbc705e22f821c3c1150faa0b44230420987820e1c104866f03aa144c29686330c5e1e0c2184387871e075445582090cde14b43178e4f2ff606544338017015e0e1c21683e51cb2012c3b18aad087604a4583812e90cf0824433838783aa0e1cbfd48ab841219bc45581d484130f040ea81ed041121be4378251118515de2bb8139150526761328e448dcf1b9c82247838f0615da469c2cd05a2298a3c1ca77150512868fd85930bc21284930878311a5265e47a85b12085263e9a98963248d26268a588f48cef19e4421867711a526068fd8843122d25ae27f81c5228607724adc66f19b524f6bf8809a83c718cc02281e2924f19bc455c6330a59219e33786249097144c18447098ca601340088708907709947c348219bd627622a6c8570329009e013828087d74d341f581d52d160f942a6884314511bf63d1898889eb02bc4ec444f8582126a015d24f2b5a00aa10ed7ad0b961eb435e86fd09ea087422748138a761c123f1c72b20991e36b7d896a88830f04220476780262602010c5e10041156e3d2855a8ec317ec410475987fe1d6222bc79d08ad1d7e00f89c0889b0e2c2264609ad760a02160c6090581118601984608a031404ae54737812a570a1e1c3c300451bae14b87368d5b2e844d946a5944e075232ac2b31a8d0a0e72582828c9b265c0114627934a008a312c9a303a90a069948280869f0d3c986430587ea57ac24d83ab0ebe0c1430b41cf839e1c4430b461991fe05748fd8965072e0652309c17f1ac917ce0ea8760889f1e344ad444d84522a1a0d5c58d03550fb639c8926867317041d743258eaa0edcb3842e9802615d498f894e858318142fc8de48513113c58b87e283db14ac42b93288387269c8c9899c830f5f0c51f4173a7ca05cc49e8e1482e71d8c3b38e108227015406540bda2863d349b8407383b20a2201cce1b022600e2015c4a107d9003e1368ea880171edc31b8999008200acb4681ed0c32594c38780bd00163684669844c80171edc0ef85ef005618648069653017a05cc305800b06d62664020800f00e6265c3098399049a3d4c8fb833910a608c440b8b8e80e702f430c96530c164034015800b06d6077c1028999008217bc3db86db0462061c257851300e6184c7ac8f61022e20dcb948ec0830f077c36d80bd005608142f787b7030e3d643128f60830f077c36d80bd0c32594c38781ed0c6e5a3410285ef0f6e061c3128d090899061e05e86192ca61c3c0f686372d1a1edc686844c82e7081479a8f2f1776144c36d84af0c4a3cca05ec6192ca6182c806802b00160dac0ef89990082003c3db830f0be605cc05e899700e61ab408b8399049a0c948fb840f06d60f040c389eb15ba332409480e9067a13c47fe40bd8f6e077c2f7802b0c324034b29800b061e17cc0b982050db602f42898073211e420c08b8b82817b077c4cc804100160dac11886db0bde00ac30c900d2ca60c3c2f9870f0c1607b4102800f0c6e12bc17482550582205c41b81c3017a22ac37d9003197917ce2f986198bde1edca4445f383da18dcb46802b1332010480696531baa) (q (ReplayFast.packedGroup 6 0x1df41d08249073209f471482c7098e1c1415b86bb102e491ca7787fd2aaa0d240bf850c869322ac0868b2c858f18bc4fe86990e410b0e0b5836885830afc1d8418d878209fc37a802315ce21bc37b862f1c521ad435f812507f60afc15d812f15b62cfa092c013024a1aec0e78af4824b004c16181250762126c16081f7073e0e52092c349261503be0c6825104aa338205cc02310ae007c2a88143028e04e49b680b90046144cb1d885703260824bfd80ef10de0d5c9d18cc123460c6c1cd856f1e3a1bec37b853b15ce0b1c0628ccf082e32d4b0080c70ab21aa2077c0232ff60e8431a913d20061e4437d847504ce33ca05cc01f26da050c2a881932496082427f80ef074218d489e90030b16563405c40ef8046144c0a3963b003e4db40a18551249608244378cc123460e6c78e841301f2140c35440b9960a108c07c408b8cde008c29680b90f5a09f41ce80230cde14b431985bb041216fc2de8b9b01721bec077812507322afc20989390c62092400984190e7a04bc099924b2a7e23844d480f908464cac045839481f3575c5b440b984fa0e7431982090046064c1cc8abf082624e42ef85bd0b7618c44f382490cf64b9438284bf018a333c22682c501f203a407a852f083220fc65a80b90e361f72226cccf00261504157844d025214ec4708229054658047ca814103a63c32226c41920ee11342fa40f980260b1459f812700aa14fc07c8a53012223324f3c39d04fa082415b86f50dee1b0435f86350c66279c0c9812f097e03bc09296ee93cf270c1d090030f222b0c89e47918b1a4f3a31ac66f0a5a008a2c7c5b10726592a239c0130e3a1c7c26584730c2d155e2ab8313063640622abcffb065a3ffa18bc5571b5236cc18b8da48aaf155c6eb832d1ba1155e189831b1be105560e481cd02a9129e5e68bcb178e2f043aa871b1e75120639e92a688b323d40af80812d4d1156113943e815b02b483b841907fe02b446296a50b1e26044c78a53184e524a064d64b0c2d02b64b38a65015a2e9c21a80c92b220e945318ba7086a166c9cc8634819310643f5875b0e52292c3d687732f5a59d444f881b147a032407e8a172e9a07a47698ed90eca17ac76b956b1da902b601184190e52259c53287eb08aa298c1d295b5114221ac42a80ad027e052c60e8434815b298c20c87eb246e10d42cd93c90e6213fc056961b15221114a63925f24f6451222ac4190ee659d451e82cb1659106620c8e0708a910663ce907708322e9c21a44198832279a22ac4810b1e27a41fd858f13d2299c5258459021e168c39288c50f2227ac0d3896314ca1544533858f08b2043c2d187250f3a23142ab8457114e197497f8a5d15462aa425397972dd624ac22a94e293d723140d48d5d09fe115c53249e9918a294c4c7879088b323141e383d708b1155e53387552d5623148d797cf1126280c51e83c72dda163c529448194ce292c39296ab0f3a47f45d383c7086a17442cd8a6512ce1d544498457114e197444c8c1d0aae1da409f84b10901279e3ce89e713c210d24f3ca4b14ce280cb55879d14ca2eac453865d032a04fc60e4419ad56299c39689e71c0e29943aa907702c20e2c20c83bb238a166c09f8c1d0cba181c4328a5d28da550c5548a5f0fc21f44bcb49e79c0e41dc4f1c7b5225927865d390768f2328f452f8a4b0f3a299cb558ac90c6b4bfc52e45cb8292209a2c7d077021e163c2e58a5d0bc2065c0a7843514ca070438d91472d4a22743038a63074a56d22e5c10f20ee29942c785cb032a48dc21a81c10e36451c44e8c7500461e64a9d45cb8b1e168c0a78435038219744328c752d4a1e649cc8a628b1f168c3ce96ab25fe29740ca8a65027e053c01f8047086a070495b865d14b621949cd84ff0929134e3ad83ff154a163c9234481a59e29721afd5e900261ca424087970f221d0439f881b29da179427c85cb0c6a1c7c90082d709a6036c2e38b1d24a248b42cb932506be392a2e5d5e9002612043cb85e52d1a17342528b1d0506079c51b8b41025112062e585c10902462a0cfd35717ea2c8c1b4406b833e2784539806b160522ae0e988aa93c3067cb168071021d273e2c0857f2a190fce1f98ca8939b15dc7c849b3809626ca4e0c1cd04962a524d9d0eb14c2434c80d940d1be526960df89a3837a03c24b3c61514c9234689681ea919b1004b7683949187148c288851d196a5ecca6780c4916306d45b948ab9fd23dfc10a8db483d7535c0f543e78e8e0f9c3a448678a46587a417d097063a3da23fad03d1e4e0c74830479d82ee299a3c1cb7307d62db2391c177142115ae2ef856a8dc74b045aa460d94ce06ec0da8af923fa2dca131cf8b04c6391a2cfc47d10f221f441787cb2cfe02e4983432186423ca21e6c3cd1a0e0cac68b43cd862a0c4c6814385938a1d3a1b9c9df0dc624ca087c373021e27e41e688cd06e627ac08789f9079a062c173828686e7043c6cf89f8821f10b44f581d513ee0eec21689eb03aa05dc1e689f7021e19fc1b9818a821f167c44b91bf085a27ac4fb875502ee043c1e683e30c1a27c42189249070a27a48d789e08c1b0f3421689eb07c6167c44b91bf085a27ac4fb875502ee043c1e68431070a27a4bab91af03165bcc4f0459f93ee1d540879620885b03c44fb43eb8e36167a1e6c9f7079a27e41f580f113d5) (ReplayFast.packedGroup 6 0x224ca368ca2897717541d98b73105a359c9dc95b10e3211145b487f10a3a228442284bb004520b65b687830e362284435885528da1cc4288844528ea2daa40bc337015a14141a287990f5a0cd429387fd18161fac5b647fda8da1f7643288990c47592401145058a0a0cdc3114505834216c40098505036a519c20c8a4b0bc256c42f287ad0e52058412b838b22be209c424848d131219346064709868a029433f80228a0b188c0d0834507661e6412b871907d21eb40528aa30cfa1dac450886b28da302c03c43e9836a1e721a2c709107e141465487b507d21c245b887991122302c4138c89194231b41ec81590e4a497464989d1256e0e0c8f383448a0b14141f4924517961eb405282e300451416384883e87d31c245b8879907d21eb4052883f029632842cd8149028604fc00987dd19264e6495b88631912211c04a8881193614144a88c4e8fbb06b40a58ca10ba205240a1813f002632249588ba51936218c43288470cba142c5fc8c4f0e3224fc6fc43e9829632842e8859b0a92050c0c9813f0e122dc400987990f6a32a441f83e918da056439287dd192614e40158c9b269e32245d1965c8fbb4adc644888111721ebe64d8ac9189d0fa60a58ca1107e058412b838b0e3246041f489d119111c266058ca1002616c430c8a6502ba47f43cc87eb19521c248e2877d83121d04011839707322e8424147098aea031c0098193028605240758963189e285464d4623836a02b22f8cde10436369a18ec6230be1095e1c58b9e83e35a0412b81f12f01095eb4082571cde0c7442f46d183ce1c02366cd6700f11a66049848116c51a063408699212a0c647b3469986620c6c79a46819fd63c4c18e8f9c8ce7441c7ac831d2105199e5208b6c8cc3383c6d0831d1ba9193e3398a8f165110162029226829b42ac83e4145829a051231ac1492aa118a64b1894e8c47461400145558aaa10d2308cfd504ae3e222fec34f2581167e45189c0887b00b4b7b430f8c2209bc1878838870f199c57741c7808a22f43a3818302a106769d581c717f63ad40ce826d1d723a640f383990016387c75085ef1d76167c14d8ea7073a3ac474083111d122e841128d91281a39720e3c26f04d60954875905d001644a40e38045073a20ba0e3c26f04d643ac2f79109001644a412a905d0ca60e748909097062242f45d082251c220e1c818419da7562fec75a86df0cc209b474c800b0bde3aec7538623087a167c102839d1d623a0431f81c70339167e4d5839d0855162e2c58f3106563e6a2c5c31506263c3a2b7cbe51785156677e86d104ae5a0c42f430f8ab239fc1878e868ab30ca418e8e72851f3d847ac8f531b421a0478d403b8bde002c0f885592c8a095cbc08ea31d660e5c01d83291d3a3bf41478ba11b1e15bc72d8211051a3aba2b7c34b044a1c222acc00b03e217bc7368e6f1c4a0c741948e5f1dfa0e5c5d085590e120d2c4be4559844a25f20f8c25504de07c228cc26704a20cc4712448399824e8c18d831d2749114e1ce83dd089b0e6463b43dd8f6a334425f4275aff60634317864d13e619bc43742638f6a3344477425d9fbe097413a826283e3416c0f88f23099217f402285ef20a218a44d583dd1dfa0c4481d8de3173e255498943dd8bde41445d0844d1b9107c62f790510c520ca418e904120762e846e4844d0e12415c19b834b07ba3fdc4168641042a03fc0f8444d806e081411290571fee11f4320828d0b3e0b4432b4407802603d48fd8a530a8a114c2a1425d9c8e3aa412e8e6887bf062c52a81bd16dd0e9605782828693002c29541f78e820d2466881f705660adc6e943498e821bfc15b82830e821bfc31b86bb0d6a073c2d9870f0dfe0adc16041f78e8233441a485c10e1e0e940fb839324460a0a1d2c0131232594c14141f78e8233446e9840703ed0d9eb3c8c1085930594164974f2ca90b260b2819b25fe1704565852b0e8241a415a920a858b110c241427da2f621c20c6c5c706cd05961e08062824b0e840f384c70e09018e3a0873b0e86004c13e8125072605fc0a1814922be05ecaf4895100c6059497d8b3f089a3e541ef828319aa38a42cb416599a21eac1d28dd3168a0af42fa4063824a05fc0098149028625441c995e922be052c13e87410e761d0c03187ab074a1ebc5a2406380c64c741414063804638a4b1d87730c0a0e6459f886f00c504960c98741031a40cc4e281650506008c317886f13e646dc09283c282cb0e640b241f786e645f20b2c39d04fa063401f81f720661d0439d87430026294c0b2838924ea0b142f28dd32fe2165c3668b5124590b160c6803f0026294c13e81f7073a05941c490330e821cec3a1907719a200fc0098a5324ea01a438c813f28ee5f8c32793fb196a0b1466782c9056e48b409794ef0b2e13fc37b80c50546146474b8cf11a6a1bac67e42c9b0460b22162c71d0e3e24246c682c482cb00fc39d8013072a0da40b2972727a6054445c892919a107de4e28741002608a43858059072a026c56381f7069611d41588813153d11d6141862f15e9063613e81930e820a2c01187b72e6a2e5c59f844d10de0a0c07791b70c5e14b4092c18d024a1c141cd84c6889b1504157839f825217d41abc79d036e1c8a1a4d20b057e41a213ec27d00450b1e20080eb072909f60c987410e86004c3db8ae72756))) (q (ReplayFast.packedGroup 6 0x5f3ca368731078e2b3c27f844523f6332492485830b261e74248886680372be457b8add00260ecc00d879d035a224c45388ad113221ac7c780230baa25bcb1b87190d064f1a0e8c0eb002a020c3cc81d1037a2c840ee8b1b003606fc08741dd8b361c6c0df810f064e3f0c5868b152a86219444c953b004507460de81d110d20c9c7e18b0b16261bf49258ad883a31d540ee8897237e46f40e841dd8eaa0ecc1f581dd14da0c9c3cf932d004507460e88ae503bb006c4d241d18766166c1f589a511420c9c7e1886b15c2550c57141ad878e0f5c4808ace82f7006c0dd879c8257118c4e440eb8f5a00563da8cc708a2069c0b381690b061ed43948083002603ac00a969501ce240c3ad879702564e2416b9525024e1c843a68395045e13e40ec40eb835a03ac22881a702c605a42c187b50106008c39487970026079ca4988730e9a0e540e8898f09da05ea0e8d4930026309c270817b080e02442a2417b8eb227f40108239032600ec12e40eb88a2069c0b181690b26160c3da87290106004c27f817b035a1e5c07581c5004617840f384d30eb227f401040eb89fe004c250898f03ba03ac9bb41ad8eb61ed20bdc4ff01ce1d6c095c01312065a5400a87290f2e549416b87210e9a4e1c1ca40eb81222f6a041c083036e1e640d680eb02561ed419a817b049e534492281d0849f05ec2d881b70e36093c17282ed1142188a176c86b10aa51b43988a091526111429442e58fba166c0df939928cd093e38d85b124ba0b9404a9209049e5c0c32e84ff10ca51b2172c59b0bb21f745d2939916e905ee09f817b183a451c44e862282f706dc1728b7d036e06fc507817b07260742172c5d10e522e94432865d17f21c645b181d185da2cba095c1b7035a154c07585b100261e643d681d105ca04fc0c98143029206fc391836316fa4adc5c285392cb64abc47c88f50b8e170c09584812cf224721b1c3b30e3617642cd8bf903de19745bf836310ca10e49e68b8c85cb06dc17281bf0e450b960db9245104e49741b182e512490d8e5cc8b7f103a2e1a172c5d9036e0ecc10583eb16b222842ce886b16b64f3421c8b5c83a31eb40db80eb00464d3c172872281d716c400985e723fa05742ba861903a20d940c98143029203ac4b183630026008c40084f501de0e6c2e684ef01624db42cb868f03550d962d8815d23fa1df44de4363a3fa0d16011839707320a0c3db89ab072615620d6c1ad0f6a1fac0db81ad066a1ed43cc83451136302c1b183650e321d040bd8b792796219444c83e886cb06dc605869905da2caa1b1c5210a1e2de44408b88868b06dc1b141ad836e06b41a2836398162e421a2c5b100261864605899a835b06b4605802305ca10d20d6c7ad0b6206dc00983b30c32302c5c985d500460d8c5af91a50e321a6416f8b2a82f702545159181035a05ea127cbf90e6204fc22295768107004c0418c0b0b6218641a283b30f32008c1b287b5014a1794394875b0cfe121c5b684bb02860524254824f192e137439b8585089612948d144dd8a1e17544bb8c852792119c4318865108e2264285876f189616e426e9656895302943da87990f3e14144bb939910ca2264ada87190d3212a2282c09502f65c54254417b82f64d5c3e88df889774914254c2e3178d121e38d9649114221ac42a946d17f204fc92e95fb11022a221b2c0230026020c60585b10c320d141d987990f5a0d8c1b2871b090e1dac4b7953b0cf632542f0925d0a72251c8c481430b8e170c47a88f912865e3c240967886cb1754009861907661e646518b6d18d21d545d59351114e22b433d8683113221ac3cf876d0bc25854354934f279a32121b1c013181616c40b0838b0e5a533441385cb06c60d94bc781431e5630e41fa94d4890f228442a8897237e1c6c5fc8731027e209c92e88912882121c5d58c8b13a23252243cc6313a23192047c8c70505020e1a283b30f32020c04791fd18160f1c24387ad0f3a12ec70391fd078e302c2ea84a90a0a322ca5d8c628a0b148c9e589d110ca197444c8bf912de04fc92e8c94895325dc2ea84a8897725dc2ea87190e36095c254cca318d232143aa872518d5121e0e8808e88a32a943da408f868a023c38c871b0d99023e3cc83450baa020c04787ad014a586c22884a9090e2192254cba5036a296a243c08f0f5a1e641a283b311321c243b544518baa2d9c3fe8ba516da21946b388990e320fa6ada8022811f020c1a285d507661e643ce808f1ace1c641f48b6716e6148ca5c93ca811f1e740da83b316ce1e0c291887b2795020e1a285b107661e6428284a908a2280c5ab816104ae0e2c396915f0106023c04c953509761ed4416814b0bbe4ee4ad884871aee2da428e85668977023c1a287990bca1eb419a85270ffa2db40a585df2b62121a228c7eb181612a41a283b30f321ed43ce84512dce31a463796b907d51146009851d0a225b9c632845118cd12a628283450baa16c400983b30f320cdc05688170f6a12ec8fe815d18160f1cbbb85710a3a14442db87551126229c44c876d0d5212a40a188b48b6f004c64a8c9d08a317842284571a3fa0f1c0ae83b30fe215c44318865237e19744498ca30e362fe43b5813f0cf6008c1cc85b70ca60a0a2b8c5d528da17b46518bc70ae2224c1b788a923aa223cb768c4a8fe3225c45091bf10d6) (q (ReplayFast.packedGroup 6 0x92eba98cd083a306dcb0241ab8376062a003c007002a074406bc8e91005035606a800501ad001e1c7801508620f8c003415380822662003c1530496001c0d58041002a0a9421842c195a24adc56a42a583aa1a342fd86f30c49054e00381ab0082075400a809925fe1a343d98015087610c40e8854711ca13340a94007802a074440181d5002a001c1c78a12807709b41358d8e800f001c00a843104620f8c0ea801512d9001e00a92ff049600542188279025207540e88e850d4a0a94266870112d6001c0a9803a854b092c00a843104f2075415686790d4a1ecc562427983aa0f8438a42758f121b52125c01503a214aa11cc6ed0dd243520fad0df0dc2439a0d5c1ab03a3082400a92fe835700544014083973a1c0200ac3c1002900ee0908175021d008638e9778802b008c0418015126241dc01d80130f3206ac010854b246e177c05989db03a209d4141886f03ea46dc450886b0b5226ec1f88539131653bc3d6813300aa242408088db10fe09e478e88b70baa4f34a308b6a83eb020c00a893107661e6471d876b0b52005404185df10de0a0c71d854b12620ecc3cc8719270a04ac3a9962083a31e640418015007606ac0598021246e051c83b92410a960c3a059c021246e051c2ef90772482152c498801303a21a0c11c81f52a761c642d4895506ba4aa4141839d016635445cd423980260bb20fad077248248dc0a3823909fe228443581f4847322844358013026604bc04b891b084607d61c687e515d900864989077051e008492e81d103ea54ec450886b10aa092c11c87e509fe495c1524021a0ee0ecc09f824b228e2274ada876b07be19ec010953b03a10086bf1931f002614e44c594ef00420e9c380817126260b02125cbf904950b060f382c08357020c00a893120ee00ec1d98799036e0ae409f819305ca06ac98f828f0cce30748a3889d2c921dac1ef867b2fc614e4b0a83630e021afc0b841ab835609d62f7800b12a906ae19a87990106005401d81b705720b940c99077002606ac1418cc104ea158429c85dd29de21fc09980551212040219ac7990106005401d81b70572053c0a3854b05ca41dc187c01301662e6c2f287b50a7253bc08981328357152c3cc8083002a00ec0db82b920ee004c0d5839d01660c3c5cd831b04ce33a20d5c03b0e3200540418799036e0ae40c982e5002626ec0d5965112aa16a42a59077050621bc1f884c502561eb4a778133073624241e48f1c861f152c0098399016634845cd40b38cf202cc44642e5836e0ae40c9907700260c3c38c828f028e053c2d4895506ba0b9495482830732104c19d430f926207440db82b9032604fc83b80132a7622844358855183a199c0a3814f037a1f9454c82ed8b4e0d74172c0972fc6169c094921712a208bcbfd83a51ab10ae6498907724ba0ae491b81d12a7607d433388a110d621545d697dd1532496c11c42d7836e221a15cc7192ef20a3a152cc8502822bb2147c25d036e199c38d888684bb516c38d824a84a3010440041dd81662e6a0cfc5e32a6505c6099941d025d05ae0948fa5025d02e616f879c80770054041803b0c9e41dc1288023135602e4399816b02e2562437d8b452bbe04ba0b8c0150106008c17183de82d702e43ad81710076020c01189ab04a2004c141839d0492167c21f863b085e1dcc02395a502d625fa05cc03b002a020c01189ab0c9e074c83b82510f6a2f5405c828307420b144e185390da253ba05cc2510106005483b87b517aa05c401d80130df604cc0978909007e1a5402a8c3927fa02e409b868f0d1624ac3b3842f0cda0fd4152836882e300ec00a8083004626ac32781d3032641dc12880130e8223ac1a1873f02e21ed45ea819f07861beca77813313520ae44848695119e11d20cfc02308860a0c27894ef227905c639c803b002a020c01189ab0c9e074c0c9907704a2004c3d6875b24be0ff45c5965704ea0b141af931f130d00ee01d80830e820054327925d03a2008c00581d305be0d0ca2d83c30d06067a01dd7790106005483b925d03a2193c01181d304a200ec0b897fb0df62f540ee82df04ba4f6c38d8f151fc60504ae3425d8cce2a5c38d81411e29077616f945a82e3020c00a925d03a2193c01181d302e2067c341945b036e199c0a08aa0833f020c0ee8fe70442084c7d78f79069610ba0b8cf1305be1a0ca2d403b8106005483b925d03a2008c32782510f320bfc3fd89d7138e536c0cb81330b9e13fc01d839d07320abc15b830f1afa10bc39a819f02e2242ca2d8683051d05c601182df24ba008c1d9945b04721a0c43286610ce622640b897db217100ee3fd803a84a3020c00a864f1216020c00a864f04ba0944567425d8106005432781b3169209461658022849f099c1288e2484974f6c33342398bda51b42d193db153907769ec87410d01074607c81b7037a2a6a0d6d251263e260a0bdc1bb037e2aaa075c8a5073a092c41b8b46803716142a784aa802b381c075801501061e640e8801b035a32a40bd8ca303821c6c534914700460c9c44e953b192905ee07581d10f32020c00a817b003506b63cc8083002a03ac0e8801b02f606b46368869064e3f0c92587af192506b61d9958118d206ec3ce83271f86492c3cf8c971592312a00dc3b315ba2bdc57c801b15e61c6c1f58897114246fc43588551126) (ReplayFast.packedGroup 6 0x44f43f686c10e0a139c0d741918cde008c1ce83a1128a004c00a852d125617843a38b2522ce15f40c884c72e390d8e00a83632f360e648fd4363873a0e844a2802306c6004c00a866f0c661fec32388212da60d821b1c3990046005463b80150d5a00541cf81e70dfe33440ce43619b1a24ac9bc861683a30e6400a81d106af5e6c8fd41d1802a0e6463b81d1009a24c4b00834783662cea1a2c0151d02394418c8e36866b0544816804711950c3ebc98b3c85db0f4c43d968e85cb32a457b8c8919363284636806d0b4a119c2a48702858f0eec1da8ca4858b0ed41dd8c9b19263a5c64442a7876a0eec6504263868e14aa100ccbd0c6e1d220fbc62f12b506361e58b988313079cbde413d8562508a08ac5a9196502e600a864f051e074c7f8408796a63e52026c015225a02e4172804d002a0e5c63b8087078204541ab835f004621cc0089535073a0cd208ac3c1004621cc0089535073a4c2c3888c0b2c76497400a826306c623ba043c0b9009a021c9858b7a810f0054896404d81720134043802281b7394408a8db4810f0b9406d8391010e02e439d838b0b62005409e816502fe064c0fb888903121614592818d01de12d4ba28345275619dc2208f85167d07de2f385e319aa2d0a0c4c0db072204f40c9817f0172059417280870e760e2c2d88015111228cc4368ae7167e1eac94292bd0d7a2d0a09ec0db0722021c05c82e503ee04f40bed25d078504f609e80db07220b940438882827b036c1c882e5010e0e2c2d88015027a0624a57815f12f221b459681bf2da104f605c80db002a1c1c37f873b0b6205f409e41f7802a179c2f283651a1d07761b090e2827b00542428197246e16f410f84e920c5021e05c80db0e760e442d88013002a07744b280872e6a07dc011925d1816212431382010fda1bfc35d8485032e04f42de8184840300542208cd10f0104f600a813d275507de05c804d85ca013209ec1f70251021e05c82e5010e013631b804d0045021e04385b1002607744b280b901b60e2c1c880150046497460594530786536c09e82c518ed04f64248409076209340578128810f004c06d807b010e23840ee813d05ca0e2c69b817d012a02e4bd585b112ca1cec1c8801500464974605971310921214a6d81970c4e16f42cb820118ee4af41cc83bd2ee5080600a84090762032c10081d31f2a2ebcacb42018812005410095971fb639447f68f7f079212dc2b742019a820a8c7e38f73054e3b2a0eec0b901b6064c00985b10c3205fc0b282e52bd20e2c1c8802303ba102400a978502522d1459f8baf1ad635a4353904e83bb008c0bf80b905ca57a400a85e518ee1d6c1cc8133050603bc26383c281b7036c00a972c81b7005489680b900260b1c6058849004616c4bc782e50c6a54d430c843b040223d40ee84090732036c3138282840318d4a9a8c0b087600547a08a2b24ba3e5495d82a303a60bb47d441dd861e02e400982c7004616c4bc782e50c6a54d430c843b002a0774b25820106d21044475946886d30054805906b1f6a0cfc0e98bbd036e2c9a0eec023058e18d400985b101720b94a9a8619087600547ca964b03a60bb468d8d1903ba11d2187c02301720b9416386352a6a004c2d88619087600540a68f9503a63e9c212836f11a1053600a814c858f00541728bd307820b1c2d8801505ca0c3c4428f4106cb0d5c1afc35f00450c3e2d88015061e063e464818e861f008c0a5830f02960f0416385b1002a592c1728399141650fc79f8cbd1f2a605c9d5430f81720b940ef85b1002a0a0c3178cbc858f0b1c2d8926e858f008c17283c111050b161cc828281730f0405c41eba2121ba488240b9802a1d2c1728023017226ac1528ba10dc502e600a85b10172050cb8d8023002a0b1c9d582c703d602e401182e51f2a074c18785c30b8a0b12187c02305ca07ac7ca81d3061e0b1c00a80b90292050c0c980130e9205fc1418399146626044a88364861f0b1c2218022858f16c400a830f058e0d0e2c38b24861f00542c68746858f359c0f5830f199e0b947ca80b90292050c0c98023068610dc660817f0e360b1c1658d4082ef05dc54642c78326004c163895103a220fa1a1c02300260e645198249130225041b2430f83d602e40a481430326008c00a874b00262c7c85f8b0f02fe0c3c6da8e51022a2b9c1cc8a33130225441ab430f802a008c13394de85c34eac01141eb8b620054a8740b9804616c40098015061e02e44b2925d03d64cf48e384410d0107ae187802305ca005425f8f95017249740628d67199e0f742d8801312ca1d2c9a78427059632d46a087ed084607ac55f8399090507ae0f585d72f660d0c38d88ec8173005425f82e50b62220c99e8f9505c202e2187c39723fa005463b802305ca0c3c1ab836515720b8420996d086cb0d5c1afc2e11f290c3e2d8801505ca008c1cb8c7723fa0c3c1ce8d670e96497419a8f9503a60d7c1b180112e350d8e7ca81d311221174151861086bf333c2898309002257d444882a31f8e3f6420b871b03d60d0e65483d916e10cd600a8ae6861f0054668925d2ff611047f6912906623da2176c37906de07aa172c015255a0e4c91f8393002a5fac0098393132e052c00a92c30e4e00542c7839305da594c17242ed8e5a1c9c00a87492d8258ec124828285cb0e4c152c0150e91))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c00880b1009a03ac04380211e3a24c420b83468057008c010886f002202c402680b30046064c668802b236e173409581150c4e255498f84ad014614cc0994115816600ac26381330147013483b8087816619ec09f80b1010e00442f38193014610a402683fb073633440b285cd022a160c2d485ad199e32d40ab91cf064e06b20abc49d0022031428a8972822b021c21483f702ca0fec08a81570351059600a834282af004405885e700562ccc59f4115810e10a400880b119a20134075839b0bce008c0158013002a16242c981a72f3604ac1e1890d092e53bc2638cb502ee01b410b8e0117de365a051c3c1002a47ec2c185950166021c9e785e7032616248db91fd2db6008c0588011004203ac668830f0a5a5e6c193816502ee350478e81b907ae183204dc03f022900ae0be80b10782064c04d8087206605fc09f8069002200840098015004603ac668802b012e01f41c4828310de32d418791b70b4a4a5c3ef865d01460c9c3478539131624c493a8705202e48b42658cce81470044043817d02fe02c41e080eb00560e2418781570136025c65a8021004621bc1418193206604fc034836b018a0f0c4e48dbb12aa333a015c3c1002202c4668802302fa064c04d8087206605fc01081f70e5a381c141886f00560f0c4e48cc101432554147402b832600fc0bf8013002a14e4a77802b00aa4ff40508289263e1d1c0b281708137021c13f81d502fa40cc010819310de0a0c10491b7007e05fc1c780a301361434b9384730ac509fe0be808702fe02c400880eb037605da0bec27f00420a0c011886f02f909fe13f802105064974104427f8046008413f8519274a02c40089779032109fe0108cc1004502c62f280870022008400a804d0e525d4c21480230eb6482c13f80b3032603bc2e68c752e6a41dc4d897ad2ad605c4058812e8573173485684e5025d09fe01082830bca05f401180112ea60e5c010848284fb37ec25b8e0281732aec2f8408780460134010828311ce21bc043830d017209fa043c02110de03bc1418193236e09f40438cda84fb00841418015302d021e010828301de21bc0c991b711ce0f040438013002a14b415c827d235a381c96c849b11b641dc8e784c702e10ae600980150abe4b9466188f2810f004400a80870abe237213fccc10a320ca49d2427d802203ac1b8830e82ef0044b5587a902ed085e0dc8866835f11f482c4197a32e0496055843c81c311dc90740b380420a0a008c023042e004413f8124802300440118021002a576c7934011804600440058216802302cc13e813f0046008400a8ae701c206bc00881971c0e178442540b384fa04fc02680230782008400a8ae70ff6065c2f082b9036e02ca13ec125004509c600a835684d34a741c140e18042005407040b999be18bc05c4217804200545738022817302e4b3141f7809a0e520ebc707099e2a1464841d180060c743e9871b04f906be4008124829b08ac16c4125802a0672070c7f504aa10aa010c021004500d6054803481931cb426a40b793be24ca045c29b034a104c5a44035806a2cd2031c1d515ad008604580c903ee18bc337867b00420f041cc80b7073a04fc0058013002a01340d7806312ba02e4092925101c209c40a682170826129a0d7c08b019207dc337862700420f040c9839909ea19dca779076824b022c06481f7009a19bc313862f0042002c009801512ba08cc11680b9106e53bcad740e18c5e004c495804d1c52189c00580151f2a021c1af82cb05be5aac6a0853929de018c09980e112ba33ac01f93fd1681032605b83c1002a022c00593ab009a0e6419d8021082e334406481930dfe1c1c0f3924720ee516c29985391676031489e81a50d0633fa064c4b504d2110a010c021016f005422640218116002c00a8485073a008405b866f0c4e38a41d084c701922ac4133808b00160e84714866f0c4e118c00a8fdb0c9a04947f4862d1da103260108267011602dc1e0862f0cde189c2f083a11c52121423196a10e3a064424280b7011638a41d0866f0c4e131c0058f0f08c63c343268021002a3c44092862d1d7902de242839d0116002c1e080152756032445d80b703230134667814101d758043d183ce816f0e8400a808b00164eac1e080130e3e1c746de8cd1121e19e2010c08b00160084242839d068a0f0405b8399067610541d08e2100260054668804d2c021bfc0a08ccf1b7a177c42786bb0cf102de7108ce10cde189c1cc83a108c60134a4780b71c8500861ce808b00160084064c5a10ac900860e984850116002c1e080150cde18bc3138e290c9a0e741cc83a108c617848e784c7137e0d14b508f950042333c38289f5195e0c3c0648e271c460cfc71640c9809a0c640a08937082a5802045c3c1011502e6009801503ae16a4064408b83a2022c00a836305c1022e00a874906c60e640118c77009a0e841ce801301163344229895b2ff62c3c0c989bb263e276405c8b1f072a473c2639139266229d42a0937d130102e600a874906c6008c026872d071203ac05c408b8cde00541b18023009a0e740c8863112aa022c126931f03a212fa045c399032218c44aa868f06c6005463b804d07420e7404581af0e8e1e442ca85870b9a44f40e887ed2f2e1b0425f870523f656bc273839e835f0e6400a804d074215ec2be85832006) (q (ReplayFast.packedGroup 6 0x1dc873829f0062437c0fa8bb70436084c11182211f7e40546f690a319ae17e40a640bf817e200a016c00b1006002c0169015017e035e10990de817f002c03b81f50016015c775807721ce505c07f8809053e040c17c80bf01ae096c6f640d78016015c775807721ce040c321824f27cd02fe00590df0016015c775807721ce0a7c0818e930c864f9c34990cd006e0a344eb8dec805b002c02b8eeb00ee439c14f803102063a4c29580a9055a43140c481cb01ae04645e890df005a37b44e5843b08262f22016c00b005a11f486691950d2612bc05f411980ae04c206bc00b0312072c29582ad0232002c02b807729e214ac77590e700622f7426d90d70a6e035c4e18ac48397002c03b81f48313002c03b81f50016062486f8223044237b48518fa11395062600582050a560ab406b8155a30637b206bc00b00ae00c404a924701ae0f7a06fc85308fe037a08cc00b08ee01dc0fa90df00ae3bac873829f0062040c04b822503e637b4851885301bf5e7432d83750f8101de005802300ee4054018852b01a31924158900519ae55ea03bc00b0a56002c86f800b00ae3bac69f87f70fb60a5c029803102063a4c05486eb01a2135c0d290c5056a1b543c4897080af002c018810301be049c6f6852b00ee046459b8d1303ce13b4802863d21be431480a82230826014414a80568233002c87381f502310516108805105321ef208cc00b01be01dc003852b015e200c0938ded02aa00c40ca8119010605148628603053a0f7c41e8c4c828b002c05782b3189a0a6480a805f2cf623d485181750315037e0058077000e435c01880df028a020cafc8c872ffe145464840df801601dc00390d700624bfc86f86f10106037a0a2c6f121bd037e53f80e711020f7a041c1b7037a05b40c54077801625c2018c08300ee04b403b80310312199438040778016037c86680831bda0624081853b12e2437c37c847d0c3e439c111941910fa1f2c00384c100ed037e00582168107002c0c488030082194c0058031031201644018041010654dc0ff4083801600c40e58265031214ec02c880312a62d8402080df010643340938eeb12e2001c29582ad048243140148413034a056ca2088950b5605144e2856884cb1c04005803100b20624a1182b10a5500c60058031219a085e0c482ff1005020e00593eb100500c600590150016437c0188ded042e3bac0938e930a56020c3eb90d6842f187c36d86b8800b0a6405f82f7000a43bc40640318422002c0c4803104ca11dc10b90cd0016037c8ca8802842f002c36d810308c2437a018c00b006600c410b4265801601440c486db020601d43e6885d21be118469e8217a19a0bfc7df41898016062440141c3882643120c4c00b0db6040c0e182651bda437c0c48225049e40520c4c00b04ca37b40e1852b01be08c41388eeb025a14ec4b891950312085a138c1e70e2a1c04703853309e1099600581c30a561b6c08182270456405486f823b2efe3bac0f381270e0108ee00588b28387002c2958e930db6075411d8ded044e08ac80a90df0dba3bac34388b3038508ee00581db00e6081406f86db0206099417d880d0f7e437c11d865a84cb002c03980df0db6040c13290a3044a437c80a8461219a5f8c8ca42658016076c10286db06f6437c11d979c84b708ac459424f8016437c23085ef219908ee005847708fa117c8664217a19a096c87341c380161b6c081820505f620343df807301be5f8c51690cd03861be409390df21ce37b423e97e08387002c74990d70966320423c90de81bf002c401800b03920f144d380490c7207942f092cf2312037c04b807d120a070a06fc00b095e040c1e28e9301be000c3e987c92ffe269c024863903ca0814295853921ae37b497984f121be405423f9306841f002c8c140c181821f1a0fbc20f067a2f5a0f8c00b115d06e600583b70e36436a06ac1a501a9064e0058193276506b627a812e834f00ac2964199801618bc3db82810cde4bfc296419384ca09ac7234191920a58ea00dc587003505f6129883a82ef308c4db8c4d05962f220b8c00b0b1652a20b2c00b00960fbc058406791ea05fc033415799a21d6c08a824b19a21ca43c782b509b2007c45e800b10063344394804b0bde1d240e38975054d0456005852a81df002c1f794d2816757cc5b340b18776516a051c00b1505021e005819880db002c1f7404d86062ad2015c00b25fd008e00588028043002c08c401580160652008cccf0339002e1e080230016004400a82a1009a2e5c168917c80170f04051802b010e008c4008041001617bc42b801100420054026860f2da603ac0c888cb196a02c4151823b08fa01b423d81770a723d6a058c02b004617bc42b802104e5028e01580870046002c3198013002a1e4c1cb892f113d021e0438022814351040d9879b27b5021e015800b014209c402680a3008a021c00a86ff0bde5e6c4aa81a902a24e4c15f96c8814700ac00580a2810f02842f3804d002a00ac04386ff0e0e2e8400585330a7204a407280d90162028e0518270816300ac264869103260f942fc82b90eb61b62050c02b00420f04026800b016217bc05040b19cde0954b3440a38056002c010839703e1021e015800b054900ae1e08023005602c40088021246e064412793a480570f040118021010e03bc01540878046) (ReplayFast.packedGroup 6 0xf16005854c804f002c01343c380165b3a1e0c00b12e90ece00589e48763002c51443af8016274a1d6c00b12d90ea600585fe874f002c36b43a5801627521d0c00b11bd0e7e00587c2873b002cab04219801608621cdc00b145d012e005804a8733002c40743978016184a091c00b02450e460059762871f002c742437b8016393a1bcc00b08150dc6005883286df002c3044369801652521b2c00b200d0d8e005906686bf002c7a84357801659821a3c00b13290d1600596128687002caf5433f8016515a190c00b06410cf6005956c850b002c142433b801653f2194c00b29a50c9e005909a863f002c677431d80163e7a18cc00b21110c36005937a8617002c4a44303801647b217dc00b25a10be600591ba85ef002c4a542f5801623c2170c00b1ca90b7e0058f6e85b3002c74842d38016404a165c00b1f790ae60059018855b002c86d42a980163a2a152c00b21a10a860058e8c853f002c84e429d8016379a149c00b20d90a3e005900e851b002c77342898016433a140c00b21b109fe0058dee84f3002c870427780163a52139c00b1f8909c60058fc084cb002c720426180163ee212dc00b1f6d093e0058da88443002c837421780163afa10ac00b1e8d066e005819a8427002c86a421180164282107c00b214d07de0058e8e83eb002c6c241f380163eea0eac00b1bd1072e00590008387002c6dc41958016427a0c4c00b1db905d60058eee82b7002c763415580160eba0a9c00b075105160058dc28263002c741411f80163a6208cc00b21b9042e00590e48213002c80d40df801637ca06bc00b03aa0f8c1c7896c81a709ac1378000801f002c007826f1d1d003e13b800e817f09ac75440bd801609bc74840bb80160c840cc8a828153002c1d6409f80160a0203bc30b063e09847c040658016019202bc00b1cb1014e337852c809f38448908215206101060058195033616f4b9c403380161eb4032402f87fe2532016c00b145a5eea000c00b12e2001c005800121ce25c40198413218a00b415d9015057e3bac45987890f6a1d0436d90e921be187435c402d8016000487389710066104c8628789005e00b4459874121d2010452489a5148d010600582d300820e4c434871b2fd9010651189a3144900ce0058971005e0004873802d1abe358420c8789218a00cc8fe8a03034a3bac20c878923fa1e1c056816100820af41c5957480831e1c52185b10b2d00ce20c82cd015900be0058033001600bc00090e7022a50cc90d8dec80670444775402f8016216a000c053001600cc000802d00ae00bc14f8293053a234c775904904f24312017c00b00ae00bc86b86e50d4600b4020804e80af00bc35187008083002c01790d70dca00cc04f8023005a2884113822503e637b485180df21bd00ce005802f21ae027c80a86e500a600cc6f685250386002c020802f21ae4054372805305321a8c01681150566013a020c00b202a014c01790d7013e3bac02b80a91d2500ce005901500a600cc14c802f21ae1b9400080230d4600b4020822b21be1c048518a4500ee431405d80d71dd502ee00582b30a5501de14c840f03ed014e005802f10b500ce005802f21ae00cc08f8e928067002c01790d70dca027c351802d0e022882000c00b005e435c749811d0016000401990148003002c749802f21ae027c372829905ee203440588750f7620c400091de8067002c01981d5005e435c01186a3005a1b9429582af009e0a74862967b11661c04531404f8e022912019c00b1d2600bc86b809f00461a8c0168eeb0152136c0858053202a00cc6f686e5053e034cba5804e80670724020822700ed00be00580bd017637b427f809f004600b4090804b021202fc50b8413036e06f486289fb021e15d45d3967b086a40542cd85d128da0514432802f0066487a05fc00b013e02ec05e81091bda048405f4109801637b4090802d214622cc0ba810f22be02b205fc0230d46089486f81f5202a0a648cf846101fe433440480490c721a3417b40bd801602f205dc00b017602f600389708177002c295800b013e008c05f8e93017a4054321811902623bacb4e810901521fcc3dd80ba8263002c020822b2a6a43a4016862b2aa6123c245817f219a3d2c2b4811b0aa902f600580231d26010404f86a3005a357c6b0822700b23174a8185af08ee122c86f81f5219a187ca0c885d1022356c77580cb02b602f208cc00b017e3a4c09887f30f7604647758109015202ea08cc00b017e3a4c09880ff10120a64851809f0d460464862840f03ea0bd208cc00b005a0462098c00b0532190c851809f005a34c4a0b90c51dd6046615988b3023628f205fc00b0046437c31f80bf0456089c8519015023243a42ae887701fe34c463e90c5074641c208cc1530045035e00580231a7e1fe442e855d133243a205fc9d7004502ee00580230176000c01b84af27d6433204fc00b013e428c11090de813f002c011820f1bda05340058023013e3bac7498109041e37b405f86a3005a17e486f81f527d2405462e838b08a902fe10289d6813f002c0aa8023001600b410280412aa6015404f85af1abe358429580cb02b602f406b9014817b0abcaca4077817a2872029c05305523e3202bc05305523eca018c00b236900b60058031202a00b410280be806300b408c8022805b002c01680571dd6))) (q (ReplayFast.packedGroup 6 0x3634031892282a7001c0198013068e24d43368b5480db001c7ca80eb196a0a8c038806d1bfa100412e40ef800e3e540758cb5054601c41be8ddc817f0dbc010809e81530084a9a4087800e0f9a031c00723fe273c5aa4033803a004c01986bb010e0e241c980bf0dee02a44918d1f01de08ac04f8015056e090401f894f00c503be0a980ef045d054e00380a9002609ec0ec8263002a41dc17482bf14a502a635a8165015218cc42b812a8153001c02b822f00960aec15e869f07760ed4054815302fa1d743f783f282cb1bdc1288057000e012c1da8141286a02b446181928283001c0b240bf8046021c1158707002600cc35a86c1017e05040ed892b0e8e16b40b587510a7d05ae14282b70251050600380bf2da6021c112822b0e0e00cc1c983890d820a2c00e85ef12aa0f9446583bb076a0a9c57b82e50282106429c82c4817f00cc35d86b50c6e16cc0e7870f068e0d2415a83aa810f00cc04380bf045a0ac414140bf80661aec0098749010e05ac4b4900d017d05ae3a486c1003a26842bc83490d5a32bc1184087802600cc35d86b50e921bdcc0b891f039e1c3c0438199025749742964087810e08b4077c2b1013d00ce01980130dfe49fc3a49817235a03bc2ef85a91a3e25a41ae83610cde027a077c6ff00661d24c0b88c71092069c05fc19b047e0ce2043c27b02a900ce37f8393017e00cc3a180130afe4de40438923033617044a2823f060e027c0e38014810f00ac0038086817f001c00987270e5624d44968087810e012c1dd8165000e0fec6648868810f0e44493805680671bfc0098747279e00cc043809d87f608fc22783b2810f1bfc0cc8014806700cc04386ff0e8e06649e78cf50056144c296963b0ec219bc2ef835d10de04aa043c08703b2023a043c6ff0e8e0c2cb1d8605279e598c67a8705010e0894047c23f013d021e00980872cfa0bd2043c393071208bc0cd85bb2fe2005493a85971f4a1224299809c80671bfc3a3870f061658ea00ec7290f5a00cc3a3874f003a595416494da803b1eb40198729003a1d1cb8885e5113e1adc35e96a50eb64a0c0438155011e13c432a80af283a04041178061179e165a047c5e50e5200cc00e96750f5a5c4444f86b70d7a5a9411a8365025205ac40f8014810f004c9858381011d007600387ad062a00742af8394803b52dc3d6801d28f61bfc3ab86ae803b001c19a83152c62004c35f9439003a2d1401187290f5a4b0c0a5813f0d7a1adc2f2867b03321bdc672860102665ce43e88495077a17d421a8a19143a140450d401d800e1afcb1894390d7a1ac435b8335062a00cc3d687290bca008c9e781cf06be012c043818511b20072043c7ad066a1adc35880330e520c5401193cf039e0d7c02586f702e2004cbdb86bd2c620f2c04380bf0bc203ba19ac0330f5a1ca40108c3c862b00cc937426382661bdc08a4185800e21b45a283cd0309023e1d1808e81df001ca0783b707dd00ceb52800700661eb407787730e8601b42d885a920ee28c400a931f24a20404094809b045640b409c83028167001c46e839507d100ce2d685b10b521eb439496a50eb64af4bd686a30066001c015801d01f204fc05880b3000e2bc463c8af28167001c0d98b6b2e622db2058c007016500ce00396a50b6202c4019424b8cd6098a10fc93504c624aa0abc00711b902fe2a7860511c621b2007c00f017e000206bc007287903469a986771c0a210c1d840678056019a050c1370669019e03680070142019c668824b07fe516a050c00700ce1e6466880a1238e1ca42f2824b0096035c2af83ff257a0e5411a83bb004604540ed814d19ea55ec06840d7800e33443cc80a12461034615a938f22ae177c10f40a1800e092c668878b07fe03442d485ad0b62012c20f945b0bd60974050833d0eca43fc6e090fc81a3001c66885ad0a7a1e6439492bd0d86035c0038cd10b5a14f43948799257a1b24361875b04962f8c0ab83410c2e03444a283a30229034600396cb19a216b429e87990e524af43648157068213b412583ff09ae16a45f1966305ea0c5400385a90b5a1e6441485b10f16012c068841f28b602843b28ea322063bd43759024862b001c3cc8cd12e6a157c18a4341800e1e6466897350abe1d2431b8315ad82001c3cc8cd10e524af42af824b0f565d344754157800e1e646688729257a157c3ad85b104960e543a18157022a008c0ed871681af001c66886970c5e035a155c5c1033508d600390768413001ca1d4067800e1e64668872900ce4ffa0bbc00728b5019e003838b29560e4c3d58799172e07a439492bd0d46035c3a1824b07fa5d643ad8719078e0dac605884912b2087c369820900ce0554047d00d011d019e003838b29560e4c3d58799172e07a412583c717c608d41558177018e0914033801c8413012c40288070cba47541a0831517f1035e3cc87290e8e16c4003804b083e1e6463a917d0f4a516a003c00726c65dbcae9820901ae008a1f7cacd144501de4778f8300ee012a148c3390335002e00582908473002c11c42638016098a1f5c00b0aad0fa6005840287cb002c4d943e380165b921f0c00b13990f760058576862f002c18b43d380161b9a1e7c00b13c10eae00583aa80e7002c03943cb80163e820b9c00b02e50c16005830483db002c0f6433980160ce21e4c00b2ff1) (q (ReplayFast.packedGroup 6 0x1c1534461800e199a22fc0071df10bae00382ea88ab001cb684453800e129a228c00711610f7e00383de889f001c4b340f9800e03e220cc00708310b3600382cc815b001c056444d800e20fa225c007167d111600397b28887001c59d4441800e575a21fc007158110f60038aa280f3001c03c443b800e540221cc0071b3110de0038a788863001c325420d800e08320f0c00703c10a8e00382a2885f001c7ca4423800e108a216c0070d9510ae00397228853001c6a040c5800e0312213c0072f9510960038c48882f001c66740eb800e03aa20ac0071b110d5e00383568823001c658440f800e4f1a205c00727b5102600388c4872b001c1ca4407800e31b2201c007192910060038bc287fb001c64643f1800e2da21f7c00718c90fa60038c9087cf001c52543e5800e29721e8c00714050f3e0038a64879b001c64b43c3800e2bc21dfc00717890ef60038b6a8767001c52f43b1800e328a1d7c00715e50eae0038c68874b001c64d4381800e32921bec00719410dee0038c9286df001c5e4436b800e2f1a1b0c00717950d7e0038bcc86bb001c5774349800e2bda1a2c00715b90d0e0038af88683001c555433d800e1ed219cc00719510cd60038c4e865f001c6234325800e2ec2190c00718950c5e0038c4c860f001c61f4305800e2b3a17ac00716dd0bb60038b5685cf001c5b642e5800e2d2216dc00716e10b260038b72858b001c54b42bf800e102215ec007193d092e0038c508433001c65341f9840a07e44364187868a4472077c5ef0045033600383ce816704fc05992b7086a2c6447f8b90816729ec58588ff170901c602583c280d7001c434404d800e004400e813f016603bc92981ff009a0864300817310d10136003957100d603340c3807107a23e544c2804c8433001cba380b10432092c02582a310d21d8c6fe424b87861ec470a84d1065a55a46da4219800e03143cf8e150e36324c0df8a7a80e3001c058806b030e01bc038842c83ff001c1d780b301de08649298011003a04fc3a481ff0dfe19ec2689569057a2b1c1df83c883ff092c27980230e0e55a4299929e81df16b404340b38022007442480ef0c0258eca838605016607fcbcb86d9102507feaf492512c7618140ff86012a0e19ec09f925309e60af600380b1167e21b438283c3094e14cc1db8be717b22ee437e8bde816703bc31780b281df57a401140b3800e1434af4884900224944009813f0e42598c49586050eba0eac0ff83c70336173c2f0931b01662d1c83b40b3800e0e5405988dd169e001c00e8dc701de55c40358187064a21a215dd5cd27c102d6014824501690a1604a80b08507166c93c42638772000212ec5bb0335096624a80b08133026405841df8a122fda0c8cc07016105f6a7d802282d70f0c37d800a805f0ffc1a18957005d054e08a8cc5013d02c60b581530162508400e819082d705f4058816b07fe26e40ef8b030b6218645d941718b821d4c1d2416b82fa02c48fe81710eb605aa0b8d1fd02a605f40ef8b031036062a0a9c0b1037a001c0a9817103220ffc8fe8a6e82e305c40a9c19104b20a1c0a986db0162082c16d8b4a84b30b9c05841718162054c0b8420bad2a1d6c1ff83690ada1c4c17c419182fa02c45d9817d137202c40a98b7f002a23fc0b54185800e1b6c3da806482fb05f40c88185016206f4185818b15fe00ac2cd83b705da2bea0c8c185016206440ef817d15be082c1858afe82fb06140588c0b02f9077e0de80b0830b061405841c791ea00520a9c1b70163071c00e800703be318c0588c890baa071c6458cb50eaa1c9412c8a5b061600ac4bb8c811f86054c2118ac923e22efc6224259800e077c6318c8b0e4a02c464481bb15da302c8fe8977078e115c015883483bf381c058c0071912071c4c88b67016206d400e8a5b191632d46058755190a25dc38d802b1902074c631915f104e01ec09f9647252a0eec33d88f503b3091414241d38e3617545d583d90e4a4d444538457096249f20e3c0071912066c00385e11902019c64385df12ee4e64432865d190a071c0e08aec838f001c6448007190e019c6058c85038e219438d865d11323074ada8258838f001c6438067190a51b4afc961b2a9657ea0d3c149002905f600385b1002606dc3ba89a5034e18640be89e2834f004c2d8861916f2082c5ac4185836e06f45be8b01136a16c430c818483230644b7381a7036e2df20d3d6e7036e05f20c8c1bd036e381c54c4185837e29c20bec7a9181600745bc882716fe166c1db871b027e07ba0b8c1bf140905ae0de8b0282a7001c641815316ee26bc0de8afd037e16c430c8a6a82a7001c0db8c82825712dc036c47d05b1018e14e84b703e900ce00983e103220c82013c1cf05e90046003801d0066054c01382ff1356077c2b587fb07820042013c1530066018c0368027004619bc317812a80db015c025837b065a0cbc1358e2080c7054c03181990045018e01180070066004c036868f0d1624ac5aa866d060a3634031406d800e054c02b803302d600740b8874716aa22f42d8809b2b3601b20b8c00700ae1d240b5801d0b020d3c0438d6702fe3e5419e82a3062e074c1118fd282d7004c2d6802303321d1c04396d323fe1c9c6b3892d2a0e1d240bf88ca82cb045c08f4153811e00cc054834709a2004c49a803302a6) (ReplayFast.packedGroup 6 0x10400a800d007e004cac980230cde605c495804d00b610ec1b2806a80b7564c0119817002619bc49593fe809b010400a95930046605c00980bf0cde24ac9ff830b00820054ac98023302e02fc337804d039607fc0158696809b0aac1cf805b0bce36f40338799002a003401f80bf05d2044c48a81430192013202dc0670f320054006803f00b6066c2ef80bf0226050c0a0804c80b700543cc80412b2602fc03c8067025e14ec0308799008200540068013004619bc268805b02962c2202dc0670dee1e6401f8b070e16016c665895f085d01e6030804b00820054006803f005e02fc11a841f03f6052c0bc8181089a01e438d8765033608fc2dd85bd2b2a23acaf4837f1dfd0186030804b07760ed422640618336177c015806700961e6400a813f025e14cc27f853b01620eec15383b506f619c41d24041801a0f2c00a803f002602fc1ca83650e5a026c1cb8e0700c201fc02080cb015e04dc09c96eb283a13c415982c280c3097449e404187960d9400a812f09120c2c0508b39033500360098015025201042f3819b005616f400680bf015e01841ca81430292060c8fe88f518be258c1d1967901920da4393872b0e7a128c09d80b70c3200ba05bc103016e019c2a181c527d902de26886fe80c3381c020c00d0082178c094801500c202fc05782b30746066c07b85bd0bbe0e54928835506a6222c2758597026614ccabd87450e86019c1ef80b70d3a0c0a030c0410252004c00a80bf015e018407480f311ea08d2030c129017e02bc02085e3002a04fc07b839506ca066c1e4834d06961cb4b7585df2c864944011888b09d619ec09985332af6165c033869b0e8a21b40328453076e02e2020c00d025200540688143029202fc065806101ee0acc00a819b079216ec1a7804081ef04a400a8143029202fc0658061033616ec02085fd01cb10541e440d1846a04cc09480150336177c2f080bf24a24c7c080823f1356008cbfd86fb002102e616b817681470c140d982e4801b003409480bf0566066c1d185df0bc2032405c827b01a2553cb1d80a281a304a405f800d0566032405c827b0cf600540cd85df0b7a16ec1d180af027e004c0518315126a1c64b1d86052c72112c0fc80d106521bec39f8133163a05ea068c44b03f20d7c1b0836b0eaa166c94a40b9825202fc00682b3019200540cd85e10bbe173c1d180af027e008c01095e905fe079490c87490bf202e405887992c721b6c47e80d106d64adc20040d1804657a4210823b0866106c098829f041e0d8c0e840c9875a13d401140b980ce04a42fc963911fa008caf48749067a0da43948df91a9a49442cc80f7026613fc2f688650cba02e41b0834103820daa05cc1bd11ae062a006c1290026005405f80af001a008c0f1890511ea0b4a006c0bf01720054064800d029e00ac337869d2ff65574aa786972c76605c19e87290e9a160c0518de3047e07f2064c0bf025202bc009801503c600a409c83c8817302e40948013002a02fc05780d1120a23d406481572bd2590c46040d1801a017c02e878d2276055a064c129017e02bc05c8013002a23d40ab96db046a008c09481330a661bec27880c8817304a40098015086600bc09981e3061602e415c82cd11fe039448180d1004207fc37d8022817302fc0338433005e004c0f1830b026613fc1938129002a04fc05788f505de1a7405c836106820dac38d8ddb07190bbe00a801303c604a405788f50616008c169d64307910b3629982b9015e040400886fb071e0d1a15cc115013e1becac941e38252017489d8019001a0bdc00a41298252078a139c41b04e50a3e9b582af03c717d401741cb80ae078c0ce417b82f600ba087c1cb021d0a261ae867d0691029604180a4843b06f407c4211805e0bbc0da816c83f706fc22a4195853e065423c8210839706f416b86830199043e07c868302ed03c613f828908fa09e2076c1c3051e11f4169400b892a002c05840cd953606dc1ae40ad8a7602c2035c09b127900be017806b02de08d2035c0ad005e01ac06680f1036e2842066c0ad036e0074035810f005e033421a80ed114221540e3c031183905c6011955f013d043e0e380ac821300740334085810a02c2076c0ad005e01ac50683b70e365924a518607140d02b6015840908320f9405684ff087a140c10e83b2815b00bc1e88473015a119c41383e6815b119c1f38419027e007403380ad0296113c6ff8434815b0b3420c402f81da0cdc056801502120da409c813f07fe1a6c07687eb021e0dd417e833700d658d439783b7005e17dc21a402f86d204e41d483ff0bce177c0a785a9067607ec017410981da01ac0e381bd134a043c084802b14f9042660584350b36175408483b706da1854018833282130bf460584350b36057419b83b706da18540b889d107c602c45249777144a37140f4810903961d0415c41c78f5201aa076c06b1c0e0f9c0de89a5021e1fac52c406b88fe01ac46a8483148e120454683cf005629ec37e8a81252615d407681c689075bb403544818902043c1e787eb29a112060de83ce88ff53441e7447588d202c2239c1b3021d098e33f826288cf0cdc056443d887a0f9429383e881171c040f38114800f001c045425f800e097a187c007061d075e00381d687e7001c1f94387800e0e1a0bdc00702f50b1e00382c6854f)))) (q (q (ReplayFast.packedGroup 6 0x4efc0068e0701422584101823106e6049c0eb40a1867a1d2203dd7fb0339016e0cd85df002a02cc155833f28de0cf400a804b073e42c4015807b016a00fc0944033873e00ac019951101ce3f0c2b6859309fa0cf402d8e1d014102ce02282e88143012c015800d02520ca4115817080b70ad436381528067492c025802b00b60034099809700660cf465580a08067004c00a805b026600fc09780bb1c0e027c01181ad01b200344908139122e42c404b88ff0336177c2de804b0056179c081803306520c0cb1d83ed0e8618141b3403380261b6c01180b1241a04fc02581a10dea00cc3a0822901660edc05f83eb018a0a640de82c115a5031613b810504f102fe13082cb04ca1f5c0f94033ad82181401940bb802a004c099800d012e02c40cd85df0056068408180ba80f75fec9d5405b802a01ec058853b001a025c05e833d002623fc0cd85df2c86016c36a82910d3a0dcc0de88fa817b0034858802b004605c4aae91411c0e080a03dc015005611dc29e80130336177c0d0810300f602ee00280b3837a02ca05bc3b5003102ce02580b280f702dc0cd85df002a00ac23b9747009601ec01140b78336177c00a803f024e0ba203dc41b02d50016006807b05560cfc47f819b0bbe4c7c2e785bd2496381c015813f008a1dc4b21891705d2240c1b482912a220f1cb3e80b7076e001205bc04b0082018c0998097016200b4216842308060ff43aa82ba80c7012c08184ff005a11dc29d833d2e02018c10684250431018e8858eb90cc6449a020c79f07620eac1e68ac9064100b6058859b24e6405a002c0c70ee2010405b813300b613fc29d80b1000a1e7c38d859b202e21440f7884d0b72498c65d40058162016c0008917040a01042f3802d00c600140958b33044a0a7c149873f06220a9205bc001018e1dc402080970456049c0588239032a04d421084310e020e1c2ce86a303be0f3203dc2ab067e23fc0cd85df263e492c1dd8019007e01e41748139052213d41268691004501de0df820880e316c448395650bd101be025810d09ea09ec06d806f062601c406f406f9bb2045c74040678b5e02c2025c109008302ec0338799017a012c058806f2b42204c29d866918b2257404b804080df00bc033804b016202ec2148799037603ac62a82d5085d012e02585150199012e02580670f32107c03d80b700de3f0c015830b088a031405f841680df032403d80b70096107c05e8799005e06ec0758c0b0aea105c0638077256610bc03780150292050c4b1844509be033601580c480ef02ec2ba85b10f32212406692ad257e0e4c386892b132e378c100963b146a02bc03b40cd817610a421f842e81931e64064802f037644b407540c980f602dc18584170096107c03387991f8600ac22280bf018901ee3cc81b301d644b40d980eb036a00bc605847700ce069c01582a32e26031420b81a10096107c05d8799061e0afc03d90f10a66111405fc0310ce102deb0280b6817b10e43d187a913b902ee0338799002102de22182da8143106c08c409b88160b9a045c1b3078501fe705847b220501ee1ea8411049501e600a803f05ed01b6210819480d7232c058405b867a0192029c4970161013610e80cc80330134000806b00a60064058826f00da0a8200cc05b02660134000805b0a6e14ec03280190106109a00cc04d0002045409481e70031014e077804d809a0f1404f404d809a014c005863112b5014e026869d009a01940298399063e0cf43ad84c680a75fec026c05b009a01e429d80530162012c02b919502d501e609681e70e09013602d86fb001600ac026405b805e048402d40718096059202dc12303ea01ac13382550002093c0a289270d3a014e26286fb0a6a01c405840198dbe1ba413c400580321bec00086f90046014c002802f024200bc08d81f4800b1b6c08185390a76465405880ed01e2016c0fa829d00c600dc002405b80a20a648d8883080a7006437d802300021be405e8053016201ac23e805b0a7209bc8ca82a080d709bc0fa405b824200ba029c001017a186c36d84770a7600bc07780530c82195c43b887901fe218402d82cf1055016e14e81f51a8a09fa029c1c3022e0b8200cc13300310136096808b0c62014a00cc123005d00360208015001a013403c809b00320cf4394802b00d61d3200cc07900820054006803f003226ac17b8023027202ea00cc019009a1eb4006801500f2026c02d80bf008200fc009830b24a6054429d8137027201ec01183dd126a1bd42689531063a08fc03f80a1016e1aac55340b7837a2aba050c1bd156d01fe1af83250d560efa03dd5e905fe44dc3a64019809a1eb4006801500f2026c1b2805b017e010401f819b05ee16ec2ef8019026e04e49298b07079236dc09782b32c7203244758ccb048e57a417f87010e9a5e5cad9407980b6013405f8015001a00fc009807b0286032c014807902fa26ac1224079805601340208015067a1ca445f806babd20186011862f02e1016e02680bf002a003401f802f00b6050c0bc81130352018410881fa80c301343d68061001a0054020805b030205e405f803f0026066c2dd85bd163a07742cb90e3048a09242348b810fc206643804061801a005401f80bf0082013402d8143022605e40d487390e5a1c9c18483e1135608fc072405b802a0c2c286404d817e) (q (ReplayFast.packedGroup 6 0x22c0d983c31816209c48883cc8117060404540cf809600140678193086e06041a141938a06174c24f86ab09c64f0c940954d07b60b6a07cc0970019033e0258269210a4ae406781e081af00ac07c40bd81be035a007c02b017a064c342800e84631e240af421f836a06ec162421d8bca057a10cc0e700a5048e36d827480cb048c03241a78db6069a0a0c6db0281084636d942882671b6c09940618db601820b8c6db02e1054e36d8152841f087c03240118022019204ec09d00c9082e36d8cc484131b6c1754207926a0192100c6db2ff507fe36d88e483fb1b6c3bb41fb8db61ee20fcc6db166d07d636d842683df1b6c21241e98db60de20f3c6db29fd079636d91b883c71b6c34e41df8db655720eec6db1029075e36d84c283a71b6caa741d18db640120e5c6db0da9071e3358064838b1bec03241c38dee01920e0c6bf00c906be36d86d283571b6c367417d89a201920afc6db067904666b7810a80bb2a94663805d01f5044612080288207046c0888e1e81c711f46c84063a0a606bc6e6403b8076016c23e80628177042c37881188153064c05d84790631015e06f80a8808711c407184f680735fc4081401b8356267c0d5830b0092015c01c8049013e0734079815f00860d6c0be801b0c0205f402581c1067a17943c284628073012404f80f3056600e20d5c04901e606ac021809f055e00e601c80c8835703cc0d5815f8c6205f209ac3f3060204d2079c1c3038a057c07984c50c6201240b8415f838a03c40af81c7098a04cc37d80490396027c05780fb00be06820e5c04b0219071e11f8049013d057e0e280ef01e2012400281c702be027a0e3c1c501e201240d040e18092008c4c9863101c1048e024812309a2008a0e2c1c30c6213143ff92410245070e024802280ab02bc02a80fa833b067437886e504f10706b328a1f00c906f61848154809318e402481ab9276066a0d3c7491bf20cf20b4c0f300c9059e01b8822826f491c0d581a723f6059c0b4813723fa032c07a82ab00f2011417c8605035b080c0d041a7834e06ae04f804523f604dc8fe82f6834f47ec0b3813723fa001492380af019601e407d8045051e0686117800c833b084c3708280801300241898dac83330394029415f89e204a20a7c15f029d065607280b0831b0dcc37f80648317160c2c981048307025c01741818276457a0bfc13902fe0bda0bec4cd02f71c0403240f788ea03bc07b41798096274438c825681af035c032416d8a3a05aea3688650cba071a0b2c47501de13ea00ec01d00c902b6056806482af1b04032414f81ce165a0a5c0992d4d035e0798475020902a60728104812b0e242d8809317d5019604a81bf00c9029606f84750161020e949898c80cb02540328e070105025600280648107214c032808318ea0864392821900ca012c0dd818b23fa302c1e382bd070217642cd875523e2147401583e8810701940d0816d0355019606b83df029e0e4c1b7814b10a6029403287290702012c0419735257a302c18b9439057a07a438d9035012a02a4103414f87be16c4052923100c9052e1ef80d70702020c04a915e8207040cb8b414582065fba0a0c103300104ce081854281f7040c07d40fd820603f2017c133005d04be097802e81df03bc01740ad815a00ba04bc097005d04ee142802e824f049c0174089811200ba074c0e9005d01f603e802e81c7038c01740dd81ba00ba002c005005d04d60c6833882630ddc08f412d8ba20a0a092c25502490096012875e82570bc422f412388ee116a084c47708b902c624c80b0820b124405840f7892602c2079c52f016103c624580b081df14c405840ed891202c204bc0970161024604880b081d7123c05840e788da02c2072c46b0161037e2d680b081b71e8454540d7836e020e17a808301ad03661dc801880cb036403281b70701019606c833d036e08640d981b70096062c04a915f00ca302c42982c7057a181c2cd81d307d1025602581b5005e0254605802b01620af440e83e881b30cf406bc2f5172a0edc03240d1873a05541fc8de2816702cc7044093812600ba066c5072a910326096802e818b04540658128817f3f741969110817b0f4c13582531cd102ee05d826b133902ee150826704c100ee01d8018816b102c23040b3a22611f488040a1a24201ee708847d2211018e069897b05b1016e0698ea304da0a8202bc243013d00ce7248e171a7e38e2016c04b00590016019801d000900ce1058005a4960012016c057124e0672002c05b002a00b4022800d2fc602c47e180330336177c2e7804b05d2031c00280d703be0e92016c05b001a5f8c05880151f8600cc09f819b0bbe173c025802b004619ec70380410b36018c016871b252a108c3aa840280c7035c1d2879506f5016e019819b0bbe012c00a802b067a016c07386d500c6003401180bd2a0e025c0938cab143e097c880406380b6039c36a80d9067a00cc00a813f0336177c2e785bd009600ac2f381c9008a1dc447f8903122e590c050967b00f62124b2989c50e761d0c6628605168e0d9c1b98041092a018c1c0407b83920054022890300b60284b3d802b00960cf403d819b0bbe23fcb2180e70daa0aac4a287e31c0e0a4409d81db0729028600a81c90336177c47f964305560554015804b067a016c858819b0bbe1dc407386d50066) (ReplayFast.packedGroup 6 0x5b6007802b03cd05a62e4800e82c7003c01581e482c35d5c007415f8056541a0aed37f001d055eada800e82ab003c01581de8297003c01581dc828f075c00741458056074c007412fa782003a088d259001d043e007802b282504360f1800e81f7464400740f1974a003a073c02b0fa103960e8800e81c3072c00740d98dc2003a066c2f1001d032e171800e817b0b4400740b78dde003a056c6e9001d02a633f800e813b19f4007409180562094007408f8056100a046c02b07f9022e015879e810b00ac1f8408380560fba040c6ed001d01e628b800e80e71bc4007406f8a36003a036c51f001d0196293800e80c706bc007405d8356003a02bc651001d0156290800e80731e9c007402d80560dea013c02b06b9007616e800e8037057c007401980560cba00bc02b17090046015800f0402098a007c0170376003400d800f0972004400e8019005a08cc1178389004e00e406f8085032a080a01cc02b00ca177c0704027801e006c25c8011004d00b6007801b09720044024802780da096200ec00f0026006c25c801900c5003e008801b001e004c031801b002e0074013809f00ba15d41c98081011a26f40a180ca804f0074008800f0026006c2f38049045600b401385750b6202044de8459015e05741b288cf003e04542b982070b2d009e036801d8022003c009801d0eea037c03780390092076c115810500ae16443a68027022a2e040bd40278056071c34280268073006c008806f002e027c01180550072062c0d44039805600e2037c02b017a012401180398616350a007c02b002e003c28e85230132022a00fc15d1826020a008c01f0022006c009803902ba023400a8c13028618a201cc01100da05a2016c013002e152c9dc85df0b5225548ae80390e3e1ce4107401f802205a400d801709720172008c01b0022007c0ae80190036007c0ae816300f1007e015801b002e05140a5801101be179c00c809101e203b400f806f005a04dc0a3808e805b1c9c0259489005a266439c963b275500b6a44872d005a071439e838f07820ebc1b68ae480df01e400c401f8b2e453c2a88151204d00460158017028a037c079801f029600442c285510a96409cba48052803f03cc06f801b0b26058c0ae807900a50046015801f0026005c0a2808500de00440e2807302220452037c02b003e004c00b8145010a037c00d85e7013a01bc0578115038e05f410381c50b2e5b4c072802680df006c2f381d90026037c0258017038e081c0e2806f0b2e5b4c1c2810c813b00ac0098017028a012c01480fb00e602440e2810c803f00ac00d8017028a004c0428063003e005c07d81a880df004c06f80170046027c0be8207038a165cb69801101ca03b40e7806e810b037c04280e7043203cc058408f837e00ac1e3801d0036005c1ae8349075e14742cd845707ee1c941a24019816e00641dd834880db005c02ec1bf0056012c1ae8349103a0c2c1d7401d80da017400e834280db0174036801d067101b6015804b1816017400e83b1002e05b42014063813a076c047401b80da017400b81b505b6302c173802b01b2218c8df8847002e0fc400d82e50096007416480cd2f9e0ef417681790b6205a4031401b805602b41f8801b05b6007416480d90152219206cc02b002e0fc428e804b28da033e60582e6803700ac0258017015a0fc428e801b27720b9ca368863237e0a1c1648095078e0fd4176889305b5025611f830d0335006e015801707e214742e9804b012a006c1de86a30382127c27193c305921de43bf8753078e1072056c1b5002d02a644c804b0eaa1a0c1dd9620812b055c00d408b837e0d72036c01700ba06d4162400980120752031c16108ea178c05e80a50e5a0e2c8c3914f091901760df8016807707c41ff875b07360172012d30b02a9005e025800d002e00ec2d883932086018a00bc02b001a005c002802500da03641dc802d021e022404b8001038a02541e280a880db0c2c0158005009a01b404580ad002a04fc067408b801a0e24002801d05560054017812f011205fc1ab406d8056009400b83b70652022c0c1830b00ca01b2045c02501e607142108362802f005c002803b0171005e00b8063000a02e200bc015001a004c002801708b202e202dc2692109009602d81e1013e0054006808b000a009411f819b0bbe494400e82bf079204e46f181510c0a02240d641e180b6078408a808b000a00940108015047e0bdc09c83c9003a0afa0f0c02b0042022c34280a7855600540aa813905ed016e02d8019011600141dd817680b7016c016c02b009600b41c8405b8056022c00280a7015a0714011804d27d6016c0e1c19b088e177c05a40a78056022c002800d0112025c0bb83bb021e000412880a9012b00ac6d7408b811600ee0158c0b001a0054049814903da00bc01680ad038a042401d408b8026003400a8063002e1162031c00d012600bc07980ad025200540a18149040a012c00988f5018a032c05381c50386018c8cd8ef2804b0054045872d001a0e2447b92d9007e0092045c09501160014051419387760062045c02b000a022c1f880950881022e00e808a804b0054049822b044e009417b408b8326022c00a4193815a060e0c1800c811704fc04a808b0bc60014155839f1b7a012c067d2b70169025604a800c8117012c00280cf077a))) (q (ReplayFast.packedGroup 6 0x1bca368b3110ca04fc4d6400780061e640cd85df000e022c02a816a800f0054003802f87260032003c003034e006c3a2873d033616f42ef809d005e076401b813f00f20014928800d07124c940cf812900d208ac04f80b5000e2af201bc001077600dc0108022806f0a1ca2a8597033e13a4238846f2b3a080c0948005079616d4051402f8336177c01b8079013a00140198047005e445c87e8ea9221a1c6c23e827d079602d2017c04f06fe08ac017404f8066013c003809e809f02fc1094047807e00ba01bc0470211002e0e380a90015000e02580590006071c005c3bb0001000e00180590066002c0009129065a3fb2005c0030066027c0058007006d002e0018033001602ec02780731fca0cb488e404f9d620474889400b8016046c758400b8006027c0aa80d902363ae400581951c3d00de892810b065a3fa2001c03300060464319810d021e05347589059224638340558196800700cc02c80030c6604340e9810f029a197c06c8eb920be384c05581250f9e463c11e4003809201cc0c3800300f608ac0064003826201248848037009e0814115822502e640c408b80350c8a000a027c131022a06340d5805f009e40c40b98051022e01d401a80c080bf0f2c075808680b300cc33d80ad023100ce0258741006618bc08781cb0c5e0514b1d968d0bbe058a019c023009600544e286370e821d0c073805900660964039808100fd016602c811480bb00ac0354059831a0164276812880b319d40ec819900ba1b1403140578c5e024201ec1c901ba005422c80a6806b008c02481d1006a3ad40568eb0806b00340118049150a00d427f802904560ca201ac4b72242187c0c68023040a012454281150f62028407780e52062190498386590f9900ce0598258805300140068015012e024c09f819b0bbe00a404d844701ad00a609680b48017031c00380b70205001e0e38073016e036400386210436002c01a823f0066015c7568eb901e63a9c01e87e70fd203fc4058d3f0052397475080e5035a19241fc80ef2d7e038a02bc0330016001c0e3810d00c2016402f80f300ad017e03981c7021a001c005803300c2188410d8035065a3aaa02cc1c70c42086c01a80d9065a3ada02bc1c7021a0184019823f000e188410d800b006a19bc02b805f007a1f9c3f480ff101634fc01480591cad015e0e3810d00c200cc00386210436002c01a81ad0f12015c02fc32d1d49015e310821b006a00f43f4880b00520cb474f4033838e001c310821b001600d406c80b700e609dc0fb811f01e60a8401e87e701fe1f6469f82e101ca06b426b878905520a6c06a4029881a0a6c179400b8066071c0058007001a022403e8127021a0734122802900ae01840ba8331042e04e418d818880af01841958313065a3b0c09c8ee2806704a400681c7021a08bc147805f046602bc0aa820306a2244c1e4400b8cde00cc0ee8007021a01cc02b800b00c2002419680c280af19bc0c84033800e0434039800d011200cc0898007021a01cc02b8061055a0cc410a81390636088202bc10d06560c4c1968061211604e47ae4033851a01841968efa800f068407c866f0342064406c81c7021a01cc0038fe11c8e3f440198f7500ae0784766405780e6043400381a100ae02dc7f280d91fc200cc7ba866f03223f440e38e47006e07cc15b841b03860a547e48059838a0242019c10d00c2016409e822907423eaa003c66f0342064406c81c7021a049c00680071fae09c47678e4d00c2059c7f787d310ea34fc7bd822906463ec2003c1a1024e015c3378191021a071c003803304c23dcc765841b052e1a8469f403380ae001c0ad81a1024e00cc1e38413034a491c042844702470c2c173403382b602dc0868033083609cc12d826505be0ad409184d70dd500ce0ad81a1024e071c08681db1c7234e401941db82b602dc08681c702ce1f4c43a8d3f1efe003c7b8415b821a071c0d0800d045a022409380b71da2056c70b8ec5083600dc0e1828b052a3b243c483890be60afa0e1c2f3101a202c43a87bb23be5042003c1a1001a01f404981270cde064405b810d035a0ac4202800703860132003cfdb1d961e240038fc6834303640e3810d03b6077c0798b4d02524b340d041df83b6043433780731b5a11f40c88fd083b719bc0ed81dd832209620edc1c7021a03cc07781db03ba03949db81df1b2636ac6bd8da303c300dc69d882283bf02dc35981df1da2385c76281e10faa3b2a0f0c28b052a048c76441dfa0121f143e380ff0f76208c01941dd81b23f5c6d88ecf1c9a00dc111844883b70434006822f000a13c20c8c6310121051e3188147021e0642035c13301e611d4035400f8462003a0d3c21d001d02ee05d800e8247048c0074141834e003a015c02b0282003a0ecc00f005608420cec19d001d04ce007802b02650426015810880c3003c0158060808300ac020404d805601320b8c00f005605c20ebc02b0512003a0a9c02b02a6003a0c2c185001d0756287800e83a7003c015820a83a307ac007412b8256003a0e7c209001d072e588800e838f00ac100800e838b07fc00741c18ab6003a06dc0db001d068e0d1800e835f083400741ad83fa003a0d5c1fb001d06a6015842b001d06560fc800e83175f1c007417f801e00ac0fa417d83de003a0bdc00f005607a20bccc8f001d) (q (ReplayFast.packedGroup 6 0xc0ce80bb001e0c9a000c011000e027400b80010032024400180df00620c2c42440118012001c00a813f013a005c0008019012213fc01c80110d120c2c05a88490006050200cc009000e13fc04e8017000200e4008862f0006050401880df0b520d6405a4017876e0022008c009076e00640c2400b837e002600481c700161d6c39480150022005c1fc82fb073a052c1cd8139021a18c412b895524a2054401f800d122608ca00bc009001600540a28155038e0a1c1d4875b002e074c0688de3048a0da400684592d82000c0bb40178012051400a81c700161d6c12380d080231d6c0e3805702da091c1fc8024801700540038009002204fc025806f0016066c00d85df0052057c1d892b701be00b2008c00b08a2002c002813707f600741254009801600240108015002e008c00f8010802f005400b83ff026d005e00b80088047002c2284017800e012c0da80168043001c004804b00de04cc0da81bb0046446400d800703463aa41438107007603f477b401780ee00dc00b4009800e0084025806f28da219432e859b002a04fc98b800b00121c6c19c4009800e008402580050012009c01b8176804f1ca40cd85bd0b76005406f813b0286053c0a480c48043001c002800b0336177c1d8837d016a02740018001054e009a004c009000e174c02580f1074e2192004c00900560014010830b005e06cc1d7837d0126000c1b580cb004d00be00281228057001c2e9804b01e2219403781b5005606ec0119119074e006c00b801987fe006200bc0cf043d0026003806f002e00ac0044023800e002c04e81a903ae1fac19c40098242002200bc0070ba6012c07888650cba001401083a9002e008c003800503360e7c00a80c90bbe010c09f80dd11ea4c4405a4023802e032400385d3009603c4432865d018e016c0cd80150bbe04fc98883cc802f0014010872903b2497c00b4021800e174c02580f110ca002c1d383b1086e302c1a14017800e1d6c0ec85e30ba6012c07888650cba2104037801702fe0e9c06980bd097a0c8424e8dbc802f001c39483a903b2178c002819b002a045401185bd0bbe04fc0228245262201c405a401183760d0a005c02100165bb4008802f002e0b6a017c00b00220084b768076802f002c3ba801b225a001c3ba804b0022002c0378c0b06fa51b4431859b0a920084b7684070e4a056442c8465026a05741d280e9000e012c037946d10ca166c2eb91ef0d46059427e85bf2d690046003802100161dd400d912d18161d542ed96ed00220b9c1d58169036a1c941ec83cd025e005a008c0070eaa1c6c0e0400b800e0084008804b0692075c01785db058a002c9a88344805f0084924803480170fd40058094802f04ec00b4021800e1dd40108079005e0014025801b005200cc8af803d0726000c1b0833505b6062c203403d8b62063a019c007009600441a48305058a0e0c8e080fa805f001c01080790eea006c0194021800e1dd401780e1035e0084002804b003600d4605818100820afc87c8037026900d60038011069205a41e140218eea012c00d8020805f1dd400d802f09fe03bc019c033225a00cc02580070ba600d419a84070e4a0f5c06d8c0b0b360df201ac0070ba602743aa801d060e00d445388ad113221ac3b4946d0e32359c19040358e4a2eac3bd916d05c900ce008801d060900be00387750036012c23a80df00220294082814700de00a488c812b0132075a016c0532da600cc93f4011802206ec0024021800e01b43ba813302fa038488d4019826e0052008c04b002205bc05c8007036605a41de40118eea004400382db003601bc2d1939b10ca06ec0148017074e048a00bc00701be03bc07b81470221004600881bb01de060a008c1b1000e1dd400d8035000e05bc05c80790eea006c014800d0252000cc0b809102e219bc010803c800f001c01681bf000a001c0db8016800f001c01c80110032000c013801b0651009e39485e5002a16c400982ab033616f458e824501a2182c0a94019803206fc0034019800a0132003c015000e00bc0134007800e04fc00c8c0b0096022c59884ff00aa037c09d8ab3016100be00c800502de013200cc019003606d404287eb005d00c63a687490e52006a00cc00700321c643a440198032166c2d1808b1816009a00cc06500964f244318865237e22640ab8031010606d40428c75011e1d540bc889302c200641e3808d047e03d440c8370806306ec01396e7006100be0dd80268007000c39e802f0e8a00cc4aa80490bbe05ea017c0030e8a000c0038011008e00bc0d38365005604cc02e84750b2e005401f9454805f00bc00180070022011c3a28015000a0edc0d3879906ca4c7c928801b001a0e24992859700a204a4143804e80a304fc27f80ed0456008c05a804d0cf61a22027c19f0201011e0038047000a00cc0178183009e06e405a404f80f20132023c0cd000f0c2c00187990036001c0dd8047009e00dc1d7404f80060e4c3cc801b000e06ec0238037039d011e01387eb006306d40424007800a000c3cc8033000e011c0428051011606cc013813b0326013c079803080a3359c0d9840e8063001404281b30062009c598813b03aa0294046404f800a02144aa808b036600c40138b31027613fc12c4047800a011c18582e7036600bc1d7404780061e6401bc71b013a) (ReplayFast.packedGroup 2 0xb000a0024007804b001a03c443280011816001c001400d8016001400080130022002c08a800d028a060c09382ab002a019c11b81430379004e00681290016025a008c013015e0054006800b000a1164000c0010171001e1d38006801f174c0034009836e0022001cb910003002400080170072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39391 : (runProg 6 (evenMask 217) (s39391,get4 s39391 0) p39391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h48 h70 h78 h88 h90 h93 h112 h116 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s39391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,Z7522,(R u1 Z3 1)⟩,⟨Z986,Z4772,Z986,Z986⟩,⟨Z1615,Z5448,Z1615,Z1615⟩,⟨(R u113 Z2510 113),(R Z6869 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z175,Z3810,(R Z7713 u116 116),Z175⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z4887 u126 126),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1859,Z5753,Z1859,Z1859⟩,⟨Z2750,(R Z6991 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z352,(R Z4116 u126 126),Z7822,Z352⟩,⟨(R Z1280 u29 29),(R Z5027 u126 126),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2050,Z6160,Z2050,Z2050⟩,⟨(R (R Z2889 u88 88) u116 116),Z7169,(R (R Z2889 u88 88) u116 116),(R (R Z2889 u88 88) u116 116)⟩⟩,⟨⟨Z606,Z4486,Z606,Z606⟩,⟨Z1444,Z5286,Z1444,Z1444⟩,⟨(R u107 Z2229 107),(R Z6720 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3238,Z7412,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z7544,(R u65 Z29 65)⟩,⟨(R u24 Z1007 24),Z4795,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u24 (R u16 Z1642 16) 24),Z5481,(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u49 Z2526 49),(R Z6902 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,Z3878,(R Z7736 u116 116),Z191⟩,⟨Z1160,(R Z4935 u126 126),Z1160,Z1160⟩,⟨(R u109 Z1918 109),(R Z5777 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2786 u126 126),(R Z7015 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4230,(R Z7845 u116 116),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u26 Z1319 26),(R Z5056 u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u48 Z2066 48),Z6320,(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7220,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z724,Z4574,Z724,Z724⟩,⟨(R u93 Z1501 93),Z5318,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u48 (R u43 Z2247 43) 48),Z6760,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨(R u48 Z3272 48),Z7442,(R u48 Z3272 48),(R u48 Z3272 48)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,Z7593,(R u65 Z64 65)⟩,⟨Z1071,Z4818,Z1071,Z1071⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5524,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6937 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z271 u14 14),Z4002,Z7769,(R Z271 u14 14)⟩,⟨(R Z1195 u88 88),Z4958,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1972,Z5827,Z1972,Z1972⟩,⟨Z2823,Z7049,Z2823,Z2823⟩⟩,⟨⟨(R u26 Z475 26),Z4316,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1381,Z5218,Z1381,Z1381⟩,⟨Z2098,Z6422,Z2098,Z2098⟩,⟨(R u124 Z3091 124),Z7256,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4628,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u78 Z1548 78) 93),Z5373,(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u109 Z2316 109),Z6805,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,Z7458,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7632,(R u65 Z127 65)⟩,⟨Z1104,Z4862,Z1104,Z1104⟩,⟨Z1781,(R Z5586 u126 126),Z1781,Z1781⟩,⟨(R u49 Z2682 49),(R Z6961 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,Z4062,(R Z7788 u116 116),Z332⟩,⟨(R u24 Z1213 24),Z4994,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2020 u47 47),(R Z6042 u70 70),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u24 Z2847 24),Z7124,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u107 Z548 107),Z4376,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1408,Z5254,Z1408,Z1408⟩,⟨Z2201,Z6588,Z2201,Z2201⟩,⟨Z3169,(R Z7283 u116 116),Z3169,Z3169⟩⟩,⟨⟨(R Z931 u90 90),Z4734,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u93 Z1599 93),Z5404,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6843 u116 116),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3434,Z7476,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,Z7528,(R u1 Z14 1)⟩,⟨Z991,Z4777,Z991,Z991⟩,⟨Z1623,Z5465,Z1623,Z1623⟩,⟨(R u113 Z2514 113),Z6873,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z179,Z3817,Z7719,Z179⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4899 u126 126),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1870,(R Z5759 u126 126),Z1870,Z1870⟩,⟨Z2760,(R Z7000 u70 70),Z2760,Z2760⟩⟩,⟨⟨(R u24 Z356 24),Z4192,Z7829,(R u24 Z356 24)⟩,⟨(R Z1304 u90 90),Z5032,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u48 Z2054 48),Z6208,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2893,Z7193,Z2893,Z2893⟩⟩,⟨⟨(R Z613 u80 80),Z4500,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 Z1448 124),Z5292,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2234 107),(R Z6724 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3246,Z7416,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7555,(R u65 Z34 65)⟩,⟨Z1023,Z4801,Z1023,Z1023⟩,⟨Z1652,Z5487,Z1652,Z1652⟩,⟨(R u49 Z2530 49),(R Z6907 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,Z7740,(R u1 Z195 1)⟩,⟨Z1167,Z4940,Z1167,Z1167⟩,⟨(R u109 Z1931 109),(R Z5788 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2797,(R Z7023 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4246 u126 126),Z7851,(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1323 26),Z5198,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2076,Z6334,Z2076,Z2076⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7238,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4586,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 (R Z1513 u77 77) 93),Z5323,(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6784,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u48 Z3280 48),Z7446,(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,Z7601,(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),Z4825,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1754,Z5544,Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R (R Z6941 u70 70) u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z308,Z4016,Z7776,Z308⟩,⟨(R Z1199 u88 88),(R Z4964 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1986,Z5842,Z1986,Z1986⟩,⟨Z2830,Z7074,Z2830,Z2830⟩⟩,⟨⟨(R u78 Z496 78),Z4337,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1387,Z5225,Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6438,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7260 u116 116),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4648,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1577,Z5378,Z1577,Z1577⟩,⟨(R u109 Z2323 109),Z6814,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3353,Z7462,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3761,Z7695,Z141⟩,⟨(R u24 Z1108 24),Z4868,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u107 Z1815 107),Z5666,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2708 113),(R Z6965 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z336,Z4074,Z7792,Z336⟩,⟨(R u24 Z1217 24),(R Z5000 u126 126),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2028,(R Z6060 u70 70),Z2028,Z2028⟩,⟨(R u24 Z2853 24),(R Z7140 u116 116),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u107 Z557 107),Z4392,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1412,Z5269,Z1412,Z1412⟩,⟨Z2205,Z6626,Z2205,Z2205⟩,⟨Z3179,Z7289,Z3179,Z3179⟩⟩,⟨⟨Z941,Z4739,Z941,Z941⟩,⟨Z1603,Z5419,Z1603,Z1603⟩,⟨(R u48 (R u16 Z2451 16) 48),Z6850,(R u48 (R u16 Z2451 16) 48),(R u48 (R u16 Z2451 16) 48)⟩,⟨Z3489,(R Z7482 u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,Z7533,(R u65 Z21 65)⟩,⟨(R u24 Z995 24),Z4783,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u16 Z1631 16),(R Z5471 u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2518 113),Z6880,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z183,Z3861,(R Z7724 u116 116),Z183⟩,⟨(R u24 Z1151 24),Z4922,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1884 u116 116),Z5764,(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2773,(R (R Z7004 u70 70) u116 116),Z2773,Z2773⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4200,(R Z7835 u116 116),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u26 Z1311 26),Z5038,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u48 Z2058 48),Z6296,(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨(R u113 Z2928 113),(R Z7197 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4554,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 Z1458 124),(R Z5301 u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2238 107),(R Z6730 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3260,Z7422,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z7563,(R u1 Z38 1)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4806,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R Z1672 u80 80) u88 88),Z5493,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R (R Z6912 u70 70) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3974,Z7755,(R u65 Z233 65)⟩,⟨Z1187,Z4946,Z1187,Z1187⟩,⟨Z1955,Z5798,Z1955,Z1955⟩,⟨Z2815,(R (R Z7030 u70 70) u116 116),Z2815,Z2815⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4254,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u26 Z1327 26),Z5207,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2082,Z6350,Z2082,Z2082⟩,⟨(R u107 Z3041 107),Z7242,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z782 16),Z4596,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5330,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6790,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3299,Z7450,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,Z7614,(R u1 Z91 1)⟩,⟨(R u24 Z1096 24),Z4842,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1769,Z5550,Z1769,Z1769⟩,⟨Z2647,(R Z6945 u70 70),Z2647,Z2647⟩⟩,⟨⟨Z321,Z4028,Z7780,Z321⟩,⟨(R u24 Z1205 24),Z4970,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z1993 u70 70),(R Z5871 u126 126),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2835,Z7081,Z2835,Z2835⟩⟩,⟨⟨(R Z509 u90 90),Z4348,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1391,Z5231,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6520,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R Z3104 u116 116) 124),Z7264,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z883,Z4680,Z883,Z883⟩,⟨Z1581,Z5386,Z1581,Z1581⟩,⟨(R u48 (R u45 Z2330 45) 48),Z6830,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z3373,Z7468,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z161,Z3767,Z7701,Z161⟩,⟨Z1112,(R Z4874 u126 126),Z1112,Z1112⟩,⟨(R u107 Z1828 107),Z5676,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2718 113),(R Z6970 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z344,Z4088,Z7797,Z344⟩,⟨(R u24 Z1221 24),Z5014,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2038,(R Z6076 u70 70),Z2038,Z2038⟩,⟨(R u24 Z2859 24),Z7144,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4414 u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u26 Z1416 26),(R Z5275 u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2214 43),Z6708,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3183,Z7403,Z3183,Z3183⟩⟩,⟨⟨Z960,Z4744,Z960,Z960⟩,⟨Z1607,Z5424,Z1607,Z1607⟩,⟨(R u49 Z2491 49),Z6854,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3498,Z7488,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7537,(R u65 Z25 65)⟩,⟨(R u24 Z1001 24),Z4790,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u24 Z1636 24),Z5475,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨Z2522,(R Z6892 u70 70),Z2522,Z2522⟩⟩,⟨⟨Z187,Z3874,Z7732,Z187⟩,⟨(R u24 Z1155 24),Z4928,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1888 u116 116),Z5770,(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R Z2782 u126 126),(R Z7008 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z366,Z4216,Z7839,Z366⟩,⟨(R u26 Z1315 26),(R Z5045 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2062,Z6310,Z2062,Z2062⟩,⟨Z2946,Z7206,Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4562,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1494 93),(R Z5312 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2242,Z6747,Z2242,Z2242⟩,⟨Z3264,Z7437,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3653,(R Z7583 u116 116),(R u1 Z43 1)⟩,⟨(R Z1064 u29 29),Z4812,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R (R Z1676 u80 80) u88 88),(R Z5504 u126 126),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R Z6932 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,Z3986,Z7763,Z263⟩,⟨Z1191,Z4952,Z1191,Z1191⟩,⟨Z1964,Z5819,Z1964,Z1964⟩,⟨Z2819,(R Z7035 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z440 65),Z4288,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1361,Z5213,Z1361,Z1361⟩,⟨Z2091,Z6406,Z2091,Z2091⟩,⟨(R u124 Z3079 124),Z7247,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z794 16),Z4618,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1534,(R Z5338 u126 126),Z1534,Z1534⟩,⟨(R u45 Z2309 45),Z6797,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3319,Z7454,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R Z7626 u116 116),(R u65 Z117 65)⟩,⟨Z1100,Z4848,Z1100,Z1100⟩,⟨Z1774,Z5573,Z1774,Z1774⟩,⟨(R Z2652 u60 60),(R (R Z6954 u70 70) u116 116),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z328,Z4046,Z7784,Z328⟩,⟨(R u24 Z1209 24),(R Z4977 u126 126),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2002,Z5988,Z2002,Z2002⟩,⟨Z2839,Z7094,Z2839,Z2839⟩⟩,⟨⟨(R u43 Z531 43),(R Z4364 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1395,Z5249,Z1395,Z1395⟩,⟨Z2177,(R Z6552 u116 116),Z2177,Z2177⟩,⟨(R u109 Z3145 109),Z7274,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z921,(R Z4716 u126 126),Z921,Z921⟩,⟨Z1591,(R Z5395 u126 126),Z1591,Z1591⟩,⟨(R u45 Z2335 45),Z6838,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3382,Z7472,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z167,Z3794,Z7708,Z167⟩,⟨Z1126,Z4879,Z1126,Z1126⟩,⟨Z1849,Z5694,Z1849,Z1849⟩,⟨(R u113 Z2726 113),(R Z6986 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z348,Z4098,Z7816,Z348⟩,⟨(R u24 Z1226 24),Z5020,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2046,Z6118,Z2046,Z2046⟩,⟨Z2874,Z7160,Z2874,Z2874⟩⟩,⟨⟨Z593,Z4474,Z593,Z593⟩,⟨(R u26 Z1424 26),Z5279,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6714 u70 70),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z3232 u47 47),Z7407,(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨Z982,Z4750,Z982,Z982⟩,⟨(R u93 Z1611 93),Z5444,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2506 113),Z6860,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,Z7512,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,Z7523,(R u1 Z4 1)⟩,⟨Z988,Z4774,Z988,Z988⟩,⟨Z1616,Z5450,Z1616,Z1616⟩,⟨(R u113 Z2511 113),Z6870,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z176,Z3811,Z7714,Z176⟩,⟨(R (R Z1144 u70 70) u88 88),Z4890,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1862,Z5754,Z1862,Z1862⟩,⟨Z2754,(R Z6992 u70 70),Z2754,Z2754⟩⟩,⟨⟨Z353,Z4118,(R Z7823 u116 116),Z353⟩,⟨(R u93 Z1292 93),Z5028,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u48 Z2051 48),Z6174,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨(R Z2890 u88 88),Z7189,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z607,Z4488,Z607,Z607⟩,⟨Z1445,Z5288,Z1445,Z1445⟩,⟨(R u107 Z2230 107),(R Z6721 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3239,Z7413,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,Z7545,(R u65 Z30 65)⟩,⟨(R u24 Z1008 24),(R Z4797 u126 126),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u24 Z1643 24),Z5482,(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨(R u49 Z2527 49),(R Z6903 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z192,Z3880,Z7737,Z192⟩,⟨Z1161,Z4936,Z1161,Z1161⟩,⟨(R u109 Z1924 109),Z5778,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2787,(R Z7018 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u24 Z372 24),Z4232,(R Z7847 u116 116),(R u24 Z372 24)⟩,⟨(R u26 Z1320 26),Z5193,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u48 Z2067 48),Z6326,(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z2999,Z7223,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z729 16),Z4576,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1503 93),Z5319,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u48 (R u43 Z2249 43) 48),Z6779,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨(R u48 Z3274 48),Z7443,(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,Z7598,(R u65 Z65 65)⟩,⟨Z1072,Z4820,Z1072,Z1072⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5526,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6938 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z272 u14 14),Z4004,Z7770,(R Z272 u14 14)⟩,⟨(R Z1196 u88 88),Z4959,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,(R Z5833 u126 126),Z1975,Z1975⟩,⟨Z2827,Z7051,Z2827,Z2827⟩⟩,⟨⟨(R u78 Z486 78),Z4322,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1382,(R Z5220 u126 126),Z1382,Z1382⟩,⟨(R Z2099 u112 112),Z6426,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 Z3094 124),Z7257,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4636,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u78 Z1553 78) 93),Z5374,(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u109 Z2319 109),Z6809,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,Z7459,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z7688,(R u65 Z128 65)⟩,⟨Z1105,Z4864,Z1105,Z1105⟩,⟨Z1782,Z5663,Z1782,Z1782⟩,⟨(R u49 Z2686 49),(R Z6962 u70 70),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z333,Z4064,(R Z7789 u116 116),Z333⟩,⟨(R u24 Z1214 24),Z4995,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2021 u47 47),(R Z6044 u70 70),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u24 Z2849 24),Z7126,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R u107 Z551 107),Z4382,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1409,(R Z5256 u126 126),Z1409,Z1409⟩,⟨Z2202,Z6598,Z2202,Z2202⟩,⟨Z3171,(R Z7284 u116 116),Z3171,Z3171⟩⟩,⟨⟨Z932,Z4735,Z932,Z932⟩,⟨(R u93 Z1600 93),(R Z5413 u126 126),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6844,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3437,Z7477,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z7530,(R u1 Z18 1)⟩,⟨Z992,Z4778,Z992,Z992⟩,⟨Z1625,Z5466,Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R Z6874 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z180,Z3825,Z7721,Z180⟩,⟨Z1148,Z4900,Z1148,Z1148⟩,⟨Z1876,Z5760,Z1876,Z1876⟩,⟨Z2763,(R Z7001 u70 70),Z2763,Z2763⟩⟩,⟨⟨Z357,Z4194,Z7831,Z357⟩,⟨(R u26 Z1308 26),(R Z5034 u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2055,Z6212,Z2055,Z2055⟩,⟨(R u49 Z2902 49),Z7194,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4508 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1449 124),Z5294,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2235 107),(R Z6725 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3252,Z7417,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7557 u116 116),Z35⟩,⟨Z1029,Z4803,Z1029,Z1029⟩,⟨Z1655,Z5488,Z1655,Z1655⟩,⟨(R u49 Z2531 49),(R Z6908 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3884,Z7747,(R u1 Z200 1)⟩,⟨Z1174,Z4942,Z1174,Z1174⟩,⟨(R u109 Z1936 109),Z5789,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2807,(R Z7025 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4248 u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1324 26),Z5202,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2078,Z6336,Z2078,Z2078⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7239,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4588,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 (R Z1515 u77 77) 93),(R Z5325 u126 126),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u107 Z2272 107),Z6786,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u48 Z3284 48),Z7447,(R u48 Z3284 48),(R u48 Z3284 48)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3684,Z7602,(R Z87 u70 70)⟩,⟨(R u93 Z1083 93),Z4839,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1755,Z5545,Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R Z6942 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,Z4020,(R Z7777 u116 116),Z309⟩,⟨(R u24 Z1202 24),Z4965,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1990,(R Z5858 u126 126),Z1990,Z1990⟩,⟨Z2831,Z7075,Z2831,Z2831⟩⟩,⟨⟨(R u78 Z498 78),Z4338,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1388,Z5226,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6442,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z3101 124),Z7261,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4652,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1578,(R Z5380 u126 126),Z1578,Z1578⟩,⟨(R u109 Z2325 109),Z6815,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,Z7464,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z158,Z3762,Z7696,Z158⟩,⟨(R u24 Z1109 24),Z4869,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u107 Z1818 107),Z5668,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2712 113),(R (R Z6966 u70 70) u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z340,Z4076,Z7793,Z340⟩,⟨(R u24 Z1218 24),Z5001,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2029,(R Z6064 u70 70),Z2029,Z2029⟩,⟨(R u24 Z2855 24),Z7141,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R u107 Z558 107),Z4398,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1413,Z5270,Z1413,Z1413⟩,⟨Z2206,Z6628,Z2206,Z2206⟩,⟨Z3180,Z7292,Z3180,Z3180⟩⟩,⟨⟨Z957,Z4741,Z957,Z957⟩,⟨Z1604,Z5421,Z1604,Z1604⟩,⟨(R u48 (R u16 Z2455 16) 48),(R Z6851 u116 116),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨Z3491,Z7484,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,(R Z7534 u116 116),(R u65 Z22 65)⟩,⟨(R u24 Z996 24),Z4784,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u24 (R u16 Z1633 16) 24),Z5472,(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u113 Z2519 113),Z6882,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z184,Z3866,Z7727,Z184⟩,⟨(R u24 Z1152 24),Z4923,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1885,(R Z5766 u126 126),Z1885,Z1885⟩,⟨Z2776,(R Z7005 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u24 Z363 24),Z4206,(R Z7836 u116 116),(R u24 Z363 24)⟩,⟨(R u26 Z1312 26),(R Z5040 u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2059,Z6298,Z2059,Z2059⟩,⟨(R u113 Z2934 113),Z7198,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z716 78),Z4556,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u124 Z1459 124),Z5302,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2239 107),Z6733,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3261,Z7434,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z7565,(R u1 Z39 1)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4807,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R Z1673 u88 88),Z5495,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2555 113),(R Z6913 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3976,Z7758,(R u65 Z239 65)⟩,⟨Z1188,Z4948,Z1188,Z1188⟩,⟨Z1956,(R Z5812 u126 126),Z1956,Z1956⟩,⟨Z2816,(R Z7032 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4256,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1330 26),Z5208,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2085,Z6372,Z2085,Z2085⟩,⟨(R u107 Z3042 107),(R Z7243 u116 116),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4608,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1519,Z5331,Z1519,Z1519⟩,⟨(R u45 Z2299 45),Z6791,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3308 124),Z7451,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,Z7617,(R u1 Z100 1)⟩,⟨(R u24 Z1097 24),Z4843,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1770,Z5558,Z1770,Z1770⟩,⟨(R Z2649 u60 60),(R Z6946 u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z323,Z4036,Z7781,Z323⟩,⟨(R u24 Z1206 24),Z4971,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z1994 u70 70),Z5964,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2836,Z7086,Z2836,Z2836⟩⟩,⟨⟨Z512,Z4354,Z512,Z512⟩,⟨Z1392,(R Z5233 u126 126),Z1392,Z1392⟩,⟨Z2155,Z6530,Z2155,Z2155⟩,⟨Z3105,Z7268,Z3105,Z3105⟩⟩,⟨⟨(R u26 Z894 26),Z4690,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1582,(R Z5388 u126 126),Z1582,Z1582⟩,⟨(R u48 (R u45 Z2331 45) 48),Z6833,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z3375,(R Z7469 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z162,Z3769,Z7702,Z162⟩,⟨Z1113,Z4875,Z1113,Z1113⟩,⟨(R u107 Z1830 107),Z5681,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2719 113),(R Z6982 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z345,Z4092,(R Z7808 u116 116),Z345⟩,⟨(R u24 Z1222 24),Z5015,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2041,(R Z6080 u70 70),Z2041,Z2041⟩,⟨(R u24 Z2860 24),Z7152,(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨Z579,(R Z4416 u126 126),Z579,Z579⟩,⟨Z1418,Z5276,Z1418,Z1418⟩,⟨(R u43 Z2222 43),Z6710,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3184,Z7404,Z3184,Z3184⟩⟩,⟨⟨Z967,Z4745,Z967,Z967⟩,⟨Z1608,Z5425,Z1608,Z1608⟩,⟨(R u49 Z2492 49),Z6855,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3500,Z7492,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,Z7538,(R u65 Z26 65)⟩,⟨(R u24 Z1002 24),Z4791,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u24 (R u16 Z1639 16) 24),Z5477,(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u49 Z2523 49),(R Z6895 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z188,Z3875,Z7733,Z188⟩,⟨(R u24 Z1156 24),Z4929,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z1889 u116 116),(R Z5772 u126 126),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨Z2783,(R (R Z7011 u70 70) u116 116),Z2783,Z2783⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4220,Z7841,(R u24 (R u16 Z367 16) 24)⟩,⟨(R u26 Z1316 26),Z5046,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u48 Z2063 48),Z6312,(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨(R u26 Z2965 26),Z7211,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),Z4564,(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 Z1496 93),Z5313,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u48 (R u43 Z2243 43) 48),Z6751,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3266,Z7438,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,Z7584,(R u1 Z44 1)⟩,⟨Z1065,Z4814,Z1065,Z1065⟩,⟨(R (R Z1677 u80 80) u88 88),Z5505,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R Z2574 u116 116),(R Z6933 u70 70),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R Z268 u14 14),Z3988,Z7764,(R Z268 u14 14)⟩,⟨Z1192,Z4954,Z1192,Z1192⟩,⟨Z1966,Z5822,Z1966,Z1966⟩,⟨Z2820,(R Z7036 u70 70),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),(R Z4308 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,Z5214,Z1362,Z1362⟩,⟨Z2094,Z6410,Z2094,Z2094⟩,⟨(R u124 Z3082 124),Z7248,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z4620,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨(R u26 Z1537 26),Z5339,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2313 109),Z6800,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3320,Z7455,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z7628,(R u65 Z118 65)⟩,⟨Z1101,Z4859,Z1101,Z1101⟩,⟨Z1778,Z5576,Z1778,Z1778⟩,⟨(R Z2653 u60 60),(R Z6955 u70 70),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z329,Z4048,Z7785,Z329⟩,⟨(R u24 Z1210 24),Z4978,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2006,Z6006,Z2006,Z2006⟩,⟨Z2840,Z7098,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z542 107),Z4366,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1397,Z5250,Z1397,Z1397⟩,⟨Z2178,(R Z6582 u116 116),Z2178,Z2178⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7278 u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z922,Z4720,Z922,Z922⟩,⟨Z1592,Z5396,Z1592,Z1592⟩,⟨(R u45 Z2337 45),Z6839,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3388,Z7473,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z172,Z3795,Z7710,Z172⟩,⟨Z1128,(R Z4881 u126 126),Z1128,Z1128⟩,⟨Z1850,(R Z5703 u126 126),Z1850,Z1850⟩,⟨Z2734,(R (R Z6987 u70 70) u116 116),Z2734,Z2734⟩⟩,⟨⟨Z349,Z4106,Z7817,Z349⟩,⟨(R u24 Z1227 24),Z5021,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2047,Z6140,Z2047,Z2047⟩,⟨Z2880,Z7161,Z2880,Z2880⟩⟩,⟨⟨Z594,Z4476,Z594,Z594⟩,⟨(R u26 Z1425 26),Z5281,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2226 107),(R Z6716 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3234 u47 47),Z7408,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z983,Z4768,Z983,Z983⟩,⟨(R u93 Z1612 93),Z5445,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2507 113),Z6863,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3517,Z7513,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3538,Z7525,(R u1 Z8 1)⟩,⟨Z989,Z4775,Z989,Z989⟩,⟨Z1617,(R Z5452 u126 126),Z1617,Z1617⟩,⟨(R u113 Z2512 113),Z6871,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z177,Z3813,Z7716,Z177⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z4892 u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1863,Z5755,Z1863,Z1863⟩,⟨Z2757,(R Z6997 u70 70),Z2757,Z2757⟩⟩,⟨⟨Z354,Z4120,(R Z7826 u116 116),Z354⟩,⟨(R u93 Z1293 93),Z5029,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2052,Z6182,Z2052,Z2052⟩,⟨(R (R Z2891 u88 88) u116 116),Z7191,(R (R Z2891 u88 88) u116 116),(R (R Z2891 u88 88) u116 116)⟩⟩,⟨⟨Z611,Z4490,Z611,Z611⟩,⟨(R u124 Z1446 124),(R Z5290 u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2232 107),(R Z6722 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3241,Z7414,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3599,Z7548,(R u65 Z31 65)⟩,⟨Z1017,Z4798,Z1017,Z1017⟩,⟨(R u16 Z1644 16),Z5484,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2528 49),(R Z6904 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z193,Z3881,Z7738,Z193⟩,⟨Z1164,Z4937,Z1164,Z1164⟩,⟨(R u109 Z1925 109),(R Z5784 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2795,(R Z7020 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4238,(R Z7848 u116 116),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u26 Z1321 26),Z5194,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2068,Z6328,Z2068,Z2068⟩,⟨(R u43 Z3018 43),Z7225,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4582 u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1507 93),Z5320,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u43 Z2251 43),Z6782,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u48 Z3278 48),Z7444,(R u48 Z3278 48),(R u48 Z3278 48)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,Z7599,(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z4822,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1731,Z5542,Z1731,Z1731⟩,⟨(R u113 Z2612 113),(R Z6939 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z273 u14 14),Z4010,Z7772,(R Z273 u14 14)⟩,⟨(R Z1197 u88 88),Z4960,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1981,(R Z5837 u126 126),Z1981,Z1981⟩,⟨Z2828,Z7068,Z2828,Z2828⟩⟩,⟨⟨Z489,Z4330,Z489,Z489⟩,⟨Z1383,Z5221,Z1383,Z1383⟩,⟨(R Z2100 u112 112),(R Z6430 u116 116),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u124 Z3097 124),Z7258,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4644 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u78 Z1559 78),Z5375,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2320 109),Z6810,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,Z7460,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z7693,(R u65 Z130 65)⟩,⟨(R u24 Z1106 24),(R Z4866 u126 126),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1784,Z5664,Z1784,Z1784⟩,⟨(R u49 Z2688 49),(R Z6963 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z334,Z4066,(R Z7790 u116 116),Z334⟩,⟨(R u24 Z1215 24),Z4996,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2025,(R Z6050 u70 70),Z2025,Z2025⟩,⟨(R u24 Z2850 24),Z7138,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u107 Z554 107),Z4384,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1410,Z5257,Z1410,Z1410⟩,⟨Z2203,Z6600,Z2203,Z2203⟩,⟨Z3173,Z7287,Z3173,Z3173⟩⟩,⟨⟨(R Z933 u90 90),Z4736,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u93 Z1601 93),Z5414,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6847,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3439,Z7478,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z7531,(R u65 Z19 65)⟩,⟨Z993,Z4780,Z993,Z993⟩,⟨(R u24 Z1627 24),Z5467,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2516 113),(R Z6877 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z181,Z3830,Z7722,Z181⟩,⟨(R u24 Z1149 24),(R Z4903 u126 126),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1878,Z5761,Z1878,Z1878⟩,⟨Z2764,(R Z7002 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u24 Z359 24),Z4196,(R Z7833 u116 116),(R u24 Z359 24)⟩,⟨(R u26 Z1309 26),Z5035,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2056,(R Z6216 u116 116),Z2056,Z2056⟩,⟨(R u113 Z2921 113),Z7195,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z615,Z4510,Z615,Z615⟩,⟨Z1456,Z5297,Z1456,Z1456⟩,⟨(R u107 Z2236 107),(R (R Z6726 u70 70) u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3255,Z7419,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7561,(R u1 Z36 1)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4804,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1658,Z5490,Z1658,Z1658⟩,⟨(R u49 Z2532 49),(R Z6909 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3885,Z7752,(R u1 Z206 1)⟩,⟨Z1185,Z4944,Z1185,Z1185⟩,⟨Z1939,Z5790,Z1939,Z1939⟩,⟨Z2809,(R Z7026 u70 70),Z2809,Z2809⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4250,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1325 26),Z5204,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2079,Z6346,Z2079,Z2079⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7240,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4592,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 (R Z1516 u77 77) 93),Z5326,(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6787,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3295 124),(R Z7448 u116 116),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z7604,Z88⟩,⟨Z1091,Z4840,Z1091,Z1091⟩,⟨Z1756,Z5547,Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R Z6943 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,Z4024,Z7778,Z310⟩,⟨(R u24 Z1203 24),Z4967,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1991 u70 70),Z5859,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2833,Z7076,Z2833,Z2833⟩⟩,⟨⟨Z500,Z4340,Z500,Z500⟩,⟨Z1389,Z5227,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6446,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R Z3102 u116 116) 124),Z7262,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4668 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1579,Z5381,Z1579,Z1579⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6817,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3359,Z7466,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z7698,Z159⟩,⟨(R u24 Z1110 24),Z4870,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u107 Z1819 107),(R Z5670 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2713 113),(R Z6967 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z341,Z4082,Z7795,Z341⟩,⟨(R u24 Z1219 24),Z5012,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2032,(R Z6066 u70 70),Z2032,Z2032⟩,⟨(R u24 Z2856 24),Z7142,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z559,Z4406,Z559,Z559⟩,⟨(R u26 Z1414 26),Z5271,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2212 43),(R Z6688 u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3181,Z7401,Z3181,Z3181⟩⟩,⟨⟨Z958,Z4742,Z958,Z958⟩,⟨Z1605,Z5422,Z1605,Z1605⟩,⟨(R u48 (R Z2456 u47 47) 48),Z6852,(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,⟨Z3495,Z7485,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,Z7535,(R u65 Z23 65)⟩,⟨Z999,Z4785,Z999,Z999⟩,⟨(R u24 Z1634 24),Z5473,(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨(R u113 Z2520 113),Z6883,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z185,Z3868,Z7728,Z185⟩,⟨(R u24 Z1153 24),Z4925,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R Z1886 u116 116),Z5767,(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2779,(R Z7006 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u16 Z364 16),Z4208,Z7837,(R u16 Z364 16)⟩,⟨(R u26 Z1313 26),Z5041,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u48 Z2060 48),Z6300,(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R u113 Z2937 113),Z7200,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),Z4558,(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨(R Z1460 u90 90),(R Z5308 u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2240 107),Z6739,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3262,Z7435,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7566,(R u1 Z41 1)⟩,⟨Z1042,Z4809,Z1042,Z1042⟩,⟨(R Z1674 u80 80),(R Z5497 u126 126),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2556 113),(R Z6915 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z3982,(R Z7759 u116 116),(R (R Z244 u70 70) u77 77)⟩,⟨Z1189,(R Z4950 u126 126),Z1189,Z1189⟩,⟨Z1959,(R Z5816 u126 126),Z1959,Z1959⟩,⟨Z2817,(R Z7033 u70 70),Z2817,Z2817⟩⟩,⟨⟨(R u1 Z414 1),Z4274,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1333 26),Z5210,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2087,Z6376,Z2087,Z2087⟩,⟨(R u107 Z3044 107),Z7244,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z4614 u126 126),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨(R u26 Z1530 26),Z5332,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2300 45),Z6792,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3314 u112 112) u126 126),Z7452,(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,Z7619,(R u65 Z115 65)⟩,⟨(R u24 Z1098 24),Z4845,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1771,Z5560,Z1771,Z1771⟩,⟨(R Z2650 u60 60),(R Z6950 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z324,(R Z4042 u126 126),(R Z7782 u116 116),Z324⟩,⟨(R u24 Z1207 24),Z4973,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z1995 u70 70),Z5972,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2837,Z7089,Z2837,Z2837⟩⟩,⟨⟨(R u43 Z519 43),Z4356,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1393,Z5234,Z1393,Z1393⟩,⟨Z2175,Z6532,Z2175,Z2175⟩,⟨(R u45 Z3108 45),Z7270,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u26 Z898 26),Z4692,(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1589,Z5389,Z1589,Z1589⟩,⟨(R u48 (R u45 Z2332 45) 48),Z6835,(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨Z3378,Z7470,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z164,Z3774,Z7703,Z164⟩,⟨Z1114,Z4876,Z1114,Z1114⟩,⟨Z1833,Z5683,Z1833,Z1833⟩,⟨(R u113 Z2720 113),(R Z6984 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z346,Z4094,(R Z7811 u116 116),Z346⟩,⟨(R u24 Z1223 24),Z5017,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2043,(R Z6086 u70 70),Z2043,Z2043⟩,⟨Z2868,Z7154,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z582 16),Z4418,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1419,Z5277,Z1419,Z1419⟩,⟨(R u43 Z2223 43),Z6712,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3211,Z7405,Z3211,Z3211⟩⟩,⟨⟨Z969,Z4747,Z969,Z969⟩,⟨(R u93 Z1609 93),Z5427,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u49 Z2495 49),Z6857,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3501,Z7493,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,Z7542,(R u65 Z27 65)⟩,⟨Z1005,Z4792,Z1005,Z1005⟩,⟨(R u24 Z1640 24),(R Z5479 u126 126),(R u24 Z1640 24),(R u24 Z1640 24)⟩,⟨(R u49 Z2524 49),(R Z6897 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3876,Z7734,Z189⟩,⟨(R u24 Z1157 24),Z4931,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1890,Z5773,Z1890,Z1890⟩,⟨(R Z2784 u126 126),(R Z7012 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 Z368 16),Z4224,Z7842,(R u16 Z368 16)⟩,⟨(R u26 Z1317 26),(R Z5052 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u48 Z2064 48),Z6314,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨(R u124 Z2975 124),Z7213,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z4566,(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨(R u93 Z1497 93),Z5315,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u43 Z2244 43),Z6755,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u48 Z3267 48),Z7440,(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,Z7587,(R u1 Z45 1)⟩,⟨(R Z1067 u29 29),Z4816,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5508 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2575,(R Z6935 u70 70),Z2575,Z2575⟩⟩,⟨⟨(R Z269 u14 14),Z3992,Z7765,(R Z269 u14 14)⟩,⟨Z1193,Z4956,Z1193,Z1193⟩,⟨Z1967,Z5824,Z1967,Z1967⟩,⟨Z2821,Z7038,Z2821,Z2821⟩⟩,⟨⟨(R Z455 u77 77),Z4312,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1365,Z5215,Z1365,Z1365⟩,⟨(R Z2096 u112 112),Z6414,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u124 Z3085 124),Z7253,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),Z4624,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨(R (R Z1543 u14 14) u29 29),Z5353,(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u109 Z2314 109),(R Z6801 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3322,(R Z7456 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,Z7629,(R u65 Z125 65)⟩,⟨Z1102,Z4860,Z1102,Z1102⟩,⟨Z1779,(R Z5582 u126 126),Z1779,Z1779⟩,⟨(R Z2654 u60 60),(R Z6958 u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z330,Z4054,Z7786,Z330⟩,⟨(R u24 Z1211 24),Z4992,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z2017 u47 47),Z6008,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2841,Z7119,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z545 107),Z4368,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1403,Z5251,Z1403,Z1403⟩,⟨Z2197,(R Z6584 u116 116),Z2197,Z2197⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7281,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z925,(R Z4730 u126 126),Z925,Z925⟩,⟨(R Z1594 u29 29),Z5399,(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u109 Z2360 109),Z6841,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3432,(R Z7474 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z173,Z3799,Z7711,Z173⟩,⟨Z1130,Z4882,Z1130,Z1130⟩,⟨Z1853,Z5704,Z1853,Z1853⟩,⟨Z2748,(R Z6988 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z350,Z4108,Z7819,Z350⟩,⟨Z1254,Z5022,Z1254,Z1254⟩,⟨Z2048,Z6144,Z2048,Z2048⟩,⟨(R Z2887 u116 116),Z7167,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z599,Z4478,Z599,Z599⟩,⟨(R u26 Z1427 26),(R Z5283 u126 126),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2227 107),(R Z6717 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3235 u47 47),Z7409,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨Z984,Z4769,Z984,Z984⟩,⟨(R u93 Z1613 93),Z5446,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2508 113),Z6867,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3519,Z7518,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3539,(R Z7526 u116 116),(R u1 Z11 1)⟩,⟨(R u24 Z990 24),Z4776,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1618,Z5464,Z1618,Z1618⟩,⟨(R u113 Z2513 113),Z6872,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,Z3816,(R Z7718 u116 116),Z178⟩,⟨(R Z1146 u70 70),Z4893,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1867,Z5757,Z1867,Z1867⟩,⟨Z2758,(R Z6999 u70 70),Z2758,Z2758⟩⟩,⟨⟨(R u16 Z355 16),Z4190,Z7828,(R u16 Z355 16)⟩,⟨(R u93 Z1299 93),Z5030,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2053,Z6190,Z2053,Z2053⟩,⟨(R (R Z2892 u88 88) u116 116),Z7192,(R (R Z2892 u88 88) u116 116),(R (R Z2892 u88 88) u116 116)⟩⟩,⟨⟨(R Z612 u80 80),Z4498,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1447,Z5291,Z1447,Z1447⟩,⟨(R u107 Z2233 107),(R Z6723 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3242,Z7415,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3606,(R Z7552 u116 116),(R u65 Z32 65)⟩,⟨Z1018,Z4799,Z1018,Z1018⟩,⟨(R u24 (R u16 Z1645 16) 24),(R Z5486 u126 126),(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨(R u49 Z2529 49),(R Z6906 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3882,Z7739,Z194⟩,⟨Z1165,Z4938,Z1165,Z1165⟩,⟨(R u109 Z1930 109),Z5785,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2796,(R Z7021 u70 70),Z2796,Z2796⟩⟩,⟨⟨Z386,Z4240,Z7850,Z386⟩,⟨(R u26 Z1322 26),Z5196,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u48 Z2069 48),(R Z6332 u116 116),(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7226,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z767,(R Z4584 u126 126),Z767,Z767⟩,⟨(R u93 Z1510 93),Z5321,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u107 Z2270 107),Z6783,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3279,Z7445,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R Z7600 u116 116),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R Z4824 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1742,Z5543,Z1742,Z1742⟩,⟨(R u113 Z2613 113),(R Z6940 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z4012,Z7775,Z300⟩,⟨(R Z1198 u88 88),Z4962,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1983,Z5839,Z1983,Z1983⟩,⟨Z2829,Z7073,Z2829,Z2829⟩⟩,⟨⟨(R u78 Z492 78),Z4332,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1385,Z5223,Z1385,Z1385⟩,⟨(R Z2101 u112 112),Z6434,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u124 (R Z3099 u116 116) 124),Z7259,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4646,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1572,Z5376,Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z6812,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,Z7461,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3760,Z7694,Z139⟩,⟨(R u24 Z1107 24),Z4867,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u43 Z1789 43),Z5665,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),(R Z6964 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z335,Z4068,Z7791,Z335⟩,⟨(R u24 Z1216 24),Z4998,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2026,(R Z6052 u70 70),Z2026,Z2026⟩,⟨Z2852,Z7139,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z556 107),Z4388,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1411,Z5268,Z1411,Z1411⟩,⟨Z2204,Z6620,Z2204,Z2204⟩,⟨Z3176,Z7288,Z3176,Z3176⟩⟩,⟨⟨(R Z934 u90 90),Z4737,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u93 Z1602 93),(R Z5417 u126 126),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6849,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3488,(R Z7479 u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7532,(R u65 Z20 65)⟩,⟨(R u24 Z994 24),(R Z4782 u126 126),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u24 Z1630 24),Z5469,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2517 113),Z6879,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z3854,(R Z7723 u116 116),Z182⟩,⟨(R u24 Z1150 24),Z4921,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1881,Z5762,Z1881,Z1881⟩,⟨Z2772,(R Z7003 u70 70),Z2772,Z2772⟩⟩,⟨⟨Z360,Z4198,(R Z7834 u116 116),Z360⟩,⟨(R u26 Z1310 26),Z5036,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u48 Z2057 48),Z6232,(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R u113 Z2924 113),Z7196,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4512,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1457 124),Z5299,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2237 107),(R Z6727 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3258,Z7421,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7562,(R u1 Z37 1)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4805,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1664,(R Z5492 u126 126),Z1664,Z1664⟩,⟨(R u113 Z2553 113),(R Z6910 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,Z7753,(R u65 Z232 65)⟩,⟨Z1186,Z4945,Z1186,Z1186⟩,⟨Z1943,Z5792,Z1943,Z1943⟩,⟨Z2810,(R (R Z7027 u70 70) u116 116),Z2810,Z2810⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4252,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1326 26),(R Z5206 u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2081,Z6348,Z2081,Z2081⟩,⟨(R u107 Z3037 107),Z7241,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z776 u77 77),Z4594,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 (R Z1517 u77 77) 93),Z5328,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u107 Z2277 107),(R Z6788 u116 116),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3297 124),Z7449,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,Z7611,(R u1 Z89 1)⟩,⟨Z1095,Z4841,Z1095,Z1095⟩,⟨Z1768,(R Z5549 u126 126),Z1768,Z1768⟩,⟨(R Z2626 u116 116),(R Z6944 u70 70),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z320,Z4026,Z7779,Z320⟩,⟨(R u24 Z1204 24),Z4969,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z1992 u70 70),(R Z5862 u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2834,Z7079,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z503 78),Z4346,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1390,Z5229,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6448,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R Z3103 u116 116) 124),Z7263,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4672,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1580,Z5384,Z1580,Z1580⟩,⟨Z2329,Z6829,Z2329,Z2329⟩,⟨Z3372,Z7467,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z160,Z3765,Z7699,Z160⟩,⟨(R u24 Z1111 24),Z4872,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u107 Z1827 107),Z5671,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2714 113),(R Z6969 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z343,Z4084,Z7796,Z343⟩,⟨(R u24 Z1220 24),Z5013,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2035,(R Z6068 u70 70),Z2035,Z2035⟩,⟨(R u24 Z2858 24),Z7143,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z565,Z4408,Z565,Z565⟩,⟨(R u26 Z1415 26),Z5273,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2213 43),Z6696,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3182,Z7402,Z3182,Z3182⟩⟩,⟨⟨Z959,Z4743,Z959,Z959⟩,⟨Z1606,Z5423,Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6853,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3496,Z7486,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,Z7536,(R u65 Z24 65)⟩,⟨(R u24 Z1000 24),Z4789,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u16 Z1635 16),Z5474,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2521 113),(R Z6886 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z186,Z3873,Z7729,Z186⟩,⟨(R u24 Z1154 24),Z4927,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1887 u116 116),Z5768,(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R Z2781 u126 126),(R Z7007 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u24 Z365 24),Z4214,Z7838,(R u24 Z365 24)⟩,⟨(R u26 Z1314 26),Z5043,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2061,Z6306,Z2061,Z2061⟩,⟨Z2942,Z7201,Z2942,Z2942⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),Z4560,(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 Z1493 93),Z5309,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2241 107),Z6742,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3263,Z7436,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3652,Z7581,(R u1 Z42 1)⟩,⟨(R Z1063 u29 29),(R Z4811 u126 126),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R (R Z1675 u80 80) u88 88),Z5498,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z6916 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z257,Z3984,(R Z7760 u116 116),Z257⟩,⟨Z1190,Z4951,Z1190,Z1190⟩,⟨Z1962,Z5817,Z1962,Z1962⟩,⟨Z2818,(R Z7034 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),Z4276,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5212,Z1360,Z1360⟩,⟨Z2088,(R Z6384 u116 116),Z2088,Z2088⟩,⟨(R u107 Z3045 107),Z7246,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R Z4616 u126 126),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨(R u26 Z1532 26),Z5336,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2307 45),Z6796,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3318,Z7453,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R Z7623 u116 116),(R u65 Z116 65)⟩,⟨(R u24 Z1099 24),(R Z4847 u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1772,Z5566,Z1772,Z1772⟩,⟨Z2651,(R Z6951 u70 70),Z2651,Z2651⟩⟩,⟨⟨Z325,(R Z4044 u126 126),Z7783,Z325⟩,⟨(R u24 Z1208 24),Z4975,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1996,Z5978,Z1996,Z1996⟩,⟨Z2838,Z7091,Z2838,Z2838⟩⟩,⟨⟨(R u43 Z522 43),(R Z4362 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1394,Z5248,Z1394,Z1394⟩,⟨Z2176,Z6548,Z2176,Z2176⟩,⟨(R u109 Z3143 109),Z7271,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z906,(R Z4714 u126 126),Z906,Z906⟩,⟨Z1590,Z5391,Z1590,Z1590⟩,⟨(R u45 Z2334 45),Z6837,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3380,Z7471,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z166,Z3793,Z7704,Z166⟩,⟨Z1115,Z4877,Z1115,Z1115⟩,⟨Z1837,Z5689,Z1837,Z1837⟩,⟨(R u113 Z2725 113),(R Z6985 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z347,Z4096,Z7814,Z347⟩,⟨(R u24 Z1224 24),(R Z5019 u126 126),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2044,(R Z6100 u70 70),Z2044,Z2044⟩,⟨Z2869,Z7159,Z2869,Z2869⟩⟩,⟨⟨Z589,Z4420,Z589,Z589⟩,⟨Z1421,Z5278,Z1421,Z1421⟩,⟨(R u43 Z2224 43),(R Z6713 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3220,(R Z7406 u116 116),Z3220,Z3220⟩⟩,⟨⟨Z980,(R Z4749 u126 126),Z980,Z980⟩,⟨(R u93 Z1610 93),(R Z5429 u126 126),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2505 49),Z6859,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3505,Z7497,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,Z7543,(R u65 Z28 65)⟩,⟨(R u24 Z1006 24),Z4793,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u16 Z1641 16),Z5480,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2525 49),(R Z6900 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z190,Z3877,Z7735,Z190⟩,⟨(R u24 Z1158 24),Z4933,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z1892 45),Z5775,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2785 u126 126),(R Z7014 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u24 Z369 24),Z4228,(R Z7843 u116 116),(R u24 Z369 24)⟩,⟨(R u26 Z1318 26),Z5053,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2065,Z6316,Z2065,Z2065⟩,⟨(R u124 Z2986 124),Z7217,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4568,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u93 Z1499 93),Z5317,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u43 Z2246 43),Z6758,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3268,Z7441,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,Z7588,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4817,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5522,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6936 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z270,Z3996,Z7768,Z270⟩,⟨Z1194,Z4957,Z1194,Z1194⟩,⟨Z1969,(R Z5826 u126 126),Z1969,Z1969⟩,⟨Z2822,Z7044,Z2822,Z2822⟩⟩,⟨⟨Z459,Z4314,Z459,Z459⟩,⟨Z1371,Z5216,Z1371,Z1371⟩,⟨(R Z2097 u112 112),Z6418,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 Z3090 124),Z7255,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),Z4626,(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R u93 Z1547 93),Z5362,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2315 109),Z6802,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3326,Z7457,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7631,(R u65 Z126 65)⟩,⟨Z1103,Z4861,Z1103,Z1103⟩,⟨Z1780,Z5583,Z1780,Z1780⟩,⟨Z2681,(R Z6960 u70 70),Z2681,Z2681⟩⟩,⟨⟨Z331,Z4056,(R Z7787 u116 116),Z331⟩,⟨(R u24 Z1212 24),Z4993,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2018 u47 47),(R Z6012 u116 116),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u24 Z2844 24),(R Z7123 u116 116),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u107 Z547 107),Z4374,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1407,Z5252,Z1407,Z1407⟩,⟨Z2200,Z6586,Z2200,Z2200⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7282,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4732 u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1596 u29 29),(R Z5401 u126 126),(R Z1596 u29 29),(R Z1596 u29 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6842,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3433,Z7475,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z174,Z3800,Z7712,Z174⟩,⟨Z1139,Z4885,Z1139,Z1139⟩,⟨Z1856,(R Z5707 u126 126),Z1856,Z1856⟩,⟨Z2749,(R Z6990 u70 70),Z2749,Z2749⟩⟩,⟨⟨Z351,(R Z4114 u126 126),Z7821,Z351⟩,⟨(R u26 Z1258 26),Z5023,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2049,Z6156,Z2049,Z2049⟩,⟨(R (R Z2888 u88 88) u116 116),Z7168,(R (R Z2888 u88 88) u116 116),(R (R Z2888 u88 88) u116 116)⟩⟩,⟨⟨Z605,Z4484,Z605,Z605⟩,⟨(R Z1438 u60 60),Z5284,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u107 Z2228 107),(R Z6718 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3236 u47 47),Z7410,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨Z985,Z4770,Z985,Z985⟩,⟨(R u93 Z1614 93),Z5447,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2509 113),Z6868,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3521,Z7520,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39391 ok39391)
