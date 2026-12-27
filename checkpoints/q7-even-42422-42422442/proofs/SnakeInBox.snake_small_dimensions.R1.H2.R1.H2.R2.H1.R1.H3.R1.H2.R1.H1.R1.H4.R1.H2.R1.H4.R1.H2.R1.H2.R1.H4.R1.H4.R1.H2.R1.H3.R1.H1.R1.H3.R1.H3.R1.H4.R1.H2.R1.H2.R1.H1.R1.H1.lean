import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s32783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 57349) (lf 57349)) (node (lf 15637733541) (lf 139650057355316) (lf 15637733541) (lf 15637733541)) (node (lf 100344827885064449117683724) (lf 1062972118612672548) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577798375) (lf 130852622024752) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731907719) (lf 3342701) (lf 9731907719) (lf 9731907719)) (node (lf 1089973376486105250) (lf 1008916274136809500) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 114912858284177) (lf 1071984269629177960) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503584176538450182222) (lf 7674674290458467172394) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9346855575561) (lf 13691543628) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004372998078634) (lf 9371873829932193398836) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777753) (lf 6051171644292049518604) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 9003056050843736145988) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550660251) (lf 810727101253779472) (lf 12550660251) (lf 12550660251)) (node (lf 125908377215173) (lf 122604942131212) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345441489) (lf 936826793187737614) (lf 141302345441489) (lf 141302345441489)) (lf 17248952513))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 1342130965958639626) (lf 113263120072776) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886822541) (lf 1004403883382341674) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241481) (lf 1062957274937262148) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 7852171301) (lf 7084360459103108497438) (lf 7852171301) (lf 7852171301)) (node (lf 8855378520966094717072) (lf 6051171642093026263048) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946281) (lf 1044942872669356080) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417992841) (lf 98966985670684) (lf 88520417992841) (lf 88520417992841)) (node (lf 69823350956091) (lf 8855337980866691924032) (lf 69823350956091) (lf 69823350956091)) (node (lf 679963) (lf 936836692819181580) (lf 679963) (lf 679963)) (lf 8523833451)) (node (node (lf 88521357582479) (lf 7600977371862391160848) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893165191) (lf 1004410478573158414) (lf 13893165191) (lf 13893165191)) (node (lf 876611) (lf 1044923084413141012) (lf 876611) (lf 876611)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 129753983303820) (lf 139653010145376) (lf 129753983303820) (lf 129753983303820)) (node (lf 8781650092566125297862) (lf 122607894986800) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943787) (lf 1153012775078117412) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787531) (lf 3506559) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098977826827436180) (lf 9371954882630858309662) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974708232082422267924) (lf 936836692550746120) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107217) (lf 140753326932016) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 112161730093132) (lf 12013707411) (lf 12013707411)) (node (lf 140200551866527) (lf 8855446073854818779212) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056395) (lf 855760899175481356) (lf 2056395) (lf 2056395)) (lf 17248919773)) (node (node (lf 1008911880453079184) (lf 15033171996) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 110514274869385) (lf 1062972117538930708) (lf 110514274869385) (lf 110514274869385)) (node (lf 1597603) (lf 8560117993903508357140) (lf 1597603) (lf 1597603)) (lf 3473693))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 130854635782286) (lf 837768490630152220) (lf 130854635782286) (lf 130854635782286)) (node (lf 53331750395977) (lf 1004417078461595704) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177933) (lf 7674728330355460833316) (lf 16175177933) (lf 16175177933))) (node (node (lf 87420906365067) (lf 13087522846) (lf 87420906365067) (lf 87420906365067)) (node (lf 12886417588) (lf 7527109350565335220276) (lf 12886417588) (lf 12886417588)) (node (lf 12617996333166321254422) (lf 1044909887320358920) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 16577896691) (lf 8707908139066776682552) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087049461892) (lf 1080987068958376032) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140750441873568) (lf 950373879711924232) (lf 140750441873568) (lf 140750441873568)) (node (lf 1810637) (lf 720657313769357326) (lf 1810637) (lf 1810637)) (lf 141304358953199)) (node (node (lf 12148121765) (lf 12886310976) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 127558315409512) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 140748495519780) (lf 15638241445) (lf 15638241445)) (lf 3227943)))) (node (node (node (node (lf 155655) (lf 3244349) (lf 155655) (lf 155655)) (node (lf 12416491657) (lf 113262180548666) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082885) (lf 1004396186532397094) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911047) (lf 855781796473192498) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499205) (lf 3285391) (lf 110510650499205) (lf 110510650499205)) (node (lf 1482805) (lf 1008919572671741980) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 1099008066416705644) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058063) (lf 828760191729549360) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44531361898505) (lf 14228676692) (lf 44531361898505) (lf 44531361898505)) (node (lf 9224227823600260169882) (lf 7600923351756606799930) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288969) (lf 7010402336126691033100) (lf 6510288969) (lf 6510288969)) (node (lf 17114783987) (lf 9003056057440805912656) (lf 17114783987) (lf 17114783987))) (node (node (lf 1946378253) (lf 810742500590780432) (lf 1946378253) (lf 1946378253)) (node (lf 125907840311429) (lf 1004417075508805644) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005191888) (lf 1153022669206519822) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162371))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431499) (lf 139651399532616) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854107422429315212) (lf 1004410480452206634) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 1062963872007028816) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 8264979101420431556638) (lf 101716973740181) (lf 101716973740181)) (node (lf 696403) (lf 7674485120582419595272) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 140750642249776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114908697043081) (lf 109964249595932) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341791) (lf 8265069192104676802624) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608356753915930) (lf 1098966279404814348) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056427)) (node (node (lf 8191210140627843104918) (lf 8855364976076177129488) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874311) (lf 1071979316391034894) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990885) (lf 6789140490831622602772) (lf 1990885) (lf 1990885)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 11476983951) (lf 864777994168942620) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 122609505796144) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 1071946878650023972) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 94567664214032) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228325415) (lf 900818893063913524) (lf 4228325415) (lf 4228325415)) (node (lf 134705007206597) (lf 1098966279136378888) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347177) (lf 9002839868166017318962) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 864790095440904244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592313) (lf 1004379691844468744) (lf 4362592313) (lf 4362592313)) (node (lf 1810525) (lf 9002812825677532119052) (lf 1810525) (lf 1810525)) (lf 140754267570396)) (node (node (lf 352291) (lf 98966650126366) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 116009886548010) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 1153049057888632852) (lf 7852597349) (lf 7852597349)) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (node (lf 167133284139057) (lf 1144013269854748700) (lf 167133284139057) (lf 167133284139057)) (node (lf 53331750395921) (lf 1004417078864248894) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676909) (lf 8781587017975575740452) (lf 15906676909) (lf 15906676909))) (node (node (lf 113809185431687) (lf 1597612) (lf 113809185431687) (lf 113809185431687)) (node (lf 8254906427) (lf 9371783757939645825076) (lf 8254906427) (lf 8254906427)) (node (lf 2023641) (lf 7674674271766769500168) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 1153051259327840312) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563207) (lf 86871082516496) (lf 2080563207) (lf 2080563207)) (node (lf 1630403) (lf 1062972116733624328) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 936836692953399310) (lf 1040479) (lf 1040479)) (lf 140204310388927)) (node (node (lf 15369412773) (lf 14228488276) (lf 15369412773) (lf 15369412773)) (node (lf 15772262603) (lf 17181179987) (lf 15772262603) (lf 15772262603)) (node (lf 16443547845) (lf 1062940782262845478) (lf 16443547845) (lf 16443547845)) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 101166211170440) (lf 139650460008506) (lf 101166211170440) (lf 101166211170440)) (node (lf 112713566560397) (lf 1044957720237375526) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 855785095008075832) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3441009) (lf 1138699) (lf 1138699)) (node (lf 7852171315) (lf 1080987063388209180) (lf 7852171315) (lf 7852171315)) (node (lf 123709085556881) (lf 720652915320127496) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194319) (lf 1044936275599491120) (lf 16175194319) (lf 16175194319))) (node (node (lf 44533509398541) (lf 15033983072) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362510365) (lf 8265069188806141919290) (lf 4362510365) (lf 4362510365)) (node (lf 14564368585) (lf 9002677717688710758412) (lf 14564368585) (lf 14564368585)) (node (lf 206715971502168) (lf 1153051260938453072) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10551960965571011592206) (lf 7527082309176361648144) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 140752454778892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397715736690848) (lf 8560226076996030562318) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 139651667968076) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197556295) (lf 1044957720505810986) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960491) (lf 1062977066146562152) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 7527136360068471586846) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728659) (lf 738678308946083848) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 1098992666072973360) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936828446616682632) (lf 131954482479132) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953575611) (lf 9371900858127027437632) (lf 12953575611) (lf 12953575611)) (node (lf 2056413) (lf 7231862344203410636812) (lf 2056413) (lf 2056413)) (lf 17114816699)) (node (node (lf 106113677910161) (lf 1409052) (lf 106113677910161) (lf 106113677910161)) (node (lf 57730333810761) (lf 950352989795991572) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990887) (lf 1153011674492731412) (lf 1990887) (lf 1990887)) (lf 3408145))) (node (node (node (lf 13221666949) (lf 3391835) (lf 13221666949) (lf 13221666949)) (node (lf 16040419471) (lf 954849988058529820) (lf 16040419471) (lf 16040419471)) (node (lf 62127843434573) (lf 129757338239024) (lf 62127843434573) (lf 62127843434573)) (node (lf 1639371844329750604) (lf 7674647265562168016932) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 918828891447050372) (lf 1008913528579162128) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1396146674166186006) (lf 927843789363068986) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 8117540287063797563540) (lf 7231862342004387381256) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153054011731837160) (lf 1153035865762168882) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46732801187861) (lf 1144013269854748707) (lf 46732801187861) (lf 46732801187861)) (node (lf 1441187619047669808) (lf 116009215262728) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820749) (lf 7674728317161321299980) (lf 6241820749) (lf 6241820749)) (lf 2089087)) (node (node (lf 1400995) (lf 112160789856286) (lf 1400995) (lf 1400995)) (node (lf 119311039013001) (lf 122607895838776) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693637) (lf 801730904363253796) (lf 7315693637) (lf 7315693637)) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 3959857203) (lf 1144016568389681180) (lf 3959857203) (lf 3959857203)) (node (lf 62127843385361) (lf 140752455188542) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 936839987327270950) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 12483584058) (lf 10671480971) (lf 10671480971)) (node (lf 3959775259) (lf 7822284277342989189172) (lf 3959775259) (lf 3959775259)) (node (lf 1728663) (lf 1153025967338799112) (lf 1728663) (lf 1728663)) (node (lf 7852679253) (lf 8560226103384309628990) (lf 7852679253) (lf 7852679253))) (node (node (lf 86871553228934) (lf 105562780467216) (lf 86871553228934) (lf 86871553228934)) (node (lf 55530505183301) (lf 950340894631034892) (lf 55530505183301) (lf 55530505183301)) (node (lf 2089183) (lf 738668407435853838) (lf 2089183) (lf 2089183)) (lf 9445881518900173848766)) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 950352990869733412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1892455) (lf 855777398426681386) (lf 1892455) (lf 1892455)) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 127555698196616) (lf 116561118134336) (lf 127555698196616) (lf 127555698196616)) (node (lf 121510062301325) (lf 116009885630506) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282160193960349040712) (lf 936853186835775550) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2885902347) (lf 3178869) (lf 2885902347) (lf 2885902347)) (node (lf 7852204085) (lf 837764099294576670) (lf 7852204085) (lf 7852204085)) (node (lf 132505178546321) (lf 7231754255613330292744) (lf 132505178546321) (lf 132505178546321)) (node (lf 16040911055) (lf 140749836845104) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389090457605734408) (lf 17047249022) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 173726729928732) (lf 9371954898024021098554) (lf 173726729928732) (lf 173726729928732)) (node (lf 1007709) (lf 87970325856268) (lf 1007709) (lf 1007709)) (node (lf 206715166064696) (lf 1153052362060709992) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 86441664369572064459407374) (lf 8264979093723850162192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893181639) (lf 950352989393338382) (lf 13893181639) (lf 13893181639)) (node (lf 876647) (lf 87970862727188) (lf 876647) (lf 876647)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3490127) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 123159530176596) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 1098994318964588586) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 1071986464424575084) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702322458773) (lf 8855301933377975222302) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 801728703729385480) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488242360368) (lf 1099005860212703280) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1204243) (lf 1144001175226966046) (lf 1204243) (lf 1204243)) (node (lf 17114341567) (lf 8265069196502723313736) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 7010510422517748121612) (lf 1826971) (lf 1826971)) (lf 17249034477)) (node (node (lf 105563922088080) (lf 13422362652) (lf 105563922088080) (lf 105563922088080)) (node (lf 99135754527527676485877768) (lf 1004407180440879124) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925315) (lf 7010564470111323176980) (lf 1925315) (lf 1925315)) (lf 3293461))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 16040583311) (lf 98967589650460) (lf 16040583311) (lf 16040583311)) (node (lf 44535523123217) (lf 17181696048) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906726093) (lf 9002839860469435924516) (lf 15906726093) (lf 15906726093))) (node (node (lf 17043571204103) (lf 1597468) (lf 17043571204103) (lf 17043571204103)) (node (lf 466997) (lf 1080976072298594380) (lf 466997) (lf 466997)) (node (lf 729159) (lf 7674611221371986198536) (lf 729159) (lf 729159)) (node (lf 1153054011597586640) (lf 8560226100085774745656) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 98966046916740) (lf 1008911880586788928) (lf 98966046916740) (lf 98966046916740)) (node (lf 141300197695649) (lf 1004396184519131144) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101305037) (lf 8781587004781436207116) (lf 15101305037) (lf 15101305037)) (lf 14093884496544365527102)) (node (node (lf 1315106070263537698) (lf 131951999451166) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 8560226109437932765320) (lf 122608701145156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6778560549) (lf 1044925284241702948) (lf 6778560549) (lf 6778560549)) (lf 3309861))) (node (node (node (lf 1188959098322862084) (lf 3195245) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133603213615283) (lf 1008911876090232860) (lf 133603213615283) (lf 133603213615283)) (node (lf 132505178595533) (lf 1071979320820219984) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584177088541573222) (lf 1153051258119880742) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13892706439) (lf 12886237248) (lf 13892706439) (lf 13892706439)) (node (lf 105015911276699) (lf 8855337974269622157364) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023623) (lf 8781587002582412951560) (lf 2023623) (lf 2023623)) (node (lf 16443662549) (lf 1153052359242137662) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080595987) (lf 123154966773776) (lf 2080595987) (lf 2080595987)) (node (lf 97926681115943859833552900) (lf 1004392886252634124) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 1153011674090078222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17249067201)) (node (node (lf 15503515783) (lf 113261777895476) (lf 15503515783) (lf 15503515783)) (node (lf 44535388872717) (lf 1004407181514620964) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927751) (lf 107762877497392) (lf 7449927751) (lf 7449927751)) (lf 3227955))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 12416508041) (lf 105565599039546) (lf 12416508041) (lf 12416508041)) (node (lf 100344827939109294114947084) (lf 1071979317867429924) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257863) (lf 134151156957232) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499207) (lf 3162479) (lf 110510650499207) (lf 110510650499207)) (node (lf 1089970077883973778) (lf 1080973869248479260) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 132506252353743) (lf 1099005867393450088) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 1153022671085568042) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 26939175854093) (lf 13691805772) (lf 26939175854093) (lf 26939175854093)) (node (lf 1126004372998078618) (lf 8265096207105371308084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288981) (lf 6124958620587021942796) (lf 6510288981) (lf 6510288981)) (node (lf 16443416757) (lf 1153049061109858372) (lf 16443416757) (lf 16443416757))) (node (node (lf 12550627475) (lf 1008885487810871312) (lf 12550627475) (lf 12550627475)) (node (lf 117111478853765) (lf 950363984375562252) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709622460577) (lf 1044913185855242254) (lf 123709622460577) (lf 123709622460577)) (lf 17248821441))) (node (node (node (lf 1597579) (lf 3375433) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 116561655005256) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132676) (lf 950363986388828202) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145161) (lf 1071964474192019524) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 7852171285) (lf 7379508364282998194206) (lf 7852171285) (lf 7852171285)) (node (lf 8855446076609906966672) (lf 6124958618387998687240) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946257) (lf 1062957271447273520) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697059465) (lf 107214463729692) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362592287) (lf 7600977398250670227520) (lf 4362592287) (lf 4362592287)) (node (lf 1007691) (lf 1044923083876270092) (lf 1007691) (lf 1007691)) (lf 8523833403)) (node (node (lf 105014166282383) (lf 8265060158517142978576) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486430125394151096454) (lf 1004417075643023374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 106994141370981130044981282) (lf 1098966279941685268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227913))) (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 139654083887216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191291231262545068174) (lf 122608297689136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250155) (lf 1153014974101405732) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552835723) (lf 3539327) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098979476296204436) (lf 9372026940224896368670) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704738771141) (lf 1044923083607834632) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363561) (lf 140753461166128) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403111059) (lf 123158389948512) (lf 10403111059) (lf 10403111059)) (node (lf 17114325151) (lf 8855446074954330406990) (lf 17114325151) (lf 17114325151)) (node (lf 1663131) (lf 882782497342357516) (lf 1663131) (lf 1663131)) (lf 16443613405)) (node (node (lf 123158188531856) (lf 16107044892) (lf 123158188531856) (lf 123158188531856)) (node (lf 114912455614601) (lf 1098994317488193556) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 9002839851673342902292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 130854635749518) (lf 864790088797028380) (lf 130854635749518) (lf 130854635749518)) (node (lf 62127843418185) (lf 1071979319209607224) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177901) (lf 8781532974780047196196) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956875) (lf 1409059) (lf 9731956875) (lf 9731956875)) (node (lf 1531963) (lf 7600896326860307644468) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 1071931485487235080) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 8781695115361749106744) (lf 16846332147) (lf 16846332147))) (node (node (lf 116560313360516) (lf 1144037463741677664) (lf 116560313360516) (lf 116560313360516)) (node (lf 565315) (lf 936823495659749384) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 738678309348737038) (lf 1826911) (lf 1826911)) (lf 141304358953151)) (node (node (lf 11611185285) (lf 13423181896) (lf 11611185285) (lf 11611185285)) (node (lf 5302231115) (lf 129756533358700) (lf 5302231115) (lf 5302231115)) (node (lf 16443613413) (lf 91270202916902) (lf 16443613413) (lf 16443613413)) (lf 3326247)))) (node (node (node (node (lf 548871) (lf 3277117) (lf 548871) (lf 548871)) (node (lf 15637880997) (lf 116560715481146) (lf 15637880997) (lf 15637880997)) (node (lf 130306155323595) (lf 122606686961702) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911015) (lf 936846589766008882) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004101) (lf 3342703) (lf 13490004101) (lf 13490004101)) (node (lf 3825639475) (lf 1080977167783411740) (lf 3825639475) (lf 3825639475)) (node (lf 132505178579145) (lf 140753327874156) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 1044932977064558640) (lf 16175194343) (lf 16175194343))) (node (node (lf 44533509398543) (lf 15033172003) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362559541) (lf 8265006138411358617658) (lf 4362559541) (lf 4362559541)) (node (lf 794713) (lf 7674485122781442850828) (lf 794713) (lf 794713)) (node (lf 17114783975) (lf 1153049061915164752) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946329101) (lf 918828891647868944) (lf 1946329101) (lf 1946329101)) (node (lf 8412670172896167502018) (lf 1044957718492545036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8302034753247350751392) (lf 1153025967741452302) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 116561923440716) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 950373881993625642) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8255283307) (lf 1071971071261786192) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476885643) (lf 3473785) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025331) (lf 8855274911780210950174) (lf 134702591025331) (lf 134702591025331)) (node (lf 1745107) (lf 8781289765007005958152) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 1044949469739221040) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114909770817677) (lf 112163272884252) (lf 114909770817677) (lf 114909770817677)) (node (lf 8523341883) (lf 8855365002464456196160) (lf 8523341883) (lf 8523341883)) (node (lf 1827037) (lf 140748226920460) (lf 1827037) (lf 1827037)) (lf 2056379)) (node (node (lf 8191210140627843104910) (lf 8855446040869469945872) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 140752454795278) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 7010501419716539875348) (lf 1876163) (lf 1876163)) (lf 3293453))) (node (node (node (lf 11074117765) (lf 3473751) (lf 11074117765) (lf 11074117765)) (node (lf 16040419495) (lf 900806791724777500) (lf 16040419495) (lf 16040419495)) (node (lf 1712209) (lf 127557509644336) (lf 1712209) (lf 1712209)) (node (lf 62129722712141) (lf 140748494602276) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 774698310208405636) (lf 810727101253836816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228276263) (lf 1008905284121002036) (lf 4228276263) (lf 4228276263)) (node (lf 121510330671253) (lf 140748226887688) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 1153022671622438962) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 878307492533633076) (lf 1220629) (lf 1220629)) (node (lf 4362592305) (lf 1004380791356112904) (lf 4362592305) (lf 4362592305)) (node (lf 6510321749) (lf 7674674273965792755724) (lf 6510321749) (lf 6510321749)) (lf 140754267504860)) (node (node (lf 417827) (lf 102265185058846) (lf 417827) (lf 417827)) (node (lf 128107668906181) (lf 122606956314666) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 1153055654958497812) (lf 7047258181) (lf 7047258181)) (lf 3473695))) (node (node (node (lf 10134610055) (lf 3309923) (lf 10134610055) (lf 10134610055)) (node (lf 167133284016144) (lf 864793387331960860) (lf 167133284016144) (lf 167133284016144)) (node (lf 62127843418129) (lf 1044957721847988286) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307497500845) (lf 9002947946860493013028) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671497359) (lf 12080930868) (lf 10671497359) (lf 10671497359)) (node (lf 3959840811) (lf 7379562419573154644020) (lf 3959840811) (lf 3959840811)) (node (lf 1777815) (lf 7231979435594699227144) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 7674728344649111994430) (lf 16846315699) (lf 16846315699))) (node (node (lf 253975) (lf 11543904272) (lf 253975) (lf 253975)) (node (lf 1663171) (lf 1071979315988381704) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 1062937482520002574) (lf 778271) (lf 778271)) (lf 9445881521099734106334)) (node (node (lf 99517413499013) (lf 15033794656) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 17181179999) (lf 13758980235) (lf 13758980235)) (node (lf 16443547813) (lf 140748629737510) (lf 16443547813) (lf 16443547813)) (lf 3326251)))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1138821) (lf 1138821)) (node (lf 127555698213028) (lf 109964048269376) (lf 127555698213028) (lf 127555698213028)) (node (lf 130306155323589) (lf 1062972118746890278) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908841) (lf 882806692772347960) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412501) (lf 1144037459110920220) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178579089) (lf 6051162634893771505672) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718443) (lf 1062950674377408560) (lf 17114718443) (lf 17114718443))) (node (node (lf 44533509398537) (lf 16107462768) (lf 44533509398537) (lf 44533509398537)) (node (lf 1423172670513905692) (lf 9371873833230728282170) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 15101272265) (lf 738678309214519308) (lf 15101272265) (lf 15101272265)) (node (lf 206715971502136) (lf 1153052360450097232) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10551960982613777399830) (lf 7600869285471334072336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172895966150788) (lf 116009215311886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 8781695092272004923406) (lf 843877) (lf 843877)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3359055) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 116562057658446) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 1062965521945559082) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7181262891) (lf 1071984265401319528) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559941) (lf 3219847) (lf 15944059559941) (lf 15944059559941)) (node (lf 101716973625493) (lf 7600923336363444011038) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 747685508200841224) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 140751447654448) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936836693155233932) (lf 139648916504604) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 106115691405471) (lf 8855446067257749012544) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810587) (lf 7674584201973245181964) (lf 1810587) (lf 1810587)) (lf 16846315707)) (node (node (lf 123705863954577) (lf 12080021532) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729796874249) (lf 1004396185324437524) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892547) (lf 801722100888240148) (lf 1892547) (lf 1892547)) (lf 3457297))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 12819161231) (lf 1008893184392282140) (lf 12819161231) (lf 12819161231)) (node (lf 44535523155985) (lf 130856044576816) (lf 44535523155985) (lf 44535523155985)) (node (lf 1639370194860933196) (lf 9002812838871671652388) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 918828891648401540) (lf 1080971122617221136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1396149973103722518) (lf 1008908582655885370) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 9003002018649834406036) (lf 7674584199774221926408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587536) (lf 1153051258925187122) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83418980840616371454885892) (lf 1144013269854871604) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115691389089) (lf 1004392885984198664) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241820701) (lf 8781532961585907662860) (lf 6241820701) (lf 6241820701)) (lf 1720444884832075870)) (node (node (lf 1466531) (lf 113260301500446) (lf 1466531) (lf 1466531)) (node (lf 128107132035209) (lf 116011228725310) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693605) (lf 855774099891798052) (lf 7315693605) (lf 7315693605)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3228009) (lf 13356032135) (lf 13356032135)) (node (lf 7717953587) (lf 918839882200645660) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192721) (lf 1062972120760156228) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574827) (lf 140748628820006) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13892706443) (lf 12482797626) (lf 13892706443) (lf 13892706443)) (node (lf 8254873643) (lf 9371810779537410097204) (lf 8254873643) (lf 8254873643)) (node (lf 1827015) (lf 7674728314962298044424) (lf 1827015) (lf 1827015)) (node (lf 7852564565) (lf 1153035866567475262) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 112159850332176) (lf 1269787) (lf 1269787)) (node (lf 42336097181701) (lf 1004384090159480844) (lf 42336097181701) (lf 42336097181701)) (node (lf 1826975) (lf 7231862345302922264590) (lf 1826975) (lf 1826975)) (lf 9408965512754617893054)) (node (node (lf 1324114368157466630) (lf 105565196386356) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1679437) (lf 1004396186398179364) (lf 1679437) (lf 1679437)) (node (lf 7449944167) (lf 936842191719497770) (lf 7449944167) (lf 7449944167)) (lf 3326257)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 58827831861259) (lf 123158187999296) (lf 58827831861259) (lf 58827831861259)) (node (lf 130306155323533) (lf 122606955397162) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145191) (lf 1044939577892864062) (lf 16175145191) (lf 16175145191))) (node (node (lf 5033517067) (lf 3195253) (lf 5033517067) (lf 5033517067)) (node (lf 31339638464533) (lf 900814494077878302) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353681) (lf 7674476113383164837896) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718415) (lf 936853181466918960) (lf 17114718415) (lf 17114718415))) (node (node (lf 79724190736521) (lf 89620801110044) (lf 79724190736521) (lf 79724190736521)) (node (lf 173727132581916) (lf 9372026955618059157562) (lf 173727132581916) (lf 173727132581916)) (node (lf 761883) (lf 828750301762093068) (lf 761883) (lf 761883)) (node (lf 1693417238545760312) (lf 1153055660595642472) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 88521357615255) (lf 9371783738148436525072) (lf 88521357615255) (lf 88521357615255)) (node (lf 15503794375) (lf 1004396184921784334) (lf 15503794375) (lf 15503794375)) (node (lf 942183) (lf 801728704534691860) (lf 942183) (lf 942183)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 3539279) (lf 2483200005) (lf 2483200005)) (node (lf 95119165653132) (lf 131955623329876) (lf 95119165653132) (lf 95119165653132)) (node (lf 100949364644899552838074382) (lf 1099000916034355242) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 140753327358060) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797105876965343236) (lf 3408255) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 828761849185206420) (lf 9371810767442782191646) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 102762974726248130400632900) (lf 828750301493657608) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312604388730732592) (lf 140753058463792) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3422724115) (lf 1144021518340046878) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117023) (lf 8855365006862502707272) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728715) (lf 1153012773467504652) (lf 1728715) (lf 1728715)) (lf 16846332141)) (node (node (lf 123156108132496) (lf 13690830876) (lf 123156108132496) (lf 123156108132496)) (node (lf 99135754527527676485861384) (lf 1004410478975811604) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925283) (lf 7674647256766074994708) (lf 1925283) (lf 1925283)) (lf 3375389))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 104465014505614) (lf 102266124582940) (lf 104465014505614) (lf 104465014505614)) (node (lf 62128917192783) (lf 1004410480989077554) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726061) (lf 1153022670682914852) (lf 15906726061) (lf 15906726061))) (node (node (lf 43432789811215) (lf 10603487262) (lf 43432789811215) (lf 43432789811215)) (node (lf 532537) (lf 1008922876307046484) (lf 532537) (lf 532537)) (node (lf 729111) (lf 855758700152225800) (lf 729111) (lf 729111)) (node (lf 1990771) (lf 8707800052675719594040) (lf 1990771) (lf 1990771))) (node (node (lf 116558232961156) (lf 1008913531800387648) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115624272032) (lf 122604673695752) (lf 106115624272032) (lf 106115624272032)) (node (lf 1843421) (lf 9002947933666353479692) (lf 1843421) (lf 1843421)) (lf 141304358985975)) (node (node (lf 1315106069256880132) (lf 139648580960286) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8560262138234951729288) (lf 116012436684880) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906709733) (lf 1062939682751217700) (lf 15906709733) (lf 15906709733)) (lf 3326245))) (node (node (node (lf 9740205138888510980100) (lf 3244397) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 133602810945683) (lf 1080969471201902620) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912858316945) (lf 1062977069569114216) (lf 114912858316945) (lf 114912858316945)) (node (lf 13503521126143666995278) (lf 1153052357631524902) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13892837519) (lf 12885450816) (lf 13892837519) (lf 13892837519)) (node (lf 102816351084699) (lf 8855355988668131672116) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 9002947931467330224136) (lf 1630359) (lf 1630359)) (node (lf 16443662517) (lf 8707800059272789360708) (lf 16443662517) (lf 16443662517))) (node (node (lf 3959676955) (lf 131951059927056) (lf 3959676955) (lf 3959676955)) (node (lf 117111747322053) (lf 1004393985764278284) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348696) (lf 828740400520232974) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358904001)) (node (node (lf 15503515783) (lf 116560312827956) (lf 15503515783) (lf 15503515783)) (node (lf 59928551661581) (lf 1004417077119418404) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927719) (lf 114359947362352) (lf 7449927719) (lf 7449927719)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3178813) (lf 155653) (lf 155653)) (node (lf 15637880999) (lf 109963645616186) (lf 15637880999) (lf 15637880999)) (node (lf 100344827939107644646129676) (lf 140752454975524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257831) (lf 17181179952) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004103) (lf 3211631) (lf 13490004103) (lf 13490004103)) (node (lf 8929061900174174208146) (lf 927853678659469340) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573265) (lf 1071986467847127148) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194347) (lf 1153025969620500522) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361898509) (lf 13826023502) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126004372998013082) (lf 9371900851529957670964) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385289) (lf 639588116121894924) (lf 5973385289) (lf 5973385289)) (node (lf 134705544077493) (lf 8707908152260916215888) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12550627467) (lf 1143993478645252112) (lf 12550627467) (lf 12550627467)) (node (lf 125908377247941) (lf 1004407179904008204) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345441441) (lf 140747018207246) (lf 141302345441441) (lf 141302345441441)) (lf 141303419248833))) (node (node (node (lf 1335443) (lf 3408201) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 123158724870216) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 1004407181917274154) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110461640) (lf 140750643003460) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403045515) (lf 3408249) (lf 10403045515) (lf 10403045515)) (node (lf 64324987297813) (lf 7822230222052832739358) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855446076609906933904) (lf 639585917098639368) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946225) (lf 1071964470836232240) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114909770817679) (lf 102265520603164) (lf 114909770817679) (lf 114909770817679)) (node (lf 8523358271) (lf 8265060184905422045248) (lf 8523358271) (lf 8523358271)) (node (lf 614427) (lf 1062937482385784844) (lf 614427) (lf 614427)) (lf 2089211)) (node (node (lf 105014032031895) (lf 8855355968876922372112) (lf 105014032031895) (lf 105014032031895)) (node (lf 1646665) (lf 1044957718626762766) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 140748226986004) (lf 1892581) (lf 1892581)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 129753983254668) (lf 94568603435036) (lf 129753983254668) (lf 129753983254668)) (node (lf 8781650092566125297806) (lf 116011630624816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 882795691481890852) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 13087408144) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228325427) (lf 837768498280611892) (lf 4228325427) (lf 4228325427)) (node (lf 119311307415701) (lf 1062937482117349384) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 7674674294856513683506) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 131952938975299) (lf 12013723795) (lf 12013723795)) (node (lf 1144019871287689374) (lf 9372026976508780085344) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 2056347) (lf 936825693676109836) (lf 2056347) (lf 2056347)) (lf 1153058959936815324)) (node (node (lf 303139) (lf 17046683676) (lf 303139) (lf 303139)) (node (lf 119311039013061) (lf 122606553661476) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876069) (lf 1153022669609173012) (lf 1876069) (lf 1876069)) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446929) (lf 900818886352863260) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388905489) (lf 1098994319904112696) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057627309) (lf 8560226089090658467876) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87420906365063) (lf 1409187) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228341811) (lf 7822257255745224917044) (lf 4228341811) (lf 4228341811)) (node (lf 1827033) (lf 6789203534629336137736) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 1153049060304551992) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 1144046259834699888) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 1004417075240370184) (lf 581699) (lf 581699)) (node (lf 794719) (lf 87970460073998) (lf 794719) (lf 794719)) (lf 141304358887615)) (node (node (lf 15369347237) (lf 13691617356) (lf 15369347237) (lf 15369347237)) (node (lf 7181279307) (lf 129757338665068) (lf 7181279307) (lf 7181279307)) (node (lf 15906676933) (lf 882796797167697958) (lf 15906676933) (lf 15906676933)) (lf 3162411)))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 15637717129) (lf 123157785346106) (lf 15637717129) (lf 15637717129)) (node (lf 114912724082829) (lf 1004410480183771174) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781927) (lf 1098976176351641650) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490069641) (lf 3375473) (lf 13490069641) (lf 13490069641)) (node (lf 3557187621) (lf 1144027563506122780) (lf 3557187621) (lf 3557187621)) (node (lf 114912724066449) (lf 140753462091886) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735759) (lf 140749434142768) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 26939175837705) (lf 15033720928) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362559517) (lf 9371810782835944980538) (lf 4362559517) (lf 4362559517)) (node (lf 729161) (lf 8781289767206029213708) (lf 729161) (lf 729161)) (node (lf 139654554599654) (lf 8781713142954398154832) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 10478164980977407000588) (lf 6862999522521609830416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7822338331541218279556) (lf 1071979316256817164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005191840) (lf 8560172033800502018062) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 12550758539) (lf 123158993305676) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 1004417077522071594) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 1098992669026058320) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3506553) (lf 13624500363) (lf 13624500363)) (node (lf 99517816152213) (lf 9371783745845017919518) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728707) (lf 720657313366704136) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 1062963868517138480) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817673) (lf 123156241842204) (lf 114909770817673) (lf 114909770817673)) (node (lf 69823216705567) (lf 9371873836529263165504) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810643) (lf 6125057699778824273932) (lf 1810643) (lf 1810643)) (lf 17114816755)) (node (node (lf 8191210140627843072142) (lf 9371954874934276915216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 116009215361044) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 7674584206371291693076) (lf 1876131) (lf 1876131)) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (node (lf 12819193999) (lf 918821190502694940) (lf 12819193999) (lf 12819193999)) (node (lf 44535523156041) (lf 127558314950704) (lf 44535523156041) (lf 44535523156041)) (node (lf 1639371844329750628) (lf 6789203550022498926628) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 918813498284261508) (lf 837759150552727568) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3422871575) (lf 1080962878159061044) (lf 3422871575) (lf 3422871575)) (node (lf 134704470204565) (lf 6125057697579801018376) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347153) (lf 9002866889763781591090) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46731190509587) (lf 1008913530995081268) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738356228145) (lf 1004384089891045384) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321741) (lf 1153022669072302092) (lf 6510321741) (lf 6510321741)) (lf 137455329968348)) (node (node (lf 1351843) (lf 105563719991326) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 14161281072) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258149) (lf 747687708834709540) (lf 7047258149) (lf 7047258149)) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 1369155863667154960) (lf 954865381221548060) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 62128917192777) (lf 1071979319612260414) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906480301) (lf 1153035864822644772) (lf 15906480301) (lf 15906480301))) (node (node (lf 113810124972175) (lf 13087703092) (lf 113810124972175) (lf 113810124972175)) (node (lf 3959840795) (lf 7527136372163099492404) (lf 3959840795) (lf 3959840795)) (node (lf 1728711) (lf 7674701293364533772296) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 8560172060188781084734) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 98965710602256) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 1099000913752653832) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 140748226936846) (lf 1843423) (lf 1843423)) (lf 9445881521099733975230)) (node (node (lf 125906229502117) (lf 16107536496) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772278987) (lf 17181696160) (lf 15772278987) (lf 15772278987)) (node (lf 15369543845) (lf 93469226172458) (lf 15369543845) (lf 15369543845)) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 127554490237064) (lf 112163071557696) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912724033677) (lf 1071979318001647654) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161895) (lf 936849888300892216) (lf 7584161895) (lf 7584161895))) (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 3825639461) (lf 1144046255204073500) (lf 3825639461) (lf 3825639461)) (node (lf 132506252353737) (lf 630578717843881992) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 1071957873766367280) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10035389073414974177288) (lf 16107724912) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 173727132631092) (lf 9371900854828492554298) (lf 173727132631092) (lf 173727132631092)) (node (lf 761939) (lf 747685508469276684) (lf 761939) (lf 761939)) (node (lf 206715971371064) (lf 8781713156148537688168) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 10551960982613777399822) (lf 8855247882485865283600) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 122606285078542) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 738678309751390228) (lf 876645) (lf 876645)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3440975) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 131955220676686) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 1071972721200316458) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 1099005863165591656) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025317) (lf 7822284265248361283614) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 765699906710355976) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312605488510992464) (lf 1062977062656868400) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 936836693155233928) (lf 139651063988252) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 140200686117051) (lf 9371954901322555981888) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827019) (lf 8560027917512914272268) (lf 1827019) (lf 1827019)) (lf 16846250171)) (node (node (lf 123708011454623) (lf 12482723868) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485877828) (lf 122605479002132) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892515) (lf 828743699055116308) (lf 1892515) (lf 1892515)) (lf 3522833))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 16040583335) (lf 1080950779503951900) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412361) (lf 130856849883184) (lf 53331750412361) (lf 53331750412361)) (node (lf 1639371844329701452) (lf 1153019372147982372) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 1171471) (lf 1144021517400522768) (lf 1171471) (lf 1171471)) (node (lf 1396149972701069334) (lf 1080966176693944378) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 9003002017000365523092) (lf 8781388844198808289288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837136) (lf 1153055656971763762) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117110136283283) (lf 1008913531397734458) (lf 117110136283283) (lf 117110136283283)) (node (lf 141300197744825) (lf 1004393985495842824) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241755165) (lf 1153029266142167052) (lf 6241755165) (lf 6241755165)) (lf 1720444884831944766)) (node (node (lf 1351717) (lf 116558836432926) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 122608298491966) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564549) (lf 882795697656070180) (lf 7852564549) (lf 7852564549)) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031319405306755432466) (lf 927847081589604380) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858317001) (lf 1099000917779185732) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856897103) (lf 7674674288259443916838) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10671480967) (lf 13087752250) (lf 10671480967) (lf 10671480967)) (node (lf 94905178124557991190806554) (lf 7527172400960118521908) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023647) (lf 8560226073697495678984) (lf 2023647) (lf 2023647)) (node (lf 7852433461) (lf 1153049060707205182) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080612379) (lf 113259361976336) (lf 2080612379) (lf 2080612379)) (node (lf 97926681079912863791333380) (lf 116009215295500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 7674584203072756809742) (lf 1843297) (lf 1843297)) (lf 17249067249)) (node (node (lf 1368199) (lf 109963242962996) (lf 1368199) (lf 1368199)) (node (lf 59928551710789) (lf 122606552743972) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274567) (lf 101165807632432) (lf 7047274567) (lf 7047274567)) (lf 3162419)))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 1342104577679573002) (lf 131954281152576) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130306960629957) (lf 950357389318963242) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257865) (lf 140750240350270) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 1008900885134966814) (lf 64325255864357) (lf 64325255864357)) (node (lf 8855446076609906966728) (lf 8781280757807751200776) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372026984762366017742) (lf 140750239547440) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88520417992845) (lf 107212987154460) (lf 88520417992845) (lf 88520417992845)) (node (lf 1564735) (lf 7600959383852160712768) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 855771899526365196) (lf 680011) (lf 680011)) (node (lf 2056315) (lf 1153052362329145452) (lf 2056315) (lf 2056315))) (node (node (lf 88521357615247) (lf 7600923328666862616592) (lf 88521357615247) (lf 88521357615247)) (node (lf 13490512007) (lf 122605076348942) (lf 13490512007) (lf 13490512007)) (node (lf 843843) (lf 828750302298963988) (lf 843843) (lf 843843)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 3375445) (lf 4630683653) (lf 4630683653)) (node (lf 129753983303844) (lf 139652204838996) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405666967695) (lf 140751649718314) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846282987) (lf 140753461575790) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887797112474035109892) (lf 3441023) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1098979476296319140) (lf 9371873817837565493278) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 102762089264516544363790356) (lf 855771899257929736) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 1071986461069115440) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 98967590559796) (lf 10134659219) (lf 10134659219)) (node (lf 12819325087) (lf 8265069198701746569292) (lf 12819325087) (lf 12819325087)) (node (lf 2056403) (lf 1153014972490792972) (lf 2056403) (lf 2056403)) (lf 17248985325)) (node (node (lf 123158188531870) (lf 13825064988) (lf 123158188531870) (lf 123158188531870)) (node (lf 114912455614661) (lf 1044951121959649300) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990851) (lf 9002812830075578630164) (lf 1990851) (lf 1990851)) (lf 3391773))) (node (node (node (lf 4764852231) (lf 3473761) (lf 4764852231) (lf 4764852231)) (node (lf 130854635782310) (lf 123156845821980) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750412305) (lf 1071979318806954034) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177957) (lf 9002866882067200196644) (lf 16175177957) (lf 16175177957))) (node (node (lf 43432789794823) (lf 10940039198) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362543157) (lf 1144037462198173792) (lf 4362543157) (lf 4362543157)) (node (lf 680007) (lf 882780298319101960) (lf 680007) (lf 680007)) (node (lf 7852679219) (lf 8781587028970692018232) (lf 7852679219) (lf 7852679219))) (node (node (lf 116560313360530) (lf 1144021520621748288) (lf 116560313360530) (lf 116560313360530)) (node (lf 140750441922744) (lf 1004407179635572744) (lf 140750441922744) (lf 140750441922744)) (node (lf 14832804045) (lf 1153035863212032012) (lf 14832804045) (lf 14832804045)) (lf 141304358985967)) (node (node (lf 10773348927598900822020) (lf 12081004596) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560262142083443769480) (lf 122609506451536) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443580645) (lf 1071946882005975076) (lf 16443580645) (lf 16443580645)) (lf 3162407))) (node (node (node (lf 1188989885118226438) (lf 3260781) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 133603213598867) (lf 1144019866924613660) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085573321) (lf 1062977070374420584) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584177088541573198) (lf 140748897255466) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7600770206283894702214) (lf 13087801408) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 138001260109995) (lf 9371864822732938641460) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 1153035862943596552) (lf 2023575) (lf 2023575)) (node (lf 134706483601589) (lf 8781587035567761784900) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671579283) (lf 139647641436176) (lf 10671579283) (lf 10671579283)) (node (lf 125907840344261) (lf 950352989259120652) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348688) (lf 855761998687109134) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358772929)) (node (node (lf 12416508069) (lf 123157382692916) (lf 12416508069) (lf 12416508069)) (node (lf 100344827939109294114947140) (lf 1044951123033391140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 6912794663) (lf 127554087092272) (lf 6912794663) (lf 6912794663)) (lf 3408183))))) (node (node (node (node (node (lf 90119) (lf 3195197) (lf 90119) (lf 90119)) (node (lf 15637733513) (lf 112162668904506) (lf 15637733513) (lf 15637733513)) (node (lf 100344827939109294114897932) (lf 950352991003951142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577847527) (lf 828760198708920370) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731907717) (lf 3244399) (lf 9731907717) (lf 9731907717)) (node (lf 1089973376418857106) (lf 1008918473160097820) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178595473) (lf 1071986468652433516) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735783) (lf 1153035865225297962) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 26939175854089) (lf 14228414548) (lf 26939175854089) (lf 26939175854089)) (node (lf 1126002723126591642) (lf 9372026952319524274228) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 729173) (lf 6789041407241773760524) (lf 729173) (lf 729173)) (node (lf 1103514964915290292) (lf 8781695128555888640080) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 837756402512576650) (lf 6862900443329807499280) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747289221) (lf 1004410478438940684) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345375905) (lf 7674674275065304383502) (lf 141302345375905) (lf 141302345375905)) (lf 1157564758318907584))) (node (node (node (lf 1597587) (lf 3424585) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 131954818023496) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 950367284923760682) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925227) (lf 1044949473497514064) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 7084387480700872769566) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609772716176) (lf 7010402333927667777544) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856913489) (lf 1098986069003108400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520417976457) (lf 107215269134364) (lf 88520417976457) (lf 88520417976457)) (node (lf 69823350956063) (lf 8855355995265201438784) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 1071944681640542220) (lf 1007643) (lf 1007643)) (lf 2056435)) (node (node (lf 8191075032088930599054) (lf 8265069165716397735952) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259987013) (lf 1062972117136277518) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 6567779561946705330196) (lf 1925349) (lf 1925349)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 12819194023) (lf 837756396002066460) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125265038) (lf 122608700391472) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023324234301610) (lf 936838887815643172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 107212047613968) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825623079) (lf 864790096044884020) (lf 3825623079) (lf 3825623079)) (node (lf 134704738771093) (lf 1071944681372106760) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363537) (lf 8560118010396182773810) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013756563) (lf 139651064365182) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 17181696083) (lf 1581121) (lf 1581121)) (node (lf 9224371956932425629850) (lf 1071933684510490636) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140754267570412)) (node (node (lf 319523) (lf 11544018974) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 122606687879206) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 8781587009179482718228) (lf 7315726437) (lf 7315726437)) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 167130062790672) (lf 1080962874132037660) (lf 167130062790672) (lf 167130062790672)) (node (lf 62128917192781) (lf 1004410481794383934) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 8707800041680603316260) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956871) (lf 1409091) (lf 9731956871) (lf 9731956871)) (node (lf 4228341803) (lf 8855274923874838855732) (lf 4228341803) (lf 4228341803)) (node (lf 1777863) (lf 7674647250169005228040) (lf 1777863) (lf 1777863)) (node (lf 16846348531) (lf 8781713129760258621496) (lf 16846348531) (lf 16846348531))) (node (node (lf 2080563219) (lf 9663905808) (lf 2080563219) (lf 2080563219)) (node (lf 1614019) (lf 1044957718224109576) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 855771899660582926) (lf 778319) (lf 778319)) (lf 140204578824383)) (node (node (lf 12148056197) (lf 13825835086) (lf 12148056197) (lf 12148056197)) (node (lf 13893214411) (lf 130856850292846) (lf 13893214411) (lf 13893214411)) (node (lf 15906676901) (lf 936839992696242214) (lf 15906676901) (lf 15906676901)) (lf 3195179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880969) (lf 131953878499386) (lf 15637880969) (lf 15637880969)) (node (lf 130305886871749) (lf 1004417077253636134) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 140749435043890) (lf 15503777959) (lf 15503777959))) (node (node (lf 900799099506311300) (lf 3408241) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3557187605) (lf 1144030862041055260) (lf 3557187605) (lf 3557187605)) (node (lf 132506252353741) (lf 5239505895649074839560) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734831) (lf 936849882931986480) (lf 17114734831) (lf 17114734831))) (node (node (lf 44531361882121) (lf 15033172035) (lf 44531361882121) (lf 44531361882121)) (node (lf 3959857181) (lf 7822320309438543102010) (lf 3959857181) (lf 3959857181)) (node (lf 15101272277) (lf 1152999579327774732) (lf 15101272277) (lf 15101272277)) (node (lf 7852597305) (lf 9003074071839315427408) (lf 7852597305) (lf 7852597305))) (node (node (lf 1302559) (lf 7084360451406527102992) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1099000914021089292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005126304) (lf 8781532962685419290638) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 15772115115) (lf 131955086458956) (lf 15772115115) (lf 15772115115)) (node (lf 61028331806735) (lf 1044951123436044330) (lf 61028331806735) (lf 61028331806735)) (node (lf 8255299691) (lf 140751448309840) (lf 8255299691) (lf 8255299691))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 7379562407478526738462) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990867) (lf 7674512142180183867400) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 1071971067906097200) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 720655664502898824) (lf 123158389325852) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8523341855) (lf 8265096213702441074752) (lf 8523341855) (lf 8523341855)) (node (lf 1810635) (lf 738667307924226060) (lf 1810635) (lf 1810635)) (lf 17114816747)) (node (node (lf 8191210140077751713934) (lf 10603446300) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 122606285127700) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 9002749779680795328532) (lf 1925351) (lf 1925351)) (lf 3375377))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (node (lf 16040583339) (lf 927828389891653660) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412365) (lf 129756532932656) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144652) (lf 7010564478907416199204) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 918828891648401546) (lf 878307490117713936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1396149973103820822) (lf 1144013272942362676) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 9003002018649834406084) (lf 738665108900970504) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419314385) (lf 1153025970157371442) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46731190509573) (lf 1080962874132160564) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362543153) (lf 87970057707528) (lf 4362543153) (lf 4362543153)) (node (lf 6510321693) (lf 1153025967607234572) (lf 6510321693) (lf 6510321693)) (lf 140753864851676)) (node (node (lf 1368227) (lf 109961766567966) (lf 1368227) (lf 1368227)) (node (lf 128107668971721) (lf 14966587440) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852630117) (lf 90170691289124) (lf 7852630117) (lf 7852630117)) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 1008908577555300380) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 140751649882174) (lf 53331750363153) (lf 53331750363153)) (node (lf 8855504637150434525356) (lf 1153055656032239652) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13892722831) (lf 12482723875) (lf 13892722831) (lf 13892722831)) (node (lf 8254873651) (lf 7600923348458071916596) (lf 8254873651) (lf 8254873651)) (node (lf 2023635) (lf 8560145008904202862600) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 1153029269497610302) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 102264245534736) (lf 10671546503) (lf 10671546503)) (node (lf 46734412161093) (lf 1004380791624548364) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 6125057700878335901710) (lf 1827023) (lf 1827023)) (lf 9445881521099197104318)) (node (node (lf 8412526040113556504708) (lf 17047060606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893197963) (lf 1004393987374891044) (lf 13893197963) (lf 13893197963)) (node (lf 9003074085041038983332) (lf 801734202898137130) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 127555698213000) (lf 113262583201856) (lf 127555698213000) (lf 127555698213000)) (node (lf 130306960662733) (lf 140752454991910) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584161865) (lf 140749837697080) (lf 7584161865) (lf 7584161865))) (node (node (lf 2885804043) (lf 3506545) (lf 2885804043) (lf 2885804043)) (node (lf 3825639445) (lf 810742501530304542) (lf 3825639445) (lf 3825639445)) (node (lf 123709085524113) (lf 7010393326728413020168) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718439) (lf 1098979471933243440) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389090457605750796) (lf 17046986878) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 173727132631068) (lf 8855446063959214129210) (lf 173727132631068) (lf 173727132631068)) (node (lf 761931) (lf 765699906978791436) (lf 761931) (lf 761931)) (node (lf 1693417238545760312) (lf 1153051262549065832) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10551960982613777367054) (lf 9371756716550672252944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 1004392886386851854) (lf 5302198343) (lf 5302198343)) (node (lf 942181) (lf 747685509006147604) (lf 942181) (lf 942181)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 3457359) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 139651802185806) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 1071979318270083114) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 140753058922600) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887580933094851559428) (lf 3359103) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134702591025301) (lf 8265006123018195828766) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672045589) (lf 87970057420808) (lf 64327672045589) (lf 64327672045589)) (node (lf 13577312605488510795824) (lf 1071984262045827120) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 936836693155217544) (lf 864780749256523806) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12953575583) (lf 8855355999663247949896) (lf 12953575583) (lf 12953575583)) (node (lf 2056415) (lf 8781388846397831544844) (lf 2056415) (lf 2056415)) (lf 17249034485)) (node (node (lf 123708011454609) (lf 12885426204) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135164195684672269221896) (lf 950360686377500692) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990891) (lf 6789203541226405904404) (lf 1990891) (lf 1990891)) (lf 3277077))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 16040386703) (lf 1144001175226662940) (lf 16040386703) (lf 16040386703)) (node (lf 62127843434569) (lf 134155384815664) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177963) (lf 7010591500505180471332) (lf 16175177963) (lf 16175177963))) (node (node (lf 17043571204107) (lf 1335324) (lf 17043571204107) (lf 17043571204107)) (node (lf 1515577) (lf 1144016571477246010) (lf 1515577) (lf 1515577)) (node (lf 729171) (lf 7674593206973476683784) (lf 729171) (lf 729171)) (node (lf 1153054011731804368) (lf 9002866893062316474424) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 117110136283269) (lf 1080966176089964602) (lf 117110136283269) (lf 117110136283269)) (node (lf 141300197744801) (lf 950352988990685192) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101305045) (lf 8560226075896518934540) (lf 15101305045) (lf 15101305045)) (lf 1720444884026638398)) (node (node (lf 1315079680977813508) (lf 123155906297886) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7969930299079227113608) (lf 116011631378500) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564517) (lf 936838893184614436) (lf 7852564517) (lf 7852564517)) (lf 3260709))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 102816485367955) (lf 954868679756480540) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085573325) (lf 1062972121565462608) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574799) (lf 1153022670817132582) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955783) (lf 12885426211) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015911276715) (lf 7600959377255090946100) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 8707800026287440527368) (lf 1826967) (lf 1826967)) (node (lf 13724904574675183108148) (lf 1153051259730493502) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3959660571) (lf 116557896908816) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 122606285062156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 8781388847497343172622) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17249067233)) (node (node (lf 1892519) (lf 112162266251316) (lf 1892519) (lf 1892519)) (node (lf 59928820162629) (lf 1004403882979688484) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 104464342564912) (lf 7047274535) (lf 7047274535)) (lf 3195187)))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 1342130966965346338) (lf 139650862661696) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 121509793800333) (lf 950360687853895722) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145189) (lf 936856485370658884) (lf 16175145189) (lf 16175145189))) (node (node (lf 10403029131) (lf 3309941) (lf 10403029131) (lf 10403029131)) (node (lf 3557072917) (lf 1080958479173025822) (lf 3557072917) (lf 3557072917)) (node (lf 8265082710607389065360) (lf 720654014831771656) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1974385) (lf 936856480001851440) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059469) (lf 11544059932) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362592315) (lf 8265042170506912530496) (lf 4362592315) (lf 4362592315)) (node (lf 1007699) (lf 882793497290637324) (lf 1007699) (lf 1007699)) (lf 8523833459)) (node (node (lf 105014166282395) (lf 8265006115321614434320) (lf 105014166282395) (lf 105014166282395)) (node (lf 15503843527) (lf 1004407180038225934) (lf 15503843527) (lf 15503843527)) (node (lf 942187) (lf 936836693356052500) (lf 942187) (lf 942187)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 131956428636256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405532717199) (lf 122607492284464) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 7674593222366639472676) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 3473791) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098979476296319124) (lf 9371900839435329765406) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 102762974726248130400632852) (lf 882793497022201864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 1099008059235991600) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10403094675) (lf 102266125443130) (lf 10403094675) (lf 10403094675)) (node (lf 17114325179) (lf 8855365009061525962828) (lf 17114325179) (lf 17114325179)) (node (lf 1728667) (lf 828739301008605196) (lf 1728667) (lf 1728667)) (lf 17248985309)) (node (node (lf 1008911880453079184) (lf 14227767324) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595147973) (lf 1044957719029415956) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990819) (lf 1153019371074240532) (lf 1990819) (lf 1990819)) (lf 3440925))) (node (node (node (lf 2617434119) (lf 3490145) (lf 2617434119) (lf 2617434119)) (node (lf 130853293572238) (lf 139649520484380) (lf 130853293572238) (lf 130853293572238)) (node (lf 62127843434513) (lf 140752455090226) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057823917) (lf 1153025969217847332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593097067841052682) (lf 10603749406) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12953526453) (lf 7379535397975390371892) (lf 12953526453) (lf 12953526453)) (node (lf 581655) (lf 936823494652854280) (lf 581655) (lf 581655)) (node (lf 8255332403) (lf 1153035866164822072) (lf 8255332403) (lf 8255332403))) (node (node (lf 954862087049461892) (lf 1144024269602144328) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140750441922720) (lf 936823494854443016) (lf 140750441922720) (lf 140750441922720)) (node (lf 1810645) (lf 1153052355886694412) (lf 1810645) (lf 1810645)) (lf 141304358985919)) (node (node (lf 10773348927598900822020) (lf 12483657786) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560262142083443753096) (lf 127557510103144) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241477) (lf 1098968479770247204) (lf 15638241477) (lf 15638241477)) (lf 3211559))) (node (node (node (lf 1188989885118226436) (lf 3309933) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 837768498751226002) (lf 927851479636181020) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178595529) (lf 1071984268823871592) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541540430) (lf 1153019372550635562) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1187857) (lf 13423370312) (lf 1187857) (lf 1187857)) (node (lf 855786745484361882) (lf 8855364995867386429492) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002143725928598) (lf 720654015100207116) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 1153035866970128452) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579275) (lf 711647907975233552) (lf 10671579275) (lf 10671579275)) (node (lf 112713432342661) (lf 1004396184787566604) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457315920) (lf 882783596853985294) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17248952545)) (node (node (lf 11208532105) (lf 131953475846196) (lf 11208532105) (lf 11208532105)) (node (lf 100344237589254090412032012) (lf 1044957720103157796) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927463) (lf 129753110380592) (lf 16040927463) (lf 16040927463)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p32783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb94676824d195204c40818994929f09cc1058cf519be1aa44a785c705c607f466b81c7039a3f6c36d82808fef1fdc67382a71fea082c67a8cdf19f21aa41398fed046a088c3698ae69fdb082c67a8cdf1fea33e435487f719ce0a9c13981cd159a1b4c2f381ef0096013c7f68c9a9feb082c67a81fd19ae17dc0e3827319be0944654805b03e61f743c58805049e3fce676834b06291fde0fe8cd7041633d42fb87f70f161f747f44fef914220227d9c1a319811fde3fb8ff103fa335c1658ced041633d41398cdf039a3ecc7f7804b03de179c67b824f0d5e1b4c5664ff183fa335c0e38273056a0acc67d8caf0dba04ec13a4fef993633d41398941009e3fb6657818b14b13ece1058cf519be08d40f08cf70d5e3eca3fbc1fd19ae082c67a85f70fee1e3c3ef8fe89fd702d41354fe9838e07cc165805b19da0934654489f8bf6227a7f3c24719ad3f96450887a9137226c45988709fc712cc25c8cf31fc30d9c7efc4210725107628884d2881f107420785469fbb0d2c1738312913f093c67c47978dee054c3cb889e9faf1bdc1f98fd69fb718a42f9864d0b4621dc45888648e8f1d1c298874e9fb3326c139818b06353f5e25984b9072633ca7eac06f09fd3f4e1b383929fa3222444e4fcd84aa33b27e5c64d04d23e4443c4f958f4e3e4645987ee95b307347c8488199f20c5e12c8ca884e70c5c1398ad904e2339a3ccc79911012b6618b827305c60a240e68ad9028232bc1518cfb0dca0a0256cc31704e60b8c7e6498b91621f7218bc289039a071c0e481cb19ae336467381fd19d2262c14b8299195e33ec0a083169317071c66b81fd19d2072c6738289039a3e54657804f03de17ac56c431784463e72139c31719ce09cc1458ce884e70c5c6738289131609cc11a8fca9f9f1f743c588770c993f2e66f820b19ea33dc35781fd19ae17dc1658ced1f661e2c3ee824d03e6016c6544fb38fda3f4a139c98b041633d40fe8cd70bee0c5c6738cd91f8e09cc3f3878f0fbe07cc0058fb319ee171c7e54fb3862e339c1488fb293170c5c673898b009e0a3c657498b862e339c14481cd03de17ac1488cfa8fc31e4c3f04941839a07bc2f68cf30bce33dc66f8c9b08560fec4a0898a9f973f3c31687eb10db168c3cc886c862f0a240e68317195e013c7e581ef0b523c7a7e7c62d043d3f2e18b8caf0282013c14481cd1f9633647e78fd119d207f41058cd719ea3f1c2fb8f1f0fce1fa42de86db0dca1ccc3c7879319f61f7c43485c903e63e3400580551952168c0148631030a33e412c83049fa709a41a382e09fa30c5c6578289039a3c7c3728ad88c6f18dc31c85469f9f0c5c65781411f9b0a240e6827e9f970c5c657814105120734111827e9f9309a479dc7dd11621fb218bc28919be3cec66c8f95046a08cc67b8c9b052e062c1518ce919f6082c67a86af1f920bdc676834b04d21fbc3c78807062d3f2637281cd05013e561448fc31f293cee66f829719d2082c67a8fc919ee18b42e386af043e1f943c588771e753f261518fb29f8f3f1410f8c9b0c5a08e467b4fc5812a08727e1c1cd0bd61b940f7801505053f063ef8fbf91661f9a7dec2c919d13eee6768fb98592335a7dbc18b012a0c4c10e8fab10093ed61638ce69f6733ec39e8cfc9f631f9c3c787df1f193ebe1b380530bda0e3a7d6c7650f0d1ee61b380530bda0e423cbc7970f713eae45887e49f530b1c6744fa78fbe22cc3fb442b8ac210aa7d2c6531f4702f443f87ab90aa1eaa7d0c7a91f3f228440e4f9d8dca0a127cdc87b1f3322843ea41df8ba600ec0ef4f978c8a02b41184f95854633ea56cc29919f52506309894103de179c67b82510d5e1b4c56c4f938f2621a42d14f9184fe0a0400a85a903dd262e64d8ca90262040c4c54f8f8aae143c2c54f8d8392016c0f94f8b91721f127c4c5df0c493e1e2f287449f0b13843e488a910913e0e37282af0e0d3e0615582e09eff334c14f8cae9efb01642fb81f29ef7085c10885e10c493de605685469eef170c344866e8b0b1c641a888a71152204a2c1c56d0b0a160c3b5854108813dd64558829912a20a27b9c56d0a26125c2c54f71939e185c4ec4f6f8ada11dc1f38442988b0f2c1df84fe970b311c62284fe97072e0c5c284fe9edb3db435986b11dc13db674886ad1d253dae7af869c8dcf13fc2a386e70b861cbc3864f69860e3d9e39a87330b853d9679c81af07bf05fc01443d987be139c1ec4f6386ce13342f483929ec31d8c3c34f5f8c7e18f42a34f5d90b2210645a883e8f7f154c25e818d108222a43df4f5b8a9e06342bc87bd116a21627acc3e307fd3d5e1f78448907315c427f875b0a8d1e763ce88389eab15bc1cc83e708ea110a7a9c22304c13d463958f4f84460c127a6c56d08fa0e642234f4b873215b423e84429e931cc43b74f478ada12242ac85889e8b1cac3a64f4387ce108a7a0ccbb19660b1c65c4f3f8ad605ec39181951e7b1d54180c7cd10c2230217fc3010a8a0bfa79dc62d0c993ce60b6817d035d3cde2ee86249e6b196433385c29e6715ac0ba8f2a9e63196c33485c29e5f06040d44f2d84e20b3a795c3231e4d3ca62b285030a9615ea793c16b03253c9667c8cf70d4a337a791c09f0146151a790c1c905ce087a78fc141050534c60e281da993334c401b8031193134c6698802d19a1) (ReplayFast.packedGroup 6 0x23242ff86350d7a086c3b3866f0ac2252c3a447678a821c9c3b385c30d3a0da412c84429297085c2ff87650d3a09647aa8f7a9193086c2ce8ce900121fdc66b8cd904e6337c67c863112963fc43c587ed100a099c07f88c9158e079c1568caf01963f627f8c1c90fba1f940f9800704413e561988ad892970d3c66f421b8b3a33a43fb8cd719b2072466f821b19f218c47ca81f31f1a001c02a82210fca1f9c3c5878f0fda22141a78ca90fee336467c863103c2078c18e8009039209cc66f81cd04d2099c79280ff047233f464d8cc103460d5c07e8aa1129610b4014868102823cfc7db8cae9f2b1fdc66c8cf90c62072466f87dd0fbe1e2c3c787ed0fce088404a8c9b04723c9418bc34f04d1086e3fb8cd903923ff47e3831704363fc218bc1cd03c21fdc66c81c91ffa3f1c171827f028232bc6748cdf044218b467b8239193600d41a7818b062e099c7ca80b68f4f22cc3d3431799be040c18b4ffd8b3a1fdc66b8cd90fce1e3c3ef8f8d062d16766748cdf069e16727fdc00f006a32ba7f8c7f719b207247dc459d99d2335c1648ced0b3a07841398cc119fa0d5c4f94fa985ce251612c8cec8b3b335c2fd8cf90be216742cc8593042e178467487f719b2072466f89450056012c029804f03ce326c7dd8cf3195e025412c8fa9044233b467387e5069a1e2c3f6881b04d21a7c7bd83a506ee12cc25c8f8319f53f7618b8cec928b1fdc674859919ae17ec67c82c919da33640e489450f161f947dcc221012e0c5a4a2ccdf19d2073410b85e103de335c1a78945195e00243f6880504ce3fec44cc0ff0316032c64d4869869e1fdc66c81c904e61e4e10f87e50f16201418a400980123ee42cd8792801300246738869003e004c0e682a703de16a414147938012339c434801319ae337c0e68ce9042e17840f782ad055e32bc67d834f1fe21f943c587ed100a21dc44c826701fe3ff47dc85930bf633e47ee8ca90206326c06983f30f26194c67b479384e61e4a7fdccdf069e09cc18d4fdd8fee33641398cdf013a096464d8ced03163f727dcccdf19d200246738013039a21a410b85e103de0d3c3fb8ff10fca1e2c40282ad195e3ee466b8ffb19b13ff600981cd10d2085c2f081ef1fe21f943c5880519be33a40048ce7069e0ab46578fb90fee335c66c85991ff73e34654809d1fb13fc67dc80910fee335c66c81c9043a088417385990c6233b47c688809f73002467388690122004c3fb8cd9039209cc66f81cd0fba1f7c3c5878f100a22643f382210b2a167c3168cf70bce07bc15382ad055e33a46578cfb069e3f643c9cfe30ded002604887f719b2072400487df0f1e1f9c175821c801302447d4886900261fdc66b8cd9039209cc66f81cd03e63e3416382cb001232a46748ced01e2082c12c8cf519f21aa431882210fca1f9c3f4878b0f1e1e4c3f688850ff209a433c83470ea20d1417182751fe21b740f785eb19f53ea67d48cd690d3335c4348ce71f723ea62fb8cf504163ea27dcc7f710d2339c7dc87e90f261fe43f3878f110a1f7c3f2878b10de1fb466b8cd9039209cc66f8b6316be07cc7c682c705960b340048061195233a467680f10416096467a8cf90d5218c433c82690ea20d1c1a282e304ea165c36e86190a1a138438a88471fdb22e44514fb98fee33640e482eb1f8d21a604887f719ae33640e48fb910d233dc120862d013a08847d88ca890d33ee40f081e50122008c00f80130fee335c66c81c9039a2d845b28fe703e63e340058ca904fe0a0c05480a505c61ccc18286db0dca151c10e825919f61fa467c87930c6221a42d185d519e6103c2af83929fcf07843fb8cd9039207343ef878f0fce3f1c171827e9f731fdc66c81c90122166411087e50f16337c66b85f719ea082c674834f100a078400f8273039a3fb413f4acd8c6233e24a2c2ad05663ea467348c9928a33023c4c789001d1fde66f87f719d20d3c7dc8ced1fce3ee46768acd11921fdc6748cdf039a0b1c67382f7055e33ec7fd8231049e189c31d8cf71e4a173c7e54ffb8fee33a40e38cdf0142029c64d8ca90206099c79d889e9f731fdc6748fb9040233d456687f719d20b146738ff9855e253a7fbc10304cd2b3646487f719d2073456682010bc2335c0f7804b1f7609344654ff584e63fb617183149f77326c1398cdf195204c40818988959b23243fb8ce919ea085c1238ced058a339c7e1894f8e1e33ea4a2c35719f925060c1830291931fdc67488c9049209347dd48cb859233b2464ccdf0fee33a41a782331936078411a8273195204c408188cb04ce1fb43c587dd113e335c100824b1e4a1b4c4ca489f8592016c676889f03e51fde66f81fd0416335c67a81c70bee25143fb82331936093c1288ced19520d2c02d810303e61f7445887ed04cd1fde4a2864111921fdc171820b19ea07341188013014225024a2c1fd19ae071c1058cf519be33e4354894f03c20ad41538cfb19ce172436e88c90c7633dc36989451fb523263fb82a719ce0b9467682b3195e04ec0f082e3041633d40fe8cd70bee071c66f81cd04623fa4126809101421f7c654813119361e3c02d8103119200d43c6800e929f082c67a8cdf19f21aa43fb82e304e607344a78acd0da6179c31d81ef002608c24a7c20b19ea337c67c86a90fee09cc11a823319ee1b4c64d894f19ce)) (q (ReplayFast.packedGroup 6 0x3e44134478f8012334c0e282210fee18c41738fcd19f104e609c88b10fa212de0048cd3038a0bc467d82ab096e33dc2e981d903b63dfc015803f02821e3c67944b783a61b94155800919a6071418981d71e3e3dfa189c5e30012334c015803f007600dc6798caf19360d9c2668fde85e307142eb82a103b104e666b82d704de074c0048cd3038a1f743f2813905120aa41558caf19f600ec0eb87d5114221ec189880519b20e4c17982e705e233b425b88988ffb33e4319c5fb0c623fc225bc00919a6071401d81d70fae222444e85d716c62d7c46482210b32167c31981f30dee017c25b82cf0a521ff445a88509193002466985d7038a001c04a81f31936166c2fb86f719ea12e42ed8cf3009a3f8a44cc00919a6175c0e28cf70c5a3ee444c48058012334c0e2803b03ae1f54450887b0bae2014320863b113120160048cd3038a337c01d81d70faa228440487a91192326c0c586271952029c1188805048923260048cd3038a337c01d81d70fae222444e87d5114221ec3e988b30fde175c0508231046e33dc44c824f04a233b4654834b00b6099c0f980ff0b32166c32986f707e612e4066804d19e5226667b8cf91e4a2216314864c8c4f024c08180b68627002466981c519be32bc01d81d70faa22844048cd705c60e4c1898cd88273335c66f81d3027209fc14186e519f6002466985d705c607141c98cd905ee33b41a582a110e607621c9c7e50fba087c10e8599000e07ca189c2e305ee3fca09cc7e519ae337c0e9800919a6071400f8015004e04e40a38141195e00ec3138313050216a42db86db0dd61b9467d85d7054a07743ea87d71142222443d87b7113a2214118800919a60a942eb839319ee3f5c32943938012334c152803b16c22d9411b8c9b0316054c25984b919e6103c1c948858012334c0e287e519b23fc410f82210bf6025c67c8fa919510c4e171800919a632bc01d81c5043e336417b8ced1efe0d2c0eb87d30faa22cc45087ef1012099c18980ff0316326c11180ca8c4f00246698141195e00ec3f287dd19ae337c0e285950b3207cc003805b1952189c17187f719b20bdc6768f7f06960774439c7d5114221a640483148fef071410e4627828232bc00f8cdf03a60a043728cfb0fee33dc0048cd3054a0024669803b038a16540ee87d511422024313880519b218c467c8fa9043920161268231046e33b464d818b06960c6a3fbc62d0c5233641288cf88f37144427f479380a21e3e26681608f1b07140eb478b80120a3466947678b9a34c20d1c0511ec5002666f87f719b2072400481fd040233a467a81a3069e1d9c67682e71f8e1f943c587ed04d2099c35486af19f233dc11c8c9b0206095c654476799be00240fe8ce9069e068c1008cf50fee33643b38c9b047233dc31686af0b8e3f2a3b3ccdf001207f4674834f040233d43fb8cd9012a1e343f2878b0fda09a435487668f1b00243fb8cd903921e3411041a38fee33640d1862d19ee00241008cf503fa33a467e873d129d1e36318876784aa33e22cec6af04d1068e004820119ea07f467481a31ff216722d0c8a110e516763fb8cd919ce0bac66f800903fa21a46744273830a060c01441a399be00240fe8ce9069e1fdc66c8273158e068c67382eb158a086e19882fe8347337c00481fd19d20d3c3fb8cd9039209cc0d18ced05ce1e4a0d1c273119100263fb8cd9039209cc66f8b6319ae086c16b820b19ea17dc3b3826f054e16742d0834b19da002456c82e3067a087c54b87e702d61e3c16787df0ffe3e343cd87c9032d00263fb8cd919ae086c1058cf50bee16747f8878b10ee337c004823919ee1abc2e3864c8013337c2d08cc1069633b43fb8cd919ae086c1058cf50bee16747f8878b0fda00240e48c9b012a08843f3878f0fbe22140f98f8d00aa32a40d1878d19f21aa4135867b01fe10b407e478d99ae086c1058cf50bee1fdc66c81c90b3a326c04a82210fce1e3c3ef8f8d1952337c2d0834b128916863fb8cd919ae086c1058cf50bee16747f8878b0fda337c13382690d521abc67c8cf70b4208e464d810311323f722d0c21b041633d43fb8cd919ae17dc2ce8ff10f1620143b382a71fea2b622cec21b0ece0a9c3fb8cd904e6337c0e6862d19ee179c2d081ef0096013c2ce8c9b195e33b40e482e706963eda2d0c7f719b218c467c862d19ee16843b38cd70436082c67a85f7039208e464d8095113233b412c8ca900b63e343ef8fe70f1e04e40a0878d1ff522660f1821b0ece0a9c66b820b19ea17dc00487f719b207241398cdf039a0b9c1a58fc71f6e1f9c657878f02823c7c3ef85bd03e60154014476799ae086c1058cf50bee1fdc66c8ce70ece1f9c3c787df1f1a0b2c6548ced1132339c66b87f719b2072410d820b19ea17dc3b387e70f1e1f7c1658ced1f1a32a40f98055110a1f943c587ed0012337c12c8cf90d5209ac33d80ff085a3ecc07e476799ae086c1058cf50bee1fdc66c827305d61d9a2cec7f719b20734316863119ee33e42f3859c9133096456647678392087c10e859f000e00340f98fa704e9086e66b8ce91f6a335c67488cb19d2337c1a7821a8b3b07bc12c804b1f75086e10d859d00121fdc66b8cd904e6337c46481e7055a0abc657876719ee18b47f8878b0fda20141338899063523267ca8ac68ecf2d940e682170bc2) (ReplayFast.packedGroup 6 0x133c7c783810cdd41d62b6858d0b1241ce24d81b88c6715ac31950718c6a4062837c39707711ebe41987aea063155481847c58f8a22e44518718a0db073415e506b86de0ed23cac00f10aa1e52833c72b20cd41a62ed85c2a0cf0cfc8274f278ad60cbc79350658e5640e438850638e5640e2830c71120bf1bbc3a6505d8952052c25f505b863a413a82cc0b10319415e0778f4aa09b1c6433b904d11551ed640c87b4906722e441950558bfe1a72829c77f2021413e2b8904ea0a312a428381510dea154c25f4f8f89563e3a08bc0b508a6045a827c7750d1e1dba826c6b911272254449504b8ac219843a250178aca405a824c7010e991076255855f0e061072823c7fb10ad41164078350a08715843a55017a02e4012820c6610ac21d3281fc723207b0cb479ec5691e7940ee8108714a0731bbc3a45037a06a0afc37e87050b8540d60ab8155005140ce2af874ca06302d40c6502f8f020d72816c6ef0e8d40ae1f38546a053185c1da50278a163ca437a87dc9e7b3cf40c9500d8ae21de480650258a6214cc1814633832618cc1a850238ada1e1480150219082229280fc78106c1200e45a88028ff722e43fd501d8d2640627f6cfed0ff5406e44f88a2908f22e442384e0a0331c2438585c2a02f326c1a850158a4e2092809c6ef0e2940462b684950a26162240bc819102d403e45f8837912a20da806c7250ed9402e38190098abe1d22796c2d91e59401e19a835ea00b142c2a7857a99af1594391832b19ad400e24d858ea0031e0c7fd4fff8ae60d047974ffd8eee3fee2ad858c9ff314347fac6170e3115de284846d0aed3fce0768f549fe312bc2a34fef8e4e1d227f4c487088d3f9e2ac848f0b113f8e2b983331e5d3f7e07581c29fbb14cc2a2874c96c712ac5b147cf90321f3a7edc2a11ca93f663e48fd7859e1ffe45487fe9f9b156c7e3c72b0e9122de137830290bf203c40a88b910c21f1442f81930a3615ea307c60f116d3ef62b8833b035215143b64cd999b21f127ddc72f0e5a170a7dcc04902b2007c0684fb5895e1cb43764fb38aca11842bc4fa98ae21cc41a087729f2b03b422144d3895615742694f918956134a7c7c37b099d3dfe25584ce9ef7218442f4f63828209fa792c57106861db2708c55b0e9133de34986970b8533d6347876a99d31a0c34385c299cf15a466b4cd99172215a66bc57b10ae22e4654c8b70ea9326e42f886110292b1642b889f917222da440c5610cc21d2a41fc569064a1d52412c569065e1d523fec39907b91fde41f87f5916a20923f3cf5d1e511f962ff876a8f9b21843e647bd916a1ef23eec7150fab217c43088ac8c671f14307c8b9101d167e191859b85b638421a6c56d1f1d076e01f81da85ef0fbc7a5429b80f61f74458879e83af183c30684fe827316dc2dd81470509034e17b8cdf027233b40698ce70012334c0e2834d0536335c3198cf503ae1f443e988b111661f943fa87ef0b3609d400687f719b2092c67c86a9069609a22cdc34d19be0024669863319ea075c3e988b30fde1f4445888830fca0a6c66b82f7027233b40e2859f0b36087c66c824b19f21aa433c832504d11e3e2e9864e8c670a6c66b8633040a33a23c5c2270b8518ce09c8ced01a60b14673434d81a61e2c67342f7827233b406982e519cd0a6e0698ce702720b2c676413981a6339c0048cd3038a0a6c66b824704aa094c66c8cf91952164c3f488a10faa04e214dc0d319ce0024669828d053633640048cd303ae0c4c3e88ca9116209643fe429b81a6339c1278cf90bf63fa43ee88b10fa2034c673800919a604e614681d681a7002466981c5027233a417b87d111621f741a68cd70f1e33b40698cd9049a227c65440d38f1e33b41a68cd701a60a6c17b87d1116200246698633062622023c7c34d19ae04e47de434d869a33b417b87d111621f940048cd3038a091c12a82530fce33621a6c13919d2337c1a680d30536002466981d3038a1e3c66c8249049632a45628c9b19f633dc79285d304d20e4c0ec4ac5958a337a67dc63b014208dc118478f85ee1f4445887e519f6095c3c74cfb913233e2562c10305ee21ce13383939f221f4a069c00919a6337c17b813919d2034c676834d05c60a5443942f7827233a40048cd3052a075a069c2e3027233a40048cd3038a0bdc66c829503ae1f4445887e5158a04e4674800919a60a5466c81d70fa222c40e282550726335a067c0cf0026034a657cfef0fa90a766748009052a334a14dc13919d20024669829b053a32bc67e8cfa8ec71d8c3864cfd83a633f23f3ccf91952164e3188cf283af002466981c503ad0c4e02d81c5062607cc2c9859903b22b646794313838a1f743ef88b111661f443f381d90b2a33ca0ebc1d905e2075c2e98cfb062633da790c06b09fd160e27384e90b05202e444880a99fb05041588f9c99e7025c1104b638aae134a5b0c5d31a612d7e1b183fb06f12b667d587d0959b074c15586e50505207e42a881e958f262c3e84ac5959a087a4a7c39b07b9252e0a0804902b1251620f8546919718b432948c98d422212402c6a11fb512de1b184b906ed04e609c84b719be04e4125824719f233b440286a9040a33d244ec0970fed1e3e65480970f1d12de66c84b70fa222c43f2878f012e32a412b825319f233b444cc6311e41201625b834b0fa6))) (q (q (ReplayFast.packedGroup 6 0x4546392874ca29f0e64220514d90b621948a5c2d90e2945263778710a28f148c201514590ca1c428a1cf7b0af9426632e9098a2830f8c426513f8cc2124c36c513d809a0e3289dc04d227317a41c8513781b6065285dc54b0a0611841b790baa26b06bc07ac0f101ea00a2899c0ed026944c6881874c9e8711e47a1512f83ea01d2896ccd90af144ae21c81070d7144a62f68fd2a24f20dc42e512589be10d2891c32902f64292890c6130e21447e2928190a23b1ef40c6511b89f2112288cc0b521e1445e2a0874ca22b0db41ff5113906e22fc3ab5111a07612fa887c04d071d44363758f1ea2171a4422051098866403c3a9510789fa06a2882c36d02961342881c54108513c963928f24a203018c04750ff8036056287ec3430e621db287dc8370f9543e68478546a0bb1bbc82e50f78cee1d4a87ac541084e43ce211804d072143c62aa87bd105a063429283fea1df18847e950eda0a21bd481d50eb9e6a0fa421150e98866439e2918752a1cb149c3aa50e3845a0c121c1c08b07060f5a870cf8b113e405680a8f26916b143c45a50df90ce21c286ec6130da50bf617e8546a1b706040d750d9803e056286bc69b08891fde3fb84ba91671f2441a88b2a1ab1c8c3aa443f9ebe10fc1f850d38732110a868c3970869433e023838ca19b0fa42a350cb811a188c09b813507b2013404e80d0a19303bc22250c781de04d2862cf5d0975430e2a7857b02ea215c7c58190a1832b142bd50bf905e210a85ec54b0dea42b285dc4bd1082425642c8578912f15441b7909509791e7621986b50f3a225a85cc16d005142de2a18448a16b02bc01450b38bd20e3a858c3e708810e4e698839304d942be2928434a15b15e47ae84bea15705b40a450a989aa3ebc16150a78c921d1a177c2ef10992146392876e8f2b1e5442850a181de111a803c5df071d401602985ed03dd3fa6392876c9f8b1f5413a4fb78c2e1c6a7bbc7250ed53d9684d876a9eb70f8c2194f3f9efe3e440ab838e8817102c2a34cf38cee10ca5afc5df071522c645886d69193010c02384d0917301a427f48b58aae1622459c56721410e062558380916318d47bb485f8aca217a454c1c91f6d229e2b98f648f7f12a43df48a18aca3d6a44ac50b19ad222e1968f3e911315bc7f448838ef2401a0edc5d903b521e62b2900490eb171c464486b838e33ca430c5d116bd15fe0e48fc483bf07140ef41958ad6065213ac5650afd072e0e5827483e7071c0f942218392088210ec1c90439087e0e4821e86eb0d8c1ba437786c60dda1bcc36306f1130625484c083b307140ec44358ace10d225fc4a9097d12ee25484ba8afb15942be47558ad21d520ccc56b033106462b58190832f15ac0cb47538ad21d4a3acc5690eb110ee2b3843a8873159c21c44338ace10ca21bc567086d07760e281dc8a532184294400f9142003a3d1c8a10f45213e459884e900f22cc40347d391661f4a433c8b310f120be44a882e8f6722543d9479191521e42432c8a9114d212e45a884a905b22d4416484d91722132406c80d1115215640688749043203441047a590aa1e923dbc8890f6d168e45885a28f1322c43c448539162220a3d6c8b10f59168e43285a290a321ac2d1484f90ce168a294c8530a51213642785289097214429444e190961382424c84d09c11e4642484e0801f1e44007503d8e4605ec81e45778aca15da852c16b032715ac0c945798aca15e2851c14505053e3e288855d1f1d1d5e2b487569e5715ac79547e58ae21f92801c77f2005413e392904ea04706dc8114f6383a63d8a7fec5711ff940062b690008b2707242c94f838bd63e0a7cec1d31f393f0e1578fc29e9315c47a44f578ade3d5a0f7c1cd03dd0e2e1b3838a87230d9c1c846ed895e1bb20a4c4b10291163e2b6858e8b1b15b42c6458b8ada162a2c4c56d0b11135625584d489a312ac26843f186d60fc21c6c36707190e3e1b3838e888715bc22145918ada16421d1c369074508c60e88230888b15bc22244418ade1102223c56f088d11262b784488ee715c43b9476b8ae21daa3b7c5710edd334e0048cd2850b074c142428783a60a1a141c1d3050509fe0e9827e8503074c1404f1f83a63c7a0d6c5730359069e2b981a69e5f15cc79741a98ae606a20d5c57303551db62b8876c8ee315c43b84fe58a263f927dac7091f6933ee0e88cfa9f2f07447cb4f478a263d1a79cc5731e7106be2b981aea14306442928434a13f0f9c213509da0361c523f2c70b0fc9426e37f86f919d1426632b90188e9f1974380874e9fcb15b42ac84890b1520767f2881c906321844184fe78ada3f9a84bc3971eb20edc3fac7f5105942563fb83b4a127408438b40e581c20394014457b8aca15ea848c55908ee108a307c60f06a1423e39487270b85209e4548826a11b0c344ef50898cba4222845c77510331c9444047c390321f0a829c55b20a5400e2ad9002a113195c2e1505b8e4a416a843c7750e4a33d2842c7250686413a841c56d0ab61dfc2c650818e32228c654c8b90ad232a27fdc56d1ff533d62b88cf48ff322843fc507f8e4615a4195875499cf153c3918177065a339c26d8f3ca0fb05f41ef50038ada06cc801507b8a161c8c1968ce69f2b15cc1cc84811f2941e63098716a0ef02c420148239066208a25ec4a90979133e18889dc8703) (ReplayFast.packedGroup 6 0x41c70251c58ab24712270c82909c146363c1855b200213a48de92190a0e0b7c16b91f513e227fc4fa8617231a46a68d48a00a127141c84984bea3eb3f1c8fa89ff13ea185c71b521985be27ea90bc55b20454856199835ea42747d471b52118cc61d1a907c4910b1d48362ad858ea417144c24a8590a0770dbc81d84baa41305ac900520787e2151a902c7cd1001480e1468d94a4030ca479651ff9f321ea28fec663048947ee3a5874723f31c9c38351f7827a05c28facfdb0c4a47ce2d88706a3e317ac0f751e98a1647a28f7c6630479474e50691d3141547b60288fd2a35346a438c51eb8a3215ea8f4c5071471479e301860109fd479634e825ea3c3478422151e38a16143451251e184b211028efc7470e4e47462f58706a37720b42014fdb8bba46ea657c1d9195e0c6a76aced505223f6a76aced51cdd38368e88e0c99d333a42bc51d1852247428edc5e723b547763098214a3b708e40f751d38a964442706d1d31c1947661b784bca3af1c548eac7d50af1474e1468ddea3a30a846e851cf8906163a62fcc05051a317a8e6c51b0a323cf276ac28d1da9472e1988f4ea393088c11d51c78456170a8e2c48f0b1d46fe1958f2ca37b144c2c651a9a03641fa8cbc3af1c493efe7df87eea13b427483f4d8d99fe327c0868d649ab711cc2be4d518a16228223fc47f13d11d3e380874688ff36344d889e10aa611fc0db81b513da25ac4e3878502ea156c82991970e9e27740a89051108a0c3c3e189df031a1cac05a8d5a8e9f414c4f185050ab61e144b5874f21ea2794067838b016a0dbc23290bf1aa2120c4f350f5a0a6156c247866121ea22028cbc9e312d61bbc37a89dd0e9e1d1c33089e5019e0e2c05a836f1aa93d0e3308f42a303144c24a862307a945c633886d088ff26c46c689e1230227b48b8847f13d533a6654885688ff33a44f7855308fe1bbc8ce916d138e06c44b5919713ba22544ef872b0666060418182ab06b9465e2a98151097e210442c830f0af2277c234872b1ab722044f2447f99d227bc2a987470c9219844f28f2910ae21647c587bd105a45b44e381b112d6033c23480b5080e100c1b7852507c6278c0c689e7097211fc6ad4ce991ca23a4392888113ca463438490990e8e465c3468ce913ce1c0422789dd233e3d767ae9050a32f1dbc19d8335138e1b544ef844b232d058e2b08661084505760b1801502b9466623480b511413d5607d8f54a30336344f0878113d936366c689e8a07f1c9419a91811f8d36364f080f7136206d44e38d8d13de45b43e48865207d429e37790a6a07f05d40b587830ab640fc4ef8fc70dde0cc4283871505ae0d726c6c1b5138e06dc28385531b1a27740a886f505b244426c6c72502ea25ac3c1855b0e921d2c37787010c9236344f184710c2e1c4445188ab1f16224c85286b5063a19c43b74d8d8d3e3d1c8cc866e81ef03dc4f4473f8096032a07bd171136227848de89eb1e52215c42c889f108241444ee82df01ee0d7419d833313de08be83f89de81ef3ca442d886510b2210482889dd05be2174449882710ae227c0d8896b11d223942b9877906ae27bc83f89df0e560604181830504ee03dc3778f830e7e1c443098617042608644f191bf010a022c2788f79005103de82889dd03021cac181827704f20c1423988e911ca36343098711045e08b48c289e301ee42ec4f285610e9a192479a86b50c0a17fc33b826301f6279a07bc61311d223940a584b905860ed40f38201041a0e541cb802913ce05bc07b80749b1b41444ee81810e560c0c13c830508e623a447291a913c6185c3888d8d217627942b0874d0c921ad479a86710cee279c8e1c1f701f6098a6c6c14b09720b0c1dd81e703d201dc1c882171d4209240838d8ca35341444ee81810e560c0c13b91a9055a056c0458218a35341444ee81810e560c0c13b830511d2239416181e7235213ec1ce81af2383029c01451a9a0a2277416181e903ce0604395830304ee0c1447488e5235206043958573042e47048df8fd309e21584207874ca383085c8e083daa35302148d451c189d646fe3958181060a09240d751bd93d63ca442c884110ae227c7c589e1138e4144891901513ba277c4f782df0ef20cd41ae51bb8bb61d1a8dcc0fb089146de24186910dad46d62418440a36714bc2c451b185be0d728d7c2790b8546b68708856a3570dac2a351a9845a00a28d3d1910af546963bd833523471a3c7a451a186620d728cfc54b0af1467666c8f28a3370c043ab51998c6a0ce43b751978a9644b4891519589fa06ba8c9cf2923230ca40bd918f90ae3e2c852518d867240328c5c5e507b5462640087ff0f9a461e45e9014a30b187431085c2a30707d410851818e96178c80690710edd45fe2f18706a2fb178c8bdc6350b8545e63988302a2ef19042e1511f81b6447c21b5175845e0c128b9c0db032145c64f4850313d5208641087daa20b06348828f58a2df17941c7516d82ea3c9a8b5c17503253dd61da8f750e2140f60b5903ca1df0f5c87783dca17f15447ac90bf097545a641888c0a2cf12ec810d0210e214596426882aa2c705fc07881a6a24b44940c84f6f874203e47b75161822e1a94201515f8c4612541ee515d87d610a28adc7cf115d45664568f7b0af5455e4328714a2ab1cc43b9515389f20f7238dc2d90e35)) (q (ReplayFast.packedGroup 6 0x220c16f854b11da23ac16b8f29112a215c42d89f10ff6219439581811fc63fd438c8303060a06ac275816509f605bc4fa861304de029c168802903e2022c10a805307b5413e16f88ed11d60b5c8278a010e4a463438587091e52216c43287150dde489479889dca14f06c4883504f85be27fc2a582d70ea2429c4b6904f13e20cac39191a919d2185c233845b13ea27dc855cff313f1429e2a584731e52225442c885b13e220b4432872b0e2a1bbc3a487470ac219244fb80b5214e12e4203502785be03dc4d9843113fa27ec2a591e905ae1e04813896d2266421450088951e5227c442c885b0e5620b443288810e2a27dc37780b508d2429c3a384b9215544ce16f80f7086227f4813878113f647a44e49133246a27c2899c431204e42560dd87811049409e3c082df01ee26cc4fd843113fa409c4f891a51402413c4e4907982d605d4197919d0325413e0d89214a04f1e0416f80f7086247a44fd89fd05ae41e44e481b123f627dc8139239209e27d41b7913308c2425404389f9071a121c77f5133a47642544fc84872265413e24c904f219548ee225844f026a03b44fc523983620b7c05889dd23fa03ac104812ea12b0dbc2a58f59105a4252813c0f705be0b5c21889fd13f647a43c09079139247ec4fb86130c3e188c4fa838b08c20dbc91c848713f20e5c1da8827204d48e60d88e1ea3f71e0416f85610cc244fc30f91faa0f3152c44a912314021f247c5872510ca215c8cf923913ee412c89f86ef20f148e6225844f08c227e44fa868d246f188c36b52358a9625b444a912314023e2c39288571102467c23489f6a4671c8c67452318a82108a917c181035548b62998f50a45713ac27d83daa4534674852522784960852912c7790e8d487604683d6a04f216c8cf44bf8b9a34c456381f281ef12fc07b82d7204d480e2db8706a15719242034dd1a0fe2a3a6cdcd9b051e480a6cdcd9b053e374207bc0f7137d2afe3c08880920f41fc55f488382fa05b40d4482190420dd238bc17d215512fe07b8431138103de21882d70e2e47a407b8907110605ac5208a390aa6054425f504f8cc61b62483d2051419220e19a80f708620b7c3bc917f0a663d444f540f78e2e153c21891e902ea0b5c1a3857b10ae216442d8f8b108221948288907121248148b690a50e2a282c51e831d0dde1de4806904f0e8e1c2c384888314763cc407b521b8446090225fc32f22da1f1c3e488410ffe12fc14882cea41715848e9c66d0e95429e281855308d202d42bc88a110b2149441688410806429c25f471788620b5c38b89d505ae10c438b91d30e5606048e589e8a3a7482c8f486f502a20c3c8e950ed8932432a81dc43d09453a7602080cc94db113c1f184368f870d1c23f4717a3d243b2218c2df05ae1c5c1a98359036a10c453687c3242627523e1d21b0f852116331874a8f8748140ba81b7068e1f0c197916d0f8e1f243e7884110ca230c8288a0b0ab640ec395874b108a28ec3ab8e9d0e252116331847e8f8728f44be8a110aa641440a8855b0e5621143a587c308fe063433680b5146129b621882d705be1c5c1a98359036a48744d7920514da26fc4e289b50ab6141c9128fc694db1bbc37a8fcd14d94896395874b0bc61c1c372830302e63c9c911d1570f91481690491b5a40a448a218c2df086226ca52cc32f207a462453082cf04de29648afc22305fd2146395830288630b5c16f871706a60d640db81b513f627244b684a90a0e15ac0ba816b0862457c4ff92210f921f2c3c8883710a219c48da80db08be0e5c21b89f507c63d1c4fb522182d6448c0c889f101b63d248dac69b13f1457e0b5915f2246468c4f8515f8ad61f243e587910f660e548da89f901b60e5c4fa8f470a26457c4fb8077016a114c08a51b589061a3422090258a821dba218c16b02ea15ac2a9850709522804197916d0f8e1f243e788650ffe1e4446182cf072a09bc910902513e21c8c3ac884b0ce20f8421891b513f140962839025202227d41cb89f909061c641d48ef2a44328044ff87190eae3a763548e9ca43f19dc3ab521d85be1c5c1a983592437156c8bf521983060a0a8bfd00d0e4a1c243a4917f0e95483e3758282a17305bc85c4cf388c60f8c1cb8cf2a04703ac0d54fbd8ab2483a38bc2d720461c5c7de920b242705442a986f52221482e1878a0aa223141c8884fbd8f063ef416f920b1476473c51186170ab6484c7e3520b8e2e408c0a885530a0e40ec16b9110a40312142c74db9851a36e28dfc5070a1a288a81dc6ef1f993ef63c2882586620d7a38bd02305ae26fc28386f50e2e1e1490591c5137226ec2a8903a8e2f408c4df86f50a0e0b5c38b816502d626bc7f189b5213a27143bec77d1f791c5e81189bf0dea141c16b8717138a1c544518f8b0ff6227c8df89b5104a26bc8facfe309d64002412c2d7065e209416987570a4e07c4338819901aa0cc41314717938626fc37a85070e2e185c4dc91cf8a26400238bc77d1f7a26bc38b88a30ff648044da8731066a1db42749000a20f0cdc07581ac9f7b441c2c684e909d63ef2883c5330a620cec883918d86761db2811c2df204626ca816c6632059408e90c8783231a0b7c2ad9022a12f1a3c3685023a41627d48e289f706de154c283858f2046473c225896d13f202d41cb8f5907c6425c4158833086a) (q (ReplayFast.packedGroup 6 0xa0a59dc0410236405259bcb3b166e115459f4b3b889e118459d46898d120e7c22050f98ac243e2933c3cd0bbe011c1c85265827e029401452638a1209d2402c5c7100949865098f8f1429497e26c84df0af233640c9525d8a1a185c8a248bf88b619dc3a988bf118220dc7bd843309b215e28ddc677222633ca8d4c0470bbe0f341c7517f9db63a3c3578ed8a01b18ec2f382350cdd3e1e71c8e010d5e38ca494c2330096034248fc9310c2e24a240cc7792352247c7c38019004e008c00e900d09d21c943bc917f201620628bfc779236245fa48fd1bb123d496e2af85611fa546ee0e881cd002e00848dd81d1039a073c3bc835f0476047412d5259874a189248fc1d103a60bfc3bc835d123e03da8ddd1bb04793e1e3bc835d1f0e022a92bc5e50bd21d1a92ac5eb056a1c1a929c01501993e1e39287790abe402c7c352518586493e0a08286a49b056c160523b8022006c0ad52218a16119c8eb51d58836128a8e6c5cd03b13a161758e84a15b140c8564119816a04628ddc66d019a08ea8d4c55f20e3022c1ae4f87a01a13a43bc87250ede45fc3a58f8720e1404e89681909f0f157c37f8f871efd24fe8ea8718923f24fc187891e9fc71bd48494acd809205824cbc017003240622c6c5570a1e1632491c6010e1923b6476846908e628ba476c97b08ce25ca475c3d5041e0f5a40cc15900520d9c26840f7932e1e044cb835506b2248c91d82df0a1620644e488ed11d6022c16b89ff2026280456689f120fe46a484e88c10c2e1bbc7bd80f6959b157c44181810e560c0c1828fe303562b3405384eb02de3e447bf80510051404e3bc899695eb142c2bd40f781ee27d42a68f8f13ed265e16f89232476265c4ff808b0abe142c40c89c905ae2bd450087251366153c07b885b10ca404c8044af58a162bd407b854f136503de07b8578932f022c2af892324760b7c2858819139223b447582d7066e46ec4cb89b31402153c57a857aa377197437f8746a34f15342bc51a38a9a119c2bc4fb38a9a3eca84dc55f09a9418e0269014a07f041c6b65015813a03327e2c72b0a8d3ede12482149ecb02840664f27839e073410a4b01809e135257fc04f00a6134257dc55f1f21262657b8a00903320644c44af782d6142c19791cd14c92626045855f02d62624491923b0a160b7c16b8a01065e2bd48e6857a95eb215c42d889f10ca41fc38a906313e129968d6857a9033299440c4a69a1363d9436a4a65924648ec2a6808b0abe262428582df11d623b481f91a713e12066045855f1312248c91d82df05ae23ac47689f7207e20644f889ff0a16448c4c987c913ea21948098f8e94c31d2c7b2874894b3198436c49978e4a40343b78683203126560b988b69327142c2368fc51fe926264c4835506b2248c91d82df05ae264c19787791401264e0b5850b1bee264c891819313e205cc28d857b10ae1fec44f82cf202a09bc8bc8a009327142c3e48f8b10ca215c38c86b304e926468dd885893130b7c3c089fe9303186c34586d6924749340da82df13920b7c49181751365248e04585570a1e248c0a58f910dde13441b6924d06b222d40db83530ada12ac16f82d7130225b44d9898924421f1c3e4882d10ca26444fa850d1f6d26462258f4708fa27dc52c89f8931305ac1978f3d03161c746a7804d082a3c8c066498185be022c9268359036e155c2878923029613441b68f910bd222d42258353132e1f1c4168a61130226548088fe7090626447d7838f132615541f183fd009a1924122898894c31f1c416816b08962994530850d14ce27fc24189f894cf1f2c41b87c90ad62c02532c44b1e8e404423e8afb14ce296457f4a6188962be45328fe709062bd457b8a59816a15547ac49979e4e265a491c08b249a0b7c0da89c906b20d4c2ab82d702d6468c0bd81751242248c52c8a61207e29a28d1c359116a06dc1a9896d02d6468c793816b234648869108a00a3471f2c41b87c70f7a1f242b5844b136640c44fb8f4708ee27d44fc850d1603036c1cb87910a3a10d24cbd12302d6064458080db132a265c8d1898c96032c045738b0715fe1a6c7a44b0189062c048d18ae2a23b1f1c05a855522394936045924b8a1e4002924c8651ff1491e2878557247f3dfc91f8f90a48b3cc43a55243830206ea920cf911efe050491fc05102b148f62988533060948ee16f89fca473088c11e519b865e466c8b652358e2a406c3a952258d1e1dc43b784e90e1614c42688f910bd23eea90acf39242a06bc45385430742110a90ac4fb02de110c8fdc3ef0051476e223844509f6150c0d746398c720fc28d2c51107b946763098718a31b012402684d0a317185c78c40e591060392899d08f0e953d9639290991ec94436182910d05fd441e0fa825a81cb03941efc883035a06ac0b783dea15740643b8504f81c6039c0145027810e0204014501d8096476a3b6c76d203a1dba349c08d026910c630c88550fb503de2bb846708e6116c4fa89f7215625b2045c0f708620b7c16b89fd13f623ac47691e90aca12a44d9902713fe022c4e4816b02ea3ca442b885b1f16211c4329123214a3c9c1ca8ff50e2a1c644f8831d140227d437786130e5640343bc876f0e8e0d7c274870b0e121a4c0dd85c3011a462a045c2df01ee10c44fe902713fe26cc4fd91e9209e0d641aa87791402) (ReplayFast.packedGroup 6 0xdde34f80ff04d50bce03b856f09e615b427283a507ae0f6c20d86cb094603fc095811f00f6015c5ca40998b2e00fc2ec864916920bcc1d2843101310bce1bb83750cfa1aac179841b018e158a33ec3770ade15b413580ff0bf2158c22c846f1686199459e45f98ade15b420d849e8ac715bc2b9856286ef15bc2b6857307e60bcc13580ff093e0ddc2b1cc2d16ca18c42c982211746024493f43778ade15b4234845308ca2ce2179c56f0ada15cc34f86ab093a30b45b286310b2608845d180910137046c93f40998b2e0e941bb8375095215442b18ad90c62164c10f8221013602642fc86ab080620ac179884c8bf3158c27984e504d617e42258b1307a917e6201882b10662134391867d0cf217e421a4b138ade15b423484530c462d0a56ccb5918620f4c61686ab04d20d3c1078c208b2f165c3188c28800b000c144804d084217941c783a515b210c4002400385121e3400181d8800b17940268421071e0014318856d0ae61f447d582210122033407f826704d60d1c35581bd17c246a41e38b6495b30a241d28431000a18c40188b1315b21e32002cc31169a0012218c5cd0d5217cc21881d896270e9414480310f1a1f643ed87a510aa2c4c2e68b738d522db62f9861896272c4c6188b4d878e30b4355811304d52c4e1d2804d04420244003807b0ff303fc06645979852164c11088991742001c6338c0104a63032002cb59079a30c2001c5d70b9a17642cb85950b8a0a240158003000a00c401d8b1304421fa43fc8b4d177631d41588c5b05d6072a5a6c421071e2d340d18c8323522db25a6cb4d079a2efa5a4c1c50fe21fb47cc8fab03b61e340ec8003006200ec2e285950b9a175c2e98b11046e0884589cc29176630ec21084cd23d92c465e08c7c957b087440381e1048a47f455e493b8f1a24ec0ec4abd851215c42b68abd03b21f643e9881f0fde2e4458883470f0d2c462b7856d04d2099c35580ff171212942518413074a0fcc5c3803f06e92af62eb8b8f0e7a2e4249dc5d7171e17345c585d9170e00c401d8b4925162dca10ec21d100e07841448b81188624ec11e8c1b170a1f444c58fab157a315412a825918160c4c5ce4abd8c62164c1108b9d000e094c6008c0a927708746218b81100e0a2411b8c510ba607643e8898b049a091c1278b9d1816315433ac05b1801087629c8537063a3d3c10e88070a6e14ac5c082370cea302c1648c41059630fc49cc2ab0e9919d6144823718a2174c0ec87d1044e1f6c3cc81d1038a15bc2b885730496092462a8b9d162219d4194832b157919d62178c49065218a4429831d0ade15c42b68573162624e449d831f157646c416f835b02562ed434f86a10cea129462685a30db646125dac5710ae62b0c33c86cf0be63132589c6290cee1932588c2890ba607643ed87990fb21e943eb880b0ae215cc5888aad064a0c52588c571179e2c4458980db065e266a589c56f0ae20cbc5894b118c52174c2b7856d01fe049c0958b5b189200c402b807b0d4610bc32784611621087640381e105122e0411e8c1b05ce2e143e8898b1f56226462a821f043a1664003809703e62e7412b8c0a970b071427984f509ee13940ed878d05e22e1401d8c570842068c5da4bc196d22f046448c7325171334933488780b607ca403c1e116f2201c443928b180608f4946c5ff0ade15c431a86bd0d394a2e5f9928b068e2fd49478bf9251a2f12948c7e103e54a3e338856f0ae60c7444c826104ba3eac04e806d0fda03f407f8266a51708f42b8856d180a1b243c34c018bf607ca443c1e1100e2de4443928b18014a361ab8c04a51715b42b982df04322f14944c127037530060f08c010ae215b460292878cc61e1a443c6490479201e0f08b790ae215cc11b8c0117ea221c1118227100e4a1c1a3834b068a2fe2943c23718022ffc5fa86af04d21fc43f787e110ce4a1c43a8c02a50f09441258b9717de4a1602d8bf78bee07ca403c28917ee2fbc125824718062fe4352834b04d21fbc403832b06292fde2b78571250a2e5c5fb8c030bfe1a743618c0497ef1a942fd8bf6a50b02842b78573049a09445fc8c0306961a942fd82690fe21f840f9805500b203f408d8b5297ef15bc2b6805b24d203fc083810b16a62fec1e984a50d9e3012443c1e116f22fd411b8c01014215c42b98223250a221c601824f04962fe45f7834b15760b7c1648bf6910f15c42b9856f157a18a4352888715862fbc123824917f22e5c1a5842f04d22aec5fd87ed23621b3c4298bff0be619e2942cbf518022de4050856f0ae24a1c5899289180618a4352888717de09245cb80db085e2f14942899a910f15bc2b98886a51315bc2b88b1317ea093c128824b17f22e5c1a580db161a2f144cd82df024e0842943cc0116f24a24601824f250d4a26050856f0ae618a4352928917de221e2fd8679110e214c3f087ed03e609ac02a805b01fe03f45cb5289848e4a1e1948bf8a50b04ac5fd528382ea153c0c6519f8a06467a940c56d0ae606fa93fc06301f949f601b878ca4f705ac197918905a949e679c8357034d49de15e84cd057502e601c83751f4202e2806c781201949d67cd864ea4e717cc938c5cd086249be01b8d30a4db0f247d7526b80b617dc934c26b1e7607ca6dbd2691b6e0a7c7265269851e0a346d45023866e06c481150158dca))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc0fd80288f5b089c11e467d8e924a1c3a642cb8ae215cc33e809b8596026c55d467f904e41ba2b1c7990c990f4e314864e81bf04b436b4003800602c406f837783c208ea06fc377068e000c144822501be078416f8563049a091c12783d317ea2e74605889918a9158e33f8c4287a70f4c2b1467f8ade15cc5fc927d0fa61fbc7fb8267173e03fc08680fd00c62d721e9c347049a091c127835707a5158e1ad8bc5049a091c127927d172a2f1c4428be6885f262c33a43d3991a2eac60b86751e763fda06fc31d044a0ddc1a38003016215b42b981e1048a0b7c8d8835b12720f4c2b1824b17ea300c5cb8ff70fe21fb43f787a30f5a214c3d381bb172e024c5fa8103016215bc2b680df04322d4c09886c9005a015c03d80bb074a0fcc24e40df840e04b45ff8bfb0be61aa4217867f065e037a49cc56f0ae60924108812124fd158e144800324fa1f4c3f787d90f5600dc1bb82df06b646c40f080b1048a0d1c1e9824b1272086456c8ff718aa31345898c4d0be61a7c332865f0d9a49c42b183a5008e0e3a589c0930ade15b42b98b1301760fcc0dd808d025a31243538b37085e2d0a589c56d0ae62c4607f81ba95b32e745d28ba9157b1aa41344939851249f43e987ef0fb21e943d58037040e1b2449c8b9d1696043413349398ada15cc0dd8093016215bc2b680ff0262099c05d8b5b07e6015c03d889d874a12721e9c213251a098a1bbc003016207841e9823b06ee088c33e437783c2000c05885710ae608ec111834506ed226693e8885958e19d21bbc1e1000602c41bb8c70909b074c0fa924f0b7a00a2403c56d0ae606f2177c1f704250bb617682ee87a7000c05881e107a64a0407f828906ee3164602887324f91e3e3e987ef04d61a7c3c3467d864a15c42b9831f06462ab22cbd1ff016d158e5fa8c49189a311c1d5927287a7078400180b117da0dde2b8856d23fa1e1a179cbcf069e2f42165c32f06562a9a10ec0591801026e1948b0c81331f4c3f7826a812f025c110400580aa3002001c80703c20a2410e8003013200c43c687d10fa6262c7d587ef013600141228b8d251a0ddc5c5400583c2201c10e800301320a24018878d0fa2262c7d587d30fde026c11b8004837f15c42b68786800b15c42b681bf04ce09ac1a3869f000a1e1c64641bf8a6e14ac0838113037e0944124824d182a31b416582c918ba24e463141bf8ae215b45d48ba3000a09a41a38bab0d8e1e1a04dc077038a08f411d809b037e0bcc946821485e715bc2b8856d0ae6305402c81f30b32087c17182e718da0d141a3826704d203fc089869f07a506fe2b78573037e027403680fd01fe095c1298267069631b20dfc5710ae606fc5d48107113a099c17182e7068e0d1463641bf8ade15c431a860b0d3a1a7c360826b020e044c5d1409b986e4a346188f7d1812095412b8c2517360d2c08382668133000c10e880703c20a2404c823d04760bcc61b8b6b037e026c5d48313182a15bc2b8856d0ae6081c64085cd03b21f443e98fab0fde227417182e718da0d141a382690d3e1acc1e9d1d518f1026e2b7857301350bce2b78573251a0bcc6188b6707a6026c5d243d3a51a0c4c608825507a631ac3f682e71f562272179c5cd03b21f443e98fab0fde0bcc5ac856316960c4c44e8b5505ce09545ae45638ada158c34f86b301a6106c08f903a8ac709a41a5825916b90bce2e681d90fa61fbc2b7857307a6165c179809b813a026a179c5cd03b21f4c3f782f30ac609a22cbc56f0ada106c360812909450bce2e681d90fa61fbc179826b0ac71acc6168ba30626303a1e9c6350ade15c412b860b0d3a1a7c360826904d60bce07f82f28133000c4038289013208dc5c6928d171617340ec87d113160dde1bb824b16f50dde2fb81f300b609445b740998006087440381e1051209141bb87d30fde0a2404c80ff04d60ddc3e8898b000a2dac0dfc12717cd0266144856f0ada158c134869f06ee1f444c5800516d6321c35786b1190231e41e984a4800b1a7c2b785710c82092c34e82510be217fc00286af174e221c60940059822221c5d240038512201c10e8abd1692000c11b8005013206fc134856384460d1c1a58562837f1a940df8b68813303fc04c826b0d4a2da22b1c5710ae60d142b6857303822f521bbc1c503b61e340ec82f1007617342e98b1085e70d1c2b6857305e6042c0e08b9485e715b42b981c117b9026607f8129013209aa0dfc56f0ada1a7c35286a9013212941e98c7c800b08dc1448b49000a0264134826b020e044c5d1834b049a31a204cc6ab0d4a31da002c28900621e343ed87990fb21e9440f8237169200141d28431013206fc07f811f04d601ec3528057174d06fe14480310f1a1f6c3cc856f0ada128c34f81bf0ba622120dfcc7d0d9e322a04cc3f3018e1054018856d0ae606ec5f28bd90ba60dd2002c56f0ada15cc00283f3018e129434f8269068e06fc5f286290f1d00162b7856d093e0ddc24e40038512201c10e8abd1692078411e80030fa21f644c58fab10a6207c3d280050b2e176401f809905e619f41d6884d0836158a426cc2d0c62164c44c8221174631a40038c0104a6303a33ec56f0ae60dd41f985630cfa03fc08381131746027407e805500da3004607467d84d601ec3558007185a17e631882208ac715bc2b6849d0bf2) (ReplayFast.packedGroup 6 0x2d8e2878b629fef1dfc4224c758a1e463463a4ed1a11e3b427fac77f24213fb63778c7a9fd31e9c3d04fe18d221b4a5afce1f16be389a26ec4dd10953e6e3318f449efb0b6c38a4f6d8bb6189279dc3e30fed0a6e4c280590535302e39287751816421a796c7010df633da773c6ff0cd21d32770c6ff0cba1d3276dc7250eea2112768c74b0e921be47984ecb853e39625e0c1cf17813a4e2d585b30c493a1e22486c7088532a60458360991b227c3ab4c8b80a644a2644c36f1415321e92b838a990b1c8c19690809907462419782ce990312048634c7d809e30a263dc1e1058531e692882bc98ef05041424c758a1e2d8c8598b3898e70f24464838e98e31a9476e4c6d8c7608c262dc1cd03a208ea203c219230a316a200c4010a2e101a58cc329065e2c62635c28f1d9d31a63bc8c2098cf0a3c7654c638c2e3c2a62ec28f1d11316e10c82110c0a3cda62cc1e10489315e1e3900698ab0504154828298a305041814c4f9d263b9c3558eda989b332c81f8e04989307d410a4c4781b610d227bc32f09ed310e51e836f145131067498ee10d523b9a61fc5e9187701347e94c3789ca151a618c5e30bca1352616c44f234d30a62f381ee984b1f248c34c218e4a1d2a60dc4870d2243225f7c39717dd305e111825c982b029c1314c1381f200a2608c5430885303e0f58244981b0cb486a4c0ba1321d2a604c44f16553016230836f218a15e2601c5710e623de41824c019f2214448544bff8b4e480a5fdc1cd05752fe67f68f2c870314441c041e983d20b0a5facf1f202a16a42db866f0e992fce324905e955b0c9418f8aac8ffb144c23e87fc9027455c4094bef87c6036c0c890fb08692fb613782c097cf37fc2c38eac97cb14648a3460f864e0d44319880f0a4e32a2190c3210c1e2e125f0cf8b113e43940ca4bd98eee3fa25e7c61b0c3e3eea5e3cc4f18f61aa46424bc18b6a07442dd91e4977f02fc062802897770e748974bb98bbe3f4a5dace8705d63b424d3c46b08ce11444d347f789521544425407f8fee0ed203ec07d000201fa5d9c2c305761b941434bab81e63d5a5d4c33d245d2e9e7fd84e91e492e9624090d297471c8c33b91089743144c23e858a973f139c2c54b9d81de1a6c22346b78cee114435b4b9b89321a4a5cbc4850b16139c27584430a86069a5cac55123b12e462a78a64971f3db48bf4b8d8efe43d25c5c5091fe910fe297843e9713142c85e48978a0a225a5a5c2df169507ee0e781fa970f152c8564b3182da49e21c1c511070524a62f48b3083b7028449441c5838a076a430c03910c12ce62878b388efb06d43be4b858e460c843aa4b838e56402a5c0c2791f692dfe2238445074247ea3cdc4ab0f352dee2a3843f815210fa1d1c06907820e8a5bcc1810ae61cac2b085468b371c8c45f43498b360d241a58df486730ce440c449d826e04bc077849c96ef0cc41ad4b6f86ce0dac8484b6b8a1e155c7bf4b6986d60da424280ef08852d9e1b383690a26125c90e4b659e0a3aac3528f0696bb15143a54b5b8c2e23fa5acc54d24412d5600c8023019603440b1c49302c52d4e395874a969b0cb489b416386ce0dac0b149918a9a113c1f18991233d2d2e0f082189693078415e4b398aae1342598c4cd072118f62ff863d0b852cbe16f835a95b32b1483f4ab58ada15cc0dd493b866233ea3c7c04d0bca3f8229cc0812305077e34586850b85000e00181df13c114ae5988b2f15ee2ad227bc3291335077e0ef878e8597095410b41df868e15b42b981bd059613dc00185390a6e15c42958bed0f0e24ec3a6866103be012c15380d101420c1a0efc4f70ada15c41a38573037a2fb43c385370a5624ec3a686610cba139400181df0d9a432c79f913d0d7e1b241448bcf178a2f845ee8be717b20eac218493b83be03fc2b68571068e15cc0de8bed0f0e1a7c16585390a6e0aac49d8303060e2f1c127824d179e2f9c5ca8a5b8bf6016c93441df868e15b42b88573037a2fb43c3869f09ee000c14485370a56033c1f986610e9a2f9415a82b7178a2ebc2e981df1f3619524c2c1c71ef924ee29c85370606091c1834899802e0342165c3470ae615c41a282ca900f1afc3c342cb900e0d1c1658bd489ef13dc3c7c80705e513de44c80030a7214dc2b984f706060aa44038b77175e2f540c58ad889ef24ec44c8347051213cc27a85710ada13dc27282cb17aa2e0c5fc9281006e03fc6218c710f1e1e3249dc899068e000c29c8537054e0acc1818a5a913326141a3856d0ae62d2444c82a7068e14e429b85710ae60d14126830691330d1c4c282890ae215cc44c8b6f16f20d1449d824d04b20b8c3e88b7f171a3eac318821e91332ce42b6857311322d260de8b94913300dc14485710ae61e343e8834513163eac126825904a60b8c2bf8bcb181230dc44c821d16b12ce62b88573178a2e5c1a2824d04b2094c1718bf318062fbc2bf87e90fc2226410e8b5294b713cc27a84f709ca0b2c5c18bb9031615c42b98a5b148a40f452f4985930a201e1a38806966f01ec589c7a50fb12b661918a44930b2fb406a898502660bcc14485370a562b6436686c70d9e2f943a68be717c20ad443a8bc51f36473256cc347037d26165bb8003179e040c4b549838a7214dc7a7497f92fe261457b8982927300dc049859703b92266090928083f7)) (q (ReplayFast.packedGroup 6 0x287450984630c2e0eec50f849d142e12141a68b5e893b143430b846307c60e5c33b8cf30f3a442441a86490e3a219483043bb8ab63dcc5098a21143a185c23187250eee3ff42c6858f09d22864242876b218a285c33886ef07c60e5c3a286490f39076e94980991436142c91792930132286c2858a150aaa15ec42d882710b2210442b8f8b02ea15ac5cd8a19095241444f9910502d642940c88847063a03546409067142628742308b9506de30148ff83970c2e052c1dd86ef05ae285c03b82c30d3612740ed826099032864046812f190202c450b89910c9248744f0510581324a4c50d850b255228525cdd2930132286c2858a150aaa15ec42e889310b6219442c882d0f7a215c7c581750abe4aac5cd8a1308c205ac8528191063a03548338a1d0c2e1c443778f450c921ad43388f5313c12e6e2af855502ea02342888b9b143a119c0b5819101aa04bc64080b1220a285a5cdc08d0eea2e6c311849917061b5c17092ad84ae085a955c50b255315542bd88571f16448c50152a782960632949c099136d43ae0c880d50d2543762b0848d011a3e3c1bd86f907b218748759184a143118c679867707c60e5c41a91090a3e1e42824cf9109aa14447d74a698e4a1dd45344b2b88aa2caa6b5cfd32092242e2f28fd291030b6c9494849809e058204cc2db0131167e08d823a813302642cf888112164a4c1918a2102ea14342b58a4302d63ccc79e87cf0a3e230c4248757072a0e5c3388a35090a4282485c8810132167c1d2890b0d3e185c3c3929f1c6e1a7c70b8205041e082c6f58ccb1bc2016401883111fb61e3431287d10be2243e4c581f292170b6c440809902ea167c28680ff064649e451f890b121e29040b58f33231247546128f3d06221f3c16988650e3e27f44f588c303e21c6433181e10eae184c93590dd100a08540918d6aa54b198c90e52a38ba607628adc31113f93cde7b68f370e89220616d859f11024a4c04c488181322204510830d132a283a440d15b147e0b6c39280990b3e1dd41d28e1705c222041868a0d1706321c7128a2d06de28e28add279013124a6028892881330b6c8ad80990b3e270c4e28ff910ca30925fac14117e9205640a8f7b24c54a863bb8fbca2b702642cf82db2542456c4ca89c0a2b7270c4da915b22454a864c989c2a52f11b413a409985b60262825c4e7088529a62498a69209533664518cd91159026651080991381265e81e8a0c81332bdc04c89c48ed320343f140998eea385c39282e11102381434f859f074a03fc84380990c260c8c70e87690dae1b4432b865d132e0e3c71283af1996080c0918deb24d635b204cc2890eea385c34f8e37041e082c6658de1006202643c652939e66456e8ad8ff8a51f13448598f90a2b3420438c851922b132261868a0e973b3224503447b88f62e7293fd29f1c2d22860a588a0a3b3088c12d4cd9913e3dec8ec4bd995ee29c2513ccd910f128862ad877f0936163a2cfc59f0ab63dcc5ec8995145226e416d832702ea3cac3e788c30eae19c48c4816b0e56156c16981f113c63fdc1118a270cee097c0778a2097b3156c7b9927e944b1c0c5b14995867e26267fe84e917b1167e2cf898913fa0c444e0498985b6167c5128989138205d448689110e562654520832302d63cac8c48c830f9e0b4c13789eb118607c41118757060e19c40c1825f01ce09cc5df81eb0475265619f8323252627aa4c4c59f141a0c344e0459f932a4a3c2cf92951311167e19f82e10b3d26569478995144943763ab87190ce24372949c28901fe02340f08cbd1ba601f40188b130f19265694988571f16265494b529f869e381294ec71925371aa43ab52979e662bdc4e24995867e265416b8348932b4a4c19f88571f161cac285832310022654795528f944a4a3c94b9299861a0c2c4d9529793e20c444da529585ba142c191913705222002947d28f2527142c43c8f290af626fc2a687031f1e26ea947c8571f16448c42b8f8b1e6626d2946c39917394a2e70e834b1c094a1e0e981d105fd4a0692b8fd2a0671c0c819527f940a0c344dc4a25944a26e493cc87924e3215c7c58f32a4d31dd4392904a876f0e5c22683b6a4a317942f18f7ea45f2e4450f52238092056a41dc83b0f9e0642910c225206948760f09238a4072efc11d511587c644528ffc99314393c868a288bc80df01bc79051fb80c600a28f6c493026d47ae30b89b8a3cb19c45cf47bf816a0dbc3df51d9a3d61d52642c50b1909475e20a913ca3ab0c8c0b58632a1c712441a64fa7859e09bc8c3489ba1c600a20e5c6f7113618620bcc17900b617dc0e58fa703e5473637e86eca30f0cfc8af4b4d82f62d328bfc1e11361459e2ec81dca2af3c8c1f85149a31a03325cfc55908ee2e7c858514788ee162a1c2c38516d544a61078e26900305ac16788011ef61f3489451379efa228c4568f8b1ef644a6795851b0af543d628591d6a1cb148c1fe50d39e660b6c91150cb86de4322862c55106de185c86250c98a0e154425d4c039806151a307c16b0c1d431e2f2838aa18b14348b350bd8e021bec2e150ad8a0e459a854c2990e2142663f087a8a123184c8a4506b88c641aa5afcb5f143141de289847d0b11417e11e823b0c9241da601c73118060c14322c64507e140fe2298f58a00f209c1da4b5f86de2d7a409c81306a1) (ReplayFast.packedGroup 6 0x7d40b352c188be413295fc17523a9311e04f80cc8613074c0e8830886530e5c1944aa395460dbc552451d895e0a12194c56702d6452c4518833108e1474623419982d60ca428680db02f6299c0cc4fa19a32040465b40bd9f4202f28abd1570a8d4af60e781d104bd3c8623886171d5530367908c0ca57700541434ecb82d605d479e4da99b520a8c7654e4d8542393295cc2911cb11d3e32e874e9657117c59552b78ac219b47a24efb9df6399c2e88e609df717642e98efa866b0cd440c51478ab2451a8cac1812329433686685c2a56b1bbc8a75195867a3d42860c50b21822e127aed1950ee52e3624786610efe156c3a58747171a15047ae52b39ef621e28d3c0c3019200a23d7c44f234e1ebc42b4fdf83523f7c0d74231866208c2887c30d13c13ec67d8886a986330c426a8f910842144488752b18bbe0e4204bc62d012d2f561fb83ad06e92f4e5ea8bd309fd30ee2ef8c3a9be30b941758df0910b22140ee4e539c7638143528e3c9b7b394c14f82a1051a36f2729d2b1051e0a8c72952b19b4e0a446d752af820a3462955c6e10dd20b02589c033162601ea3f5c7e30fd607cc0038220a553125c950c5130b114a560be81a68313062420148f790663e2c0ba88f68f6712143d94e55a52a36c41478e54a52b0a7c1468dbea5270e6c1ed42b185623c7a948c6a90d5e3c721bcc45106f14a3609f8186a50719dc8b04b139626071249fc50b127d404e0ba850b0a9e404a934c50b218549860d98f7286770cec40c47d58a16185c2bb87d50e21497e25884ab02c148be2098240a3ff1b9414051e580ae00b4080807a9d9340d45b14c038682060439885711805305660a82308c87190c1184e599cb2394c14a8ec89cb30a2c1468e58a37f2f6c5ee8546a357142c13a51619066227c21b515586620b828a7c7250ab61ddc3a4514183be1b42873c54d08d215f23d7c5670a9a450208bc7af022d1d162af87250e89310e6218a309b8704fc0ac4b97868e026241dc0f705c110de87384368f6703b45cb81b30a5e14cc22184fb034d10ee21d8755117a23043c887cd0a42066221dc5270a3e3e140cc4197832e065426f85250a4e10ec807875883230f8c22980db0aaa02d40ba819110761f1c3e5882d0f6645826d4cdc3054236a28a1c54f112935ae2a7857a97c30c9c5f04b2b90663e2c59544d99ad6215c26c512b81160b825d3c777174d2ab61918aac972f06cc5cb443f8a8610fa609c50318252e562828b94966305f4598511b88be44aa426c1411099299e22c8a668ee3446c3b8513787d2191a892c89f1819441619390fb8cee323228bc16b1e79136606d845d220a09d428d851709b2065487d8c469077036c41d8436a23f1a6c8574b1d81b61174882857d063a215c3b98f8b106619c458e50a9a1c242a2889c46f24c5441622e857d1ad6215a875c699089142be19f9154a153215c2be506183ee085a815c72b0609342e1b5836708512c86685810d1b012afe3958abe8f1312c42578282815f08b405746678cce1e24590466788da199a0f4c2df03d1408682781309fe3450c4604f5d8bd2108a6b5c8331f16036c0cb819509be42ba679c2d913e533662858cd897f712049464bf3a1922fcc1fe41cb809a35aa0bcd295039605e242fc4ad2355202623982749003185c35a47c5895e1c1a2fac1d317f514561f38444875319b43a641cb85b6142c0b5832310be0d440e5857b04ea146c35987c51e55072e0b5885710b63e2c3fd88652246065c16987190632016c2fb9291101105e6285913705b60c8c40086dd02d615ac0bc857b1e5209d428d85151e561f2443287910e320ea42e485f5039505e616d832302d6215c42d8f8b0ff621948918f2b032e0b4c0bc8718990310ac21384cd222d304e2a584ba98130f9c23c8426973715bc81540f381e6304a5afc4f900e92c7658e845d223d2cae06d911f163b137c21c4b0987ce11d48a74a69867e1db247dc5c31ece3fc247bc3e301b6449244dc12b0db11e262368b2a8ccf116c58e465982ea429223dcf5d1e510de633b91131eb5076e577830f161105a62338c0882cf09cc44d409981324a4c0ed856102ce27cc0b48a211ee6438c50e8a13237e286430b90510dea40820b4c09902ce27cc0ed92931436142c2a7857b10b2216c420886520a2286423d8a1d02d2185c1bc447b8132059c4f992931436142c2a7857b10b221048288a1911f223f40ed8a69245d0de6854871882d323e447e90dd1425059e0ed856101324a4c0b38a190952141c0b48a1f06f23dcc509832f02d615ac8b68c250f221f3c1cb88c3142e47943ab4379813205a494981671432141c9178a1a82d3076c95092930132059c50c85530a0e12a40ed81750ad6286c2bd88571f1605a4509816b108e0e541cb847b142d05a6246816b21d5059e0ed92930132438c50d8167143e2e6c6738a0282cf0fcc381926124d2287430b87250a1a23dc47d88f911fa158450d854f0af6215c42e8f8b112611b40b3831d2246280c7a286490cb2199c5af86b482cf14342a7857b10b6209c43288590f7a215c7c584b302ea064c0ca925f02d2059c1dc83b50e220db401985d509aa0de40a5881b2506024c3c44b9b8e0615845c18f450cc21e1a5afc67120321dca24ec66d018e31621ddc017004a05620edc09903b6156c5108f73142a))) (q (q (ReplayFast.packedGroup 6 0x2b544814ff18f0e205a7dec26506a13dce13282db06a13cbe22e845b11a5396672c8f7e9e3719dc78c4ee99e363c242c38e349da70d9c00c802716722dac72cc70302b1393606d88d495a32b4447e4e098e4a4aea065c36700320dac01180ca98df122c33292c8980b06cc8714823893606cc1a6448f8aea06f2212c45f0a1a185c1cb8822819715642478423019610925f7d165207d2fae1b383692301032e33280ca9747140c6024b5d9be238225a6ce591c9a0a6472c4b2b9fe241fa56bd12d22d52b561f1817b0ace242446289190fee1f1c5a64ad1861a2362562d1971c6d1d6639186770eb1297e0ba911d22d5291629e853709fd28862998b5c9313157c7bf48af8ab21622340c55b0b1110b6216868091173ba41458ed28d0318c43404823a23641ba21ac10319210ede1cb836f07c60edc411843490db20bc1ff44e1872e13841db485f8e461d545628af4902f19dc71e466f838e17ec4364383859a0e0c4d881b3174e400c3d981b3099e205c2758f730cde429c4f0466f85b60c3456a8ad7064a19ba40bd00113c23ff47b982db20ca0c945d1866f8a1a3fe430b88a3210220cc44f8723174a2b42267c1b322610e0e16689b10706133c8fa89e10706133c40b833d1e5e13ac841866e902f0d044c4476f8f060d82267c383099e1e0c2c68ca889df185c8404383836a0e0c267d10f13bd0e0e44581b513c20e0c5c184ce870725ac44581b513c20b6c4f484ef0ede0b844ee815d07051dbe4f485530a0e1cac2ad856d1f9a1bbc380871522221dbc45789ef102e0c941a8818b04ca27b45c6833d019e353a277c9e109de43f44f78325067a31ba3b7c18110be0d0487e876f06123d7c80c488b836a27843bf87770b0e25ac4f782db061a27b4192826508760d444f389df101e03ec19e889f25c6476a337c2db1ee625ac4f789ed0a1a0c941328617258242044f3872301f62ea44ef438382a23712166c2cd138e0e0c0db896b0cde27b42ad81b70f062cac225816b1362414c1a3847f0a1e3f9c241817513ce27945f789e28cdf06dc337855b0f062cac4d889dd111611f416c920513be278c19a9249184a27ba445d2051442277c445833513dd28860b589e703222792442c26523110e0e16681b9138e278416689b11e661f24432855b070627b43bf90750a023df418686ef1f9a277a1c1c8e511d23ccc3e788c3064628843bb8587110a27bc4f488810eae278c33b90dd0706279a510c55b255222044f148859e661f3c46187c910ca0c8c3bb89ef05b64624283929c874f156c3bf83a68fcb1ddc610443b84ca0c9487d9044874f421c83a42cd859a271c2b58a211ee6156c28680990f0648042c78fbd02d627b44f389e50c2e428471b87e513dd0b36166833913de271c19787831c3a40f419889de859b3dcc1d2855b13c243a4978877f21064714839858f17d64bac28080cf25de1cac69582891f9a1d2c64386c10d96389471e8e371c0a4a7c1d783a70b9600e41a58e1719960aac15b82b50406383c6d28de11bd6062c44282cd14be10ec52252f1938e26c444089eca5df44ac93f52eb868a2ab470e50e99ee6156c3bb858f0fca38dc874861713d943a67fe908789d2421a832d10f15ad2e961cb84570cee43a2337c1b90cde4baa1c1c08d01de0e645d2813107060342595c58f116a4baa445c7830ab63d1c23b89e313ce143430b80db0cee222c59589df11464192976c77f1fcd473e2a18422a3130b6c95f42d382d64624169419788be065a5d1d10f15a9045e06d82650322137c08b4197864e065a26ec6770ea610de5d184dd1175065e33b843701b6065a7b9cf7313c545ce07d8ba89ee745cc4f08fe5239e27944d8855b1ee6033c4b580b504ca34628e7d05313d945ce8e789e294cf299c3c8852122e51eee0ba87bb20614bae3e181b8908f211c41e90ca9e6f2bfc8f847e58e4a1f942ad8ffb237a13a47bb86c51e6d01fe282836f089a0e5c03f4f438ac23d0a158c6e505614ba634186468e8b1c0c3a2415f8086057a8dac16b236a0b3a95dc023004e061c42f44d58e06157c20e84d5209245bc95d82c09fc705442a98fe2a40306dc90050738b1a41cc45a4a618abe1c9453052e781160d4c2c652e5882a315a25bc03d096d2b1e563821c8f2f011c8b746dd9c620ebc710408f874a023a149c6eb050904ee25c803d02761b7414987969dfb099495f4bed82962fb2646c0f5114d20de1938c8c8f9733e41d78efc886f1f3c46187cb106e036c33b8436a5c719c43ab4ba587de2e92580c053160121163c08844a5c342e427f4439872e116421c4815902a0d4263fc6a50d5e31fa96fc5610cda2d4a96ec1bd0131232607580e5231a232409752db83620d6a17ec2fb05f940963818b6a8ee340943b852d9883a129a96bc1b5200140fe2aa80b5207d4b5681a8f90a5a7157c2a352d19f1645aa967c55b0b154b3617f830503064052965c66d24351eee47b87ba8c7f18fc1f8513181d62ea2044c37f01120f5a831c5610cda44c27c6c41520c5364e0c0873106820c12435c98b1f563e342cc886a822f0f8c08b84349933364c6c783af195500ce0198c98a59315741bd8422a58f0d0c07d87730a82151422484fb035d4b1607a824d110519be381855f0f06289445a8b6b0e8e1d240ab85e508261ca41c790110cdd4b0e10c821703ce) (ReplayFast.packedGroup 6 0x2d5c0338c19052a30bc2e681d90fb21eac0e784ad095612c424f804717e60f24485878f005230ac1f98b7d0122044405d449f99022d5c60c8c2f069e07542558c27093e08ec23f449f97d6301c0e78ba30082049c5b78bb119060e941d58c2b0836127c61e4c8398320a542e681d90fb2207c5f58c07039e12bc2568431096e30d461c860b22f9320616b81d500ee086263ac53f0a7a0c1425784b1050e308c1628c1c986f0e941d783b3184e475c6154c2d80ae041c03d4bf3808e12ac89c870f18712fbe12b8c34893f14ec2768587093e3a1c2534beb852a2f541638c1d095e12c414382e30fae202c60c834f0629010e25584b10086056a5eacbd5095617642e98c2718661e3c93e8b7c97ab0774015803b16de2ec25d1c041095a12c404e91fa96df12ac258815a96d312c49114b6789c630da5add2d110ad2d3695c8b4c95af17743834a699b520a5c14a82991b5d26a63cc865292cb0e948b742218c62025410e8fc10441258e0a0815a92c306048bc495f8b8e17cc43a90df0c3125763988a689043142c8ac477d807e20822a8c3350ef904ee2ea813a80ff154403f495b8e5e4ba24a6c5d117a9251e2a68ba292870d54973403380ee00ca49ac11f1f1912de2ea84b692632da400e443f8a7610fa322c0ad0c8924be5b7801c924f15445f9491f8abe3202482c16b190523b6284929691ab156c7fb48d38aae31d2468c55f1dc110e63a9900f0871233e2a78ad6918f0d3c35882689187207c43f8652903b172c1fd88610d5e207432a48218bb220840e24847809a1e3c21091a522dd06a62b9854709e206a240bc44f13511f3e4768979147e11ac516477193760c3c503475b9f0e1d6c35286a91c611d6e6ff86a11bf916e67ff84fd1f51123e34d92c6859b0d0c34d80fb0ee24b1c3ad8f5c829f13e485b40b38aa602cc0a7818c8197141c2548567072e211a00ec2cd091e0074065872b126216e43c088170f9e250a40bc0cb1262007424782cd0b720cd440b8af7128d205e3c0872b0f9f198c51091ca8b73256c8338af712b90b3600e80cb1262063c166448f803a032c498818f091e0b3616685b38ab61cac7fb44d98ab606e42c7448f819624c400e848f09b22bdc285893524e235aa26cc92f062225349528942891f032c833801d8196136419a87cf091e24c44828099003a256c4938beb119d007606584d9066a1f3c498818f091e026400e802301fa24142d980db067e0c8c6b345b39262234493c88c689b31f3c2478931031e24142dc80230b66007434e88c3068e1e1c04c80fd09b235b440b8e4c89b325844b288d31e5e1362461c8c312ca1f3c6e48960918716e42d9869d0f9e123c48288c31fe22572461c90512621f3c46188d5122b19dc8cd48d5920a24c406587cf0b7216cc34e88c312c6116c46a80d516b5235619882610446251a461cbef125d1f3e24780cb0b7216cc48f817312be1a743e78915120a23f43c1881712311f3e498890506463cac16d8f8b0f9e203c4618915068e026490f8fbd11a9257e2478995019523fe2748f76891f24c40658e5911fe123c4af832305b605ac48f81731e561f243ff82cf04de461c1c1495f925e05ac1918f3305b61f243ff8fa7128523fe48a89051262032c616848f1cb216e42d9869d11fe19dc48c48ff831e23fc4b18e930b0e38245b3895e9d27063c5b38e932316257a47fc327220a487c45188c10f9a3be447f8f33125d23fe395818f0ab6247c0b981930e92136c37787110c2e23fa77cc18f0f0e161c70488ff96ce23fa72ccc2d11f92d9e5b381b89c130e9422b86171d263c1a247cc2d1262063c2474dc995ee24c2616cc2d0b7216cc06583350d3a245448c80cb120a19dc4988331065e3be2616c7831222032c19a893115ee24625f7caf712692fae06d845d16b705ac8094b4796720adc5b54835906a22f45d24ad59efe0ae426840cb819623d2498c8e1019624c447a4ad1867a3f7a498c181067a3d44474492b90ae15e248fc56d06d612b42ad8fc4832b05d40ca44d9864e136248ec1c317512426291883e9207031c96548c589d61e123d7c337236112d6196819482c706dc2c640cb95a224140658163096a24c422d87af10ae46aa3d7cf8b113e137449a833b2246247225ac90515a2058c285854f096a116c2bc8857113e137419c89188efb15c456a44dd8e4643da25ac0cb12290d9e28591911ad5058e48880cb122a058c769890882c723640bb80cb15a20b8c48285b90b661e0c25a869d02c60d9c7a3890286cf3a4c48c8b5b1e35058e17184b5003212cc013815b06ce0f8c2288163123112d62ad856d0efa38221b3c3670aa2154c49587831e8e3a4c48f8dc9096a3c0a0b1c5670e461372065c0cb12222b4448288d9118a1e040b1850b12060ce448c8723185a21641f1817705c6159c3d787f717d22d1c48481b10abe238495d8ce70e4a2462462c8d915a223142a78339112a2352462c8d90a9e142c568890508ba15e442b8f8b118a246419d912311c12b5619d8e08918b450c46c47858abe0d9c00c80271cb21342065cad1242e2b545688785120a159c5f580cb11b2238448188ff118a05dc2aa877d036a0f8c48c858d0e462424254836f17dd2b56568856d05c624140c79001036e032c7698ad50ab64aea56ac71d0e4a2b52800cad10f0a16346548ad095ab)) (q (ReplayFast.packedGroup 6 0x18ec8344067a1324a12021c60b042500ee01d8bf10086019c1568c1d0566307c08f803b17e2010c03382b3183e0ae41528c3880cf02440218c1900762fc4033807d00762fc4021853d0a5a0ad43a6407d81222ec403e804300762fc429f853d095608e43c78c27055e0a9c15a8209041630741838c3916ae30bc11f813b09720ebc8878b0e855f127c60c8c1f069e01f4255878f184e02445d88c3909722862048cbb100762fc403e804309560d1c04882af18720b1461384b9076208e44f443b180762fc40218091055e0b1e29e852d0e990b1601d8bf100860abc61c807d0512306425784ab0962322c3c783f3082a30cc61585cf0d62195443e880b062a0b8c14342a58e1e30ba048c091058e307460f82c518450246255808a80fb010c01d8bf103ce2dbc5be804300762fc45d8818b22fd019e60f834f03c22782021c4b1095e14f429f8043095e12c41428c1d00762fc4255806705160a4403e8c1e80cf12bc2588285183a019c5be803b17e2407429e84ab0a5a024460f92550e99024660c834f012200ec5f882a5023f080408f42c797aa2f22152cb57183200ec5f8901d186614f42968c2f0d5e166411f8aeb15f22114564423f895613b427183db07ba10546454091807602445f8411f858e301a033c4af09620a1460e803b17e2019c5ab809183fe082460382c7183d019e25784b1050a30740338c07012200ec5f880bb1762062c4d940bb895612c4424409180762fc414581fd183d019e0168c19021a02c425784b1050a30741638067183d01f692a8c3880cf01dc01d8bf1095613b4271806700fa322c3dc9005245e0f7203ecc2f0bee016461383af00f6243c3cf40678076082c5f8404385060c1a01dc03b00862ec201dc091183e01f40338b99007602ec61784310fa2262c9428203180d019e01d80bb185e173403e83b10122307c0ea84ed09c6167c0338bc9183210c43ed8855047601045d19101039e0e944758c0716e617c42ed8c350d3e167481d406780fa019c61c803b0956011c89c83a5017630bc2e68c1908621f6c11f8855180e2dcc5f7406780fa047c033812117910776023890a80cf047c01d80bb185e173415281dd0fb2207c03e8067184e12dc1d58c2b025a2f22033c07d076214fc29d84ad0962011c11f8c07039e019c5df90b4823f00ec05d8c2f0b9a0a940ee811f184e18ac603823f817630bc2fb807d008e1f6c42a87d113160ec40ea84ab1832221c5cc823f07220e941e485db0d6630aa11fc5ad0bca2e8c11f462b80fa02441018c1e8bb717342fb8618823f0ec401d80bb185e173415281dd0fb2207c3e8898b00fa024460f81d5096e0e941018c070bee221c5cc9101008208ea021c04300f902ee03e8091041e307a03ecc1916ae00c421887d30fde02ec615811300fa30d4355826a80fb2d5c05d8c2b006210c43ed88550fb21e9403e8c2f0b9a1acc1d98619185a17dc5cc8257180d01f65ab80bb1856044c01884310fb21e9425585ff00fa176c0e78017180e016403d83a5075a4ac4613407d96ae02ec6158113006210c43e987ef0fb2207c03e83b103aa12ac27684e3186608fc4a686b1184e09b42ef804d068e0e4487780c703862f2205dcb57006210c43ec87a501762e6402b810700f102ee5ab811f0c5630bc05d86c5074a01f421e87ab094902ee5ab811f0c5602ec617411f96ae00c421887d90f4a024460f8c2d1732047c5be810d00f601646038807040a30ba08fcb57006210c43ec87a5185a2e6403e811f15ae30bc2f88beb0d8a40ea5f5cc2f16ae02ee01884310fa2262c0488c1f017630d256bc03108621f643d28c2d17321f6c42a87d1131617345b98c3504ae2614603480798322df412b8c350d5249ca315c3b103aa1664315823e8f5704945e4407d80fa2d5a2f8c3f3082a1df4613459d8b0e30f203ecc190b3a01f205dc21d100d01f601884310fb21e943d587d1131614ec255852d09c630ac2c4811300fa30bc56b83a5075a309c2ef92b1071601341f9842716fa1b247b680bb0be2181400381f3180d2b5e0488c1f022600c421887d90f4a01ec02c8807840a301a03ec113076601f22cec59d187918ae25583a5075e309c20990c6886334c43c685d70b9a0a2461c8431185d16762c38bc88b3312ac61b449f8e7a30f2218c4af09562b5a1d8cc190956024460f808b13c20d2c6118c3d0a7a14b42188c350eca0ec43a68383100d0ec661e84ab0122307c24f8c2f011627841a58c23086230d43b285cd0b3a07643ed88550f321bbc61a84ab183e022c61e873d070630cc3c386af0c9a195436385990c5630ac30c83b108c248d456e4431893e30bc2e6859d03b21f6c3cc8c3d0d5210c45f58c3d0a7a14b43a689ed074a12ac33086cd218e30ac1d58c2697d71cf443a8c328b3b12c4144828d0542307480a8c38893f30f40488c1f095e12ac24f8c07041e022c5ab89e100620d2c611859d186a08743ef87d30f1a34c417882890b8a1c1c61c459d8d861d941c18786893f02441028c1e81232fac6038c19069e024424f87d30fde167413345db895e12b42ed917a97ab0d5c61e459d98322f542ce8b9897ab041c1038b568b3b094c63a449f852a2f52048cc19069e0a5461785cd03b21f4c3f780910b3a30ca048c49f01222f2224fc4ab007e00dc613878f16f902465f58c071902) (q (ReplayFast.packedGroup 6 0x2b43c0865700260d8409b808b03fa1b045718b570b86086e27384e90c21004e3c080ad227e09b42f5829b03de004c02286570b261d0c39d80151f86008c0d882b30436061a2c9c53507e2121c36b843f02610ace1a38b671e6e11fa14dc26d0f020d1c16f870317e109b63c080ad227e1d1c136805322de401424c808d246e0b7c956813084db1e043a3865d039a02b41a3829b18fa0acc1b0826d1596110623f8ae303bd0c4e395830684db1e043a3829b18fa0acc1b091b10cba07341a3826d03ee423c805847e85371e0484d87c284db0da41b5801d090e47820b1c36b15bd032e1d7829a815b1e040658163039a3f6c1a3847f0abe2b8c47480ad0c3642243a5416384160d82065c26d0046058c06587811fb6022c16f8205041e2b8c09b8353054e0ad60ef825c84db008c0b18781068e1a7c07f836108fe23a42af8ae3056a0484103864304da390c7258d7908823902136c34704da39f46c28e73052a0c4a136c69f04da1fc43f68f991f5622644128593012e21ac73d86bd1cf120964128d3c9133343c412c29524f9190e7418e991b1239dc220c26d10d61fb20b1c781068e058c1b08b55024e11fc2af8ae3056b3f6c30d8211039e422489941638196058c35e86570cc208c43c08fdb0116186c57188990b8508c61b4836b088200720b1c0cb0f021d1c04582df01ee157c5718b530e960a042a08e55099a108c7dc40cb8f021b2c243801d02c60d84105878106c2022c3a38fdb0abe1c0c065874a82c71b2c3c08747090e00747ed834708fe157c381874b015a032e1538ba0815b07345d040238f020d1c06580ad02c6008c5a9855f08fd008e0b180cb068e008c23f4163a03e0b7c3c08825203e008c89540ad815a190c065865702c60ad40e88781036e0d7449d82310026007c4c0802302b6093c1238a5d17662b2c365820d204126063c091a10c870b7c321494184ee2502321c16303a21e04895802306622604412416386d20dac00e84872215008e2af80cb0f022b4c54e802306a6093412780ad17d604ba011c16315a61e0406581d106be190c63680231301190e571855f03a21d1c3a586ff0e52190c5f78023182a1b4430285c2953b028467d86430e95058e3c080cb0672058c15a900b0a8a408c54e4aa996322aa41958ac0953b283454e903d15b92b4e3c080cb03a23e5c0b182b506ba0d84126824f048e2b7c52e874f2016423c30d8acb97f21b5a52ecacb15a60c3c52e42b5856a157c3c080cb0f871f0c6544bf386de3baa5eac08b23410ad63c08c190e9602b43a480cb03a20d1c15a8331234211fc4748703130319743c0912b15c642240ef861b17a90ad63c08c190e9602b4065874903a20d1c636801300462604365812d17e607dc10a8217056a30a24c0c0cb0f021d2c63680ad004607441a3898117e53066065854520461c944f78c0795ee271a5f5c20f0da124f657b89ae815b1e041af83610196198432b893b0462029c05681330932022c16f855f127a1cec5f54bf9825a085a5f9d08915c611fa5f8c47f06c12f560fb8bd497d7004c05582c516ce4a3a065c22301952c1658290bc81971e043318a212046032c3c081d106722fac18e835f17e6198c3a3912b15c61bfc5f8820b10bd2fc63c086630e8e1bfc5718bf097e71e0433187470e9e1bec15a8bf1a3fa04ac5f786d497d7032c5f5808a97df07440ef4beb81960b5c3c086630e8e1bbc0e8816315c61c0c37f883b0e371c6c309885f83be1b4238dc85f0a16208438d8a1090bf217c50640cb8f02198c0e8835d06c206dc0d8824f044e1b54368812b092612642438fdb003a032c571861b0b85217e90289d68e371c444518cd91f16448c4ed40cb83a21e04331835d049e1b448fe831d003a1e047ed86130672198c3a386ef03c2186c84788450a92032c0b589d713b6217c4e540cba3d22fac38d89fb13ee27e406589f48e372fe438d4beb941601fc16c8fe31369010e2ff8042960b1b542ff86d895cb04ac44d85ff0da92b8e2af87270df21d2256fc369160a007249ec2c5003e004c2af923f213614448b742a783a60a9c49e407f95c22b8c03f8ade954b2a9457241df8d2200740ef4bd58dae04941314bc98cc648e22fac017004a056c2fa4899804222625d8c5671e7522c624388b09743186c8474b7d97422df46da4ba196fa31725ccc55f1f052df614b828b1b652dce09882510da92dbe00f801501a12d7625592d2960b121c2214b0381ea0f7a200c46306de1002552caa5160a41ec5814b578abe401479b8f7e961f051c0c34af981ee0862575c113020e2c8256bc69d0eb52b261628dc3240d258634b870b215d23fe47f8ffa929b007c92948eb8a8a14cc8e948c385fe483c18243a98ac20ea2443c50b229521f65ae8df105ce37ba424c72b02cd201e13c86ec8be3174446185f08f571a8c3558dfe8e5f05744b182bc8c570d044b043d38d420f4a2f8c5d100720dd22cfc59f0216044c64f459f996e04246b2459d9bf633040868d208b33270423389c28a3b1584213429b805a0a6a25bc55d173512b62ad8ba0893f1cb43978cf7215510c60e781d104b90ec600890fe82a3054450c42c58026436215cc5df0bba3dfa157c13d14890a9e1dd8e54854b4aa40dc423f8962147209dc47707ce43cc84f411f8792433a048c54b21e901f60e884af095a) (ReplayFast.packedGroup 6 0x74c8474b9b889a43425ccc36908852dce17f921906092dbe186899a888311dc1f3833d01f6110422144d39ece4332057c4d3015e40d25b3c44300392d6e0e781d104b52d5627581a6925724ac2c543b78a0a11341db4b53803a413a33ec5330a8a19f2569cad305792c66331921a962f11845954b1583be0dac8dc801c95cb0c344b74ae1861a281a56fc31115c12b7681e8b1695b719b45184ad5861a284209dc55902752b4e82e82ba95a311dc8584acb83c24722564c559048610a421384890f71145607d85149583060419e8f4e954b073c0e68210954715a48b6816b1f092a760c08ad094bb1c0437d8a3d92ee27523dfc5050f7d28ee25c840494731bec5c04a33a03227a2511c559144311dc84f4a0b9e624872141cf39050527ee1a1848f01f613f40d6498193023ea24f4c7250ee527567bb865b203126361a1826293030d0427e90da8833103420c854692ef1a6c00e8cf692770c34188898c925714cc0d3491d861a0c444f84907892222ba45bc30d1419226618689ca8b67197c30f86d8865b1ebc19681ab113216cc4f448b18b660e0a44dc30d16290ad60fb82b489ab0b6c26a4643867e1ddc7a48f2d1f9914ae8c3921d04f23cc2167c0c10a5506ae0d58a3a854b0a948de41ab865a1ebc16789d5061a06ac50542cf85b6156c0ba8f2b064605ac18891d511020c343e387c913f609945118a0b07061ef43ff89771206088c90e82cf25520784515823b04de1cf42aa80b1254e0b02196c7af018228e443c864310ae282c7c58f33065922661868a0a811312340c08fdf015e13ac27d8089217121ae8ca89e08f5f030450c45b99b2616e4128891c8ef746541c141638e4615a40b1475987da191a2c8cc7b0e7a487226ec16b22da0cbc52f87c9051e0a5c7eb43f589ba3d12176cf65047906a63578e26818306a4060878317a90b2e23e8590835306a40608783036a32a20d4ca0b06721d6451e40c1937e06a417681a90026425406041a9818228ec0d58a39035228ac23380c105c60b2c2aa90a913a90bb604587c281c7078429c9202819f14bc2a087488183282c06780c1137d033e0d48a2b14722264067801312ee21ac87340cf913228e48f480cf01c60aae3c087ae819f22640d48a2b147215342b2877b00260cec4bb81bb016a439c6958be910ae033c908866306c20aac61f8e3b1c1e38941fa82ec90d7215c7c5889f1ba20cec4354899947247a40d48a2b1476468c42b889f067241fc51e47c3866e40ba0d4c1a90f861e0c96f8382907715042a191ca8f871f0c50541a987e606a451c467f8cfe20d23e1c7c3070620ea435d12314a110e633b843890771f0c1f981a915b51f0e32b8a3d01161d641f981a914721f0c412c33706b51f0e0da8759a07a27520d4c1a9137d0ace28582b28e874644404473b8a9e356a32ecb73048106a632e86430351197632e81a88e1b04346fa465d8672450c51e46578ac219b46344643861a2862071c54f0af6215c7c5889f2246241a060c30f13f502be06083eb030a038c057460f8192303a2c9c66d256e457c11184dd9f0608f226ac83f064a0b3c38e88b6888313ec86d4437882a09121a9c1b1165d06a651581a90aea26fc5058a190a9e47a42bd885b10ca3df437792b713d10cb64ea81aba32a27a20d4ca0b065a0b2c51583330e5606042b0857523d22afc1a389bf1476153c0d4919508fd06a60d581a901aa0f9c519867708b64584495432d85960be657b89d4859728f419a8a0a8567202464d8fbc82f30c8c0b5817916b621e2153c2db0c1d0a6e7d78ad484db451441a41ef836e492a0d2c32d0eb1058e26e83e3086d05462ac8b9a81bf2ce420a88b4815b14bc88b407f890e3f82021c151136d008e230926280331b8438640138032004c01186630f021d1c51091ef0e562d4c5cc83068033004c01191ef039a1e04331824100322b943a385eb023a058c84788450abe152444d820b02561b5430981b1036e1bbc06383470d3e03fc0f08623040247fc0ae8643004e0ce48f1869113ee2a9403f8711215a228c55191251401009e14582971b7d0066009802323de1e0433187470bd607341b0808b04162b8c42f40138f0202b400980190096010c16f83610256049c0134043985247c43a340278db21b5c80e82df059646c200cc781015a009c0458ae305be03dc009913f1f7239545b78282802702b43c0801300321f0c571802718aa0b7c07b82a7058a3b5437f84c70f0a037c39d908f00861b4409e860b204e085206fc7810026006405687c315c6009c62a80f718be3b5426387850dfe0b7c16282a70abe12ac89f874b0cae22c484483f11592151c0088015010e08540eb8171036206941af40438e76423c36886090c0e2912013c0df06c1006600c802300261e04056913f0f862b8c021802703de037e1ae82130432095406f41ef86a620ec72a82830502051c81540278f02004c056913f00321f0c02182a715c6157c32b865d06c20d7c41d8e5521da0a0c14082f9003e0054013872b251e22c41f88b6680872b8c5c184d48033004c05687810da21b64243801d0f86157c5a987470abe2b8c37f87030e960a9c140908f1caa20ec0214013815a1e041a381cd04da17ac00986d1088202b43c0801304da1b442f5829b03de01141af8259025d004e13685eb053607bc0228019039a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133e169843b06222722136c2d308760d1c0dc8fe5139e0d1c169843b03723f9439584410d3e03940d585070622185c4e483830752133c377826c899f0394169843b075219b4380813b13a51106220830d05a610ec4e5444185a610ec45889d88877136c2ad843b24c2133c483443b8ef6110426d80e5065a0b6c186890715ca23cc4778265087628241a88f55140d110622089f88b0b115c0cb44db89b61ecc2c2863705b60c347fc8a0910ca20d231bc4411911161626784db8ef62b9426d8382832f185c0cb44db8ef61104072832d0a0e322430b830d09b6281c16d8265061a23bc47980e506a20cb226dc55b0cda0b6c49788f104ca1614960831d141203ec23b8a2101924852220c441061a414c4588a0488830c34801844120a61dfc072832d0a0e22c44b78a07173a02d423284db0906282485f86ef11a5136e77f913d1ab911060728b8c85a70c341698441062223844e589c911ba190a220c9db05a70c3416981b3174e284426782d388820b4c18689cb0e4a1ddc2ad8f2511ea1c2c38483830e9623c4798444185a62b521b2c72f18f50b4e1a382d3132a1dec0dc42d3870646544ed4061a3360b4c2fd8c2510ca141c38a8aa30de60d94030866f0fc607ca1a8c0b5064a154c28388130b0a0d44378880f1022227c3de882d107e1d5c2938523100a28ec818429b864e487c1bc88c109be1f340c941978cee1ae44468833113e2e9208cd1151671045e847830881cb065c31b8913022e28940aa81570aae143c769844101ca0e0c08c829b092e0b6c1868ae1139623c40ba8327209e0234098919b257e438428b80b10d561a944158be48537055c3818f7f1e7e45bc2d490330e3a1d1418689071396143430b83272101039622081970c6e244c08b8a2502ae1c0c769850f0aae04643d9926103663cfc2d680e5063a0c345038a092376281208cc3830882065c31b89130aae143c08b87031efe0db4512814b0536136c8198649061a2b84572826508d644643d8888f02321aec35b80770c261ff450444db86da052c38e8ae115ca11ac88c88bb107d0a6e08b8441144a055c2ab850f0e063dfc14d916f1839110608b8a25070619b42208491018e247a220c5570a1e045c3818f7f068e11040dc834d0826112c4898637032e3e3c1b690330e3a22640ba83271e7a1d5426d84df117a209c18690291409110608b87031f1e065c31b8913144a05540ab8ed3180a11041c187030cda40cc393874585ae493c5a44441861a241c22088f10a1a185c1328585258203d418e8a0908ee48520cbc2db022e28940ab87030aae3d142878f7f162a45bc0cb85e50c6e244c1b681551da6192439583250706196c3a288230aaa2fbc480817523364afc87085170d5620ac872490191ba274c827822320ae3d342a18699235e0c1a411c901146a27423a2c325068e06e425687450aaa2fbc4ba8efd13a51d164e88efd12e518de08b83470c6e1d1456a8117144a208c1a386370e8a28c42aa89db02960e0c440c1751e661f1c3de90591595208e1a381170c6e1d144ed89130e063e3c4408a288c6f045c6018ad5032f208c08b85570a1e1c0c7bf8a2502ae12ac2b681810e563d140cb863722de2b041c0491385b60d1c4118117144a052c56f89d902ae1c0c3a28a43061a283c58a85570a1e3dfc7a2916f145e25ec0aa8ed30706244c51ad19b05a619c40f8904f17d125ee4ec81b912f612b43dd8a34962b045c38192b707051d163a28b9a95bf208c4fcc30d0ef6283a0cbc18117e1045e48e82db162a0c4456f8c27032e27dc08b89c9068e155c152877714020e0c111919b05a619c433b81f104be03bc4fc411793920d1c0dc896d095a045c4fc4c278622208c4ff4b7fa38e0c1258ac82315be0c444e489ff110227d20cbc197062225b41c18903123911067fc88a310ca227c41a8b8512ea11044b74907861a28120cbc0ff0a1e0d1c56f81b9120e451c4118311139227fc4fc819714012b7e3bd891c90470b6c41148d3a4220e0a411c3471162143c2ab877f162a208c7f3901111a62b7c49d48d38a1e155c3bf8fe72022234c56fc7031efe495c79f48d3868e22c428785570efe2c544118fe72022234c1a382e11a9a02d41868ade91a7143c2ab918d019a0b1446947bb88a61eea4afc6a112bd0b4e19782d2846308c45bf48ff8b4a47ca1afc78106bd0f4e2e383d291ef114c47b45ab86d216aa403c77711fd1d9e01887668e671ccc4034a778b9a49ba346c0c114ed1a1e02692e4887f14d421f46838d0e1a0c346801d0b85308e55292c2880f2a942034167a50e059a08bc451022d307e0e892c4886b36347d08107086930762ab850f048a08f405091489833184c2868710982b3c8c8a44c0f82d63f647994c038e06453a5fcc70919e9127e1a1849e935326a43ed47458eee22d4381874508262daa5f8c72b095615b43819033081e2daa464c0eb16b623225f7c45107c6487c8b483fc920f3ff43bb890703712e6e3818b6b144a055c2ad87770e8a0a948b74b158efe41ca530c3e3173516ae2d585bd162923167dd87728edb1dd4530449f893e1db2315c70318f50c267989032815f0d040c0873106122a744628a9d02da05bc275855f015e48fc80a862a815f157c0c082cd09561c0c0578c0297d7423c46a41519ede09cc0a84be98446097a5d0cb490752) (ReplayFast.packedGroup 6 0x195632a892c9043423c3768f308cab00d44ac436b82da4a521b4c36906d62d9a328c66913a9165632885950ca902263148088902f13f45af4813824e3a72408c37b1f111cfe05082330e7d20162fb800703e51ff6392920a894f0e9425347b38d4a19e2032c06511711ec67e492848f5b14cc8e747958a62440a3bdc04313e51da601a89c28e8b150428e472f966600d45484721882225121e9cfa307a502f604a80bc8e3f169438346f38ae64b8236fd0b9035d1aee1d78c2c8d73012c02984288d6f03f47ea806b01f919e67e4821c89430e94250466f874a0e3a330c10324d5192e01885970ecd190e1e38fae8bb717342fb85db10de21c44c587d303e600046984637902e269230cc5f70c3221543f5462f8d422db21fcc00700f502e60498105017102f601c80bd06e902e61d583f90b9602e205bc093020202da30ac841219517ce2f9831f064a29c22f9ca6b065629f2165c5130595172660d80ef0d22222429784e720e916e65268a4b06de294209cc1390a8d14ae1f186770ad2212c45d87528a2f05646e18c5089b7050456644d9865e145a26ac4ab182912f641a8617200d12e62aa816388a2058a21dcf6716fd10e619b92da877304f491f41978c2e14342388439106a0e5c0cb8827020e0ee21fec0b5131d0e9e16c921286cb05b40be8fde86a3088c5b943118e06157c1888b82868307841b243119f361e1a186c2db0e310a9633e8f5084db1cf43d690bc81cb12e40d540af8ac219847a18b09181244ec3a640898bf607cc3b4867880c345bc122403584da0d1c0728035037a026403089c6806b0a9401a405d8a2248fa01ac06101ca27ac43c885b10ca2164420882d10ae20cc2a7850b11c6239c47488e513de09b41a382db061a3df438c89df0b92184c0c08341062227b47fc861513c603ac1668a9d015e0224046898113ce48ac19689e50ce2116c1b686f114da3d6c1f18f5907fa12f402e80350126192c0a687948623018484289ee84db0c44136887910ae3e2c1a880611e66271a1a8c35100c242321a8c0e500c20d1c0e185b913dd0c4613682a500c2301a152c06104da153c86089df01ca0d1c0c0826d10f22a7419e816510ae227c3fd84d484db018407289ea80c30a9443c8857113e09b403082db064a405c94d882085670b6c15942a581ca0d1c18882a5037a2e5c4eb431181ca018415283a713ad0a96072830d232a2832030c2a510f2216c4328859105a215c44f806104da153c86088ef11e6283c28582db064a20fc7be901710421d5c291871d0e421c7c37786130b92198c33888050be6168c1d486d30fda2b842258feb08050a961a8806180c2142c8ca826d054a2e4495289d8854b0c4457b89c880c303948ca826d147e275c395866301ca456c0309033065909b615280e5068e136413681bd172e22621a4d1dd0d6909b613682a5087613641a4834301d62d6c79c887910b6219442c882d0a9e142c16d830d13261c6447a8a050c2602345fd8a0908b6136c0f0849d042a281c0fa83e3177e417c1228227049619a451944db854a247226cc2a5087621e442b8f8b069203941a381c3061a3ccc26c89fb139513660728347038609b4152843b10f2216c432850b06921c9434f830d1efa25bc377847304ca37ec1d484a288770a941a8434995aa0a9613682a5069203941a39195037a2e5c93c83a781ca22144bc434981ca0d1c8ca81bd11ba23841a3833f12c20d2429582e0854b0394520887910ae3e2c8ca8f3313b509b613682a524f20d4607288b6854b09b493c80e51482419c51f426d84da226456a9085191109b68ca89db20ce27620e5c0c723d903960e580e5065a01841c1826d01ca156c152832d06a20e9c3bb8725229e4aa490586ef061a28148628a06874f2b541a8c0e503960cb428383a706a23f321d3c1cb06460e9c07281cb065a154c21d834f03c2487439e8c0f17da220221dd18903950e9e07281cb065a141c188843b140109b61c180e503960a9419683a704da141c644877f0936198c36a86d90ce2184c41b88a3205a1c421d3c383074e09b41528c890ab61dfc24d8edb11aa198c9088919122e1ca458243a783960c440c7834714020e9c4ff426d81ca072c196806104d90a960e582a501ca13641c181cb054a0c9c0ba88d50e3a145a26cc1ab00c312a4193817505b6466c48285170c5e1b7c03044cf8aa6155451542d38efe120c26c42a58396063c2ad856d05a60a9426787770e4a4aec18683831276453c3a588cd14b9133e26d82a5854a133a26dc2d316dd133e1c181cb031e133c3bb82d30ab615b439292bb09b63b6c8a7874b0e021bec18689571479136e267872505a60c4418688d515cd133e1698383099e141c0e590d3061a1bbc7fa8b1a899f039444d42d384da1a7c07281ab0a0e072c169843ba29e0d4637790d285a725f413682a5910a072a136c2db039622c41918c0f070609bc8c38a4283970b4c21d889907060b4c21d80e504da133c48183511262156c1a389cf0a26125c152872b11ba0234565921d018a072c39e90ef088213e439944418cb63cc48c2929286a30e0c16d835108821a7c07281ab05a610ec2ad8ff91146229444f882d10821cac4e8846306de24244934351920609b6169843b11320b4c21d896905b61104132826d05a610ec34f80e50356236c46f835113a1)) (q (ReplayFast.packedGroup 6 0x3ca442b8f8b02ea429418e83350bea0304794885b10ca216442085030a9e246439581e712820204043884884ef017419a89da83d309dc83c80c083cf0cc4395894106b617d406081e7184642440f4427785be0bb4198835b23420304281854f0bea15ec42d886510b22104395828900ba276447081e70b2207a43778c130faa1c441b689cf0c26023457c922b18463f0c0c1814883cf17d4395923b04ee2b4c18181e704e509de01a827724462b2c23f41e986620afc0f482c304f209dc0f38167209e02040fa8c2304c6096c2ff91768a0b0c7446744d780ba25a2176c33905d912de18789c885db0bb450880c120f20bb4199c05d13950bb6060919300ba276c06085030a9e335a007c00f10d105be0b783a120f90ba60e9906c85570bb412241158d423aba02ec11500ba1492116cccb1c0a0434695418d8452230a02ec33b00b905be25584b680bb01741998181022a15cc395830302de28041d382d90a1621e4060885b0abe2d74432914b0dde033c92087810a22290c4c98a2882df017419981810e560c1494381150ae605bc1168abf0f021f0c0c6912b16ba234457186450b86077c8e1422d80ba08b419981811ea227b2116c05d066606047a8822d022a1cac181873b10ae2164420892d21b63ce4275901505564144060855f24810aae7a889dc845b017419981810a0a3d444b5405d8676135c08a852900ba283c17487810cc61d1c28588790dde453202ec5290aca2844282896f09ae04542a7873b10b60cdc432855f0a1608b42bc914b1e720aac377805c8af31f5414c8b8a8acb135c23d80c08a530c3c26bc33b0af20304282811512da27c4500872302ee153c2b2907f19ae2cac46084d70a1211cc2348529055627fc4fb89dd07c231ba2bcc1150676140c2bbc9f10a9e335c50045278dde4022282c505022a149601a89f3061e21ac50145058362045419b90a709d614143c284488a0b44ac1ad434988da185c49f42e993be0c3c4ee42ab93ea0c3c50241158556465408a8035140614940bb82ab022a15d401a88f911fa142c3928349038625c417487030abe1db481983a90f9e28542bb9199016a34840a592d885d3045401a8575069221e442d886510b221044b881c30a1623e429282ab0a9e0cb4282852705d21dd4908874f1c761bbc37d89470e221a0c4af8e3c85d30cb408a8035069225c40bb854f055614942ba81c310f22164420885b10ca1414293846907e60d0c4fd84a3142e38641748bb08a4f1c942858a1521161ff41d48a1d0dde11cc0f090f50faa2e1c25d871105ae052c3be8bb31bb6220c35087651bb914161968115006a0d244b885750386149415586490cda285405a899113f6285a1a4c1150a4a0d248428768869314943928115006a142c47e88f902ee0aac2a785750a0a217444981e1093a2854233852714321c0c2af90330aee08ec1a1822506ca409c1a44577816222846184527822a00d4155850b0a9e141442d8865093a285423381e110ba224c42c882d11fa23e429281770aea15942bb8a13011a149c291905f044a0d0c0758365069209140628bbf21722eea1a4c2270e4a192433490190ee60d4c33883488aef42ec4a38b8b02961bbc16b82c28a4f1fdc5d883e11f2a285a292c1150a9e00d444a8a1e80c33ebc03045058aee15e2155c115006a278208ac2ab022911260d88337214e23248114115867604521a9c1f704962312117c50520d5047e639811e816f0b6c679402d805a02da0d7c5c70c5d06362e085aa81eb0fec2f8401d81f6007407a418983d60b0c024823a82df1cd48ba4115822a290c43c8857113e41fc507919513d9045619b835308e61cec42c88630f7a1ed40b791950312245c48c8a1102ee46c44938b3101aa045405880b515b6316208ac1e105be04546a8807702962d2c1088c7b0c0a09b20c4d1950e76216441687bd10ae227c23983370a9e08b479c8b5b05be07845d9814b031a05cc292852702ee06bc45f875311ea13ac27884fb09fa28243388bab0de6112402483e718b2281c3248188831b153c0c69031016231643369143140d08b639d885701aa03ec4449143141105be4f783530e76215c19b8035125a0b7c1ad8b5b045e060439590db060a13ac0b7822d11d211fc381855f25a908be1a9873b10ae227c1174353866e153c497919512620cdc1a9889512dd24c61a9897c925f0cdc1a9896a925b035407d888913cd249e0f082df05c605dc5d9814b2062354451880b10cda09122bcd1a30af1247652b80351575244e22e8b22921309643694907956e00d45294905806a29523b4c769143915e650a8579142524061978eca91e706f470e48c98a6613ac46445798e7615e44b8845b1fe6285a478c1f7042923be0c792dc90db1bd4346484390861494436477b896600d43bd48e7967634aa2b5c56b02d63e1489148e582f629aa459c3970a1a15ac0b588b281372ab404d48b394ce22ca33fc61708ae19fa471caaf006a292a46fd07f1405236e0ba8aa691a71c8c0cb48cd8a7e01ba45ccdf71a3a043465e470d99761c3468d48b78656280a44dc50d09dd22664418b02911f19dc4de488d935e40f44da488988be4a0a442c10b0222323a440c10f1a0921c601883b3166e1d9a437c637135521560aa841c907f067c0de407380e6211a413c12b06d1208e22984691651) (ReplayFast.packedGroup 6 0x2cc0a6c22303064b34395855f05123d1421d8437029a145a25cc335097107be09d8505036306c40f74505927a0ce44e244b9897226d227bc0ef16a5035e0f080d705be089407144b9a24626ba25bd1ff1fde0a0223fcdb7052a0a5c1458da686bb2e3428792ec86b7157c76843378a7a14dc8f3908e8377008400b80cd18b506d64e08a0d061e27f20ccd08f248904ee04581990f060d6c0da84f7067204ec4d789cb13b6238446e907f096e22f443281bb0cc62354829874f24221c9c4e791410dde30620ddc9cb20fe22f4432855b13b206ec4e78f710a1a1c4437781e104ef3fbc63c41bb82ee3d1c83b89d10972274a0ccc35b09ee0ce409d808b033206ec3e1833704ee0d7423f8505138224444868a0d20fe0c3c45d88bd13fa1ef443281e10a321bbc381826d03ee084c8f491208a3307845068177122231ec63c814b0b5216c48188ba114591416285805d10122b644da447f948201744e24277947e01744e1419992d225e402e896682770d6c19c84f7011614143c1835d063a1e0c0c785190332198c46a90530e8e1c7409d8901111904ee3778783142228a49029123027628043e38a310e0609da0ccc7830ab605ac0c78199111a40f48708175141e20ac79e871d24161d2c503864908fd06663c1855b02d6022c50889c5148648148918a010f8e210409d8a3114be06440a58a37144a41dc0608c431fda432209dd205140219b47a3874714521c0c3808199027628da28cc96f207a25f2282c18f03760d6a27bc0b304e21e0c921447f816a11ac5f24361a31e21e21afc51909b10d6e0f7835b06be022c1b0878313ad0d6e23f835f0116407c19c8b7706b60cdc27b8ac314aa450c55544f786b60c744ed84730aea142c4d7854f24660cba26bc2911d1111fe1af808b06b60cdc4b4435f88fe1e0c1af447f8672022c80f8b7706b60c7423f816b09ee45ac7c5885710f22b745a2447f81162ddc23f8339203e135c0458b7706b60c74282899714811416239850b02d6233a26bc18f09ae15e429444f7952a2bdc548447f8672022c5bb83610f0613dc0c7897f0b2205d481e90a5144e26b2224c5fd1f6110ee8248a6886bf022c1b04359969a3d8c5344027804e319c6e24303831a3d9c1398029060609f421d42df8586050415e42778c2a0302138c08b234107be045882483d3022c5bb41cb8e6209cc18240f79d1a0bac73e408b84e2004c0e58271011607bc07b81e904ee0b7c02e830f12aa112216fc5c1061e0ccc5078a07065e142c233816b0a0a206213bc271011609dc46c844884ef022c13881ef01ee07a413b85ab14dd09de0e580f704ee270c4dd89af0a16468c823920884ef07a44da41cb84e2031c13b84930cca0b7c0e583590cb90b7e13b866504e2031c104824484ef022c2ae865704e2031c62d866d1a16437416f827703de03dc0f4830f065f28344e5850b0a490b7e13880c70cda022c2ae8d0b089109de138808b03de0b5c13b89c1138647ac4e28c85135d09de138808b03de07a453781e917b2291a138c27104ee07a404582df01ee250c287878310324b5c1878ae3050225bc50889cb065e05ac0ba8c6b09b2297c38e920b140d09c613b808b0a1e250c16f81e905ae206496b89b504e2271213bc1e90be209dc2e080f684ef09dc3c086630e8e1bbc23f81e905ae003c02e855f15c61bfc76d80f703760d7c18e871a8be309dc23f89c10f02198c3a386ef05ae022c2af86ff11b2142c76d8845138a1c7484792350c3645c22d5d20514a513be392900a84ef07a427780f70b8209dc2d545c1861e283213bc30f0a1601744e5833904ed16ae4bc896f00ba48144b444ef92ce0b5c04580f7138226d44e1850b08e61d0c4d7833b138a0cac84e872319d213bc377854d13723e3c3b84271865626cc4d782712369164e7428ece86a3142c1a8914a8b2326644cd8af7130d15e6285874315ee2a52294d03d1525135e5388a6f15ee291a23fc021002e07340e88c5b019a199411e4437818a05646184351a56622b2176c413086d036e06d88b2831b061400f818c857f1ba462a41e98662022c2af872b05be07a47e38f4507520afc80681e6857f1cac15f85170092472215fc55f1e8a30c48e441e98e561be41a841e7a47a078c8248dc32219053658091c881b31bf45c040d783c207d481a82c281671cac8e5400f801e1e045ea82ec801f0ce426b80c10a06153c2bd885710b2210482881e908fe079c06085030a9e15ec42c87bd03d205d4059884120a20ce426b8035057e14a4171857912a2254c57e816b2332430c0a680d901ae003a2bcc0c10a06153c2bd91ad03d10afe06085030a9e15ec42c81e91082414419c84d70a520afc19885928a5307a406085030a9e079c2bd88591082414442b833909ae43843a18ae883d3135c0f480c089af14a419881e701fe01742ba84d68acb091412081ed0f1514a60f385290aea017407f81bb05be0d82294c0c10a06079c3bc854f0af6215c44f805d0a5209de5c882768a53272c83f89da8a4b2e4450844d783762cba23fd0e1160d0afe5328ace84ef28443a18a4283cf030423d80c104ee079c17685030a9e0cd45328a0084ef03040f381e988f601744e441e785da079c0f4857500ba42520f4c01303cf079c060805d0aea06ec26b817524520c7459741e785be0bb40f480c104ee))) (q (q (ReplayFast.packedGroup 6 0x3a33ec67d001d0a96152800e8883110400747859f36003a3c1cb19001d0c46188800e8c2b185400747819596003a184c309001d17f62fe800e86ef0ddc00747799592003a2f8c5f1001d0fd61fa800e8b6716cc00745c38b86003a3b8d20b001d1dbe5e4800e8edb31ec0074769a436003a3a9d05f001d1d0e831800e8e774b7c0074735982e003a397d15f001d1c6e90e800e8e03235400746f39db6003a28bc517001d1b9e4c1800e8dbf47f400746959ea2003a341cf53001d0da61b4800e8cb7196c00742398472003a0f1c1e3001d07ae0f5800e846708cc0074237846e003a064c0c9001d08d611a800e844f089c007422b8456003a112c225001d030e061800e83c3078400746658cca003a122c245001d19ae335800e8cd319a400741e583ca003a32fc65f001d07b60f6800e847708ec00740bf817e003a062c0c5001d0ea61d4800e8cdb19b400746679582003a0ccc199001d198e92b86ff16d519760098768818f031c00745658aca003a32cc0130e5d195e8ca800e8ca3156c3a6463f8d32163219bc64106ad079e0f3833686b7079c1ad419983ce0662181c1e7060515960f3856481e7079c079416f83ce05ba31ec1e7234d0d4e0f383528c77079c44c463783ce2082317c1e70de518ae0f386de84db079c136444183ce1102269c1e709a5127e0f3849e8c2b079c5f5430983ce0c222fec1e7174105460f381508beb079c64645f183ce19422e1c1e7141517060f391348b7b079c84445ab83ce409a2c8c1e70ed916360f390bc8af3079c85c457783ce307a2a8c1e712b9059e0f381668a73079c764453183ce3cb2294c1e711f514960f38c0a880f079c203451983ce2f3a28bc1e7177d14160f3863c89ef079c87c44ef83ce4992139c1e704e512e60f3922487bf079c1ef449d83ce423a22ec1e7206911260f390368877079c80c443983ce3eea21bc1e71ecd0f960f386e68777079c453438383ce3da21c0c1e71e690da60f38f3086af079c2e1402983ce00a20e5c1e703950d562ef82408447088c0074351851229a45a6814102b10d265588035149902ce0598299052a39721a0c667163e2ca422b8b32827308fc09c433b849204ba19cc33b06720d04229845d16810d06437833b934e0cec22d845f13450cee4d389a108e62cf219ccb430c6e11a459f43358e8e0cce331800e81a3004c06888f881bf07440e980de822f47bc00740d1822e0ccc01a80d112662bdc48d4117806a07440e9811701be2492199c117006a24940e98331a30e003a08bc0130616045a197c03512350b56475800e81bf060418940d1802616fc0e881cd0b5a074c08b8655047a0eec6de873d05aa1c1c17a80170042037c45a80d1025606ea17acc5b001d08f611e800e85ab16fc2d6858d0e0d09c67338e6b0e7a39b2121d2b7001d0906298923083f7079c0e891c083df1dd436c41e999fa31dc375874c83cf079c009c013001d079e47e803511b106de1d58cee836b090400741b18486003a0cac31f1ee5062634c8ad08167395c1508ed6801f003c1c189ea801f02cc4d8803513c20174007854f03122a5c16c855f061e2a6439583510dde1d243a68781153e0d2454d851107023e3c5ab8f910b6e18ec5fa8b7306aa2d320c4c9b1006a278457b833913dd02ce1c189eb136201744e3803513c2003c059850b172227ba045c08b01ad06165928035150d053601a8a848277157c7734117929200d4490411581c63aac75a86a31d6d038e07186ad0d4e3af2071c1151d59035e5b286ab0d623c52045c6a90d663c32013c0270206042c6a540279b0e044468340138276004c06b814d030a045c013813b01160ce40c4849d03c2038c26791e9018229042b484a91552275c1978a2d02ea44940b5872320fe20f445d88bd11822b4c40187f70ffe1e443e6826f07ca065416a844905e906260d8813a81af05340c4855f0e064adc0458c0102aa055c1748b83027607a41ab915f09ee0ab48ec91c9104e035a0c4c14d011606220a6c14d022e009c0da414d830a009c08b81b7035605344fe41b7874e27f20c2c0271382045e09d808b036e1dba059c77909dd009e045813b0166009c08b800f01c71c0c17481e10c5614e463c82df0b7a48840714117822e04ec0458439127a271208bc0270e4a1de4805800f01820cec79488571f1612e2013c50b0166009c0c28577022d0616013833b10320c744d9887910ae3e2c32c89c8822f009c4d940b383de003c2af872b066a04ec04581e70e0640cc17492b7180219a432d815702aa02cc5bb8331044620ec8af84f7030a096c13c82ad04c207ec8e4869d022e04ac5cc41e783de003c2af872b0276240c05983310446060c9668f45086e079c8e441ef83de157c39580270276022c4d9870320660ba495b8c010cd2055c0aa80b316ee0cc48af84f7030a09e415691d9239207ec0958369022d07be013808b1366062613883310446457c91683f50e7a06241a04027887607bc013830f0665009e013843b0ea207bc02e857519ce0cba0a6c72b051204ec045890301660cc40a64229830a08a4189402783de003c28b843b00ba14140458ae30abe0a242b887250cae31a42a884b70cd2009c1dd82c5251a06643288b5d0d2a18fa28bc43b03de1de4282c30f142110ee04591a103d21cac0f7800f051204ec04583571206) (ReplayFast.packedGroup 6 0x12741c09042864b00d4192832314ad1a265b58786815f0f9c34488cf015d240e11d841b0479163e3bb858e804b00940684901920236ac1478e4e92030a7c6dc48fd8c5226a247dc43b13d1206e336823c8e5b1cb45fc45198c3e146440d48f78ba649d495148f58d1e1b52475c55b0fc923a61d289288bc717742b345518e62156c3bb8e110fca178c2a841db806a076a05ecb4d017923961d290b291c7103c48547eba24e008a2b1c5c70c5a17dc2b187ea835b094412781ac91c31ac470246a18d423c6478b86a51d75105e01b8416866f1b6436a85b3066d1a869488ec10d421abc76148dd8b6216a446dc49d07512366274915291ab051c2a345218ab614823f3c09b0be600d402e8b3506561f9a282c5dd0a0906de0db8ced1dd60ebc77841b7836e33ac1d98eec836f0eb40db48d1978e31fc62586a118a5233e37c86ff06ad232e6458fe50f71232639c85468cc339d46c38d4b1db23a3c5c7866090ff1b4c32e4843a1520d7e28d835e8fbb142c88982dd0fb91f1e12887c6904f26dc02e8a1a9047208c0bb88da90472394524481f94d64814524481b88761dca3fec90708ce0d223fac2dd136d1efe01c85d107f63e923ddc7bb1b760a7c72847bb851e0a346d6411988a604622e0c5790b811c7e00c86e10e3d02ae0558f788f23093412889e8856f0adc170476b904e3b0476186a31d651cfe05a85550f7e2e541b788428ce71dc43368794804b074c00b8025249908be20087f5045d17860038b128b97175c2ec8f008b5f16bc72e82911c9d16be150828d1d99135e14c84d68b4f07340e8823c8b4729ec539845114e914b633985a289db1cf412241198aaa02d43dd88f7029620ac08c4441844e06d221cc77f0e8d0ff6079823086eb208c0c242c78872256c0adc43b0ed502f615e88988177190431a823c812f093c11e403d80261ff44b8402f807a00bc25585ed095e0784383403d895600bc645853d075100be0f084af09564744017403b844a06d2017c03b0176004c01e802f0956023410480bd0f5e025c4538aed0ef60ff45b840bd812e169a01ec4e309da0f6c2f084af09561c1c01e4097812e2f0c14b8c64812f0a641518bb6807b14f4296874d09c6073425784408077407425784ab03ca1c1c163402f8a7614b4017866d085100be119803b0472004c3c88489091a0fcc1d284ab0962070c911803d17c62f5c5d68b510ba200bc1ba881f10fe16ba01ec1c317ae0fcc0e684ab09620114106815b17be2eb42e5803d06ea206c7d580bd04721cfc5d18be30076025c5c940bd97ae0fcc29d852d08522dd411a803b031602f23c8c4ed09c60f5c10683d4818303043c88a188f8b12ac3e248c591660b7c0a088c3969a2262447c88f138922fe1548c76917b0b046de889891670b0c534889889e312c409f840e81f30e8407c8442820b13c427684b1020901d627384eb00e9229e2d38a629143030457848998026191244ac6cb0489223630d885e8c8b169c4f945bd8e9216f43a342b5856a10da31cc6450c7208f22dac395088d169e01a89b2893f178c24f451f82d6147a1acc2df06b113de2d384f681b7116406d42b58b6a0ad2444c0e7220d2216068849c910300fc8b34851839e214219bc1d1066d0ba617480d08acf074c372835689c3159c27042a580260a92435d05b0be518de33486368cfb004c33e431180260c4241dc48301f621aa3c8c035137d172601a89bc8b730dbc41d43478f221ff43bf849b116a00d41a3835d2006414c643834911c616e477f844d0b92293a3c8c7fd031e00d43bf849b116a26fc1ae89bb068e414c64389b906de3bfc22685c9137916f639385bc8a4312743a5451f8f22148428f84d88f2315a43c88c2490df16f42b2486b8d221112422c0c910d50ad62d885a50569200e2868f748fef088c11e410580ea00a2013c0271a7e35ec0828e8e80c7018c0fd459f9006167c67f81111ac9167e08592ae8213167c6fd8d69020e3302004c109001221143fb8ca490d7078c12243f79bf637fc1fb8df8907b120c348886b0efe1112069c10901a61fdc41e8ca48b2f0b8410c41098212165a435c0ef01f609343bf8483116a41c416948698b7a0d5c30f86d2888b111c22284e72365218e336842a90a302740368028909309cc1834845907a2bac004483d95d6221219bc5ff066d20ee2268efe904f209c35586b11e39209e78886a51e25209674886a11d2920860fa80289033398c1d78cd4901310e43b947f78216041464a410982121fda2cbcb210226220220bc5971a61102e20b840a900737ec69081031ad105a634f846708b605340b447ff8ffe2ca422f899e8fff11cc22d899c822b0d0401a811482d305a422d8b228ffb00d44b34625806a2712165c2cb0c490c66018878c862b0c6401a83148fef2bac59081011a891f9e585803514dd1f5616d89b68f9b3afc75886ad1d7116be2e888ca8303060419e8850822b0454544845715010456236845b14fd035e2bc81a68117045404586af01ad13de2d783e909ed1f1e127862a8f871f9c60947bd893a0da43a645278e56149a114d18d0361003e114800e827704ec007435b86b6003a0ddc1bb001d0c0e181800e8c7b18f4007460f8c1e003a155c2ab001d0bb6176800e831b0634007406180c2003a3dacc59001d18de31b800e8f171ff4007426d84da)) (q (ReplayFast.packedGroup 6 0x70c4a681e1248d0f667d7808d1f5e0f0402385ed24b649b464591a907b2082437d8703016d1bee01e8b8f004e25cc32e45bd90be19721ecc511039a1d34824849d03c20564104813d148a02dc3038b8f10fd043e65b859d021e34621d9c5b10df616f20cec3d9123606741d9898719bd0ece1d583b319b906761ec890b1235066e0cd819c925b1dfc496490b9d5633841d68ea0900f0cec10a419f8826242a0cec19d033e0eea2c1c69b1232160c403414d829a25aa4cfc9e90f0d1a4e22f846b0d2600d44b5497f87b225fa2dac6710b6926767a5891a88fb11f448d499b8c7a288a4ccc09b1c311ff611387fc816724040d180b2932f34d468092851a59245e48b927e932b0ccc0f0861b07ee16324c9c1ed0cbe08f213cc357086e09e2497c92f19e123be12f825d01d60d12470cac5199522067028e2f0d6638da3fec65b04791a4e235845f15090fde113823c835b180c2ff844680ff00d44d74069848a031c11e80a1102604a403f865d035a16ac03f8245018e2cec11e80a11026169c03483f68b5738a471586a51bf506b603f865d048a031c094823d0142204c06280ff0b4e0a240d683f71c52375c6fd86af1c4e46a470f88810fa61fbc1078267069e38521fbc23d048a0284063881300fe026219bce2f11c238ea19ac58d066901fe11e82450142169c2d5823d048a0fdc03f86c30252083c19b86fb05bd0fde12280c700fe46a434f8b3b025208f4050881301fe169c47786930b56081c48d836b0692241c1fb84611c5635a452d8de680ff09140638129047a028440980c50b4e1b4c03f81ad8af206b203fc245025223bc369869f018e2cec11e80a1102603fc03f8d691c4e37ec935824b1bcd01fe4838245018e0d24227807f1265026632e80990ff92646311891a836f06dc3a54353848e0d4a044c6a50111263e4be8216930f3a7c1d78eaa87b70f6c48d416982d20614228895592aa00d45444925924a120a30cc1bd0229122e245891a8bef18a42e38fcf1309167e2e386188203336c6a081011af912fe099859f007910d6126823a825f096c34d8344822b04bc08a433b8676092408ac4350079020e2fb84be80d30dac05f81290082145c2bc808300d2069c60881148b47126448d445b92ce115c2d1845b12363f944a34983869a232a4c0cc790e4e1942464c23d0c72232226bc4d71d2d25fe1d7891a92fb0784170497b810a246a1ccc3991235127e3888649093d144e289891a92f34a8448d497584a208ea499c957006a293a482c9051265221e3778886907b26ec01a8952876f28c41db836f951a00d44ad404b907a012a169d0ad06de254a025c04b05a608f24b9c6d30d1309440da401380261a223f3c0130fcd076e00981da8ffb004c3fe481f8026207a411c013104520fe009883e8feb004c3fa42b780260ada2d1c0130b45229e00988a68b2f004c2cb434980260d22483c013120d05a600981688fab004c3ea47ff80261ffa32ac0130ca90616009818490d7004c43548f3802623ca48ec01312391dee009877a916f004c45b409b8026026a05bc013016d237e00988de8be7004c2f9436580260d92021c013008525c60098fac8007004c00141bf802606fa4b7c0131f0125b60098f60926f004c49b41bd802606f20dcc0130371070600981c085c3004c170496b80262c8a4b4c0131561259e0098a7492bb004c577495b80262cb24acc013142d255e0098ab292ab004c5944953802628524a8c013143525260098a1e928f004c53c4945802629ca4a1c013136d25060098a7c927b004c4f9478780261e1a49dc013149124ce0098ab89077004c5504483802627321a2c013068911160098af2819b004c586404b907620f4348804b0402097a025c35d05a620f40da86910906073402583fd003e03bc06642d3890620ec36486bd088a03bc169492f9dde0eb4779483b8efe46da13cc27910911ee609f92228f63169c21082f48c8b09e417f402f895600bc3dc42a38c8a377c1518d948c8b0a8414f8da2858b004c0218da11ac236643d88d968517004c70b828b1bc20a54322428b85160a5c44c428b802603446d283b1058a013c01481411c1e0a2c322474b87b2246a25ac17b09691cb629785410e951c2e71b8e2f07563892292c24904750b4e009877f10760b4a163c3330d1e3ddc29290970e5a1c2c2978fdb06ae089c163488984461cc419f872f11120c140a381cb0a2e24ba498c01308ae1134593409980260262413c01305b6209a212c8331052224c212492f83c608ea496c6170cb923e600988f88b231dd4392900b01a21642494c0351369249600988269243004c50147e588e2318a0f5c1eb0489053e07d814e893f1bbc328448fa29e156c3bb849f0fc90b368a7855b0eee24943f2414f891e0b3434d814e9237246c49049278eee1e2a492c5310be124860098a128b8728e42e1491b806a26e20e1c013038524663bb8680808b010402282449227004c53a845f14f511565d7829f17890dd622a83748cb33e7472a4469849608f222ac2a1053e372a1bace6f054636c215ac33d04460ad4333434180260dd4234891283130e7c0c4411580260d0408a803515062a2c22a8658922f082c36848ef802623ba488c1cd03a2206a44bc897031608ba3e6c7cd1e121abc787490d81f21a723a4c561093a0e0437d87488703) (q (ReplayFast.packedGroup 6 0x1f1a21fc4650e7d10e64888748870324441c0441d8b7613da0e5d287039507be19981ee81b319b448f405d80ba03621eec6e30a090f66154894a87af17342e543d58cda14721e8c33308710e961d284a487170e941c54391874a0e421c6c3a507190f3e1ee891a879b0f5448d43cb87ae246a1e4c47512350f1e1e3891a878b0f2448d437b86f6246a1bfc37f12350f0e246891a8783120448d43bf8796246a1dec3c312350ee61df891a873f0ef448d408d811a246a1cec61d12350df61be891a8737188448d438f879e246a1bbc3cd12350d861e2891a86a70f4448d43418a22246a19cc39d12350cbe1cd891a80ff01fc24143119252248217bc5c912b10bce312894885d323e401a88d685a30cbc49b42cb80960b2a167c5a70ac90b0e0e7835284b70e7c87541c18a6217c4610410384460c1a06cc0d90aea00d42af8103120a419c3c283110dde142c43c914d1075040e08190670cb9040e2ba80350cba0c44081889881b300d424181c104b61cc419f896101b24a1c184425b838215d434f8787170507062ba887910b62194285869f0a9e00d40e0878714ca1114293914a838315d443c885d1126215c3fd816b24d2035419f873101a21a7c01a872f04461a54341826f259a096c7ee86710d36222412181f10c921ffc25181c105a21ad43878e2c855b246c930803c819b00d4222830f01990aae48d849700790a2e1cb86170a1a20d4884879d10ca1c7424f4287892a246a0c9d2b52189061e2b0866d22a1050e244891a8207040c0c7887908f6216c16788650abe221c3c24103831e208c3f38361103d04060808103020e04346844103992e040c653407192fa01c2055c0ab1c0101c66458faf0a22014c2f6925b005e073403886130c860efc14386f90e06188c30e820106d20d5c442835b037e0a2c119814309fe061c2a186470ec2248a0c3c1cd00a63ebc03882870c46080430e8c8b0df20da42f683570e060d6c145823324b6184c3218143005e06fc7af825d19163ebc28883bf005e06fc3b184fe82cb33940898ec4828700bc0df85ed110a3c8c11981cd06ae1bbc02981650af202dc0a192cd063a428c1c181730a861c4c32388a30ce21d947c5889f03261d5c48e4143805e06fc7918053039a02dc2bc84fd19163ebc28881431ebe1d6412f86b7023a260c04c8e148287014c0e685790286061a145cc8b050e3ebc03885ed039a187437c835706d21102143c0710c86014c2f6925b1f5e322c0e681d5001e41240f086230c3a08041ad849d037e1d3432d8239046a0da4004828708761ba41458dc316b90a2e05b843f05560a2c32e42ab99a639d47408edd0442352a145c543062610fc4778340850f014c7d786230bda322c0e6861d06b606fc92d8511005e0ee462242778d621a8c74a40718bda322c0e6807106b6003c8304071839a17b464582770df21c0c39e8071016e2e3c43f821783be1972038c00f04ee085c6458703039a17b4029925b1f5e00bc1de828700e202dc14540718e7a182c36388cf037e19047af879b036a027c0a1807100510a2e39b873d0556144432e87010932070c5e8828a850f1cf438182870b221d8405b865d0557310441286a50d5e3b8a145c03d038613543864287842e183400c4277839a17b4029925b1f5e003c13b88d9050e1d3424e860d042d0a1e0e6865b066608e421d8787092e161c01e870d03c202da13bc00f00a6322c7d785ed24b641241438333037e09dc28881cd129e18dc156924080130024098c131007909de6458faf077a1e6c02985ed24b6144413b4287839a14443a68537093a0e6c3cd827783c20ee2055ccc7021a349a042c1bf16b9018673282a11e11003e023828b001e0184042838c80c3003c14580470556157c03480d1001e0a2c023808d01020e3c85980610a2e16a47a281271132231470688bf054501a6007828b008e02ac1c790b3219e16b4155823d0f6a0204050853900d106ee15e8963058502ae007828b008e021604682aa801f0a2c8d480470cb619a419981dd0f2e496c28883c907820bcc001841d10aa1c0c13b82a9011a06ec042820308ba003c143879b0c6e18448fb80ab0b161f3c34b82e8815705fc255865b0386068445a82f70e72455c055823a85d31e1c717428788760ba41a281b9050e2662174c003044a007412f83770c0e127426a427783ba1e5c17980470cd2496c145827724ed0a1e0dc858b0f9d09de04682770e72144442a800309aa0ba43c0828685d3000c28884d50e060ba420e84ab0dd2019422e80ab06ed09de3818b8304ed0bce3cb80470cd2496c0ee828b05e61cf40d182e1016e396c6e2829f11310bce17085112482230a145d1a9008e17b40178c8b1f5e49b492d828b05e6078410480b706660f642b6856f067231821dcc3b920910f6601e8239004e0ccc32e83411db23b7c74787390e7a1aa48248edd1b862dea1a0c03d06661a4c3e784ad01f606e2179c08d1f5d0a2e7d7808d07b23ebc02385ed24b649b464586d305160bcc39b88b503850bce55a851109a90a2e7d786d319161c0c104803d07b20f0428880470bda496c93689831d3a2cec62380a308860a2c39b84d5237e0bcc1a046d387b23ebc1e080470bda496c9368c8b039a46a43a3874d209214dc392849d0df6260c48586070da61e1a485c5110f3604f40f0923e8df7) (ReplayFast.packedGroup 6 0x330c2e386af0cba1b1c19d80ab196617ec31482cb0966000413487f10fda1fbc2d087e11f3e214c43381af17ee218433d864f0a1a017c2704001806a257c43a881d10ee32fc4c5866f17ee0fcc000800707a50b2e31486af0b8e257c43a8fcb072221dc01a8cbf131620143df418d998632dc648810f046a32d4665811505ea1b3432e86a9015610f412c88b905ce0c442bf87e90fc206345fb805500520afe44180fc838f0bc439e8cc88317045412688b9196e088c18882e519720d2c12880ab014e071c6568c910316250a0e3ccb30bf6071c08782f5028233f40148cc903c601441228215042232c465f86cb117e0aa415f85d705420bc41b1865d0db61bac3b984450a5a1f42089c22323fd043e0728623021e044c01e41d58d220ff20d4c2a3028238320a6c08d007904460778132821704440a6865d01ca38142d9899103aa37840d48e3b0cca042c1038e250bb20eb401f8ccb0726083c93f42078cde031432141d59c0a039410681e31996044c1d6803d1c4a031c33741a98c92169c088814d0cba264430d85b31c0a03940ea8245035238941d681c519961f4c10787ef118e385a0d4c04d06b60e42088c14d0222296432e41a3928a11344b34111829a19740728e050c82197c0858111007a190c385808c82230394702810b0cba190432f86d71c6e08e40628de10222176c0468deb04ae0422088c66f0e15042e089810b0222332c4738d6c829b2204072814d1c7a1aac702414d866e19b4072920d02d21a7c04c8fdb0bfe49640a6808d02bf03b409a414d88e6117c235814d05960612072ce2f005737ec0af802b047a06a418a823b040e0bac0d18e1f17b62f74336873d0e821ce47168f230ff201246cf8c3101c9081e0af8dd7040e06a40d18e1f0bb232ba18ac15f1bae068c70f8873038906a60af8dd70346387c0e287d90f4a0bac32e803f069e099470a81a9041e08146608de700b201e20d4c2eb0cba068c71381a90c2e0232175c15f0056045a0d1c15f0056068c14ec23d084208ea0d1c02b02be08f414e91a91982068c2ef802b02be375c11d8319009a1e3c3eb866f0966202c7e8839d1c5e1cf418a8e2d05d6175c37b81d30db60da214ec02b02be375c71385cd047a08ec3c785e50842013433781a303b21f5c7e8800f1e4e38bc1a084b302be375c71385cd0cb61cf42e48e2d065e1bdc36d8356843f0b9c18841a382be375c150829f1c5a068c6cf41a99c4e33044bf8e1e82bf057c0d48239097e167412c8257041238646f382c91c2906a66fd802b1be638a410f81ff041a379c71381a90ac5087e0158df30c5a057c0848cc104b2095c70c8de705ce087c3f482c90fc238544c2820b1c4d057e6fd81e11c56057c11c85ab01162264105820d0402385414e8de7069e19e20afcdfb005637cc690859d012a083410485f91c4e38547d5834f0fda2af2015c02b052a12fc2ce825102bd0a560158dd71a4237ec25f859d086a25d41248e19052a38ac6f3834b0fa61fbc16482691c2a1aa48944295806e29dc3c68e27052a083c70a415f846a0834045402b9bf608dc71482331bae14640158b610fa61fbc0af82510b56189228cc2370466057c0e887fd0446094412685770b56022c70c865d0a32026a103c2a1051a0a7c7168e0b0562367a0afc0a103a22f6c5ee8109040e010414482331bae0a84146829f052a38b47058d9f1c2a050415f802902be131c03242079ad237ec0848233046e375c71492a30fa21f4c4c587ef040e379c33a92851c56389c1078e150592093c70c42078406081c70a81a9062d16762ce803c8c8700f404680870cdd1896111862504d106a635881a8858b1a7c0e882230d160c44136889902ba0c2c162464191021b6432e463793221972312c311047a375c714834b0616174c70c92a30fb61e643268629049e38aa232c62d08c90bae6f982eb1c1516ae2d587ab1c021ac471c4623992232dc01e81111981043e087803c8c4302843fc4109821204d230ec33b03691866240865c8117022c43f461190fa183617f83108b970e641e083ca8b930f3400783ce8b77050c4bc45ad8a26050c2c545a387ce03fa2cfc08d0269164606388628b1f011c1c6449b8a26126a2b2cf230ff1153e046874a8a4f07843fe42c388760b0a28ec55b0b1d145e19784fe8a230d7432e44bd87320f042234457872e115c28684bc8a0b121462b44f7836603ac08a44d5836603ac0628114895b122432e44a78d221972252c0c707a9128e2f483908943422c32e449f8732111a24dc2ab0b1512660a780ef0c31125e2bc8029067244ba24ac131007a03ac0de449386820dec26840ff8732110a047c0ff011d124607f84a0891b03fc25343a581fe0e920e1c0ff094503f607f80fc837303fc0e1413781fe06e201ec137007904ce099803c826b04d401e43c3878600f21e0c3c1007912262d1803c811b023401e40c7818e00f2243c49300791216248803c8903121c01e447b890a00f2092c125007904ae095803c823b047401e4475893600f2091c123007904b6096803c825304a401e4087810e00f2077c0ef007903ae075803c836706cc01e4081810200f208dc11b0079039e073803c81d303a401e40ed81da00f2070c0e1007902fe05f803c818b031401e4127824e00f2090c1210079026604c87ce88cb1abc2cf444183a2))))) (q (q (q (ReplayFast.packedGroup 6 0x9413984ef161e0b0205ac05d069a06ac32e81e100ba156c906892d006a0d3426782d30dde3f742c584e30ada232412885aa808b01741a6866d0b22031c4658244807702d408f803b008a017407080c502c706cc07585a706d607f409a40e180ba02d40d9803b035d011602e81b301c202fc099403b823e02d402280bf0075011602e80b5023e06cc24285a7008a03ac01a80d712a6151429980b500ba047c23a80eb0aaa40cc0b181aa808b031402284f6823f017405a820108ea121410e811f099e06ac2ad816380ba06cc23a865d0556185c242803502c613ac2c081a70a8a40e4169416380ba06cc5d4831108ea197423d8485006a3ff441e894902ee00d40b18958823f143c2ab9251204a0aac242866f023e135210ec0b501d5080605a805d0366156c199851d0b16139c27580eb06d6069c8b18543026a04cc22180c5178207f60408028839306cc2c5852f01da110c27d892a835f03ac09940b5839220f4100805d016a052c512832c816b06bc0fe822108d6017405a836d204a080419640b5816a43c445d855500ba00d432b831102ee40c43e0882f207e0ffc10e821e8443080402e8c03065908060e482011079087e83f895a840307f40d7820105e6195c2b480350aa612a402e831111be05dc39188bb0a56212c17b821d87c203ec4ce4201806a23e4247805c83fb07f43778201043a06bc0e480350c2e1434196865712920c44391883d087e22dc0a5908105ae1db210ec1fd0dde453c02e420183fa1bbc0e4805d0a1e155c7c88b6b02ae071e02e850f0aae071c33741fd839206bc0fe81c9099e06bc01a861705a60cb20fec47100ba143c2ab8703144a2dac0ab866f0cc60ae44968ee883e70dec5b541c98cae01740e481fd065a141c2a984a90286144c493866d1222156401a831102ee0bcc46f85690e4622ec425884107c2108c213836d06fe030c0f084bb0af20a743fe86ef03e63f74220808a83fb0dec81241f392220e6c0f3839d0b1a0ea20e5c5791e720eec4bd84968393017449380350cae25240d7866d06220cac18887230eaa406c188872300ba185c286889b0e220b5c37781e1130106be0d7865c838f49442f6823d0c4209120d7c05d06ba00840e3874f0c2a186c0d741c78efe01720d7c55b06660ecc3a7885e8043008400b87f905e9062e111831082d3162c07284710a25059e3bf8475241902a619985a70151017602e803512a22494281816717220bca0b3c03500ba254479488591082059c828893c82cf00d4492805d12a23ca442b8f8b02ce448c1884167806a23e44b085c2821b1c6c188405d806a254449287af00ba0d9c18840f58cae0c42055c66d018e1da2054c775058d029e39582a504461c6c96640a582d2039202fc46f12a9004e19783ce801701340b3400180be043c000800b031602940558013014e37fc6f1869f045a1b3c2fb8dfc814f1a7c0868d251a2a1ecc48b86cf03e5017e00981c7021d004e05280ab0316002c000810f002608b402f82350152043468b8d15043a17ec3c387e30ea219b4406842d0385017e009822d0cba0294055800b0002043c08a81b50eb606bc0f28d191bfe18a43c3805f24b218040fe405f878e03d46fc4013800208b432e80a50156062c005877703c2029c336873d046a01c400980a9021a099402f8d171a2a34a468f820b039218c410e85fb06c6175438687df0532213c37888a0814f002c0f181e5045a19740c680a50156062c000810f0896045417a81b50eb606bc0538bcd1bc634645f381cb00b217ec31480711bf20fec2e88653121e21da0e5c56d173e050c92c86030c0218bc03780fc835f04343528d24831b043c0d780a5031a072c0da84e9022a08b43c381fd849a27a20f9c5f71a45072e087800b045a062c367898e831b043c0c681c78d9a08b20c6c10f031a06be2c0822c831b043c000800b03160294055818d0cda12320c6c65d071e017c11a80a99bda378c1108d18814b002c087811505ea10f40c686c103c2078c11a822d04b222e40e380a9014a144c33681c2814b09643608635087a029437381af20aa1a7430483da8153104c03840a58c220c4405282e71795029621e81cb014a007c15f40a5847e1b0421e828500521bac05280a90816151c2ad81c28397006c13f41c7822a1b0421e866d092106be3ae876103962334182418d8d1204520c5c11504ae08b408a800b0402000408780ab0c3a09242f386cd0cba07840f1805f1bda045403682f504a607dc45c8303043d0256209866e80bf04343548d2280ab1a84368865c8017045411d8249022a08ec12880ab0016378c6e78245000208b456382f10e7a380a005c115047609440558245000204346898d15045a08743ef87d305e21cf46944001800208ec0058cb3022a094405585fb048a32c411681c70fa2262c0f980550315002e08a8525000332dc648811503c2078c0008235196a02540058cc3031a32cc12b81fd01561c3435485f91f7e0c5a005cc91196e000411a8cb5012a07240f181e1021e082c100870d19660d3c02f80ab0bf618c42fc87e90fc207cc0058f41035e32fc14b86db0dca3e4c2ea8cc8852f0a0478f82e3195a0a5c45441af8826315a02fc11504b20b2445c4001999633140da8cb7021e045400082510d9e02ac352865c800333140da8cb71922078c0f28b4f021e) (ReplayFast.packedGroup 6 0x59c24381b9011e06320b3c78712c247fa09cd01500b9046602e80cd0e6e139427185eb103604440a382fb1f3904463368419048903362b0873b096d0176068805c806b034401a805d91ba090c1404035806a47fa01dc30b128500d601a84ab00760ac459c404b8446206a01dc56d0ac219b420a840905fa06d201acf830ada158440d803507d21ca41158138806b206c23b892706ba19b447f85e30d3a09141ae865d0ada1584336840d11a21a8417e873711aa3e72012c03b0622009401a81668077012c02e803b06ba06ac2a98025048623fc5ff86ef0cba249c395866d019a03442b68223020614fc2a181830e3e1de4088863d0d3a07d412f806f0a26185c3bd80b72125033601d804b0446090c7c1881a80970174287803b124e012c457873b0199012e025805d0076249c3368737023203340b48b39082a1da20b4c05d0076012c39b8927004a0464066866d0ed204ec0648dc2819b00ec02e847702861214012835d0cba0c4406688d303b50466025805d00760094336803502322ce43d6813b0622059e187893c82770ac408141198232017401280d100760d7432e837b0c2e0e1c025836d0df21bbc25580350156195c111815108e249743e48b7310060c7426f839722d6255a08cc05d004a034401d837b0a1a0d7432e8617070e0db402586ef124e00d418880cd061e303422b883b12ba0f9c07d816f0885012e012805d00760d7449380d10cba156401a88dd04862dac0f983850f7a0c44066836d08ae0624187895c807720f40128035127a00ec18783110e56017402585570a1e0094068822304762bfc0388b39076205640a088488077046401d805d0096155c287802501a2463418783110e5604ec0b4849b02ce19bc00d8b390446252c4244169804a0174025850f02d2197401a81b302560474179848321c224548cd88a305ee19c405b8ff9093d05a648c812b1ff904660b4817500ba012c1a6847d061e0c44025805d006a256432b8119090505d601d805d0096143c01a8169069a3ff4248830f062245cc17984dd090505a609b830f01e900ee01d805c82cf017402585570a1e009491f815911ca2ce206dcaff0451012e0258035004a24f2025c04b074e06aa025c02500ba226401dc30f11620c42012c0250076017406d804b02af1564097c1370b59047e24e85468097036c012803b00ba00d409b848312a6012c4ac845301ca0a1c0b581910cb9036e02e80db204a017406d80250076047c09b834d02ae078417681c6823f036c512805c81b700ec01a80db0905046e2ad811a81b701742ad803511f21ebc166855301b6046e3bf833307a20ecc3a781df132a015206dc025007604dc0f082f300ba19742388169006a05d402e80db09b240f487089590a460c44415847704461d4c4a941119ede266a025c04b08fa197423580e480d31dfc32e402580ba0094155851300d200ec01a81110d021dfc32e8483122a0bca088c05d004a038615580e0816b03140f5402583c202d402e80250222049c0968081010e0bd4122823b0f02089408f81dd0236156c1888069072e02d402e803b006a1624280832d095216e4097411b8f020bd405a806900ba00ec19682cd01360d1408d411f8a1e155c928845d0cde2ce2088c1e1016a017408f81670a1e155c9288177017e0314088866f168e2a920bbc05d03c202d417a823b044a04440ab8a2482cf19240f08069072e02d401a81670dbe0cb432e89310c2e225c41e41678c9207840348397016a00ec058823702ce0c443b7832d0cba185c117883c82cf192401a8117065a197428684a90c2e08bc097c56b12d1047e0f080b500d20174012803b0e3609142d3812b017e0314088838d00ba23ac196809b068a24bc08dc05d006a1dfc41e893117e50446088866f16722d1c8c1845c8223155c28787050572312429c40d9867e0c4205ac05d124e031c05a8781062102d602e80c7090a02d406c8a24816b031c02e811f0222046c24280b50722011c098411f8b4a16a433582ce823701742428590816b00ec02e806906ba02d432e4111818e01741ae865d090a01a401d808d022202ac1888131016b035401a848305e602d418084b482230174242805d01c3144c48c40b5806a120c0d282f280d3017401a895900d21ebc05a82f3095203bc23d803b0906141c55185b5233502d602e804b0cba00d4077847b21ae1a6c1f384bd0326254a034c05d006a256423d80ef007623e403480b5017e01162ab850f231a1c0c5128b6b0a72055403880f907fa1ff40568699046e01140fa812e816b03bc23d81310e06003c5b5406988f6155c063866d213d0116381872b0486088c09d830900d209e4399864504aa205a012c05d004a11ec01a895900ba156c01a80450eee453c47c81c0808b017401282ab008a0f8c23a865d089600d44a480778cee0a2a022c05d004a121441e4025808a01741a680350ab614740b3849b0b1619740d58501004a0444099803d01aa01dc1db867f12b1009602e855b0b161404273920d093624b41a681670356197428e8045099e00d4062894905a61bbc0128077023619fc05a80ad0886256205ac0b10c9208e40dd82d71ff22294416840110790096022805d0ab6126c906892d006a0d340b381ab099e00ec2c582d30dde031405f84e30ada04d407780e7016a196c39c823922ae)) (q (ReplayFast.packedGroup 6 0xd4453865d005e01544748471015747fc3dd4055804a082c2f48035114e00bc1bd839d0772159c02a815d0f75024601285ff04a249642b385a30616244c15b87ba80bb009430985e90f8a0db43778035114e1974017866d01a200ec1ee85ff0ee2496440881bf077e0ddc1dc8bff0e0e1c4c2b386e1114a13fc420811316fa09940b2868d0a0e0a3c260403b989e09dc01d4055804a1974239891315a2251a01dcc711d1d00d601288a70cba00bc33680c701560c441228035001203ac185881e806b00944538245041208343fa8b8e805f00944538035005e00ec1ae8487012200bc336803b108a0154367848709160ec4047859680ab0094017866d00760914206835d08f2158437984870916229c08c86ef089603443b8853d0e4e017437f888d06b500ee012802f114e046401a844b0cda034401d82d50e761dc43c583111caa0334474850d0f2a031c06180c901b611dc09d84c700a904ee01288a701e703440a540558e5a1bfc1ad825b0d3203cc02a813d03cd036e012878b0ee21c7439d80db06210336012803b006a00bc4538e550ee21c9c29e81190cda03441e480cd06f61bfc263835b0f2a0e7419780c900aa056430382ae812306e46cd403b823200bc3368245081a158401a884505c200940df8737114e11fc92f8dc30a8d00be01281190dde229c01783c3090e197430b803b05b21c4a01dc025007600bc242844b114e02441e140f7844e10ec3c84091804a22b47bd850d04ea059c4a3402f804a04640a38209041a19b401d82330ac2024421483e907ce14d4339915d03c600bc2f588a7006a1fd409d8143125a023c1d880f6827704ec2458025114e023c3fa81b9076204e209dc0d1074a1e1c1a983bd12f610ec09d84ff005204f42494147807608cc04881470ce5059e185818a828f010c2c380008123009401d82330232229c377803508960db40a381670a1a02441ae84770cba185c3fa8713115620a41da839705ed0246012823300860824048416782860f140214147881200ec119802f023217ac2b084cd11d21e4c0a1848b06c20e7c09e813f028e20e43c34147a3f21dc206dc65d114e013e1858160808706e4000403b804a00d422585610cda034440d8043009e00ec1218187015a3f7418886b903ca036c1c887430186229c0a3850d02970c2c01289470d1a25042a5907b171248cc49d814b063a1c5c2e0414787521c743368747030e0d7423b892d0cba058413282dd028e082c26b4161804a25040cb8966828f3ae41488e8a8077206c2f5804f008619b40688bff11fe12743b8803b06ba249c23b85870cba496456b403b804a013c06d8035114e05740dc87f50c2204e401d91550621017628682d900b904ee01288a702ba02460dc87d50271017638a88a3113e01745bc80910fba25541948906812300944a380910d19017601283110be60c2c86a8940809f009440d803500ba143c08c84c7114e1fd402780db041606e409c404f804a017408c88a7008600d40688025098e1fd4287881b01b606e409c8209009d04e6703828f1b39013e28784c30cda036c0dc861111c204e4027865c8273143c261866d01b606e447087371036078c363803b226e0c44467884903f2086a08cc2430622044601d889880bb19b42b0805d09a210540da40f79b820a3c76340db8cda031c0da405d804a00d4336856101b6370c1898311114e00ee012803a8087009440d80350cda050c1e1848b00860d041bd89890bd61be402e873b07020c441ce8111114e08240ff888b01ee1fd47728e8308ca39da02ec34106f6262437c881b0bd61584249866d01b612ac02e4111865e0e741ed405d837e03440dc81591b86184409e841d12da145c1ab40438916050c336804b00860e3c24583c3028600d4068881b0bd623fc24e87710cda19740dc8611009f25c43ad40438916050c01a80430e760cc43c340438286122c40d866d0086013c02e85eb23f204442b887c502c204fc20c81b4822704f40b041119036050c245805d0bd647e43c3877080bb19b4025c1870f0e1d1a021c48b0286012c02181870f0d010e0688bff103617ac245814300961e1c21d87370622009424581430786012c3c3865d0792206c01a844b0cda03440da8415114e010c105820907b60c2c19c89470d1a259c31e854b163a1c5c49d4043804a2df413289470d1a010c5c4404b903619b48ef8770806b1584336803500961cec0f4849300ba012c39d823f006a122c1e486e5019b1dc429b878b0cda0b542b0870711fe17747b58054809700d402e804b06823e0c089881a810b088c7ce404b8096206c089805c809700d402e85610cda012c042842906f63e0a042c05d0ac2102408c8f82805f1584336853b005e10a2025c05d0e6e00d4245840d009602147c1403580ba00d4025c147202900d602e80350e5647fa01ac05d0ee200d420a8409009602143c191fe809701742f48391002a014c0258f9c806b04e43b880cd00ba1b9401a856101a2044425586ff09a206fc67e816709a5044602e8111027633f2088c139004a229c32e877100ba06fc5ff88ff1f06185c2f18111177a0a7c5fe4139819a1e24243889900ba00d433681391f06091420c84db0ae62c4422a41398ac2046615884d0819b0174372803501a2138c27280cd0e6e046409c801b002a051c20c841d06ae) (q (ReplayFast.packedGroup 6 0x63402f82c1010a0f141e38003042a3c9c04a84890cba0d84258827b028a075c3fe83570bca05ba036c93502e9017e0c68085078a0f1c038821500a2017c49a806d047609140fd8155033d017e04283c5012a014403883c70432063415482151e4e0f041e18489022a02fc31c805f03260554940419380a2208202fc051000619743c3805f0e4a065c5ae8b690325065e09f87b9005207e418441938a8e1d040b7418d810a0f1403883c7042a025444c8175031a0a8a0b7c16f0479063644c894b1c1905d619d823a812b01c40958245010a122404a85e50476196c17a83c7078a1e1c21d82150496091c4cf409580e202141e283c70256049412282f50476085412585f10446091c0ba408580e202140a5818d025604b409282ed04760bd412285e5012a0e2c0288223032622543668215048e12e40bac7e702e9064e0958245012a014400a85e507160bd4092812d113a157c0c98ae30332096c2a0900b032d064e24c8786831b01c4176818d010a12341c5865f032106360428071032601341c386df0919052e03882ed0296069c038818d009a011c0d2418d8296069c0c6808500e202540c8866f0bd222f41378c57012a0744225836d090209140588935025208540f8824707be024494581a3120e49ec3ba8060834702448d58859105a05e41a489330a9a3d620a5c1a7010a01c432e8617034602540d5848d0cde315c2e285e9048a04a410a82471bfa376470d8e350696052a0d5c1a3010a02540c4804a834f01c40d3804d0475069e04a823c834b225440341a3808e0134042807105da045424680ef1139065e44c865906e9061e3c38189030d06360c68051012a01c40c980bf0489064e04a8190831b014404a818d00e21fda0c6c051012a06340c8c07105da05da0c6c051012a23a4038818d082a1a1c094838d0cde169c10c85a9117e312422e8e0d113106360288095030301c412240958bca02520bace5f1a9e362c77a8cf10126040a042c07103021974176800f010a05dc122823d018a14140958174810b01c417685e50cde0e2c00a804d00a208ec5b18a2509da22640428e54831317a4251866f0e06009a0c0c07106ba0ccc23a8177848a08f4026862082eb08540b7c24b0eb5004e1ce801282db09cc1c14043808612520b4c17d02da052479c833d23fd00ae0de802a82cf1dac32e400981de00220b2c5730a6a2c44063842680e30784013807082bb1d7c1a241598b1a41020a9c1bd0215054628981bc82970a8406d4025804a068a0a3c025127104ee01284168273009440f4119804a223a089c02510d5040e012864a805b009401640b9804a02e207cc0250be503ce012859881b7009465740d3804a189a068c02502a50336012831a815f00944e040ab804a2a3a048c025128501860128a9280a7014c306405f9f6a1e1a029c59305ce0b9473f404f83020c4201dc0d3026100be289850f0721009e01d8027005e19b430d868b0115009e01d835d005e158433680d1004e23741d48747015a3f743de8745048212941c485ed0bbe030c1be881b01163f842208055162200aa013c02f0cda0344013804f10c60f541f488cf0946014c122404f807600bc336805f01161a14336802f00be032406180c7004e158401d835d01a2233c25187ad0de622647f08055009e0c448ff850d01e5013e111804f0edd017e0648027007600bc33680d10bba12743b886c300c2178c467805f07221eb408140618cda089c89b405f862200ec06885dd093a1dc4361835d004e143406480c3018e15843798899005e19b42f188cf015e0e443d6814b00ab116402f40278076264401d802f0cda03440458685119e009c06480c300760d74336802f0db2022c06880551036092c128824f042a072c94482c480ab009c063803b0cda00bc1ae8233009f00947c188990fea05740dc81390c2208244848108804f009401d8899005e19b412289730012023410487f5004d00ee0128035114e1974017866d01a200ec0c383a90e8e09043c3804f0312236c1be85ed0bbe185c2388060809f0094017866d0752061c3a3878704821c74121831101a2237401a88a70cba1584027830b122605843e681f310d9013e32e85df0f7a013c1ce403b804a229c16c80250cda1bbc01a88a70cba00bc2b080d100aa108c1f383e90122184c38988ad1ef6033401d820b1036088c188830b12260adc05540cd8bba17fc82a88cf0ace249c198831106160094489868d233e251a048c0250cda09043b8856108460fac1f387ad108a1bbc32e808b171e19c402e874b0412206c1118441062204dc185845b0055017601286171e421c4c13288a3115610944b34055804a19b442286ef006a197401780d106da17a43e2805501162e3c338805d012214341c886f912ee1f943c389410e6e115c91a89670e4605441884091804a19b4422805d005e022c2f4836d0dde229c068837b11fe2ffc346849d0ace1dc404880db10360824066869d124e1f0c4a340db804a0894128824f0396207a066c3990d360f3c2898786812319b4111876906622124208890c80bb0094336802f011619742f487c5006a229c2b080d104ca0c2c188872b0e76088c3b481bf0822151c13980f91e420dec47f83f506622ffc34e4055804a17a43368845006a229c017805d0416206c3fe82230622024418580250416) (ReplayFast.packedGroup 6 0x98c39a804700c6130c112806b0ada22d400c8029009a13b2035c26308620974037801d03f60ff400080e706f60156588805480c7002c03880170026097421882630e6a0194023822500c601ac5b18afb077e01b4037c04d008501b600e81fb07fa06f402a80e680d7014400e81fb07fa039c09b834d00020dec02ac05501c9000600e81fb01ce2c443fc800080c701c400b805f0016004c12e843104c61cd40328047044a0054031806b0cde0efc083406b96c6006c2ae8f9109ce0d940de90b1021e03f40634063803611740a0889901f216ba023c04706ee083c031818905be0d6444c4065801601c410a80a5001d00be3c38166803312ac035806f23ce10ec00c401380ca15cc005801700be01c43fe809f042a028c026806d053a1ec421080c3083e10441268579020a004c017861b10d2009c4ca88dc805f197402f925923ce1dac0178186802715e42b983bf00260ee424b817d07c901b604f80a3009a01c410a801700be19bc4c8806d04be03ac04e87f880db19741a1822500da1fe43b581630f0d027e059800f0956011c2b9801700be01c43fe829d0f6214541128579014a083c04f91e707460d5c31786e10dd202f2052c017014902ce023801700be499c7e980a58cda022a032c00b002e017c038806502aa0934052804724ce0e447e9808b011a108409b84be814b01c40aa824d002e08540518c3b009a031c1c881570211028e00b8071048a01b411d40658016005c038806501460a74126803b018e042409b834c814701c40328211042a005c02f87fd01460744111824d00da00ec0bb804d026a19bc1a0839d06ae06f42ab88b5068a0b8421d875f0dfa47341ec8f908147085402f823b04be013404e866f0ff2264408e80ef0cba0d34052406d846e093401d4065801e01c4032866d0489019600b805f00e21ff4036829d0842088c045820f00ca027e26184c5116501961bd87b1008e12ac1a280c70ae210ec032808e80db011c00b805f0cde2cec046862104bd002e00b80710166002c123829d001e01c400b80b3001603c4129801700e202cc12387fd03ee07d400b805f00e20a74337849f02aa12ac11d81cf00da027c05f80a3021215b42ab88b522ae14a40ae410996220422036c05f039e0d5c14e866f093e055411d823d005201b442384fb022a047c13e816c823f047c29988cf1861047e1888357029209ec44c830b027104560a0813f099a0e0c7da834480db073c1ab8155053a19bc102899100da2b8c46781bf022a22cc0c1928c8167013402380858476092401d400b81e2002c0e7801700be01c43fe81f703ea0d5c2578085028a05a411282370052022c102811f027a04fc0598721083e13942b684f509e605945e940b3805205047e980b308ba22620b4c05f039e0d5c14e8261013a21443fc811d0c22159c13d81a91131051603887fd039e07dc1ab84af03ea005c122823b044a088c124803b0406047c946884d028a000c22488e2828b226433680b2823f22cc2b3890105762262080c08d026103c6005801700be01c40fb81f501e2094c123815504760a74026866f093e04040bf80a3023e091c0aa857316b9047e0e781f70939040602680710ffa073c1ab84af0ae600a41f8817d02020514265811e828b19bc1a08107a4b63e42080c4cd0dfa05a2078c01700be01c43fe81cf03ee0d5c07881070dca05140268047020105160fa81cf00e200a40c6871711d205ba083c0f103ee005c02f80710ffa073c1ab80850cce041c0a2804704062134459414580e2005c02f87fd039e07dc1ab8085020e03c40fa814502de06340268101847609240808130831b073c31d819b031903c6078822504c106360e7862b01d609243fc823a82df073c038829d06fe089412481ca828b199c00b805f00e2051410288b300a22134337822505390516333801700be01c43fe81cf03ee0d5c25785730116051413f801502fa103c337414580e2086400b808b00be0aa4336866f071601345b1817503721252083c1f50ae6073c02f85af0dda226427484fd09f24aac15e820500a2080c04585f5079e13c43374085839e005c02f849c8017073c00b805f00e21ff418e800b03ee021407c84370ccd002e0fb831d039e005c02f80710ffa0d5c04281f50136088c17f843704fa002c11d40858876202202fc5e50bbe022a00bc017010a017c0c882aa802f041c255819f002e021425783c7078a01c44788368820f1794042805f055611f40a1856d078e0f1403888f11e4e1ff410a8597093a156c2c681071c22161c0ba411589562322083c04d0ff2027c8ab406d8992132c459405f810a0f1c1e2807100da3edc038806d044e017c04283c7078a085408381150bca064208ac1d10585041e0368085078a0f1c0388215048e088c02f81910fce08dc08040959bee32f40838d6680db017c04283c7078a01c40368095028a070c2b786991e4e08f411d81550bca0134255925b0229055611e878f04750516360823c812b01c4036805f010a0e7c1e2823d0476013404a87f91eae070c36681b9189902560388094822b12742b24095926a08ea036c413082a06c202fc095010a0f0c1e383c500e2085410c805f0bd201b47e9870305c1017e04283c500e20f1c10a809500be01b6026817480bf01c404283c5078e0854793809500da045405f882100e2)))) (q (q (ReplayFast.packedGroup 6 0x169c000812b035214340178003020a031c0f087fd047a00ec0c880e901f2093c497403b800a00940de8613022a1274131898d063a20fc8ab87190a92228c456889f1ef6435401d400181f6180c30286010002097a01ac02f02ea1ed2000c005000200a408280750c5e06f2017c111006a013c0bf86eb005d00ee2bd8060806b05c40de402f81d6013c04f82828033049c096801902ea0194045402585b6024200cc005003207fc104820d094e00bc0468127024204b40f08899016e0c2c0ba80250cc10066002802f010e020404680a9024e0bd4090812d048a08ec0878109049e089407380290cde3ce404d8018805f049c0bb4027846e094401d40058cda15840138005006a00bc30780c300aa01bc045805d1fba078440d8441009604bc336805500ba00d4002802700de07843a3804b051211c44968f211e123c1473282650b9e036a02ec07d0cda0014037808b0ce201542b08911004e00d437785310b1a1a643058609011e108c39680a5012e017416b81e10425025e28983cc811f19b4002806f0116244401385310e06015401780c30c1e158401a818903c2055404b8251039604dc2d680a502a501f6336802703c20fda037c911004e01bc2ff807d0a4e163203ec66d0ac22444002874d06aa236a037c005004e244433680550ac2002c21183e9015a16340f086ef051200d41ce84711df601bc13280db1cd21a94138406f800a19b477d802705120fcc0d08ead1d5e391c31489a9038901562508511000a19b401780c3004e183c488803500de022c0cf80fd01f616340ac849d0cfa09040cc837d08820152037c02703c219b41fb80f10cda2444013800502b20d5424e4005804e0a2403e80a301920014037841b002e00d41f981b91c4a388409c88f70c52388a03ec09d00fa009c037841b028623ac047810c8193028c01381e100de240c20d803507e6043408981b91bc2376c6e981390b2a09341238ddd10ee358c2178dcc814701f401a82650121027601381e100de240c488841b081a00d40a2847707ee02742d2825b014603dc052400580fa009c144803507e61df40e287d10fae1f6c3e9898b10161e643f78005028a0994066400580de106c01a8005094223ac0d5400580fa009c0f0806f1206106c01a83f3021a023c0d580050b2a09a4127813906963bda047c911004e00d408d826512921c8c0b0400580de106c01381e107ee24440648017006a0fcc0d58595037607040dc86dd198a38e4101808f000a37a20d0cea31c8a3a9495185d311f901f6048802700de106c488807d08ee050c08d88eb036101f6037802700fa070420d810d089606bc0d084a1022606fa0e0c06f0836009c0f083f71222005c177858d0bde17f20dfc2d70642205403041af80de106c01381e107ee244401a809d03721d6c7028697014901f6037841b004e07841fb8911035e06ec04e807d073906ee078813d033506be309802700de106c488844b08ee050c08d88eb035d06c6179858505ed06be28682f305ee0b6c826409d8d3e0272025c69f009505660ac865c815302a432e411b823619720d5c69f074906a60ea865c834f1a7c0e141a585c60a4a053c0a70621068e34f92588343122c32e419f9fc219720cdc3350cb9026634f80988333264c32e41978aa20c420c9c311056a19720c8c8f50cb906361e8865c830f0d1c32e418390de19720c0c3110f0a19720bfc667062105f636f865c82ef0c443c1865c82eb0ccc32e4171862222c432e416f8e02197208bc1170cb905b60f7865c81bf037c1884169a23e0c42089c65d05c6044a04dc2e3013503e617180f882cf0c443b7865c81e71a7c079416592c20c420b1c2e304fd0576943831082af1a7c203414d97520c420a4c6950621051623c865c827f1dd432e413d8d9e197209cc6c70cb9047e362865c822b1b0c32e410f8d7e1972084c6bd0cb9041e347865c81fb1a1432e40fb8d161972078c61b0cb903a636a865c81cf197c32e40c78c3e197205ec6cb0cb902e6364865c81670c1c18840a58d3e1e1a04fc33d062101f603e8035013e0e92051c69904b603ec5888e52813f01bc20d85a7081a009c0f0871b12061ff404e85a504b6093407d80f70f0e026c479409d804e01bc20d858d009501f630f861b0d9e10e4013406f8cda1ed40134065841a0912021cca51afe0ebc6c1401d803a125a01ac043090e00d433680c70f69018e0ba8214809b06f40a640478a260f2a021c66d018e00be0c0842a8033362c77a8d4f1de602e47774013874203a4221401196220392005c01700be01c43fe8013086223ec0058071002e017c009825d04c61cd40328047003200440218245009a0e444c8802e8087005c11b80428023005c02f80130862002c39a806500e21ff412e82630032018c2b6806f002200540268051048a19b41c583bf07720e741ab807d259e027495584ff034205c204ec89904fe36f2037cfd307220e7446d406380e21ff4031806f1fa60e442ac839d0b7609b4013406f802e01c402682450cda0e2c1df873d0d01018e0388063009a0144122866d07160e744c885670f0e39542c6889880c73f4c1c8839d13220d5c3c386e30ee1006603887fd002e017c009843100ca018c00c801500de19bc035406f83120dea036c18900d70e74467401980ca002c03887fd002e017c009825d0862) (ReplayFast.packedGroup 6 0x8d40968ddd003204b400782351baa092c00c812d001608dc11a802d1b9a00d4689402d846a006409681231ac50066005804f046a0064016801700b62062016c00b009e08d4001802c8033002c027823500060064016c0271cd10066005804f046e08d43098017003200b41258033194233446498ccd006b00e403380d28067184c01980351a0235bc0658d72806b30b43cf87a113161e9c0698996805b013c7318cd51aee34dc01c8c2d1fd2034a00cc235024a085412b8ddc801708dc11a80030c26002c7238019005a0494031402d802e391466783af1a5e35c401687a90f46479200cc00b046a000c723812d1b9d002e11b800b0006351400c8c95025a346200cc00b046e000c6a280171a860ebc58980571a0a049468c400b8c26006401a819d004e002a01ac035002e024c0218d7f024a37e2021c093000e184c00c801700a60ebc0218125196d014e11b82351626329401dc125100d006601b8003006a001c04980830076048c00c403b9b02092473840358b9a04ea011c093027500660968d64800700ec0298019046a08dc011800f1d52350c72280030b9a00d40a38d7f024237e201ac2a10e7a3a9a011c019046e08d401d80230896000c0138d471c92338c081800710e1006601d80350032014c75180710896020402dc613244d006601d8053006a3a8c03882450896000c093805b0032027401e834d00f9016e001808c80a7000c1d5844b0c260db42a7404b80b6020a012c3f902750046289847d00a50006008800105d2065c1798011009603d4153807e80234a64000801105d20b34179401180960094190400180220002029c3990131000602582db000203d4483816b06460a9c319806102e603640a4400185b6012c001831f010a0c8440780611f16448c483814f0686000474d4011813e0044192808a802315d4024800301160c7418f815d05b6014c3778011029205940008fdd06d21c240b4409f81ea0c7c0454005800a30ea022c005008900060008005034d01de03b8000813b00142c7409b800a0e2a04cc0050b91025e0d18000801f00140074095800a2ee2047c00501320002045c2b30001022608c8000810f00144094085832a0002040c0e3000101f6002818480f30a6c000407581e60002039c801000101be476800080d30de40004065a492000202fd0c5000101760ab800080ab166c000405396b20002027c6a90001012e13280008093001441e404188a2000201ec463000100ee3598000806b1ab400040238d4e0002010c4670001007e30b8000803311b40004015814a0002001c001000a11ac41e40018122000c0578005000200840b8816f00d2006408b817d044a00543fc8049023622640d28e54803300140b78727031a01a40ba8001004217ac29080f10b79000e16d8005000215d40548003114622b444f8f7b21ce28c466c8b8502ea0c7405340038a16467400f80190006073437781e103ca226437a830b032606042af82f880071bbc05481e111321bd418580030155007e0b38005000215d405480f902fa045c05087f90082085412382490372025200cc50b0e290056002801f002a1fe2000c019027e0244000927f00460064104817d0252083c0b64023804618dc00c8023095a05b2011c0190ea200d401d803d00e2008c10a403d803200d4000813f1c4900ee0008091007632fc6fc834f1c4a384c05c8115040a3884711804b1bc900ee002814b0bbe00f4062866e804700040a5802304ae04d201ac36d000200d4072803b009e014c08f813d1c79014e47081391c65013e1b68613075e238409c8cc6807700041b680190076184c029403b800200d4072836d00321d4401d804f00a704fc470404f8002024405e813d1c76381493f82051bd6012e02c80888077332c09e8cc2806b000400c844b027e042a011c00500be081a009c5430025006600c8091030e02ba00dc50d0a3d0066002883d0002006430c801b026a0394230808c803703bc00cc01900361534048893306de008c06a8be110ae2bd2011c02308c2210a00cc01b0a9a0004075814d00320dbc58b802280330004075836b0c320064253813300824af41184023895a00042cf401b803605d40488245036a078494c818a803700d422783e30a9a0004058801b095a04a4011839710ae2164419882d08663d64201837106e618a401d804b00fd00ee1f1854d089e02c4000803501aa006c256802310b220b420186490b4e031405f80d71fba1bbc01290f4806b113c00080350075012e06e80010c9a21ec3cc87a30fe601e41358cb6807712b407240358fd62982017c00512c9006e22780e48033000430c815e8007157c0c04001805e00040ba810c8003000401780030b6216fc2db819a8003006408a800b00d2000200cc0190036000c10a8035010a031405f803b02ea21fa01dc215010a00bc793810708d2043c125825500a609ec07c802900e606da01ac01b025605f200dc1e1005d000e00c802f00063c9c00d8217033207b4913401b800600bc0ba808b02561ed2001c02f0006047417a80f10305000e00185a702124af2001c02f03c203c406387fd06ad000631b8175006a02fc062811d0c26169c000801b000a14340de857907760c741a188270e32228c456889f1ef643545188fb300c100062d38035017e031401481f5003200d408e80c5017e)) (q (ReplayFast.packedGroup 5 0x1040244007807a0122002c3270121000604880010092002400381b3000a00f4077801f002200547858fdb004d00460a78007800e01fa007c89901220b7403240098092005c002c0ef01fe14bc00282ad001e04cc00c8008801f012407780ff0a5e0014156800f0e5a040411b801103a6195406f80211769004607780ff07de003c08080870e5a08e406783ed002225bc372805c8023024407780ff001e04043968237019e0fb42a18541097a02cc185863f1131003e00280ef01fe14bc15684bd0d360052002c0ef01fe0fb41f78399000e0b440078011011a040402380c500e20014036804511320b841a8400f81de12f434d801502a500260038907018a02fc005836b0caa00a400980d6800f0124007803d0012001c01280e5023a160c0118447072a006c17940238122002400785830a1a007c33882f3106e228c186400f8012001c05880250732144c04683cf1232172c0628071012a4b3c08e84bd01fe19c405d83e10a82003c324802311820bcc04883270ead008e024836d106210141af82f2801f169c03586508013063c0a9818f0056063c0de808e800f009400380090201001e00380250012012401e82450cd208ec0018131001e009c7858e651aae364439e83d70045009e0d6809680130094077400780e2001c01280090092024400f803d041a0824755834f1db1001e0138025031e05440034027809200940c780e5007a013428992ce804b00040484019809200840724017807a0392006c0490a9a0f8c02a400b81da002c2a1847b20960722005c47b01da2d540e44007811a172a001c18b001a00642e6800b000e008c027823700061cf46ae8d5f002e3554125803f009634ea006c02500320a840064025803217340038023046e0034144829f051a34446a4814102c5003611b8007001600642e68003028e07643e887d313161fbc942800d004a093c1258d38804b0d2c133400d8b9a07643ec87a5028e013c6ac80171aa600fc006812d0d763272006c04f1a4d001e016801f046e002c0278019001a005c013802f0b9a092c0128c8f194600dc09d8007010500962e6876700621f643d2802500f60164681402f8c2632ac6c78c991a1a17840814027846e08d4309803a801b002c00c85cd009e000c016803314ee00dc3ec87a5001a00940138cf8801b002c0278003001a009c3e5400d80160064027803314ee1f5c3db85cd0276003401b80030bca00bc04d80510966009c6e3829f01a100ce11b8003004e3562016c01f0119006600c800f0016013c11b8235000600b47348d331cc2092c71f8033006a35d2019c003046a00b400c8121052900b600c800b009e) (q (ReplayFast.packedGroup 3 0x1c00a80ae800f001403f80250ab6003c0d9849b05e6002c0038008802b01bc42d88650a12007c014400187820002002c005004602ba002c005004a005c23d8005000e003c00a4017800e003c000801585e6002617b801300ed001600780250a2600ac15582f301120bdc00280190012004c01380171056146c0bd8395011a062c1e580710035003e01280e10eee0ba4475865b0e4a19a40ad86710c92453c3778007002a01cc06088910e06003a015c47d000100a61868090804f012403c8090804705e4048402180ea012200dc7530091006641b8090802f01a4024401580be0122009c3e3009100462a680488013) (ReplayFast.packedGroup 1 0x94004800105ee004c00380af00220084174800500fe03d4075800d05e60d0c79c857d10b220b44138111127e078400d808d044a000c05a801c8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32783 : (runProg 6 (evenMask 217) (s32783,get4 s32783 0) p32783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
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
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h27 h30 h60 h64 h76 h78 h84 h87 h88 h91 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1019 84),(R (R Z4990 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1966,Z6336,Z1966,Z1966⟩,⟨(R u113 Z2603 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3817,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1302 u91 91),(R Z5160 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2082,Z6680,Z2082,Z2082⟩,⟨(R Z2813 u23 23),Z7591,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z354,(R (R Z4090 u12 12) u76 76),Z354,Z354⟩,⟨(R Z1514 u94 94),Z5637,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2242,Z6886,Z2242,Z2242⟩,⟨(R u126 Z2990 126),Z7825,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4755 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1771,(R Z6056 u88 88),Z1771,Z1771⟩,⟨Z2478,(R Z7112 u88 88),Z2478,Z2478⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5022 u12 12) u76 76),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1988,Z6412,Z1988,Z1988⟩,⟨(R u84 Z2670 84),(R Z7379 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1325 30),Z5237,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2098,Z6733,Z2098,Z2098⟩,⟨Z2841,(R Z7668 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z384,(R Z4138 u78 78),Z384,Z384⟩,⟨Z1576,Z5757,Z1576,Z1576⟩,⟨(R u45 Z2308 45),(R Z6926 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u45 Z3119 45)⟩,⟨⟨Z755,Z4876,Z755,Z755⟩,⟨(R u107 Z1828 107),Z6144,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2500 49),(R Z7183 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5050 u12 12) u76 76),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2043,(R Z6456 u88 88),Z2043,Z2043⟩,⟨(R u113 Z2720 113),(R Z7410 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z277,Z3885,Z277,Z277⟩,⟨(R Z1358 u94 94),Z5306,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2179,(R Z6773 u16 16),Z2179,Z2179⟩,⟨Z2869,(R (R Z7684 u64 64) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z440 65),(R Z4338 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1614,Z5828,Z1614,Z1614⟩,⟨(R u109 Z2325 109),(R Z6974 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z828 u76 76),(R (R (R Z4916 u12 12) u76 76) u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1867,Z6220,Z1867,Z1867⟩,⟨(R u113 Z2520 113),Z7252,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5116 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2060,Z6548,Z2060,Z2060⟩,⟨(R u126 Z2774 126),Z7468,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z328,(R (R Z4056 u12 12) u76 76),Z328,Z328⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),Z5600,(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z6824 u88 88),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R u113 Z2921 113),Z7759,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4696,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1677 u88 88) u94 94),Z6006,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7037 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3242⟩,⟨⟨(R u84 Z920 84),(R (R (R Z4956 u12 12) u22 22) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1890,(R Z6276 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2552 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3601,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1029 84),(R (R Z5005 u12 12) u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1970,Z6352,Z1970,Z1970⟩,⟨(R u113 Z2613 113),(R Z7345 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z180,Z3823,Z180,Z180⟩,⟨Z1307,(R Z5173 u78 78),Z1307,Z1307⟩,⟨Z2086,Z6696,Z2086,Z2086⟩,⟨Z2819,(R Z7633 u88 88),Z2819,Z2819⟩⟩,⟨⟨Z360,(R (R Z4100 u12 12) u76 76),Z360,Z360⟩,⟨Z1518,Z5710,Z1518,Z1518⟩,⟨(R u43 Z2247 43),Z6893,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3037 107),Z7835,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u30 Z679 30),(R Z4800 u22 22),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1776,Z6080,Z1776,Z1776⟩,⟨Z2482,(R Z7136 u64 64),Z2482,Z2482⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R Z5028 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1994,Z6424,Z1994,Z1994⟩,⟨(R u49 Z2682 49),(R Z7384 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1336,Z5263,Z1336,Z1336⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6742,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R (R Z7672 u64 64) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z392,(R Z4156 u78 78),Z392,Z392⟩,⟨(R u27 Z1584 27),Z5769,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2312 45),(R Z6930 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z773,Z4885,Z773,Z773⟩,⟨Z1843,Z6160,Z1843,Z1843⟩,⟨(R u113 Z2508 113),Z7192,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1186 87),(R Z5063 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2048,(R Z6472 u88 88),Z2048,Z2048⟩,⟨Z2734,(R Z7431 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z292,(R Z3991 u22 22),Z292,Z292⟩,⟨(R u27 Z1365 27),(R Z5434 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2198,(R Z6777 u16 16),Z2198,Z2198⟩,⟨Z2877,Z7695,Z2877,Z2877⟩⟩,⟨⟨Z455,Z4430,Z455,Z455⟩,⟨(R u30 Z1626 30),Z5956,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2329,Z6990,Z2329,Z2329⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4924 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,(R Z6242 u16 16),Z1876,Z1876⟩,⟨(R u49 Z2524 49),(R Z7286 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z5126 u78 78),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2064,Z6608,Z2064,Z2064⟩,⟨(R u126 Z2778 126),Z7476,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z333,(R (R (R Z4064 u12 12) u22 22) u76 76),Z333,Z333⟩,⟨(R u30 Z1470 30),Z5607,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2229 107),Z6842,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),(R Z7765 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4734 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6016,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7062 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3255⟩,⟨⟨(R u84 Z924 84),(R (R (R Z4960 u12 12) u22 22) u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u109 Z1924 109),(R (R Z6289 u16 16) u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2556 113),(R Z7316 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5011 u12 12) u76 76),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1976,Z6384,Z1976,Z1976⟩,⟨Z2626,(R Z7354 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z194,Z3828,Z194,Z194⟩,⟨(R u30 Z1314 30),(R Z5183 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2090,(R Z6715 u16 16),Z2090,Z2090⟩,⟨(R u87 Z2823 87),(R Z7647 u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z369,(R (R Z4104 u12 12) u76 76),Z369,Z369⟩,⟨(R u30 Z1531 30),Z5733,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2270 107),Z6915,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7839 u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4830,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1781,(R Z6100 u64 64),Z1781,Z1781⟩,⟨Z2486,Z7158,Z2486,Z2486⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1093,(R (R Z5035 u12 12) u76 76),Z1093,Z1093⟩,⟨Z2008,Z6432,Z2008,Z2008⟩,⟨(R u49 Z2694 49),(R Z7388 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1343,Z5269,Z1343,Z1343⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6764 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R Z7676 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R Z402 u88 88),(R Z4176 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u87 Z1600 87),Z5778,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2316 109),Z6939,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z811,(R (R (R (R Z4906 u12 12) u22 22) u76 76) u78 78),Z811,Z811⟩,⟨Z1854,Z6182,Z1854,Z1854⟩,⟨(R u113 Z2512 113),(R Z7201 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1190 87),(R Z5067 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2052,(R Z6480 u88 88),Z2052,Z2052⟩,⟨(R (R Z2758 u22 22) u62 62),Z7438,(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩⟩,⟨⟨(R Z298 u78 78),Z4032,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u27 Z1384 27) u59 59),(R Z5457 u22 22),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨Z2203,Z6786,Z2203,Z2203⟩,⟨(R Z2888 u88 88),(R Z7722 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z478,Z4465,Z478,Z478⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5966 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z7016,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4929 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1881,(R Z6256 u16 16),Z1881,Z1881⟩,⟨(R u49 Z2528 49),(R Z7296 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u27 Z1255 27),(R Z5147 u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2068,(R Z6628 u64 64),Z2068,Z2068⟩,⟨Z2787,(R Z7506 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4078 u12 12) u76 76),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u30 Z1474 30),Z5611,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2234 107),(R Z6862 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u60 Z2949 60),Z7803,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4741 u12 12) u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1743,Z6034,Z1743,Z1743⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7070 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3262⟩,⟨⟨Z936,(R (R Z4980 u12 12) u76 76),Z936,Z936⟩,⟨Z1939,Z6298,Z1939,Z1939⟩,⟨Z2575,(R Z7324 u16 16),Z2575,Z2575⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5015 u12 12) u76 76),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1984,(R Z6402 u88 88),Z1984,Z1984⟩,⟨(R Z2651 u20 20),(R Z7371 u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u1 Z211 1),Z3842,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u30 Z1320 30),(R Z5211 u22 22),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2094,Z6724,Z2094,Z2094⟩,⟨(R u87 Z2832 87),(R (R Z7651 u64 64) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4120 u12 12) u76 76),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R u30 (R Z1544 u22 22) 30) u62 62),Z5746,(R (R u30 (R Z1544 u22 22) 30) u62 62),(R (R u30 (R Z1544 u22 22) 30) u62 62)⟩,⟨(R u45 Z2300 45),(R (R Z6920 u16 16) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R Z7847 u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨Z750,Z4854,Z750,Z750⟩,⟨(R u107 Z1815 107),Z6118,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2495 49),(R (R Z7176 u16 16) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,(R (R Z5042 u12 12) u76 76),Z1140,Z1140⟩,⟨Z2021,Z6442,Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R Z7392 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z269,Z3881,Z269,Z269⟩,⟨Z1353,Z5273,Z1353,Z1353⟩,⟨Z2175,(R Z6768 u16 16),Z2175,Z2175⟩,⟨(R Z2865 u64 64),(R Z7680 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z406,Z4251,Z406,Z406⟩,⟨(R u87 Z1607 87),Z5797,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2321 109),Z6951,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 Z3186 126)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R (R Z4912 u12 12) u76 76) u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1862,Z6204,Z1862,Z1862⟩,⟨(R u113 Z2516 113),Z7240,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1194 87),(R (R Z5089 u22 22) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2056,(R (R Z6492 u64 64) u88 88),Z2056,Z2056⟩,⟨(R u126 Z2768 126),Z7451,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z305,(R (R (R Z4052 u12 12) u76 76) u78 78),Z305,Z305⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z5484 u22 22),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u43 Z2212 43),Z6812,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2892 u88 88),Z7754,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4570,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1670,Z5980,Z1670,Z1670⟩,⟨(R u109 Z2357 109),Z7024,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3237 u59 59)⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R Z4933 u12 12) u76 76),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1886,(R Z6268 u16 16),Z1886,Z1886⟩,⟨(R u49 Z2532 49),(R Z7302 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3811,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1287,(R Z5152 u78 78),Z1287,Z1287⟩,⟨Z2078,Z6664,Z2078,Z2078⟩,⟨(R Z2809 u23 23),(R Z7563 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4082 u12 12) u76 76),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1504,Z5621,Z1504,Z1504⟩,⟨(R u107 Z2238 107),Z6871,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z2978 126),(R Z7816 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4746 u12 12) u76 76),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1756,Z6044,Z1756,Z1756⟩,⟨(R Z2457 u16 16),(R Z7081 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u84 Z972 84),(R (R Z4984 u12 12) u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1956,Z6320,Z1956,Z1956⟩,⟨(R u49 Z2587 49),(R (R Z7336 u16 16) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1023 84),(R (R Z5002 u12 12) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1967,Z6340,Z1967,Z1967⟩,⟨(R u113 Z2604 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z174,Z3818,Z174,Z174⟩,⟨(R Z1304 u91 91),(R Z5161 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2083,Z6684,Z2083,Z2083⟩,⟨Z2815,(R Z7596 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z356,(R (R Z4092 u12 12) u76 76),Z356,Z356⟩,⟨(R Z1515 u94 94),Z5638,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2243 43),Z6887,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z2991 126),(R Z7826 u64 64),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4763 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1772,Z6070,Z1772,Z1772⟩,⟨Z2479,(R Z7113 u88 88),Z2479,Z2479⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1070 87),(R (R Z5023 u12 12) u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1990,Z6418,Z1990,Z1990⟩,⟨(R u84 Z2673 84),(R Z7380 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1326 30),Z5238,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2099,Z6734,Z2099,Z2099⟩,⟨Z2843,(R Z7669 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z386,(R Z4140 u78 78),Z386,Z386⟩,⟨(R u27 Z1578 27),Z5761,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2309 45),(R Z6927 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z758,Z4878,Z758,Z758⟩,⟨Z1833,Z6148,Z1833,Z1833⟩,⟨(R u49 Z2505 49),(R Z7186 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1146 u94 94),(R (R Z5053 u12 12) u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2044,(R Z6464 u88 88),Z2044,Z2044⟩,⟨(R u113 Z2725 113),(R Z7422 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z283,Z3886,Z283,Z283⟩,⟨(R Z1359 u94 94),Z5309,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2195,(R Z6774 u16 16),Z2195,Z2195⟩,⟨Z2871,(R (R Z7686 u64 64) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z443 65),(R Z4352 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u87 Z1618 87),Z5843,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2326 109),(R Z6975 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R (R Z4917 u12 12) u76 76) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1870,Z6226,Z1870,Z1870⟩,⟨(R u113 Z2521 113),Z7255,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5117 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2061,Z6560,Z2061,Z2061⟩,⟨(R u126 Z2775 126),Z7471,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u87 Z329 87),(R (R (R Z4061 u12 12) u22 22) u76 76),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1466,Z5601,Z1466,Z1466⟩,⟨(R u107 Z2226 107),(R Z6826 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),Z7760,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4708,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6007,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2382,(R Z7053 u16 16),Z2382,Z2382⟩,Z3244⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4957 u12 12) u22 22) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u45 Z1892 45),(R Z6278 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2553 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3602,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1030 84),(R (R Z5006 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1972,(R Z6356 u88 88),Z1972,Z1972⟩,⟨(R u113 Z2614 113),(R Z7347 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3825,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u30 Z1308 30),(R Z5174 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2087,(R Z6700 u64 64),Z2087,Z2087⟩,⟨(R u87 Z2820 87),(R Z7638 u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z363,(R (R Z4101 u12 12) u76 76),Z363,Z363⟩,⟨(R u30 Z1520 30),Z5712,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6895,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u107 Z3042 107),(R Z7836 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4805 u22 22),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1778,Z6084,Z1778,Z1778⟩,⟨Z2483,(R Z7151 u64 64),Z2483,Z2483⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨Z1077,(R (R Z5030 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1995,Z6426,Z1995,Z1995⟩,⟨(R u49 Z2686 49),(R Z7385 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3862,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1337,Z5264,Z1337,Z1337⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6745,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R Z7673 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z394,(R Z4160 u78 78),Z394,Z394⟩,⟨(R u27 Z1585 27),Z5770,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2313 109),(R (R Z6931 u16 16) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z774,Z4894,Z774,Z774⟩,⟨Z1849,(R Z6168 u64 64),Z1849,Z1849⟩,⟨(R u113 Z2509 113),Z7194,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1187 87),(R Z5064 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2049,(R Z6474 u88 88),Z2049,Z2049⟩,⟨Z2737,(R (R Z7433 u64 64) u88 88),Z2737,Z2737⟩⟩,⟨⟨(R Z294 u78 78),Z3997,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u27 Z1371 27),(R Z5438 u22 22),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2199,(R (R Z6778 u16 16) u64 64),Z2199,Z2199⟩,⟨Z2878,(R Z7696 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z459,Z4432,Z459,Z459⟩,⟨(R u30 Z1627 30),Z5960,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2330 45),Z6995,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4926 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1877,(R Z6244 u16 16),Z1877,Z1877⟩,⟨(R u49 Z2525 49),(R Z7292 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R Z5138 u78 78),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z2065,Z6612,Z2065,Z2065⟩,⟨Z2779,Z7477,Z2779,Z2779⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4070 u12 12) u76 76),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 Z1471 30),Z5608,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2230 107),Z6856,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),Z7797,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R (R Z4736 u12 12) u22 22) u76 76),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6020,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7064 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3258⟩,⟨⟨Z926,(R (R (R Z4961 u12 12) u22 22) u76 76),Z926,Z926⟩,⟨(R u109 Z1925 109),(R (R Z6291 u16 16) u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2557 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5012 u12 12) u76 76),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1981,Z6388,Z1981,Z1981⟩,⟨Z2628,(R Z7355 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1317,(R Z5186 u78 78),Z1317,Z1317⟩,⟨Z2091,Z6716,Z2091,Z2091⟩,⟨(R u87 Z2828 87),(R Z7648 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z372,(R (R Z4106 u12 12) u76 76),Z372,Z372⟩,⟨(R u30 (R Z1540 u22 22) 30),Z5737,(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u107 Z2273 107),(R Z6917 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z7841 u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4831,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1782,(R Z6106 u16 16),Z1782,Z1782⟩,⟨(R u49 Z2490 49),Z7164,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,(R (R Z5036 u12 12) u76 76),Z1127,Z1127⟩,⟨Z2017,Z6434,Z2017,Z2017⟩,⟨(R u49 Z2700 49),(R Z7389 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z258,Z3868,Z258,Z258⟩,⟨Z1347,Z5270,Z1347,Z1347⟩,⟨Z2155,(R Z6765 u16 16),Z2155,Z2155⟩,⟨Z2859,(R (R Z7677 u64 64) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z403 u88 88),(R Z4186 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1601,Z5779,Z1601,Z1601⟩,⟨(R u109 Z2317 109),Z6940,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z812,(R (R (R Z4908 u12 12) u76 76) u78 78),Z812,Z812⟩,⟨Z1856,Z6184,Z1856,Z1856⟩,⟨(R u113 Z2513 113),(R Z7227 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1191 87),(R Z5068 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2053,(R Z6482 u88 88),Z2053,Z2053⟩,⟨(R (R Z2759 u22 22) u62 62),Z7442,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R Z299 u78 78),Z4036,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u27 Z1385 27) u59 59),(R Z5459 u22 22),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨Z2204,Z6787,Z2204,Z2204⟩,⟨(R Z2889 u88 88),(R Z7729 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z484,Z4467,Z484,Z484⟩,⟨Z1657,Z5972,Z1657,Z1657⟩,⟨(R u45 Z2336 45),Z7019,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4930 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1882,(R Z6262 u16 16),Z1882,Z1882⟩,⟨(R u49 Z2529 49),(R Z7299 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1258 27),(R Z5149 u78 78),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2069,Z6640,Z2069,Z2069⟩,⟨Z2789,(R (R Z7511 u64 64) u88 88),Z2789,Z2789⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4079 u12 12) u76 76),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u30 Z1475 30),Z5616,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2235 107),Z6863,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u60 Z2960 60),(R Z7807 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z618,(R (R Z4743 u12 12) u76 76),Z618,Z618⟩,⟨Z1744,Z6036,Z1744,Z1744⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7075,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3263⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z4981 u12 12) u76 76),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1943,Z6300,Z1943,Z1943⟩,⟨(R u49 Z2576 49),(R Z7326 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1062,(R (R Z5016 u12 12) u76 76),Z1062,Z1062⟩,⟨Z1985,(R Z6404 u88 88),Z1985,Z1985⟩,⟨(R u84 Z2661 84),(R Z7372 u16 16),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1321,(R Z5213 u22 22),Z1321,Z1321⟩,⟨Z2095,Z6725,Z2095,Z2095⟩,⟨(R u87 Z2833 87),(R Z7661 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z380,(R Z4122 u78 78),Z380,Z380⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u62 62),Z5749,(R (R u30 (R Z1545 u22 22) 30) u62 62),(R (R u30 (R Z1545 u22 22) 30) u62 62)⟩,⟨(R u45 Z2301 45),(R Z6922 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7848 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z751,Z4858,Z751,Z751⟩,⟨(R u107 Z1818 107),Z6120,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2496 49),(R Z7177 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5043 u12 12) u76 76),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2022,Z6444,Z2022,Z2022⟩,⟨(R u113 Z2714 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3882,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1354 u94 94),Z5276,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2176,(R Z6769 u16 16),Z2176,Z2176⟩,⟨(R Z2866 u64 64),(R (R Z7681 u64 64) u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4252,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1608,Z5798,Z1608,Z1608⟩,⟨(R u109 Z2322 109),(R Z6958 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 Z3189 126)⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R (R Z4913 u12 12) u76 76) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1863,Z6208,Z1863,Z1863⟩,⟨(R u113 Z2517 113),Z7242,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5091 u22 22) u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2057,Z6508,Z2057,Z2057⟩,⟨(R u126 Z2769 126),(R Z7452 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z309,(R (R Z4053 u12 12) u76 76),Z309,Z309⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z5494 u22 22),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u43 Z2214 43),(R Z6821 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2893,Z7755,Z2893,Z2893⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4572,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z5984 u88 88),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7025,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3238⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z4936 u12 12) u76 76),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1887,(R Z6270 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2549 113),(R Z7303 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3496⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3813,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1290,(R Z5153 u78 78),Z1290,Z1290⟩,⟨Z2079,Z6674,Z2079,Z2079⟩,⟨(R Z2810 u23 23),(R Z7565 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4083 u12 12) u76 76),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1509,Z5628,Z1509,Z1509⟩,⟨(R u107 Z2239 107),Z6872,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z2979 126),Z7819,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4747 u12 12) u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1768,Z6048,Z1768,Z1768⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7108 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3299⟩,⟨⟨(R u87 Z981 87),(R (R Z4985 u12 12) u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1962,Z6328,Z1962,Z1962⟩,⟨(R u49 Z2588 49),(R (R Z7337 u16 16) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3598,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1024 84),(R (R Z5003 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1968,(R Z6348 u64 64),Z1968,Z1968⟩,⟨(R u113 Z2605 113),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3820,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1305,(R Z5165 u78 78),Z1305,Z1305⟩,⟨Z2084,Z6690,Z2084,Z2084⟩,⟨(R u87 Z2817 87),(R Z7611 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z357,(R (R Z4096 u12 12) u76 76),Z357,Z357⟩,⟨(R Z1516 u94 94),Z5642,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2244 43),(R Z6889 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2992,Z7833,Z2992,Z2992⟩⟩,⟨⟨(R u109 Z664 109),(R Z4767 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1774,Z6072,Z1774,Z1774⟩,⟨Z2480,(R (R Z7117 u64 64) u88 88),Z2480,Z2480⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1071 87),(R (R Z5024 u12 12) u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1991,Z6420,Z1991,Z1991⟩,⟨(R Z2675 u124 124),(R (R Z7382 u16 16) u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3859,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1327,Z5241,Z1327,Z1327⟩,⟨Z2100,(R Z6736 u88 88),Z2100,Z2100⟩,⟨Z2844,(R Z7670 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z388,(R Z4146 u78 78),Z388,Z388⟩,⟨(R u27 Z1579 27),Z5763,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2310 45),(R Z6928 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z762,Z4879,Z762,Z762⟩,⟨Z1837,Z6152,Z1837,Z1837⟩,⟨(R u113 Z2506 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5058 u22 22) u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2046,(R Z6466 u88 88),Z2046,Z2046⟩,⟨(R u113 Z2726 113),(R Z7427 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z285,(R (R Z3976 u12 12) u76 76),Z285,Z285⟩,⟨(R u27 Z1361 27),(R Z5432 u22 22),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2196,(R Z6775 u16 16),Z2196,Z2196⟩,⟨Z2872,Z7691,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),(R Z4355 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1621 u91 91),Z5865,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2327 109),(R Z6976 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1874,(R Z6236 u16 16),Z1874,Z1874⟩,⟨Z2522,(R Z7256 u64 64),Z2522,Z2522⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1221,(R Z5118 u78 78),Z1221,Z1221⟩,⟨Z2062,Z6562,Z2062,Z2062⟩,⟨Z2776,Z7474,Z2776,Z2776⟩⟩,⟨⟨Z331,(R (R (R Z4062 u12 12) u22 22) u76 76),Z331,Z331⟩,⟨(R u30 Z1467 30),Z5602,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2227 107),Z6829,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),(R Z7762 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4720,Z512,Z512⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6008,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7056 u16 16) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3246⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4958 u12 12) u22 22) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u45 Z1898 45),(R Z6280 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2554 113),(R Z7313 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1031 84),(R (R Z5007 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1973,Z6376,Z1973,Z1973⟩,⟨(R u113 Z2616 113),(R Z7351 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3826,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u30 Z1312 30),(R Z5177 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2088,(R Z6708 u64 64),Z2088,Z2088⟩,⟨Z2821,(R (R Z7642 u64 64) u88 88),Z2821,Z2821⟩⟩,⟨⟨Z365,(R (R Z4102 u12 12) u76 76),Z365,Z365⟩,⟨(R u30 Z1522 30),Z5716,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6898,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R (R Z3047 u91 91) u124 124),Z7837,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4827,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1779,Z6092,Z1779,Z1779⟩,⟨Z2484,Z7153,Z2484,Z2484⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1082 87),(R (R Z5031 u12 12) u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1996,Z6428,Z1996,Z1996⟩,⟨(R u49 Z2688 49),(R Z7386 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,Z5267,Z1341,Z1341⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6748 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R Z7674 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z397,(R Z4170 u78 78),Z397,Z397⟩,⟨Z1588,Z5773,Z1588,Z1588⟩,⟨(R u109 Z2314 109),Z6932,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z775,Z4897,Z775,Z775⟩,⟨Z1850,(R Z6170 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2510 113),Z7196,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1188 87),(R Z5065 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2050,(R Z6476 u88 88),Z2050,Z2050⟩,⟨(R (R Z2756 u22 22) u62 62),Z7434,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R Z295 u78 78),Z4006,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u27 Z1374 27),(R Z5439 u22 22),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2201,Z6779,Z2201,Z2201⟩,⟨Z2880,Z7710,Z2880,Z2880⟩⟩,⟨⟨Z466,Z4452,Z466,Z466⟩,⟨Z1630,Z5964,Z1630,Z1630⟩,⟨(R u45 Z2331 45),(R Z7000 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4927 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,(R (R Z6246 u16 16) u88 88),Z1879,Z1879⟩,⟨(R u49 Z2526 49),(R Z7293 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1227 u20 20) u22 22),(R Z5142 u78 78),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2066,Z6620,Z2066,Z2066⟩,⟨(R u126 Z2780 126),(R Z7478 u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z335,(R (R Z4072 u12 12) u76 76),Z335,Z335⟩,⟨(R u30 Z1472 30),Z5609,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2232 107),Z6857,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,Z7798,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4738 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,Z6024,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7067 u16 16) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3260⟩,⟨⟨Z927,(R (R (R Z4962 u12 12) u22 22) u76 76),Z927,Z927⟩,⟨(R u109 Z1930 109),(R (R Z6292 u16 16) u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2558 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5013 u12 12) u76 76),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1982,Z6392,Z1982,Z1982⟩,⟨(R u60 Z2633 60),(R Z7356 u16 16),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1318 30),(R Z5189 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2092,(R Z6719 u88 88),Z2092,Z2092⟩,⟨Z2830,(R Z7649 u88 88),Z2830,Z2830⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4108 u12 12) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),Z5742,(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,⟨(R u45 Z2298 45),(R Z6918 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),Z7843,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4834,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1784,(R Z6108 u16 16),Z1784,Z1784⟩,⟨(R u49 Z2491 49),(R Z7173 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3683,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,(R (R Z5038 u12 12) u76 76),Z1128,Z1128⟩,⟨Z2018,Z6438,Z2018,Z2018⟩,⟨(R u113 Z2708 113),(R Z7390 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,⟨Z1348,Z5271,Z1348,Z1348⟩,⟨Z2173,(R Z6766 u16 16),Z2173,Z2173⟩,⟨(R Z2861 u64 64),(R Z7678 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4188 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1602,Z5782,Z1602,Z1602⟩,⟨(R u109 Z2319 109),Z6941,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z813,(R (R (R Z4910 u12 12) u76 76) u78 78),Z813,Z813⟩,⟨Z1858,(R Z6188 u88 88),Z1858,Z1858⟩,⟨(R u113 Z2514 113),(R Z7228 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3399⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u87 Z1192 87),(R Z5069 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2054,(R Z6484 u88 88),Z2054,Z2054⟩,⟨(R (R Z2760 u22 22) u62 62),(R Z7443 u64 64),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨Z300,Z4048,Z300,Z300⟩,⟨(R (R u27 Z1386 27) u59 59),(R Z5460 u22 22),(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨Z2206,Z6790,Z2206,Z2206⟩,⟨(R Z2890 u88 88),(R Z7732 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z495,Z4536,Z495,Z495⟩,⟨Z1658,Z5976,Z1658,Z1658⟩,⟨(R u45 Z2338 45),(R Z7021 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z883,(R (R Z4931 u12 12) u76 76),Z883,Z883⟩,⟨Z1884,(R Z6264 u16 16),Z1884,Z1884⟩,⟨(R u49 Z2530 49),(R Z7300 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3491⟩⟩,⟨⟨⟨Z139,Z3800,Z139,Z139⟩,⟨Z1279,(R Z5150 u78 78),Z1279,Z1279⟩,⟨Z2076,Z6648,Z2076,Z2076⟩,⟨Z2793,Z7525,Z2793,Z2793⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4080 u12 12) u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1492,Z5617,Z1492,Z1492⟩,⟨(R u107 Z2236 107),Z6869,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 Z2962 60),(R Z7811 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4744 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1754,(R Z6038 u16 16),Z1754,Z1754⟩,⟨Z2435,Z7076,Z2435,Z2435⟩,(R u126 Z3292 126)⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R (R Z4982 u12 12) u76 76),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1949,(R Z6304 u88 88),Z1949,Z1949⟩,⟨(R u49 Z2578 49),(R (R Z7333 u16 16) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5017 u12 12) u76 76),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1986,Z6406,Z1986,Z1986⟩,⟨(R u84 Z2664 84),(R (R Z7376 u16 16) u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,(R Z5217 u22 22),Z1322,Z1322⟩,⟨Z2096,Z6728,Z2096,Z2096⟩,⟨Z2834,(R (R Z7666 u64 64) u88 88),Z2834,Z2834⟩⟩,⟨⟨Z381,(R Z4124 u78 78),Z381,Z381⟩,⟨Z1572,Z5754,Z1572,Z1572⟩,⟨(R u45 Z2306 45),(R Z6924 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3105,(R Z7850 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z752,Z4861,Z752,Z752⟩,⟨(R u107 Z1819 107),(R Z6124 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2497 49),(R Z7178 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5046 u12 12) u76 76),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2032,(R Z6446 u64 64),Z2032,Z2032⟩,⟨(R u113 Z2718 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3883,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1355 u94 94),Z5297,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2177,(R Z6771 u16 16),Z2177,Z2177⟩,⟨Z2867,(R Z7682 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z434 65),(R Z4318 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1612 87),Z5818,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2323 109),(R Z6970 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R (R Z4914 u12 12) u76 76) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1864,Z6214,Z1864,Z1864⟩,⟨(R u113 Z2518 113),Z7246,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5097 u22 22) u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2058,Z6524,Z2058,Z2058⟩,⟨(R u126 Z2771 126),Z7466,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z318,(R (R Z4054 u12 12) u76 76),Z318,Z318⟩,⟨(R u60 Z1426 60),(R Z5502 u22 22),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2216 43),(R Z6822 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2902 49),Z7756,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4588,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1673 u88 88) u94 94),Z6000,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u109 Z2360 109),(R Z7026 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3239⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4953 u12 12) u22 22) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1888,(R Z6272 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2550 113),(R Z7304 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3814,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1299,(R Z5156 u78 78),Z1299,Z1299⟩,⟨Z2080,Z6676,Z2080,Z2080⟩,⟨(R Z2811 u23 23),(R (R Z7577 u64 64) u88 88),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z348,(R (R Z4084 u12 12) u76 76),Z348,Z348⟩,⟨Z1510,Z5631,Z1510,Z1510⟩,⟨(R u107 Z2240 107),(R Z6873 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2982,Z7820,Z2982,Z2982⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4750 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1769,Z6050,Z1769,Z1769⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7110 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3300⟩,⟨⟨(R u84 Z1017 84),(R (R Z4986 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1964,Z6330,Z1964,Z1964⟩,⟨(R u49 Z2591 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3599,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1025 84),(R (R Z5004 u12 12) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1969,Z6350,Z1969,Z1969⟩,⟨(R u113 Z2612 113),(R Z7343 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3821,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1306 u91 91),(R Z5167 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2085,Z6692,Z2085,Z2085⟩,⟨Z2818,(R Z7622 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z359,(R (R Z4098 u12 12) u76 76),Z359,Z359⟩,⟨(R Z1517 u94 94),Z5649,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6891,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R Z2996 u124 124),Z7834,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z665 u78 78),Z4773,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1775,Z6076,Z1775,Z1775⟩,⟨Z2481,Z7131,Z2481,Z2481⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1072 87),(R (R Z5025 u12 12) u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1993,Z6422,Z1993,Z1993⟩,⟨Z2681,(R Z7383 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1335,Z5258,Z1335,Z1335⟩,⟨Z2101,Z6740,Z2101,Z2101⟩,⟨Z2846,(R Z7671 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z390,(R Z4152 u78 78),Z390,Z390⟩,⟨Z1582,Z5764,Z1582,Z1582⟩,⟨(R u45 Z2311 45),(R Z6929 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z772,Z4884,Z772,Z772⟩,⟨Z1840,Z6156,Z1840,Z1840⟩,⟨(R u113 Z2507 113),Z7191,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1185 87),(R Z5062 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2047,(R Z6468 u88 88),Z2047,Z2047⟩,⟨Z2731,(R Z7428 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z289,(R Z3980 u78 78),Z289,Z289⟩,⟨(R u27 Z1362 27),(R Z5433 u22 22),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2197,(R Z6776 u16 16),Z2197,Z2197⟩,⟨Z2874,Z7692,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z449 65),(R Z4368 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1625,(R Z5950 u64 64),Z1625,Z1625⟩,⟨(R u109 Z2328 109),(R Z6979 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4922 u12 12) u22 22) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1875,(R Z6240 u16 16),Z1875,Z1875⟩,⟨(R u49 Z2523 49),Z7280,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R Z5123 u78 78),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z2063,Z6604,Z2063,Z2063⟩,⟨(R u126 Z2777 126),Z7475,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u87 Z332 87),(R (R (R Z4063 u12 12) u22 22) u76 76),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u30 Z1468 30),Z5604,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2228 107),Z6833,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2930 113),Z7763,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6012,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7060 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3252⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4959 u12 12) u22 22) u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u109 Z1918 109),(R Z6284 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2555 113),(R Z7314 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1035 84),(R (R Z5008 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1975,Z6380,Z1975,Z1975⟩,⟨(R u113 Z2617 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3827,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u30 Z1313 30),(R Z5182 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2089,Z6713,Z2089,Z2089⟩,⟨(R u87 Z2822 87),(R Z7646 u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z366,(R (R Z4103 u12 12) u76 76),Z366,Z366⟩,⟨(R u30 Z1525 30),Z5719,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2269 107),(R Z6900 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u60 Z3067 60),Z7838,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z724,Z4828,Z724,Z724⟩,⟨Z1780,Z6096,Z1780,Z1780⟩,⟨Z2485,Z7155,Z2485,Z2485⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1083 87),(R (R Z5032 u12 12) u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2006,Z6430,Z2006,Z2006⟩,⟨(R u49 Z2692 49),(R (R Z7387 u16 16) u64 64),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z244,Z3864,Z244,Z244⟩,⟨Z1342,Z5268,Z1342,Z1342⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6758,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R Z7675 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R Z400 u88 88),(R Z4172 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u27 Z1591 27),Z5774,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2315 109),(R Z6934 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z776,(R (R (R Z4904 u12 12) u76 76) u78 78),Z776,Z776⟩,⟨Z1853,(R Z6172 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2511 113),Z7200,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1189 87),(R Z5066 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2051,(R Z6478 u88 88),Z2051,Z2051⟩,⟨(R Z2757 u22 22),Z7436,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z297 u78 78),Z4012,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R u27 Z1383 27) u59 59),(R Z5442 u22 22),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨Z2202,(R Z6781 u88 88),Z2202,Z2202⟩,⟨Z2883,(R Z7711 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z477,Z4455,Z477,Z477⟩,⟨(R u30 Z1636 30),(R Z5965 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2333 45),(R Z7015 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4928 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1880,(R (R Z6248 u16 16) u88 88),Z1880,Z1880⟩,⟨(R u49 Z2527 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R Z5143 u78 78),Z1254,Z1254⟩,⟨Z2067,(R Z6626 u64 64),Z2067,Z2067⟩,⟨Z2783,(R Z7488 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4077 u12 12) u76 76),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u30 Z1473 30),Z5610,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2233 107),Z6858,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,(R Z7802 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4740 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1742,Z6032,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7068,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3261⟩,⟨⟨Z934,(R (R (R Z4965 u12 12) u22 22) u76 76),Z934,Z934⟩,⟨(R u109 Z1931 109),Z6296,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2574,(R Z7321 u16 16),Z2574,Z2574⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5014 u12 12) u76 76),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1983,(R Z6400 u64 64),Z1983,Z1983⟩,⟨(R u60 Z2645 60),(R (R Z7361 u16 16) u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3831,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1319 30),(R Z5209 u22 22),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2093,Z6723,Z2093,Z2093⟩,⟨(R u87 Z2831 87),(R Z7650 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4118 u12 12) u76 76),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R u30 (R Z1543 u22 22) 30) u62 62),Z5743,(R (R u30 (R Z1543 u22 22) 30) u62 62),(R (R u30 (R Z1543 u22 22) 30) u62 62)⟩,⟨(R u45 Z2299 45),(R Z6919 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 (R Z3076 u59 59) 60),(R Z7845 u64 64),(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨(R Z749 u16 16),Z4837,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),Z6112,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2492 49),(R Z7174 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,(R (R Z5041 u12 12) u76 76),Z1131,Z1131⟩,⟨Z2020,Z6440,Z2020,Z2020⟩,⟨(R u113 Z2712 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3880,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1349,Z5272,Z1349,Z1349⟩,⟨Z2174,(R (R Z6767 u16 16) u88 88),Z2174,Z2174⟩,⟨(R Z2864 u64 64),(R Z7679 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z405 u88 88),Z4214,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u87 Z1606 87),Z5792,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2320 109),Z6943,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u126 Z3185 126)⟩,⟨⟨Z823,(R (R (R Z4911 u12 12) u76 76) u78 78),Z823,Z823⟩,⟨Z1859,Z6194,Z1859,Z1859⟩,⟨(R u113 Z2515 113),Z7238,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1193 87),(R Z5072 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2055,(R Z6488 u88 88),Z2055,Z2055⟩,⟨(R u126 Z2762 126),Z7445,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z302,(R (R (R Z4050 u12 12) u76 76) u78 78),Z302,Z302⟩,⟨Z1413,(R Z5463 u22 22),Z1413,Z1413⟩,⟨(R u43 Z2210 43),Z6800,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2891 u88 88),Z7746,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z505,Z4538,Z505,Z505⟩,⟨Z1661,Z5978,Z1661,Z1661⟩,⟨(R u109 Z2356 109),Z7022,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R Z4932 u12 12) u76 76),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1885,(R Z6266 u16 16),Z1885,Z1885⟩,⟨(R u49 Z2531 49),(R Z7301 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3493⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨Z1286,(R Z5151 u78 78),Z1286,Z1286⟩,⟨Z2077,Z6660,Z2077,Z2077⟩,⟨Z2795,(R Z7530 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z344,(R (R Z4081 u12 12) u76 76),Z344,Z344⟩,⟨Z1503,Z5618,Z1503,Z1503⟩,⟨(R u107 Z2237 107),Z6870,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2971 u62 62),(R Z7814 u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4745 u12 12) u76 76),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1755,(R Z6040 u16 16),Z1755,Z1755⟩,⟨(R Z2456 u64 64),Z7079,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R (R Z4983 u12 12) u76 76),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1955,Z6312,Z1955,Z1955⟩,⟨(R u49 Z2579 49),(R (R Z7335 u16 16) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z5020 u12 12) u76 76),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1987,Z6410,Z1987,Z1987⟩,⟨(R u84 Z2667 84),(R Z7377 u16 16),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1324 30),(R Z5218 u22 22),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2097,(R Z6732 u16 16),Z2097,Z2097⟩,⟨Z2840,(R Z7667 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z383,(R (R Z4130 u22 22) u78 78),Z383,Z383⟩,⟨(R u27 Z1573 27),Z5756,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2307 45),(R Z6925 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u45 Z3117 45)⟩,⟨⟨Z753,Z4863,Z753,Z753⟩,⟨(R u107 Z1827 107),Z6140,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2499 49),(R Z7182 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1144 u88 88),(R (R Z5047 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2038,(R Z6452 u88 88),Z2038,Z2038⟩,⟨(R u113 Z2719 113),Z7405,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,Z3884,Z276,Z276⟩,⟨(R Z1356 u94 94),Z5302,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2178,(R Z6772 u16 16),Z2178,Z2178⟩,⟨Z2868,(R Z7683 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z437 65),(R Z4326 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1613 87),Z5819,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2324 109),(R Z6972 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 Z3196 126)⟩,⟨⟨(R Z827 u78 78),(R (R (R Z4915 u12 12) u76 76) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1866,Z6216,Z1866,Z1866⟩,⟨(R u113 Z2519 113),(R Z7247 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5101 u22 22) u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2059,(R Z6532 u64 64),Z2059,Z2059⟩,⟨Z2773,(R Z7467 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R Z324 u23 23),(R (R Z4055 u12 12) u76 76),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u84 Z1450 84),Z5599,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u43 Z2223 43),(R Z6823 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2911 49),(R Z7758 u64 64),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z509 u76 76),Z4620,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1675 u88 88) u94 94),Z6005,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7035 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3241⟩,⟨⟨(R Z908 u22 22),(R (R (R Z4955 u12 12) u22 22) u76 76),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1889,(R Z6274 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2551 113),(R Z7305 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3816,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1301 u91 91),(R Z5158 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2081,Z6678,Z2081,Z2081⟩,⟨(R Z2812 u23 23),(R Z7587 u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z353,(R (R Z4088 u12 12) u76 76),Z353,Z353⟩,⟨(R Z1513 u94 94),Z5634,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2241 107),(R Z6885 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z2989 126),(R Z7822 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4751 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1770,Z6052,Z1770,Z1770⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7111 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u84 Z1018 84),(R (R Z4987 u12 12) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1965,Z6332,Z1965,Z1965⟩,⟨(R u113 Z2602 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32783 ok32783)
