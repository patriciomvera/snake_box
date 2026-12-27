import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s17697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449582) (lf 57349) (lf 57349)) (node (lf 1499191) (lf 1044931881579905060) (lf 1499191) (lf 1499191)) (lf 1007691) (lf 3293443)) (node (node (lf 5167489029) (lf 138552290541646) (lf 5167489029) (lf 5167489029)) (lf 35738356146207) (lf 16577798375) (lf 3375445)) (node (node (lf 12550627467) (lf 9298113886230101524552) (lf 12550627467) (lf 12550627467)) (lf 119311039013061) (lf 130307497500845) (lf 13086752814)) (node (node (lf 101716168319113) (lf 6936723444023752441864) (lf 101716168319113) (lf 101716168319113)) (lf 62128917192781) (lf 1135043461982863572) (lf 837769590141796382))) (node (node (node (lf 1597587) (lf 138546787123246) (lf 1597587) (lf 1597587)) (node (lf 9076626847213796245654) (lf 8560226090190170095654) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389402717) (lf 3408159)) (node (node (lf 1006739465) (lf 1080963973643763766) (lf 1006739465) (lf 1006739465)) (lf 1564854) (lf 136904835915977) (lf 3211625)) (node (node (lf 1400995) (lf 116009885581324) (lf 1400995) (lf 1400995)) (lf 15772278987) (lf 131957436268774) (lf 16644333688)) (node (node (lf 837764100167843978) (lf 7231979435594699227144) (lf 837764100167843978) (lf 837764100167843978)) (lf 1728707) (lf 13872496543863466164312) (lf 1135019264605519902))) (node (node (node (lf 13221666949) (lf 109963645616186) (lf 13221666949) (lf 13221666949)) (node (lf 34638576115755) (lf 1071961176730878014) (lf 34638576115755) (lf 34638576115755)) (lf 1990887) (lf 3162411)) (node (node (lf 14295408787) (lf 102261024358458) (lf 14295408787) (lf 14295408787)) (lf 117111747322053) (lf 1925227) (lf 3252619)) (node (node (lf 88858040197222780681601030) (lf 950357389318963242) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 130306155323589) (lf 132507192074417) (lf 927851487487967304)) (node (node (lf 97318390292645) (lf 846770192460890124) (lf 97318390292645) (lf 97318390292645)) (lf 974937) (lf 16846315707) (lf 138549740404776))) (node (node (node (lf 4899282953) (lf 112163608428616) (lf 4899282953) (lf 4899282953)) (node (lf 68723839311931) (lf 8781695117560772362300) (lf 68723839311931) (lf 68723839311931)) (lf 15906709733) (lf 3547567)) (node (node (lf 12416376981) (lf 1117004865827602496) (lf 12416376981) (lf 12416376981)) (lf 13490512007) (lf 68727060930605) (lf 13086605342)) (node (node (lf 31338833174537) (lf 1062972120223285308) (lf 31338833174537) (lf 31338833174537)) (lf 8781650092566125297862) (lf 16577896691) (lf 100059182383134)) (node (node (lf 132503030833321) (lf 7674692289463813898254) (lf 132503030833321) (lf 132503030833321)) (lf 6510288981) (lf 210014909087806) (lf 9150485875051465343020)))) (node (node (node (node (lf 1106053) (lf 954863182198259758) (lf 1106053) (lf 1106053)) (node (lf 31339772698647) (lf 7674701308757696561188) (lf 31339772698647) (lf 31339772698647)) (lf 1827019) (lf 3178761)) (node (node (lf 2080497675) (lf 138552693194836) (lf 2080497675) (lf 2080497675)) (lf 34638576148511) (lf 16577781927) (lf 3424599)) (node (node (lf 17044242358287) (lf 1080976068271931468) (lf 17044242358287) (lf 17044242358287)) (lf 128107132035209) (lf 8855504637150434525356) (lf 13087752250)) (node (node (lf 128105521225897) (lf 882802293115224072) (lf 128105521225897) (lf 128105521225897)) (lf 6510223433) (lf 2023543) (lf 109955995140126))) (node (node (node (lf 1409359877) (lf 1135020364117164078) (lf 1409359877) (lf 1409359877)) (node (lf 66524816023607) (lf 1062946280492073002) (lf 66524816023607) (lf 66524816023607)) (lf 1585320401323098192) (lf 3522847)) (node (node (lf 149538950201356) (lf 9298059833138968330294) (lf 149538950201356) (lf 149538950201356)) (lf 175926223028280) (lf 132506789388489) (lf 3244397)) (node (node (lf 10773348923201055662114) (lf 116012436029452) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 59928551710789) (lf 1974385) (lf 954863187500105782)) (node (node (lf 1053944578863022218) (lf 8781505937789120135176) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 64327135043605) (lf 16712114409) (lf 1135039055815114782))) (node (node (node (lf 2617319431) (lf 12483035194) (lf 2617319431) (lf 2617319431)) (node (lf 103916399648939) (lf 1062963873080770640) (lf 103916399648939) (lf 103916399648939)) (lf 1990851) (lf 3162419)) (node (node (lf 14295408773) (lf 900822186498523194) (lf 14295408773) (lf 14295408773)) (lf 125908377247941) (lf 16040960235) (lf 3506553)) (node (node (lf 100616656707719) (lf 950367284923760682) (lf 100616656707719) (lf 100616656707719)) (lf 129756131049668) (lf 16175177961) (lf 1135017070347386952)) (node (node (lf 130304007577765) (lf 114361021104140) (lf 130304007577765) (lf 130304007577765)) (lf 974871) (lf 68727329366077) (lf 9150539916047970631720))) (node (node (node (lf 11342520453) (lf 131954818023496) (lf 11342520453) (lf 11342520453)) (node (lf 1423205656064114732) (lf 8560172060188781084734) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 16443613413) (lf 3260741)) (node (node (lf 1777813) (lf 1117005965339246656) (lf 1777813) (lf 1777813)) (lf 1646665) (lf 110016382146554406048989228) (lf 109964249595934)) (node (node (lf 57728185999397) (lf 1044951125986181200) (lf 57728185999397) (lf 57728185999397)) (lf 8781650092016033906830) (lf 9224480056519836713138) (lf 116553870065694)) (node (node (lf 16107577512) (lf 7674728318260832927758) (lf 16107577512) (lf 16107577512)) (lf 8120967257) (lf 16913465584) (lf 7822347323339725979692)))) (node (node (node (node (lf 1597573) (lf 900822184887795758) (lf 1597573) (lf 1597573)) (node (lf 101717107957911) (lf 7674728330355460833316) (lf 101717107957911) (lf 101717107957911)) (lf 2056403) (lf 3293453)) (node (node (lf 5301985295) (lf 136355548954736) (lf 5301985295) (lf 5301985295)) (lf 4228341791) (lf 66528037642313) (lf 3408225)) (node (node (lf 1288063580369010702) (lf 1117009263874277460) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 8560262138234951729288) (lf 7584211023) (lf 13691543628)) (node (node (lf 90067113590792198824411146) (lf 8781451894593591590920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 132505178595533) (lf 16712130803) (lf 6442975262))) (node (node (node (lf 4630618117) (lf 12214337590) (lf 4630618117) (lf 4630618117)) (node (lf 12416639145) (lf 936849889374634040) (lf 12416639145) (lf 12416639145)) (lf 843877) (lf 3260709)) (node (node (lf 3422724115) (lf 9298086854736732602422) (lf 3422724115) (lf 3422724115)) (lf 1630403) (lf 136905372803273) (lf 3375473)) (node (node (lf 95119098552453) (lf 1071972719321268238) (lf 95119098552453) (lf 95119098552453)) (lf 59928551661581) (lf 62129722695761) (lf 1080971125435793466)) (node (node (lf 59926403964965) (lf 8781587002582412951560) (lf 59926403964965) (lf 59926403964965)) (lf 134704738771141) (lf 9187586568371679461560) (lf 927833887449923624))) (node (node (node (lf 10134610055) (lf 13422362688) (lf 10134610055) (lf 10134610055)) (node (lf 138001528610987) (lf 8707709980683172020280) (lf 138001528610987) (lf 138001528610987)) (lf 7852597349) (lf 3178813)) (node (node (lf 2080563207) (lf 9150512904345811009594) (lf 2080563207) (lf 2080563207)) (lf 8412634141899923931268) (lf 16846282987) (lf 3416479)) (node (node (lf 819747502366670982) (lf 1071972721200316458) (lf 819747502366670982) (lf 819747502366670982)) (lf 12322785372643846045710) (lf 132507057660081) (lf 1135023665269669972)) (node (node (lf 1062952877965025444) (lf 936853181466918924) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1777815) (lf 16980599029) (lf 11543248940))) (node (node (node (lf 900812293645844612) (lf 116561923440716) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16980091053) (lf 8781587035567761784900) (lf 16980091053) (lf 16980091053)) (lf 16443547813) (lf 3457353)) (node (node (lf 1269787) (lf 1117009263874179136) (lf 1269787) (lf 1269787)) (lf 57730333745221) (lf 139104127639757) (lf 138549404860446)) (node (node (lf 101716168335525) (lf 792711608869699592) (lf 101716168335525) (lf 101716168335525)) (lf 5436465229) (lf 13724936103172250566740) (lf 13422362654)) (node (node (lf 11289920813158002606098) (lf 792724804888477732) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1777877) (lf 16913465584) (lf 524334)))) (node (node (node (node (lf 1597575) (lf 116553870213166) (lf 1597575) (lf 1597575)) (node (lf 105015642841239) (lf 6936804525309719674918) (lf 105015642841239) (lf 105015642841239)) (lf 2056347) (lf 3178773)) (node (node (lf 113259295359110) (lf 837769592691966006) (lf 113259295359110) (lf 113259295359110)) (lf 4228243487) (lf 108807456308923179341512744) (lf 3514795)) (node (node (lf 352291) (lf 936823494854443016) (lf 352291) (lf 352291)) (lf 5302231115) (lf 7449731119) (lf 786467)) (node (node (lf 102815948431499) (lf 8781478916191355863048) (lf 102815948431499) (lf 102815948431499)) (lf 131955422773448) (lf 16577781943) (lf 1080973869248479262))) (node (node (node (lf 10000343173) (lf 12214599734) (lf 10000343173) (lf 10000343173)) (node (lf 1531963) (lf 1062952877964492860) (lf 1531963) (lf 1531963)) (lf 1925349) (lf 3211559)) (node (node (lf 1220629) (lf 1135007169977778230) (lf 1220629) (lf 1220629)) (lf 46734412128261) (lf 9150666052579048063144) (lf 3178869)) (node (node (lf 8412490009117514285188) (lf 122607359000612) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 100344827939109294114947084) (lf 1657386792662138960) (lf 13087014976)) (node (node (lf 33538124849165) (lf 96768029392908) (lf 33538124849165) (lf 33538124849165)) (lf 1098997070630109332) (lf 1007675) (lf 112161460944936))) (node (node (node (lf 13356032135) (lf 786496) (lf 13356032135) (lf 13356032135)) (node (lf 9224227824150619963546) (lf 8560226102284798001212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7315693605) (lf 3375425)) (node (node (lf 1499287) (lf 1080973869248479296) (lf 1499287) (lf 1499287)) (lf 5302198343) (lf 15772246187) (lf 3441023)) (node (node (lf 1384489) (lf 116012436815952) (lf 1384489) (lf 1384489)) (lf 131405666967695) (lf 16174948529) (lf 954855485616750622)) (node (node (lf 61027123585067) (lf 936856480001851404) (lf 61027123585067) (lf 61027123585067)) (lf 2023647) (lf 139104664527037) (lf 11543511084))) (node (node (node (lf 13624270987) (lf 138552156323916) (lf 13624270987) (lf 13624270987)) (lf 35738356244511) (lf 7047274567) (lf 3359055)) (node (node (lf 1269907) (lf 918844281589432392) (lf 1269907) (lf 1269907)) (lf 99135164195684672269221896) (lf 139104396091597) (lf 376867)) (node (node (lf 128104984289447) (lf 6789140484234552836104) (lf 128104984289447) (lf 128104984289447)) (lf 6510223439) (lf 139104933028053) (lf 786462)) (node (node (lf 1089973376620322978) (lf 8707628904894762926116) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 761931) (lf 3227907) (lf 14227767342))))) (node (node (node (node (node (lf 90119) (lf 837769590141796398) (lf 90119) (lf 90119)) (node (lf 34638441930803) (lf 1062946280089419812) (lf 34638441930803) (lf 34638441930803)) (lf 614427) (lf 3326211)) (node (node (lf 5167751181) (lf 14227865684) (lf 5167751181) (lf 5167751181)) (lf 4362592303) (lf 15638257863) (lf 3391829)) (node (node (lf 1269909) (lf 1080973869248675912) (lf 1269909) (lf 1269909)) (lf 128107132035269) (lf 139104127393965) (lf 138549404860462)) (node (node (lf 128105521160357) (lf 7674593206973476683784) (lf 128105521160357) (lf 128105521160357)) (lf 6510223437) (lf 1117027414004498644) (lf 100059853537310))) (node (node (node (lf 7158066364012550996100) (lf 1135017065582231598) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076653869361651826838) (lf 846773498377895978) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6241820749) (lf 3440927)) (node (node (lf 5435940877) (lf 1116992771199598646) (lf 5435940877) (lf 5435940877)) (lf 35738356260921) (lf 136904835915945) (lf 3342697)) (node (node (lf 1466531) (lf 14161412108) (lf 1466531) (lf 1466531)) (lf 13893197963) (lf 1080995317913796814) (lf 16644595832)) (node (node (lf 1053944578930204834) (lf 7674701293364533772296) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1990867) (lf 13872496543863466033208) (lf 954876376337989662))) (node (node (node (lf 13221798021) (lf 112162668904506) (lf 13221798021) (lf 13221798021)) (node (lf 105016045559987) (lf 936856486444400708) (lf 105016045559987) (lf 105016045559987)) (lf 1892547) (lf 3195179)) (node (node (lf 14295408787) (lf 1116994970222854202) (lf 14295408787) (lf 14295408787)) (lf 125907840344261) (lf 7449976939) (lf 3375481)) (node (node (lf 88859811120685952419553314) (lf 950360687853895722) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 1062963875027697860) (lf 16175194321) (lf 109957605818403)) (node (node (lf 130304007577771) (lf 1062942977795899404) (lf 130304007577771) (lf 130304007577771)) (lf 729111) (lf 16846250171) (lf 819747497601056808))) (node (node (node (lf 9740205152082650513412) (lf 113263120072776) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 68723570860077) (lf 8781713131959281877052) (lf 68723570860077) (lf 68723570860077)) (lf 16443580645) (lf 3178821)) (node (node (lf 1237129) (lf 954876376337989696) (lf 1237129) (lf 1237129)) (lf 15503843527) (lf 62129722466349) (lf 1335326)) (node (node (lf 57728185999399) (lf 950373883335802942) (lf 57728185999399) (lf 57728185999399)) (lf 8191291231262545068174) (lf 16846332147) (lf 102258474074142)) (node (node (lf 11879678120) (lf 8707709957593427836942) (lf 11879678120) (lf 11879678120)) (lf 5973385289) (lf 210014640652350) (lf 7600977387255553949740)))) (node (node (node (node (lf 1138821) (lf 1116992771199516718) (lf 1138821) (lf 1138821)) (node (lf 65424767508519) (lf 8560145024297365651492) (lf 65424767508519) (lf 65424767508519)) (lf 2056415) (lf 3293449)) (node (node (lf 2080497671) (lf 16107044960) (lf 2080497671) (lf 2080497671)) (lf 4228341815) (lf 15503777959) (lf 3391835)) (node (node (lf 34636696870927) (lf 8855392031758801862734) (lf 34636696870927) (lf 34636696870927)) (lf 8560262142083443769540) (lf 9298240007368015970476) (lf 1335360)) (node (node (lf 128104984289417) (lf 936845488643768328) (lf 128104984289417) (lf 128104984289417)) (lf 7583965257) (lf 991351) (lf 112155286831134))) (node (node (node (lf 2483101701) (lf 116554675683374) (lf 2483101701) (lf 2483101701)) (node (lf 66524279136297) (lf 8707664936990316838954) (lf 66524279136297) (lf 66524279136297)) (lf 193520556802136) (lf 3178789)) (node (node (lf 149538950201352) (lf 7822347328837284118582) (lf 149538950201352) (lf 149538950201352)) (lf 565315) (lf 136904835899593) (lf 3309933)) (node (node (lf 88255274378863047984037892) (lf 130856044576780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 59928820162629) (lf 62129856946281) (lf 954870335600754742)) (node (node (lf 1417261) (lf 7674728314962298044424) (lf 1417261) (lf 1417261)) (lf 102762974726248130400632900) (lf 16712114393) (lf 94569274638376))) (node (node (node (lf 2617368583) (lf 131953878499386) (lf 2617368583) (lf 2617368583)) (node (lf 105015911276715) (lf 1071971072335528016) (lf 105015911276715) (lf 105015911276715)) (lf 8929278100447367282850) (lf 3195187)) (node (node (lf 14295408773) (lf 9298059835337991585850) (lf 14295408773) (lf 14295408773)) (lf 117111747289221) (lf 16846266603) (lf 3187075)) (node (node (lf 127005875314855) (lf 950373881993625642) (lf 127005875314855) (lf 127005875314855)) (lf 129756332400836) (lf 132507057856689) (lf 927853686511222860)) (node (node (lf 846773498580123812) (lf 127555160834060) (lf 846773498580123812) (lf 846773498580123812)) (lf 12618104419557378146326) (lf 14020088513050675347548) (lf 11543101484))) (node (node (node (lf 13490004101) (lf 136352864600136) (lf 13490004101) (lf 13490004101)) (node (lf 12685107373) (lf 8560226103384309628990) (lf 12685107373) (lf 12685107373)) (lf 15906676933) (lf 3293509)) (node (node (lf 12416360585) (lf 1135020364117164096) (lf 12416360585) (lf 12416360585)) (lf 57729259987013) (lf 110016824868412175078228012) (lf 112163272884254)) (node (node (lf 57727112224777) (lf 1062965524495695952) (lf 57727112224777) (lf 57727112224777)) (lf 1712209) (lf 2007157) (lf 12214255646)) (node (node (lf 131953275011240) (lf 8560226076996030562318) (lf 131953275011240) (lf 131953275011240)) (lf 8120901705) (lf 2064632) (lf 9150666019036560490540)))) (node (node (node (node (lf 1138823) (lf 954865381221548078) (lf 1138823) (lf 1138823)) (node (lf 105015777091751) (lf 8560226089090658467876) (lf 105015777091751) (lf 105015777091751)) (lf 1728667) (lf 3375377)) (node (node (lf 43433863667727) (lf 138554572243056) (lf 43433863667727) (lf 43433863667727)) (lf 34638307647519) (lf 62129453998121) (lf 3440993)) (node (node (lf 1288063580368977934) (lf 950352988990685192) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 8560262142083443769480) (lf 7584210991) (lf 13690830915)) (node (node (lf 90068884478223274941366282) (lf 6936804508817045258248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 132505178595529) (lf 16712130791) (lf 136347495432222))) (node (node (node (lf 2483200005) (lf 112162400469046) (lf 2483200005) (lf 2483200005)) (node (lf 136901614297257) (lf 1044936280431722552) (lf 136901614297257) (lf 136901614297257)) (lf 942183) (lf 3309861)) (node (node (lf 12013707411) (lf 954863183003811894) (lf 12013707411) (lf 12013707411)) (lf 1663171) (lf 132506789159081) (lf 3457393)) (node (node (lf 125905692598437) (lf 950352989795991572) (lf 125905692598437) (lf 125905692598437)) (lf 100344827939109294114947140) (lf 13577312605488510992464) (lf 112163272884288)) (node (node (lf 33538124898317) (lf 9002947931467330224136) (lf 33538124898317) (lf 33538124898317)) (lf 134704470204565) (lf 2056315) (lf 1080956277062221864))) (node (node (node (lf 11208351879) (lf 13690830912) (lf 11208351879) (lf 11208351879)) (node (lf 7010609527555859234970) (lf 7674701321951836094524) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7047258181) (lf 3244349)) (node (node (lf 3691241495) (lf 954865382027067450) (lf 3691241495) (lf 3691241495)) (lf 8412670170696942895236) (lf 16040943819) (lf 3359103)) (node (node (lf 1035927981128999074) (lf 1098994318964588586) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 12322920481182758551566) (lf 16175145169) (lf 1135023667417153620)) (node (node (lf 34637770743847) (lf 1044939574134423564) (lf 34637770743847) (lf 34637770743847)) (lf 1728711) (lf 16980599021) (lf 112161729380396))) (node (node (node (lf 2885787659) (lf 13690994764) (lf 2885787659) (lf 2885787659)) (lf 138551150198956) (lf 15369543845) (lf 3391821)) (node (node (lf 2080595987) (lf 1135023662652096576) (lf 2080595987) (lf 2080595987)) (lf 57729259970569) (lf 139104127639725) (lf 138551552344094)) (node (node (lf 128104447402149) (lf 7674485120582419595272) (lf 128104447402149) (lf 128104447402149)) (lf 53331750412361) (lf 139104933028083) (lf 13690830878)) (node (node (lf 102816619585683) (lf 6936723459416915230756) (lf 102816619585683) (lf 102816619585683)) (lf 16711885001) (lf 3162371) (lf 13422362670)))) (node (node (node (node (lf 1204363) (lf 6442975278) (lf 1204363) (lf 1204363)) (node (lf 135802505322675) (lf 8560136018197622521894) (lf 135802505322675) (lf 135802505322675)) (lf 1126021966727823514) (lf 3195157)) (node (node (lf 13825597578) (lf 927841584031465526) (lf 13825597578) (lf 13825597578)) (lf 12819316918) (lf 108807751456828358694338600) (lf 3539297)) (node (node (lf 417827) (lf 950373879711924232) (lf 417827) (lf 417827)) (lf 13893214411) (lf 132507192090831) (lf 1335392)) (node (node (lf 129205167038635) (lf 7674692286165279014920) (lf 129205167038635) (lf 129205167038635)) (lf 131955422757064) (lf 1117028513516142774) (lf 1135017065582231582))) (node (node (node (lf 11074084997) (lf 136351656640566) (lf 11074084997) (lf 11074084997)) (node (lf 34638710399027) (lf 936853187909517374) (lf 34638710399027) (lf 34638710399027)) (lf 1990885) (lf 3227943)) (node (node (lf 151734014066692) (lf 900822184887844922) (lf 151734014066692) (lf 151734014066692)) (lf 97926681079912863791333380) (lf 8855486620552901755048) (lf 3195253)) (node (node (lf 1026913085091496068) (lf 950352991003951142) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 100344827939109294114897932) (lf 1657386792527921232) (lf 136352529055808)) (node (node (lf 59927477723173) (lf 846766893925957644) (lf 59927477723173) (lf 59927477723173)) (lf 1098995421161226388) (lf 16980599027) (lf 113260972589096))) (node (node (node (lf 7305658333200028598407) (lf 16107044928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9224218816401005428890) (lf 8707800054874742849596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 7852564549) (lf 3440961)) (node (node (lf 12282159251) (lf 1117002666804314176) (lf 12282159251) (lf 12282159251)) (lf 98531217785703672605851654) (lf 9224444023324234301610) (lf 3473791)) (node (node (lf 31338833174565) (lf 127557510234216) (lf 31338833174565) (lf 31338833174565)) (lf 113813078204559) (lf 1990771) (lf 11543085086)) (node (node (lf 34637770711055) (lf 7674584203072756809742) (lf 34637770711055) (lf 34637770711055)) (lf 2023623) (lf 1139548161054703804) (lf 138550008840236))) (node (node (node (lf 11476885643) (lf 116562057658446) (lf 11476885643) (lf 11476885643)) (lf 4362592315) (lf 7047274535) (lf 3408207)) (node (node (lf 1269899) (lf 9150512912042392404040) (lf 1269899) (lf 1269899)) (lf 99135754527527676485877768) (lf 139104396091565) (lf 1335342)) (node (node (lf 101716705222821) (lf 6936714436824497684488) (lf 101716705222821) (lf 101716705222821)) (lf 7583965263) (lf 136905641205973) (lf 16107044894)) (node (node (lf 1089971177395601554) (lf 828759099465728036) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1007709) (lf 3252619) (lf 786478))))) (node (node (node (node (node (lf 155655) (lf 100059853537326) (lf 155655) (lf 155655)) (node (lf 31339772796967) (lf 6936804524210208047140) (lf 31339772796967) (lf 31339772796967)) (lf 1007643) (lf 3350935)) (node (node (lf 9887797121270128132100) (lf 131955623329876) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 4362592287) (lf 15638257831) (lf 3473749)) (node (node (lf 1548437) (lf 1117002666804510792) (lf 1548437) (lf 1548437)) (lf 114912455598217) (lf 9298240007368016167116) (lf 138551552344110)) (node (node (lf 128104447385737) (lf 7674611221371986198536) (lf 128104447385737) (lf 128104447385737)) (lf 7583965261) (lf 1135041812513980628) (lf 102258876825630))) (node (node (node (lf 1089541) (lf 954876376337989678) (lf 1089541) (lf 1089541)) (node (lf 1515577) (lf 855780697632653354) (lf 1515577) (lf 1515577)) (lf 8389369933) (lf 3473695)) (node (node (lf 5435940873) (lf 1135007169977516086) (lf 5435940873) (lf 5435940873)) (lf 1441187619047702584) (lf 128108608430249) (lf 3178861)) (node (node (lf 1351717) (lf 14966718476) (lf 1351717) (lf 1351717)) (lf 8634004080183119200394) (lf 131957436268750) (lf 16912769148)) (node (node (lf 1053936882281627786) (lf 8560145008904202862600) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1728659) (lf 13872496543862660726840) (lf 1080980466318344222))) (node (node (node (lf 882795696851320965) (lf 113262180548666) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 105016045559979) (lf 1044942877501489220) (lf 105016045559979) (lf 105016045559979)) (lf 1990891) (lf 3244331)) (node (node (lf 1220741) (lf 7600959380553625829434) (lf 1220741) (lf 1220741)) (lf 112713432342661) (lf 7315742763) (lf 3424633)) (node (node (lf 88859811084653856798556166) (lf 950362886877184042) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114362968260804) (lf 16175194289) (lf 109957605818435)) (node (node (lf 130303739125925) (lf 103365904662540) (lf 130303739125925) (lf 130303739125925)) (lf 974919) (lf 1135045111048913082) (lf 8855364989270316662824))) (node (node (node (lf 11342520455) (lf 116561655005256) (lf 11342520455) (lf 11342520455)) (node (lf 68723839311917) (lf 9003074060844199149628) (lf 68723839311917) (lf 68723839311917)) (lf 15638241477) (lf 3195205)) (node (node (lf 1220745) (lf 113256140750912) (lf 1220745) (lf 1220745)) (lf 13893165191) (lf 68726792233005) (lf 1597470)) (node (node (lf 57727112241161) (lf 950373883738456132) (lf 57727112241161) (lf 57727112241161)) (lf 8781650092566125297806) (lf 16443662515) (lf 4295344158)) (node (node (lf 131953275011240) (lf 7674701296663068655630) (lf 131953275011240) (lf 131953275011240)) (lf 8120901717) (lf 1720442135784570942) (lf 7822338316140471222316)))) (node (node (node (node (lf 1204357) (lf 1135007169977434158) (lf 1204357) (lf 1204357)) (node (lf 105015777091763) (lf 8707718976887310499876) (lf 105015777091763) (lf 105015777091763)) (lf 1826971) (lf 3178765)) (node (node (lf 3154370575) (lf 16643981408) (lf 3154370575) (lf 3154370575)) (lf 34638576082975) (lf 9076870068535266164902) (lf 3318163)) (node (node (lf 1288046537603203086) (lf 9150539936938691559502) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 7969930299079227113608) (lf 9298240007367613317292) (lf 13423108168)) (node (node (lf 8560118005452542083208) (lf 1044931879700856840) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7584096337) (lf 8121147447) (lf 113254932676638))) (node (node (node (lf 1409392645) (lf 1080980466318344238) (lf 1409392645) (lf 1409392645)) (node (lf 66524816023593) (lf 8707709972986590625834) (lf 66524816023593) (lf 66524816023593)) (lf 193520556802128) (lf 3195173)) (node (node (lf 149538950184968) (lf 927841585239539766) (lf 149538950184968) (lf 149538950184968)) (lf 581699) (lf 136904835899561) (lf 3342701)) (node (node (lf 10773348921001831055364) (lf 950352989393338382) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 44535388872717) (lf 62129856946257) (lf 1135007172595253302)) (node (node (lf 33538124898341) (lf 8560226073697495678984) (lf 33538124898341) (lf 33538124898341)) (lf 102762089264516544363790356) (lf 16712114361) (lf 11274666024))) (node (node (node (lf 9597689991) (lf 136351925076026) (lf 9597689991) (lf 9597689991)) (node (lf 138001528610995) (lf 8707709977384637136946) (lf 138001528610995) (lf 138001528610995)) (lf 1876069) (lf 3227955)) (node (node (lf 1237015) (lf 7822338323837052616762) (lf 1237015) (lf 1237015)) (lf 8412670172896167502018) (lf 15906726091) (lf 3219847)) (node (node (lf 127004935774343) (lf 1044951123436044330) (lf 127004935774343) (lf 127004935774343)) (lf 1695823) (lf 16175177937) (lf 1135020368882270286)) (node (node (lf 1062952877965025450) (lf 129754184122380) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 1777875) (lf 14020088513050675216444) (lf 918828887084220460))) (node (node (node (lf 110512261111941) (lf 138551887888456) (lf 110512261111941) (lf 110512261111941)) (node (lf 139100906021037) (lf 8707800055974254477374) (lf 139100906021037) (lf 139100906021037)) (lf 15906676901) (lf 3342663)) (node (node (lf 1515657) (lf 116554675683392) (lf 1515657) (lf 1515657)) (lf 57729796874309) (lf 132507057873101) (lf 116561319460894)) (node (node (lf 57728185999369) (lf 96766150148104) (lf 57728185999369) (lf 57728185999369)) (lf 53331750412365) (lf 68727597867093) (lf 12482723870)) (node (node (lf 11289668611578869858322) (lf 8781587005880947834894) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 14564368585) (lf 2064624) (lf 12214255662)))) (node (node (node (node (lf 1204359) (lf 109955995140142) (lf 1204359) (lf 1204359)) (node (lf 101717107859607) (lf 936845490657034278) (lf 101717107859607) (lf 101717107859607)) (lf 2056395) (lf 3457297)) (node (node (lf 9597698182) (lf 138555109113976) (lf 9597698182) (lf 9597698182)) (lf 4228309039) (lf 66527500509225) (lf 3473761)) (node (node (lf 303139) (lf 116010289004552) (lf 303139) (lf 303139)) (lf 8560262142083443753096) (lf 62129856700463) (lf 13826023502)) (node (node (lf 90068884532266470469812234) (lf 7674674271766769500168) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 132505178579145) (lf 16712130743) (lf 954873077803057182))) (node (node (node (lf 4630683653) (lf 113261912113206) (lf 4630683653) (lf 4630683653)) (node (lf 16711622839) (lf 855787295105073212) (lf 16711622839) (lf 16711622839)) (lf 106994141370981130044981282) (lf 3326245)) (node (node (lf 12013723795) (lf 9298113876334496874550) (lf 12013723795) (lf 12013723795)) (lf 1613893) (lf 136904835670185) (lf 3482023)) (node (node (lf 774711505958748292) (lf 950352990869733412) (lf 774711505958748292) (lf 774711505958748292)) (lf 100344237589254090412032012) (lf 13577312605488510992464) (lf 116559171977280)) (node (node (lf 59927477723179) (lf 96766552817676) (lf 59927477723179) (lf 59927477723179)) (lf 1098997070630109380) (lf 1024123) (lf 102265856147496))) (node (node (node (lf 13355835527) (lf 13825065024) (lf 13355835527) (lf 13355835527)) (node (lf 9224227824150620029098) (lf 8707718990081450033212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7047258149) (lf 3277117)) (node (node (lf 1237139) (lf 927851479636181056) (lf 1237139) (lf 1237139)) (lf 8412670172895966150788) (lf 16040943787) (lf 3383707)) (node (node (lf 1035920284480454790) (lf 116011094638652) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12322920481182758518798) (lf 16175145137) (lf 1135039060579942512)) (node (node (lf 25841409253391) (lf 1062953972912341004) (lf 25841409253391) (lf 25841409253391)) (lf 2023635) (lf 16980549869) (lf 113261241024556))) (node (node (node (lf 10403045515) (lf 131955086458956) (lf 10403045515) (lf 10403045515)) (lf 1564735) (lf 1892455) (lf 3457357)) (node (node (lf 2080595979) (lf 136347495694400) (lf 2080595979) (lf 2080595979)) (lf 57729796874249) (lf 130307900154029) (lf 918828892922937388)) (node (node (lf 101716705222823) (lf 7674512142180183867400) (lf 101716705222823) (lf 101716705222823)) (lf 5436465225) (lf 136905641320661) (lf 13825064990)) (node (node (lf 133603213631667) (lf 792727003911766052) (lf 133603213631667) (lf 133603213631667)) (lf 1777865) (lf 3187075) (lf 13690830894)))) (node (node (node (node (lf 1335435) (lf 131948912050222) (lf 1335435) (lf 1335435)) (node (lf 100617327796375) (lf 8707709970787567370278) (lf 100617327796375) (lf 100617327796375)) (lf 6510321749) (lf 3277077)) (node (node (lf 13825597574) (lf 954863182198341686) (lf 13825597574) (lf 13825597574)) (lf 12819316918) (lf 136905372803303) (lf 3162467)) (node (node (lf 1351843) (lf 1004417075240370184) (lf 1351843) (lf 1351843)) (lf 15772262603) (lf 132507192058063) (lf 786499)) (node (node (lf 129204227498123) (lf 8707709954294892953608) (lf 129204227498123) (lf 129204227498123)) (lf 696403) (lf 2039929) (lf 954875276826345502))) (node (node (node (lf 13221568645) (lf 138550679928886) (lf 13221568645) (lf 13221568645)) (node (lf 34638710399019) (lf 1044939578966605886) (lf 34638710399019) (lf 34638710399019)) (lf 1876163) (lf 3309863)) (node (node (lf 1243039678052057092) (lf 927843783054721082) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 97926681115941660810297348) (lf 9150666052579047833768) (lf 3228021)) (node (node (lf 1026915284114751620) (lf 116010289283114) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 114912724082885) (lf 16175194349) (lf 138549404860480)) (node (node (lf 59926403915789) (lf 1062939679260966924) (lf 59926403915789) (lf 59926403915789)) (lf 729171) (lf 16980599019) (lf 11275075624))) (node (node (node (lf 1122313) (lf 16643981376) (lf 1122313) (lf 1122313)) (node (lf 1548349) (lf 8781587031169715273788) (lf 1548349) (lf 1548349)) (lf 7852564517) (lf 3506497)) (node (node (lf 12282159239) (lf 1135017065582231616) (lf 12282159239) (lf 12282159239)) (lf 13893181639) (lf 1941613) (lf 3506559)) (node (node (lf 22542605918217) (lf 127558315540584) (lf 22542605918217) (lf 22542605918217)) (lf 131405532717199) (lf 8255348851) (lf 954857684640038942)) (node (node (lf 61027123585063) (lf 7674593210272011567118) (lf 61027123585063) (lf 61027123585063)) (lf 1630359) (lf 210014909153390) (lf 9150422824656682041388))) (node (node (node (lf 13624500363) (lf 13825212494) (lf 13624500363) (lf 13624500363)) (lf 35738356211743) (lf 7449927719) (lf 3457359)) (node (node (lf 1532059) (lf 9298086864632337252424) (lf 1532059) (lf 1532059)) (lf 99135754527527676485861384) (lf 132507057627309) (lf 548910)) (node (node (lf 97318121808009) (lf 7674584199774221926408) (lf 97318121808009) (lf 97318121808009)) (lf 53331750395977) (lf 9298276040563618513108) (lf 16643981342)) (node (node (lf 1089973376418857106) (lf 846773497975242788) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 761883) (lf 3260675) (lf 16107044910))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927841584031383598) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34638441930791) (lf 8707709969688055742500) (lf 34638441930791) (lf 34638441930791)) (lf 12765696388744587329562) (lf 3449251)) (node (node (lf 1171471) (lf 136353669906516) (lf 1171471) (lf 1171471)) (lf 34638576148527) (lf 16040911015) (lf 3359063)) (node (node (lf 12617728148) (lf 9298239987019668127816) (lf 12617728148) (lf 12617728148)) (lf 128106595131529) (lf 9298240007368016167084) (lf 12483584058)) (node (node (lf 101716705222793) (lf 828759097586679816) (lf 101716705222793) (lf 101716705222793)) (lf 62128917192777) (lf 1135043461982748884) (lf 900822184887795742))) (node (node (node (lf 872488965) (lf 113256140750894) (lf 872488965) (lf 872488965)) (node (lf 35737953558569) (lf 936845490925469738) (lf 35737953558569) (lf 35737953558569)) (lf 1827023) (lf 3490079)) (node (node (lf 5435924489) (lf 900819987475267638) (lf 5435924489) (lf 5435924489)) (lf 175926223028284) (lf 136905372803301) (lf 3195245)) (node (node (lf 10773096719422698307588) (lf 116011630624780) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1679437) (lf 131957436235982) (lf 100066497396790)) (node (node (lf 8633913990596238000266) (lf 8707718961494147710984) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1744981) (lf 16712130805) (lf 1135023662652096542))) (node (node (node (lf 1105927) (lf 116560715481146) (lf 1105927) (lf 1105927)) (node (lf 138001528627387) (lf 1044949474571255888) (lf 138001528627387) (lf 138001528627387)) (lf 1925315) (lf 3309867)) (node (node (lf 1745045) (lf 7822320309438543102010) (lf 1745045) (lf 1745045)) (lf 117111478853765) (lf 7449960491) (lf 3449251)) (node (node (lf 88859811120682653817520134) (lf 950363986388828202) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 129756332400842) (lf 132507191877809) (lf 1135017068199903304)) (node (node (lf 103915728511141) (lf 104465416306700) (lf 103915728511141) (lf 103915728511141)) (lf 581655) (lf 2072701) (lf 954855486422417448))) (node (node (node (lf 13490004103) (lf 13422559304) (lf 13490004103) (lf 13490004103)) (node (lf 1423172670715281452) (lf 7674728344649111994430) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 15638241445) (lf 3227973)) (node (node (lf 1515669) (lf 1080977167783411776) (lf 1515669) (lf 1515669)) (lf 15503777927) (lf 110016824881924623630630956) (lf 13086752798)) (node (node (lf 31338833158153) (lf 1062965523690389572) (lf 31338833158153) (lf 31338833158153)) (lf 8781650092566125265038) (lf 16846315699) (lf 109955994992670)) (node (node (lf 16107577516) (lf 8781505941087655018510) (lf 16107577516) (lf 16107577516)) (lf 6510288969) (lf 16980582641) (lf 9150503889449974857772)))) (node (node (node (node (lf 1335429) (lf 102258876825646) (lf 1335429) (lf 1335429)) (node (lf 101717107957927) (lf 8781505953182282924068) (lf 101717107957927) (lf 101717107957927)) (lf 1728715) (lf 3244301)) (node (node (lf 5301854223) (lf 16912449632) (lf 5301854223) (lf 5301854223)) (lf 4228341807) (lf 1908841) (lf 3375457)) (node (node (lf 1288063580369010710) (lf 9298113889528636407886) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 8560226109437932765320) (lf 1957999) (lf 13690830883)) (node (node (lf 8560118009301034123400) (lf 7674647250169005228040) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 114912858317001) (lf 974903) (lf 116553870213150))) (node (node (node (lf 2483134469) (lf 102266795671606) (lf 2483134469) (lf 2483134469)) (node (lf 11511308769138242404392) (lf 8707718980185845383210) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 193520556769360) (lf 3227941)) (node (node (lf 1204243) (lf 9150512902146787754038) (lf 1204243) (lf 1204243)) (lf 1614019) (lf 128108474212521) (lf 3285391)) (node (node (lf 10773348923200854310916) (lf 1004417075643023374) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 59928820162573) (lf 62129856913489) (lf 107214866481210)) (node (node (lf 24741897609229) (lf 8707800026287440527368) (lf 24741897609229) (lf 24741897609229)) (lf 102762974726248130400632852) (lf 136905641238713) (lf 92363272077352))) (node (node (node (lf 11208302727) (lf 138550948364346) (lf 11208302727) (lf 11208302727)) (node (lf 105015911211163) (lf 8707718984583891894322) (lf 105015911211163) (lf 105015911211163)) (lf 7315726437) (lf 3277113)) (node (node (lf 2080563219) (lf 7822347331036307374138) (lf 2080563219) (lf 2080563219)) (lf 7822338331541218279556) (lf 15906726059) (lf 3391869)) (node (node (lf 127005875298439) (lf 1062965521945559082) (lf 127005875298439) (lf 127005875298439)) (lf 12322920481182758551622) (lf 16175177905) (lf 1080980471888609364)) (node (node (lf 1062952877763674276) (lf 1062952873400696844) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1777863) (lf 14020088513050138345532) (lf 100067101294636))) (node (node (node (lf 13490266249) (lf 113263388508236) (lf 13490266249) (lf 13490266249)) (node (lf 16980091067) (lf 8560226106682844512324) (lf 16980091067) (lf 16980091067)) (lf 16443547845) (lf 3424585)) (node (node (lf 972878684649324680) (lf 1080980466318344256) (lf 972878684649324680) (lf 972878684649324680)) (lf 44535120437257) (lf 132507057873069) (lf 131954482479134)) (node (node (lf 97318121824421) (lf 936823494652559368) (lf 97318121824421) (lf 97318121824421)) (lf 62127843434573) (lf 13724918087124272316500) (lf 524318)) (node (node (lf 11289920815357227327522) (lf 8707709960891962720276) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 16711885013) (lf 2031856) (lf 12482723886)))) (node (node (node (node (lf 1335431) (lf 113254932676654) (lf 1335431) (lf 1335431)) (node (lf 135802102669479) (lf 1044931881714122790) (lf 135802102669479) (lf 135802102669479)) (lf 1663131) (lf 3522833)) (node (node (lf 113259295359110) (lf 837769590544482358) (lf 113259295359110) (lf 113259295359110)) (lf 4228309023) (lf 108807751488355205487820840) (lf 3490145)) (node (node (lf 319523) (lf 122607358771208) (lf 319523) (lf 319523)) (lf 1663051) (lf 7449960495) (lf 14228414548)) (node (node (lf 90068884532267569981440010) (lf 8560117987306438590472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 131955422773452) (lf 16577880247) (lf 109957605818398))) (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (node (lf 16711622825) (lf 936852088397889596) (lf 16711622825) (lf 16711622825)) (lf 1892581) (lf 3162407)) (node (node (lf 12013756563) (lf 1080963973644025910) (lf 12013756563) (lf 12013756563)) (lf 46734412161093) (lf 9150666052579048063176) (lf 3506545)) (node (node (lf 1026915284316102818) (lf 116010289233956) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 100344827885064449117683724) (lf 1657386792662171728) (lf 116561319460928)) (node (node (lf 59926403964941) (lf 765702099425329164) (lf 59926403964941) (lf 59926403964941)) (lf 972894631594852500) (lf 8389615675) (lf 109962437656616))) (node (node (node (lf 11208417415) (lf 14227767360) (lf 11208417415) (lf 11208417415)) (node (lf 9224227824150620029082) (lf 8707746011679214305340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315693637) (lf 3350935)) (node (node (lf 1237127) (lf 954873077803057216) (lf 1237127) (lf 1237127)) (lf 1630279) (lf 16846250155) (lf 3408255)) (node (node (lf 1035927981061849222) (lf 122608164405308) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12322920480632667160590) (lf 132506789224625) (lf 11274616862)) (node (node (lf 61026049810471) (lf 1071961172301299724) (lf 61026049810471) (lf 61026049810471)) (lf 1728663) (lf 16980549821) (lf 116559775957036))) (node (node (node (lf 11476787339) (lf 136353133035596) (lf 11476787339) (lf 11476787339)) (lf 35738356244527) (lf 7449944167) (lf 3539277)) (node (node (lf 3959676955) (lf 7822338331533634011208) (lf 3959676955) (lf 3959676955)) (lf 99135754527527676485877828) (lf 132507057823949) (lf 1116987276527599660)) (node (node (lf 97318121824393) (lf 792723703497785352) (lf 97318121824393) (lf 97318121824393)) (lf 62128917192783) (lf 139104933028069) (lf 14227767326)) (node (node (lf 837769598262853778) (lf 6936741473815424745508) (lf 837769598262853778) (lf 837769598262853778)) (lf 2040025) (lf 3219847) (lf 13825065006)))) (node (node (node (node (lf 1597579) (lf 136347495432238) (lf 1597579) (lf 1597579)) (node (lf 9076653869361651925142) (lf 7674728331454972461094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510321741) (lf 3359007)) (node (node (lf 113259295359110) (lf 100062001102902) (lf 113259295359110) (lf 113259295359110)) (lf 1564858) (lf 132506789404873) (lf 3178857)) (node (node (lf 1368227) (lf 1071972718918615048) (lf 1368227) (lf 1368227)) (lf 13758980235) (lf 1080995317913796814) (lf 1597536)) (node (node (lf 129205167022219) (lf 8781496930589865377800) (lf 129205167022219) (lf 129205167022219)) (lf 1745107) (lf 66528306077753) (lf 1080976068271767582))) (node (node (node (lf 11074183301) (lf 12482773050) (lf 11074183301) (lf 11074183301)) (node (lf 33539064487979) (lf 1062953977476120638) (lf 33539064487979) (lf 33539064487979)) (lf 1925351) (lf 3326247)) (node (node (lf 1220755) (lf 954865381221597242) (lf 1220755) (lf 1220755)) (lf 97926681115943859833552900) (lf 9150666052578913616040) (lf 3277173)) (node (node (lf 1368103) (lf 122607359049770) (lf 1368103) (lf 1368103)) (lf 130305886871749) (lf 132507192107185) (lf 918844288233209928)) (node (node (lf 59927477723149) (lf 96768432095244) (lf 59927477723149) (lf 59927477723149)) (lf 729159) (lf 16980598971) (lf 136350717116456))) (node (node (node (lf 2751537159) (lf 16912449600) (lf 2751537159) (lf 2751537159)) (node (lf 35738222026797) (lf 8707908141265799938108) (lf 35738222026797) (lf 35738222026797)) (lf 6778560549) (lf 3522881)) (node (node (lf 1237141) (lf 112156629106752) (lf 1237141) (lf 1237141)) (lf 15503794375) (lf 68727060930637) (lf 3539327)) (node (node (lf 57727112241189) (lf 1062965523153518652) (lf 57727112241189) (lf 57727112241189)) (lf 131405532684431) (lf 7852679219) (lf 376862)) (node (node (lf 61026049777679) (lf 936845489046421518) (lf 61026049777679) (lf 61026049777679)) (lf 9076798002143725928598) (lf 210014909153342) (lf 7822320301741961707564))) (node (node (node (lf 5167489035) (lf 136353267253326) (lf 5167489035) (lf 5167489035)) (lf 4362592311) (lf 16040927463) (lf 3539279)) (node (node (lf 12550627475) (lf 954873078608461896) (lf 12550627475) (lf 12550627475)) (lf 114912455614661) (lf 139104127590573) (lf 102259078152238)) (node (node (lf 128104984289445) (lf 792724803009429512) (lf 128104984289445) (lf 128104984289445)) (lf 5436448841) (lf 1135043461982863588) (lf 16912449566)) (node (node (lf 8929061901273685835922) (lf 936845490522816548) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 679963) (lf 3285391) (lf 16643981358))))))
set_option maxRecDepth 524288 in
private def p17697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9405e89b308e207de08e800b0279067e08e8471034a133c0cf41db81fa095a0eac1dd03b607e20c8c0250fc6265401689a30546260c08b81d3047a25bc03981b304ce06441e88650805b02f44d9802503aa26bc0fb899b041226140da8245008600b44b74245817a26cc23880250417047409e4209817a26cc0ea81f7133611c44c18025023a067e09e89af023a002c02181a512de26ac1a584d5066206fc0cf89b083ef26bc2388025023a04f4005804312de26ac1a583310fa606dc4c282450341075601284d2817b260c09a8975004a1f8c4ca856b03aa263c05e8201040e268c0fb899b041226b40bf86f513560ea4275854b03c9082601281d5131e08043f18995040e268c0fb899b0412172426989ae841300943f1899502c611ec2cf8451026a25d418a849b05d20e9c2b886b90bea08220fbc11d03ed082601287e3132a167c228813512ea058c23d831509360ba41d385710d7e17fc334849704160824103856b1232246c30d855d13560aac01a82f105d60afc1e586890c0e1b641dd84350fae138c4d7455d855e010c23982d0886b1a74294847b08a2045c2368509098210d42ae85de8c3704d44ba83270c3626ac1558035057d186e09a891b055e010c23982d307720fbc29485ee874f0e9c1d489ab0adf0abc021847305a50c5601287e3132a167c228813512ea047435085f70d760c542b844d38a9e079a05ec13512ea009408e80bd062b0ea418a40bd9306009408e80bd062b26ac02184d2817b157c0bf89ad08f600943f189950b3e11440ac8117026a25d401a856f0a52125c34f86a10bea17dc31b861b062a001405e456f804a079a2afc02503c513ae4b789ab123626bc1a58331037e0eec3f243d18d9619020eac117026a25d401287e3132a02c42af820503e219242fa86630d72075437a89ab0556116c01a83a90ade0af42ce859f05d226b42aa84bc83ab00943f18995040a045c2af813512ea02c40f886490bea1a7c0ac817f135a11442cf847b092e14a40f34135804a047401f8135135e11b409e413592de137401f80250fc604742758985027a04d40ea843b08ce11cc238816f037e26ac1a5899b06622acc4d98995135a167c43b8983131e0814419859504420f442d8464d82aa004c0d244eb836e075626e803f004a047409e8473005b26ac198834b0fa5009608e81ab0392071c0e089af133625bc4c284c500e600940ea89ab055e11cc09d815902de05ec0bf8983132a26b423d802d12ea193427582d30ab6199a275c44f055e0e9c1d989b30b92167c2b886bb0d7a17dc2fd86a10d52126c27582e9064e0b42333c2af0cce0b52326c119015e02cc4c7823f040a065432286c10c9a07b2333c0230c1b0c7c1a3455b85c20fd4189402d935a113c15784c512de266c0d580b9005a156c333898f0c1a0c9c16882d507da0c4c17086a5953a041a306c56500e6131408c80850c1a17d43208195047207f405b81068ccf26cc2e48975005a01cc26281ab1236199c27580850d56184634686108ccf0abc19382d105aa0fb41dc455b805a0abc0398119047e02c40ca86410bea183430c8085017a0c9c1d382d48a1b1b0433341d592de00c40e489af0662115c15581c7133607044c2802500e6131408c81ab023a075409d843b08e226cc2e484eb0d4a1aa42fa85fb0c82199c0ca82bf047208fc1d4898f156225d20eac96f006207244d78331038e07044c28073035604740ac816f02fe260c4d6847b03aa17d428641d5935e25bc22b82ab00e6131408c899b0c6e190434e81d5032a10d44b98239047e156c4c781fd002a006c04a402580e6131408c81ab023a00340128043007e26ac4ba82ab08ae0cc4042860d0c1e17d42fd86410cce065415f8239047e0ea44c789b3123b15940fe47e382f6047437a89ab0fc6247409b4ab78342261248ec03f12ea25bc012800b0556047421c844d08da11c44d789b306620ea415f86670bf6183c0d2898500e606dc04247e382f61f3608e81348deb047402184730271067e3e686f503ae077c4c28973033e01dc0d0419f89aa26c426c891d033e1f3455b809500aa14641b087e295771b043174ab980a6025255bc9b1123a0d9428c87e2956b136403e81a68493159412481fc95670924558c0b303f91436306808483f325cc4d8807709aa06920fbc24303ee07e4006843b0279142e28584390a19075608c804b03aa0512557c613013b1b5430f409b8136004c04e4aad8aca160a555c12301f203f40fe44b7896e05fc23081ce8ce301dc26781a88cb70aa436286c70cb512fe35a8670897b12fc21b84bc955315640f44a93884e2a4a291c4d50a452a9e268851e954b170c2e0844a862b11ec0a3430f862a0f3c1874aa3855e0ecc23782d495430474269c4730279134626984d108352a7e1fa80ee953b03e407d802295371a44341c6d10d052a663688690916f22dc26f88b8952f0f242ef4a95884e0b7418d838f06c52a4e16e8366952316fc2ed4a8f86360d0a293c4d503511496293843f0a492a3607b85b902222a2e2ef8a898c4e1a6436e42558342069407e84d709b2106a129c2550832094a543c4f309fe112a542c7230e42112a541c27d14f52a06297852d14bd29fe1f0841d085529f620f8383085929ee069810e94f3107c1c1833494ef00fc09e4a75816607ea539c1150255) (ReplayFast.packedGroup 6 0x2a862c58a8d8b6a177a368c4df0a6d1b3624785b08d9711bc168458786360d822c0c58708761602363c5b905122b42362c45514e51b062148a9b075d1afe55d81268d6b010c550469f8d3e10ba357c09d0d1e10ba353c319069d1a8e28982950bc51a3623282cc8c1f17e4307468b8b2a16c2344c2dd061500e601c803d076d173616483b481b7036c01144bd8b8e173225bc4b70979095609082548c97107435f44d385222a32095c45f025507e622784d282830484325401b803a006a08dc11b03f1045e08b814083e3046c0f841ed823607b20a2c1170289050e08b8142832704640c94195823206520cbc119032d0aee15582ba8253045409443af873a0eba1d5c39d075504b608a812c824f045409345f98d8217e2332c6cd0cc918b6366862c8ceb1b3435346738d6a19d230ac6b50c290f2e36383ca8cdb1b1c36244078da2101a32bc6d10ce50b6e32b82da8c9f195c351460b8d1a182a301c6af0c9d11463658450880f1a2c20343cb8d120f2a16dc66d05b5001e30180068bfb17f400345f98bf2001a57cc58b15af16e407b8ad695ef11ec0a3c117028d08462b280b5042207ea333c39f0ccd099e08f82668ce304843384aad88e22ab248ec12312392bd624385228a4f048429342cd855e0b32169c2af05a515a61d185688273047409c4157823e055a0d0c1210341055608f815482a7047c0a94151823e05421ddc39f07750ede1cf83b6864b0acc19242cf855e0b3a168c2af05a10d8e2138362835304840d441a38242068a0d3c121034d069609081a486cb109c1b24361884e0d821b3c42706cd0da6213836892fb00944be41fd824607f20ffc12303fd07ee09181fa94eb048c53a463b823e18ea55ac121156902f60e080bc95e700f41a24af185be0f7a577c10d15db100c1a84aeb884e0b741ef45cd8b6a17b42e684b10ad616c2574c0d901dd08ae115858d0b452b9e32c82a695cb16f42dd844a8dab10642ed466f8d8e19ba152c5b905491b4e36a86d30bbd2b8e2dc828b0b1e177a4d7c9af15c30f0c1e08ad0875b0e741d64adb845a0aa21dcc3ef0771187e56d861e8c03001c3468600958f0e7c5634661852e29ea30bc6610c2d19e636a8678805b04840164adf93061ac21dcc39f0771122e1cf848a8d671ad435943b98af20ee256ec5110a712b6e36a8ad98cb20aa2549c39315252a8e0468aa3054d2b5e1488ad095ab0c6c20d4ac1884216d4560461f8c3e1b4c0878ad3880a177a568ca8b021d2b3e1ce856d075d0a962c5827b05492b361ac809a8d3b1a7415346b988421ae2565c39d056e0eaa343c6d50d0e0f2a564c4050d9d2b1e1f883b8958b15ac2d1465f8cc2197a561c6db0cfb1ad433e4ac18bbe16964c2842a892312442d24abf853226ca559c3a3083529de5598a7a8d330f9c1c484288d2f196432e86d50d32187c34b8a77021d2af634d810f0c5319843144ab78b2616442254ab395121b3a558c6590cba1b5434c861f0d2e043c1fe842a8d3b1a7436949b19362187a555c39f07712a8e32e862702210ed61cf83b495331a6434b4a77878610aa4d9c5130bc126c636a868e935f10ac347899b8daa187c36986ba932b1a5c34c865c931f16d453f86cf130b1a3c4c1c6d50da525d62c7827f0bbd25be3478a7e8d9f163c14b85de854b177c36986d50cb20a9235ec2850cd7108433586bd0d9e0f04368891b8d2210aa48cc0c5017e008a3f2c2dd06251f8e36886ce8d7f0e741f083af153629fa35ec5b50cd6177c36786d10dad1aee54b810e8d73173421586ad95321b3a355c08f01551aa62b985770895189e34c86268d3f1a5c34c86c88d3b1b5432c466b8b6a1732334c2d905f104ae01b812a8ccf0fb41db448b85820eda244c48b09120f7a331c4d50a4117ee103847d0bf501ee03d841a8cab0fcc1ef464d8aaa0792325c4cf03451926555841a848b048c12246438992073a320c239053518ee242817904cd18de03c835b012a18be02883de8c3b1abc32a461b8a8a07a2303c61d0d5e18c2302c3f3096a16c22ffc59d0bd517ee08a815b03ba050a2fbc1230aca07ea2fac68d0cd517ce0c481e88ae30754315412f822a04ba2afc62f0d82194c134455d8d5e187405d453f85221dba275c4810895134e29584d289cf0b8401142bd85560ea415e4015824600540fd44d38986139a265c3ed07bd13160208aa2804b00944c540ff820203fc01144518be6001a0f7c117040a07ba21fc077012910d608e8a76874f1b2c3244315882a0d1a09dc11d08ce04ea178c11d02750b5615782d4857f01641ef426780a60552124c471026f047409b424581662472104c6050d590756365863683a7047402184730275067e2fd863a832314140a7c4cb099a106a09ec44b0046053c22580230b320374111401b803606640fe400d823a11c42b2813d001a07ea09ac6390d9a190a012c02502de157a05ec16f023a02f409c84370872193205ec0090016055421f81a4805b133c0d24025826a25d401287e3132a04744c18117017a26cc238802d1346081c0c8899b026e04f40ac817f001600344d6896f08f6067c0e981430c7217dc321864b03aa26140fc8249131d07e605881ec83ab01cc0cb84c1098e13144d889af0a7e176428341d383a607544c2419f847224744c78241156d064601289830322261405e89b3033e)) (q (ReplayFast.packedGroup 6 0x3f40834beb811a02a2562c22515892c861888b21061d2a6e14c881c8b9711ac5b843298fc61a0c21283e50ada0eac1948bc886fb0df415b8a9b08510ca619485ca97d30fc45de4aa3880a293e0468110945f03dc1308aa286730024005809481970fec19c40c38186032c011461f8b160a1430f4a2b8152184c120c09d1306044420284d0847f0cc4521423d847a28bc527823f14a908f611e8a2d047628aa11ec241047a29325f3c2b107420f7a365c9c107e21b2c5de4be58246047c1104be388ca0b525e4c39d0846101a378c6f10de6008a5dec0c715552de621c8b789733108c5b546cf81a61b3a551c28115452e4e14c8bc8851f0a3c5de498782d2261a351c58f0d451b0620e86c0969b11545cc4b0181a62d3216dc3e116010ab615682da895b11bc25649758b6a25d2095c03b1725045608a812a95f70f8420e8afa97c316e413d84d097bf16d414289ae89970e7c265432580f20c924fcc5b913f12f7636b87e30b952f6e1578449087a0fc42bf83b4950b10f4224844708862a125ecc52106d104e60be813897af0a4435d4b618792043a59ac125035e06ec4de424f849e106a50bc2b307421d2e07e85bf08351d061488b348e7f0e4450b436d86d62d7c50b873f06da0df43a0473f8e960dcc39f4a17855e0acc5b049c187e227020d8c1b1131a28040ae8a1696bf0abc1588b5e96c70fbc1db470596c6043a368c3850da11a261c98688895b0ecc16944a3894612b2381c7030e0a112a5eac1230242096a5e9c41f16892f462428152979f0a8412b4939924a24e40dc8956979b119c0c2803b0271181e05d8607174925763058632922f24e448b816b12b91cbe39782910dcd0a3e3b18299051e1e125e5c05302a11d8e14187628987130c2744bc9850a0a5c402476384f60a143b14155809e05525e3c04f178b12140aa47b18a2614443d847b38f6614643e246c78b1e1b1a5e1c42116891e06142827f04f61e025e0c3e716b52efe20e8b44977b203c148876497770a7c10f4bb980922eba5dbc177009e121c0aa4bb5840e050a5d9c049028d2ec6213852483bf012c0ef8baf88fa05125cfc529173d2eb627a844a9757150c2924ba980ee149a5aac3e116a92e9e2948524974b00bc093409f80ee014c04f498782d6261a357c08f06f21abc0884ba38a3217825d0c2d906e60d4228ac51506ee0d4a5cfc4c90a092e761f785790769147628e82e306c10b2618d839109ee0b241a14b9b860e119401e82d296a30f9c1b9842896530f9c2174abd8b722d424fec3bf078e2af421449f986ee14444fb85dd07820f142148b29069d27de36d86dd0cfa2a641a783bf085127c64e289fd037a28e24e1c4cf08da071428449c1818e0eda4ddc1a9039525fe3598694836306c40b5815f12fd06c64f88976835f06bc4e189c1036226ea4e1c1b713ed06be4e78a07035e28b24dec9bd036606e44fc49bd938606b44de4b9982be04a25cbc07501291b061f086c0972b185c34d4b6387c22d8a4fbc1bd13ed27c60b289f0972705f43e64b9188da10d25c7c46d026d2e361f4842a97170d4c1fc8428971312cc5b34b87807e010c1db4b85811e0d425c1c0d30b1a0fa414b8ad116b72d6c215469f871210ba248c421083e21e21c3c3e9070e1a7c2484b8188d215fa5bfc399072e122e1f6848a96fb1264327863496f716e43694b79888a160a5bbc58f1581246e20e891a96eb0c641a94b738342200a4fac4e50b9d19c60e5867103a1200e40189f5144606e44df49f5835a06bc4e2480393fa26e40d989f4852b00fc238820a85170a2c14a8299051e1e0214ac7610522200a145c29505160a5c3b14b7180820b525b7c3fb08550ebe21183ae8907120c24083de96db10741d746d38da610a23d3c8b5052e1e9a5b5c2b7075929d62b28a7495a30ff41fd8ad096d3066c2254b6785ba0e4c1894b65871a10b2333c2c70196199a369c6d30d1d2d8e4d88b5496c313e41a14b5f87e612c418545398a2614e25aeca7f16b72b243474b5987220d925abc06101552d2e14c8b4a96ab10742144b53811a02aa5a8c28f13652d3e05c8106969b0a4c5a5c08d02252d2626c807d03492d1e14681108cc31b643304b4581ee0a442dc89ae895f1294257844a9687002c3524b4188d60b42363c0d30d8d2c9e593810c967f0c7c1a44b3d953210aa59dc2dd06c10ce620083389673019406b8b2c966f105c1a34b35811e0442599c41d07c20df415b8afa9237246c1d74b3185a611ac1a34aef85b22bba58ecb1d0bb52a3e1c88a8e965f07d42b444ad895a112a596c3f7046e03ba595c47305a9183627c83950c192ca633e8694964f0f1c1a84b2586da1a9a53dc28901ee29ea591c51106aa0d4c1e3840302192c8616e8396960b2c1436d4b0d87262c3258fc66f05f12c7620a83489637052c2cc848c8d8f03dc3634aef811e2bba58cc67d0c492c5e572841a962b0c742254b1388021772564c09d13061986564866096230c8428d83608ceb19d43504b058cfa0d4a545c08d05322a2c08946cf852e2c143674b0f89ba14da268c58b0bbd0d7615a834a864b13441ae8324961b0b741b14b0b863e0d12584c4690a0d2c1e18e841a81b7037406d4b058dba2c0e3138112960310742b68a7f15372a6c1d54aff875a246e341891a95fb0d5456185e095f70eb434186910851) (ReplayFast.packedGroup 6 0x9f455882a8845708ac339822b06521864417432987d20dc4115869b0cbe1a44341842101fa0ca4135858d020d0ca63e782650651163605c80c717ee20da194c329054d08ae1f483710d1e027453d822b0b1a20c253dc83114f620fa115c3e906e21a3c33c809d0a520c9c2ce80fd1062034c115885717b6031c245870b10a20b241c48aef10a923ae18d8391068d1cf639e88dd05920dcc4754acf8dba0e2454c842e8d43021c343c31b16b10b261cf842706360e4428e82c884570fa41b886930cda1a44341868f0ada08aa332c42715a90ede1bc808f0cf202742028401164d0b6e16583b6845708ac16d85a089db109c18d83910a3a2a3c27b84ed135911e60478b22873b140c36a810685d7105c1a442db88420fa41ce8acf05b61a1c01a845308f20bac24c82bb0cca1a82559c08f17412a5618d838f14420d1c2878b0e945714040e88473069118be3178106919303dc46442fb80c20bea510c31b071e2cea509c4270a3a26b24fac415068e0e5420c8415114e041a47fc379083e10a4347809d0cf223fa164c2c91455272e1c8831b0a3a109c16e8b11135a13dc1618a8e935b112c5528ab2932b0ff421448ff8632023c59348d38c4a027433e868f171523260468b46875f0dcc1d78b50918326b4509815d144122e617183de916f11ac16a48b381fa2f52456c27d0651229e1a48899808212b202dc14900b51c7612f82a68d93197454c8b288d871b0c38e86c890571a3c594480d85b22ca4347867916491f3659e865c8f8700fc3e647bd87d2196432e871d93062a6438e4745819e21ca3a1c08715291d0601f86608cff162c2d0410d8cfe18a4086462f882e2bcc54e405580aa18ba38ecb6f09a11c6659883448db70234406468587120be2339c3e906e21a6c32f822904fa0aa230cc3e906e21a6c32f827904c20a9a05dc6190175199e07b87408c470994153412f88be04ba30fc2c1138115f61e9841a83e70b042458b0b03e515764ca8370897f023c43d43af963e1a4a0f9c66703e6030a1d5c4fd068d0dc6210842a866b0a1456040cb89ca020c06589f486530a043f640cf86520dc442c83ab019e15ac5f48bf5066a0dfc30f82290b3e226445982b70af90cd646486c7114d033e1d5858b065223041b88859064e033c30f8225045212fc44c80cd15ad033e5fa83af0d8e033c19a88b2875f2fd4464833511a50eae2c5832906e20c9c06c861f044a12fc1d5855d06fe187c193837101b2089425f83af0b3e2fd442c8329056e21242bec58b17c22b5c36c83c7180915761b88866897f031c60a43af90b2162c19488c106e22fd406783350757234c269808d10550cd61bf858b08460adc1d586810d0a0cd404e8983048212fc05085df05f210141e3810e819f2fd42c5874311921d1447f8be109a62b5c21186d701160224067868307560ebc15c855c865321641948c1d0af90cd63408685130619cc19a85de8afb0ca442c8b67107110960638106865321641b8861f045a216407e83270f7a219c38c871d18220fac4418329111e09bc5a787fa86e3162c1b8884909a602343fd43e580de2e221b8c3f50c460dc42b58bbd18150dc642c83e5050a188c1fa861f045a08a445c87c3084a15f41b8806f116e2e24456461f90b21b6c3fd43e58c460fd430f856b177a0f9230fc8590c3e08b431183e5018e30243de43e590b2223c1f288830e321c74194461f90b2162c142865b0786187a311c8590b3a09bc2df86230ad6176c2f784fb13952d9e069861e939715242a787d901061fec36d859f13952bc62cc8af08c47216431183c307ca307430f43e587ca0f0c44180c718121ef4116861e8c4716742f783f510b230642c58285183601bc2598b670c4630742d146238cda1b0c3118241011e22b260ec2291071306e60d822d04521f0a60dc2850b16196a60ccc1b018e220c60d80b907ea21641d7868118320a1403784b304822d9c047887c983721646048c198f7a162c142822d0cb5305e0468299048130561f886cb007300e40774c1384d6041a608c3f1018e1b2c01c8c0c981f11ac1664c0d81b208c40774c0b910615b44474c0981b201bc1188a9e980f03f4137810693eb109413289f498070fac21182b70756167c17b4b6b84de2a425a7c285011a0904340842307ca2d3c5b54aa19512134236dc285011a0aa412086588cb7196c2d14371811e0c641428aa10db61b7433e862706e20f1c0894a2b954a106a194c56d084a0a142da8c0315421b5c341832917ee0eac07980f5006a02ec198832b0c3228ac228c08b08a12a861428aa0980b19bc17b4c03850a15f21b8c37106a119de400856d0ff1139e15884e68bfb185c33b426384c620fa2aec55d0bf92f2618c8bc891830a4414288c09803106408341f381b607ca0abc15705c6121c1b44bd988860ac422382b317b12ffe1b4854306c50cd6200833497fb03641114bfb809a0252595c04316552fe601f82f0816702cc0fe433b82a2054c02b848880fb01f40d441f385c2132a09ec12303e604f219bc33707f20cea21ac47308692fde1f28ace899b11ac266850497bb133c282457f887211142bf457d8b6a2f7210dc439088a15f210cc21b04320f7a5eecbdd15412fd61f283eb11fd2fce236820a95f32be4417466188e20bc2311c6230cc12fc6172836897df109c16e84ca97db))) (q (q (ReplayFast.packedGroup 6 0x187c2b582af0c320b242ad87270d7a09943ea47278842235440b86990b6a1edc347455b90f617fc35e82650f9514f62f580fd0a7a16cc20a85c30ab61c9c39a8421050a1ca44c78b5b15921b3c1f386590d1e021c216836b07561fa63958b0d0c461f7a395c6230fd11ca6142872907c229fc19a868f079202744c181130bc2021c2878687100d1ca607e872b0e5222ac1c88a1309ee0d1a39ac421120e20244c787350e6e272c4664809913a29fc34787b710091c9e2f5853d0b66156c40445a189fa0e541a3455b81fa2704063861f055e156c2d080fd0e4e10845ad83e710a11c9e39382c91135156e2d0855b106114f62f588690a7a2024403c5b5152629fc4c7868f0f6e201a549c8ab104a023436748098b6a2e4c2ff8809152629fa404c55b101114f607e831b0722033429e834695271a3c527c379045927f6564889c936329fc559842c920f238c4c7889a919b22745e088d690d303f41cf8665018e21a45f4856b10f6109412e86bc90f717fc3f848698b4221523a3c7470e920b22431c68f104702744c185e10bc610145b047bb850a196432e8ab113062a645b78a968f6f260c04e8299152e2d2a386c08f06f21b3c11683fb0db31a3c21646c3960226c421646af852a2e442ed469f88d2161209ec1f502791a165a588248bff0a642ff466d874a0e8c0fd4227844e0aa2306c56b0c9517fe2da8ba30bfe1b741e18a9906e117fe2ff8ba28b43041c2d0825d0ad61af22ffc6dd01262c0a2d1c31b17e112f61f984bc8b430fbc555457d88de0d0a2adc08f0d9d12a614c8ba28483170c28d80cc845b19e404e808f021f044c08883c715d90336213831b072215f42c340bf821e19b405f82850f7a033415483e9045a107c2158b450d1e305c3f7422d97061b6442180c7168a107443840cd8cda0a14361858b021e02fc1f480cd0b4615ac5f4870d0481033633682850d86162c08780bf07d203341168241083e0e0c2158b450da61a443498841108e1014341866f0b4109064218bbf095108b6063860c819b2e0c06680d915f1043e2ce85ef0cda0a143de82a907d202fc2ff866d0d3e1d0c342841f08561a3c04e828513061344202810f019a162c2f1850f0482021c54986910d0609bc2df8225045a156c03784b3153e02e43578b6d075a15ac15a85db0a9a0c3a3a1c0c7180d1b0e1f486c28db308b44198c090f711a7e2ff866d017e09bc07e84250d3e1b64386c3e9083e10ac34d865f050a0aa236cc3e9083e10ac349866f0d221a0c347898307060a14268840513fa1abc6018c170fe51abe60b87f88d3f09bc07e84250d0b21c453f868f182e1fd2336c0bf10a60fa420f842b0d1e305c3f844a987d2233447b8acf17c1127e254849e851b0a3444b460d97d22b1460a449f893e112a2d0c9fd180512fe1408a4e8597140c0e7422b85ce2c6a05fc59d0bde02fc11582cb097d134e072818e897f162c1f484bf0d1e29fc217884707120de426988650e8621ea25fc2850b160fa44c1824109a22f842f18087080a143c357868710890b2e05f822b0bfe13e4142858b07d216742df826f0bb615ac57984bf085629fc21783fb0bbe1b6433685a1091e0b2c1c48864897f09bc27c85bf0bb615ac142858b07d21a3c348898304821a0c2f180870a1e1a1c60380b916da12fa2adc08f0f750b2e07e826f0b7e2f541ca860d180e03942ad8918845708ac06c80bf05961a144e082b517d215ac06383f107d21c3434f828515a91c3630f83e90e1a10bc1c688688e1b187c063868f13062f8460388408d0b270415a8be90ad6187c06383f107d2162c1428ac10d0a10bc1c4838d120d1a161f4858b050a2b0406c868f0d2602744c1866d0cde13442f185a3080a089408780ef078e017434289070a26208a165c22b017e17fc5f489c1056a15ac30f80c707e203641f4858b050a2c44215842f07fa0fec1b585df0db21b7433686270b460444116838913820b2c1578be908de187c06383f1073e1c343db886315de109c18d851d153a2c5a588c2850b160fa43478693013a260c120866d0cde13442f180870b4610142878225021e1a1c07783c700ba1a14431c08f10c52b561f4858b0d1e1a4c04e89830cda19bc26885a3080a089408780ef078e017434240bf87d202fc2178a7f06e22c3c58884f911b2187c56a4b1186d60d2c1a3831b07122acc160837911a92c3e47983891617270416088dc95ab0e3447748d987120e3446c4ab386f2238a05fc0bf15aa1a3a547c0d904622eea05fc59d0bde17fc2df826f017e0ba434886830d1e19e41f484f90bb615ac60380b9018e03142568b6d06922a3c471831715652bce21e84490b052bbe0328c0c817f1a3c05f8ad5813a20fc33fc8c90fe1173e1d18582817f17fc34786930cda0fa42ce8c0701ca031405f80e90bde03f413785bf17aa13e42ed856b0b9e18341ca84e70626123c33f45cf982e2052175c2eb020d098e26e84fd0b9e1f4412e8bed04c529ee12e86a4906f140c2ed47cf871a10ba30cc0fd182508ae115858d8b3a17ba194c31b0afa0da2115cb8306520a143de822b0b1a13e430c87cf106e10745a2882e8f9f0a1406381070ce709741534619850a0fa407884170d5e0d1c1c888348b1b08ac27c85bf04de176c07e8c07017e17dc5e74329970620c2115c3e90456217c41e80d30452) (ReplayFast.packedGroup 6 0x173408680f706a20cd429e85e7121504361bc810d0c3e29fc467460d8c1a199e069868e8c1b031411683791089173606288bd11aa187c5df8ab28b0f08d45f2431796aa10b41ae8421161623ca116c0c5045a0c5c2c38b550b9a17fe07b85b915c210ba2e6c8cf0c3e0d7446245878d1e034c062822d10890c5e1488285117908b611680c5051e0c5a2adc11302220f0c4ca422d8d1e027433380c50d1e08b414282f9101d147631288d30cfa0efc1aa44d9884210b2266c0c5017e156c26680bf018a156c14880f711d216e44d7851d083a1a3c486835d0d0d133614884cd09b1156e46188d109fb0a141bc84ed845a13663478316899b027433344ad8af60fbc2e64325882e0c9223cc597165d0cfe19f84cc88a30f8c5cc428f8ec60a3a03ec4d900f90d462108bde869b0c7426d42f985321a12164c08908a104361bc83891189034e07b8983013a16e45eb40c5869a143c062826f0b7e03f406980d9021a179c29e8595046a11e413a88230d1e29fc1db8884821b0314086826f01fa19a42138a17048217ba069c10d01fa03142df826f017e0be42f3853d01a5090618d85bf17aa0902086c34d0a1e031413785bf01fa02fc16480d906a2179c29e810d0b2a08d423c8275095a12f634786b114fe0d7447788d7071a2a52256c9830d0a17842f18819095a207223cc2590446121c331435181fa16fc1378bd50e760d4418d85ef048313e41c8824109da176c2378a1285930d3428780c5017e11e42f3853d172612f43478a7f059222741fe83fb14ed12f64c1855b13fa17842f184ad871a10141e4870488f316fc07e88a306a22b24332868f073e29fc478434d818a09bc2df80fd09fa12b423c80d90b2a08d41a684270cca0ca41e980870bfe161c13a836b0c1a12f21a6c53d0bce0d3453f8285062e242c1dbc38d16ca0edc217434d8d1e0d3414287f70d0b027455187b688f314f413785bf0bce03f4069c4790d0a29fc14283171156242c2c780d315a22d92342c68f0d0a2b2441a46858d1e22b452744ad89fa03142df80fd095a19a605f866914fe0d7414286848d0f187c47d4669817e21fc1a6c34d0d1d0be613785bf01fa0be4334847988f21992334c6690d1e29fc1ae8685862e23ec30f890c862f023c1bc8317085e0ff41fc83bf02222c645c24669949e2b2445744fd818a09bc2df80fd017e13f42f3853d021a109c3328a2106520f5c1ea88d9010e11e411a85ff04ea183453f8b2911ad183634784f7813a260c27b45ff84b2088c2efc077157111e63368bce821b14f42f384790d1e29fc4d888ef11c62acc1fe83f90a2210bc1e1810c88f302744c1847911ce205c14c8aa3157d11e633c809d06f2293c23c8a9a8ab72b24450453d818e0ee227ec5bf01fa0d44256c0cd0bdd0d46474837906a229fc59483ad91e2187c46d435191d21a3c5278299103d0436047810d06a50cd61d6861f121d0be613e82811015031606285ec859323bc4fe838d0db1098e56486d8818b17ac1318335046a165406c8be507ee03f416483510ab60314077853d0d3629fc48789cb09fa13b2062c0fd07ee02e406282f9095a12c44e585b10c1a243a17cc4ed121e192c2b582f8895b12b4169857d894e16c229ec3f701b216542ad823517ca03f4077853d1396220229ec05d0b2a156c27e853c8ab72f9c213874c8a7b185c5f280fd09da23f4414838916a513f65cd803d05a611bc2d8435185920d4453f88f306f20a1425ec42f085a0ede1e183c115a10d46347834d0d1e0edc3db8820859308d42ca80d917ca0fdc07e89c1018e187c15782b501de0b2402e8881097a13f4142831707fa0fec28e861306a11476142899a89fb237439e8b28897b1a3c349866f069a237439e83e70cd10cd607e8335097a13f43478a7f0ea21d4c48789cb06ba240227ec09d13062b2445286db050a13de0888113080a2a5a25ec4bd0d1e29fc45a87a70e1912f656488a5069b0de4142822c866b03f44e0861f055e0cd41a68ac90d1e0eb41ae8746875b23f41aec38916510d3639682c911610cd619a8285149e1a3c18b83fb011e0de43678b2911510cd645288dd0e7a2b244154263869a17ac29e82630ab608d42ca842107ee0cd405c835d050a16d421083ad06e210b41e183c107ce0dac2ef86dd0dbe189c32f8113010e12f427e834706361a1225ec72b06361fa21d6c2850b6a1a3c04e8983152e17841d68684866b0a142da8619097a0f8453f83350d1e0f2404e898302261784043850f0d0e1edc3fb44bd850a16d425e837107860f041f385df0dba1b7c313865f0d0a044c18d80870fd112f614285b50d1e1a6c04e89830cbe2a5c2f0872b075b044c28786a0869b17ac29e82630ab608d42ca80d917ca0fdc07e834d14fe1a3c2da87b70fe10d3639b88e3084e0c6c1c882410a3a26b425384f70afa16c2131c34d04c50d761f08a7f12361a442b586830b620eb42a9854906b90d46047837901550d362108285062f0de4216822d0d1d098e2ad8421069a26c4349866f0d221f8c341868f0cf208d42ca83f70bfe20641f082630172246c1d6856b056a0be62d885530a920d2a131c5ff0b6a08d42ca80d917ca10841fb80ef04c60e545af84bd00ce01ac53d426380ba108440a838905b2023c17c8351056a0c5c13183488ab708d42ca80d917ca03f45f489c1018e)) (q (ReplayFast.packedGroup 6 0x110c0c644e988d2073a00ec339049a091c110801d15710d6e21383d306b6106a10cc4270432103c1b044cd85e621aa25bc33901de00745fd4481848e0072081c555020511fe4418887017e1dda081c1e7020609ac14f4103853e13b408181e90312079c31d809b084e0a8423f81c300ee0944125809500a208841ea848108b6165c20d84e90bd111fe150847f09da040c0f4817f0312079c31d809b084e073c230851f01be156c20d84cd049a12dc1ed82208ab70f4c1b0855b073612d42f7455b8a0617b228fc2a10206026c213840f082a0d6c12d80e9043111fe0f4817f03ce11fc29086630c851476209810689db079c30c829e803b004c00e801f0d4913ae015812712ba018a274c019002e1054190844b08c6176a266c41b032216fc14f44b79442079c21380e901be0f7c241845b096d11e61748b40826b131c0eb813488b716541504135977204d40c9424f84a2093a22bc0090129113e2f785ed0b52176a224c59709d507e6227847703f219d424c4447850a199a144c78105110ebe13c83ae888701dc5fd42bb88ae0aea0d7c41f035d0ef600f83bc887b0c8438642bd88b60af2214cbd900210c962078324830300ec0c044078e7e0042120c73f04810ef600e8b42873b09c41ce43ab87060eaa1bec6130c2a027434a855a86e71d4c34c436d8b8211e21a9cb7d024d0d3e1bf838b09d10bde22c8a7285b30a0c36d40118e3e1b9405f8010855f0dec1a9401180221c7a04bc4cd0db100860b4897680230bdc391871500220de42238449088610f401086f3069e1c0a010c379004213b41a782850e0100862da83790dd6008428c86e08043107c18c89f70d4e177434783c1085100462f3871506f20abc15883970bda171c010808f0dd61bbc00882d916aa0db437440218bda0e5c00c801f012e1c541bc8021088e110c49783730a3e14444f64373942e1cc21b6c69507e60c2c359848f15b90d561f98310869f024c28c82990a3a084a17bc72306da031438a82f70dde144438a83790dde0d3c15782b30a6e13741a442f786e61ba41f3837905ee1b8428c83550cf21a3c5aa837100210dde1f38b7685ef023c17b4373872a2d7a1b6c7090043008438f80bf0dc90bde04886e08043008454242d986ee2d54349866f0d22195c20e83e705b20c6415b82f7101906be1f0837c821f2cd40d7402186da08e438a87390e5e1b9c2dc8021021a1cca010c41f06320de407b808f021e23fc1de840680230abc0088021003e00643768b9d0de10db638f86e504f21c541b983af168a0ddc1b6841d0bc10dce2db84210dca09e407b89ae86db1c541b9836b06da2d7c3a445e1855e1d3c5ce8754885b16e428885e0830b061421648238baa1412410c41108160f7a40ec5950bdd06060c08660902b0dc41e08a8c901f1444353480b8cf625ba404c0d315cd201e1bd828506a714441a9808f04251fa6393898080eb01d43f1c36501351f560148062857b00d415e47cd83561ad233ec1ab025504e601d81388cf70a1441146218d960b3a1a9c6290dbe189433e808f0a220d4a087c67b0c42043a34ec2850d391eee14280d304c22b9a3dbc2f90c262d4a1bac0c707e203ba1aac2d906ea0d523d3c51915f919de33b87fe8ea72e545ab46d3883a1084444440187d2162c20083f90da51d4611487bd05511b2636482a88abb09842ae82a68223023414c81108e9b12fc5578bea8e8f0fcc575473d8a062c7239dc3590a49051623e84c703ae051239bc9eb12e60bcc4f44735817e033a1a1c2c106850ca621383288d3b16d4132869d09a1069e55a84cf00f6069a396c017003a0262395c77f04c21db2394c771056e1dda199c3a303f90bde199852b05ed15b62b6877e8cab28f4520852b147d086e10d8b088adb15b43bb4289901e1d941448804897715640f344b9897612e42ca86548a6314c45408a590a56296a298ca5d14c214c4531472782ce05844f9470d8a362cea2b8c02b176615c4539413782f604da382c51901222c142ee46a78cf2260c35383c50bb91b6e2da89b28d9f1f341534697960e112a302c2370c09199e32c87bb0d2e260c1e08ad28bff09ec3de871c875f199c2ff432b87ce0b641d742bb86560bbc15d450983561422296c0d907ea2bc209bc1c7026d06be0d789bd037e06d44db44c38a5a130a35bc45502591a860ad812c828b0514001819289cf0fd4273802300ce0c32343c28505f22b62342c66916420e6a33fc2df062119a61f9839a8c1b0c841b442f183a60bc423383108bcb0e0c04183ab94fa2e54054439186360e441d545cd80ee06a2202c37909b10efe20283be89ef13dc4c28be089ef0fa421744cd8cf2260c1a9436586c20d941728094885b00ec09d4405880a27340dc89f0880b06ec0de89c4877f280c4dc81bf13e10d3e35886b70cf22a64216842f07f20efc1a743c9873e0d5a1e3caeb17de0d5e1d1858486a70d541a983c51625084e0898111078e0f24201840506ae2b0c2f24171842605c225ec1c517e505c60b88150875b09fc34e8974862f0a1427b410d817e043426683ad018a0d7453f85cd01a62d1421083170a7a179c25e431794fe2c3c18b45cd9176187c45f43ad86ba29fc1d644cd8d1e027433f84cc8b0f03642ca8586899b031441f43358a0608b613885da821b183453f80c5099a08b41bc8389071a) (ReplayFast.packedGroup 6 0x117449e8001128604b431a864f0c9a25340bc81eb02d314a40b441ad927a00044a1818703c500ce01981590c9a24f2019c033129905e623d8477127625440ba854503c90496092893d0a9e254c0008943024a0e7c2d685d504350496092894f037a24820a1c3a3073e118c2d78582824b254c00089430b5a253c22c83a3073e160c231846f129a00cc4a48037129a24f400089430f5629cc0c381750c66244c49d860b05e6047e0248062806700044a1816b01da244a000c93d02f2000449d814312a2121c0198945024a103c1e9811f0546251c00e854506c6148432184ba823f000449d814312a22edc4898487023e08941d183a107a60f541e681ad0992112c230846908d625344a985b112920c442cf82f311b506b60198945024a06b40e787d082f3050c4a885450a4905a624c855905ea252a0a1c50f00662514000893b082610441d183a50286251c12c82a3027e07fc10081bb02f206d44a6881702d211dc28887af02ee06da0ddc0011276103c1e9836906c218ec2ac894d097611540b481ab025218c4301858d045d050e287840f07a6050c000893b02f225340b48477036a1fdc28881b702ee1eb20dbc16908aa08941eb83cd036d06d60bc894d08ee05a422a8001127608941eb83cd0a32145c28981b502ee06de489802b0d6e18d432784970932167c17482f312a6252444c80ee836b05a422a8033128a1f142ac854f129606b44a781290c6a0824327834f093105e6000893b090a05e42aa81551226059c3d887b2828700741b4413f928e0a8c11283d507ae250410f823b0406225a019c93d0286244c08289330066000449d839f176e05dc4a881b5129a11540b486b708ee18d432781b7027e253c29584970b3a175c2c041b7929a08941ea83cd12a616c42cf87be836b05dc5e34143820a08941eb83cd00ba03ba09fc5d904a10006000892082371504002c18b03d1000600080050c560e9c0a1811b04ba104c0728106823725140828933036a04fc11283d507ae08844a082050c82046a0dac3a3074a090c0fe41438002244c08bc0a1125a007449e4005800a056c1cf81428003056c1cf80010c7218b408b814388b2117422a894f12a625344908ba5035606e449e89450a9617642d4821a822f000431c862d000b1a8401789208003251c103815b073e00141d3862b00022bdc0a3894d08621a8401b802b12922e6c489400182b60e7c00080490d421adc489845f129a2e6c4a440058286251c10383d5044a0f5c09f822302b610cc0da894103e207bc00281b7022d06d61ea822507ae04fc111866c8287251c10383d5044a0f5c09f822302b60e8c1d28143028e00140da8947040e0f5411283d7027e088c0f681b784ee20c20dac1fb128106b60dd81ad129d040e08181b7137e06d44e241b7837e06dc5114103939a28a40d98a3880eb11dc015816b05ea0d4a00ec1030136007410c838f00e9086604d801d05ba040c19c842707ea01d42ac84bb15520cbc0378311019a132c41082d5116e11bc302822d0be1033622d85ee80eb0fd428f861b0ab5007600c81030672026c21380cd003a1b2c12a845b07ee0c8c197835b00ea1044410829f05420b8c1af824f048e08d42c38aa5049a16c42348471017215ac08781cf0c961f5a03ac25508b6040c066801d07ee026c19182a1046a16c41ad80750a8a0a7c0f3850f0ad6086419c86cb04ea186405c864b10c629f41ae88f686b715641cd432f81b20a82191c427081e18da10cc0cd003a09541fb845b0672188436581030136109c13a8087053e0a8407e82350b0e03642d8856b065e0d943ce87950ed20c8c20f85e5070629f43ae83730d2a1d6435981e104320e6c3d2835b0a2614dc1ef833112c90d9653f864b0d3602e432f8673096d0cbe3c5878f035e1e2212ac339019a0074365829f0bde17ac2a785bf04de176c2b5825486470eac3ce425584de03f408380b90c9611fa03ac36100ea0d6a066c09b019a0a7c2f785eb01fa09bc12040cd819a0a7a128c469079103361fb845b02060a8411a85b1019a16fc12385ed0a9e27d2066c0fd01360c6c19c8427003e03345668718819b03f404d831b019a079c2f68503114e186200ec01d0541093607e833906c20d94240835a846310dc21c8520843309ac00c809b04a20934410822105c605bc2748aa4803b0a7c07e810306721b2c06c82310bda17ac2ac854f0a8a116c1fb82350b620074082821904a217042c28471021e073c3ec421981360d6c2ee82190441007606c809b003a12dc2ee8243044108c619c86210d960a7c07e8103013616fc137835b046215642a785450bce2a442ee836106462fec60383610646103c06c80fd0402109c07483df0432165c12d858304aa070422681ab03c221cc197837f09da0adc3e38911092a2302276c9ab14de29c450f8a1100c211dc2b8432f8b6e2412118c09b053e03f42df835b04de036419c86210206109c0f4881d073617bc11883f70b6212dc1ef85d501ca13b409285e10bbe2594493832f12cd177e2ef8903070a25ac19889288bbf0dfc2ef897c8bc30e6c47c8909071625f44b285df85e625a22eec05315722e5c03c835b06c116de39a8796803f0e7c20d40198032007c04a43e387c62b2a276c1e7039e177c276455b96761f941918bfa8a3f0fd403787e489db07a40f38103039e)))) (q (q (q (ReplayFast.packedGroup 6 0x4e617c813886cb00642144097812e1db20f8c76d06ca1daa04bcabd0ebd018603081f0812302441bc8519012d03761b7880e8183101c060405b81ba016a0e3c5c3038d047e2dd811e8447109c11140c1848e03021acc28506b10cde142833686cb1694571435f84f614fa1acc2a7066f1964223809d13060ff41fd86ba808b01a402240cb94fa1ab453e83830d22195c06540a98106138c05485fd066d0d4e3b182a6869f09bc3bf434589c213943cf427386f61aaa0d2c0f70349085e11a8ae8842b06ac139420d93be029c4da417385f219641064141842a085a080c0df07bd016626781410b7e040202bc17308ce2f442428bc500b2015a1a1c03b009e14b4038433985d20e6a0aec01d14a9015e02b84b882b7056c3f48a1882b7056c0ae87271409056e4bd815b1325045e1cf8116816302c42fc4333802618640d442bd8a1a0af2197c043069105161e88144864b11dc23e8a1a85a30ba416843238a8e07a210bc21707bd0c860d58bf2840f081c57b431f86b2148a16dc51305b50bf6267807b80fa01ec0d442e38876111428341a58b722f2436b81a483cf06ac0f342db8a22209a15dc2f90fe10a5e14b8a7683cb14440f2429386360d0a031c59900c50926142824885232aec5a6428d81ce134a144c4f3150e12bc33f41f98a5607e2143c56d0ef904ae015812a823f164408f417180a605c2009c0130779091e1f8824684ef0e4c21e427588120c92136c2830ea10966114876a818313e41ca80c10685071e28d819b038d095e21385991171030618f848b05820e5406084e684ab199455342518706098a126c3ef0af615f2124c2830ebd091e06482da84870a0c09b422f8ad619aa116caa50d2d088e33285c3154a2adc45c422189ea26ea10fc3f507c9086e11a85870b2a0fdc1b685b1094e12742aa85490896066c0e64219850a20220ffc28303fd083614182a6841312c41f9868883ff09fc5c9876083fb1ca43b941ef83de0d2c1a382c3162907de366853a83e3124c17e41ef8a022eb20f6c48904cd07ae048851483cb0dbc5ba41c78642136a0dfca7d0d1e0be440941bd837a242c2898824837b1464288882c8377105420b8256836f0e3436140d381a61a3c3e783c307822b5a0dac98509b105561368154835b0be4347881506e21b741e1862716950696148842c834715842cd418988460f8a0bcc957124a06cc49f41698346068421c81f682cf03f412c4161871a14ea0aac5bf106d051e31486df0d45050e2a68822827f28cc0b38a00827702443d341398d1e29f209bc2a70cb219744c18a99102904060d28b490346040420d412d851204b414382930f0904b61468782813301341ac8077013104ae22a816b14e5049626381d70325047e2b98568822f0fbc1ef40638296088a019c03f027500a61d28332801b103c1cf8b2b0ade0c0c1a34001927a000449a83a3074a00cc489800d038e24844a2802902f6250c03181fd022e04fa031c0331226000449a800d1242071c2098411022e0962014c001126a00340e3841308220e8c1d28063005207f40fd820d04b100a60008935001a071c4a284110826096c0e4894f1242103c0e9894906920cc44218853081e074c1a484130822098443c80290bb5018e0008935001a07244a781c7128a104403189530bb617243e089430066244c490816102da24ec4a6863b014224b2031c001126a00340e3841300531d04083400d800224d408f82490066244c0008935023e0a54499802902b205bc0bd817f1276250c4a6804908f604944a482f300c618240ea8147040208140068940824b000435a8934823f00cc000893507aa0f344a9811f024a05ec0bf8943129a16c42cf8435129a244c1e983cd12920c44266412580021f0c49a411f800224d4209811f128604944a68467026e041a092c933000224d408f894302f61bd44a483a90066244c1e983cd091e0bcc1888921073e1f7c207808311ee0d141a4855103d5047e01983d7079a08940774033800224d40be811f0f86000449a817d023e1d044a98411081e0e7c0e381c9128a176c4a785c90066253c490840f12920d241988878823f000449a8413023e24cc0928943000224d40be839f07aa0f3409c8bcd0dea10dc238894d1292254c2d883a90b3e1f240b181551275049600089350256000449a80eb0826047e0e3810680672cac2b78305068d0006000894301da244c096894b0066029449640339226047c49e863b1276057401581250c6a082431985f5025a252c0008943031200cc0d58411081e0e8c1d0839f07a607a42a58541129e25441b084db08b20aec261872d093e2524193868c825b047c49e8557000217cc4a1411f927a244c01580011286253422a816b024a18d4327811f05d20bd44a58921014204b4496894f028605e423a847b02d224ea0bcc49702eb16742ac85ee828714a4295839906b2254208fc94d122600ac0b581250c6a193c22a81431296047c4a884770932126c294858c8287050c489416982ea099a08fc93d0a8e2534489802b02d60494319860b0002250c0f48175023e24ea0a1c0a7124104b61cf82e905e625241a08c0e824b00cc0d58001128629cc22e845512a6050c4a64033824a117449e8001128600cc0d68913005606d40c4894d02f204b431a864f02d2079c49e41b5806606b4489802b024a) (ReplayFast.packedGroup 6 0x223409b877902a60e4434e8219111e212407e8240800f001c3f787f10ff61d7c13c8212800f1fec3af80c50fea1fc43af8a7d000e0c5c3474007806a021c3f88a7d0d2a1acc34d865f0d221a0c32b86930706023c3fb808b01121bf437c83ff080603dc079810902161fbc05f80bb0592001c3288259018e1fe41f086c108a22bec3f982b507ea095415482a7044a09a42e38677041209ac21781f70a6e11dc2c482ad0795096607b87ef017e113212ac56b09ba2dac400867709be082413540bb810229e415a82b913821fe201aca7d0d22195c37e86f9010e100c07980bb010200d453c40878fe229f4347809d083e2a0c3f68b4506a21fbc400808704a902ee16480ba817f1fc405f87ff04b21fb413e825d0c46200429e8b5d0ff1097619b87f084b3021c14283651001021e2df8086842713f43fb833701a62d1438e826b083e0e443fa408784b213f43fb8337050a04dc2ed85e709ba09ac1c680d304260aa43f7868f0d2a089407e83170cf61acc043850f0a760ca4247868b079e19a41b342598ad615e43fc841d0c962d1405c8c070fdd095605f87fe84270a141db420786f20fe2030c38b00c107360b18206825f07341654037806e04ba0e3c435038d083e40181ca8247048c2b283a8841b2ec412a40a9870a02a20a5c14b0685024e0498519042507461df81d0827709941c840a58532146409d85e2804b0294012820f12e10296052820c846f101c1a54215846e0e9a107c0a312d90296052847e802b083c00a41f1827e05ac4fd4137826e1de442c825d02e61fea09bc13703e2085442f842104b21a6453e8a7f10a2214c30f885684b307c415d868e842b09bc10a42238f9a0d2210ac13703e2085405f885c842b07c410a81370446215c0f8853d1786217a111c41d026e2d1410ac83f03e304dc12e8358826f1de43b781370ad62fa43bb83e104b20a943bf413783e2036412f8259026e085411a83f70ede03f43bc877f08420de40658773050e1ddc1cf89c10c3e12b41ba82b50ee2088c02e832b0ee90a1e3bc82590efe09741f0836e84bf096412e87790efe1df414383e906dd04de3b7825f0ec61de412c877f04ba04da143c56b17d20a1a152c42104ba092436742598ede09bc3b1876d039a1de438e85ff0cba1df454c853d090107c63b7876b0ef2163c13f82590eee0f8420e8ac1069e07c212cc76b0ede09fc3bc825d17d215ac335877f04de14f43b6877d04b20a92240ca7f0eed059e2df826f02cd11fe4ef80a1139110be29d897f085d045e1f1811688f712341d4437f8b22164c1e283ab0bb506ae0d58b7281830dfc06041ef83de0302110c221018111d62d080c088c319c4060405983560162171c1ab05c50cce19980c0838f071c06042898512030210dc21b018100b60d5802c82d306ac0b441a78356069a22fc73d018111760d584ba87230e44060445b83562d2222cc1ab0d5d0cd619a80c0889b1864060439d873a0302225ca2b018111260d58b8e852b06ac14a401b80360302223c1ab15690eae1d580c0887b13cc06041c983920302098c1310181082e0d5820a838b071406041c1838203020e1c1c30181066e0cd80c0833b067406041e38356078a0d0c1ab034110d627780c083c3078406044338356142a0e8c1d1018110c627f80c0826704cc06041cb83960302216c1ab0a0d06660cc80c0885320dc06044078a060302088caa102210b2e16580c087f30f8c2d842b394a2167c52f414583aa0512008c01105650dfe008837e83df00440f743e5802218ba144c011051108b6008822c8437004410d42238022088a1f1c011156d0f5e008844883e700440f9413d802204f2061c0110185036e00880da87a3004425140ff802203fa1e2c01115c90ef600889188777004435443af80221a921d6c01115390eae0088a868753004422543a787ee16c21d0cb6317020eea1a2c3450f52138c3d0438989f603021bcc70b0e360de438386e301ee2d141a8841d0e4a1c5c29e80bf0e410de638d86e3018a1c4438d81390df50d9619b862285071c1c13785bf116509ae135888a82ab0554060426b86ca22143fe885b0ef609ac4258a2f0506224a1b2ca7f0d1e02743fe877b04d62324425426b818a09ac43a42838ef614f405f889084d704e43fe40b3848a02cc2b385da84bf09ac060421984be0862138c28309a1073e17689a4839b09c4060410382060734060410f84ca0eb2008c01106c903260e7810f01831d6c06487d70fb202fc1bc87db07421bdc3e880c7180e1f745a280d3075e107c3f583890fce03043f043a1819214f43eb437986f21f6408687d302721f2a1bcc7d901921f5c1a880f117d2031c2b586bd04ba041a149c4f9052503263ec83e1083a10ac064868e83ef15ac2e481f6842712a409dca89042502461bc828301220fec1fc813b078a1c121bfc12116d10df619b877c86f71e2c05f88e086e706cc51240c98eb60be43e5403987e2032401c436f8b6a1ae2011c6e30dca008a06ec36f01ba1444358853286e315d41b6422184420742159c4110816120c572429787f60a5a149c38f0525051e0a38b00856302341c6837d06e1079604781e4836b0e342da81b5157d06de05f876a80331fbc0db876c80230ac4159801100322ffa1b8c38d0155054e3bc87451119054605f876c802b054c0a884410029)) (q (ReplayFast.packedGroup 6 0x4a409b89cf000a03ac095815903c60704516807314b600ec0268071143a0494323861101da022c52f830714ae00c41968084825704dc51c40eb826e273c51c813702b200144af896103c60704516807301d604a6133814b179503ae09b800502b2078c0e08a2d009a00ec038830514ae0c2452f82e9143a022c092818101d6191453282bd13dd001609b80050252056455481d0825304dc51c81df000a01d422e812880eb04dc23e847700e904a609b89cf000a077c503812914be155c31d85f3143a04ac31c862d174904ae09b8a5103be05745034129826e077c0648129133a00145038455025618ac31a81d50c9e051424d82e905e6295c1ad833d026e01dc4af8961087e2ae40238a1d175e2bdc0ee820114aa093c14d414582ea0012094c0050ab204dc00281f914be079c09b8a0708aa077c094862b03d205dc50e8145088628b20adc55503d101d652f863b1439001609b815b14be01d44ce8035000a28e20adc13714b614bc0a94127826e049c5034075826e077c503805d005628e40fe80750c76082450e8a5102b6049c09b8a0703be18ac0ea815d8bf6057203ac13714b6143c52f853108aa01d2104c137147215542f941fd83e6077c287807708b61f8a0f9c137019107be11c891c83bf04dc4f189cf03de07cc09b81d103be07e62ab800483bf04dc0e881df03ef056455441df826e273c0f9813703a2077c0bb8aa883bf04dc5038a5f139e00bc0e88a1d03be18e4316845d0d8907ce050899c83e30ba444c41ef826e278c4e780a314b5048e2318122814b04dc05241cf826e176a0c4c1f10311072e2238222838f110421d83c5085106e600e89ec836f11a4267842c836706cc4d18a6705e629aa0d9c1b313420bd453441b385de073a0d6ca3506e6271a0d3c03b064106264cb898712f105ce13183fd052d05b61cf85ce82c703f41164153806a09aa08bc3790aea15ec08b82e7075104ee0e582fd03a104464d481f9134d043e54880b2821b275c4e9852b13a9029605289c8821717442e2410986f6237a083cb6b052a301a082c261108103c64918955037224da065c17d03d101be0b781e8807f04dc28e400d826e003401f839f1656103c03780cb01e2101c1a340f1852a1472065c00d007e0e7c239835680df00341cf803f16560e541c783050ad6147405c826b0a4a026c065806f1255032e16d864b037901be48f80a112610036006841301ce041a006c06f0822176c065800c80df0f4c1e680f1007e0e7c5958341062601bc0e9803e81e300fc181839f165604741d187cd03a612940f740cb8f9a00fa006c39f007e2cac20783d5079a003423a85b10be100fe209803f017f04dc083403f823a10441d1839f07a60f3401f80e506220bc42598467096a082c2c181050be20a242ed40bb82fe07a2000c001124606cc4aa40ad9802301c0838413034d029651b81b913fd00860b680208123116c0168222811729440b18a1c8113297c4ce816d14a100b6016800b097900d601a876f0112214c0868858811300d43b7803510b204e400340358112022c01a828509fa001c09c82f90d1e0d7453f85e7012202fc05d887e81230be43478b8d07fa0fec0884089811600d400380910eea022427c88ea8113022c04485e70ef9022605280350ee60e0c0418a7d0d36185c056805d0492197c15482250d22195c00380910eea022456d84010eae29e406c8375043e07f2052c08b006a04dc1c48007049202443ba83910ee60e0c53e868f0d36260c32f85e70efa09c456d84f70b661d5c3b685db043e03f4085408b81e21dfc0458773000e00d4048824302761dd2045c0f10efe00d42f58a7d01961a6c32f80a501160422085c56b0215022e07e80890b2a00d409b83f701b2086c2b5808b021704dc3b88425035e1dda084c72b06a5029601a80f1014a1dd2078c0890bd6165401a837909fa03c44408427021229f41ae8a7f10f221b4444839503e50426049868e81e30a1401a81ad000d03161518a3a817f179c43b40bb90d60a4c4434089811202ec41d81b7006902ee05d8035011209fc05f87bd06f902fe087827f05521c74114884d0efa22545ae8743110d02ee00380350176024441a8391106604e43b540bb800e022401a809104da1df443f8139072221da044c0350112179c05d8035026e02fc062883d06a203c421240c58d8e2b243478a7d06ba21840628840817f1dac3bf877104fe0dda05dc0bf006a179c1bc861f0216042405d410b89620fbc21382dd07261f9413b80e3022d042601a8491021221e4128877e821309fc01a89750dba1b7c54c865f080a29f4113886f043e1ee205fc087006a02262f3808907860f041f088890b6a1ddc5458006817720d4052c091000d02262f380350da610ac34780890ed6024e17c8006811f04dc0e84089806a1b4c215868f13062d6c4ba877e810f15ec5f44035810e1de401a85e7111e09940b98006810f1de4142803506f2001c04488390b2a021c44785b5145e1a1c0498849044a21f40e3808f073e0fbc1b8824d0752036412b408f9106021c44785b50ef20a14003809310fa0e4443982f90d0228bc4248035011220e42ca813707ee086c06c856b0312219c045c4b1078e11bc3444089800e1de401a8b010c521b7c4ba85e7111d021e2f38035911a162c3bc803510fa023c0528006806b) (ReplayFast.packedGroup 6 0xba4169420585d20b3a049c3130125080e185809284030c3404941fd858e024a0fdc38f012507e61c9809283eb0c0c04941ed860a024a0f5c2c10125079e162809283c70bfc04941db8962024a036c06d0125072e2528092838b0b0c04941a78942024a0b4c4ab0125053e180809280cf019c049406b80d6024a09ac3ed012504ae170809282530b7c049412787e6024a04bc09702a5046e00081268207046c081411d81ca0222083c4b5012503f600083c50756073a056c40d017d0246595809107720602048c0c71655022e072803d0c42019c02cc379011100c629e8180804b029c0e7400183b205a400081a703b200c2000c00103b200c4047400183b200940838091084e174c000812b0159000601280910636109c0ec800101160162048c025023a00d40ec80fd012217bc1cc812908da13c41f18605089104a60ec8107817a041c0e540fd804a07640948413081a03f459b4129804a04a409580be8253174c18a4025804a076401a89c3026a00042368509029e03f607e8058804b076405e802500ee04a2012c03503b200940e2846708e61a142f741c583b2009401a839b023a17bc0e287cd0d0904a60ec808f025202f20eac30f012607540f181db1315078e17682f5131107561878093148e26341778a44838b02c42f784a1078905a604780bd020e05a20d0c341116d06262d481d48253041c0d0402d805a071202cc059051e0a7c094413f87ea024a010c189004204fc4c6405f81fa017a0d9c1b30355077e1aa809283bb107457f41db94860bcc52341d9806a079a0eac5ad03190746188809281171d2c0e8808a82230e5404940f18222269201bc55f006d00c6078803083a316fc0958c0681e3022c0788058830b2ccc05c8c0682bf035c1d6815e8067061401980ee839b101c04741c7811e2f7401841bd85b2054a0ddc0350bd906de16e8092835b1d1c049400389c2000a09ec19b033204f2086c10d014302844f34073933226444d48073040608ec15188968097012c57d81bc801b0e7c006856e82db05b42f383c881f303e407e891c8007099400141ab861e024a0cfcb3b01250416236850480c716fc09781f50466018c1dd8104832f13740f9410587562daa049c851012604120c9c4dd039d04160c98851032e041429e88410f7621b2082c85110ce065c1ac819f020a232c5df8900833f219c0c985e704d6067c06988c6833f064c2f3826b10a2219c5df880b0a2620420cbc8670f0e067c3ca8a7f032e1a3c3cc8983157a1d9a0cfc8510f0e09ec43381930a7a2fa4395822f0f35065e428827b10ce064c1f0855d0bce1e6a0a5c3d3081e258c0a589588127219c0cb809314fe1a3c4c1815305b21fca049c09310d9065e07e809910c9024e04981930a7a21920c9c19310d5024e4338a7f0d1e024c3b841938b3a06020c3c415039d060601a85ee82f3124c1c582fa82eb187413440d581b203540fd417181ae0afa0b2c2810d9102460488031011e17540db4091852a1f3404880bd0baa0b8c1d0869e82bf037c05f415d882e02fa0a5c01d06c5051618c81ea826f04dc0e3413b826e04ea078c13701e1000609b8000821f04dc08740ad826e02b209ac13702f104be09b81da825704dc22c4129826e06b2093c13706fd049609b845e816704dc059411b826e06aa081c137044103b609b846081d704dc1f240e3826e0cca065c1370da9032609b81ba817b04dc08140b1826e113a053c1371801028e09b844a813304dc212408b826e24e2009c1370025022609b83ae80eb04dc4f04073826e267a038c13714a501be09b8a3680bf04dc12d404b85b609aa024c12f006a079c018c137041d00561c68152800b04dc1754003826e28e409b800514c600544ce811b0006297a00ac137000a298c01889e3139e029c52d85470e75000e09b803113c60014531800301320c8c0be80c8800704dc01889e3002a28740258049139e296c00e8a5500be281c01786c50c5618cc0ea861100de061c52881cd0006054c1c2808480df04dc002861b14c5017e09b800514c605f430d404b826e001453181590c3500c609b8049139e005450e800514c6028c02580a114b626742a380cb026e00145318547139e281c064802f006207a40c5818714be2944093862b03aa073457b8a5504020814526824b053901260f38137000a15145314031826e0014531815902be07a42a08a5e802b04dc0028a63176e267400a854700de00c44f180a1139d00c609b8487063e032200ac137000a298c5db8015133900160958137000a2674018801594b6029c4e74005802a19f40024015826e00c452d8015000a257c4b089cf0092029c51c899d038201d40be803b009a03b400e8a2d00e2294452a84c700e60fd407181d9032607b43228a1d033e2ed2024c137139e00c452d80a313c500c609b8a39000a00c422e81c0806304dc00a8005145a2aa40bd817d02fe05bc4ce8a5f143a0c9402481d700622ee431e863f0c16193c02f8a5708a60bcc24d87d5056627bc14a8a6480bf1f340024031826e005409a8073139d005609b801513c604ac4e780a303ee296a00ac137147205640ad81370062267400289cf004e056452f808902ca287405e826702e20054516843714aa2934129823d0232131c0398bf903b2065c37f89ef00be02c43224031826e0564002895f12c2))) (q (q (ReplayFast.packedGroup 6 0x5ac48a409f955206c2048c141067502261cf8b71007d01ce0028584802700d4009833880db2dac2f64069935202844eb4065870a047202fc035009e17b202dc3e3020d013e002809080931d2c00c404380fa01a2014c559011d006e01a80138bda001601a85ef000a08641bc834704522cdc2078409063a061c05f83bb0b56169c0f88129020100360f4808e800b012400d8471000a010c0148013001900a609f83f10411004e1bc8001003600140e98065056a01242388029038203ec00980770132039c0f8811103c607d402d828c801b0de4000801b000a074c03280430052070410c800d089a30340af80ef0306054c14d828b0a4e1952006c3790002006c00281d300ca0ad40248471005207041d981f103f604440f181f501ce0a3404f805a800b000400d800d009211c401481c104320de41a48005167e102418d8741138203a407283bd01ce013c2b085a70b05013e0b880d7031e154c107401b8052006c10c8379039a013c1a48005167e156418d820f0812103c03e80c9019a03a406b83bc809f013c0738049009e07c40fd81cd00022aa404d81ed08de0ecc0fa81e303c20ad40c6805b805207ec57a80b902a60004024801b06d608641bc85ef023e169c025805b077a06641478a8f053e017a02dc14d00b6030414e828b00bf0434039404f8002073455481e102a601242b5802906d60de422680ad002600fc0718527051e0194027808902be2ce45bc81eb06ea0ec45bf82250b4601542c4800700be0fac1c3865b10b1017e446885d02ca1df2027c33d0012091c0f3809516f2083c0c4821702ad0126024804f15520732027c1d3024901260c08be906f204dc10f85bd07a200d401d82270432061c1a4804102aa00a410484370cc6083c2e6836907b6085201dc2270432061c1a4821f06f204440b481e3038a17bc06f811b104100a610c8001009200a401d804f030e0cbc02f813304120d2202fc2190092013c0c380a2809f012410c804f0e82074c002404f809211c401d8029000204c41048219000202f40f080c2807700ec1f782190bde156405e403b80920864000803b043e0ed42de847303a602f40f0817b02fe081c2f7403b843204ac024866104320de405e806502f6057c1ba402982d2006c01485bf00bd00a601d81fb022201b4059821906f217bc027803b009207ec088806d0e8202cc2f785a7043202c40948028816716f4085406d809208641bc8137043e061c2f7806d0147074c1a4406d8b7a00041bc813307a203f408d820702520384410403b844e056c2e8811103f608641bc803b009f0eec292834c807716a40248129009e010c01d81d0809f04a42d485a703f6012410c8661005302f40b78bab0919006e0518169005200040878565009e012400d80a3022208640478349063a02dc05a8211016617dc10e81e900da06340e58122816f08640148349063a105c204840f021e028c0888379016e04a41dd85ee816f0f7c40e8a75017d02ce1bc80b501b617da014c04f0092043c2e880a30aca00040f581e708de0cf42c185ad016619b409e8028816700042b280490c921034059813d033629d407140b3843202ca027c0a3021e08641bc800d01aa0cbc1a480f90cc207ac0f181ed081a02dc556891d0bee013c07f40d5801a043c23880a3022215941bc8409063a0ea409485ef0b4e03541ef40f9801a043c23885d1014604442b2821900020de4197834902c6106c33081e303ea07b455683d90b5a03e40b781c117620d3423d40f98aca08640008379017a063c00d80bf077a052453a400d8432103c00683488147028c07c810e8147043c05181f1017d058e2bc85ee8147086405180c386920c6c10740a3821e00042ac80c3081e028c0b640c38a8615642a985e7021e159410c8379000a0d240e68b3f048a29d42048aad08e21d04061822b02c502ce05980be821f08640874169824e056e08885ee821f043c113412b970e07ca083c1070429035e06b812a82a3062c0ad40ed847203b208ec38d10e5040e01a81e8805f00bc30340eb806a0882034cba906c1013e2ca805500b500f61c081528067080c04580928033212400c803302a2165411a803d009e0a7c5fe403d8066039401e8a7d0d36185c349866f00d205442ca80d907ee00fc02e81530eda1ed41398845084e05e41ef403d80d2210c1bc80e50112004c075803b007a00142a681e9020501a61bc806580d2019408e403382a20fdc0da83270eda006406c8235042e16541ba80b9032606fc599864b0ad60e9c0ed8169020e00cc0f481c6837f036411a8375108d064e05c8595046a03641bc81bf0023054c53e86950d660fdc599864b0ad60e9c24781690022064c0b041b58eda07740a9884f036a001a0eec53d0032085c05c884303ba211a0bcc2d7036e0f9c0bc4019803220ba10bc3f7042d04ae09583de803300640a888488033006411b853d109d08de3b6884916ba211a00cc849084200640a941dd8c9607742b582b5024905460a8884c8467049c0db8092845f06dc1b1413d849604f20d5c737035507761f081dc8217158c085422d80020d120e6c001039904de00081368453000411b412580020492113c0010739088e00083aa82ab00040aa4221800210ca10fc0010669086e000843c843300042034213800210c2107c2e90731082e17482cc8413) (ReplayFast.packedGroup 6 0x3423585d300d1003e00d8003011a0ad40548281001a0016213846b003e0254004801705ca013408280b3026a011c002821b001e2fa200fc00b01f601e400f8104801b000c01f805f019a023c0f9800d003a01dc0ac8a0900e22744536809501020bdc1728631008605d2015c003007e03344ef810313b601d4015826902a205dc32989eb05222772015c003007e033403a89df13b625cc13481030056194c0ac86be807f006c0708002807b29f40014039800608fc5244029802602ea00dc0290376000c00d80390a7a02dc211803d00e606dc01f403d8006014c085803d0f2101ce02988e5168a1e3201fc00300a6006c01c803f0b2a03641bc813f0b72208404b8073035a024c019848f00aa137406e885480e7165406c8235074a0e8c07e81ef00e500fe2ca80d9027e04a40d381bb000200cc06b809301ca00fa01cc00300ca00e4029401b80060194029801b007302b4058858b07d2107c1af8b7a803701ec06c8235010a270401c80870035021600180650026014c05b8085056e03041af8a66818300d4029407b8006019400980530c8201ec0dd853d016e0adc0428a66816f014c47680d30f1d00f6001841f06320402014c00310b200f40144097842615dc0e74093802606b4050405b81fe0012029c0030376033402d881b0eca29f40b987350d1e201440f867901b200c42ca82350222206440b8019035a014c05c803e80b7000c06681bb0002016c05887910a7a1edc08e829905f2041c476805d113e1a0435888e5042e03c405c848f08a2035c119405b800604e43b740538506201440c881f0d82049c2b5805300b61a2c0d38222810b0484020846b08de029c0e781ba804f000c06680a101c6292a002c093000a0742001c0970186019406080d5019e001c05b84d90d36185c347809d000602341408117097e2fac089802701ea03cc04280d10c1d03fe24780f081c3038400340418082048a06bc01301ad03e60be810281c3038407f8adf0379011e235804701f2067a062ca31018a01ba06bc0a1000a06dc0ef40bb836e028204bc0c1012e01940b980c2812f030404b80bb00ca04ac01d803101ae0f840c08235023615ac32580b9009504ae06980c28237073c0c084dd07ee1a2c247811a8147028c0a9401b80360b42050c15300360282092c14502a5048e00d82048243006c1054033803600ca045c01b0115047e00d8be2813f054c00d809e823b051c0a9411b885e054a075c01b01d5022600d808902a5037606e8152822f0ac40a9411183ca054a030c06102a5043e0b08152815302a40a9405780ae054a086c2db02a5042e0d2815281a7034c0a9406982a6006c0344109900e054a02ac05502a5041e1578152820b006c45b4047808e054a080c9f902a503fe368815281f3054c00d8b9e81e314e40a940ef80362dc2074cb6502a5039e00d827481c72e9c0a940e18a26054a06dc4e302a5035e00d887081ab006c38940cf80361c3a066c38502a5032e29a8152819314dc0a940c380361dca060c01b10e502f629d81528177006c43c4097803620ca001c01b02a6025c00140b78036214a032c1530036019205ac095045d02ce00d847881631e4400d88df019e23d2056c79311ea006c5e98108814714a405d40438472010a050c529072d00660c2801880c7018c00c409f8a52041204cc12f0031025e29482208123059c00c40898a5208b203ec239012d01ee11c812c80af14a402b407384722eea036c239175101a6294819080b70db400c40558a5202c2029cb6b0031014622680188097301c00c40478a520cfa01dc5bf003100d611c829e805320c442c81730edd00860cd8018801f0e7c028811700aa120c1eb81a2800b0014007805f001b00d400640058026001402f800f029e07b40fa802103fa2fa40638c0d03e60264226812101f60eb40d4852705360a2c0a98047167215fc2e380f109d62834507852b14150016007801303c6017c0f98053000a07ec16a80910012002c04a836909aa00ea002c00f000a00a4025840b00b5012e0298029072e0cf4007800500be012c0f980690836135c01d4069819617b2029c0350026071421c805f001e07cc1cb842700a6029c01f844d00f5014e02f800f011e07a40f9801303ea07b40348077012a014c073818c80d3003c002806d002607141cb805f001e01f201dc05f001e07cc01d8b7105aa002c22681a88077004c0028029007617b2025c41100b50016025800507460222025c05f001e11bc0f980290026078c22284d5033a012c1cb82d508ae1832025c46f00e5001602f800f08de07cc014801303da0dac15a809f0882158c05080050b9a06a400580fb05aa07ec05f820d01720a3c0258068814315942b18005025d027e02f800f08de07cc04f8073098a301c2c2409f88de06a4005807305a90226237807301110016014829f0bda301c00284c480fb07ec0f181f300fa0da4293800b04620b52014c00f00be00a202dc1cf0bd9003e009809f03f2003c1a0805b017e17b407d85d5158e025400481a080b7031c2e5400f88d6004c04f81f90682078c05085050ba6050c044842700be2fa40d085cb001e301c09d81e900b617ba050c4c90c19027e1a0854d072d024620b8b71017d008600981f503da017c0ac809f03ee017c00981ed03ea245c010815903c6053c048895b126e)) (q (ReplayFast.packedGroup 5 0x1de40dd8031000206ec001800d00760a0c15081810122026404b80210cda0f8c02880df01de024c00740038376000400580e90d1e19e40038003001a0a0c34a86b3002a03640098181046a165402880b901ca00443d1800501e2123c06b4013806206ea006c00b01d21a3c4c1807c8013001c006803d0d1e027400488c90025002600081bb007a002434a86b30d1e02740028181022e232402e803b01ae123c02a84dd021d004e04680a1013606ec00b804f003d0036006801301c6043400c8065011a0284013809b0372279200cc0130032209a009c007000200141b5802900260be43db813f0d62017402d4001800206ea001c1250005004600880028033042400d400d850a006a005c41f00050026140801a800b00640db813f000a08040728019036e04fc002820100d6019c02c4005800a006409f81b700660064232811f01de0024005815d0169001600c800d018e007402f815d014e01440cf822f00da00140f94019800600ac00080cd001a1de400c804f13821ddc15b8b33035e290c05c856b0392009200cc003005600343bc841f01d21a5435986930cde0f9c00080cd006a27043bb82b71666006450889d900c202e4017875702ba02fc0578045005a03ec1728022806b00ac01b8035009500de0638040806b000c0068779083e03a4349866f07ce0ad4030875701161a54359815d005a0f745968180805b000c066836106c6143c0368197019100ae006802a801f000c00d8001019a024401681ff1476070c007402d8006006c00080910042033406c823500c6040c062401d800603340ec801c805700fc3bf401d81d60224524400f8006299c536833113a100360038003003600fc06684270502052c006800f005600b401a810303b200740ac8a0914ce01c42af8114806b000c01f80cd00de290c4ff80a5006d00b600d80030502033401a802d01d6036c5244035803a028c07c81b2805b000c06689c90006006c0668a43055600ac046828100fe020401c802d144e046401a8625097e044c07980d10c02191c0ca84c1098e027c52580e7009100d600180cd007200b45138a430662185435980ab00ba075424780570196075c50a402b8036000c0468281019a03dc464874d0c4a020c30a86b30156017401581d501da290c01c848f00ae00b419880cb142a075c513402b8006033400e81b314ce123c19880bc801f006c001800d019a0a0404689e5003e000c06689df03b2003a00fc003019a277c05180f90355005e00180cd13be0764015400d8036000c0468281019a0ad4054805f001a2794007c0350055003600d8003056a023405480cd0502052c213800f0832) (ReplayFast.packedGroup 0 0x12)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17697 : (runProg 6 (evenMask 217) (s17697,get4 s17697 0) p17697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h63 h64 h70 h76 h78 h80 h87 h90 h110 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5519 u26 26) u87 87) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1360,(R Z7429 u24 24),Z1360,Z1360⟩,(R u45 Z2309 45),Z3325⟩,⟨⟨(R u8 Z260 8),(R (R Z5636 u26 26) u90 90),(R u8 Z260 8),(R u8 Z260 8)⟩,Z1580,(R u113 Z2603 113),Z3707⟩,⟨⟨(R u109 Z664 109),Z5805,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1874,Z2779,(R (R Z4384 u87 87) u96 96)⟩,⟨⟨Z1029,Z6797,Z1029,Z1029⟩,Z2063,(R Z2995 u90 90),(R Z5247 u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5549 u87 87) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1410,Z7552,Z1410,Z1410⟩,(R u45 Z2332 45),Z3462⟩,⟨⟨(R u8 Z354 8),(R Z5668 u96 96),(R u8 Z354 8),(R u8 Z354 8)⟩,(R (R (R (R Z1623 u79 79) u87 87) u96 96) u127 127),Z2662,Z3794⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6050 u70 70),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z1930 109),(R (R Z2835 u87 87) u127 127),(R (R Z4458 u26 26) u90 90)⟩,⟨⟨(R Z1089 u87 87),Z6856,(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u109 (R u107 Z2139 107) 109),(R Z3073 u64 64),(R Z5290 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5599 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1477,(R Z7664 u24 24),Z1477,Z1477⟩,(R u113 Z2512 113),Z3517⟩,⟨⟨(R u76 Z489 76),(R (R Z5712 u96 96) u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1768,Z2681,Z3854⟩,⟨⟨Z957,Z6406,Z957,Z957⟩,Z1981,Z2873,Z4596⟩,⟨⟨Z1122,(R Z6962 u70 70),Z1122,Z1122⟩,(R u43 Z2213 43),(R u109 Z3150 109),(R (R Z5350 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5617 u26 26) u90 90),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1523,Z7788,Z1523,Z1523⟩,(R u113 Z2549 113),Z3620⟩,⟨⟨(R u76 Z594 76),(R Z5765 u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,(R u107 Z1819 107),Z2749,(R (R Z4200 u79 79) u87 87)⟩,⟨⟨Z997,Z6588,Z997,Z997⟩,Z2043,(R u113 Z2921 113),(R (R Z5223 u79 79) u87 87)⟩,⟨⟨Z1240,Z7139,Z1240,Z1240⟩,(R u43 Z2243 43),(R (R u63 (R Z3235 u47 47) 63) u64 64),Z5478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5526 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1368,Z7462,Z1368,Z1368⟩,(R u109 Z2319 109),Z3351⟩,⟨⟨(R u8 Z302 8),(R (R Z5641 u26 26) u90 90),(R u8 Z302 8),(R u8 Z302 8)⟩,Z1584,(R u113 Z2616 113),Z3719⟩,⟨⟨Z735,(R Z5828 u112 112),Z735,Z735⟩,Z1882,Z2783,(R (R Z4428 u26 26) u90 90)⟩,⟨⟨Z1033,(R Z6822 u24 24),Z1033,Z1033⟩,(R u8 Z2067 8),Z2999,(R (R Z5268 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5570 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1420,(R Z7574 u24 24),Z1420,Z1420⟩,(R (R Z2457 u16 16) u47 47),Z3467⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z5678,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),Z2666,Z3813⟩,⟨⟨(R Z905 u26 26),(R Z6078 u70 70),(R Z905 u26 26),(R Z905 u26 26)⟩,Z1949,Z2840,Z4490⟩,⟨⟨(R Z1094 u87 87),Z6860,(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2175,(R u128 Z3089 128),(R Z5308 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5603 u26 26) u90 90) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1497,(R Z7674 u24 24),Z1497,Z1497⟩,(R u113 Z2518 113),Z3553⟩,⟨⟨(R u76 Z500 76),(R Z5720 u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1774,(R u113 Z2708 113),Z3863⟩,⟨⟨Z970,Z6422,Z970,Z970⟩,(R (R Z1994 u70 70) u110 110),(R u128 Z2877 128),Z4616⟩,⟨⟨Z1134,(R (R Z6976 u24 24) u70 70),Z1134,Z1134⟩,(R u43 Z2224 43),Z3176,Z5405⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5621 u26 26) u90 90),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1544 u14 14) u26 26),Z7798,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,(R u113 Z2553 113),Z3637⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z5771 u96 96),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,Z1837,Z2757,(R Z4220 u79 79)⟩,⟨⟨Z1004,Z6654,Z1004,Z1004⟩,Z2048,Z2942,(R (R Z5229 u79 79) u87 87)⟩,⟨⟨(R (R (R Z1252 u72 72) u87 87) u96 96),Z7152,(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,(R u43 Z2248 43),(R u128 (R (R Z3312 u96 96) u127 127) 128),Z5488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5533 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1389,Z7468,Z1389,Z1389⟩,(R u109 Z2323 109),Z3378⟩,⟨⟨(R u8 Z310 8),(R (R Z5647 u26 26) u90 90),(R u8 Z310 8),(R u8 Z310 8)⟩,(R u63 Z1588 63),Z2645,Z3759⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5854 u112 112),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z1887,(R u63 Z2795 63),(R (R Z4438 u26 26) u90 90)⟩,⟨⟨Z1063,Z6836,Z1063,Z1063⟩,Z2078,(R u107 Z3028 107),(R (R (R Z5272 u79 79) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5588 u26 26) u90 90) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u76 Z1447 76),(R Z7646 u24 24),(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u49 Z2490 49),Z3493⟩,⟨⟨(R u1 Z414 1),Z5691,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u113 (R u65 Z1720 65) 113),Z2671,Z3826⟩,⟨⟨Z921,Z6158,Z921,Z921⟩,Z1962,Z2852,Z4540⟩,⟨⟨Z1102,Z6871,Z1102,Z1102⟩,Z2195,Z3102,(R Z5333 u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5608 u26 26) u90 90) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1507,Z7737,Z1507,Z1507⟩,(R u49 Z2524 49),Z3598⟩,⟨⟨(R u43 Z530 43),Z5735,(R u43 Z530 43),(R u43 Z530 43)⟩,Z1780,(R u113 Z2718 113),Z3875⟩,⟨⟨(R Z983 u87 87),Z6438,(R Z983 u87 87),(R Z983 u87 87)⟩,(R Z2018 u47 47),Z2882,Z4686⟩,⟨⟨(R Z1147 u70 70),(R Z7010 u70 70),(R Z1147 u70 70),(R Z1147 u70 70)⟩,(R u107 Z2230 107),(R u128 Z3185 128),(R (R (R Z5433 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5626 u26 26) u90 90),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u78 Z1565 78),Z7820,(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R u113 Z2557 113),Z3656⟩,⟨⟨Z618,(R Z5776 u96 96),Z618,Z618⟩,Z1851,Z2768,(R Z4246 u79 79)⟩,⟨⟨Z1017,(R Z6736 u24 24),Z1017,Z1017⟩,(R u8 Z2053 8),(R Z2972 u26 26),(R (R (R Z5238 u26 26) u79 79) u90 90)⟩,⟨⟨(R Z1278 u26 26),(R Z7399 u24 24),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u107 (R u76 Z2272 76) 107),(R u128 (R (R Z3316 u96 96) u112 112) 128),(R (R (R (R Z5511 u26 26) u87 87) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5545 u87 87) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1398,Z7522,Z1398,Z1398⟩,(R u109 Z2327 109),Z3412⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5658 u112 112),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u63 Z1592 63),Z2651,Z3763⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6005,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u45 Z1892 45),(R u63 Z2807 63),(R (R (R Z4449 u26 26) u90 90) u112 112)⟩,⟨⟨Z1076,Z6845,Z1076,Z1076⟩,(R (R Z2100 u72 72) u112 112),(R u107 Z3045 107),(R Z5281 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5593 u26 26) u90 90) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1466,(R Z7656 u24 24),Z1466,Z1466⟩,(R u113 Z2507 113),Z3500⟩,⟨⟨Z459,(R Z5700 u112 112),Z459,Z459⟩,Z1749,Z2676,Z3842⟩,⟨⟨Z932,(R Z6304 u24 24),Z932,Z932⟩,Z1967,(R (R Z2865 u24 24) u64 64),(R (R Z4572 u96 96) u112 112)⟩,⟨⟨Z1112,(R (R Z6934 u24 24) u70 70),Z1112,Z1112⟩,(R Z2204 u110 110),(R u63 (R u45 Z3121 45) 63),(R (R Z5344 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5612 u26 26) u90 90) u96 96) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1516,Z7782,Z1516,Z1516⟩,(R u49 Z2529 49),Z3614⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5757 u96 96),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,(R u43 Z1789 43),(R u113 Z2726 113),Z3883⟩,⟨⟨Z989,(R Z6470 u24 24),Z989,Z989⟩,Z2032,(R u128 Z2886 128),(R Z5202 u79 79)⟩,⟨⟨Z1163,(R Z7016 u70 70),Z1163,Z1163⟩,(R u107 Z2236 107),Z3202,(R (R (R Z5438 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5630 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1575,(R u49 Z2578 49),Z3680⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5791 u112 112),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z1859,Z2774,(R (R (R Z4369 u26 26) u87 87) u90 90)⟩,⟨⟨Z1022,Z6783,Z1022,Z1022⟩,(R u8 Z2058 8),Z2984,(R (R (R (R Z5242 u26 26) u79 79) u90 90) u112 112)⟩,⟨⟨(R Z1302 u90 90),Z7419,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u45 Z2299 45),Z3321,(R (R (R Z5515 u26 26) u87 87) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5521 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1361,(R Z7430 u24 24),Z1361,Z1361⟩,(R u45 Z2310 45),Z3327⟩,⟨⟨(R u8 Z263 8),(R (R (R Z5638 u26 26) u90 90) u112 112),(R u8 Z263 8),(R u8 Z263 8)⟩,(R u63 Z1581 63),(R u113 Z2604 113),Z3708⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z5807 u112 112),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,Z1875,Z2780,(R Z4414 u87 87)⟩,⟨⟨Z1030,Z6800,Z1030,Z1030⟩,(R u8 Z2064 8),(R Z2996 u90 90),(R (R Z5248 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5557 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1411,(R Z7569 u24 24),Z1411,Z1411⟩,(R u45 Z2334 45),Z3463⟩,⟨⟨(R u8 Z357 8),(R Z5669 u96 96),(R u8 Z357 8),(R u8 Z357 8)⟩,Z1626,Z2663,Z3800⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6054 u24 24) u70 70),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z1931 109),(R Z2836 u87 87),(R (R Z4460 u26 26) u90 90)⟩,⟨⟨(R Z1090 u87 87),Z6857,(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u109 (R u107 Z2140 107) 109),(R Z3075 u64 64),(R Z5292 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5600 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1493,(R Z7667 u24 24),Z1493,Z1493⟩,(R u113 Z2513 113),Z3519⟩,⟨⟨(R u78 Z492 78),(R Z5714 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1769,(R u49 Z2682 49),Z3858⟩,⟨⟨Z958,Z6410,Z958,Z958⟩,(R Z1990 u110 110),(R u128 Z2874 128),(R Z4601 u112 112)⟩,⟨⟨Z1125,(R Z6967 u70 70),Z1125,Z1125⟩,(R u43 Z2214 43),(R u109 Z3151 109),(R Z5358 u112 112)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5618 u26 26) u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1528,Z7791,Z1528,Z1528⟩,(R u113 Z2550 113),Z3632⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5768 u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R u107 Z1827 107),Z2750,(R (R (R Z4202 u26 26) u79 79) u90 90)⟩,⟨⟨Z998,Z6606,Z998,Z998⟩,Z2044,(R u113 Z2924 113),(R (R Z5224 u79 79) u87 87)⟩,⟨⟨(R (R (R Z1248 u72 72) u87 87) u96 96),Z7141,(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,(R u43 Z2244 43),(R (R u63 (R Z3236 u47 47) 63) u64 64),Z5481⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5529 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1369,Z7463,Z1369,Z1369⟩,(R u109 Z2320 109),Z3357⟩,⟨⟨(R u8 Z305 8),(R (R (R Z5643 u26 26) u90 90) u112 112),(R u8 Z305 8),(R u8 Z305 8)⟩,(R u63 Z1585 63),(R u113 Z2617 113),Z3735⟩,⟨⟨Z738,Z5839,Z738,Z738⟩,Z1884,Z2784,(R (R (R Z4430 u26 26) u90 90) u96 96)⟩,⟨⟨Z1034,(R Z6823 u24 24),Z1034,Z1034⟩,(R u8 Z2068 8),(R u63 (R u43 Z3005 43) 63),(R (R Z5269 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5572 u87 87) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1422,Z7584,Z1422,Z1422⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3488⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z5687,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,(R u49 (R u1 Z1688 1) 49),Z2668,Z3816⟩,⟨⟨Z906,(R Z6090 u70 70),Z906,Z906⟩,Z1955,Z2841,Z4492⟩,⟨⟨Z1095,Z6863,Z1095,Z1095⟩,Z2176,(R u128 Z3090 128),(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5604 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1503,(R Z7675 u24 24),Z1503,Z1503⟩,(R u113 Z2521 113),Z3555⟩,⟨⟨(R u78 Z503 78),Z5723,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1775,(R u113 Z2712 113),Z3866⟩,⟨⟨Z971,Z6426,Z971,Z971⟩,(R (R Z1995 u70 70) u110 110),Z2879,Z4624⟩,⟨⟨(R Z1142 u70 70),(R (R Z6977 u24 24) u70 70),(R Z1142 u70 70),(R Z1142 u70 70)⟩,(R (R u43 Z2225 43) u47 47),(R Z3179 u64 64),(R (R (R Z5418 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5622 u26 26) u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u78 Z1553 78),Z7803,(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u113 Z2554 113),Z3639⟩,⟨⟨(R u76 Z605 76),(R Z5772 u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,Z1840,Z2759,(R Z4224 u79 79)⟩,⟨⟨Z1005,Z6658,Z1005,Z1005⟩,Z2049,Z2946,(R (R (R Z5235 u26 26) u79 79) u90 90)⟩,⟨⟨(R (R Z1253 u72 72) u96 96),Z7158,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,(R u43 Z2250 43),(R u128 (R (R (R Z3313 u96 96) u112 112) u127 127) 128),Z5503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5536 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1391,Z7474,Z1391,Z1391⟩,(R u109 Z2324 109),Z3392⟩,⟨⟨Z320,(R (R Z5648 u26 26) u90 90),Z320,Z320⟩,Z1589,Z2647,Z3760⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5978,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z1888,(R u63 Z2796 63),(R (R Z4439 u26 26) u90 90)⟩,⟨⟨Z1065,Z6839,Z1065,Z1065⟩,Z2081,(R u107 Z3033 107),(R (R Z5274 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5590 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1448,(R Z7647 u24 24),Z1448,Z1448⟩,(R u49 Z2496 49),Z3495⟩,⟨⟨(R u65 Z440 65),(R Z5693 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u113 (R u65 Z1723 65) 113),Z2673,Z3829⟩,⟨⟨Z922,Z6182,Z922,Z922⟩,Z1964,(R Z2861 u64 64),(R Z4560 u96 96)⟩,⟨⟨Z1103,Z6872,Z1103,Z1103⟩,Z2201,Z3105,(R Z5336 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5609 u26 26) u90 90) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1513,Z7770,Z1513,Z1513⟩,(R u49 Z2525 49),Z3601⟩,⟨⟨(R u43 Z531 43),(R Z5738 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1781,(R u113 Z2719 113),Z3880⟩,⟨⟨(R Z984 u87 87),Z6442,(R Z984 u87 87),(R Z984 u87 87)⟩,(R Z2020 u47 47),(R u128 Z2883 128),Z4688⟩,⟨⟨Z1159,(R Z7011 u70 70),Z1159,Z1159⟩,(R u107 Z2232 107),(R u128 Z3186 128),(R (R Z5435 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5627 u26 26) u90 90) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1567 u90 90) u96 96),(R u113 Z2558 113),Z3672⟩,⟨⟨(R u45 Z631 45),(R Z5777 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1853,Z2769,(R Z4248 u79 79)⟩,⟨⟨Z1019,Z6742,Z1019,Z1019⟩,Z2054,Z2973,(R (R (R Z5239 u26 26) u79 79) u90 90)⟩,⟨⟨Z1292,Z7402,Z1292,Z1292⟩,(R u107 Z2276 107),Z3317,(R (R (R Z5512 u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5546 u87 87) u96 96) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1399,Z7534,Z1399,Z1399⟩,(R (R u109 Z2328 109) u110 110),Z3413⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z5665 u96 96),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,(R (R (R Z1619 u79 79) u87 87) u96 96),Z2652,Z3764⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6006,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 Z1918 109),Z2816,(R (R (R Z4450 u26 26) u90 90) u112 112)⟩,⟨⟨Z1077,Z6850,Z1077,Z1077⟩,(R (R Z2101 u72 72) u112 112),(R Z3047 u127 127),(R Z5283 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5595 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1467,(R Z7661 u24 24),Z1467,Z1467⟩,(R u113 Z2508 113),Z3501⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R Z5708 u96 96),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,Z1754,Z2677,Z3843⟩,⟨⟨(R Z933 u90 90),Z6350,(R Z933 u90 90),(R Z933 u90 90)⟩,Z1969,(R (R Z2866 u24 24) u64 64),(R Z4580 u96 96)⟩,⟨⟨Z1113,(R Z6937 u70 70),Z1113,Z1113⟩,(R Z2206 u110 110),(R u109 Z3137 109),(R (R Z5345 u26 26) u90 90)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5613 u26 26) u90 90) u96 96),Z139,Z139⟩,⟨Z1517,Z7783,Z1517,Z1517⟩,(R u49 Z2530 49),Z3616⟩,⟨⟨(R u107 Z554 107),(R Z5758 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1807,Z2731,Z3884⟩,⟨⟨Z991,(R Z6474 u24 24),Z991,Z991⟩,Z2035,Z2893,(R (R (R Z5209 u26 26) u79 79) u90 90)⟩,⟨⟨Z1165,Z7076,Z1165,Z1165⟩,(R u107 Z2238 107),(R Z3209 u110 110),(R (R Z5441 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5632 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u63 Z1576 63),(R u49 Z2579 49),Z3682⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5799,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z1862,Z2775,(R (R (R Z4370 u26 26) u87 87) u90 90)⟩,⟨⟨Z1026,Z6784,Z1026,Z1026⟩,(R u8 Z2059 8),Z2986,(R (R (R Z5243 u26 26) u79 79) u90 90)⟩,⟨⟨(R Z1304 u90 90),(R Z7424 u24 24),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 Z2300 45),Z3322,(R (R (R (R Z5516 u26 26) u87 87) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5522 u87 87) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1362,Z7444,Z1362,Z1362⟩,(R u45 Z2311 45),Z3328⟩,⟨⟨(R Z272 u14 14),(R (R Z5639 u26 26) u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,(R u63 Z1582 63),(R u113 Z2605 113),Z3712⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5808 u112 112),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,Z1876,Z2781,(R Z4416 u87 87)⟩,⟨⟨Z1031,Z6812,Z1031,Z1031⟩,(R u8 Z2065 8),(R Z2997 u90 90),(R (R Z5258 u79 79) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5566 u87 87),Z35,Z35⟩,⟨Z1413,(R Z7570 u24 24),Z1413,Z1413⟩,(R u45 Z2337 45),Z3464⟩,⟨⟨(R u8 Z360 8),(R Z5670 u96 96),(R u8 Z360 8),(R u8 Z360 8)⟩,(R (R Z1648 u16 16) u64 64),Z2664,Z3810⟩,⟨⟨Z883,(R (R Z6056 u24 24) u70 70),Z883,Z883⟩,Z1939,(R (R Z2837 u87 87) u127 127),(R (R Z4462 u26 26) u90 90)⟩,⟨⟨(R Z1091 u87 87),Z6858,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u109 (R u107 Z2141 107) 109),(R Z3077 u64 64),(R Z5299 u79 79)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z5601 u26 26) u90 90),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1494,(R Z7668 u24 24),Z1494,Z1494⟩,(R u113 Z2515 113),Z3521⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z5718,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,Z1770,(R u49 Z2688 49),Z3860⟩,⟨⟨Z959,Z6414,Z959,Z959⟩,(R (R Z1991 u70 70) u110 110),(R u128 Z2875 128),(R Z4603 u112 112)⟩,⟨⟨Z1128,(R (R Z6973 u24 24) u70 70),Z1128,Z1128⟩,(R u43 Z2222 43),(R Z3153 u127 127),Z5399⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5619 u26 26) u90 90),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1534,Z7792,Z1534,Z1534⟩,(R u113 Z2551 113),Z3633⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5769 u96 96) u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R u107 Z1828 107),Z2754,(R (R (R Z4204 u26 26) u79 79) u90 90)⟩,⟨⟨Z999,Z6630,Z999,Z999⟩,Z2046,(R u113 Z2928 113),(R (R (R Z5225 u79 79) u87 87) u96 96)⟩,⟨⟨(R (R Z1249 u87 87) u96 96),Z7146,(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,(R u43 Z2245 43),(R u63 (R Z3237 u47 47) 63),Z5482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5530 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1387,Z7464,Z1387,Z1387⟩,(R u109 Z2321 109),Z3372⟩,⟨⟨(R u8 Z308 8),(R (R (R Z5644 u26 26) u90 90) u112 112),(R u8 Z308 8),(R u8 Z308 8)⟩,Z1586,Z2626,Z3756⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5840,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z1885,Z2786,(R (R Z4434 u26 26) u90 90)⟩,⟨⟨Z1039,(R Z6824 u24 24),Z1039,Z1039⟩,(R u8 Z2069 8),(R u43 Z3009 43),(R (R Z5270 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5573 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1431,Z7601,Z1431,Z1431⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3489⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z5688 u112 112),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,(R u49 (R u1 Z1694 1) 49),Z2669,Z3817⟩,⟨⟨(R Z907 u26 26),Z6118,(R Z907 u26 26),(R Z907 u26 26)⟩,Z1956,Z2843,Z4506⟩,⟨⟨Z1100,Z6869,Z1100,Z1100⟩,Z2177,(R u128 Z3091 128),(R (R (R Z5327 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5605 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1505,Z7701,Z1505,Z1505⟩,Z2522,Z3557⟩,⟨⟨Z512,Z5726,Z512,Z512⟩,Z1778,(R u113 Z2713 113),Z3868⟩,⟨⟨Z972,Z6430,Z972,Z972⟩,Z1996,(R u128 Z2880 128),Z4668⟩,⟨⟨(R Z1145 u70 70),(R (R Z6978 u24 24) u70 70),(R Z1145 u70 70),(R Z1145 u70 70)⟩,(R u107 Z2226 107),(R Z3181 u64 64),(R Z5423 u87 87)⟩⟩,⟨⟨⟨Z183,(R (R Z5623 u26 26) u90 90),Z183,Z183⟩,⟨Z1554,Z7804,Z1554,Z1554⟩,(R u113 Z2555 113),Z3651⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5774 u96 96) u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,Z1849,Z2763,(R Z4232 u79 79)⟩,⟨⟨Z1009,(R (R Z6719 u24 24) u70 70),Z1009,Z1009⟩,Z2051,Z2958,(R (R (R Z5236 u26 26) u79 79) u90 90)⟩,⟨⟨(R Z1275 u26 26),Z7160,(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u107 Z2270 107),(R u128 (R (R (R Z3314 u96 96) u112 112) u127 127) 128),(R (R (R Z5509 u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5542 u87 87) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1394,(R Z7506 u24 24),Z1394,Z1394⟩,(R u109 Z2325 109),Z3395⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z5650 u26 26) u90 90),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,(R u63 Z1590 63),Z2648,Z3761⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5982 u24 24),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1889,Z2797,(R (R Z4444 u26 26) u90 90)⟩,⟨⟨Z1067,Z6842,Z1067,Z1067⟩,Z2087,(R u107 Z3035 107),(R Z5279 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5591 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u76 Z1449 76),(R Z7652 u24 24),(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u49 Z2505 49),Z3496⟩,⟨⟨(R u65 Z446 65),Z5696,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1731,Z2674,Z3830⟩,⟨⟨(R Z930 u90 90),Z6298,(R Z930 u90 90),(R Z930 u90 90)⟩,Z1965,(R Z2863 u24 24),(R Z4566 u96 96)⟩,⟨⟨Z1104,(R (R Z6889 u24 24) u70 70),Z1104,Z1104⟩,(R Z2202 u110 110),(R u63 (R u45 Z3108 45) 63),(R (R Z5341 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5610 u26 26) u90 90) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1514,Z7772,Z1514,Z1514⟩,(R u49 Z2526 49),Z3602⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5754 u96 96),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,Z1782,(R u113 Z2720 113),Z3881⟩,⟨⟨(R Z985 u87 87),(R Z6458 u24 24),(R Z985 u87 87),(R Z985 u87 87)⟩,(R Z2021 u47 47),(R u128 Z2884 128),Z4716⟩,⟨⟨Z1160,(R Z7012 u70 70),Z1160,Z1160⟩,(R u107 Z2233 107),(R u128 Z3195 128),(R (R Z5436 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5628 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1572,Z2575,Z3675⟩,⟨⟨(R u45 Z633 45),(R (R Z5780 u96 96) u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1856,Z2770,Z4338⟩,⟨⟨Z1020,Z6758,Z1020,Z1020⟩,(R u8 Z2056 8),Z2975,(R (R (R Z5240 u26 26) u79 79) u90 90)⟩,⟨⟨Z1293,(R Z7411 u24 24),Z1293,Z1293⟩,(R u107 (R u76 Z2277 76) 107),Z3318,(R (R (R Z5513 u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5547 u87 87) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1400,Z7535,Z1400,Z1400⟩,(R u45 Z2330 45),Z3417⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z5666 u96 96),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,(R (R (R Z1620 u87 87) u96 96) u127 127),Z2659,Z3765⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6008,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z1924 109),Z2819,(R (R (R Z4451 u26 26) u90 90) u112 112)⟩,⟨⟨Z1078,Z6852,Z1078,Z1078⟩,(R u45 (R u43 Z2103 43) 45),Z3052,(R Z5286 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5596 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1468,(R Z7662 u24 24),Z1468,Z1468⟩,(R u113 Z2509 113),Z3505⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z5710 u96 96),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,Z1755,Z2679,Z3845⟩,⟨⟨(R Z934 u90 90),(R Z6402 u24 24),(R Z934 u90 90),(R Z934 u90 90)⟩,Z1970,(R u128 Z2868 128),(R Z4582 u96 96)⟩,⟨⟨Z1114,(R Z6942 u70 70),Z1114,Z1114⟩,(R u43 Z2210 43),(R u109 Z3139 109),(R (R (R Z5347 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5614 u26 26) u90 90) u96 96),Z141,Z141⟩,⟨Z1519,Z7784,Z1519,Z1519⟩,(R u49 Z2531 49),Z3618⟩,⟨⟨(R u107 Z558 107),(R Z5759 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u107 Z1815 107),Z2734,Z3885⟩,⟨⟨Z992,(R Z6476 u24 24),Z992,Z992⟩,Z2038,(R u49 Z2898 49),(R Z5216 u79 79)⟩,⟨⟨Z1166,Z7089,Z1166,Z1166⟩,(R u107 Z2239 107),(R (R u63 (R Z3232 u47 47) 63) u64 64),Z5461⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z5633 u26 26) u90 90) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1578,(R u49 Z2588 49),Z3684⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5800,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z1863,Z2776,(R (R (R Z4371 u26 26) u87 87) u90 90)⟩,⟨⟨Z1027,Z6787,Z1027,Z1027⟩,Z2060,Z2993,(R (R (R Z5244 u26 26) u79 79) u90 90)⟩,⟨⟨(R Z1305 u90 90),(R Z7425 u24 24),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u45 Z2301 45),Z3323,(R (R (R Z5517 u26 26) u87 87) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5525 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1365,Z7457,Z1365,Z1365⟩,(R (R u45 Z2312 45) u47 47),Z3333⟩,⟨⟨Z300,(R (R Z5640 u26 26) u90 90),Z300,Z300⟩,Z1583,(R u113 Z2614 113),Z3716⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z5812,(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,Z1879,Z2782,(R (R Z4426 u26 26) u90 90)⟩,⟨⟨Z1032,(R Z6819 u24 24),Z1032,Z1032⟩,Z2066,(R Z2998 u90 90),(R Z5259 u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5567 u87 87) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1418,(R Z7572 u24 24),Z1418,Z1418⟩,(R u109 (R u107 Z2419 107) 109),Z3465⟩,⟨⟨(R u8 Z366 8),(R Z5675 u112 112),(R u8 Z366 8),(R u8 Z366 8)⟩,(R (R (R Z1649 u16 16) u24 24) u64 64),Z2665,Z3811⟩,⟨⟨(R Z904 u26 26),(R Z6074 u70 70),(R Z904 u26 26),(R Z904 u26 26)⟩,Z1943,(R (R Z2838 u87 87) u127 127),(R Z4474 u96 96)⟩,⟨⟨Z1093,Z6859,Z1093,Z1093⟩,Z2155,(R u128 Z3079 128),(R Z5301 u79 79)⟩⟩,⟨⟨⟨Z88,(R (R Z5602 u26 26) u90 90),Z88,Z88⟩,⟨Z1496,(R Z7673 u24 24),Z1496,Z1496⟩,(R u113 Z2516 113),Z3524⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z5719,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,Z1772,(R u49 Z2694 49),Z3861⟩,⟨⟨Z960,Z6418,Z960,Z960⟩,(R (R Z1993 u70 70) u110 110),Z2876,Z4614⟩,⟨⟨Z1132,(R (R Z6974 u24 24) u70 70),Z1132,Z1132⟩,(R u43 Z2223 43),Z3158,(R Z5403 u112 112)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (R Z5620 u26 26) u90 90) u112 112),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1540 u14 14) u26 26),Z7797,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,(R u113 Z2552 113),Z3635⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5770 u96 96),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,(R u107 Z1830 107),Z2756,(R (R Z4216 u79 79) u96 96)⟩,⟨⟨Z1003,Z6638,Z1003,Z1003⟩,Z2047,(R u113 Z2937 113),(R (R Z5226 u79 79) u87 87)⟩,⟨⟨(R (R (R Z1251 u72 72) u87 87) u96 96),Z7149,(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,(R u43 Z2247 43),(R u128 Z3301 128),Z5485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5532 u87 87) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1388,Z7465,Z1388,Z1388⟩,(R u109 Z2322 109),Z3375⟩,⟨⟨(R u8 Z309 8),(R (R (R Z5645 u26 26) u90 90) u112 112),(R u8 Z309 8),(R u8 Z309 8)⟩,(R u63 Z1587 63),Z2628,Z3758⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5841,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z1886,Z2787,(R (R Z4437 u26 26) u90 90)⟩,⟨⟨Z1040,Z6833,Z1040,Z1040⟩,Z2076,(R u63 (R u43 Z3018 43) 63),(R (R Z5271 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5587 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1435 u26 26),Z7608,(R Z1435 u26 26),(R Z1435 u26 26)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3491⟩,⟨⟨Z406,Z5690,Z406,Z406⟩,(R u113 (R u65 Z1714 65) 113),Z2670,Z3823⟩,⟨⟨(R Z908 u26 26),Z6148,(R Z908 u26 26),(R Z908 u26 26)⟩,Z1959,Z2846,(R Z4516 u96 96)⟩,⟨⟨Z1101,Z6870,Z1101,Z1101⟩,Z2178,Z3093,(R (R Z5330 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5606 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1506,Z7708,Z1506,Z1506⟩,(R u49 Z2523 49),Z3585⟩,⟨⟨(R u43 Z525 43),Z5732,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1779,(R u113 Z2714 113),Z3874⟩,⟨⟨Z982,Z6434,Z982,Z982⟩,(R Z2017 u47 47),(R u128 Z2881 128),Z4680⟩,⟨⟨(R Z1146 u70 70),(R Z7005 u70 70),(R Z1146 u70 70),(R Z1146 u70 70)⟩,(R u107 Z2228 107),(R Z3182 u64 64),(R (R Z5431 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z5625 u26 26) u90 90),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u78 Z1555 78),Z7818,(R u78 Z1555 78),(R u78 Z1555 78)⟩,(R u113 Z2556 113),Z3654⟩,⟨⟨(R u76 Z615 76),(R Z5775 u96 96),(R u76 Z615 76),(R u76 Z615 76)⟩,Z1850,Z2764,(R Z4240 u79 79)⟩,⟨⟨Z1016,(R Z6725 u70 70),Z1016,Z1016⟩,Z2052,(R Z2970 u26 26),(R (R (R (R Z5237 u26 26) u79 79) u90 90) u96 96)⟩,⟨⟨(R Z1276 u26 26),Z7261,(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u107 Z2271 107),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R (R (R Z5510 u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5544 u87 87) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1395,(R Z7507 u24 24),Z1395,Z1395⟩,(R u109 Z2326 109),Z3399⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z5653 u96 96),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,(R u63 Z1591 63),Z2650,Z3762⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5984 u24 24),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1890,(R u63 Z2802 63),(R (R Z4446 u26 26) u90 90)⟩,⟨⟨Z1068,Z6843,Z1068,Z1068⟩,(R (R Z2099 u72 72) u112 112),(R u107 Z3041 107),(R (R Z5280 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5592 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u76 Z1459 76),(R Z7654 u24 24),(R u76 Z1459 76),(R u76 Z1459 76)⟩,(R u113 Z2506 113),Z3498⟩,⟨⟨(R u65 Z449 65),(R Z5698 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1742,Z2675,Z3831⟩,⟨⟨(R Z931 u90 90),(R Z6302 u24 24),(R Z931 u90 90),(R Z931 u90 90)⟩,Z1966,(R (R Z2864 u24 24) u64 64),(R Z4568 u96 96)⟩,⟨⟨Z1105,(R Z6933 u70 70),Z1105,Z1105⟩,(R Z2203 u110 110),(R u45 Z3115 45),(R (R Z5343 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5611 u26 26) u90 90) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1515,Z7778,Z1515,Z1515⟩,(R u49 Z2528 49),Z3613⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5755 u96 96),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,Z1784,(R u113 Z2725 113),Z3882⟩,⟨⟨(R Z988 u87 87),(R Z6460 u24 24),(R Z988 u87 87),(R Z988 u87 87)⟩,(R Z2022 u47 47),Z2885,(R (R (R Z5195 u26 26) u79 79) u90 90)⟩,⟨⟨Z1161,(R Z7013 u70 70),Z1161,Z1161⟩,(R u107 Z2234 107),(R u128 Z3197 128),(R (R Z5437 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5629 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1574,(R u49 Z2576 49),Z3679⟩,⟨⟨(R u45 Z634 45),Z5790,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1858,Z2772,Z4358⟩,⟨⟨Z1021,(R Z6781 u24 24),Z1021,Z1021⟩,Z2057,Z2983,(R (R (R Z5241 u26 26) u79 79) u90 90)⟩,⟨⟨(R Z1301 u90 90),Z7414,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u107 (R u76 Z2278 76) 107),Z3320,(R (R (R Z5514 u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5548 u87 87) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1409,Z7546,Z1409,Z1409⟩,(R u45 Z2331 45),Z3460⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5667 u96 96) u112 112),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R (R (R (R Z1622 u79 79) u87 87) u96 96) u127 127),Z2660,Z3793⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6018,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z1925 109),(R Z2834 u127 127),(R (R (R Z4452 u26 26) u90 90) u112 112)⟩,⟨⟨Z1088,Z6853,Z1088,Z1088⟩,(R u109 (R u107 Z2129 107) 109),Z3067,(R Z5288 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5598 u26 26) u90 90) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1471,(R Z7663 u24 24),Z1471,Z1471⟩,(R u113 Z2511 113),Z3506⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z5711 u96 96),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,Z1756,Z2680,Z3847⟩,⟨⟨Z936,(R Z6404 u24 24),Z936,Z936⟩,Z1975,Z2870,Z4592⟩,⟨⟨Z1115,(R (R Z6959 u24 24) u70 70),Z1115,Z1115⟩,(R u43 Z2212 43),(R u109 Z3141 109),(R (R Z5349 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z147 8),(R (R (R Z5615 u26 26) u90 90) u96 96),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1521,Z7787,Z1521,Z1521⟩,(R u49 Z2532 49),Z3619⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5763 u96 96) u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R u107 Z1818 107),Z2748,Z3886⟩,⟨⟨Z993,Z6586,Z993,Z993⟩,Z2041,(R u49 Z2902 49),(R (R (R (R Z5222 u26 26) u79 79) u87 87) u90 90)⟩,⟨⟨Z1167,(R Z7112 u24 24),Z1167,Z1167⟩,(R u107 Z2241 107),(R (R u63 (R Z3234 u47 47) 63) u64 64),Z5475⟩⟩,⟨⟨⟨(R u8 Z251 8),(R (R Z5635 u26 26) u90 90),(R u8 Z251 8),(R u8 Z251 8)⟩,(R u63 Z1579 63),(R u113 Z2602 113),Z3688⟩,⟨⟨(R u109 Z663 109),(R Z5802 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1864,Z2778,(R Z4379 u87 87)⟩,⟨⟨Z1028,(R Z6794 u24 24),Z1028,Z1028⟩,(R u8 Z2062 8),(R Z2994 u90 90),(R (R (R Z5245 u26 26) u79 79) u90 90)⟩,⟨⟨Z1306,(R Z7428 u24 24),Z1306,Z1306⟩,(R u45 Z2308 45),Z3324,(R (R (R Z5518 u26 26) u87 87) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17697 ok17697)
