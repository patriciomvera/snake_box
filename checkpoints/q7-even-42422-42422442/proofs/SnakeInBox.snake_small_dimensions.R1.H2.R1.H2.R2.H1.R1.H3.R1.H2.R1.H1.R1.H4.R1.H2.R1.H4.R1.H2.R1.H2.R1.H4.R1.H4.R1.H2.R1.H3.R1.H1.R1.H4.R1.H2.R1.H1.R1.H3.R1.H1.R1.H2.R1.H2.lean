import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s19324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864783497096069160) (lf 57349) (lf 57349)) (node (lf 16174686377) (lf 1144024264971386952) (lf 16174686377) (lf 16174686377)) (lf 2023623) (lf 69827243663423)) (node (node (lf 1187973) (lf 116557897203796) (lf 1187973) (lf 1187973)) (node (lf 137451705688234) (lf 1062927584633257998) (lf 137451705688234) (lf 137451705688234)) (lf 7315726437) (lf 3424567)) (node (node (lf 12416393353) (lf 7379517371482252951582) (lf 12416393353) (lf 12416393353)) (node (lf 7822338331541218279556) (lf 1098979475960266800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040943819) (lf 3408249)) (node (node (lf 128104984289445) (lf 918844286689706056) (lf 128104984289445) (lf 128104984289445)) (lf 100949364644900102929465414) (lf 132507057660081) (lf 107214598504502))) (node (node (node (lf 2483101701) (lf 131952939237488) (lf 2483101701) (lf 2483101701)) (node (lf 8929061901273685835922) (lf 131949449314400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 14564270233) (lf 17248944320)) (node (node (lf 13892722831) (lf 6862945483724127797272) (lf 13892722831) (lf 13892722831)) (node (lf 69823216705567) (lf 134148203708436) (lf 69823216705567) (lf 69823216705567)) (lf 16443547813) (lf 3342661)) (node (node (lf 1581209) (lf 9371846796239801221150) (lf 1581209) (lf 1581209)) (node (lf 57730333745221) (lf 1153051258925187122) (lf 57730333745221) (lf 57730333745221)) (lf 1080994218402152620) (lf 3408255)) (node (node (lf 11611234443) (lf 837769594302578742) (lf 11611234443) (lf 11611234443)) (lf 62127843434573) (lf 16846315699) (lf 109964249989192))) (node (node (node (lf 4765048839) (lf 954865385248292922) (lf 4765048839) (lf 4765048839)) (node (lf 101717107957927) (lf 17180647484) (lf 101717107957927) (lf 101717107957927)) (lf 6241820749) (lf 3408153)) (node (node (lf 11879456905) (lf 8855274908481676066840) (lf 11879456905) (lf 11879456905)) (node (lf 12819292319) (lf 1153019372147982372) (lf 12819292319) (lf 12819292319)) (lf 1908841) (lf 3318163)) (node (node (lf 1026915284114751620) (lf 94569275064360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668971721) (lf 140753864425588) (lf 128107668971721) (lf 128107668971721)) (lf 132507192058063) (lf 131954482741360)) (node (node (lf 11879669903) (lf 1144014369366933558) (lf 11879669903) (lf 11879669903)) (lf 696403) (lf 7986896951) (lf 139648916504672))) (node (node (node (lf 6198790635083801870468) (lf 1080973871396290632) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106115288604825) (lf 828759097586614280) (lf 106115288604825) (lf 106115288604825)) (lf 876645) (lf 3211559)) (node (node (lf 3691192343) (lf 1143997876692320280) (lf 3691192343) (lf 3691192343)) (node (lf 1597507) (lf 101166210318374) (lf 1597507) (lf 1597507)) (lf 132506789159081) (lf 3309929)) (node (node (lf 57727649128487) (lf 837769597792239670) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 1071986461069115452) (lf 1679437) (lf 1679437)) (lf 62129722695761) (lf 954870333990141982)) (node (node (lf 1071961176731369638) (lf 1144016568390189114) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 729111) (lf 1007675) (lf 83572548370456)))) (node (node (node (node (lf 1106053) (lf 954855489643642920) (lf 1106053) (lf 1106053)) (node (lf 132503030833321) (lf 954875279242330188) (lf 132503030833321) (lf 132503030833321)) (lf 1777753) (lf 14093884494345342271550)) (node (node (lf 1679493) (lf 139647641436256) (lf 1679493) (lf 1679493)) (node (lf 4362575931) (lf 101166075904020) (lf 4362575931) (lf 4362575931)) (lf 7315693637) (lf 3244351)) (node (node (lf 2080595987) (lf 819742001653530654) (lf 2080595987) (lf 2080595987)) (node (lf 5302198343) (lf 140749300006960) (lf 5302198343) (lf 5302198343)) (lf 1941613) (lf 3506553)) (node (node (lf 101716705222793) (lf 1080977171810222158) (lf 101716705222793) (lf 101716705222793)) (lf 114912858300615) (lf 141303419117745) (lf 102265520914490))) (node (node (node (lf 4630814725) (lf 864791193677463606) (lf 4630814725) (lf 4630814725)) (node (lf 3422855189) (lf 116009617293350) (lf 3422855189) (lf 3422855189)) (lf 1007699) (lf 3293443)) (node (node (lf 13892706439) (lf 954857689203769368) (lf 13892706439) (lf 13892706439)) (node (lf 106115691405495) (lf 6494001601647080685604) (lf 106115691405495) (lf 106115691405495)) (lf 7986815079) (lf 3391821)) (node (node (lf 319523) (lf 954849988864278558) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 129754720993340) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1080994217999302828) (lf 107212988088350)) (node (node (lf 8633913990596238000266) (lf 864791190456238134) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 62127843418185) (lf 8121131093) (lf 1080976073842098252))) (node (node (node (lf 11208417415) (lf 1144016569598197818) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669479) (lf 936823494652624904) (lf 135802102669479) (lf 135802102669479)) (lf 778319) (lf 3522841)) (node (node (lf 14027202705) (lf 864774697781821464) (lf 14027202705) (lf 14027202705)) (node (lf 1581121) (lf 1062950678135930916) (lf 1581121) (lf 1581121)) (lf 66527500738601) (lf 3473761)) (node (node (lf 10847144904496058220550) (lf 7084387486198430908456) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7969930299079227113608) (lf 1062957271447273532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16175194319) (lf 139647641436227)) (node (node (lf 16040468647) (lf 8855301948771138011194) (lf 16040468647) (lf 16040468647)) (lf 1990867) (lf 17114783975) (lf 139651063988344))) (node (node (node (lf 7379454317793767399556) (lf 954875280852942924) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101717040758936) (lf 7674647250169005228040) (lf 101717040758936) (lf 101717040758936)) (lf 1925349) (lf 3326247)) (node (node (lf 12282175639) (lf 6862945487022662680606) (lf 12282175639) (lf 12282175639)) (node (lf 1663171) (lf 1062940778772791334) (lf 1663171) (lf 1663171)) (lf 1049465172316979368) (lf 3244397)) (node (node (lf 57727112224777) (lf 1144014372453990454) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094493458500) (lf 140753863868476) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 13577312605488510992464) (lf 1144021518340046878)) (node (node (lf 1071961176328683662) (lf 918839883542921280) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 974919) (lf 17114816747) (lf 819742003264143390)))) (node (node (node (node (lf 1138823) (lf 1144006673993547816) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 9372026965513663807564) (lf 1466419) (lf 1466419)) (lf 5973385241) (lf 9445881521099733975230)) (node (node (lf 43432789794827) (lf 774706007527112728) (lf 43432789794827) (lf 43432789794827)) (node (lf 35738356244535) (lf 101167015542804) (lf 35738356244535) (lf 35738356244535)) (lf 15906709733) (lf 3408193)) (node (node (lf 10551960982613777399830) (lf 8855274911780210950174) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 101167015624754) (lf 13490512007) (lf 13490512007)) (lf 7584194637) (lf 3375485)) (node (node (lf 6789194545579406164104) (lf 131952938975328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8781650092566125297862) (lf 9445818464106941382832) (lf 1144016568389754938))) (node (node (node (lf 1351813) (lf 100065222590518) (lf 1351813) (lf 1351813)) (node (lf 7852236837) (lf 17181597880) (lf 7852236837) (lf 7852236837)) (lf 104576584825608356753915930) (lf 3178761)) (node (node (lf 1187983) (lf 6863008534118911098904) (lf 1187983) (lf 1187983)) (node (lf 140200686117047) (lf 1153012775078117412) (lf 140200686117047) (lf 140200686117047)) (lf 6912794663) (lf 3424597)) (node (node (lf 1400995) (lf 1080950779504492574) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 1044949475108126800) (lf 128106595147973) (lf 128106595147973)) (lf 69826438291535) (lf 102265521307706)) (node (node (lf 130303739125925) (lf 918834385984782390) (lf 130303739125925) (lf 130303739125925)) (lf 132505178595533) (lf 16443654356) (lf 1144027568137027662))) (node (node (node (lf 40133852209159) (lf 105562780729408) (lf 40133852209159) (lf 40133852209159)) (node (lf 9076653869361651925158) (lf 7674584199774221926408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2089183) (lf 3490079)) (node (node (lf 115460667523219) (lf 9371846792941266337816) (lf 115460667523219) (lf 115460667523219)) (node (lf 175926223011888) (lf 1071946878650122276) (lf 175926223011888) (lf 175926223011888)) (lf 108807751488355205487820840) (lf 3162467)) (node (node (lf 12282290311) (lf 918826689403387944) (lf 12282290311) (lf 12282290311)) (node (lf 8560262142083443753096) (lf 1062963868517138492) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9372026984762366017742) (lf 107212585041944)) (node (node (lf 16040419495) (lf 9371864826031473524794) (lf 16040419495) (lf 16040419495)) (lf 102762974726248130400632900) (lf 1693419988264583272) (lf 819738704729260056))) (node (node (node (lf 2885902347) (lf 1144026465202847820) (lf 2885902347) (lf 2885902347)) (node (lf 34638710399027) (lf 1062924286098374664) (lf 34638710399027) (lf 34638710399027)) (lf 1990887) (lf 3309867)) (node (node (lf 12282224791) (lf 819749700785061918) (lf 12282224791) (lf 12282224791)) (node (lf 42336097181701) (lf 1153055656166457382) (lf 42336097181701) (lf 42336097181701)) (lf 7315742763) (lf 3244399)) (node (node (lf 92919941079177) (lf 900825490133680192) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980293) (lf 9003074085033454960744) (lf 13758980293) (lf 13758980293)) (lf 132507192107185) (lf 131954482970736)) (node (node (lf 1369155863667154984) (lf 1080969471202164800) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 1827033) (lf 7852630077) (lf 927828394321231902)))) (node (node (node (node (lf 1597579) (lf 112161729937484) (lf 1597579) (lf 1597579)) (node (lf 133603213631667) (lf 1080980466318442580) (lf 133603213631667) (lf 133603213631667)) (lf 8120901705) (lf 141304358904001)) (node (node (lf 1216014782356905994) (lf 8855148807692109463576) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 69823350956087) (lf 12348522516) (lf 69823350956087) (lf 69823350956087)) (lf 16443613413) (lf 3547567)) (node (node (lf 1302681) (lf 864777996316704798) (lf 1302681) (lf 1302681)) (node (lf 57729259987013) (lf 1062947375842558002) (lf 57729259987013) (lf 57729259987013)) (lf 132507057873069) (lf 3506557)) (node (node (lf 8560118009301034107016) (lf 139649520484472) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8781650092016033906830) (lf 16577896691) (lf 954870336271843392))) (node (node (node (lf 1006706695) (lf 864793392700719162) (lf 1006706695) (lf 1006706695)) (node (lf 34638307581975) (lf 130856044576828) (lf 34638307581975) (lf 34638307581975)) (lf 137453853360330) (lf 3326217)) (node (node (lf 97316511015049) (lf 819738703118647320) (lf 97316511015049) (lf 97316511015049)) (node (lf 140200551866551) (lf 1153018272636338212) (lf 140200551866551) (lf 140200551866551)) (lf 15638257831) (lf 3473751)) (node (node (lf 774711505958748292) (lf 1144001175227400222) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128107132035269) (lf 140753059119208) (lf 128107132035269) (lf 128107132035269)) (lf 13503584177088541540430) (lf 109964250185800)) (node (node (lf 15906250925) (lf 1080963973644025910) (lf 15906250925) (lf 15906250925)) (lf 132505178546321) (lf 8523817079) (lf 131948912312355))) (node (node (node (lf 79791760605869319544422404) (lf 918844284810657864) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9076653868811560468630) (lf 828753600028393480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401457348696) (lf 3227941)) (node (node (lf 1677893637) (lf 954846690329395224) (lf 1677893637) (lf 1677893637)) (node (lf 12953526449) (lf 828759099599880230) (lf 12953526449) (lf 12953526449)) (lf 132506789404873) (lf 3342691)) (node (node (lf 26940786663461) (lf 954855486422417448) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167996939) (lf 1062977062656868412) (lf 5167996939) (lf 5167996939)) (lf 62129856946225) (lf 878304192522305566)) (node (node (lf 16040583335) (lf 1080966172667281466) (lf 16040583335) (lf 16040583335)) (lf 118761551708356) (lf 2056315) (lf 918817896531591192))) (node (node (node (lf 13624500363) (lf 113259362320462) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550665754) (lf 9002947931467330224136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1990851) (lf 3244337)) (node (node (lf 1261056275853262868) (lf 94568603975710) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 117111747322053) (lf 8707718980185845383210) (lf 117111747322053) (lf 117111747322053)) (lf 16846266603) (lf 3482023)) (node (node (lf 101716168335497) (lf 105564659777600) (lf 101716168335497) (lf 101716168335497)) (lf 15906480325) (lf 132507191877809) (lf 900819985864507427)) (node (node (lf 11879686289) (lf 918844281589432392) (lf 11879686289) (lf 11879686289)) (lf 1728711) (lf 1711434935858593852) (lf 86871083253790))))) (node (node (node (node (node (lf 90117) (lf 900812294115098664) (lf 90117) (lf 90117)) (node (lf 16174817457) (lf 1144024264971583560) (lf 16174817457) (lf 16174817457)) (lf 1630359) (lf 14093884496544902529118)) (node (node (lf 1417361) (lf 1144030863249358932) (lf 1417361) (lf 1417361)) (node (lf 137451504287914) (lf 1071934784022216718) (lf 137451504287914) (lf 137451504287914)) (lf 7047258181) (lf 3506487)) (node (node (lf 14564139161) (lf 7822239229252087496734) (lf 14564139161) (lf 14564139161)) (node (lf 8412634141899923931268) (lf 936845484885508144) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040943787) (lf 3424633)) (node (node (lf 101716168319113) (lf 1080973873275338824) (lf 101716168319113) (lf 101716168319113)) (lf 100948774286038799349235726) (lf 141303419314385) (lf 900827140340645946))) (node (node (node (lf 4630585349) (lf 11543904376) (lf 4630585349) (lf 4630585349)) (node (lf 4094058533) (lf 1144046255204073568) (lf 4094058533) (lf 4094058533)) (lf 761931) (lf 3187075)) (node (node (lf 10671480971) (lf 756688306724732952) (lf 10671480971) (lf 10671480971)) (node (lf 69823216672799) (lf 17180360724) (lf 69823216672799) (lf 69823216672799)) (lf 15369543845) (lf 3375433)) (node (node (lf 1581201) (lf 7822338308443889827870) (lf 1581201) (lf 1581201)) (node (lf 48933166948361) (lf 1153055656971763762) (lf 48933166948361) (lf 48933166948361)) (lf 8855504637150434525356) (lf 3441023)) (node (node (lf 15772000427) (lf 9371783759039157452854) (lf 15772000427) (lf 15772000427)) (lf 53331750412361) (lf 2007157) (lf 1144024264971190307))) (node (node (node (lf 9597689991) (lf 102264245846074) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091751) (lf 17181696060) (lf 105015777091751) (lf 105015777091751)) (lf 761941) (lf 3424537)) (node (node (lf 14026940553) (lf 837753101628162072) (lf 14026940553) (lf 14026940553)) (node (lf 17114325175) (lf 101166076100644) (lf 17114325175) (lf 17114325175)) (lf 66528037642343) (lf 3375457)) (node (node (lf 1368103) (lf 94569275260968) (lf 1368103) (lf 1368103)) (node (lf 119311039013001) (lf 1062953972912341052) (lf 119311039013001) (lf 119311039013001)) (lf 16175194343) (lf 10939924600)) (node (node (lf 16040468651) (lf 7379562422871689527354) (lf 16040468651) (lf 16040468651)) (lf 942163) (lf 8523800631) (lf 139651063988320))) (node (node (node (lf 7379382255801213173892) (lf 109960827437128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 864792845495894168) (lf 792708305234821128) (lf 864792845495894168) (lf 864792845495894168)) (lf 876647) (lf 3227943)) (node (node (lf 3691241495) (lf 1143997876692516888) (lf 3691241495) (lf 3691241495)) (node (lf 565315) (lf 1044936279760633894) (lf 565315) (lf 565315)) (lf 1080992019110461640) (lf 3342697)) (node (node (lf 57727112241161) (lf 864791195556511798) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 1099008059235991612) (lf 59928551710789) (lf 59928551710789)) (lf 62129722695729) (lf 107212987695134)) (node (node (lf 1071953479747289230) (lf 900825485033406528) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 974931) (lf 8523833459) (lf 1143997877900525592)))) (node (node (node (node (lf 1138821) (lf 92368641196072) (lf 1138821) (lf 1138821)) (node (lf 132504104607917) (lf 1080976068271931468) (lf 132504104607917) (lf 132504104607917)) (lf 6510288981) (lf 141304358985975)) (node (node (lf 1679533) (lf 131951059992688) (lf 1679533) (lf 1679533)) (node (lf 499771) (lf 90163980304404) (lf 499771) (lf 499771)) (lf 7315693605) (lf 3277119)) (node (node (lf 3959676955) (lf 9371765731446508404766) (lf 3959676955) (lf 3959676955)) (node (lf 6912860231) (lf 1153035865627951152) (lf 6912860231) (lf 6912860231)) (lf 7584194667) (lf 3539321)) (node (node (lf 128105521225897) (lf 116559776055380) (lf 128105521225897) (lf 128105521225897)) (lf 114912858300559) (lf 9445818464107210014896) (lf 107214866743354))) (node (node (node (lf 1122437) (lf 900819990696493110) (lf 1122437) (lf 1122437)) (node (lf 7852154917) (lf 116010288382000) (lf 7852154917) (lf 7852154917)) (lf 1007691) (lf 3326211)) (node (node (lf 13892837519) (lf 94568201322520) (lf 13892837519) (lf 13892837519)) (node (lf 12953575611) (lf 828753601907441700) (lf 12953575611) (lf 12953575611)) (lf 7047274535) (lf 3359055)) (node (node (lf 352291) (lf 8855392005370522796062) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 134152767569980) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1957999) (lf 107213659177000)) (node (node (lf 97318390292645) (lf 8855301946572114755638) (lf 97318390292645) (lf 97318390292645)) (lf 62128917192781) (lf 958549) (lf 112163273244748))) (node (node (node (lf 13356032135) (lf 918839886764146752) (lf 13356032135) (lf 13356032135)) (node (lf 100617327796375) (lf 6125057697579801018376) (lf 100617327796375) (lf 100617327796375)) (lf 1040479) (lf 3359007)) (node (node (lf 11879456905) (lf 8855301930079440338968) (lf 11879456905) (lf 11879456905)) (node (lf 35738356260913) (lf 1098979475154960420) (lf 35738356260913) (lf 35738356260913)) (lf 66528037642313) (lf 3490145)) (node (node (lf 12282306727) (lf 837761896110571560) (lf 12282306727) (lf 12282306727)) (node (lf 8560226109437932765320) (lf 1071964470836232252) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17114718443) (lf 139651064135806)) (node (node (lf 16040468623) (lf 900822186498523194) (lf 16040468623) (lf 16040468623)) (lf 1728659) (lf 17114783927) (lf 711652313672171544))) (node (node (node (lf 1138699) (lf 112159850496076) (lf 1138699) (lf 1138699)) (node (lf 864792845495894168) (lf 101164197052424) (lf 864792845495894168) (lf 864792845495894168)) (lf 1990885) (lf 3162411)) (node (node (lf 10671546515) (lf 756691605259616286) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 1071947978161750054) (lf 1613893) (lf 1613893)) (lf 1080992019110232232) (lf 3309933)) (node (node (lf 57727649128457) (lf 864793394579767354) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124504285802504266) (lf 1153055657777070142) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 13577312605488510795824) (lf 107213658980392)) (node (node (lf 1450033) (lf 8855355995265201438784) (lf 1450033) (lf 1450033)) (lf 581655) (lf 17114816699) (lf 837756401773658142)))) (node (node (node (node (lf 1204359) (lf 102266125287482) (lf 1204359) (lf 1204359)) (node (lf 3959873587) (lf 113257751511118) (lf 3959873587) (lf 3959873587)) (lf 6510288969) (lf 9445881521099197104318)) (node (node (lf 43432789794823) (lf 6715326495137909162008) (lf 43432789794823) (lf 43432789794823)) (node (lf 35738356244511) (lf 97860561813524) (lf 35738356244511) (lf 35738356244511)) (lf 16443580645) (lf 3440961)) (node (node (lf 10551960982613777399822) (lf 837756400163045406) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 882806693980307506) (lf 15503843527) (lf 15503843527)) (lf 7315693645) (lf 3391869)) (node (node (lf 8560118009301034123428) (lf 11543707744) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8191291231262545068174) (lf 9445818463007429755056) (lf 900827140743299136))) (node (node (node (lf 1613957) (lf 1080963975791640630) (lf 1613957) (lf 1613957)) (node (lf 7852236821) (lf 127557509644348) (lf 7852236821) (lf 7852236821)) (lf 2056415) (lf 3211529)) (node (node (lf 11879456911) (lf 7084369463003828371480) (lf 11879456911) (lf 11879456911)) (node (lf 17114341567) (lf 828759099465662500) (lf 17114341567) (lf 17114341567)) (lf 16040927463) (lf 3490133)) (node (node (lf 1466531) (lf 86869472444446) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 1062963873617641552) (lf 128107132035271) (lf 128107132035271)) (lf 13503584177088541573222) (lf 102264245608506)) (node (node (lf 15906218155) (lf 954863183003811894) (lf 15906218155) (lf 15906218155)) (lf 132505178595529) (lf 16443539668) (lf 116561319559252))) (node (node (node (lf 40134926082057) (lf 1080969473349779520) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653869361651925142) (lf 8560027915313891016712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826975) (lf 3522847)) (node (node (lf 1677893651) (lf 918817893310365720) (lf 1677893651) (lf 1677893651)) (node (lf 106115691389105) (lf 1098968476816998436) (lf 106115691389105) (lf 106115691389105)) (lf 108807456308923179341512744) (lf 3195235)) (node (node (lf 15503646887) (lf 8855355982071061905448) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1071971067906097212) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 107212585238552)) (node (node (lf 12819193999) (lf 9371873833230728282170) (lf 12819193999) (lf 12819193999)) (lf 102762089264516544363790356) (lf 1693419988264583256) (lf 837753103238774808))) (node (node (node (lf 1171595) (lf 954876380364570702) (lf 1171595) (lf 1171595)) (node (lf 34638710399019) (lf 1071931485487333384) (lf 34638710399019) (lf 34638710399019)) (lf 1892547) (lf 3326251)) (node (node (lf 12282159239) (lf 837764099294576670) (lf 12282159239) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 8707664936990316838954) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449960491) (lf 3285391)) (node (node (lf 128104447402149) (lf 918839888643194944) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480331) (lf 1153051262549065832) (lf 15906480331) (lf 15906480331)) (lf 141303419363561) (lf 13087637624)) (node (node (lf 167133284016168) (lf 105561170116672) (lf 167133284016168) (lf 167133284016168)) (lf 1777863) (lf 1711434936395595868) (lf 954849992085504030)))) (node (node (node (node (lf 1597587) (lf 113261241565262) (lf 1597587) (lf 1597587)) (node (lf 1089973376620322978) (lf 116556286394452) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 8120901657) (lf 17249059056)) (node (node (lf 1216014782356905990) (lf 711652312061558808) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 69823350956063) (lf 129754720993300) (lf 69823350956063) (lf 69823350956063)) (lf 15906676933) (lf 3195205)) (node (node (lf 1302673) (lf 7527172388865490616350) (lf 1302673) (lf 1302673)) (node (lf 40136939708425) (lf 1098976173398392882) (lf 40136939708425) (lf 40136939708425)) (lf 132507057823949) (lf 3539325)) (node (node (lf 1342130966965346338) (lf 7084387493895012302902) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 1712209) (lf 16846332147) (lf 107215269396544))) (node (node (node (lf 2617319431) (lf 900822189719748666) (lf 2617319431) (lf 2617319431)) (node (lf 11437512784544503578646) (lf 134154579509308) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510321749) (lf 3162383)) (node (node (lf 114908697059465) (lf 9371765728147973521432) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819325087) (lf 828760198977306660) (lf 12819325087) (lf 12819325087)) (lf 16040911015) (lf 3359067)) (node (node (lf 1026915284316102818) (lf 819749701456150568) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 114912455598217) (lf 1099008063799459948) (lf 114912455598217) (lf 114912455598217)) (lf 140203907735787) (lf 112163273441356)) (node (node (lf 15906218149) (lf 100063611977782) (lf 15906218149) (lf 15906218149)) (lf 941365585509941392) (lf 8121147495) (lf 131948912312387))) (node (node (node (lf 110511187435657) (lf 927851484065415240) (lf 110511187435657) (lf 110511187435657)) (node (lf 106115288719529) (lf 747672308961034248) (lf 106115288719529) (lf 106115288719529)) (lf 1585320401457348688) (lf 3309861)) (node (node (lf 46730922074117) (lf 954846691940007960) (lf 46730922074117) (lf 46730922074117)) (node (lf 17248559289) (lf 792724797909237798) (lf 17248559289) (lf 17248559289)) (lf 132506789404841) (lf 3178857)) (node (node (lf 22542605918217) (lf 1080956277062631464) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893214411) (lf 1071984262045827132) (lf 13893214411) (lf 13893214411)) (lf 62129856913489) (lf 878307491057238046)) (node (node (lf 16040386703) (lf 102262635233338) (lf 16040386703) (lf 16040386703)) (lf 134154915848402) (lf 1040507) (lf 954846693550620696))) (node (node (node (lf 1187979) (lf 1144027564714475598) (lf 1187979) (lf 1187979)) (node (lf 138001260109995) (lf 1153055654153191432) (lf 138001260109995) (lf 138001260109995)) (lf 1990819) (lf 3326257)) (node (node (lf 1261056275853262856) (lf 94568604172318) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 125908377215173) (lf 936849889374634032) (lf 125908377215173) (lf 125908377215173)) (lf 15906726091) (lf 3391859)) (node (node (lf 128104447402121) (lf 1080969475228827712) (lf 128104447402121) (lf 128104447402121)) (lf 1062963875027697860) (lf 141303419347177) (lf 900819985864613942)) (node (node (lf 16174686381) (lf 8855355999663247949896) (lf 16174686381) (lf 16174686381)) (lf 2023635) (lf 1711431637323710524) (lf 1144001176435408926))))) (node (node (node (node (node (lf 90119) (lf 918826692624613416) (lf 90119) (lf 90119)) (node (lf 16174686353) (lf 9371873843126332932172) (lf 16174686353) (lf 16174686353)) (lf 2023575) (lf 14093884496544902398014)) (node (node (lf 1679505) (lf 131951059927136) (lf 1679505) (lf 1679505)) (node (lf 1126004372998078634) (lf 140747018305550) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7047258149) (lf 3391803)) (node (node (lf 119309428007049) (lf 819742000042917918) (lf 119309428007049) (lf 119309428007049)) (node (lf 8412670172895966150788) (lf 1062946276330930224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16846250155) (lf 3449251)) (node (node (lf 128105521160357) (lf 112161729544268) (lf 128105521160357) (lf 128105521160357)) (lf 100949364644900102929465358) (lf 141303419314353) (lf 927848738104918074))) (node (node (node (lf 2483200005) (lf 139649520631934) (lf 2483200005) (lf 2483200005)) (node (lf 4094058517) (lf 139646433427552) (lf 4094058517) (lf 4094058517)) (lf 1007709) (lf 3227907)) (node (node (lf 13892706443) (lf 756688308335345688) (lf 13892706443) (lf 13892706443)) (node (lf 11732696719620923932726) (lf 140753326931988) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 9003074085041038983332) (lf 3424585)) (node (node (lf 105563720712336) (lf 918821191845249054) (lf 105563720712336) (lf 105563720712336)) (node (lf 57729259970569) (lf 104465953177660) (lf 57729259970569) (lf 57729259970569)) (lf 1080994218401956012) (lf 3506559)) (node (node (lf 102815948431499) (lf 7379562420672666271798) (lf 102815948431499) (lf 102815948431499)) (lf 62128917192783) (lf 8121131093) (lf 1144024264971190339))) (node (node (node (lf 10134560903) (lf 1080966174814896186) (lf 10134560903) (lf 10134560903)) (node (lf 135802505339063) (lf 140752455336016) (lf 135802505339063) (lf 135802505339063)) (lf 761933) (lf 3473689)) (node (node (lf 1450129) (lf 9371783742546483036184) (lf 1450129) (lf 1450129)) (node (lf 140200551833759) (lf 936849888569327652) (lf 140200551833759) (lf 140200551833759)) (lf 66528037642341) (lf 3408225)) (node (node (lf 10846928731713944436742) (lf 1144008874627416104) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128107132035209) (lf 1098982770468175932) (lf 128107132035209) (lf 128107132035209)) (lf 140203907735759) (lf 13087408248)) (node (node (lf 12819243175) (lf 7822284280641524072506) (lf 12819243175) (lf 12819243175)) (lf 1745107) (lf 17114783987) (lf 131954482544752))) (node (node (node (lf 7379454313395251101828) (lf 1144024266179592264) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105565532897448) (lf 8560081958509419560968) (lf 105565532897448) (lf 105565532897448)) (lf 106994141370981130044981282) (lf 3260711)) (node (node (lf 10268893331) (lf 774711505487986718) (lf 10268893331) (lf 10268893331)) (node (lf 1614019) (lf 1098979475289178150) (lf 1614019) (lf 1614019)) (lf 1080992019110461608) (lf 3178861)) (node (node (lf 26940786647049) (lf 100067101638710) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 140753326932028) (lf 59928820162629) (lf 59928820162629)) (lf 62129722499121) (lf 1080971123556745246)) (node (node (lf 1071961176731369614) (lf 900825486644019264) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 679959) (lf 8523833403) (lf 756691608480841758)))) (node (node (node (node (lf 1204357) (lf 1080956279210246184) (lf 1204357) (lf 1204357)) (node (lf 132503030800529) (lf 112158239883340) (lf 132503030800529) (lf 132503030800529)) (lf 5973385289) (lf 141304358985967)) (node (node (lf 918828891648376964) (lf 1144046256412147824) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 532541) (lf 1098968476816801812) (lf 532541) (lf 532541)) (lf 7852564549) (lf 3350935)) (node (node (lf 1302559) (lf 7822257243650597011486) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 1153051258790969392) (lf 13893181639) (lf 13893181639)) (lf 7315742797) (lf 3187075)) (node (node (lf 128104984289417) (lf 1080980470345105492) (lf 128104984289417) (lf 128104984289417)) (lf 114912858267791) (lf 8892402629997261095088) (lf 107214866939962))) (node (node (node (lf 11074084997) (lf 918834389206007862) (lf 11074084997) (lf 11074084997)) (node (lf 7852154901) (lf 134154580066420) (lf 7852154901) (lf 7852154901)) (lf 614427) (lf 3350935)) (node (node (lf 7600770206283894702214) (lf 94568201519128) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 140200686117051) (lf 747687702123823140) (lf 140200686117051) (lf 140200686117051)) (lf 7449927719) (lf 3457359)) (node (node (lf 1351843) (lf 954849990474891294) (lf 1351843) (lf 1351843)) (node (lf 99135754527523827993837576) (lf 17181376572) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 69826572574799) (lf 13087637648)) (node (node (lf 11879686315) (lf 900819987475267638) (lf 11879686315) (lf 11879686315)) (lf 62128917192777) (lf 134706416615636) (lf 113262784675918))) (node (node (node (lf 7305658333200028598407) (lf 927847086018904128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135801968418983) (lf 6493992579054663139336) (lf 135801968418983) (lf 135801968418983)) (lf 778271) (lf 3408159)) (node (node (lf 14026940553) (lf 900803494800850968) (lf 14026940553) (lf 14026940553)) (node (lf 1441187619047702576) (lf 140749837729828) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 66528037642281) (lf 3514795)) (node (node (lf 11342766215) (lf 837761897721184296) (lf 11342766215) (lf 11342766215)) (node (lf 8560262138234951729288) (lf 140750642249788) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17114718439) (lf 878288798956634136)) (node (node (lf 12819194023) (lf 900822188109135930) (lf 12819194023) (lf 12819194023)) (lf 1744981) (lf 1144050111280365750) (lf 756688309945958424))) (node (node (node (lf 2885804043) (lf 1080976070419546188) (lf 2885804043) (lf 2885804043)) (node (lf 105565532782744) (lf 1044936277747367944) (lf 105565532782744) (lf 105565532782744)) (lf 1876163) (lf 3195179)) (node (node (lf 12282159251) (lf 756691606870229022) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 140748628918310) (lf 46734412161093) (lf 46734412161093)) (lf 1080992018976014504) (lf 3342701)) (node (node (lf 97318121824421) (lf 102266124894266) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249124504285802504260) (lf 1153055658179723332) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 132507192107241) (lf 102266125443130)) (node (node (lf 62126769446953) (lf 9371864829330008408128) (lf 62126769446953) (lf 62126769446953)) (lf 974871) (lf 16846315707) (lf 864777999537930270)))) (node (node (node (node (lf 1597575) (lf 105564660170816) (lf 1597575) (lf 1597575)) (node (lf 7717969971) (lf 1144027563506270286) (lf 7717969971) (lf 7717969971)) (lf 8120967257) (lf 9445881518900173848766)) (node (node (lf 1215988393071165446) (lf 6862900447727854010392) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 69823350956091) (lf 1098976173398310932) (lf 69823350956091) (lf 69823350956091)) (lf 15638241477) (lf 3506497)) (node (node (lf 10551960982613777367054) (lf 9371783745845017919518) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 1062950679075455026) (lf 13893165191) (lf 13893165191)) (lf 13429734148749317144652) (lf 3416479)) (node (node (lf 8560081976655523119240) (lf 139649520484448) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8781650092566125297806) (lf 7986913395) (lf 918841539252813888))) (node (node (node (lf 13221798021) (lf 100065222787126) (lf 13221798021) (lf 13221798021)) (node (lf 7852040213) (lf 129756532932668) (lf 7852040213) (lf 7852040213)) (lf 2056403) (lf 3227913)) (node (node (lf 14026940559) (lf 7379517368183718068248) (lf 14026940559) (lf 14026940559)) (node (lf 12819325111) (lf 792723698397610020) (lf 12819325111) (lf 12819325111)) (lf 16577798375) (lf 3359063)) (node (node (lf 10773348921001831055364) (lf 1144001175227203614) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455614601) (lf 1062977067757174888) (lf 114912455614601) (lf 114912455614601)) (lf 13503521126143666995278) (lf 107214867136570)) (node (node (lf 11879686309) (lf 954863184614424630) (lf 11879686309) (lf 11879686309)) (lf 114912858284177) (lf 2023543) (lf 1080980471888609364))) (node (node (node (lf 9740061028098481635332) (lf 105562780926016) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9076626847213796245654) (lf 1153011673687425032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12986944728738600517712) (lf 3178789)) (node (node (lf 46730922074131) (lf 918817894920978456) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953575609) (lf 140748494700580) (lf 12953575609) (lf 12953575609)) (lf 108807751488355205487591464) (lf 3228003)) (node (node (lf 8486322021408760414342) (lf 918826691014000680) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 1098992666072973372) (lf 5302231115) (lf 5302231115)) (lf 62129856946281) (lf 819744752982736926)) (node (node (lf 16040583339) (lf 954865382027067450) (lf 16040583339) (lf 16040583339)) (lf 102762974726248130400632852) (lf 1693419988264484952) (lf 864774701003046936))) (node (node (node (lf 1400971) (lf 113259362123854) (lf 1400971) (lf 1400971)) (node (lf 33539064487979) (lf 140746615652360) (lf 33539064487979) (lf 33539064487979)) (lf 1990891) (lf 3178801)) (node (node (lf 1253401) (lf 864785697058848798) (lf 1253401) (lf 1253401)) (node (lf 97926681115941660810297348) (lf 1062942977796046890) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7181262891) (lf 3342703)) (node (node (lf 97318121824393) (lf 927847087897952320) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027432133) (lf 1153055660595642472) (lf 14027432133) (lf 14027432133)) (lf 132507192074449) (lf 139649520484387)) (node (node (lf 11879686313) (lf 1144019866924875840) (lf 11879686313) (lf 11879686313)) (lf 2023641) (lf 1711434936395595836) (lf 86871083057182)))) (node (node (node (node (lf 7158066364012550996100) (lf 116559776448596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1089971177395601554) (lf 1144030862041153620) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 14564368585) (lf 17249059008)) (node (node (lf 10671497359) (lf 9371657641756916432920) (lf 10671497359) (lf 10671497359)) (node (lf 34638576148511) (lf 134152767569940) (lf 34638576148511) (lf 34638576148511)) (lf 15906676901) (lf 3227973)) (node (node (lf 1581215) (lf 900806793335734302) (lf 1581215) (lf 1581215)) (node (lf 57729796874309) (lf 140749434224690) (lf 57729796874309) (lf 57729796874309)) (lf 132507057823917) (lf 3359103)) (node (node (lf 1342130965958639626) (lf 7822257256844736544822) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 44535523156041) (lf 16443662515) (lf 107215269593152))) (node (node (node (lf 2617368583) (lf 918836588229263418) (lf 2617368583) (lf 2617368583)) (node (lf 11437512780695877238806) (lf 17180549180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6510321741) (lf 3293455)) (node (node (lf 114910844559503) (lf 7822257240352062128152) (lf 114910844559503) (lf 114910844559503)) (node (lf 17114325179) (lf 801730897652367396) (lf 17114325179) (lf 17114325179)) (lf 16577781927) (lf 3391835)) (node (node (lf 8412490009117514285188) (lf 837764099965665320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906181) (lf 140753327554668) (lf 128107668906181) (lf 128107668906181)) (lf 16175194347) (lf 10939924576)) (node (node (lf 1062946280693907620) (lf 1144014369366736950) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1080978823360118928) (lf 8121147447) (lf 131954482479200))) (node (node (node (lf 110512261177481) (lf 954873081829687368) (lf 110512261177481) (lf 110512261177481)) (node (lf 106115288719513) (lf 8560036922513145774088) (lf 106115288719513) (lf 106115288719513)) (lf 1585320401457315920) (lf 3326245)) (node (node (lf 5704458261) (lf 1080947480969609240) (lf 5704458261) (lf 5704458261)) (node (lf 17248559281) (lf 8560081975002093977638) (lf 17248559281) (lf 17248559281)) (lf 132506789388489) (lf 3211625)) (node (node (lf 57727112241189) (lf 92367030583336) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 1099005860212703292) (lf 13893197963) (lf 13893197963)) (lf 62129856913457) (lf 918841536971112478)) (node (node (lf 16040583311) (lf 1144016568389992506) (lf 16040583311) (lf 16040583311)) (lf 134154714497220) (lf 1007731) (lf 83572548173848))) (node (node (node (lf 1417355) (lf 116557897007188) (lf 1417355) (lf 1417355)) (node (lf 104466155454634) (lf 738668408241160206) (lf 104466155454634) (lf 104466155454634)) (lf 1597603) (lf 3359031)) (node (node (lf 12416393367) (lf 1144008873956327454) (lf 12416393367) (lf 12416393367)) (node (lf 117111478853765) (lf 1044936280431722544) (lf 117111478853765) (lf 117111478853765)) (lf 15906726059) (lf 3252619)) (node (node (lf 101716705222821) (lf 105564659974208) (lf 101716705222821) (lf 101716705222821)) (lf 1695823) (lf 132507057856721) (lf 900827140072210486)) (node (node (lf 12953460905) (lf 918844283200045128) (lf 12953460905) (lf 12953460905)) (lf 1728663) (lf 2089087) (lf 94569275457576))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927833891879370792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106114751766697) (lf 954875277631717452) (lf 106114751766697) (lf 106114751766697)) (lf 9076798002143725928598) (lf 14093884496544365527102)) (node (node (lf 1417349) (lf 9664659552) (lf 1417349) (lf 1417349)) (node (lf 4362575931) (lf 801730896981164052) (lf 4362575931) (lf 4362575931)) (lf 7852630117) (lf 3440955)) (node (node (lf 972878684850667656) (lf 8855256897381701435422) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1630279) (lf 1071953475719888944) (lf 1630279) (lf 1630279)) (lf 15772246187) (lf 3473785)) (node (node (lf 128104447385737) (lf 1080976072298594380) (lf 128104447385737) (lf 128104447385737)) (lf 100949364644900102929432590) (lf 132506789224625) (lf 954870335869190202))) (node (node (node (lf 4630683653) (lf 837769595913191478) (lf 4630683653) (lf 4630683653)) (node (lf 7852236851) (lf 116009483075620) (lf 7852236851) (lf 7852236851)) (lf 761883) (lf 3252619)) (node (node (lf 10671480967) (lf 864785696656195608) (lf 10671480967) (lf 10671480967)) (node (lf 11732696719070832541726) (lf 140753863868436) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 7449944167) (lf 3457353)) (node (node (lf 303139) (lf 918821193455861790) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 127555697705020) (lf 57729796874249) (lf 57729796874249)) (lf 1067481769849749676) (lf 13087211555)) (node (node (lf 15772115115) (lf 7822284278442500816950) (lf 15772115115) (lf 15772115115)) (lf 53331750395977) (lf 991349) (lf 112163273048140))) (node (node (node (lf 11208302727) (lf 102264246042682) (lf 11208302727) (lf 11208302727)) (node (lf 101717107859607) (lf 74770817384456) (lf 101717107859607) (lf 101717107859607)) (lf 794719) (lf 3490073)) (node (node (lf 1712273) (lf 7379562404179991855128) (lf 1712273) (lf 1712273)) (node (lf 17114325151) (lf 1044936279626416164) (lf 17114325151) (lf 17114325151)) (lf 66527500738633) (lf 3440993)) (node (node (lf 10847144912192706764834) (lf 819747497601056808) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128107668906121) (lf 140750239547452) (lf 128107668906121) (lf 128107668906121)) (lf 17114734831) (lf 139647641436195)) (node (node (lf 11879637135) (lf 864793389479493690) (lf 11879637135) (lf 11879637135)) (lf 1728707) (lf 16577880247) (lf 1144046259834699888))) (node (node (node (lf 7379454317793767399558) (lf 927853683088670796) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 105565532897432) (lf 1153018270757289992) (lf 105565532897432) (lf 105565532897432)) (lf 1892581) (lf 3309863)) (node (node (lf 10268893319) (lf 6715371534432717832222) (lf 10268893319) (lf 10268893319)) (node (lf 1630403) (lf 936839987327369254) (lf 1630403) (lf 1630403)) (lf 8855486620552901755048) (lf 3195245)) (node (node (lf 57727649128485) (lf 100067101835318) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 140753461166140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129454063665) (lf 107212987891742)) (node (node (lf 1071961176731336846) (lf 9371846814931498893376) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 778263) (lf 17114816755) (lf 94568604368926)))) (node (node (node (node (lf 1597573) (lf 92368641392680) (lf 1597573) (lf 1597573)) (node (lf 8855301943827363070096) (lf 1144026463994642508) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8120901717) (lf 141304358985919)) (node (node (lf 1171471) (lf 139647641436280) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 140748494503956) (lf 1564735) (lf 1564735)) (lf 6778560549) (lf 3375425)) (node (node (lf 10551960965571011592206) (lf 837756398552432670) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 1153055656837546032) (lf 15503794375) (lf 15503794375)) (lf 7584194661) (lf 3219847)) (node (node (lf 128105521160329) (lf 116559776251988) (lf 128105521160329) (lf 128105521160329)) (lf 131405666967695) (lf 9445818464107209818288) (lf 1144016568389681187))) (node (node (node (lf 13221568645) (lf 954863186225037366) (lf 13221568645) (lf 13221568645)) (node (lf 4093943829) (lf 17181376595) (lf 4093943829) (lf 4093943829)) (lf 1007643) (lf 3547567)) (node (node (lf 9731956873) (lf 1144008873553674264) (lf 9731956873) (lf 9731956873)) (node (lf 12953575607) (lf 8560036937906308562980) (lf 12953575607) (lf 12953575607)) (lf 7986798631) (lf 3391829)) (node (node (lf 1368227) (lf 9371900839435329765406) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 140750240546878) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69826438324303) (lf 102264245534755)) (node (node (lf 11611234469) (lf 900819989085880374) (lf 11611234469) (lf 11611234469)) (lf 114912858317001) (lf 16443654372) (lf 113262784872526))) (node (node (node (lf 1122313) (lf 954868683783176256) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 738665109706276872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827023) (lf 3440927)) (node (node (lf 114910844559497) (lf 900803496411463704) (lf 114910844559497) (lf 114910844559497)) (node (lf 175926223028284) (lf 1062939679261163556) (lf 175926223028284) (lf 175926223028284)) (lf 66527500509225) (lf 3539297)) (node (node (lf 100616656707719) (lf 864783493874843688) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443769480) (lf 1044949469739221052) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17114718415) (lf 927848735823216664)) (node (node (lf 11476983951) (lf 918836585008037946) (lf 11476983951) (lf 11476983951)) (lf 64327135043605) (lf 13872496543863466164312) (lf 94568201715736))) (node (node (node (lf 5033287691) (lf 112159850692684) (lf 5033287691) (lf 5033287691)) (node (lf 1531963) (lf 936823494652952584) (lf 1531963) (lf 1531963)) (lf 1925351) (lf 3244331)) (node (node (lf 10671546503) (lf 9371702681051725103134) (lf 10671546503) (lf 10671546503)) (node (lf 55530505183301) (lf 1153035864956862502) (lf 55530505183301) (lf 55530505183301)) (lf 7449976939) (lf 3162479)) (node (node (lf 101716168335525) (lf 102266125090874) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027432139) (lf 1153051260938453072) (lf 14027432139) (lf 14027432139)) (lf 132507192107217) (lf 112163273670732)) (node (node (lf 167130062790696) (lf 954868680561950784) (lf 167130062790696) (lf 167130062790696)) (lf 103367511432038938879508502) (lf 16846250171) (lf 900806796556959774)))) (node (node (node (node (lf 1204363) (lf 109962706681928) (lf 1204363) (lf 1204363)) (node (lf 102816619585683) (lf 9372026966613175435342) (lf 102816619585683) (lf 102816619585683)) (lf 6510288921) (lf 9408965512754617893054)) (node (node (lf 1216014781350232070) (lf 711652310450946072) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 35738356211743) (lf 140749434142740) (lf 35738356211743) (lf 35738356211743)) (lf 15638241445) (lf 3522881)) (node (node (lf 999903581552427150) (lf 7379562407478526738462) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1646665) (lf 1098979476094484530) (lf 1646665) (lf 1646665)) (lf 132507057873101) (lf 3441021)) (node (node (lf 8560118009301034123400) (lf 1144046258291196016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8781650092566125265038) (lf 111830139851395719213236274) (lf 927848738507571264))) (node (node (node (lf 1105927) (lf 1144014370574942262) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 129757338239036) (lf 1499191) (lf 1499191)) (lf 2056395) (lf 3293449)) (node (node (lf 9731956873) (lf 819738701508034584) (lf 9731956873) (lf 9731956873)) (node (lf 105015911309471) (lf 8560081973902582349860) (lf 105015911309471) (lf 105015911309471)) (lf 15638257863) (lf 3424599)) (node (node (lf 125905692598437) (lf 9372026940224896368670) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147913) (lf 1099005864776204392) (lf 128106595147913) (lf 128106595147913)) (lf 13503584177088541573198) (lf 107215269789760)) (node (node (lf 130304007577765) (lf 9371900852629469298742) (lf 130304007577765) (lf 130304007577765)) (lf 132505178595473) (lf 8121147507) (lf 116561319755860))) (node (node (node (lf 9740205152082650513412) (lf 1144019868133081152) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653869361651826838) (lf 6494001586253917896712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12986944728738600517712) (lf 3195173)) (node (node (lf 5704425491) (lf 927825094175735832) (lf 5704425491) (lf 5704425491)) (node (lf 17248559295) (lf 1153055656032239652) (lf 17248559295) (lf 17248559295)) (lf 108807751488355205353373736) (lf 3309923)) (node (node (lf 1384489) (lf 927833890268758056) (lf 1384489) (lf 1384489)) (node (lf 7181279307) (lf 140751447654460) (lf 7181279307) (lf 7181279307)) (lf 62129856946257) (lf 878301993499017246)) (node (node (lf 16040419471) (lf 8855392020763685584954) (lf 16040419471) (lf 16040419471)) (lf 1098997070630109380) (lf 1693419988130267224) (lf 900803498022076440))) (node (node (node (lf 1663115) (lf 1080977169931173966) (lf 1663115) (lf 1663115)) (node (lf 34638576115755) (lf 8707800026287440527368) (lf 34638576115755) (lf 34638576115755)) (lf 1925315) (lf 3211569)) (node (node (lf 13745439023113) (lf 954857689606422558) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115943859833552900) (lf 140748897353770) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040960235) (lf 3457393)) (node (node (lf 128104984289447) (lf 954868685662224448) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906513101) (lf 1153055660864077932) (lf 15906513101) (lf 15906513101)) (lf 132507192074417) (lf 139649520484419)) (node (node (lf 12953460909) (lf 9372026958916594040896) (lf 12953460909) (lf 12953460909)) (lf 1777815) (lf 1711434936395464764) (lf 1080950781652107294)))) (node (node (node (node (lf 1089541) (lf 11543904352) (lf 1089541) (lf 1089541)) (node (lf 1089973376418857106) (lf 1144030862041350228) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 14564368537) (lf 141304291786944)) (node (node (lf 113810124972175) (lf 774711505085333528) (lf 113810124972175) (lf 113810124972175)) (node (lf 69823216705591) (lf 129749620326420) (lf 69823216705591) (lf 69823216705591)) (lf 16443547845) (lf 3293509)) (node (node (lf 1253521) (lf 900806794946347038) (lf 1253521) (lf 1253521)) (node (lf 44535120437257) (lf 8707718984583891894322) (lf 44535120437257) (lf 44535120437257)) (lf 1080994218402152652) (lf 3383707)) (node (node (lf 12550774955) (lf 837769592691966006) (lf 12550774955) (lf 12550774955)) (lf 53331750412365) (lf 16577880243) (lf 109964249792584))) (node (node (node (lf 2617434119) (lf 927843787484020794) (lf 2617434119) (lf 2617434119)) (node (lf 11437512784544503480342) (lf 17181597756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 794717) (lf 3375385)) (node (node (lf 1187977) (lf 837753100017549336) (lf 1187977) (lf 1187977)) (node (lf 140200551866527) (lf 9002812838871671652388) (lf 140200551866527) (lf 140200551866527)) (lf 15503777959) (lf 3490139)) (node (node (lf 1026913085091496068) (lf 864785697729937448) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595131529) (lf 140753461772398) (lf 128106595131529) (lf 128106595131529)) (lf 140203907735783) (lf 13087408224)) (node (node (lf 11879669927) (lf 1080963974181027894) (lf 11879669927) (lf 11879669927)) (lf 1080978823225868432) (lf 8523800691) (lf 13087211616))) (node (node (node (lf 110512261243017) (lf 109960827240520) (lf 110512261243017) (lf 110512261243017)) (node (lf 101717107875993) (lf 1153012773199069192) (lf 101717107875993) (lf 101717107875993)) (lf 843877) (lf 3162407)) (node (node (lf 2080579607) (lf 83570937561112) (lf 2080579607) (lf 2080579607)) (node (lf 1153027620231119024) (lf 1153018272770555942) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 132506789388457) (lf 3228009)) (node (node (lf 26940786663433) (lf 1144006672785539112) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 140753058463804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856716849) (lf 927848736225869854)) (node (node (lf 855780697633505422) (lf 9372026955618059157562) (lf 855780697633505422) (lf 855780697633505422)) (lf 974937) (lf 1007723) (lf 1080947483117223960))) (node (node (node (lf 1679499) (lf 1080980468466057300) (lf 1679499) (lf 1679499)) (node (lf 137451705688242) (lf 747675607495917582) (lf 137451705688242) (lf 137451705688242)) (lf 8929278100447367282850) (lf 3408183)) (node (node (lf 101715094462601) (lf 6863008537417445982238) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377247941) (lf 1062950678941237296) (lf 125908377247941) (lf 125908377247941)) (lf 16846282987) (lf 3375481)) (node (node (lf 97318121808009) (lf 1144019870012129344) (lf 97318121808009) (lf 97318121808009)) (lf 61028331806735) (lf 132507057856689) (lf 954870335600754742)) (node (node (lf 11879653521) (lf 109959216627784) (lf 11879653521) (lf 11879653521)) (lf 1826967) (lf 69827243729007) (lf 837761899331797032))))))
set_option maxRecDepth 524288 in
private def p19324 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x312e1868c4a8d571c7c3554c43878a310a634c3c517f9309e34b82d08def1be437b49458bc216e44a24c05889a3012389c5d304a309443894c038526037c1678c0318312fe65c68c7518361a425c9c2b9172e24f24a2c2a11287112c5c9494198da174a49fc44b184d1a666348698927b114c0788116913f172c22882b912891a664a18941127e1a6449e87fd851217842d38c0c8d33227c3fe85cb08a21a644a2cbf90bd6185c472c5470c411ff64a28941127e31e414d88e502361ff263cc9430b72105462d4c6198c2174a63bc41516fe16a46044699913e1a6416189448d330a3c4a18941127e111c2dc8c77127a179434c860498ef0ad444f4c5b888e10fc2ed8c5a84a31c54380424f849e10141284c758bc2169c61b4b9397260442639c2b917f11a6634c871c98e316e414a8c2698df15542f94c6d89ae1c02635c5a90ba530362238415087e303244fc89f18d3048c3fe4bb5878a2ed2633c23b0cff09e433f86858e2a1a1233ec71f0cf9319638085d28a97152c49d4c4d98621bfa35ac71f0d6a0fba49dc5c50b9211fa44fc93b128616f44a08447082a313444f843f08b21b2c366870918c7169c5c24c61846603e2626c943082a111c49d893f0232239407182971899308e2178c2c8d330a2461146978d321a5a356c6f90d59317e2d385d298bb16f45c54c5b8c0a30cc22c4c2b86a230aa62cc413075a1152615c2b504fe0a0410c8c2a98af12e42734c5596f6007261dc5db1859192e34786950e3e1b3432586cb18760442329cc2901be1b3c08886990ca5314e11d86818e0a1a02628c6c7189f1c143214c05980a0442626cc4d185f1a3c34a871f0d9a192c3658111084e1162612c299184a30ba626c28d059d312e2a28390989317a42f3847e988f11442f582bf0c2d311604f8392982b16ac60a43db878a0f6a621c2f907ad31062488520987f0f141eb4c3d8d9a1b2a034c0df1831019e22882c70a8e1852004c067001201a25ecc4b309222f6261dc3e108b115362a5854d08fd30e62f082890bed305e1468c169823112c6084c37851617da608c4590d861c7c325871d1821190620883c10c8130d616786cb0d9a1a52619c6c318631c7c38e4c2f8896170c14c8604985b112c2e182a30c0930ae0d3847e9853105c22c4c278c0a309638e8c238e3e1a3c1674c218536113421f8c0118261c4c1ef87150d8a116260fc10b0bc211340718213053a09e434287150c9a044260ec30d069d306e38a8712982b10441e0843b1829306622682930216044260ac0dd18291ace35986cd0e3217da60bc5f7173e2dfa358c7050d6130561ea8ba116fd304e22585db1802181438987150e4119061ea80f90d5e1c543204c1182220fb43024c0f857a1842606c5f708b22e7e5cf871298170a5c167844d0d1e1a4438f87150c961c4c5c1842f0bed194636686509813174c603c6cb0d9a1c22602c2cf1807192c38f868e9803176c2fb4135805204d25ffc41d07b12ff617c83d897f7106c07d465f8cbe1c3431844bf897e12f42034bf98bd62fde2e58610809704bc25f804a97eb1c245f9c6cd0c8d2fc624884e497df124c2724bed89fa01d40d981a894d304cc2cf824d14d205525f5c4f317d301b40ce4be78266168410e469f8d821a7a5f2ca490ca92f8e24c85ae97c30dc421c4bdf862200725eec2e3079e0bd2534c0130441294632b8a6903e1198e3318a5097b710742034bd98ada139a025c04b02a92f5e33c86df8dfa1b7a5eac2ab04f92f4e337862717512f3e37e86e8860b0b941bc83048c930b8c24683cf05ed18be07d862f0c9104fe0968497027d2eb6096813e94f30b941824a778dce29a638786768ddb04b45d6462d8c5a1bb2524c70d0cbd198e331849d14de2924119822514f22f0453446638cc62f0c53c8bcf14ed2f460968035094604fa5e1c12d094200c409f4663978629a453782251491188e311865e8c4f189c33146d988ca18b436c4bc3978629225e7c5f114dd2f3628f8bcb89f213ec21c4bc98cbe1c3433a4bc781e6095a5e1cbc3177a128453c823314dd19ae33586238c462f1633a81f2978704dc537823314f22f062ce85ae977f13c40cd466d8e1e19b25dec12d177905060968140977b00c40a04bbb85ca00d42518302828f04a40a3413b825a125c09d4bb98e1a19aa5dbc3f704ad2ed620e83da97671bf434e4bb18b3a087a09cc12d02712ebe0968035094604f232cc6fd0cb12eb6250859d043e00340a046d58c4e1b542324bab8a2a14a6335870d0dc9149629284690a512ea6095803d02912e9e38f864a94a32944537822f14912e962d58880974700ec2558148973701e421c4b358b3a13b624985ac89d713b423384ea94a705840ac8a5295ff113c5cd43f387e6159c2b28b3487e72bf42b08afe86a317bc2f6847e86970d441f9834a8a0304b4251814089ff140427f843897431b1426bc7150d5d135626b845f09a92e7e38a86c487cf0fb41f38604973b113c186835b075e0e4a5cdc30d072d2e662f58612972f11442e585eb0c2e075c1404b958bd6168410f4b938c0a194436687249723129c2798534971f03ac08b4b8d850e0b3a5c5c21304752e2602f834c970f0b8c1d683ab05e52e1620d85d297070a5c5be4b818ab6155c5ac4b7f888e102c21d845896fb038c0884b7b80ee10e25bcc1270269) (ReplayFast.packedGroup 6 0x172c162861698db010c0314c2d8bb616e46164c658bd6184237ec4170df9316607c8c4b87da174a616c52d0c05308e215860296fb10bc225497d96f602324bccba7186225de6118b7c8da713bc24084d30a2a1b4c36e432d865a20524bac5db0b72180a4b9cc2d189a2e62317c2a30c5e30b24b8c5b90895229e2d183da8e1b0c341c946fd81ba25f237dc2ed1885190e07080fa81e703cc37d462f8e4a194408a432d8e1a25e40428973074e25c41cd832d00ba18bc270839f12ea229c20b834b05d6190c20e897712e610f44a286c509ae1bf2621c43b0b4a2dfc5d0cba107a118be4bc862f0e1930be61989448e3f1c7c0f74c298cfa31721e9c3d309ae1b1422b4c1788e216ba075c0eb0039303e2dc8bff8bb6112a5f4c41708b92f1e24f83028b6731b41e845b18b6611ac2d84bbf882216942218ba387aa190426b83ed18c929465288b7892ff12145bc497d8876169422b8ba107a91af607580d08c5318a435e496b892a0c0a4b1c14b04ad23d60a78bc68e2b1c542e7470d91ea25dc4bc88a712fa106c21f89450d861b1436386ab18361b4463a85a712d62e642e989630b721c344bf862118e52e5e0a5819691eb229c4be841b12f210ec22b86c7189e23d2529c5a517311c7e36c867a8a0300d4280471587d20ca2386c3c518ea174c4b585b507d216e44bf84510e191c3e26585d68e1b17ac15c84390c2e0d4c2958545070225d2383c35507011c1604e8acc8e07052c12746fd81ba0f4a37dc0ed00391abe22486ae8deb10fc60b4447888e30ba325c4470c951bce08587068ddf0ad45cb46a784661a9a373c3b3189504d624781348dc704a45f446d782be294a366c163174518160958bbe8227113408941458252051222ec44708b905260948148833b04ac0ce419b8256066a179c2e305e50bd617182f485ef0b8c17b438388920e0a1eac3c107a90f461e083d088b7111c22d444b88961812087c44d021d045622681148c0f112c30346038896180a1c3c449070d0e062248380870b11241c244318d9a10c2312c6fd0c4918d637e86348d771c3c35d469b8e1e1a6a32bc70f0cad1b4e38786e68c571c1431546d18e0a1c0a2cbc7150b2d1ade38a86b68d531c5435446b98e3e1ae2346c68d0de91b0634686e28d431a34350463d8d8218f231bc6c10c6d1a2e379868a88cb1c3423246bf8e1a1bba31dc70d0c75165e37d859688cb1b4423246bd8dae119235dc6d308c910c635f84308d731aec21846b78d7a10c21f7c6b907dd18ae35b83ee800f18ac00346258c4a001a5fec44718b12fb624985ae97d7038c088c44d0221115e2238456976310746214609889618225ccc5bd17092e0e2268b8294d30f145ff44bd897a29a2324c0270c912e560958bea971f04cc5d84b3f88a22e6259cc133172903461e580d0827b04b409e4155825e05521eec3c507b90f661e283d886bf0ba41af430185ca0c02181c2e506050e4e2278392835304c40d44395889e0e521c8c44f07210e5e22783968733113c1cc461788a2185a309c4510c25087e099821e844304cc110421d8266087210dc1330435184622886108c2b114430a4acd856e24f2562c13117d925ee2298b8e8c5f18bc4bd4a2f81e20b0408bc453022d23d608d88f501be037407c46cb875614445b746af821e10b41c14643861a0ed41a7462f874a31ec050897488df105c5bf84598c5e1b3a196c26d0659115662685d287d700ac030432d8d32229c4be8979065a11544b8843f07d51156453897d12f210744bb845508de2b3222ac41d12ee25f44bc88a708de1882196c8a712fa25e419684550c4210fc23789770b4e0f1434c8417088e116436586c70d9a1c1438486430ba6175c1f684c101f6013c0b48bfd07b220544b98baf07722b141a7839f18f911be1e0843f082e2dfc36286cb0d8e1c5436687050d5e1c243218c0e88ab1a644be8417088e10fc517897b099a2ce42d38b410bae124c38184e50e0a11bc25986c70a422cfc22a855716792b364be869912f6133459c89770b4a2d0424985ad146311c42724a2f8d3228bc518843f082e111c22c86c50d961b1c38a86cd0e0a1abc3848643181e25dc2d385d30bae0fb407d816907b22ebc5664c0f8b4a0f442e985d705d60fb426080fb009e32441a543d781ba3202196c699114e25f44bc8971099e0f5c196897687af25c44be88a70d320f5c5bf4bcf80f6007237cc44f061a101a353c23515851a7619b84068c8f2f3c34e464588a217ac60743eb888e30a41ebc6cb0d8e1b3438287090c8631fa196c3c500a6106c1f583ed07d203ec32286470df21b343538709065a175c17585a307ad32461dc881498ff106c02984cf18fd251622384588e0f037c4a243eb878a106c2678bf50baa0fac38386f90d4e0cb417583d897eb106c02984cf01f62fd42ea4c8f8e02173a646c44d01be0442352c7050d49098e1318b2c9917014c40b4c7f98fe03ea638c44b0bca31c238ec71f08961c743024c8388a2151c6414c89980e1752643c5e508960a7c2e18604982330441f083df12853116229830d076a3112642c5bd0ba92fde22982c517ed320e163861287a70f041e94c818b52190263fc3ed0ba931f6186897498f70eac1d683a512e625c45ce89748c53001c36086288ca711343294c7981be03e25bec44d05462df2639c45118e5)) (q (ReplayFast.packedGroup 6 0x107c1ec405b85ca0b9c02d8421069106065258a65156e056c56e413b830204ea2fdc0f104ad17d62fa84250bf536b6212842f0ca536ae008808c860b00cc24d83048333124c0cc453d8a8614f423f4283826604c41414b33807a2cca366c1290d9933e60608cf89adb00c46b64da9806204f26d3c10b1919369624b8187005a04f26cbc17b1b2d368e29a86bf0db5368631b865a9b3f10cc6874bf1897605522bdc57b17e136761a280649b37011c02181e29b3319545dc8b949b2f12e402381549b2b13c40ce45298a522e526c9c4ef0a2936461bf8b909b1f00ec6be4d8d8cae362e33b81f29b1301b40ce4d8789e606726c2c55d1b07129c2694d81807a35f26bfc03d029135f6256814899c7102c6714d7b80ae18d433c4d798d8219a26bbc043015935d60108b789ae712740d885269ae30cec5dd4d0b89e607cc685819c995700f42558b3383e62f240a44abb88be118c28a4a9196662a441178aba966708941118a8887070c241d183828a8302ac566451b89ee147a189c54106260e421bdc35b0762146c17f837a9663104c1d1845695f7104c22e4aa98832132c6554303805e125419f830294af2ccc57d8563166129362dc8c4c93f70c744fd4a4b949a059c0b0816b14952936526816902ba295a526caa9149935be2b68bf09adb127409e4d6b915209a2554c1631551322620a84cd191225122e6c17f027112d625a85cc8fb31f7c1d587d89ad310f422b4d67877635962c9838f0b15358e01a83d899f733ec4a248a78da2229a697cd2f0d89358620d80f8914f229c5cc4d5f8b3a2f8a6aec5af093e0f626adc5af07b935662ed8c4d8ba6313430145c98a8e185430983f50b920f641ed849f18910d761ae801c9aaf0e5c6aac403022d31a620e8c689aa710741a74d5180660f62694c93b0c2934660188d289a0b17842fb4c779892152e308854b0c252e8e20b8944933b134c360865c9153341445482611a6a267463b85a9087603745d14c7785b63464454899d1a0a16a4130825b0b6231dc5b485bd051622c268cc2db05aa26741308d051152096c63b85b518ca34624cec2d51339353e0eb81169a3b16f4686499d8b6209846828d351152096c16d85a7087e25145b486c705161b442e985b50b7a347430885eb1339341668281231101307e1458c1e9a0b098468281230fc1341612d8d04979f02045e74d05823a3412454c26104b622a446f811d1436341606e8d048d431a8417948a984c222a4691c1230fb922a612d88a91a9e16a469186409a9f04744944d2381c2047448248a984b6037c4548d4f136631744ea48a984b609846a8810d1a4617ac1648d111151354606f8d4f8b5219026a6cc091289352e26980570c6e1b826a0c38f0779317662e8d411029190606e86409a93067c13e40ef886e184a075c0ef01d519fe109829d0cfe31724a0c5a51281351e2a3858a9a8b14442f085f8928325041e84c5d81c63172689c0dd1a25350e1af84389a8319443414d3f888a343269ec5a71a7717841458c0c8d6710c438c4641888619021eac6b307a91ac620884430b5631f43588717186d34362d38d0c9a6b105469a4d39884a251269bcc3308ad34d6207841b11b134ce22083d49a630d041998406896f12dc25a840691b7236c20b8a1a9a5f1aa41b54d2d825604d238ec5c30e3a115a694c49d1a5134ae02784c1032934a60dd81409a4f16e42de88369a4b16a42208c9a9a47236450e89b3125225ce2ed85a712e534862d385db1a3f11542254d1d8b7216f44db4d1b8ba6301c22b4d198b7216f445d4d178b7216f44de4d15905e32fe20d8cbe9a0b110c2d58d050c82037c4844d1388863412688c2ab1a1f067c1404d0d8e2631d2629c5c318a61c8a685c66d0ced342614b80e3088e0b3a65fc43f0b4e32fc4a242fd85fa29a2683c62d0a291c7638e86c29917322c34c4d0581c216ac320464d98361932681cc1b0bed2e5e0fe8b969a030aa416f4cff81560e6267ec5cb19d933ee4bc86c299f3011c1f54cf785d210e267acc0916fd33ce21f85b9128a33c636386d118bd33be30c8ced8a8e1852675c61919d30ab4673c547167d33965298c0716fd338e21d8456998333041964ce18b5630da66fc2b30a9e185266ec405022d336e0a588f5049e085c00e4cc5998a0cb266cc5a71995335e34186810ca225de391897699ab042c15085e51821334e2dc85d299a307f40a58192997f301c5cc48a9865a22a465f4c378bc230da667c54f03cd33362f5827e9997176c2dc85f30b9e155430141a7834e0a02663c143047922a619688a919822dfc36284d718fa331a664c2b118921842663c1230f9d3316091882299870abc16f48a9998622a420b898a9987104420588aa9983048c40f46a18d42197265fc123103932f624d83029977178435c4cb98c561c8a65bc5a716d132d661e89449967166c2d74cb18bd6185a657c30d072132b626685d68e2b0f6c1ec85a305d61c52655c6d10d4a1c52648c51119220d9a654c719187a116a653c3090e0d329615c861697ff170c5ff4ca3894629e2650c6ad0d91205614e810b17d50cb640a811f0659317614e8c5c993f13dc2914c9d88020e6264dc94107a932660198302992f151c30b4c9587661c32649c6a50655324621585f298fb110c06e8c7c990303c42e582c504a531f62d583d498f7) (q (ReplayFast.packedGroup 6 0xb7c3eb83a708ae1b1c36885a719a62e843f140d382461f42003c12305be11c413f84151a861b1c6278c7901a6036406f80fb0da2169c2e985d10b6a16e42dd85b7125e350c36286a9087a21941d3805106da131c19287470e92143436c836906b2001a497c2b119dd11c62388123078a350c36386d10d8a306c20a843d06c2169c61b85d3104e256c6934471824626da13fc27f08e2048c3e54503973e30da238c27f1736048c4978bb514d20b9417d84710b46105421e85030ff52f6e2dc8c0888e311c42d749159a762452497c92b0b4e105421e894507da1b1c49786d119a52e6e09187e884ff048c13f48bd8b4e2e6c61b427f887a09fc45e8bb514d20b9417d8bb717b6168c2d78471082a251436286c718361b446698c3711892f6e6a186c51836168c21e85af08e22f6c61b884897b728646a144718b8e11ec238861919912ede1548218917b09fc5db88bc926f0ecc6d948bd97b6105421e89450d8a306c63a88bd119624ac49b4bdb9742169c20a843d128a1b1c3688cd30fc52ede13f85a71a8624ac50c8d430d8a135c5db4a198d8e1b4450c4bb79802220a5d0c61918e509fe4db8a6905f62ed41e285a3087a10544a286c518361b0c61885af1966167461b882706c2256c13f828f195526de4db87d09433105466949b7887a10544a285a70d8e1b4436284d7082a334c2d88d6b18022d0430c89b693ef0ac45ed45198a3211fa4d5c14b07ea2eda4adc4510c320ab42f58b3f131a10e429d854506bd24de6e388c492570ac430c8cfc919716944654911855a319244cc3b31b690b7e16f811d0236214a3efc415128a1b1c3688c4f18b10b7e3ef82df1131232e2dc841519e9226608f88528fbf0b7c3ef88ca86db10f41d3836c8fbf0b7c4f88d430d8e1b443628c1b082a10f43108cbf1356169c63a85d3139216e463989f685bf048416f47bb8b7a174a3dcc1750baf011c03244319836135c222840f0b4a0f446e285d686af0e9c1768ba108ad0b7e22282df113224c420d8357120e169c21889370a0716e46a6443188622262264c4a10b5d10c6158841b088a0d844a283ed0d8a24ac60d8c751b9624421abc931197e226216fc4450fbe237420d85a71b8226e41ab861b144616e46908d591a1a0a3c29589d9132207dc0cf82df07af09f412081e086af23746e089b901be0f5c50c83570a0627621abc5a701be106c3dc87bb089a111408585e118ea343438887190e2e0f8c2dd85b7174e2fcc3688431021e03e407d85d106ae0d6401c80d901a6013c2608007172e1b64264895a9b83169c62e8b9913b21bfc6188c3b144609cc4c847df8fbe37025cdc711054230c4607450385520f141b0850289ff10e427f8dc8931b11442f58b9b05011f7e4c681230fbd26364c68123088a10544a286c70da2169c20a85d30b7222326e6c5a719a526360918445082a25143628c1b18ea26341588361108a372e1e285038b9611442f58cb1050210e428180751b93153c1af49d798fe21824c6c98d07da275a4c6c27307da26326e3c445082a25141e08c430b4a1b1460d86c3089a111408585e10d7237161b185f29b83111420a89450d8e1b446e08dc38b7a317a6e0c123106536fe0d78bbc843332cc2d7821904fd333e0a581fd199d36f65dd83dc9b770e9c4304db9883e0f6a5cbc25b172d0db6192836c889736b42254d43887a2e8a628cc7918a22e8a638c28d0b4e2be4128c2510ba131861438c7093470a5c14989a298930a341678c050d2210bc5a1cc1b163f0a342d385f687db34941f683d695e70a1c601463f81be16e414d863f174e30c45794b1985363014217893e8c7f1a3c31f82ce87af11041eb463f88361bfc31f8c6095f3169c28885f495e70a6c4b8842f1919175620d85d489b709442f9427789b6137c62442758a8e0b0c0f34273857a17ac68741a183ea052c07981a103bd09c61388af9163e09d45a1427184e62bd41388af284e709dc1398b18802f005c1e58d428b67103c2d94db794ca107c635cbc707b529e607280d0869f04cc097825486930d3c1a4849514f11c86021802b00c9191615e864511ca32c235bc40f18d50e861d583a110e91a16390868504f1175e1e084410d6d17462e883df0bad36d62a48cae982716e422285a7051a304a4b1c441081e132c17685b38b66175a3abc10b19751d5616185cb01d2097c4b1470d8eaa1d5c00e43b58b720a6c60940a181420ed43864db38a922bfa6d8c44505da2502692c41b01ba3492655cc0f106d32260b08caa94af16f464443f387e6295a6acc5b91ab119062d586409a8b11146a2467f821619fa37dc4130df536be20d8cac8c5f038c317470f88261c3a37ac5ab0de935ce27e8d729adf05946ba48db9a6a236a621c40b1885190e20d8c848b2f106c32143c38786165a67cc17519f131f62598d6e8b9b00b42e64c01882231f2373c4510dcd04d6093813487a7102c21d83d2872f179414a897086bb176c14d8c10862b0e5c1ca831506b92f6e30c82de955f0f145ed43e5974e11342f08c1902160f9435c47138b721c4c60046d785ca11e423686d694bb0a246a2477196762ca41188ac887ab16ac1ea476f8ede14443b84a4b855a333236bc5af187d04f60bf813c80b70ee402d41819496060436b8aaf02ca2972661c1f719852b761508ab7889604461f6811094cb) (ReplayFast.packedGroup 6 0x92e139832c83ff036416c81ff119211142d3828d076a227c47041ff83fe18fc1f682d901be03641b0824b0c4231cc5118a1d0b4e1444638828d041a22f42fa84c1051e09b438c871b02962fcc34b8bfb05a2013c0f58195132a1724687424b83fe18fc16c80d9021a227c15a861d051a092c4ca81fb033e0f5c596424b851a169c3e087c30a862cb45b48c2b024a09b42508493093208140a58593019a0652106c445189107fe16c841b01b207fc16f8621088a169c2888c730af627d20ffc0d908360b640ff8203113e27d20ffc2d9113e0a3c2d38445083618744fa85b90bb6356426d8d250a5614244f7832d033e0f146cf81fb04fa07841eb858b0b1e09340a5815304962d042498d3109d103e62de841b0d1e1a4c33e86d1189e08ec5cc822d01f1036616c8445041a036412981ff0bc219fc4d48b0d116d094e17d841b04a6271c14b899e84a70a4c68e89a881b30b642228b1101b20b6417d83ed13de0a4c4ea420d851a0a2c4e341ff938e2c3445f40d985b2094c2e585a7088a04341b080d904da0834310812516220a3c30881ff0296176417d80df0b921bb461b8b1f138d1bb620d87190e2e2fcc36880fb1a5617422e4c749094232ca17dc8c9052622fa106c2d901b209b4129810d024a08340a580b104e9094e2e4828d0b4e11142e483b511c22bcc4ee40d985b2169c1b080d90c4222f428889f111ba066657989d881b30b64222810d024a2c4414780d9083a29a417e8bb505f61b5c2d7847b0b321674129807b01e5036616c844516220a3c086812501b206644a7828d1295066658885a703321744380870918362fcc61b88bf1396106c06f850d80a603ea0ccc50d099e0a4c4f140d981b226ac1ed40d9841a0d8406c83f50b8e357206cc083017e01ec06c80ed04a6167437681990b5d2c462d38b111192271c6d3864d186d119e2338c1696232c345fc88be961b037c624494b929e228c601894a8b93271c2e489f496032cac565c22f1595036656b8b8f01b200c4548ca9115862c441148a9881b32f1c06c83d895af11b423c85ae897f12fc0aa447388da11cc2724ac988da11cc2714aa7881e326a28dc17f0a352a9607482568863113408585e1086117360da85cc85b3048416c4035806a328a54dc34509d524061ee8bb51202326250accb3087125ae59d8b010ac62cda188c311155d24be53483be86730ce44b548ff8bd60a0245ecb3d0fae2d0223ac029091e0bd41a7c69f0cb604d212ac493182e139206cc3f707ea09541a780d888d311a423a85ae8faf22f45f14747808601822bdc5b90bb6136a28dc4a1036a36a216cc8ff0fae0b240868361000e1444497857b05b622a416a82d90b4e2ddc2928b69154e09a4117822515ae2c8c0d8849d0482146c0f0457b925e1d1c49782c9021a001c47f87d706c20b5c2bd85110b4e2cea2bdc61b0a4a09cc45e857b0c3525662e5821f8296093c12b80ed043d15ee2d38a9d1656089458b821b043e172c076825702a6052c2bd8b37099a228c06e8958936f153c1de492f91fe16c248ac1ad0e2523fe164810d000e144447f83610fae048c497891516ca0b645868511154a0d841128b21136e169c5bb49b79782127c2498a6916e60efc2b38b6e92ef205445b495b83721492497c8ff0592043400385110fae0d8459e8915878a22f4480851f0b5e13ec27c83db07e210e247fc2db0fae186c164810d000e0b5c1b088ff0a222ca454d85a7044a08bc59d8b15159224462ce84c891ff240428f85e911fd240624c849b07b923fe45e85af0a360f6c1fa8616917b11ac23a851e8faf0b240868553000d1d5e22687568fa30e7c6b447898546080a0a0c49d0281136e26d85d28e2701d404646fb82461f8a0d2c1a50501172622288bc84ff12845d642038b723482003c2df000e09fc2e488970df6080c67589348407176c22286fb01c2106c2de85a71a422e643898c4d051e1bfc384852b0cfa2fcc47c82031ac2067c1128cc703c11bee487841b0b7a34fa2e4c27f000e0b7c37d85c88e932ed46de46fb8df633ac47085bd054634842048d3507b60f6424f8cb31a2222aa37dc3610df6186448883fb12b51d1e2d38b408df7106c2de86fb0546348237dc1231111193e32789768d730acc5a345c98d7216f462e8d250b4e27545cc86ff186230ec4ee861905661e243c585c88d73317445f427f800e09fc2d9c1230fe90f8e0cf81e484ff001c691800705be09fc09183e28a1b272c267894a898f113c1868aae87c724ac1f188890de6210a1f1c2a907c624ac06f841b111216e4101885f0b4e2fd46ac880b0a56052c40f8471833e0782220cd5d07b50f8e22088430de624ac2f0810b088a037c20d844d18ea343438883e3174e1ae4087835306aa023c64a8a1488832e841b4844106d216e4692887c88830fb450e4369976a29a417d8bb684ff048c418414f899e110417685b281b3053c00e40d381520072003c007082a10f42d389450d8e1b442de84150ba5001e00382df04fe034c06c8123082a10f42d3892b0fde24541d385b91a3503665d08123082a10f43f783a708ae1b1c36885a70ba616e43fd40d3882a10f41b089010b4e0e9c37d845712061b1436383c518361b4463a85d311fe16e44ad890a800f048c16f827f000e034c20a843d0fae0e9c22b86c5183631d43e98415087a)))) (q (q (ReplayFast.packedGroup 6 0x1b0c618843f0b4e300461b8ccb0e1e2124441836910c9029605280d281db054c0f340898d361b7203fc4150e361b1c3688dc2803f048c090807f1296007a03fc01f0242048c164810d00fe03b40d08123003e01fc07684150e361b1c62786d10d8a306c26b86a90d8619f421f82ad199a08442d38b99105a0eac4c682eb180202243878a69105503b60768cbf106503b620a871b0d8e313c36886c509ae1b0c33e843f055a333410885a717323004044870f18d220aa044c82f0112295c45488088113037c41785bd14ae08f432185971012050c260804f03fa065a03fc4150e361b1426b86c7003e0ab409081230592043463982db05ba01fc0d08415055a1c6c36386c509ae01fc62786d10bd60a042d38c590ba2130404482190fae16c424f892f07e502264b58b2b1ae62b2a03fc5eb0b96313c36885a700fe1d04600887f18d2043c076407f8bd623142e58281050611442e884c1054a0744044807f15ae03cc12b42a5945a10e41b9896a821f0a0c044807f19b5007e0908123082a007c5b787d2803f048409182c9021a007c08781a1800e21b2087c01f082a1c6c3628c1b087e048c63a84150e361b1c368810f104e294c5cc86431082168c2658bb51075043e41e872f0e66169c15885cb0a220eac20a871b0d921bdc36386d10d8a306c21f82c91b5e17cc2ec85df0bba185c29585690ad6130c262871e81db275c406401f887e105438d86c5183631d420a871b0d8e313c36886c30d561b140918845021e023c00f883f173a20ec2658c7f0c861ffc5a18826803f023c04880930b4e36bc00f8b99104d007e3ff81fd05660e9421f85fd059208dc12d814b103a093c0f380ed042214ac00f8653054a1a243138145171e096c0a58ae4803f1cbc39987310e6a306c216842f02120e042f983e90616142c28783c30c52204c00f81a0821f105438d86c701be048c087883f189e1b442a783af1076132c63f86430ffe2564413410f882a1c6c3618ba7021e10bc21686c70da21b1460d86ab087e0e943578383070a0fa441d8b310b4616945d8884096df2d0438d4b438562333a4acc25b0566136c2f3895896831b1460d837a966331bc2e743af86b60ebc657437b887e31d21a8c37b06a11a0e1d186831661039e1fe80e718a92cf60a1852b03c52cee2668c84934f271414e89a68fbf10ec06e85a90fbd27ae16f89ea918b172c65247578eae231259bc1f317920512591c68d0cd10f6663583d88d771aec6c5495180be25421f1c2b507c52c8665a869488ab067c0ef43978b7211541cb4b1782be363a3abc6cf0d2e0d4a11dc415052e34243ab822704752c56099813104f922ce6e188b2961b0a743294af998ea266a17dc44305f526ae2d38c751356174a329c43f0ca526f621f8c509347010c00e49638b4a258a4c6c445192110c622185a5187110ae20a871b0d8a306c21f85f70bb21b3c34b82c9059e10ac218494188da00720ffc5cb058607fa49fc5eb0dd90d7e5bd835e917b0e74653481d8296172c16182568e7b105438d42f985f22992207c28d0d26103c4d1468399261b1a11dc5bd01c608ec3418c3d0ca21cf23abc7bb0dfe1c245d38c3d0e7b2e0c2138944885716d42e5899f082a302438d44238856108c58f471b887e251238bc68d0cb91c2e21f8701882a346a376c54709b5062e0c584ea83db26f40f68c270e151b9e06e8bbe8d270a342d382cf0d261b443738c49084e3012373c3e1189519fe2a4858a8b5f0f843764469851e16d40ff4431851e07fa20cc2c9113d103e2dc829b0bb624fa1a9c29317190c46139881c85fb0a3457c42d98b6a32c2166c98d0871083615a814b0402079a0a7c1af0e2503662e582b91961017e16c8b0d10a219fc222820d10fa169402f880b01b220c414b80e3059a210c139881e81b30b64586805f101608340a7867f0b9621f442880d90c8a210a06cc5a5081e0f04222843118721c043888cad0eae22141a983550dce21d202fcb0d041a21f42d2840f0782111406c814f08420b64428867f089a017c3aa88310b7a038c2e989410dfe0bac35a8307069a13042708c7111090b362de828918721c4438b871b0cfa1b4434b823f0ba20584166420d85b22c3442880d9029e19fc1b082fd041a20c217ec42107b6299424f85af0b3a1cfc39e8469127632cc2d182fd078a114407483110df2005c1438439003a210c03c82b90509053e586885f01b210644058b1510fa16940a74419961a217c20c867f01b22c5c43e8755117a20c258bc0d9162b0d8412fc41f1aa236da083c0e904be041a588c5b50c89083614b80e304192c3608f80d893df111461c467f81b227bc08f867f111127be16c80d9023e2142143c10b05260a1c4f783e1180927be149810b050e2e3460286ed0d2527560a58194937b13342e849ab8b7a22c24c6c5eb131a0a044a7c50706bd0d461a88438929709cc3e748bd8b7a36c23e0c29b181d1bb63688c4a8cff0a6c60946118996190a2e4c2bd19cd15ee1738bde89c7062c13644db8b960b0c30b43ed8b960b0c67643d596861c021dac14b040209d217dc0dd07a9094e24884e2849b16942fb41ff8c22239430b40d983fe036445b80e305b2094c46440d983fe036406f824d0c7e0bec139825312c90bee4de8253852e0832126c41b05b226a42de85a70ba61bfc6188c3b13ea) (ReplayFast.packedGroup 6 0x11ee0c48469820201820d4c5050351119e2298218870b1aac6188384889b00b409f438795662b1c0b08aaa847f170c11f4385870e0e141f48c22888f124c23384e883630c94179414183620502216ca99153a08c4544442b85222e3217fc28d05fd03e607080f9059d044e14d8c31174e044a0a9c40b02a510a6057872086bb10fc1ae4423888a2972207cc9d0c290f9e21f85030e350f4621f84170d8e313c3628c1b0be617e41198c7886a3042c6188ba70bca2b72088c29b0a5a044217ec0e305f90a9622d8b7f06a106862a783f2822b045400f81a1023e0484152862118e610fc41a83d110a90a9615281150bd6068408f801f0dda10fc41a83d187a20f9c44043d19b72168c1e841158342048408f801f02290f9e5bf86c3174e2e0c21786f4822b223c2ed8855022a36e42d1840e822b1bd444041138226045421783e6881f0a3461043f3857a32c21e8c28d18150f0e2178d030d210ec61338b2c82232e9c61886070c1210bc0884395803e238a1c1c29b0d1e1a542238c31187a34e41f343738bb60a3461241a1854a043416481a086d3007c3f042a586d2048c15243718bb617e21b4c08b06b7007c4114353987a1c6a195c4171a110c4e61e86511746109c64642fd8b86250a16ec41713790b2e3f0888f021e20d211dc4170e35043e21f841719f503b615a80ed1855034e26e8352803f0b2c069811f003e0b7420a843f0e3634f417e8d3d0476043a17ec6c318621f0436786970d8e313c36886c518361d5c3c8878f13a2037c2d38c5f051a2c7c17e8bfb0ba216ec2db831285bb105438d86c70da20b2c069811f003e001c12584150e361b0c61887c10d9e1a5c36386d10d8a306c355861d05ba020c45784150e361b0c61887c10d9e1a5c3638c4f0da21b1460d843f01be2fec2d385d30ba216ec2db87770eea0a3458f82fd06270b442fa85df02d6144c35d42dd8b4e317c14684230ba20fa416885f5098207ac2b185091422162c2c9852b0a920e6c1c08a048597001c06982a581060cb2125c6450b6a317a069c10d000e049400f824b01a6105438d86c70da234f411d85a718be0a342da86450855092e069861d082a1c6c69e86c30d8a30c460d87c104960a9416589d105fa277a165c4150e361b1460d843f056a21c417e8b1f0bb2343c4cb42a5882a1c6c3618c310f8234f4424824b082a1c6c3618c310f820ad441281fb1a1e17b417c85b10b4e2da458782cb16d5092e20a871b0d8630c43e0823b106d034e69e84150e361b1c36880d30c4227ac125884b05ba0cac3aa831306e5092e06989eb082a1c6c36386d10d8a306c3618c31087e336442b40d381a6092c37685eb1071092e21f84150e361b1c36886c51836092c15240d3882a1c6c3618c310d8a306c36386d106b610f430e80d310ad0d6e30e841513da10fc069c5a70b72176c30185cf01a617ca1a9c4d908fd0b7620a871b0d8e1b443628c1b0d521b0c5d389eb0c42113421f884b075614441958313133617cc4c680e30b7a2cec217842905d625245f586b514ca0b744d3432b8bd609cc15e85250c2626dc36540d38a560cb428484c103f6162a00fc01f06e2034c00381ff082a0cac362871a8657176460d832a86a30e94439432b887e2c7a17cc41f088108661e38cf683fb10fc2fc401f8b4e0dc400f80070c3a16c4083c28d16d1007e0698369023e0dc400f841503fa1c6c6dc85a314ca0bac1c1849f078a1b1c0838219142e113c1ad8a1484330eb455441fd85f20e0c432401f882a1c6c00f86cf0d2e0dc41b4811f05f20e5443280070c3a07f4195844f04310cae1a989d2803f0dc41b4811f05f2299417280d3072a2194175841f088211ec00f887b0d8e041e352841f082a0e8c18483510656133c0278107102107f61d181fc872b36e42d184150b720a6c50c8945084a347a1c1c4150b720a6c62d42ff85360b3a10ccdb914ca0bfc659821886e72724656894886e3001c045832c86d3001c08681a086a31a94368841f0e290c4e2d185a51b722712185c35b07290c1e2d487ba85bb0c1c20a85a51886173c17583190982270c2108b888507178412bc43f0e362e7c2fc41fd878a29946dc82ff06ea0dc46598a450871054e21d83d081a7001c0fe80d3023e105438d86c30d8e30c4368825704761f0445d81530bd61a4c2348c5e84af105438d86c70da222ca069c28304760a0c20a871b0d8a306c21f80d3051a103c2d38c750855034e20a871b0d8630c414187c1000e034c2da8256854b370c57c4283882a1c6c36386d11b86001c41442578c8a20da10cc3c517c229920fec007021a03d40d0c0850249043e14685a70855001e00385b901a71054069401f878a113c1ad83b106260d42003c00702421bec00f81210c32043c6748153882a10fc38d86c50d8e306c36889aa800f048c09082c9021a007c2a9800702a621c420a871b0d8e313c36880df197e1f7c2d3883701f6220c2e8804f18d213045cb886518fe20420a9c10f003e048c30c8ce9082a1c6c3628c1b06f632fc413410f9256007a069ccf10e35007e069801f0246105438d86c70da2373444640d381a6007c0908123082a1f8c21f871b0b4e1b0c36286c71862306c3688cca81a7007c09184150e361b1c36886c518361b0c618843f01a632fc2d38ccb106d034e20a871b0d8e1b443628c1b09ae)) (q (ReplayFast.packedGroup 6 0x135c3a982e514d230043db405180a21edc18483170f561efc1cf843d0ea6105c39382e10246046c3e8879d0ece1b0c06f8ba70d5630c435788bd011e024c048852b01aa0bc417780db0f0203643e4852f0a620a6c22585bf0bfe3044084862881b71eac21e8417001e0a5c5c1842f07b21c741fa83f30f9103563a984170fa21b0c35588bd0a561b1c35286c50d520c241cf843d06aa1c9c17282e108f2006c11483670652014c240855509de129c3b587c509a20834133821d0db61e04589821508c9014618487ab0f7e0e7c21e8753082e0d54393844905c20f04176811b07a61f44114876701b6035436186c50d8e014407b8ba70d561aa426b86a50c561abc45e836702a60ca42ca84a9012213bc243862887cb084411e405b899e0f943cb84dd099e1efc1f28537021610fc02d875319aa194c3e4829d0f09016e1728a6500b61d6a26ec4cf0f7e14dc3e2877309ba1eaa3b9c4cf0ee51e5e08e87668ee7022c3b9478592561e0202dc3a30e8a016c3d044cf899e0f94091873e899f007c26747378b4a1ed2267c5370e6e1e143b184cf0e530e7c39480850eb9133e1728a650ec2133c3b147858e6e14dc3a6841b0e5202143b187ad0eb91cde08e83e58e6e0f943c2876302361cfa3c2c05f0f091cde1f287fd0e6d1d7e20e8c3e8bef16942fb43e58f7e14dc1f2839f0e8a02143d543e58f7e0f943af875b899e1eda396c76300be1e9a359c5e108920d5435943e58e6e0f943cf87fd0f410f963ad872d0a6e104c3e886c3087a0d5439b87970f5e0f943d8c11b0ecd1ebe20987ad96821f423cbc75b0e5a14dc20987d10d8a306c1bd87448e5b14dc3ad87970e7614dc3ad879701161cb23cbc3a3010a10fc57d86c5183631d43d5475b8eb61e163d380850e7d1d6e39f87bf00be046c3b147378eb61cda3afc41d0dad1d6e3ce811b0eb6007c3cd45f78bee306c647474f858a24f21abc40b06ad137621f84dc8a730a5429c464b8c960b3a29cc5e50a5a181a13cc29104f10bee208828d05f514de3af87b10a6e1e5c29c874f0f5a105c38d86c51836176c21f8b1f0f5d1d7e3af85390e9e1ebc3d68417087e1c6c3628c1b08ce31d43c244678bd6119a3afc7af0f5a007c3af45398f5a1ebc00f81190ebd14de3d685370f5d11360c3844c8a6f001c08e875e886710d4219840688c714dc23185388a33147428c41ab835604f23c8c3750601133e21f84cf19c11a06527815f15590a7e64387230d020a7c2e180e1171508fe0718cd7047d1e3e3c78d8e8d671acc6a2478f97ca35d23bbc819074e205a3bac345077d084e07182128363008c0d8475795c6059c56c42138426042c1458c668e830ecc6574521892215b4290473389ee15c4291433986ea0ce2398c49519311cbe2038249097d1c8625584d31af22ea238fc6bf0a691c6620f8c3e875f00ac06080730852072c30483af01191c560138bdc81ff125c5de4045808a03fc030470f86760c04031470b82ee315a09ec02d0279103e0178cbc860336dc18040ef81de103a37bc8331372046c37b890687c330dc3888719174e30f460c83e10e351bee08586528def007c4df424f826604bc12741b1890606c237ac5eb057e0a022e7c4ad09e6173a365ca4917722ea423186e28d0f007c02f4399858e02ac30b84371aaa0e622d7c5a9154d09e62f085a7051a084c2de8279084e2c7c686871107c230a213cc5bd04f2319c2d786868c1b169c30646c98b4e16ac496435f86be10e235dcba50d4f16a4118460d8b561eda073c12f0262078a072c0e501cd13fe228860d09fd1a162dc86b6885b10b45c08b4f0aaa2d42216cb5316b615845b041a5885a1a9c5804103834a007207ec10301fa101a341c41718b508c64408231109e04743f9801f10f90d4e1a9871886232e7c6b442a584261a146434231851a0a943f98231110621f421f829b045e0b3a152c231110621f421f81190fb6105c4a286c70da237344404231846221fc43e843f0622210415286c5183631d444042a588b62ff415283ab10ba153c1d788688463220443e82310ffa2102118c2310fe6220443e81190fb624fc68a4231846221f22dac2970d25165e2f28c24885705ec0324383887e105c590842a8463007c440422f8d1e0e0c3258c3107be2df2116c2c10b2d08ae66e86168453104c1848682844f2f4c371415589e23622025c365063e0bca024c3f7048e012c0aa8049080d089619f85b4802312b40ac8b3280170044005806484470894114822b0462088c54a4225844e0894569822d157908961128233157d089e5438a8b044e2a32115c229152608ac5504229846a08bc1148b1a8d2b004400580608d2315646c94245848a063c16982648ce3155c6c946518492365a304c7470086046405645f9820a0d1c00445f3868213aa285c0230a16015a04bc06d172a025c31e86708ba719a433985cf829200140ce45b7858e153c0558d568b6b1254274459781e202ac08b43c3884e0f0a2b5c15b02ca2b7a2b4c5690ad62a3c1128ac08ad708bc1118a968ad32b5455182291639144e53a83251699143e2b3832710c1142e6d081348a0b2f445d684970699140e2d3870a89bb0d541cf85111a5e116a26cc2bf18ca2cfc2028d4e899f1c6461e8ce2899704b44a08bac898b120425583270ac2134a261c4830d9a0bcc24fc69b0cc1) (q (ReplayFast.packedGroup 6 0x17c12844458242225c48789251266111420d892b1a3a2412343c05f10d5104606e84111a650e1e1c38c0313e50e1e60183868c9b1d44469450383922bb2211c687141e273c37988d286e32d1c15789ba80d301a43ac8b650a0624ca034c069023e0a76435805f110d01a614e85b300d10a76034829d06e10b7e292874b16c90a76164829d14160b7c510429d853a0b564e7805f13b50a760918a3d021621ac02f84451a8a1acc3888ba7102a284c36989ba84a326c414e82d483331694128406980d21d643a68b6480d31d4c1b8864d00d222fc46e829308462d1c3888ba7058625da034c19900be01a44ed464d939e300c469406988461934034475392321c764f4805f13e50dc63a98757024614241b8884311121fd438e886a86e3288c50589d9126211141a883708eaf2d943ac8757141e273c46986f314191d66498851112491d5e288805f14411d4e0928753010614923a6c74d0a491d4e5b2874d0e951d4602f88de8e9b020c092474b932214444c245f78b72176c2fb471d9a8a0d4438842d782be2ac216ac2d705aa1c7239ac41f0e6a0f6a16bcb2d05ae2c9238ec2db168d1abe0a186ae8dab2f8c36b40f9920a1c7407c46898b161bda29dc27709be14ec30b45f584f2243a2efc4f30bbb00ec2ddc4ad02922c8c299452d8bbe177415385bb0ba217d434484810da90e1629683848e7301fc449460984223522218c4310fd517a6019879084270a74109423f854608fa2a8c4ad0a690c561c88314861312042f442f589060bd205ec0bd0611152e2ad8d9080930ff402444c582c61312173c2e70a9514fe0108550813b0b0404e404b8046012a19cc033067114ee29f853b0a8a001c23f43ff80fa149205cc0b90c11084e2f0821281cb0ffc07245af81ba16ba2cac4a70b291cd62ce82f88e5307ec238471586fe0f7a298c2c70a61152e23684790e2914c6298854a8e4f238c66a88c28e3b0a6414d89048e2b0edc1748cff000d1c3615d8d0e89cf125427345fb8b960b142fd47078e0e311a30accdd0c291c1e15f8cdc8dfb0dbc21c46e1889e06f236bcbc303790dc638883708da7172c66f46b9853a1ae2335c2890cd51abe2958470870b0e941c246a58532105c16786a518491aae26c86f4854b0a8408585e505491a962128b20854b0a2c15246a18d42006c49146a1940e007c504466b882e30d438d434f869e085232fc13102662f52227c031027d05a653a8ad502d22d7a10cc007089e0862329c03b0956352a1c9c2e9072514f61db81e088c3117c230853487230b9c1748391000d0e4e1738393000d0ede2a480070a790e4e1db83928c9729246c744e9896e13a22ccc5e70b32185a140c27d17ce0a02315c80d07562012314c43f08460eac65442858bd60a122ffc10b0526192a2fcc2bf199917a62aa8d928b2b1554369405580aa197c6c74551890a05a45bc454d800e31dc2a845378cd60552204c4090882102e46d8d350816104446f45318bce17a42a68d288a5f12ac1134521825e04c40f0431187560c446a245038fae32da276c5b116d1137612d8cd0843f096c10f44cf82162c32261c25b10390036006806485230a445a3448d83b62bb204ec0f1013a045a243c101001111ee5138167146511a6256814688cf00b40c1846888971a7c37586e11576134a224c0dd0461022604484d2885f02dc3a34405890a057425584d287e7156c26943f18aea3502183c325060d0f261e483c509d90fa601c8056878f00ac1e383cb00e6268a1efc4ad1b022c8c29a43d9894e00840b4832707af26745bc43d3803e246a1e0c3c508710e665788b7502c629ea1c3c68713d10d9e4f189e5003e245a1abc3a7110d0d5618e815285eb0c9417a43298afe256a184c5791a8108be14d822e8093101402443078046130a0a9c02902a5012e244804a8197032c23d42f7887a0d5a10ac48f04290bc627b852085df063c2fc42ed891a1c52170c59917d908a60da813a81db06ec6b6407980f2253a073c0e701d9087615a83d6842b00a417b420d832604040ca4153891e1a8409a410980660c141bc8d53197903de2458b7881b7036c52c8ad902d62b8a06dc0db02be058453640db94c2058c57e40d581b603541c340db8eae2aaa06ac15902ba2bf2048c39f10ed01463ec87dc8033122c6ba401588d628c2007c2c70a9e02ac07783990c1608aa003c015001e014409180070e7d005600a879b002a0064007805101221f0c02dc29b0d25006602d878b002b014400f800f80a2003c00c875105ca11e42368d5b0dce1eca007c00f00b6005408d8734803304640074015802a119c02885370dae107408d874b0b721ce41d18502802b005400c801b823608c200cc8cb00a10056233811b0e95003e29b805101b6006c0078015003203543868763082a0b9453287290ec2338c36386d1060d035606d876300a214dc06a87690b720b9453287290ec210ec2d4870081b714dc028805b01b61d6206ac05b0eb224fc06a40db8ec61d3421f84150e52115c36386d101b60ba41e386d707e210e42f58dcd0ed1036e37e876081ab14dc3b18765074a014420a805b0eb202443b4843f1a6e30b2049c39f087a0f7c1f4845719421c1a028c7450f62014402d878d022a1efa048c5eb08a20862028c745023e1eac29b805b0f1a1d143df8753082e01443d087d10d8a) (ReplayFast.packedGroup 6 0x4fe5848b5701622d341818b5f0aca21b41cf83b1091613bc2538da31b0902c61b2815280b30c5c245839b06760d145a68b5f026a11d42b1865d19c61b0436384d309aa1b4425486b6806b2d9456a803516ae01642c982de80b3122c2608303169a04d41b2865d02a60d3c31683a3082610ec33882df10ce2d9c2a2886f0bee21c201acb6515aa00ac1df83bb06fa19fc2a983030aea2d345b3813509de195435f855115da011c2154015802a00c401a81b500b201c60ab813880b303145b2822916be06d40188915011a2bdc03984f1150a1a640b6852f15d900d600a803114ea019c584803502ae05ac09f8b5e806b2c2453a8b6500b22d7c2b180b116ae164c038834b006a107460e8091010608164c3839f13110246048886c81632d945af84811612158c058831702562a14644853715da2bdc0e88b67038b36145eb81f282572d945af84811612158c0188073016a02340d78af709e2031c57681db16ce162c6c284a7077a1b6c1be871e818f12ac26986c10ba502c65848b6516be158c5dd851301622a1464482050a6e2bb40418af703a2162c4c140b1816a359c1df4059961229d45b2849700b22d5c2b2807101622a1429b8dbf15ed02c60588b57018e18ac0c28b2c818f2d5c2c784e1100a0e7c2a4880680e32eec15a8b4d06ca2604041885880b32c240188a7506722d3401180c700e20c5c02c8a8507d218c45dc81550389016653a807106820ccc18b8339169a008c24482e3006201cc1f8808d16ce06bc57b805915da05cc2824059825613bc2ac803b162e12b42ef86610cce19a452486d90cda18dc33a85bf0c0a01640f882950d0501c60388a85040b00c41df85530a6e07160a78af680e3125c01880b5077e0eec1f8855306fa2d9c277804915da05cc5d64049962e2c8c2a8401594ea2d940338ad50042122c00a8b0902ca006432d865d0c6e1b04024831707d22a140388b5f0ac63614202825080e3059400c86570cee01c405ecb570aca07ca038c02102ca006432d8637062e0fa45428655177228f4520839b016a0ce45a6815308ea10f41b18ce30d860fc45b380bd15ee361c0388cbb0c0902f601081650032196c31b831707d22a1432a8a49162e012e0e78aec809329d400a8ad500422c240b28b650032196c34f86370092031c58481650032195c33b83bf0aa607ca024cb0916ca2d5c15a804b07d22d34542873116be164c058850e802b2d9456a848b14ea08145ab80c9002a006414086550cba0ce401986bf0d822d7c48a8af700920c5c1928b67017a2a14365850280932d5c1df83bb0aa615e41be8b9116cd005656a8a75147e290c0ab816902b6161c5768b2d077a0efc0e384b90be6012418684070492005425a81c9038a03ba192c5551b050a065a68b57019229d424581350cba1b0419283bf062e0a0428543258aa6161c2bc8b5f16ce0c946c1420595aa29d451f8a43073612c45a68033091a055c0b4815b0e62125419e833115da2cb41a484b900922abc12484e5097e08140fd8daa891b122c53a80210032196c32e86370d82140424a8b5f064e158426284d315da129c246450194ea326418b8057050300e401d828089632b542458a75063e0d9402581530d3e056c3758aed0ce212360e48b66828300b40a0413d893a06dc09e44458ade3502200c0bd03922a14576815d0d96195409a43b78d8236145b343b183ae2d9a1d6cd8715ed02ee05d806487530c7417943a1805a010c6b2818700c90b7e16f83ab1b750e766c68018870f0624596434d83962a12067c0cf077d0bf6100880285bf21b41d6885885432d5c5b2859306ca0a82166c49b19310ad6193831f16be0a863988b4c853f02c45424281950a071c576426386ca2d32128c48d16cd03e60398a8481472d9c57684ef07bd01a62f582cc80cf01a408d80f900d2019c1288119023a098c2a082b7046e154c0ab814b15da028c140831709c22d7c25581470cd21b0420284d315aa120c14ec50116990a061dd838716ad028e1008b1505ce1c340cf84710bda150c1db85190145098e1368b2c84a301a408c811d076103e6034806701f2046c2a0825081f3019c034811b05be094415d80ab033e25ec140406980ce098c1508068808312c4020814880d301a42e480f9056a2d1c14e808311f103e63a985c901f20dc414f82fc81f301a42e489351266047c07c88968543048c034429f81c6170c58c429d8e3a0a6c1b8426385be020c034c29d0fe9019e034811b00d2019c08e826305822d1c4288843052a2222131c06700d2098c14f88431062165c444429f823a0a7a131c11900d106a6015874680cf0a841f68066814704dc0de406780d20a84033854702320b1c641800f07ea100430a8007023a028c13182010a422cb429882770b16164428e849b077606a41a6817903c10e1e4358875073a217a150c2a104a2046c03442a1854201a216ac3a910d50a8608e8119045a0ec214fc9c71352232414f89f484a322141de8b57074221aa034c06904a2111408f82a105aa0e1c3264445853a0a82211c95112b90dc6507805f14490a861508919126a24cc630890e85430a8416a810b07da1c7414982fd01c6301217ec9b100be26ea150c93307da24642fa890484a309442d982d5021604842118a250542179417e837084a301a422282d51256094435c89ba84a3))))) (q (q (q (ReplayFast.packedGroup 6 0x76c57b8aed032213c401d88a90336051419681dd05210056045800b80ce005400b8033001604f456a400b806606e400b802b0182023402e8b5f00e6245457b8035001615c44ad400b890a2d5c5428b670ab60dfc2798b910de21b7c00581570d2a0404596400b894e0f7c2698aed062e05d4005405d8afe0ffa01ac033002e00ac01a40339a32005c05f801700662d5c015805d011a01cc03b877710320e7c1d5881b192a208202ec01700662d5c56a8b09005606cc03e8af700ba2d7c2b38167090a024427b80b1062e02045a682e5060a126c0628aed016a147a062c167016502d609780470976007428c8bb50b3a2a8c53c86bd004a04941648a508167121425584050db61b745248657029200045bc408181022c22058c1670ace103c0408b4c81232d7c2428b0902ce2d5c5b3859105be0c5c6c286db0dba2ee432b8d8700062de202ec1b315ee0c0c5a6805d16ce15b4048815718f9024616f831706062d340a983ab010101760158a3f1486157c02e8337068e02040ab8159165a2bb43288045080d02066c68d2c80bb00ac025815702b201940238aec809734b432a8a491772173c5ca8aed150a05ec214403395aa2c2401580c300661c4c57b804b16ce15bc2924033818600cc5af8167073614240d98af700962d9c2b78d41077e2a1418b833b00da2d34696847502a6195421d8ce317721b140ce86a909ea0daa025c03316be12140b3804b062e0cec6c28b4d0dba195c696404b80662d7c2ae81670776103c1be8b4d17221c5c69640338afa1dd200bc017037200cc01880ed045212740ab816d16be1ccc5b3803516ae156c0628b6715da00c40a7808d15ee01cc2798715150900d60dc80c90b020ffc0464033802e06e453a8ad5004200d45ab804b16be05a41938485006602cc542803900ae18cc31c869b0d8201745a6849b0e662d9c25383f280bb0c9c17a8b8709a6135425385a916ce2da424c87328067012c5af8169006a2d5c53a8017037228fc521805d069600cc24d897d09f2149a02ec32705fa0b7a025c329002d00d600b858112b5005e68c8b0914ea28fc5218ad50042059400b808100f6020c01a8b5700ba2d7c2b38327090a194c576812f00960d2c172830509360424201830f0af62ed45e580d10b3a11fa025c01714ea2b540408083006a0b34025405d802e0204041803515aa2c2453a809109222d5c02e8523193e13ec5b38caf0abe0812048c0170102020c01a8ad514ea1cc4025cb4d16ae0ad458481650a1600e414f403594ea2c2456a8165004202d4542803516be1214025849b197a0c5c1dc83e9193e0edc31c404b95aa29d401c8b0902ca2d34289850a806b2b5458484910afa0ce42918c9f169a13f45b3848f15ee36646b7401794ea2c2456a8165004228fc521803516ae012c5af8567064e12143298aed025e02441a582e500660c1424d8109061e0c345e5847f0a4e01f42bd8bb50b36005a048cb5f14ea2d5c19382df10b216441cf854910b5012e5848ad5009601742488a3f14862f3202ec31702ca00842a9856d09c22d9c34c81b315ee342c0f980051af5012e5848b5715aa0b7c39882b50ada2d345b3848f02ca35d428588170caa00140d98bb9075900d653a8b0915aa00d45af804b062e14fc24281650042196c32e86370d820fa46c28a85088a2d9a025cad5090a29d45848165077e15bc5b382cd169a144c6c286dd0cae04d201acad516120ce45a6848f0afa0efc18b839b02ca00842848d7508ea054c32a865b0876338c5248bb90c6e1b141f486a9150a0dac222835916ce361c58b804b15ed00560338015006a173401580c116ca28fc5218ad50162055c02e8b5f02ba2cb4576804519f2011c0828091097d017656a805d16ae055c01580c1122a2bdc24584f1147e0c0c5a6802906ca03e418b834705e61a7c3758515074a2cb443380450df20b845b4875f0d7503e61818b4d06ca00ac060891515ee13c416f84290aa615dc54285150a522d9a02ec157018200ac51f8a4300ba2d7c0ae8b2d15da011467c8047020a019425f8335019f092420340b196ca03040588b57070e1a640fd862a816300ac060891515ee122c278805d16be02c418b833b169a100409a8b670cba1b0419240b180ba2d7c01580c1122a2bdc067857916ce129c058842900ca2a14023822715d902c601580c1122a2bdc0ba820915da023411380f880bb161c1a280ce806b00540158067161200d402e8157089a2d7c0b08aed165a011c23380830271009e17980271545028e0228065066a0d0c397405d96122d940518b570aca02c40418da516be164c095805d175e098c4a9412b97762d341b289fa81632d9458480a316ae1594015814f15ee13c4058831702562d7c2c98481018e18ac0b88aec82572d5c5b28303030e2d341b288048163028c5ab82df0b260a840c3880481472c240158b65018635c45a68489029e2bdc0518317068a04ac5af8a850ac61c84576804708ce2cb2051c0c316ca0efc1dd837d07422a1433f8553030e01642ba8047014500d6584801515aa00d40b38159165a2d7c5768d97012309042b440598056030c6ce4035802a02fc5b28b0915aa00540338035062e01645ab856501622d34181859310422d9456a8b09006a0c5c5ab80b1169a0c0c2c98b5f0aca06f409f8a851912024457681d115fd) (ReplayFast.packedGroup 6 0x89c1a64027804600540058027006a2bb2025c0150386008a01ac4b30aee2d941b0822915aa070c57b84f100ba055c0ad8a7503962a1401e806d0dc619bc01a804b169900d6014803480bb08a456a81c315ee12cc2bb81cb150a1b2c32a8019026a29d45a6818d00970cfc27340278046072400a4023802a002c5b38023004e04f453a804b16be01745768163094e29d41b0837706f22d5c5a685130ab6120c04481b080bb0054011802702da03b2025c0150046009c0db813a807f12141b0837706f22d5c5a680290751009e56a80230016009c5af804b15da05741b0837706f200fc5ab404b8046012c53a8015165a011c01580ca8097002c1b0853f0cb61a7c0d883791699009e56a802700460054005857f00962bdc02e815700ce2bb4596815b14ea030410783af05a607a2033c023092200542bf8b6700160d840e3870b150a0c5c5ca866f17660de45a68029091e0bca02ecb670d3206340bb8a7515da363c33083790cae04d45a6404b802a008c2bf802709fa310201acbb3024e0b8c10a862501ae2a8a013c02303720052011cb6716ca13bc00a800b06c2009c5af84a70aaa0c2437286e917721afc5d98023006a29d40bf802d00962bdc5ca8d870a6a2a14035837d0171012e0d584a109462da45a680418c922a8a01ac02316ce002c1b083090dd22ecc3728a4903622d3401a86cd15d900d600a816d036a2eba011cb6700160d8418486e51772292400a8ad500462bdc5ca8a85038e2bb40ae85ce8047002c1b083090dd2196456a802315da057407b80251545009e01382290029009e5b28b67002a002c0138a75031a2b5424584ef06c200d457b8041150a2e54339862d0ce214545ab85531535010624580430852016418b833f16ae2d3433880290c8e0bca01acad5091613bc1b081c1037e2a1457684ad006a2d5c2ab867106fe1c7c3724035831a161c54d402795aa122c5b38015001600d457b80270042122c1b081c702ee2a145ca866f0ce62ecc316867116ae0dd45a6821505e616ac18b844716d100d62458023004f2bb40ad878e804706fc00ac02716ae01045af8035004600540058b090ace0d841bc80ed169a055c0b88483063a2bb425584d30db61b74524869b029200041794041811a00d656a8b09006a2d7c0b3802716ae008c0058361008100d656a800b002a008c01a8b0900962bb40ac856d09660d841bc8b4d02a60c5c129404b8ada12cc24884f7025e05ec5ec81db00cd00d60138b5716122d9c2af8023002a002c01a808d16be012c57b84f306f203b45a6815702e20c7424180c715d9012e01a80230282005201ac02716ae008c584800b06c22b5401a8b5f02ce01061bc803f86aa2d3201acad5004e2d5c5848b670abe00d4542803f00222bb201fcad5006a008c24880151b2e00fc0f28243165900fe01383910046039c562403596122d9c011801500160d8401a8aed02b20de401f8b4d15ee054c18b804a807f06cc0204035804e0e440118015001628fc521817b1b2e12e40978491005601cc21480f3066e0d1c27284070a2e171c0694027806a008e5b280230122164c5848b5f0ac60172011c091004600540058b6516be0d841ba802701861204584856306c200fc5768161095601bc57b81af165a060c34c403f805a28fc521804702e22fc4032806101d20cd41a1840704922cb2013cb4d16ca2d7c5848a3d14822d9c0138aed02c204a425384ef05c612042b1859506120c8418c86e50dd218b452486bf08ca1b7c33d8469029214cc2e085e309a207c414c803f197225c2013c0c3005a2d94023817100ca0c5c24083090dd22ecc013409180460236226801480ef010c05d406f89e2341c2e9402396ca2c240118b570aca002c56a848b06c201bc576815900ee2d9c0408a8503ae2bdc27885150dca1ba45dc86591b2a000c07b40818aca2ccc0f98a77157501de0ac848b0ce21b943748a490cb235f400080f680df2d94584802316ae159456a848b00160d8403781db03a22a1457b84f117560552037cb651612008c5ab85650b1e0176005808b00b9008e5b28b0915aa122c00a800b06c20dd45a6802900462d7c2b1816701ee0d3c32e83cd0c5a1b0455d84d10b4a13b2011cad500522d94584848b0982005c576815901ee054c1a786550cba1034524862d0d222d9c01181bd00831a640c78b2c80470e6c0278a3d1482075c542803d1afe01040a284af065e1a8c35a823903aa2d1a00bc04702f6016200ac0150046005a033cb9d03b21532011ca75006a2d5c005836106f206ec0768b4d063e008c1a58085102d008e011815702e62bb401d80570c6218cc524869b05e6117c0a4403586ee002a00acb651612002c01a8b570aca005402e859301fe005a02ec085104100d65b2801714ea2c24005836106ea2d34244801501fe2d7c2b1816b0a26112c0d8403382e6113a00bca750016005c5848ad502ca0d841bb837916ae2d3418f8152802f2c245b28ad514ea00840b280f70cae19dc05e800b06c22c245b28ad5091629d4010816501ee1974316869116ce195c33b865b0d3e195431d8bb9149228f4520839b06ea2d34179821506460c6c1e68015002e2a1401c815515ee074457681d51afe05140f78b47095e08e414b83ef012a026c356806f0701005e56a8b0914ea059434c802101ee19545dc8a4903ae)) (q (ReplayFast.packedGroup 6 0x22e4060889a81bb047408b80dd120a017c0a040dd822e1fd408b80dd0242345c05d82130191045e20a80dd00fe007c679890a81bb02fc13980dc817f01fc00f87e881770aac6a482110116050c0a440a9817e0474090840b022e02a44dd8a1b1a26237a054c1210816047405f81171a2e02a449480bb112d02a668b813918c61b9c36880a90c9e287209cc8b70f12238208bc139011610fc4a286c509ae045c3648927113610444964117928a1b1426b81171802287c67d89b48273007c09c87df00fe240a05fc273023a048402880dd017e16c400f86c902721f7c595828b1219054e60f89da828b18240a2414f80a2340206dc19f0e52077c2b9854900e635dc06d414986e224d207fc43d08761a8204ac6870fe9014608e8123012a054c12d80510116024c07f88ed1a7a23a207fc01f101d032606489dd133e25cc4ed409582460252064c8bf11c20a9445b40958192025407f87f9110e10fc66a888e81ff03fc084cd3d0fe903fe090801f11121bcc3ee4095812a0b6c090815707da09a206ec109110d032604a80c900a2210c16d815701ea09a402883ed082e1c6c36386d1108e028c42440c980a2032412e88c3117e007c44a40c982ae048413440a98152037c4824095823a02540a9825b0192048c40740c9812a054c12e8051024603243f0884711160a2c44387f9082e10fc09583e70622014c2d18bb110dd03263f0823101ba1ac40a74095824602540a980ff00a205243fa8051029222142d3805f01be096c405886b1b5e1c245f980c918d2217a0a4c01f027b34f43f540ff82a609743ee805102a6097412d8d3d082a2284460871b099a169c0a4409580a2054c12e80ff012a1ac411840959a7a178412e8237027a236446e84cd012903fe3e98155121a03fc48741559086112416e41538246054a0a7c14f13b5054e0a9883502a61fe40288153183e211a0a9c12300a204840a981550836169c41383e7106105564588d3d116d054e03f80510211053e46182dd122502561458094827b04f412d8261116d04f6451825d128d042642187f518ba20c207cc10901f215ac16b410981f229540ac8a5e81f3299c2b58ab880a30474028813d0556067c0fb827d02a60974120808b0126021c07c810917861d2207cc2ab033e09f40a981f70482077c09e81230116021c12e874700a2024c16d8109089e03e2054c6411365024e21188ea80a3047415581f7033e09f40a9824103be04f432f8d0f086a048c10b808b010e05540548051082e087429585d904e6053c38d86c31862057c4ba860312aa024c4ab415f91de007c4af4155833e077c0398d9f003a0554265846d179a06f20a7c2ab03ee067c13e81530482077c09e825d015e021c045812305b604242278bc30e9203e2084c19f029e06f2028c13d02a6097409187cd027a067c0fb82ab02a6022c13e824103be01cc10e852b04ba048c16d827302be067c0ef8d0f0bda1764057840900a21c6c05486c3186225d4084860282bf0e5444e4155833e11c40ef8549015901460cf847103be02b42a4838f00a22c2c331815f15dd054e090813d04d1053e0cf847103be31f421781808293301c2e8414581c2170c11e86af0c05050e07182a318a630ea09ec11d04e604f409187f9040e096c0a28a251376176c11f862f0286023c1558454828b048c130825b059504fe087888e827b096c1308273040e04f409f8897126a241468b841b0bb6080c2d380e11b86293414786ff0a5619f4238819f02860f9413e413f882a169c03f871b17b6242a09ec25b04e6007c02f813d083604fc3c48141811626c209fc08b141d04f6130801f1a4504ee1d5898c82731ce444d4103962a040a095c41701be11645d140bf817e1fe2065c9450d86032c1a889791341032e48980cb12110036009800c8253082c4fb41278c36330a08bc8b919f6238a084c8d70126235207fc8950fbe244a07cc6bb0b620e62079c3f50b8a1102077c1cf0e9d008e0bc80228167057405940ed805e1c3a057c0af035100d60c4803481cf11f417340d7855e087a068c5ef034d033e20e88a6818b0a6c06240cb985e321a064c41b0a190316347822f174e30c42138425156d030e21f83531a09030660f88c2817f211c60f8834817b0b1c2a780ab01dd02ee22185ae812b066404a40b9857a0a1205ac5db0b720f5462f40b18b72303c39186d118c5028e2dc8c62812b110c126405390c6014c3f04091848e033a046c86306ae21ba033c6750d7e118a00ac067002a2b6a044c173068a00b42eb407189de16ea037c2ef008a12da033c01500ce2ad2035cae114d6056c561406782b6298a02ec0eb022d012e5d982ec808309ec2d08220807f0fec21c40279772173a011c0470056030c05140158d0205940ac8a5a80170054013800b01da05f4596400b804600540138ad50016055c0e48aed02ba31f45af403580560304022400b804e008c00a800b00962bdc0e48aed15aa06e40e58a8505e22d7c255803f093e2ea2013c023002a002c5b2802716be00d456a8031036a01c401a8ad506c2017453a81c915da12ac0da817f175e2d3428d8b6903922bb40e18af7075e2a145d486610d36010202ec03515aa06d41b081c915da019c02e8b5680cf0d841ba83071699017626286dd0d3606c414e403583922bb40ae81c915da12ac0e18af709e2) (q (ReplayFast.packedGroup 6 0x63c03741278056018a07bc65901ed033608080cd0249048609081e48247214c42883a51099048612181e2823b035c2c5401b9a92006a08bc70d0035041e370801a82071b5c00d40f387c6006a078c1af003503ae0da801a810f021c00d40e7835a006a072c1a3003501f603e801a81bf07ec00d409d910a048c04e893113e2039446e8af313b2037c510863f113e288a072c11f1109027606f809d1109037e06f89310236221206fc6f713e20a5c3498a20814b007c3f240279492009a003c00701490176003805c81bb001c29d40db800e03aa06cc00701c9034e00380d281af001c13b40d1800e24ea00ec0070039033e0cf801a816b10fc20a80b4819736e411840b9826204cc05c40bd8b9604bc09982c501e20962050c1f50035027e0de801a8107020c00d4007800e0b9456b83dc800f001c1748051013e022c05e879d0f321e542d282f70f26226405040bd8c1a027c04580a101ce02f43d5801f0eb902f6050809f00a2001c2a482e9113211e423685ad020e187406587b705ee1e82050c08b013e10fc028847908da16b400382e508ee147c31080a10f8a1ed406887a9082a007c5b68b7706ca115c3b286c7017a1b4434287c681430144310846d011611dc28f84790b5a001c17480cf0c1a2c3c5bb85630a222dd439d80a11591033e067808b01ad033e028862108da022c23b851f08f216b43b780ce81af11b423b851f08f216b40fa81f908e61cac3a2873b0462133428885a516e1032e04f843f082a0e441cd84570d8e1b443628c1b13de1eec06582f70f0e03643bf40cb8f0603643be408b8116006a04fc7b30e7e1efc00382e9010a032c3d3809f188a0e4c3cf89630f790146028801a81a31cdc3e240cf8c1a2dda065c72d0f7d03260fc801a818b08b4092407b84e6006a034c0ff08b5013e20b871b0d9e1a5c16786c70da21b1460d843f18c6169c58f807f0a59013621f83e08037013400d87cf0192046c448801f1159013608f81190fce0d6c064401b819e208c06780c5133201a40658705019e23ec03d80cb0bd60864064811501be01a406c82b911fe075c666821704de03cc63984ff03a20ff41fc83c5003611bc027804d179d033e0658069018a0324068801f0e0a23f406780cb113e01a2068c0cb00d2031406488251726036a067c11d0192048c06d40cb81960cb4067811d01ae23ca067c0c91a7a3314065c0cb019e19ac06440cb8192034406540cf819e0a4c06bc0c901a3007c4b740cf819e046c06b80ca819f032c0648d3d1045032e479811b102501a606e806901ea049406781170dea13641638b1501a2003c00380690206038406e80c9082e03d438d86c7189e03ec02786210c8a151c49d8707039e048464580cb1045048626f820104ce065a08bc069065a045c08140cb8192105c38d86c719ca032a08bc0c9070601fc4b74103819e040c4b080c9082e1c6c36386d100d2259c5888c628207032420b871b0d8a306c1bd896681bb0374064811b11e2007c4b340f3826604c405c876c81bb046c06e80c900fe23ea06ec069065a0324146832a819f03144b4899900fe0322034c0690246047406e80cf12ce048c06484cf1025037606480db803e1f9a034c069019f048c08e87e680d3032420b871b0d8a135c600801b078a04540678451055a01a407981a0819f032400f8999018b033c06d80c50fcd036e064801f1046031606480dd082e048c19680c5019e10fc06d40dd819e031408f8890818b048c19680c9018a0bfa06dc0b511f5035e0648d3d11f5033e08d80cf02321f3a067c11d065a208c0648417087e02d2064c0cf01ae23e40648cc081af046c40f40cf823e207a065c0cf0035032645580cb01922bcc4b640cb85920434065896481931064164810d01922652065c8f9065a16d44c940c991f20cb414d88ab0162264a060c43f051217fa00dc98b0182006c47b40c1803e263a028c12300a102a616f885f05aa2212029c41f17a2358c13f871880a3030408e87f900a20304443405180a2014c060888f087e3354423811510de02a415485db17461b1426b8c0107a208c428485111116082c0cf8d49037a24443a4405180a610fc06080dd00a204843934051841602a408e80510552053c090824f1a22067c2f680c902961ca429e8573026e1372064cd49042e067c45280db0daa0544043807d09960692029c103018210fc5d186c509ae014405482b10192172c3a2888b180208c4029880f11ea035c04380ca80a710fc5d186c509ae30041188c1b0d5203d4095805318d229a45da886f05d6168c09d4103818204843f040cb8562292c2f582170205030608e80c101160252060c4150e361b1c368801f0196047406040cb823a022c065809481af0ac42e5870301ae130c2ce83f707b5030606080a30ff503760548051024d032e00f8273023a04f2064c0510251030609080bb823a1f2a054c11d022e048406e80a9017626ec4998c1f019102ee09080dd0152030408b84170e3610fc36180cb174e270449c881513c102a608b80dd015226ec05d89328153045c09080dd01521f8420b871b0d8619f46188139127224242ed8bff051e07dc0a24139882e1c6c08a813f1382176c1e8850903ee34440cf85ed037a13243a4411781ba045c4dd893304e6054a08bc0dd106a048406e82730182211c26787f88183) (ReplayFast.packedGroup 6 0x157c008852b0106000c53880050b1a00840b88ae9004e2f12010c08b0251001600481870041000e00480eb160a03c457a802316a2157c0088d0b03e6000c00286790cea18d4013805715d20c9c0198b58805303c40f04023965200a45388023160a0044004852b005a06140b7814902a500b6008808300a220040148a7100462c141cd852b101600b409280bb021a105c22e86c50d9e306c34b82cf051e09ac11b8a2f005e2ba458b86650d160a0c153860103f900be12081cf043a09c43ff402d8022020c08c80a4805300240148183165100a60148ae90062010c0118b05005e2bd42798009005a14ac03b8059062e0cec5ac81491692120c0634031804600bc57a8009005a2c140088083150201b459e8ae902e2175c044831706762d645a484831b0a1b6c5dc8d86805f03c40044029801200b40118b05002214ac04181710bae022418b833b16b205245a4848303890046008802381d60022008c15700122c140088a7102d62d6407881068023002401881570a56020c00880f100c1004600480f1165204140ab8083001200c40228b05002214ac51a8a3715ea008c5ac816115d2011c09084be80472ca454f810502ae020c0048031008a09fc5b18011150228d451b849700de2e5411284e90cde2d2418b804a802300240088a71004603ac582402382ae05ac2278b588043113c00440118012055c041802d0e8e04045944009959e00240108011005229c40218157146a28dc02c8b5902ba008a014c16502b600d2008c08300120084014801114e2010c5828acf011603b45a4848f026a19743608b29020202dc18b83451b0a2d62008c02f00222ba2017c0090052073c04f401180522c140108acf00222c5a014cacf005229c40108009038e2ba46c7801180221982014cb29004200245678189153e00940148553038e07045748af5004e2a6c32a897f16b100a65678a9f004a00840148317068a2d6424284a707ad00a60c48083090d00860048acf0a56020c5a8802114e2010c594802900aa062401c8a9f16b210b40128485094e25fc32e86c109a60c5c18e8065005e2d2202ac009004229c4594805502be00245a8802114e22ca4582855f01222b3c5ac802b010604046368317016502460c78055820202ba014cacf00522c1404f8159024d00a60ab8acf00722d640ae802880732a7c0418a35146e00ac0378b650b0a2fbc0a28b62806b2c14014c1c715d10086567802900422ca2014cb510a562d64216848507b100860148b0500122b3c0e38ae902b60144010805501ea138a014c1eb013e2b3c0b28b510abe00240e7815280132b3c5408035160a0024538816500522d441bf855f03e619e433a86590d7e11846ba40118cae0042014ca81006a00245388acf160a059401080830022196c32b86370cee0fa40f983170aa6022c1df40118a7e04d45ac8339169100260088009006a2a040aa8b59094e2c145678167153e00944bf8a35146e19545248d7f004500460048035013e2c140968a81159e14ac0418b510b1a0dfc008830b10ea00a400b8879023204da014ca81006a2c145a8852b159e04b404f80090b1a0044185808306fe21d401b804715d205646be86670c7a21e400f80988023154c03a83030052011c0088ae880532d240158083003a005c5328231153e29e41e78b3516c5005e015806309c20faa004c035160a2a04295808300122d441bf855f10ee2bfc18580a8801300d45828acf010600240ab801702f6011c5ac8485011603b45a481350cba1b046c28317077d005e004815715022b3c574803d1afa198432b8083026a2d241ba833b077d002601a8b0515022b3c041801715d200f40ac8d7d0cc2195c09a8b49067617a40044017805600d45828acf0106005c2eb8b59062e0cec24281671b0a2d2436e80290cae2de201aca81159e28d451b803914e2039c57a8b950cde189c01a8b51012204c404b802395d2008c594413182ae05d40b140979b02057454d8b58812316245b2403581be00e453880e715ea2a045ca86730d1a152c5ac818d0056020c51a8a3716ca00d425c8d970f720cdc1a3809117de1dc201ac52b010628d451b81e9165200d41778131048a1a7201cca8100722d9404180e701162bd404b837d06fe2d442c483bc82c736045744055807601520afc17915d105562c18b6482a72ba43118b16824f073c57440b7808602dc093413982722012097c0df1a8d01ce0158073025d054617c85b0827f014409f414f80a2049204dc07508721bf44a740998132001404d4149960a2d642ae8b60828b08cc11a8ace8287086c2f3859f192d04fe08f813e8283034430b41318b0a062a052c0a5101d027604e801f0fed04b60968131013d04f6428882900fe215209dc855027604f209fc13b10a904f642a80bb0836214438d86c70da202ec0518856827704643f6801f10a104e640183a7101501866cd8060800f001c18a409584ca0692046c08d012a08c45bf801f0d8a1fb460d8430826f007c3f8413388d6110205dc7e10fba105409987e301761cf409b86c70fa61b4412541379a7a1f8205dc0bb06d21f72099c13300a21f52099c12b0fb904be021801c825704bc095828d016a032c61087f8825f0464095c0b50fc1032e2d185ab019501f603e801c825318ac40540f38086049a064c0c901e5031e0b080c680df)))) (q (q (ReplayFast.packedGroup 6 0x2ec00987f9001e222c4438035087e0a34065804d108e24fc60588348053004c00dc0f5029d004e01a828d0e8600ac41a80430052211c15b8acd0036029c10b8012805300ac41a8887006a105c14180c30a12011c006888f052a00a2023c5a3001e222c00086bb01161d22015c02b008e211a015c035110e00ac03d888e808f221c01a83830087046405d402b8d4a04aa007c8870086154c0158023001e31cc02440438aa6221c01a81190ff2010c0608846808701ec015c88f110e00d4095888f0022221c445803501ea003c0218879074a00ac0238be9108e023c3618acd02221fe2021c01101ea010c0074047874a0e140234049908e00d4314808b10dd003e05d8035110e20d40078383108d003e41a8049029e00d400786ab111d003e14c800f165d012605d8835110e053c02482bb108d01261c18034808f1b0c5f4404580a204ea021c05101890106028813c807f0144091403d80a2227a01cc05103fd00de0288644806b014442a403380a220a2018c051107100be0288850805b01443f6402780a22002012c05110a5008e028862080430144136401180a2187a007c05104cd0036028861c800f00340108007004e003c4e6400d8022003469e802480230044010c00d003e218c00680070042007c4e64021823e003400f80270526003437d88ce800f009c003807b0041001e0038027022e17ac0118a0280570e9429c8c3317d1009608d8862800f009c0158007004a247c4e6810b06ba0032012c025004d001e01380250bfa001c013402b804e046c012886280530b045a3402780a2003401489e7004e046446384170e361b1c36880a313c900a602889e500a2009c0068d3d00fe270c5c989a4804f01441b340238046003a010c021000e009605a800c8047007c0064021800e003400f8920800f280c0108007023e218a003c91f119e0a6c0068dad06261c94303852b021e26bc431800713fa350c3618113011e0322010ca03001a0a3408c88cf0d4a26bc3828862801b014400689cb0046247401089ff00be27e400381248047014408689ff001e278a010c11f10bd0036028800d123a278c149869313fd003602889e300422804086800d13fd008602889e318c227fa009c08700f9001e08a89ff021a007c02f8006801f003c008c0510022020c0924011823e1fba007c00d0232003c5008011052a0a644e589ad0e0a217a008c0b11199003e0068119016a1e8c3d2800f11a1003608c800d0022046c0098d3d10bd006606f85cb0296037401489d4802b0144310800a80270a342d380130bb217ac60689ca802701445fb88e518f500462fe89ad116a1dec3bc800f84761b1460d837b051a013a006c051046e01fc13c89cb0bf2099c14685a7165a2cac310811b1abe24440004007810a27f41e989f88007014430e828d0015000600085fd0aa6000c2a380df000e003c008800d015e0054009801915a2293c27785dc8033154c0118019004219543258b06804729cc52384ef095a009401785328043154c1ce4013802a154c56d8aad073a296a008c5fd03ce183c5848ad515da0564016400d8006037c096809f00ea033c0038001001e00442f3843701ca151c01181a51522168c0208013001a022c08c80ad0e82097c09c8020801b01ac06a80d30019008e06f809f000601d406780070002003c008801d80a20992008c5e7086a014406f854708a2154c13a85cb05862a94074825905f22ce40458119002603f408080ad061a0df41c6808d16a613bc008400f8002037c096809f000e179c0288075039a073c043805d024a054404a822304820692003c54709b6037c04f80e500a204b4000808b001e163400e8023024a022c043854709b611441af80d9000e29e40138493166a03442638db6804f014404a402388a216dc1af401d87920252007c0df010e027c03a812d0a8e17f42a98003001e0fec1e58a3f145628e430b801d0b06073401b847b00e228a2007c0df0116027c07284510046003c1af402388a2037c096809f0116021c2a380510002049401185b1019e03942fe85530006026c21c83b307160e2411181a50602121c07e80d1097a12942c180f90059008e6db83b301350086049806901fe1b1460d8021003e1c042de88e6804334144a640018002037c04f81d3039e01d4096854708a203940678023025e16340ca802100560f1c02180ab01b60834031809b06860cd430584328047137c06b81408043037c04f81d3039e01d409685470b1a06540158073008635dc1d980630eaa050c010400181be027c2a381570bfa154c001802305660b1c0e6802d00022c1c5418aeb004e00c42c6402782ae138426f858316a602041b0836519322d2a000c1570aa613bc0138a7d14fe12b42dd8533000200be07b86f0804f055c2a9802715b600bc5738583006306540668192805f0dfc03381f2805b2d9c5428aed004f00f4038402381be04b42a38023023a184a011c54701be027c0968619004610dc2838617045603442e284df0b1a0dbc03c8937024a17a40a884a4804718642a380df03ce05341da809f00ea04b401185e70bd6021c00e805d024a086c53c402388a200fc30b4021802629e4031401194de2d4c57380491605000e0288b6500062d84472861d16c9002605d812b02321fea002c5db04ad000e00480eb160a03c457a802316a2) (ReplayFast.packedGroup 4 0xb62005c003001620c403d8021104d002e019828d0015001600788310e7a1b3c34b803305a207ac36386d10d8630c420a8837001a349c00289750baa14242b1852b09821a2200ac4530bd61bd41e08507006e0fd409980d080070064022800f051a000c00c800d02962bb408c8157145e029c0508b09002a154c0f98b370cf200ec3138a75028e005c2558b5e803328bc1608119017602f4011800f007217642f3828d00060bec1188441083a03cc00c4023945e1bbc018802f004334f4007401d8b462ed40034019802a151c00c40118b46053c6dc86a68007169c00181190041000e0018025003a07b404e400b8022002a00ec01d0043000c010802316590076405801f02321f92001c003003a2cac01385b100a61cd45484027800600745968b2b001a151c0a782c70b322f8c26480008007037c001802116562cb40a7800d0bf632040778d5f0205000e08c8027000624fc421801f0fd5000e0018024804f04640128027050e1fd43fd8415072d009e08c82c30dda179c17c85b1168a0a4c0844025808a00940178415008224fc0618030804b010402285cb004e00942668451005228ec5958b5d004213ac07484210df234c401f8b548053009c01284cd04aa2c9c09f8020802730141e182ce801f00d44438029001e04ac447400f8052)) (q (ReplayFast.packedGroup 3 0x400280110006007c21f84150e3600243628c1b187200f43f540058002006a001c00f000200b400f802e8003000c11b804100060004002884304f2003a002c005023202e400180bb1a26002a000c005000202e4003800b802a08c2003c119182a02ea000c1190176000c11d86c70da20e0c0028001108a003c6728b990c22007411840018176038420b823b0d8e313c07d86d10d8a1aa41c1800f19ca2e6432182310116168c5da8007107a1d2448080010be20db2002c00306e6222403f800e8007000c019828d1062002c41b80050255002e00580031062003c2d3873d1a7a0464363882701761b4415f8b850a8e) (q (ReplayFast.packedGroup 1 0xe00087f5000e20c40718003052e0a340658012800f000c0078001000e1fd4004805b11110026003800f0002000c3fa8011007a0a1c4214007801e) (ReplayFast.packedGroup 0 0x20c00280bb001e000c0038001017d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19324 : (runProg 6 (evenMask 217) (s19324,get4 s19324 0) p19324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h62 h64 h70 h78 h80 h87 h90 h112 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4789 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1234 87),(R Z5810 u112 112),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u107 Z2238 107),Z3226⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z4891 u8 8) u124 124),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R (R Z1516 u77 77) u94 94),(R Z7141 u94 94),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,(R u49 Z2523 49),Z3575⟩,⟨⟨(R u80 Z608 80),Z5249,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1779,(R Z7650 u28 28),Z1779,Z1779⟩,(R u113 Z2719 113),Z3859⟩,⟨⟨Z1028,(R Z5473 u22 22),Z1028,Z1028⟩,Z2017,Z2882,(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4809 u8 8) u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1306,(R (R Z5863 u112 112) u124 124),Z1306,Z1306⟩,(R u107 Z2277 107),(R (R (R Z3316 u112 112) u124 124) u126 126)⟩,⟨⟨(R u87 Z336 87),Z4941,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1588,(R (R Z7263 u74 74) u94 94),Z1588,Z1588⟩,(R u113 Z2557 113),Z3641⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z5284,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1851,(R Z7729 u64 64),Z1851,Z1851⟩,(R Z2782 u126 126),Z3882⟩,⟨⟨(R u87 Z1071 87),(R Z5660 u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2052,(R u113 Z2937 113),(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4853 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1388,(R (R Z6599 u64 64) u94 94),Z1388,Z1388⟩,(R u45 Z2334 45),Z3433⟩,⟨⟨(R u70 Z391 70),Z5008,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u87 Z1615 87),(R Z7443 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,Z2628,Z3756⟩,⟨⟨(R Z934 u90 90),(R (R Z5322 u22 22) u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1880,(R (R Z7768 u28 28) u64 64),Z1880,Z1880⟩,Z2819,(R Z4036 u8 8)⟩,⟨⟨(R u87 Z1177 87),(R Z5706 u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u45 (R u43 Z2103 43) 45),(R u43 Z3015 43),(R Z4706 u112 112)⟩⟩,⟨⟨⟨Z188,(R Z4872 u8 8),Z188,Z188⟩,⟨Z1456,(R Z6819 u28 28),Z1456,Z1456⟩,(R u49 Z2491 49),Z3500⟩,⟨⟨(R u43 Z522 43),(R Z5050 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1678,(R (R Z7522 u28 28) u94 94),Z1678,Z1678⟩,Z2673,Z3799⟩,⟨⟨Z996,(R Z5443 u22 22),Z996,Z996⟩,⟨Z1943,(R Z7791 u94 94),Z1943,Z1943⟩,Z2852,Z4232⟩,⟨⟨(R u87 Z1196 87),(R Z5751 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u43 Z2214 43),(R u62 (R u45 Z3115 45) 62),(R (R Z4748 u8 8) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4793 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1240,(R Z5825 u124 124),Z1240,Z1240⟩,Z2242,(R Z3236 u64 64)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4897 u8 8) u112 112),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u62 Z1523 62),(R (R Z7192 u28 28) u74 74),(R u62 Z1523 62),(R u62 Z1523 62)⟩,(R u49 Z2528 49),Z3609⟩,⟨⟨(R u45 Z631 45),(R Z5255 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u43 Z1789 43),(R (R Z7659 u64 64) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2734,Z3863⟩,⟨⟨Z1032,(R Z5490 u22 22),Z1032,Z1032⟩,Z2023,Z2886,(R Z4534 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4839 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1315 26),(R Z6366 u94 94),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u45 Z2307 45),Z3325⟩,⟨⟨(R u87 Z345 87),(R Z4960 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1599,Z7399,Z1599,Z1599⟩,(R u49 Z2577 49),Z3672⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5298 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,(R (R Z7737 u28 28) u94 94),Z1858,Z1858⟩,(R Z2786 u126 126),(R Z3984 u8 8)⟩,⟨⟨Z1093,(R Z5667 u112 112),Z1093,Z1093⟩,Z2061,(R u26 Z2962 26),Z4636⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4858 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1395,(R Z6758 u74 74),Z1395,Z1395⟩,(R u45 (R u43 Z2393 43) 45),Z3439⟩,⟨⟨(R u70 Z395 70),(R Z5016 u112 112),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1625,(R Z7449 u28 28),Z1625,Z1625⟩,Z2643,Z3761⟩,⟨⟨(R Z959 u23 23),Z5363,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1885,(R Z7778 u94 94),Z1885,Z1885⟩,(R u87 Z2823 87),(R Z4047 u8 8)⟩,⟨⟨(R u87 Z1181 87),Z5713,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u109 (R u107 Z2140 107) 109),(R u107 Z3042 107),(R Z4728 u124 124)⟩⟩,⟨⟨⟨Z193,(R Z4877 u8 8),Z193,Z193⟩,⟨(R (R Z1463 u90 90) u124 124),Z6833,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u113 Z2507 113),Z3506⟩,⟨⟨(R u107 Z548 107),Z5197,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7535 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2678 u124 124),Z3813⟩,⟨⟨Z1005,(R Z5453 u22 22),Z1005,Z1005⟩,⟨(R Z1965 u6 6),(R (R Z7796 u64 64) u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R Z2861 u64 64),Z4252⟩,⟨⟨(R u87 Z1200 87),(R Z5763 u112 112),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u43 Z2222 43),(R u109 Z3145 109),(R Z4772 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4798 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,Z5834,Z1254,Z1254⟩,(R u43 Z2246 43),Z3260⟩,⟨⟨Z315,(R Z4922 u22 22),Z315,Z315⟩,⟨Z1573,(R (R Z7238 u28 28) u74 74),Z1573,Z1573⟩,(R u113 Z2549 113),Z3615⟩,⟨⟨(R Z747 u16 16),Z5264,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z7688 u28 28) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u62 Z2748 62),Z3873⟩,⟨⟨Z1036,(R (R Z5499 u22 22) u112 112),Z1036,Z1036⟩,Z2043,Z2891,Z4551⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4844 u8 8) u112 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u26 Z1325 26),(R (R Z6566 u28 28) u64 64),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u45 Z2312 45),Z3351⟩,⟨⟨(R u80 (R u70 Z381 70) 80),Z4991,(R u80 (R u70 Z381 70) 80),(R u80 (R u70 Z381 70) 80)⟩,⟨Z1605,(R Z7410 u64 64),Z1605,Z1605⟩,(R u49 Z2591 49),Z3710⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5303 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,(R Z7754 u28 28),Z1866,Z1866⟩,Z2804,(R Z4006 u8 8)⟩,⟨⟨Z1128,(R Z5682 u112 112),Z1128,Z1128⟩,Z2078,(R (R (R Z2995 u90 90) u124 124) u126 126),Z4672⟩⟩,⟨⟨⟨Z150,(R (R Z4863 u8 8) u112 112),Z150,Z150⟩,⟨Z1408,Z6787,Z1408,Z1408⟩,(R u109 (R u107 Z2420 107) 109),Z3465⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5028,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z7458 u94 94),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,Z2650,Z3765⟩,⟨⟨(R u87 Z979 87),(R Z5392 u112 112),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1889,(R Z7783 u94 94),Z1889,Z1889⟩,Z2834,(R Z4104 u112 112)⟩,⟨⟨(R u87 Z1187 87),Z5731,(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2176,(R (R Z3074 u28 28) u64 64),(R Z4739 u8 8)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4882 u8 8),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1467,(R Z6852 u94 94),Z1467,Z1467⟩,(R u113 Z2512 113),Z3524⟩,⟨⟨(R u107 Z557 107),(R Z5210 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1744,(R Z7566 u64 64),Z1744,Z1744⟩,(R u49 Z2688 49),Z3821⟩,⟨⟨Z1018,(R Z5464 u22 22),Z1018,Z1018⟩,⟨(R u70 Z1976 70),Z7844,(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2870,(R Z4356 u22 22)⟩,⟨⟨(R (R Z1223 u22 22) u23 23),(R Z5779 u112 112),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,(R u107 Z2227 107),(R u62 Z3176 62),(R Z4777 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4805 u8 8) u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1293,(R Z5853 u112 112),Z1293,Z1293⟩,(R u43 Z2250 43),Z3299⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z4933,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1579,(R (R (R Z7248 u28 28) u74 74) u94 94),Z1579,Z1579⟩,(R u113 Z2553 113),Z3620⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z5272 u112 112),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1840,(R Z7701 u94 94),Z1840,Z1840⟩,Z2764,Z3878⟩,⟨⟨Z1041,(R (R Z5507 u22 22) u124 124),Z1041,Z1041⟩,Z2048,(R u113 Z2921 113),Z4568⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4849 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1377,(R Z6590 u94 94),Z1377,Z1377⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3359⟩,⟨⟨Z385,(R Z4999 u124 124),Z385,Z385⟩,⟨Z1611,(R Z7433 u64 64),Z1611,Z1611⟩,(R u113 Z2605 113),Z3721⟩,⟨⟨(R Z930 u90 90),(R Z5311 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1875,(R (R Z7762 u28 28) u64 64),Z1875,Z1875⟩,(R Z2812 u23 23),(R Z4016 u8 8)⟩,⟨⟨(R u70 Z1137 70),(R Z5698 u112 112),(R u70 Z1137 70),(R u70 Z1137 70)⟩,Z2094,(R u43 Z3005 43),(R Z4693 u112 112)⟩⟩,⟨⟨⟨Z165,(R Z4868 u8 8),Z165,Z165⟩,⟨Z1412,(R Z6796 u28 28),Z1412,Z1412⟩,(R (R Z2458 u16 16) u64 64),Z3491⟩,⟨⟨(R u26 Z473 26),(R Z5042 u112 112),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u80 Z1668 80),(R Z7502 u28 28),(R u80 Z1668 80),(R u80 Z1668 80)⟩,Z2660,Z3774⟩,⟨⟨Z990,(R Z5403 u112 112),Z990,Z990⟩,⟨(R u45 Z1899 45),(R Z7787 u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2844,Z4212⟩,⟨⟨(R u87 Z1192 87),(R Z5743 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R (R Z2203 u74 74) u110 110),Z3105,(R Z4743 u8 8)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4886 u8 8) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1489,Z6872,Z1489,Z1489⟩,(R u113 Z2518 113),Z3547⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5217 u22 22) u112 112),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1768,Z7608,Z1768,Z1768⟩,(R u113 Z2712 113),Z3830⟩,⟨⟨Z1023,(R (R Z5468 u22 22) u112 112),Z1023,Z1023⟩,(R u70 Z1988 70),Z2876,Z4477⟩,⟨⟨(R u87 Z1230 87),(R Z5791 u112 112),(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u107 Z2232 107),(R (R u62 Z3182 62) u64 64),(R (R Z4781 u8 8) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4790 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1236 87),(R Z5815 u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u107 Z2239 107),(R Z3232 u64 64)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R Z4893 u8 8),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R (R Z1517 u77 77) u94 94),(R Z7142 u94 94),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,(R u49 Z2525 49),Z3578⟩,⟨⟨(R u80 Z610 80),Z5252,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1780,(R Z7654 u94 94),Z1780,Z1780⟩,(R u113 Z2720 113),Z3860⟩,⟨⟨Z1029,(R Z5477 u22 22),Z1029,Z1029⟩,Z2018,Z2883,Z4520⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4810 u8 8) u22 22) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1312 26),(R Z5865 u112 112),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u45 Z2299 45),Z3318⟩,⟨⟨(R u87 Z340 87),(R Z4947 u112 112),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1591,(R (R (R Z7264 u64 64) u74 74) u94 94),Z1591,Z1591⟩,(R u113 Z2558 113),Z3652⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z5286,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1852,(R Z7732 u64 64),Z1852,Z1852⟩,Z2783,Z3883⟩,⟨⟨(R u87 Z1072 87),Z5662,(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2054,Z2946,Z4617⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4854 u8 8) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1391,(R (R Z6600 u64 64) u94 94),Z1391,Z1391⟩,(R u62 (R u45 Z2335 45) 62),Z3434⟩,⟨⟨(R u70 Z392 70),(R Z5009 u124 124),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u87 Z1616 87),(R (R Z7444 u28 28) u94 94),(R u87 Z1616 87),(R u87 Z1616 87)⟩,Z2633,Z3758⟩,⟨⟨Z936,(R (R Z5324 u22 22) u124 124),Z936,Z936⟩,⟨Z1881,(R Z7772 u94 94),Z1881,Z1881⟩,(R u87 Z2820 87),(R (R Z4038 u8 8) u124 124)⟩,⟨⟨(R u87 Z1178 87),Z5708,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u45 (R u43 Z2114 43) 45),(R u43 Z3018 43),(R Z4708 u112 112)⟩⟩,⟨⟨⟨Z189,(R (R Z4873 u8 8) u124 124),Z189,Z189⟩,⟨(R Z1460 u90 90),(R Z6820 u94 94),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u49 Z2495 49),Z3501⟩,⟨⟨(R u43 Z531 43),(R Z5055 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7526 u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2675 u124 124),Z3800⟩,⟨⟨Z999,(R Z5444 u22 22),Z999,Z999⟩,⟨Z1949,(R Z7792 u94 94),Z1949,Z1949⟩,Z2853,(R Z4236 u112 112)⟩,⟨⟨(R u87 Z1197 87),(R Z5756 u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u43 Z2217 43),(R u45 Z3117 45),(R Z4750 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4794 u8 8) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1242,(R Z5828 u112 112),Z1242,Z1242⟩,(R u43 Z2243 43),Z3238⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4898 u8 8) u124 124),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R (R Z7193 u74 74) u94 94),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,(R u49 Z2529 49),Z3610⟩,⟨⟨(R u45 Z634 45),Z5257,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u43 Z1801 43),(R Z7677 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u62 Z2736 62),Z3864⟩,⟨⟨Z1033,(R (R Z5494 u22 22) u112 112),Z1033,Z1033⟩,Z2026,Z2888,(R Z4536 u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4840 u8 8),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u26 Z1316 26),(R Z6458 u94 94),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u45 Z2309 45),Z3327⟩,⟨⟨(R u87 Z346 87),(R (R Z4961 u22 22) u112 112),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1600 87),(R Z7401 u28 28),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u49 Z2579 49),Z3680⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5299,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,(R (R Z7739 u28 28) u94 94),Z1859,Z1859⟩,Z2787,(R Z3988 u8 8)⟩,⟨⟨Z1122,Z5668,Z1122,Z1122⟩,Z2063,(R u62 (R u26 Z2965 26) 62),(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4860 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1400,Z6779,Z1400,Z1400⟩,(R u45 (R u43 Z2394 43) 45),Z3460⟩,⟨⟨(R u80 Z396 80),Z5017,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1627,(R Z7451 u28 28),Z1627,Z1627⟩,Z2645,Z3762⟩,⟨⟨(R u87 Z967 87),(R Z5368 u112 112),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1886,(R Z7779 u94 94),Z1886,Z1886⟩,(R u87 Z2828 87),(R Z4048 u8 8)⟩,⟨⟨(R u87 Z1184 87),(R Z5720 u112 112),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u109 (R u107 Z2141 107) 109),(R u107 Z3044 107),(R Z4734 u8 8)⟩⟩,⟨⟨⟨Z194,(R (R Z4878 u8 8) u112 112),Z194,Z194⟩,⟨(R Z1464 u124 124),(R (R Z6839 u28 28) u94 94),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2508 113),Z3517⟩,⟨⟨(R u107 Z551 107),(R Z5203 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,(R Z7536 u94 94),Z1731,Z1731⟩,(R Z2679 u124 124),Z3816⟩,⟨⟨Z1008,(R Z5454 u22 22),Z1008,Z1008⟩,⟨(R Z1967 u6 6),(R Z7817 u64 64),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R Z2864 u64 64),(R Z4304 u124 124)⟩,⟨⟨Z1201,Z5764,Z1201,Z1201⟩,(R u43 Z2223 43),(R u109 Z3147 109),(R Z4773 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4802 u8 8) u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1255 26),(R (R Z5844 u112 112) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u43 Z2247 43),Z3261⟩,⟨⟨Z318,Z4925,Z318,Z318⟩,⟨Z1575,(R (R Z7239 u74 74) u94 94),Z1575,Z1575⟩,(R u113 Z2550 113),Z3616⟩,⟨⟨(R Z748 u16 16),(R Z5265 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),(R Z7690 u28 28),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u62 Z2751 62),Z3874⟩,⟨⟨Z1037,(R (R (R Z5500 u22 22) u112 112) u124 124),Z1037,Z1037⟩,Z2044,Z2892,Z4556⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4845 u8 8),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u26 Z1326 26),(R Z6582 u94 94),(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u109 Z2320 109),Z3352⟩,⟨⟨(R u70 Z382 70),Z4992,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u87 Z1607 87),(R Z7424 u28 28),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2602 113),Z3713⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5304 u112 112) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,(R Z7755 u28 28),Z1869,Z1869⟩,(R Z2809 u23 23),(R Z4007 u8 8)⟩,⟨⟨(R u70 Z1131 70),(R Z5693 u112 112),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2081,(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z4676 u112 112)⟩⟩,⟨⟨⟨Z161,(R Z4864 u8 8),Z161,Z161⟩,⟨Z1409,Z6788,Z1409,Z1409⟩,(R u109 (R u107 Z2421 107) 109),Z3467⟩,⟨⟨(R u26 Z462 26),(R Z5031 u112 112),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1656,(R Z7459 u94 94),Z1656,Z1656⟩,Z2651,Z3767⟩,⟨⟨(R u87 Z980 87),Z5393,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1890,(R Z7784 u94 94),Z1890,Z1890⟩,Z2840,(R Z4112 u124 124)⟩,⟨⟨(R u87 Z1188 87),Z5737,(R u87 Z1188 87),(R u87 Z1188 87)⟩,Z2177,(R (R Z3075 u28 28) u64 64),(R Z4740 u8 8)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4883 u8 8),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1468,(R Z6853 u94 94),Z1468,Z1468⟩,(R u113 Z2513 113),Z3525⟩,⟨⟨(R u107 Z558 107),(R Z5211 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1754,Z7584,Z1754,Z1754⟩,(R u49 Z2694 49),Z3823⟩,⟨⟨Z1019,(R Z5465 u22 22),Z1019,Z1019⟩,⟨(R u70 Z1979 70),(R Z7845 u64 64),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2871,(R (R Z4360 u22 22) u124 124)⟩,⟨⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z5780 u112 112) u124 124),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,(R u107 Z2228 107),(R (R u62 Z3179 62) u64 64),(R Z4778 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4806 u8 8) u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1302 u90 90),(R (R Z5854 u112 112) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u43 Z2252 43),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R Z4934 u124 124),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1582,(R (R Z7253 u28 28) u74 74),Z1582,Z1582⟩,(R u113 Z2554 113),Z3633⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z5277,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1841,(R Z7703 u94 94),Z1841,Z1841⟩,Z2772,Z3879⟩,⟨⟨(R (R Z1064 u22 22) u23 23),Z5653,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,Z2049,(R u113 Z2924 113),(R Z4572 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4850 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1383 u28 28),(R Z6594 u94 94),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u45 Z2330 45),Z3382⟩,⟨⟨Z386,Z5001,Z386,Z386⟩,⟨(R u87 Z1612 87),(R Z7434 u28 28),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2614 113),Z3733⟩,⟨⟨(R Z931 u90 90),(R Z5315 u22 22),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1876,(R Z7764 u28 28),Z1876,Z1876⟩,Z2815,(R Z4020 u8 8)⟩,⟨⟨(R u70 Z1140 70),(R (R Z5699 u112 112) u124 124),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R Z2097 u112 112),(R u43 Z3007 43),(R Z4695 u112 112)⟩⟩,⟨⟨⟨Z185,(R Z4869 u8 8),Z185,Z185⟩,⟨Z1444,(R Z6797 u94 94),Z1444,Z1444⟩,(R (R Z2459 u16 16) u64 64),Z3495⟩,⟨⟨Z474,(R Z5044 u124 124),Z474,Z474⟩,⟨(R u80 Z1670 80),(R Z7503 u94 94),(R u80 Z1670 80),(R u80 Z1670 80)⟩,Z2661,Z3793⟩,⟨⟨Z992,(R Z5408 u112 112),Z992,Z992⟩,⟨(R u109 Z1918 109),(R Z7788 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2846,Z4216⟩,⟨⟨(R u87 Z1193 87),(R (R Z5744 u112 112) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R (R Z2204 u74 74) u110 110),(R u62 (R u45 Z3108 45) 62),(R Z4745 u8 8)⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),(R Z4888 u8 8),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1510,(R Z6883 u64 64),Z1510,Z1510⟩,(R u113 Z2519 113),Z3551⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5219 u22 22) u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1771,(R Z7646 u28 28),Z1771,Z1771⟩,(R u113 Z2713 113),Z3835⟩,⟨⟨Z1025,(R Z5469 u22 22),Z1025,Z1025⟩,(R Z1990 u110 110),Z2877,Z4479⟩,⟨⟨(R u87 Z1231 87),Z5792,(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u107 Z2233 107),(R (R u62 Z3184 62) u64 64),(R Z4783 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4791 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1237 87),Z5822,(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R u107 Z2240 107),(R Z3234 u64 64)⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R Z4894 u8 8) u112 112),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R Z1518 u77 77),(R (R Z7144 u64 64) u94 94),(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R u49 Z2526 49),Z3591⟩,⟨⟨Z611,(R Z5253 u112 112),Z611,Z611⟩,⟨Z1782,(R Z7656 u94 94),Z1782,Z1782⟩,(R u113 Z2725 113),Z3861⟩,⟨⟨Z1030,(R (R Z5483 u22 22) u112 112),Z1030,Z1030⟩,Z2020,Z2884,Z4528⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4812 u8 8) u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1313 26),(R (R Z5867 u112 112) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u45 Z2300 45),Z3321⟩,⟨⟨(R u87 Z342 87),(R Z4949 u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1594 u23 23),(R (R Z7289 u64 64) u74 74),(R Z1594 u23 23),(R Z1594 u23 23)⟩,Z2574,Z3654⟩,⟨⟨(R (R u80 Z828 80) u112 112),(R Z5287 u112 112),(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨Z1853,(R (R Z7733 u28 28) u94 94),Z1853,Z1853⟩,(R Z2784 u126 126),Z3885⟩,⟨⟨Z1076,Z5663,Z1076,Z1076⟩,Z2057,(R u62 Z2958 62),Z4619⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4855 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1393,(R Z6672 u64 64),Z1393,Z1393⟩,(R u62 (R u45 Z2337 45) 62),Z3436⟩,⟨⟨(R u80 (R u70 Z393 70) 80),Z5011,(R u80 (R u70 Z393 70) 80),(R u80 (R u70 Z393 70) 80)⟩,⟨Z1617,(R Z7447 u28 28),Z1617,Z1617⟩,Z2639,Z3759⟩,⟨⟨(R Z957 u23 23),(R Z5326 u22 22),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1882,(R Z7774 u94 94),Z1882,Z1882⟩,Z2821,(R (R Z4040 u8 8) u124 124)⟩,⟨⟨(R u87 Z1179 87),Z5711,(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u109 (R u107 Z2129 107) 109),(R u107 Z3037 107),(R Z4712 u124 124)⟩⟩,⟨⟨⟨Z190,(R Z4875 u8 8),Z190,Z190⟩,⟨(R (R Z1461 u90 90) u124 124),Z6824,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u49 Z2505 49),Z3503⟩,⟨⟨(R u107 Z542 107),(R Z5193 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7529 u28 28),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2676 u124 124),Z3810⟩,⟨⟨Z1001,(R (R Z5449 u22 22) u112 112),Z1001,Z1001⟩,⟨Z1955,(R (R Z7793 u64 64) u94 94),Z1955,Z1955⟩,Z2856,Z4240⟩,⟨⟨(R u87 Z1198 87),(R Z5758 u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u43 Z2218 43),(R u45 Z3121 45),(R Z4768 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4795 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1246,(R (R Z5829 u112 112) u124 124),Z1246,Z1246⟩,(R u43 Z2244 43),Z3239⟩,⟨⟨(R u70 Z296 70),(R Z4900 u8 8),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z7200 u74 74),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,(R u49 Z2530 49),Z3613⟩,⟨⟨Z724,Z5262,Z724,Z724⟩,⟨(R u107 Z1815 107),(R Z7684 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u62 Z2742 62),Z3866⟩,⟨⟨Z1034,(R Z5495 u22 22),Z1034,Z1034⟩,Z2029,Z2889,(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4841 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1317 26),(R Z6562 u28 28),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u45 Z2310 45),Z3328⟩,⟨⟨Z348,(R (R Z4963 u22 22) u124 124),Z348,Z348⟩,⟨Z1602,(R Z7402 u94 94),Z1602,Z1602⟩,(R u49 Z2588 49),Z3684⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5300 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1861,(R (R (R Z7740 u28 28) u64 64) u94 94),Z1861,Z1861⟩,Z2795,(R (R Z3992 u8 8) u22 22)⟩,⟨⟨(R u70 Z1124 70),(R Z5675 u112 112),(R u70 Z1124 70),(R u70 Z1124 70)⟩,Z2066,(R (R Z2993 u124 124) u126 126),(R Z4656 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4861 u8 8),Z139,Z139⟩,⟨Z1401,Z6781,Z1401,Z1401⟩,(R u45 (R u43 Z2395 43) 45),Z3462⟩,⟨⟨(R u80 Z397 80),(R Z5024 u112 112),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z7452 u28 28) u64 64),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,Z2646,Z3763⟩,⟨⟨(R u87 Z968 87),(R Z5370 u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1887,(R (R Z7781 u64 64) u94 94),Z1887,Z1887⟩,(R u87 Z2831 87),Z4056⟩,⟨⟨(R u87 Z1185 87),(R Z5722 u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2155,(R Z3047 u124 124),(R Z4735 u8 8)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4879 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z6843 u28 28),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u113 Z2509 113),Z3519⟩,⟨⟨(R u107 Z554 107),(R Z5205 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1742,(R (R Z7538 u64 64) u94 94),Z1742,Z1742⟩,(R Z2680 u124 124),Z3817⟩,⟨⟨Z1016,(R (R Z5459 u22 22) u112 112),Z1016,Z1016⟩,⟨(R Z1969 u6 6),(R Z7832 u64 64),(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2867,(R Z4326 u22 22)⟩,⟨⟨Z1219,Z5767,Z1219,Z1219⟩,(R u43 Z2224 43),(R u109 Z3150 109),(R Z4774 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4803 u8 8) u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1258 26),(R Z5846 u112 112),(R u26 Z1258 26),(R u26 Z1258 26)⟩,(R u43 Z2248 43),Z3262⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4926,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1576,(R Z7246 u74 74),Z1576,Z1576⟩,(R u113 Z2551 113),Z3618⟩,⟨⟨(R Z749 u16 16),Z5267,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),(R Z7693 u28 28),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2757 u22 22),Z3875⟩,⟨⟨Z1038,(R (R Z5502 u22 22) u112 112),Z1038,Z1038⟩,Z2046,(R u49 Z2895 49),Z4560⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4846 u8 8) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1327 26),(R Z6586 u94 94),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u109 Z2323 109),Z3353⟩,⟨⟨(R u70 Z383 70),Z4993,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u87 Z1609 87),(R Z7425 u94 94),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u113 Z2603 113),Z3716⟩,⟨⟨(R Z906 u22 22),(R Z5306 u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1870,(R Z7759 u28 28),Z1870,Z1870⟩,(R Z2810 u23 23),(R Z4008 u8 8)⟩,⟨⟨(R u70 Z1133 70),(R Z5695 u124 124),(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z2082,Z2999,Z4680⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4865 u8 8) u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1410,(R Z6792 u64 64),Z1410,Z1410⟩,(R Z2456 u64 64),Z3488⟩,⟨⟨Z463,(R Z5033 u124 124),Z463,Z463⟩,⟨(R u80 Z1657 80),(R (R Z7460 u64 64) u94 94),(R u80 Z1657 80),(R u80 Z1657 80)⟩,Z2653,Z3769⟩,⟨⟨Z986,(R Z5394 u124 124),Z986,Z986⟩,⟨(R u45 Z1892 45),(R Z7785 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2841,Z4206⟩,⟨⟨(R u87 Z1189 87),(R Z5738 u112 112),(R u87 Z1189 87),(R u87 Z1189 87)⟩,Z2178,(R (R Z3077 u28 28) u64 64),(R Z4741 u8 8)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4884 u8 8) u112 112),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1471,(R (R Z6855 u64 64) u94 94),Z1471,Z1471⟩,(R u113 Z2515 113),Z3545⟩,⟨⟨Z565,(R Z5212 u22 22),Z565,Z565⟩,⟨Z1755,(R Z7601 u94 94),Z1755,Z1755⟩,(R u49 Z2700 49),Z3825⟩,⟨⟨Z1021,(R Z5466 u22 22),Z1021,Z1021⟩,⟨(R u70 Z1982 70),(R Z7848 u64 64),(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2872,(R Z4365 u22 22)⟩,⟨⟨(R u87 Z1228 87),(R Z5782 u112 112),(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u107 Z2229 107),(R (R u62 Z3180 62) u64 64),(R (R Z4779 u8 8) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4807 u8 8) u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1304 u90 90),(R Z5856 u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u107 Z2270 107),(R (R (R Z3313 u112 112) u124 124) u126 126)⟩,⟨⟨(R u87 Z334 87),Z4936,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1584,(R (R Z7255 u28 28) u74 74),Z1584,Z1584⟩,(R u113 Z2555 113),Z3635⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z5280 u112 112),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1849,(R (R Z7704 u64 64) u94 94),Z1849,Z1849⟩,Z2773,Z3880⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5657,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,Z2050,(R u113 Z2928 113),(R Z4580 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4851 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1384 u28 28),(R (R Z6597 u64 64) u94 94),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u45 Z2331 45),Z3388⟩,⟨⟨Z389,Z5006,Z389,Z389⟩,⟨(R u87 Z1613 87),(R Z7435 u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2616 113),Z3735⟩,⟨⟨Z932,(R Z5316 u22 22),Z932,Z932⟩,⟨Z1877,(R (R Z7765 u28 28) u64 64),Z1877,Z1877⟩,(R u87 Z2817 87),(R (R Z4030 u8 8) u112 112)⟩,⟨⟨(R Z1143 u94 94),(R Z5701 u112 112),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R Z2099 u112 112),(R u43 Z3009 43),(R Z4696 u112 112)⟩⟩,⟨⟨⟨Z186,(R Z4870 u8 8),Z186,Z186⟩,⟨Z1445,Z6801,Z1445,Z1445⟩,(R (R Z2460 u16 16) u64 64),Z3496⟩,⟨⟨(R u26 Z475 26),(R Z5047 u112 112),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u80 Z1671 80),Z7507,(R u80 Z1671 80),(R u80 Z1671 80)⟩,Z2666,Z3794⟩,⟨⟨Z993,(R (R Z5409 u112 112) u124 124),Z993,Z993⟩,⟨(R u109 Z1931 109),(R Z7789 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2847,Z4224⟩,⟨⟨(R u87 Z1194 87),(R Z5746 u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R (R Z2206 u74 74) u110 110),(R u62 (R u45 Z3111 45) 62),(R (R Z4746 u8 8) u112 112)⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z4889 u8 8) u112 112),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z7073 u94 94),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,(R u113 Z2520 113),Z3572⟩,⟨⟨(R u80 Z597 80),(R Z5221 u22 22),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1772,(R Z7647 u28 28),Z1772,Z1772⟩,(R u113 Z2714 113),Z3854⟩,⟨⟨Z1026,(R (R Z5470 u22 22) u124 124),Z1026,Z1026⟩,Z1996,Z2878,Z4480⟩,⟨⟨(R u87 Z1232 87),(R Z5793 u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u107 Z2234 107),Z3211,(R (R Z4784 u8 8) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4792 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1238,(R Z5823 u112 112),Z1238,Z1238⟩,(R u107 Z2241 107),(R Z3235 u64 64)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R (R Z4895 u8 8) u112 112) u124 124),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u26 Z1520 26),(R Z7191 u74 74),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u49 Z2527 49),Z3593⟩,⟨⟨(R Z615 u74 74),Z5254,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1784,(R Z7657 u94 94),Z1784,Z1784⟩,(R u113 Z2726 113),Z3862⟩,⟨⟨Z1031,(R Z5484 u22 22),Z1031,Z1031⟩,Z2021,Z2885,Z4532⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4838 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1314 26),(R Z6314 u94 94),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u45 Z2301 45),Z3322⟩,⟨⟨(R u87 Z343 87),(R Z4956 u22 22),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1598 u23 23),(R (R Z7292 u64 64) u74 74),(R Z1598 u23 23),(R Z1598 u23 23)⟩,(R u49 Z2576 49),Z3656⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5289 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R (R Z7736 u28 28) u94 94),Z1856,Z1856⟩,(R Z2785 u126 126),(R Z3962 u124 124)⟩,⟨⟨(R u87 Z1083 87),Z5666,(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2060,(R u62 (R u26 Z2959 26) 62),(R Z4632 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4856 u8 8) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1394,(R (R Z6755 u74 74) u94 94),Z1394,Z1394⟩,(R u45 (R u43 Z2383 43) 45),Z3437⟩,⟨⟨(R u80 (R u70 Z394 70) 80),Z5012,(R u80 (R u70 Z394 70) 80),(R u80 (R u70 Z394 70) 80)⟩,⟨(R u87 Z1618 87),(R Z7448 u28 28),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2642,Z3760⟩,⟨⟨(R Z958 u23 23),(R Z5358 u112 112),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1883,(R (R Z7775 u64 64) u94 94),Z1883,Z1883⟩,(R u87 Z2822 87),(R Z4045 u8 8)⟩,⟨⟨(R u87 Z1180 87),(R Z5712 u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u109 (R u107 Z2139 107) 109),(R u107 Z3041 107),Z4720⟩⟩,⟨⟨⟨Z192,(R Z4876 u8 8),Z192,Z192⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z6828 u64 64),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u113 Z2506 113),Z3505⟩,⟨⟨(R u107 Z547 107),Z5196,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7533 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2677,Z3811⟩,⟨⟨Z1002,(R (R Z5451 u22 22) u124 124),Z1002,Z1002⟩,⟨Z1964,(R (R Z7795 u64 64) u94 94),Z1964,Z1964⟩,Z2859,(R Z4244 u124 124)⟩,⟨⟨(R u87 Z1199 87),Z5760,(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u43 Z2221 43),(R u109 Z3143 109),(R (R Z4769 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4796 u8 8) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1253,(R Z5831 u112 112),Z1253,Z1253⟩,(R u43 Z2245 43),Z3241⟩,⟨⟨Z300,(R (R Z4902 u8 8) u124 124),Z300,Z300⟩,⟨Z1572,(R (R Z7201 u64 64) u74 74),Z1572,Z1572⟩,(R u49 Z2532 49),Z3614⟩,⟨⟨(R Z746 u16 16),(R Z5263 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),(R Z7687 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u62 Z2745 62),Z3868⟩,⟨⟨Z1035,(R (R Z5496 u22 22) u124 124),Z1035,Z1035⟩,Z2032,Z2890,Z4549⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4843 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1324 26),(R (R Z6565 u28 28) u64 64),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u45 Z2311 45),Z3339⟩,⟨⟨(R u70 Z380 70),(R Z4965 u22 22),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u87 Z1603 87),Z7406,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2590 49),Z3708⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5302,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1862,(R (R Z7747 u28 28) u64 64),Z1862,Z1862⟩,Z2801,(R Z4005 u8 8)⟩,⟨⟨(R u70 Z1127 70),(R Z5677 u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,Z2076,(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z4664 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4862 u8 8),Z141,Z141⟩,⟨Z1407,(R Z6784 u94 94),Z1407,Z1407⟩,(R u109 (R u107 Z2419 107) 109),Z3463⟩,⟨⟨Z398,(R Z5026 u124 124),Z398,Z398⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z7457 u94 94),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,Z2648,Z3764⟩,⟨⟨Z970,(R Z5377 u112 112),Z970,Z970⟩,⟨Z1888,(R Z7782 u94 94),Z1888,Z1888⟩,(R u87 Z2833 87),Z4096⟩,⟨⟨(R u87 Z1186 87),(R Z5727 u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,Z2175,(R Z3073 u64 64),(R (R Z4736 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4880 u8 8) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1466,(R Z6850 u94 94),Z1466,Z1466⟩,(R u113 Z2511 113),Z3521⟩,⟨⟨(R u107 Z556 107),Z5207,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1743,(R Z7556 u64 64),Z1743,Z1743⟩,(R u49 Z2682 49),Z3818⟩,⟨⟨Z1017,(R (R Z5461 u22 22) u124 124),Z1017,Z1017⟩,⟨(R u70 Z1973 70),(R Z7839 u64 64),(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2869,(R Z4340 u22 22)⟩,⟨⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R Z5774 u112 112),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,(R u43 Z2225 43),(R u109 Z3151 109),(R Z4775 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4804 u8 8) u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1292,Z5849,Z1292,Z1292⟩,(R u43 Z2249 43),Z3263⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4932 u112 112),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1578,(R (R Z7247 u64 64) u74 74),Z1578,Z1578⟩,(R u113 Z2552 113),Z3619⟩,⟨⟨(R Z776 u77 77),Z5268,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1837,(R Z7695 u28 28),Z1837,Z1837⟩,Z2763,Z3876⟩,⟨⟨Z1040,(R Z5505 u22 22),Z1040,Z1040⟩,Z2047,Z2916,Z4564⟩⟩,⟨⟨⟨Z88,(R Z4848 u8 8),Z88,Z88⟩,⟨Z1360,(R Z6588 u94 94),Z1360,Z1360⟩,(R u109 Z2325 109),Z3357⟩,⟨⟨(R u80 Z384 80),(R Z4997 u112 112),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1610,Z7429,Z1610,Z1610⟩,(R u113 Z2604 113),Z3719⟩,⟨⟨Z922,Z5309,Z922,Z922⟩,⟨Z1873,(R Z7761 u28 28),Z1873,Z1873⟩,(R Z2811 u23 23),(R Z4012 u8 8)⟩,⟨⟨Z1134,Z5697,Z1134,Z1134⟩,Z2085,(R u43 Z3002 43),(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4867 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1411,Z6794,Z1411,Z1411⟩,(R Z2457 u16 16),Z3489⟩,⟨⟨(R u26 Z469 26),(R Z5039 u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u80 Z1661 80),(R Z7488 u64 64),(R u80 Z1661 80),(R u80 Z1661 80)⟩,Z2654,Z3773⟩,⟨⟨Z989,(R Z5400 u124 124),Z989,Z989⟩,⟨(R u45 Z1898 45),(R (R Z7786 u64 64) u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2843,Z4208⟩,⟨⟨(R u87 Z1190 87),Z5739,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R Z2202 u110 110),(R (R Z3078 u28 28) u64 64),(R Z4742 u8 8)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4885 u8 8),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1477,Z6870,Z1477,Z1477⟩,(R u113 Z2516 113),Z3546⟩,⟨⟨Z567,(R Z5216 u22 22),Z567,Z567⟩,⟨Z1756,(R (R Z7604 u64 64) u94 94),Z1756,Z1756⟩,(R u113 Z2708 113),Z3829⟩,⟨⟨Z1022,(R Z5467 u22 22),Z1022,Z1022⟩,⟨(R u70 Z1985 70),(R Z7851 u64 64),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2873,(R Z4367 u22 22)⟩,⟨⟨(R u87 Z1229 87),Z5785,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u107 Z2230 107),(R (R u62 Z3181 62) u64 64),(R Z4780 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4808 u8 8) u22 22) u112 112),Z35,Z35⟩,⟨(R Z1305 u90 90),(R Z5861 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u107 Z2272 107),(R (R Z3315 u112 112) u124 124)⟩,⟨⟨Z335,(R Z4937 u22 22),Z335,Z335⟩,⟨Z1585,(R (R Z7261 u74 74) u94 94),Z1585,Z1585⟩,(R u113 Z2556 113),Z3639⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z5282 u124 124),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1850,Z7708,Z1850,Z1850⟩,(R Z2781 u126 126),Z3881⟩,⟨⟨(R u87 Z1070 87),(R Z5658 u112 112),(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2051,(R u113 Z2934 113),(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4852 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1385 u28 28),(R (R Z6598 u64 64) u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u62 (R u45 Z2332 45) 62),Z3432⟩,⟨⟨(R u80 (R u70 Z390 70) 80),(R Z5007 u112 112),(R u80 (R u70 Z390 70) 80),(R u80 (R u70 Z390 70) 80)⟩,⟨Z1614,Z7442,Z1614,Z1614⟩,(R u113 Z2617 113),Z3739⟩,⟨⟨(R Z933 u90 90),(R Z5317 u22 22),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1879,(R (R Z7767 u28 28) u64 64),Z1879,Z1879⟩,Z2818,(R (R Z4032 u8 8) u112 112)⟩,⟨⟨(R u87 Z1175 87),(R Z5702 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R Z2101 u112 112),(R u43 Z3011 43),(R (R Z4700 u112 112) u124 124)⟩⟩,⟨⟨⟨Z187,(R (R Z4871 u8 8) u112 112),Z187,Z187⟩,⟨Z1447,(R Z6805 u64 64),Z1447,Z1447⟩,(R u49 Z2490 49),Z3498⟩,⟨⟨(R u43 Z519 43),(R (R Z5048 u112 112) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1673 u94 94),(R Z7511 u64 64),(R Z1673 u94 94),(R Z1673 u94 94)⟩,Z2667,Z3795⟩,⟨⟨Z995,(R Z5416 u124 124),Z995,Z995⟩,⟨Z1939,(R (R Z7790 u64 64) u94 94),Z1939,Z1939⟩,Z2850,Z4228⟩,⟨⟨(R u87 Z1195 87),Z5749,(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u43 Z2213 43),(R u62 (R u45 Z3113 45) 62),(R Z4747 u8 8)⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4890 u8 8),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z7086 u94 94),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,(R u113 Z2521 113),Z3574⟩,⟨⟨Z599,Z5247,Z599,Z599⟩,⟨Z1774,(R Z7648 u28 28),Z1774,Z1774⟩,(R u113 Z2718 113),Z3858⟩,⟨⟨Z1027,(R Z5472 u22 22),Z1027,Z1027⟩,Z2006,Z2879,Z4492⟩,⟨⟨(R u87 Z1233 87),(R (R Z5808 u112 112) u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u107 Z2237 107),Z3222,(R Z4788 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19324 ok19324)
