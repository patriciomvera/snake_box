import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s37052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980599027) (lf 1071960076548161574) (lf 57349)) (node (lf 106113677861009) (lf 927848736225869854) (lf 106113677861009) (lf 106113677861009)) (node (lf 16980123837) (lf 1080987063388209180) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 950360688390766642) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760605869319544422404) (lf 3375385) (lf 127557308317776) (lf 79791760605869319544422404)) (node (lf 97318121824393) (lf 1080987066810892384) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302181895) (lf 9371900844932887904296) (lf 5302181895) (lf 5302181895)) (node (lf 16443580645) (lf 1098966279136378888) (lf 16443580645) (lf 16443580645))) (node (node (lf 13892722831) (lf 3293521) (lf 13892722831) (lf 13892722831)) (node (lf 11879669927) (lf 1144019868133081152) (lf 11879669927) (lf 11879669927)) (node (lf 1062970472298741900) (lf 9372081013107238862932) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13429788193594314408036) (lf 103364831592462) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10268893319) (lf 89620399390744) (lf 10268893319) (lf 10268893319)) (node (lf 12685041829) (lf 9371846792941266337816) (lf 12685041829) (lf 12685041829)) (node (lf 729111) (lf 950367283447365652) (lf 729111) (lf 729111)) (node (lf 132507057856721) (lf 1071953479075741744) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1335443) (lf 139104664527069) (lf 8560118009296671146032) (lf 1335443)) (node (lf 1400995) (lf 927848736896958504) (lf 1400995) (lf 1400995)) (node (lf 140200686117023) (lf 7600833264370896437278) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089183) (lf 14966784056) (lf 2089183) (lf 2089183))) (node (node (lf 6198790635083801870468) (lf 3326245) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 900803498022076440) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877828) (lf 9371846803936382615596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6912794663) (lf 96766150443016) (lf 6912794663) (lf 6912794663))) (node (node (lf 88520417976457) (lf 3473761) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819161231) (lf 1144052853481914492) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092016033906830) (lf 950357387037261832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676909) (lf 828750302298963988) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520954912905) (lf 131954482741360) (lf 88520954912905) (lf 88520954912905)) (node (lf 1098979476094877844) (lf 774706000279355420) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 2023647) (lf 122608298491966) (lf 2023647) (lf 2023647)) (node (lf 9224480056519836713138) (lf 107764757299268) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11074084997) (lf 1148553160883421374) (lf 8781695110963702595632) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 900825489529700416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171361) (lf 8265069173412979130398) (lf 106115557171361) (lf 106115557171361)) (node (lf 876647) (lf 14161576004) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 3244337) (lf 11476787339) (lf 11476787339)) (node (lf 1925291) (lf 138548129792028) (lf 1925291) (lf 1925291)) (node (lf 8560262142083443769480) (lf 8855337980866691924032) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960348811304) (lf 765699906978791436) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3422724115) (lf 3244397) (lf 3422724115) (lf 3422724115)) (node (lf 11216124835161333661736) (lf 7600770210677578252312) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101206729) (lf 116011094343692) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735759) (lf 801730904363253796) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080595987) (lf 1008895936929988632) (lf 2080595987) (lf 2080595987)) (node (lf 4362543145) (lf 1134999473395925020) (lf 4362543145) (lf 4362543145)) (node (lf 14564368537) (lf 950363985986175012) (lf 14564368537) (lf 14564368537)) (node (lf 2007269) (lf 6494001601647080685604) (lf 2007269) (lf 2007269)))) (node (node (node (lf 10134560903) (lf 3178765) (lf 1062957276816310340) (lf 10134560903)) (node (lf 57728185999399) (lf 954873085252239432) (lf 57728185999399) (lf 57728185999399)) (node (lf 55531042054213) (lf 8855211866882985787432) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990851) (lf 16376389748) (lf 1990851) (lf 1990851))) (node (node (lf 11611021453) (lf 3522881) (lf 11611021453) (lf 11611021453)) (node (lf 103915460059301) (lf 1134999474738790440) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906463885) (lf 9372026958916594040896) (lf 15906463885) (lf 15906463885)) (node (lf 1925227) (lf 846770197829599244) (lf 1925227) (lf 1925227))) (node (node (lf 10268876947) (lf 3449251) (lf 10268876947) (lf 10268876947)) (node (lf 132503030833321) (lf 7822194189957278826520) (lf 132503030833321) (lf 132503030833321)) (node (lf 1990867) (lf 950360685974847502) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 792727003643379754) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10551960982613777367054) (lf 116559171977244) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12685041835) (lf 1144019866924613660) (lf 12685041835) (lf 12685041835)) (node (lf 104576584825608356753915930) (lf 1004407181648838694) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896681) (lf 1044938478649671716) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 548883) (lf 17114816747) (lf 846777896424374314) (lf 548883)) (node (lf 864779649745617040) (lf 1008913529518686238) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 16980123837) (lf 1144046255204073500) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 1044951123972915250) (lf 15101305045) (lf 15101305045))) (node (node (lf 92918464454791) (lf 3375389) (lf 8781713156148537688168) (lf 92918464454791)) (node (lf 101716705222821) (lf 1135030264486920288) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490512007) (lf 9298239969427482083368) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 846766899026231304) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892706439) (lf 3490133) (lf 13892706439) (lf 13892706439)) (node (lf 12819243175) (lf 954876380364570702) (lf 12819243175) (lf 12819243175)) (node (lf 43435743043599) (lf 1004379691844468744) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057873069) (lf 846773496498749454) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1253401) (lf 89620802043934) (lf 1253401) (lf 1253401)) (node (lf 12685090981) (lf 9371873814539030609944) (lf 12685090981) (lf 12685090981)) (node (lf 581655) (lf 14161182740) (lf 581655) (lf 581655)) (node (lf 1085498367919587536) (lf 103366039699506) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 872488965) (lf 1139548161054572732) (lf 936852088397889584) (lf 872488965)) (node (lf 10773096719422698307588) (lf 864785697394393132) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 17114325151) (lf 9297933719155262193694) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 127557510332520) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767399558) (lf 3309863) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1400875) (lf 1080947483117223960) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 8855392013067104190508) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 882808890184990728) (lf 15638257831) (lf 15638257831))) (node (node (lf 114909770817677) (lf 3162467) (lf 114909770817677) (lf 114909770817677)) (node (lf 855780697633505422) (lf 864774695634042904) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192783) (lf 950367282642059272) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856897103) (lf 1098966279941685268) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 101715631349897) (lf 139647641436227) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825623079) (lf 954849988058529820) (lf 3825623079) (lf 3825623079)) (node (lf 2023575) (lf 130856850292846) (lf 2023575) (lf 2023575)) (node (lf 1675407238955417700) (lf 1540256) (lf 1675407238955417700) (lf 1675407238955417700)))) (node (node (node (lf 13221601413) (lf 3227907) (lf 12617924658) (lf 13221601413)) (node (lf 15503532199) (lf 954868685058244672) (lf 15503532199) (lf 15503532199)) (node (lf 869299194305118384) (lf 9298113863140357341214) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942147) (lf 1099005866588143720) (lf 942147) (lf 942147))) (node (node (lf 24740957888523) (lf 3227955) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416811) (lf 864777999537930270) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302214667) (lf 8265069192104676802624) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404841) (lf 103364831576076) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013707411) (lf 3244399) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333661736) (lf 9297870665461944008728) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101206673) (lf 1071979316256817164) (lf 15101206673) (lf 15101206673)) (node (lf 17114718443) (lf 1062939682751217700) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302683) (lf 1135014318682636312) (lf 1302683) (lf 1302683)) (node (lf 12953526441) (lf 927836086473162780) (lf 12953526441) (lf 12953526441)) (node (lf 1777865) (lf 1062965521542905892) (lf 1777865) (lf 1777865)) (node (lf 16443547861) (lf 6789167521225479897124) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208351879) (lf 3326221) (lf 1071971073140834384) (lf 11208351879)) (node (lf 57727649128485) (lf 1008919579315667022) (lf 57727649128485) (lf 57727649128485)) (node (lf 11953940565910645915652) (lf 7600923341861002149928) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 720654014831771656) (lf 1876069) (lf 1876069))) (node (node (lf 43432789794823) (lf 3227973) (lf 43432789794823) (lf 43432789794823)) (node (lf 130303739125901) (lf 927836090902626348) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906611409) (lf 8855392028460266979400) (lf 15906611409) (lf 15906611409)) (node (lf 7449960491) (lf 8707691942095406694412) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108257235077) (lf 3391869) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751733905) (lf 9371720692151699734552) (lf 106114751733905) (lf 106114751733905)) (node (lf 102762974726248130400632900) (lf 950363984509779982) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 882798996190953514) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 105014166282383) (lf 123158389325852) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819194011) (lf 1080973869248479260) (lf 12819194011) (lf 12819194011)) (node (lf 1810587) (lf 14966636582) (lf 1810587) (lf 1810587)) (node (lf 135256306680024) (lf 114360215797796) (lf 135256306680024) (lf 135256306680024))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1044938479052324906) (lf 1204357)) (node (lf 8265006124671624741008) (lf 1134996726899245086) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8523358271) (lf 7600815249972386922526) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 116011094704184) (lf 16980353237) (lf 16980353237))) (node (node (lf 92918464454789) (lf 3408159) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160357) (lf 1144046257687216240) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486430125394151096454) (lf 8265006130714777223212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 6494001586253917896712) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015053) (lf 3473751) (lf 97316511015053) (lf 97316511015053)) (node (lf 16040583345) (lf 1080980468466057300) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465358) (lf 116009215262728) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 1062952875682791438) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10330573011789929414664) (lf 105562780491840) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16443187365) (lf 9371900836136794882072) (lf 16443187365) (lf 16443187365)) (node (lf 1827033) (lf 122606956314666) (lf 1827033) (lf 1827033)) (node (lf 1085498367650955440) (lf 1098976176351641650) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1409392645) (lf 2089087) (lf 1098981674983522352) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 954857689941966892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047669808) (lf 7822284265248361283614) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764496) (lf 134154580099188) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 2885787659) (lf 3244331) (lf 2885787659) (lf 2885787659)) (node (lf 10994736873683535806474) (lf 92368640737308) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107668906181) (lf 9298167914032467279916) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 12617580552) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559497) (lf 3342691) (lf 114910844559497) (lf 114910844559497)) (node (lf 1071961176731336846) (lf 1008889885857382424) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14027448521) (lf 14161084424) (lf 14027448521) (lf 14027448521)) (node (lf 13503584177088541573222) (lf 846773496901402644) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7969714099905612644488) (lf 878288798956634136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7986470969) (lf 1144001175226662940) (lf 7986470969) (lf 7986470969)) (node (lf 5973385289) (lf 1004393987374891044) (lf 5973385289) (lf 5973385289)) (node (lf 16980549875) (lf 13154648132) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 1044938479991849016) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 1080969471201902627) (lf 26940786663461) (lf 26940786663461)) (node (lf 869298094524989600) (lf 9371954882630858309662) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1876163) (lf 1099008066416705644) (lf 1876163) (lf 1876163))) (node (node (lf 1206988891270258698) (lf 3359031) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 26941055082509) (lf 1080950781652107294) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772278987) (lf 8265096213702441074752) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388489) (lf 1098966279404814348) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 15944596496403) (lf 3408241) (lf 15944596496403) (lf 15944596496403)) (node (lf 16174686381) (lf 7379454317788934766616) (lf 16174686381) (lf 16174686381)) (node (lf 132505178546321) (lf 122606285078542) (lf 132505178546321) (lf 132505178546321)) (node (lf 16040911055) (lf 792724804620124198) (lf 16040911055) (lf 16040911055))) (node (node (lf 10478164980977407000588) (lf 107213658325020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1515689) (lf 1135001672419213340) (lf 1515689) (lf 1515689)) (node (lf 1007709) (lf 14161313828) (lf 1007709) (lf 1007709)) (node (lf 8523800679) (lf 8560081973902582349860) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 7305658333200028598407) (lf 3293455) (lf 15570796648) (lf 7305658333200028598407)) (node (lf 31339370061833) (lf 1008922875703066708) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111478853765) (lf 9298023796645367906344) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 747685508200841224) (lf 7047258149) (lf 7047258149))) (node (node (lf 1216014782356905990) (lf 3162439) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 130304812884133) (lf 1135001673762045996) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832672909) (lf 8265096221399022469198) (lf 14832672909) (lf 14832672909)) (node (lf 15906726059) (lf 1062952875548573708) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 14966439950) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510795824) (lf 11409817642) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 8191210140627843072142) (lf 138551552344092) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 855787295240175770) (lf 1008919572671741980) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056403) (lf 14161362986) (lf 2056403) (lf 2056403)) (node (lf 135255501242552) (lf 846773498109362214) (lf 135255501242552) (lf 135255501242552))))) (node (node (node (node (lf 1335431) (lf 1711436586065756252) (lf 846774598292095024) (lf 1335431)) (node (lf 352291) (lf 774711505823563816) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 9297915704756752678942) (lf 12953575583) (lf 12953575583)) (node (lf 1040479) (lf 1062965522885083192) (lf 1040479) (lf 1040479))) (node (node (lf 92919001391241) (lf 3178789) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289417) (lf 711652313672171544) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120437257) (lf 7822320301741961707564) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 846770197561163784) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059465) (lf 3318163) (lf 114908697059465) (lf 114908697059465)) (node (lf 16040419495) (lf 1135030261064368224) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297862) (lf 950350789967396872) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091565) (lf 747685509006147604) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520954929301) (lf 116561319952468) (lf 88520954929301) (lf 88520954929301)) (node (lf 16443023509) (lf 9298239960631389061144) (lf 16443023509) (lf 16443023509)) (node (lf 1728711) (lf 122607895838776) (lf 1728711) (lf 1728711)) (node (lf 111830139851395719213236274) (lf 1062950677867495480) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 4630683653) (lf 14093884494345342271550) (lf 8707800048277673082928) (lf 4630683653)) (node (lf 15369314469) (lf 1135001675037114412) (lf 15369314469) (lf 15369314469)) (node (lf 175926222979120) (lf 9371810767442782191646) (lf 175926222979120) (lf 175926222979120)) (node (lf 1013431976446263456) (lf 1827004) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10403029131) (lf 3375405) (lf 10403029131) (lf 10403029131)) (node (lf 15772000427) (lf 113259361976348) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 9372080991117006307372) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960349040712) (lf 720657313635139596) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7674638247921714299016) (lf 3309929) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 62125695672361) (lf 6198817661073102192664) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573321) (lf 122606285062156) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194347) (lf 130851816718356) (lf 16175194347) (lf 16175194347))) (node (node (lf 7969822190145161560200) (lf 864774695835664408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437512781245633052694) (lf 927833887449874460) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 5973286937) (lf 950360687451242532) (lf 5973286937) (lf 5973286937)) (node (lf 16980549861) (lf 1099005863165591656) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 936853188714823742) (lf 4764803079)) (node (lf 31339370061863) (lf 1135012670153392192) (lf 31339370061863) (lf 31339370061863)) (node (lf 1614019) (lf 7084324435803647606824) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 15972810835) (lf 1892547) (lf 1892547))) (node (node (lf 9731940491) (lf 3375425) (lf 9731940491) (lf 9731940491)) (node (lf 11068532859376786292772) (lf 864783497096069160) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15906513099) (lf 8855446067257749012544) (lf 15906513099) (lf 15906513099)) (node (lf 16175145129) (lf 7231862344203410636812) (lf 16175145129) (lf 16175145129))) (node (node (lf 46731190509573) (lf 3359091) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953460881) (lf 9297915701458217795608) (lf 12953460881) (lf 12953460881)) (node (lf 942163) (lf 1004393985898496014) (lf 942163) (lf 942163)) (node (lf 62129856946281) (lf 936839992696242214) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302559) (lf 109962102112284) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 954868679756480540) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 950357389050527782) (lf 679963) (lf 679963)) (node (lf 2089207) (lf 8707691955289546227748) (lf 2089207) (lf 2089207)))) (node (node (node (lf 40134926082057) (lf 3195157) (lf 16376103028) (lf 40134926082057)) (node (lf 97318121824421) (lf 1135023667417153620) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 9298086847040151207976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 828750301493657608) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956871) (lf 3359055) (lf 9731956871) (lf 9731956871)) (node (lf 8707655931444491223180) (lf 954868683783176256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990906280788394124) (lf 9298167936022699835476) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 9224444023324234301610) (lf 127552744914956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 253975) (lf 3473791) (lf 253975) (lf 253975)) (node (lf 16308920467) (lf 7822320290746845429784) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 950357387842568212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107217) (lf 882802294725836848) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 123705863954585) (lf 774708756708950046) (lf 123705863954585) (lf 123705863954585)) (node (lf 1126003272882405530) (lf 1008922871206674460) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056347) (lf 122608164405296) (lf 2056347) (lf 2056347)) (node (lf 8389615731) (lf 8560118003799113007142) (lf 8389615731) (lf 8389615731)))))) (node (node (node (node (node (lf 90117) (lf 16980599019) (lf 12617826342) (lf 90117)) (node (lf 123705863905425) (lf 954852741804097566) (lf 123705863905425) (lf 123705863905425)) (node (lf 1548461) (lf 1135030259721961500) (lf 1548461) (lf 1548461)) (node (lf 8389369941) (lf 116011094655026) (lf 8389369941) (lf 8389369941))) (node (node (lf 9740205152083657170950) (lf 3408153) (lf 8781713142954398154832) (lf 9740205152083657170950)) (node (lf 128104984289447) (lf 1080987063388209219) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217785703672605851654) (lf 8855446054063609479208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 10738532360) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480971) (lf 3342673) (lf 10671480971) (lf 10671480971)) (node (lf 12819243179) (lf 954873081829687368) (lf 12819243179) (lf 12819243179)) (node (lf 1695823) (lf 9298240000213807661152) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144620) (lf 846766899428884494) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671546515) (lf 107212585435160) (lf 10671546515) (lf 10671546515)) (node (lf 16443220147) (lf 7822347312344609701912) (lf 16443220147) (lf 16443220147)) (node (lf 974931) (lf 1044951121959649300) (lf 974931) (lf 974931)) (node (lf 132507057856689) (lf 1098975076840013872) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1597587) (lf 139104664527037) (lf 101166881374256) (lf 1597587)) (node (lf 1466531) (lf 1134999476013858856) (lf 1466531) (lf 1466531)) (node (lf 1564831) (lf 7822194193255813709854) (lf 1564831) (lf 1564831)) (node (lf 1826975) (lf 116011228954686) (lf 1826975) (lf 1826975))) (node (node (lf 7379382255801213173892) (lf 3162407) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 927825095786348568) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135164195684672269221896) (lf 7822347323339725979692) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 846777894142672904) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316510998665) (lf 3490145) (lf 97316510998665) (lf 97316510998665)) (node (lf 16040583335) (lf 711652306021744664) (lf 16040583335) (lf 16040583335)) (node (lf 1712209) (lf 950360685572194312) (lf 1712209) (lf 1712209)) (node (lf 16980484269) (lf 103364831641620) (lf 16980484269) (lf 16980484269))) (node (node (lf 101715631349909) (lf 138551552508028) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098981675118133396) (lf 864777994168942620) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1826967) (lf 116012436684880) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 114361827065936) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221568645) (lf 9408965512754617893054) (lf 127555160834096) (lf 13221568645)) (node (lf 1368103) (lf 927847081589604387) (lf 1368103) (lf 1368103)) (node (lf 106115557105825) (lf 9371873817837565493278) (lf 106115557105825) (lf 106115557105825)) (node (lf 942183) (lf 13959323728) (lf 942183) (lf 942183))) (node (node (lf 13624270987) (lf 3309873) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 139647641436188) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 9298059838636526469184) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960214593576) (lf 792721504743063564) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 82814444134824463330082835) (lf 3309933) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1369155862660481064) (lf 7822131139562495524888) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 16174948553) (lf 122608164110348) (lf 16174948553) (lf 16174948553)) (node (lf 17114734831) (lf 828752502127525924) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080595979) (lf 1008913529116033048) (lf 2080595979) (lf 2080595979)) (node (lf 4362543129) (lf 1144006672784883740) (lf 4362543129) (lf 4362543129)) (node (lf 15101272265) (lf 950367284521107492) (lf 15101272265) (lf 15101272265)) (node (lf 2007253) (lf 6789149506826970382372) (lf 2007253) (lf 2007253)))) (node (node (node (lf 11208302727) (lf 3195149) (lf 13154877508) (lf 11208302727)) (node (lf 57727112241161) (lf 1135017070347386952) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953868501719538221060) (lf 9297933724652820332584) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1990819) (lf 720652915320127496) (lf 1990819) (lf 1990819))) (node (node (lf 11610988677) (lf 3547567) (lf 11610988677) (lf 11610988677)) (node (lf 95119232770189) (lf 1144006673993547816) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832771269) (lf 9372081002112122585152) (lf 14832771269) (lf 14832771269)) (node (lf 7449976939) (lf 846773496364531724) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766673) (lf 8264916047727113371672) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 1004403881503293454) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 801734202898137130) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521357615255) (lf 116553870237724) (lf 88521357615255) (lf 88521357615255)) (node (lf 12684976283) (lf 927851479636181020) (lf 12684976283) (lf 12684976283)) (node (lf 1810643) (lf 1062965521677123622) (lf 1810643) (lf 1810643)) (node (lf 16577798329) (lf 1062952877159186468) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 8707691958588081111082) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 1080950779503992862) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16980091053) (lf 1144052852273938460) (lf 16980091053) (lf 16980091053)) (node (lf 1843421) (lf 1071972721737187378) (lf 1843421) (lf 1843421))) (node (node (lf 110510650499207) (lf 3391773) (lf 130857453863016) (lf 110510650499207)) (node (lf 97318121808009) (lf 1144037461594194016) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503843527) (lf 7379562415175108132908) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 7231862342004387381256) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892837519) (lf 3359063) (lf 13892837519) (lf 13892837519)) (node (lf 11879637135) (lf 1135020365459718222) (lf 11879637135) (lf 11879637135)) (node (lf 61028197523471) (lf 950337595827666952) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484331) (lf 96766553096206) (lf 16980484331) (lf 16980484331))) (node (node (lf 31337759285257) (lf 107212988088350) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685090965) (lf 8265096191712208519192) (lf 12685090965) (lf 12685090965)) (node (lf 974871) (lf 116009483894820) (lf 974871) (lf 974871)) (node (lf 1085498367919587504) (lf 855781796473192498) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1409359877) (lf 1139548160517701820) (lf 1044938479454978096) (lf 1409359877)) (node (lf 10773348923201055662114) (lf 864785690951942188) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1581121) (lf 9371720695450234617886) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 129756533588076) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454317793767399556) (lf 3326247) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1342096881098178570) (lf 1134990678645768216) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 128106595147913) (lf 9298113870836938735660) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 936852085713534984) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559501) (lf 3195235) (lf 114910844559501) (lf 114910844559501)) (node (lf 1071961176731369638) (lf 900803493189877784) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62128917192777) (lf 1044951121154342920) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 10738630676) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119307817394313) (lf 139651064135806) (lf 119307817394313) (lf 119307817394313)) (node (lf 7986421811) (lf 1008893184392282140) (lf 7986421811) (lf 7986421811)) (node (lf 9076798002143725928598) (lf 134155385176180) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1675403390463279188) (lf 882809991307231294) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 7674701316454277955634) (lf 11074183301)) (node (lf 15503515783) (lf 954870336271843392) (lf 15503515783) (lf 15503515783)) (node (lf 869299194305118368) (lf 9371900839435329765406) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 106994141370981130044981282) (lf 15570985064) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887652997285959254020) (lf 3277107) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 24741897609229) (lf 927828394321231902) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 8855365002464456196160) (lf 1695947) (lf 1695947)) (node (lf 15638257865) (lf 855771899526365196) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 11879686313) (lf 9371657641756916432920) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 1099000914021089292) (lf 16174948497) (lf 16174948497)) (node (lf 16040943823) (lf 1071946882005975076) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269907) (lf 1144003925751349272) (lf 1269907) (lf 1269907)) (node (lf 12953526425) (lf 954857684640038940) (lf 12953526425) (lf 12953526425)) (node (lf 14564270233) (lf 1071972720797663268) (lf 14564270233) (lf 14564270233)) (node (lf 2023543) (lf 846770199440212004) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355835527) (lf 3162383) (lf 13960183888) (lf 13355835527)) (node (lf 31338833158153) (lf 1080977173353726030) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295834821) (lf 7822284270745919422504) (lf 14295834821) (lf 14295834821)) (node (lf 7315726437) (lf 846754804398145544) (lf 7315726437) (lf 7315726437))) (node (node (lf 1215988393071165446) (lf 3260741) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 97318390243469) (lf 954857688666898476) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832771213) (lf 9298113886230101524552) (lf 14832771213) (lf 14832771213)) (node (lf 16040960235) (lf 882808890453426188) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295441557) (lf 3416479) (lf 14295441557) (lf 14295441557)) (node (lf 132503030800529) (lf 7379562404179991855128) (lf 132503030800529) (lf 132503030800529)) (node (lf 102762089264516544363790356) (lf 1004407180038225934) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 1044928582776586282) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8191075032088930599054) (lf 131952334995484) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16845889707) (lf 1135017065582231580) (lf 16845889707) (lf 16845889707)) (node (lf 2056415) (lf 1004399485335765034) (lf 2056415) (lf 2056415)) (node (lf 135256306679992) (lf 127554355527716) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1335429) (lf 68727732084845) (lf 1062952877561839658) (lf 1335429)) (node (lf 1008911880453030032) (lf 1135014319085289502) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 69823350956063) (lf 7822176178857304195102) (lf 69823350956063) (lf 69823350956063)) (node (lf 2072797) (lf 950363987328352312) (lf 2072797) (lf 2072797))) (node (node (lf 110510650499205) (lf 3440927) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447385737) (lf 1144046259834699888) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 8855301941074556616748) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 6789149491433807593480) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697059469) (lf 3490135) (lf 114908697059469) (lf 114908697059469)) (node (lf 16040468623) (lf 1135023663994601556) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929432590) (lf 122606285029384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177957) (lf 12617629710) (lf 16175177957) (lf 16175177957))) (node (node (lf 10330573028832560988180) (lf 107215269789760) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12684927125) (lf 8855446045267516456984) (lf 12684927125) (lf 12684927125)) (node (lf 1777863) (lf 122607358967856) (lf 1777863) (lf 1777863)) (node (lf 1085497268139327664) (lf 103366442352696) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 2483134469) (lf 14093884496544902529118) (lf 12617908272) (lf 2483134469)) (node (lf 11611218085) (lf 954870334929666092) (lf 11611218085) (lf 11611218085)) (node (lf 175926223028280) (lf 8265006123018195828766) (lf 175926223028280) (lf 175926223028280)) (node (lf 8302034753247350751392) (lf 1540179) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 2885804043) (lf 3260715) (lf 2885804043) (lf 2885804043)) (node (lf 1342130965958639626) (lf 94567664025628) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 128106595131529) (lf 9371954890327439704108) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 114358336749576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114910844690577) (lf 3178857) (lf 114910844690577) (lf 114910844690577)) (node (lf 1071961176328683662) (lf 1080947480969052184) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 15101206735) (lf 14966390792) (lf 15101206735) (lf 15101206735)) (node (lf 13503521126143666995278) (lf 12617678868) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7969822190145161576596) (lf 878296495538143256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228276263) (lf 774711497837576220) (lf 4228276263) (lf 4228276263)) (node (lf 5973385241) (lf 1004396186398179364) (lf 5973385241) (lf 5973385241)) (node (lf 16443662549) (lf 13959954512) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1105927) (lf 3514795) (lf 12617973816) (lf 1105927)) (node (lf 31338833174565) (lf 1080969474624847936) (lf 31338833174565) (lf 31338833174565)) (node (lf 1597507) (lf 9298239963929923944478) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 15839420524) (lf 1876131) (lf 1876131))) (node (node (lf 9887652997285959254020) (lf 3424567) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416805) (lf 1134993977180651550) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893197963) (lf 8855392024062220468288) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 10738565132) (lf 15638241481) (lf 15638241481))) (node (node (lf 46730922074131) (lf 3457393) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953460905) (lf 7822176175558769311768) (lf 12953460905) (lf 12953460905)) (node (lf 132506252353681) (lf 950349690858405902) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718415) (lf 801732003874881574) (lf 17114718415) (lf 17114718415))) (node (node (lf 1279072873654468628) (lf 94568939094044) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1515673) (lf 1144008871808172060) (lf 1515673) (lf 1515673)) (node (lf 761883) (lf 14966620196) (lf 761883) (lf 761883)) (node (lf 1040503) (lf 96768029491236) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1122313) (lf 3326223) (lf 1071986466303623276) (lf 1122313)) (node (lf 57728186064937) (lf 1008922877850550356) (lf 57728186064937) (lf 57728186064937)) (node (lf 15369674949) (lf 9371810772940340330536) (lf 15369674949) (lf 15369674949)) (node (lf 7852630117) (lf 765699906710355976) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365067) (lf 3375433) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739076749) (lf 1144008873016803372) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906414733) (lf 9298113889528636407886) (lf 15906414733) (lf 15906414733)) (node (lf 16846282987) (lf 1071960074803331084) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 3383707) (lf 2080579607) (lf 2080579607)) (node (lf 1378164161560985618) (lf 8855301930079440338968) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9003002018649834406084) (lf 122606285127700) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488242360368) (lf 801737501433020464) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 8191210140077751713934) (lf 139648916504604) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004373065187498) (lf 1080977167783411740) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728667) (lf 14966669354) (lf 1728667) (lf 1728667)) (node (lf 134155989614776) (lf 8560081975002093977638) (lf 134155989614776) (lf 134155989614776))))) (node (node (node (node (lf 1597575) (lf 1711436586065690716) (lf 7674647272159237783600) (lf 1597575)) (node (lf 417827) (lf 878296496611885096) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 9371702681051725103134) (lf 17114341567) (lf 17114341567)) (node (lf 778271) (lf 1071972722139840568) (lf 778271) (lf 778271))) (node (node (lf 110511187435657) (lf 3195173) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160329) (lf 756688309945958424) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166948361) (lf 8265042159511796252716) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 6789194527430081380360) (lf 7449927751) (lf 7449927751))) (node (node (lf 97317584773263) (lf 3375457) (lf 97317584773263) (lf 97317584773263)) (node (lf 12819193999) (lf 1144037460319125600) (lf 12819193999) (lf 12819193999)) (node (lf 8191291231262545068174) (lf 1004393985495842824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177901) (lf 765699907515662356) (lf 16175177901) (lf 16175177901))) (node (node (lf 84122774184073) (lf 123156242235488) (lf 84122774184073) (lf 84122774184073)) (node (lf 846777896962130068) (lf 9372026936926361485336) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 2023635) (lf 14161510560) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 1098979474886524984) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 4630814725) (lf 1148555360443678942) (lf 8781587024572645507120) (lf 4630814725)) (node (lf 11611185285) (lf 1135014320024813612) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421857) (lf 7822320294045380313118) (lf 106115691421857) (lf 106115691421857)) (node (lf 843877) (lf 936853182473699390) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3391789) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 116557896908828) (lf 11611234443) (lf 11611234443)) (node (lf 7969930299079227113608) (lf 7600959383852160712768) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960349040680) (lf 846758103201513484) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7674638256168252850316) (lf 3342697) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 62126769446957) (lf 6346391613663047041048) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858284177) (lf 1004392886252634124) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735783) (lf 747687708834709540) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269787) (lf 878307490654584856) (lf 1269787) (lf 1269787)) (node (lf 11437512784544570589206) (lf 954855485616750620) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 15101272277) (lf 1004403882979688484) (lf 15101272277) (lf 15101272277)) (node (lf 16980549845) (lf 15570567272) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2617368583) (lf 3227913) (lf 12752224318) (lf 2617368583)) (node (lf 26940786663433) (lf 1135014321366990912) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 7379472340983537303592) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 15973638254) (lf 1892515) (lf 1892515))) (node (node (lf 11610988683) (lf 3408193) (lf 11610988683) (lf 11610988683)) (node (lf 97318390292645) (lf 954855489643642920) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415693) (lf 9298167925027583557696) (lf 14027415693) (lf 14027415693)) (node (lf 132506789159081) (lf 846767998806310924) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10182728842672787832836) (lf 3277173) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16174817457) (lf 9371702677753190219800) (lf 16174817457) (lf 16174817457)) (node (lf 679955) (lf 1004396184921784334) (lf 679955) (lf 679955)) (node (lf 62129856946257) (lf 1044926383753330726) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960965571011592206) (lf 109964249595932) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12416524441) (lf 1008911876090232860) (lf 12416524441) (lf 12416524441)) (node (lf 1007691) (lf 950360687585460262) (lf 1007691) (lf 1007691)) (node (lf 2023655) (lf 101166076067876) (lf 2023655) (lf 2023655)))) (node (node (node (lf 9740061028098481635332) (lf 3227925) (lf 130854635290686) (lf 9740061028098481635332)) (node (lf 101716168335525) (lf 1144030864524427348) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 8265096200508301541416) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 103364831543304) (lf 7852564517) (lf 7852564517))) (node (node (lf 113809185431687) (lf 3457359) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707709976289488486540) (lf 1008911879311720512) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963874826322060) (lf 9371954912317672259668) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1941613) (lf 738678309348737038) (lf 1941613) (lf 1941613))) (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 12685090995) (lf 8265042148516679974936) (lf 12685090995) (lf 12685090995)) (node (lf 9003002017000365523092) (lf 950360686377500692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 936845490254381104) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 106113677910161) (lf 878296495940796446) (lf 106113677910161) (lf 106113677910161)) (node (lf 1126004372394033306) (lf 1080980466318344220) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 9224371956932425629850) (lf 1071979318672736304) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389615723) (lf 882808892198256678) (lf 8389615723) (lf 8389615723)))))) (node (node (node (node (node (lf 90119) (lf 2072827) (lf 114360350015526) (lf 90119)) (node (lf 123708011454617) (lf 954870333990141982) (lf 123708011454617) (lf 123708011454617)) (node (lf 2072765) (lf 1144037459110920220) (lf 2072765) (lf 2072765)) (node (lf 6241820701) (lf 950363986925699122) (lf 6241820701) (lf 6241820701))) (node (node (lf 9740205152083657170948) (lf 3424537) (lf 129756331606096) (lf 9740205152083657170948)) (node (lf 128105521160359) (lf 1080987068958376032) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893181639) (lf 9298167911833444024360) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 6125057697579801018376) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892706443) (lf 3391829) (lf 13892706443) (lf 13892706443)) (node (lf 11879669903) (lf 1135017066924834888) (lf 11879669903) (lf 11879669903)) (node (lf 61028331806791) (lf 9372026976508780085344) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091627) (lf 846767998940528654) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671546503) (lf 10939924508) (lf 10671546503) (lf 10671546503)) (node (lf 12013838485) (lf 8265069170114444247064) (lf 12013838485) (lf 12013838485)) (node (lf 778263) (lf 1071972719723921428) (lf 778263) (lf 778263)) (node (lf 132507057660081) (lf 11812470832) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 7158066364012550996100) (lf 1139548161054703836) (lf 855787295105073200) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1144021519011135528) (lf 1351717) (lf 1351717)) (node (lf 2089151) (lf 8264916051025648255006) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 122608298721342) (lf 1843297) (lf 1843297))) (node (node (lf 7379454313395251101828) (lf 3211559) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123400) (lf 954846693550620696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 8265069181109560524844) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 8560117987306438590472) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697043081) (lf 3514795) (lf 114908697043081) (lf 114908697043081)) (node (lf 16040386703) (lf 756688302966538264) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 1004403881100640264) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167084) (lf 855771900063236116) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 119307817394325) (lf 139647641436195) (lf 119307817394325) (lf 119307817394325)) (node (lf 1098981675520786580) (lf 900806791724777500) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 2023623) (lf 122609506451536) (lf 2023623) (lf 2023623)) (node (lf 68727329415253) (lf 127555966599272) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 10000375941) (lf 3162371) (lf 8781713125362212110384) (lf 10000375941)) (node (lf 10847144904496058220550) (lf 927847081589628992) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115288670369) (lf 8265096195010743402526) (lf 106115288670369) (lf 106115288670369)) (node (lf 843843) (lf 14966980688) (lf 843843) (lf 843843))) (node (node (lf 7453250302387237781643) (lf 3326257) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 756691608480841758) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 9371846814931498893376) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 801728703997820940) (lf 16175145191) (lf 16175145191))) (node (node (lf 10134659219) (lf 3342701) (lf 10134659219) (lf 10134659219)) (node (lf 1369155863667154988) (lf 8264852997332330070040) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14027399313) (lf 1004410478438940684) (lf 14027399313) (lf 14027399313)) (node (lf 16175194319) (lf 103365100175396) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671579283) (lf 1080971123154092056) (lf 10671579283) (lf 10671579283)) (node (lf 3825541145) (lf 864785690750451740) (lf 3825541145) (lf 3825541145)) (node (lf 1843417) (lf 950373881590972452) (lf 1843417) (lf 1843417)) (node (lf 16980549861) (lf 846768000416923684) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13355786375) (lf 3244301) (lf 1044949475376562256) (lf 13355786375)) (node (lf 31339370061861) (lf 1144024269602144328) (lf 31339370061861) (lf 31339370061861)) (node (lf 11953940559313576148996) (lf 9371720700947792756776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1597603) (lf 846753704886501384) (lf 1597603) (lf 1597603))) (node (node (lf 774698310208405636) (lf 3178821) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125925) (lf 864785696119324716) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906513093) (lf 9371873840927309676616) (lf 15906513093) (lf 15906513093)) (node (lf 7315742795) (lf 96766418878476) (lf 7315742795) (lf 7315742795))) (node (node (lf 14295408787) (lf 3219847) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607917) (lf 8855211858086892765208) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 116011094360078) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 828755800662409258) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88521357615247) (lf 116561319460892) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845873323) (lf 954873077803057180) (lf 16845873323) (lf 16845873323)) (node (lf 1810635) (lf 1098994318696153126) (lf 1810635) (lf 1810635)) (node (lf 16443580601) (lf 1071960076413943844) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 1106053) (lf 2056435) (lf 882808892466692138) (lf 1106053)) (node (lf 1008911880453079192) (lf 1080953531370700830) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1564735) (lf 6346436652957855711262) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1098994319501459506) (lf 16980386013) (lf 16980386013))) (node (node (lf 92919001325703) (lf 3440925) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289445) (lf 1144037463741677664) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893165191) (lf 7600923344060025405484) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 8560027915313891016712) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724190736521) (lf 3408215) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040468647) (lf 1144027564714475598) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465414) (lf 1004380791356112904) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 882808890587643918) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 48932092846089) (lf 105562780467235) (lf 48932092846089) (lf 48932092846089)) (node (lf 16443220153) (lf 8855392002071987912728) (lf 16443220153) (lf 16443220153)) (node (lf 103367511432038938879508502) (lf 122606553661476) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8892402629997261095088) (lf 936846589766008882) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 2483101701) (lf 9335178535360133824700) (lf 1062952877964492848) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 878307491996762156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356228145) (lf 7379562407478526738462) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 129757338894444) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1138699) (lf 3162411) (lf 1138699) (lf 1138699)) (node (lf 1342130966025822242) (lf 1143997877900525592) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 128107132035269) (lf 9371900847131911159852) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1044938476770623496) (lf 16040911015) (lf 16040911015))) (node (node (lf 97317584773257) (lf 3228003) (lf 97317584773257) (lf 97317584773257)) (node (lf 1071953479747289230) (lf 927825091356753944) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1513262256791076936) (lf 1062965519663857672) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 69826438324303) (lf 846766899831537684) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 119309428007049) (lf 107212584484888) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228325415) (lf 1080950779503951900) (lf 4228325415) (lf 4228325415)) (node (lf 1777753) (lf 1826976) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798484) (lf 1098982773421408318) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 127555295051826) (lf 13221666949)) (node (lf 1035920284480454790) (lf 1008911880586788928) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 869299194305052832) (lf 8855446048566051340318) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892581) (lf 15571083368) (lf 1892581) (lf 1892581))) (node (node (lf 1206980094170578948) (lf 3309875) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59926403964965) (lf 954849992085504030) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925323) (lf 9298086860234290741312) (lf 1925323) (lf 1925323)) (node (lf 15638257833) (lf 882793497290637324) (lf 15638257833) (lf 15638257833))) (node (node (lf 7748434236364146507923) (lf 3342703) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 6346436649659320827928) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353737) (lf 14966423564) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 11007164452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269899) (lf 1144021517937393688) (lf 1269899) (lf 1269899)) (node (lf 1581241) (lf 1008900880973791260) (lf 1581241) (lf 1581241)) (node (lf 1777817) (lf 1071979317867429924) (lf 1777817) (lf 1777817)) (node (lf 8523800691) (lf 6789194542823244169252) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 11208417415) (lf 3211535) (lf 1062977068025610344) (lf 11208417415)) (node (lf 57728185999397) (lf 1135020368882270286) (lf 57728185999397) (lf 57728185999397)) (node (lf 15369576645) (lf 8265006128515753967656) (lf 15369576645) (lf 15369576645)) (node (lf 7852597349) (lf 720657313366704136) (lf 7852597349) (lf 7852597349))) (node (node (lf 1216014781350232070) (lf 3293509) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 130304007577765) (lf 1008900884195442732) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906513037) (lf 9371900862525073948744) (lf 15906513037) (lf 15906513037)) (node (lf 16846266603) (lf 936852085981970444) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295408773) (lf 3441021) (lf 14295408773) (lf 14295408773)) (node (lf 132504104607889) (lf 7600923333064909127704) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762974726248130400632852) (lf 1044957718626762766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 1062942981286101034) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 8191210140627843104918) (lf 131954482479132) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12013887643) (lf 1144024264971190300) (lf 12013887643) (lf 12013887643)) (node (lf 1826971) (lf 122608164356138) (lf 1826971) (lf 1826971)) (node (lf 135256306548920) (lf 846770199574429734) (lf 135256306548920) (lf 135256306548920))))) (node (node (node (node (lf 1597573) (lf 14020088513050675347548) (lf 1071960076816597034) (lf 1597573)) (node (lf 303139) (lf 1144003926154002462) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 8264898036627138740254) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 950367285863284792) (lf 794719) (lf 794719))) (node (node (lf 92919001325701) (lf 3490079) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716705222793) (lf 1144052856904466556) (lf 101716705222793) (lf 101716705222793)) (node (lf 40136939708425) (lf 9298023798844391161900) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 846767998537875464) (lf 1892455) (lf 1892455))) (node (node (lf 88520417992841) (lf 3359067) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819194023) (lf 1144030863249358932) (lf 12819194023) (lf 12819194023)) (node (lf 131405666967695) (lf 950349690455752712) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 114358739402766) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330573028832560988168) (lf 113262785069134) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16443220133) (lf 9298167903037351002136) (lf 16443220133) (lf 16443220133)) (node (lf 2023641) (lf 116010423418930) (lf 2023641) (lf 2023641)) (node (lf 1990771) (lf 936849888300892216) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630618117) (lf 14093884496544902398014) (lf 7674701315354766327856) (lf 4630618117)) (node (lf 95119098552453) (lf 1008900885470511148) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223028272) (lf 8855301933377975222302) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714764448) (lf 1728700) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 5033287691) (lf 3309867) (lf 5033287691) (lf 5033287691)) (node (lf 1417387) (lf 105562780467228) (lf 1417387) (lf 1417387)) (node (lf 128107132035209) (lf 9298239971626505338924) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841))) (node (node (lf 6493974569610265067656) (lf 3211625) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1450033) (lf 1134990677302804504) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 1004380791624548364) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735787) (lf 7674701299961603538964) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7969822186296669536392) (lf 864774695634100248) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228177943) (lf 864783491727163420) (lf 4228177943) (lf 4228177943)) (node (lf 6510288969) (lf 1004399484933111844) (lf 6510288969) (lf 6510288969)) (node (lf 2007283) (lf 1062977066146562152) (lf 2007283) (lf 2007283)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 104465953177656) (lf 1006706695)) (node (lf 22542605918217) (lf 1080969471201927232) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 9372026940224896368670) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 15839518828) (lf 1925351) (lf 1925351))) (node (node (lf 1206988891270258692) (lf 3506487) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 59926672416781) (lf 1144001176435408926) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 9298113881832055013440) (lf 15772246155) (lf 15772246155)) (node (lf 15638241449) (lf 6789140486433576091660) (lf 15638241449) (lf 15638241449))) (node (node (lf 46731190509587) (lf 3482023) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879653521) (lf 8264898033328603856920) (lf 11879653521) (lf 11879653521)) (node (lf 8855446076609906933904) (lf 1004392886386851854) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9372026984762366017742) (lf 828753601639153702) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1279072873654468620) (lf 107213926793244) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115288604825) (lf 900825483422728220) (lf 106115288604825) (lf 106115288604825)) (node (lf 680011) (lf 1004396186532397094) (lf 680011) (lf 680011)) (node (lf 974951) (lf 846777896021721124) (lf 974951) (lf 974951)))) (node (node (node (lf 22541666164743) (lf 3391763) (lf 15839232108) (lf 22541666164743)) (node (lf 57727649128457) (lf 1080980469741125716) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295801989) (lf 8265069178910537269288) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 792721504474628104) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956875) (lf 3424585) (lf 9731956875) (lf 9731956875)) (node (lf 6936768500368374268044) (lf 900825488254632000) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906611341) (lf 9371900865823608832078) (lf 15906611341) (lf 15906611341)) (node (lf 16040943819) (lf 12617613324) (lf 16040943819) (lf 16040943819))) (node (node (lf 204823) (lf 3408255) (lf 204823) (lf 204823)) (node (lf 1466515) (lf 9298023787849274884120) (lf 1466515) (lf 1466515)) (node (lf 8117540287063797563540) (lf 950349691261059092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312604388730732592) (lf 828759099197292592) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88521357598865) (lf 139651063988252) (lf 88521357598865) (lf 88521357598865)) (node (lf 1126004373065187482) (lf 1135020364117164060) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2056395) (lf 1004403883784994864) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 96768163708966) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335435) (lf 1711436585663037532) (lf 846777896827027504) (lf 1335435)) (node (lf 1351843) (lf 864783498371137576) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 7084324430306089467934) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 1098994319904112696) (lf 1843423) (lf 1843423))) (node (node (lf 110512261177481) (lf 3227941) (lf 110512261177481) (lf 110512261177481)) (node (lf 6789194545579406164104) (lf 774702708455473176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259970569) (lf 8855337969871575646252) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 846773496096096264) (lf 7449927719) (lf 7449927719))) (node (node (lf 114909770817679) (lf 3408225) (lf 114909770817679) (lf 114909770817679)) (node (lf 16040583339) (lf 1135039057157390448) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125297806) (lf 1004396184519131144) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484325) (lf 792721505279934484) (lf 16980484325) (lf 16980484325))) (node (node (lf 88520954929289) (lf 123158389719136) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098981675520901284) (lf 9372080980121890029592) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1728663) (lf 14966816928) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 12349341752) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 9463472261) (lf 1148555360443547838) (lf 114361021104176) (lf 9463472261)) (node (lf 15369347237) (lf 1144008874291871788) (lf 15369347237) (lf 15369347237)) (node (lf 106115691389105) (lf 9371846796239801221150) (lf 106115691389105) (lf 106115691389105)) (node (lf 876645) (lf 14966833214) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3178801) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 123154966773788) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 7822320312737077985344) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 738678309214519308) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7674638256168252850312) (lf 3178861) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 62126769446953) (lf 7084261376612771282968) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573265) (lf 1004396184787566604) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192058063) (lf 765702107344224292) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080612379) (lf 900827138058944536) (lf 2080612379) (lf 2080612379)) (node (lf 11437512784544167936022) (lf 1008898681950502940) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 14564368585) (lf 116011094540324) (lf 14564368585) (lf 14564368585)) (node (lf 2072821) (lf 1071986464424575084) (lf 2072821) (lf 2072821)))) (node (node (node (lf 4765048839) (lf 3293449) (lf 936856487249707076) (lf 4765048839)) (node (lf 57727649128487) (lf 1144019869408149568) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663171) (lf 7822194198753371848744) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 15973736558) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 3440961) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 1008898685172187176) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906463941) (lf 9371954901322555981888) (lf 15906463941) (lf 15906463941)) (node (lf 15638012073) (lf 91268860657676) (lf 15638012073) (lf 15638012073))) (node (node (lf 10182981044251920580612) (lf 3342709) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16174686353) (lf 7084324427007554584600) (lf 16174686353) (lf 16174686353)) (node (lf 1745107) (lf 1004399483456716814) (lf 1745107) (lf 1745107)) (node (lf 62129856946225) (lf 1098969579281874982) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10551960982613777399830) (lf 113262784528412) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819341491) (lf 1080969471201902620) (lf 12819341491) (lf 12819341491)) (node (lf 614427) (lf 1004403883113906214) (lf 614427) (lf 614427)) (node (lf 17114783987) (lf 882808892064038948) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 9740205143286557491204) (lf 3277077) (lf 8707908152260916215888) (lf 9740205143286557491204)) (node (lf 92919941079177) (lf 1144030866671910996) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302198343) (lf 8855392010868080934952) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 936836692550746120) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671497359) (lf 3490127) (lf 10671497359) (lf 10671497359)) (node (lf 8707709974640019669132) (lf 1080969473349779520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472298791052) (lf 9298239993616737894484) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 68726792478765) (lf 765699907113009166) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10268893331) (lf 3539327) (lf 10268893331) (lf 10268893331)) (node (lf 12416606373) (lf 8855337958876459368472) (lf 12416606373) (lf 12416606373)) (node (lf 729159) (lf 116011094409236) (lf 729159) (lf 729159)) (node (lf 132507192074449) (lf 1044931881311469616) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 123705863954577) (lf 878307491057238046) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581245) (lf 1135023662652096540) (lf 1581245) (lf 1581245)) (node (lf 6510321749) (lf 14161412144) (lf 6510321749) (lf 6510321749)) (node (lf 8523833451) (lf 936852087726800934) (lf 8523833451) (lf 8523833451)))))) (node (node (node (node (node (lf 155655) (lf 17114816755) (lf 846773498377797674) (lf 155655)) (node (lf 123708011454609) (lf 1008895937332641822) (lf 123708011454609) (lf 123708011454609)) (node (lf 16980091053) (lf 1135039055815114780) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 950367285460631602) (lf 8389369885) (lf 8389369885))) (node (node (lf 84122371432583) (lf 3522841) (lf 130855843250256) (lf 84122371432583)) (node (lf 128104447402121) (lf 1135030262339436640) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 9371954888128416448552) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 6493992579054663139336) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480967) (lf 3424597) (lf 10671480967) (lf 10671480967)) (node (lf 16040468651) (lf 1144024266179592264) (lf 16040468651) (lf 16040468651)) (node (lf 61028331806735) (lf 9372081019704308629600) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177963) (lf 846770197963816974) (lf 16175177963) (lf 16175177963))) (node (node (lf 711652314142883974) (lf 13087408156) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16443138213) (lf 9298086838244058185752) (lf 16443138213) (lf 16443138213)) (node (lf 974919) (lf 1098994317488193556) (lf 974919) (lf 974919)) (node (lf 132506789224625) (lf 828760198708920370) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1089541) (lf 1139548161054703804) (lf 882808892869345328) (lf 1089541)) (node (lf 55528357437477) (lf 864785690750451747) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 8855211861385427648542) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 116011631607876) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793297612932) (lf 3227943) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560118009301034107016) (lf 1008889889079164952) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 8265096202707324796972) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 101164197019656) (lf 15638257863) (lf 15638257863))) (node (node (lf 97317584773261) (lf 3539297) (lf 97317584773261) (lf 97317584773261)) (node (lf 16040583311) (lf 774702701744455704) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434569) (lf 116011094310920) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 1044923084413141012) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 139648916652158) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228325427) (lf 927828389891653660) (lf 4228325427) (lf 4228325427)) (node (lf 1630359) (lf 127558315409512) (lf 1630359) (lf 1630359)) (node (lf 68727329300565) (lf 129754989854828) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 11074117765) (lf 3195139) (lf 130853695766576) (lf 11074117765)) (node (lf 11342766215) (lf 927848738507571264) (lf 11342766215) (lf 11342766215)) (node (lf 7121298999747529801888) (lf 8855392005370522796062) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 942187) (lf 1071984268823871592) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 3162419) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 774706006990356510) (lf 26941055131661) (lf 26941055131661)) (node (lf 7181295691) (lf 7822347334334842257472) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404873) (lf 828750301762093068) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403094675) (lf 3162479) (lf 10403094675) (lf 10403094675)) (node (lf 1369155863667154984) (lf 8855148807692109463576) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 16175079633) (lf 1044957718492545036) (lf 16175079633) (lf 16175079633)) (node (lf 140203773485263) (lf 855774099891798052) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579275) (lf 1134996726496591896) (lf 10671579275) (lf 10671579275)) (node (lf 35737953443865) (lf 900814488306286620) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272217) (lf 1044951123033391140) (lf 15101272217) (lf 15101272217)) (node (lf 16980549845) (lf 8560036937906308562980) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 10134610055) (lf 3293453) (lf 1062963873886077008) (lf 10134610055)) (node (lf 26940786647049) (lf 954876383787122766) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 7379562412976084877352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 7231754255613330292744) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3195205) (lf 1171471) (lf 1171471)) (node (lf 130304812884139) (lf 900814493138354220) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027366541) (lf 8265096218100487585864) (lf 14027366541) (lf 14027366541)) (node (lf 7315742763) (lf 846777894411108364) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876933) (lf 3375485) (lf 10268876933) (lf 10268876933)) (node (lf 132503030833297) (lf 9297933715856727310360) (lf 132503030833297) (lf 132503030833297)) (node (lf 64327135043605) (lf 122608164126734) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 103365502828586) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 105014166282395) (lf 123156241842204) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819259563) (lf 1008916274136809500) (lf 12819259563) (lf 12819259563)) (node (lf 2056413) (lf 14161330214) (lf 2056413) (lf 2056413)) (node (lf 15638143161) (lf 12617809956) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 1138821) (lf 2056427) (lf 936852087995236394) (lf 1138821)) (node (lf 1008911880453079184) (lf 1080971123556745246) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362592287) (lf 7084306415907579953182) (lf 4362592287) (lf 4362592287)) (node (lf 1810645) (lf 14161428530) (lf 1810645) (lf 1810645))) (node (node (lf 84122371432581) (lf 3359007) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168319113) (lf 1135039060579942512) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503777927) (lf 7822284272944942678060) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 90169080578056) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520417992845) (lf 3424599) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819243151) (lf 1008922874427998292) (lf 12819243151) (lf 12819243151)) (node (lf 100948774286038799349235726) (lf 950340894362599432) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726061) (lf 1044938477173276686) (lf 15906726061) (lf 15906726061))) (node (node (lf 10330428896601853558792) (lf 105564056191040) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416491669) (lf 9298113859841822457880) (lf 12416491669) (lf 12416491669)) (node (lf 1777875) (lf 122606687879206) (lf 1777875) (lf 1777875)) (node (lf 1085498367919390896) (lf 1044932980823097394) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 4630585349) (lf 1139544861982818492) (lf 1071960077219250224) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 927848737165393964) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1441187619047669808) (lf 7600923336363444011038) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 130856045215854) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1006739467) (lf 3195179) (lf 1006739467) (lf 1006739467)) (node (lf 10994736873683535806474) (lf 86871082516508) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455598217) (lf 8855446056262632734764) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1071960074534895624) (lf 16577781927) (lf 16577781927))) (node (node (lf 114909770817673) (lf 3309923) (lf 114909770817673) (lf 114909770817673)) (node (lf 1071961176731369614) (lf 954846689523630104) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1513271052884099144) (lf 1071972718918615048) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 69826438291535) (lf 846770198366470164) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 6789122479188201341064) (lf 734173610880778264) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228325399) (lf 1134993975837704220) (lf 4228325399) (lf 4228325399)) (node (lf 6510288981) (lf 950350791846445092) (lf 6510288981) (lf 6510288981)) (node (lf 1675407238955302996) (lf 12751994942) (lf 1675407238955302996) (lf 1675407238955302996)))) (node (node (node (lf 13221798021) (lf 3293443) (lf 936852088934760504) (lf 13221798021)) (node (lf 1384489) (lf 1008913531800387648) (lf 1384489) (lf 1384489)) (node (lf 869299194036617376) (lf 9298167906335885885470) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925349) (lf 1071986467847127148) (lf 1925349) (lf 1925349))) (node (node (lf 1206988890263601156) (lf 3326259) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59926403964941) (lf 1008893187614048286) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663115) (lf 9371873836529263165504) (lf 1663115) (lf 1663115)) (node (lf 16175145189) (lf 1062937482385784844) (lf 16175145189) (lf 16175145189))) (node (node (lf 1220629) (lf 3375473) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 7084306412609045069848) (lf 11879686289) (lf 11879686289)) (node (lf 123709085524113) (lf 950340894765252622) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718439) (lf 765703206855852070) (lf 17114718439) (lf 17114718439))) (node (node (lf 1279038238836817932) (lf 107212987154460) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12416524441) (lf 1080958476085461020) (lf 12416524441) (lf 12416524441)) (node (lf 761931) (lf 1098994318561935396) (lf 761931) (lf 761931)) (node (lf 974963) (lf 846773497975144484) (lf 974963) (lf 974963)))) (node (node (node (lf 13356032135) (lf 3244303) (lf 1071984267280367720) (lf 13356032135)) (node (lf 57727112224777) (lf 1144027568137027662) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490495621) (lf 8855301938875533361192) (lf 13490495621) (lf 13490495621)) (node (lf 7047258181) (lf 738678308946083848) (lf 7047258181) (lf 7047258181))) (node (node (lf 1216014782356905994) (lf 3342661) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 130304007577741) (lf 1080958478233501740) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906611397) (lf 9371954905720602493000) (lf 15906611397) (lf 15906611397)) (node (lf 15906726091) (lf 1044938477039058956) (lf 15906726091) (lf 15906726091))) (node (node (lf 954846693886673028) (lf 3506557) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8855301943827363070096) (lf 7822284261949826400280) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134704738771141) (lf 1098994317085540366) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488510992432) (lf 1098971778305130538) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 8191210140627843104910) (lf 138549404860444) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16845791403) (lf 954876376337989660) (lf 16845791403) (lf 16845791403)) (node (lf 1728715) (lf 1071979318270083114) (lf 1728715) (lf 1728715)) (node (lf 1108019664322756792) (lf 6789194543922755797030) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 1138823) (lf 1711436586065756268) (lf 12617859114) (lf 1138823)) (node (lf 319523) (lf 1144021518340046878) (lf 319523) (lf 319523)) (node (lf 1581247) (lf 8855193846986918133790) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 1044951124375568440) (lf 778319) (lf 778319))) (node (node (lf 110511187370117) (lf 3522847) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521225897) (lf 83572547616792) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874309) (lf 9371810775139363586092) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 8560036922513145774088) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316511015049) (lf 3391835) (lf 97316511015049) (lf 97316511015049)) (node (lf 11476983951) (lf 1080987065535823968) (lf 11476983951) (lf 11476983951)) (node (lf 131405532684431) (lf 1004392885984198664) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980517101) (lf 738678309751390228) (lf 16980517101) (lf 16980517101))) (node (node (lf 10330573028832560971784) (lf 116559172468820) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16443220117) (lf 9371954879332323426328) (lf 16443220117) (lf 16443220117)) (node (lf 1777815) (lf 122607493185586) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 1044936279357980728) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483200005) (lf 14093884496544365527102) (lf 8560226095687728234544) (lf 2483200005)) (node (lf 11342749829) (lf 1008913530458210348) (lf 11342749829) (lf 11342749829)) (node (lf 1441187619047669808) (lf 9298023791147809767454) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714698912) (lf 1540191) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9597722763) (lf 3326251) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 109960827043868) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 9372026947921477763116) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 846754804666581004) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7674566190327676371080) (lf 3228009) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737416605737) (lf 1143997876691763224) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448465) (lf 1004384090159480844) (lf 14027448465) (lf 14027448465)) (node (lf 132507192090831) (lf 127553281785876) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7969822190145161576584) (lf 864780748853870616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437512784544570687510) (lf 900812289282998300) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 6510288921) (lf 950357388916310052) (lf 6510288921) (lf 6510288921)) (node (lf 16443662549) (lf 1071984265401319528) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 127555697705016) (lf 2617319431)) (node (lf 57727112241189) (lf 1080971125838446656) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 9372080983420424912926) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1099009165123027054) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 3350935) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403915789) (lf 774711504548495400) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027415749) (lf 9371900858127027437632) (lf 14027415749) (lf 14027415749)) (node (lf 16175145161) (lf 846766899294666764) (lf 16175145161) (lf 16175145161))) (node (node (lf 46731190542357) (lf 3506545) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686377) (lf 8855193843688383250456) (lf 16174686377) (lf 16174686377)) (node (lf 696403) (lf 950350790370050062) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 103365234393126) (lf 1974385) (lf 1974385))) (node (node (lf 1279072873654419468) (lf 107215269134364) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953526441) (lf 927847081589604380) (lf 12953526441) (lf 12953526441)) (node (lf 1007699) (lf 1004399485067329574) (lf 1007699) (lf 1007699)) (node (lf 2023667) (lf 8560118002699601379364) (lf 2023667) (lf 2023667)))) (node (node (node (lf 40134925950981) (lf 3178773) (lf 15973449838) (lf 40134925950981)) (node (lf 57728185999369) (lf 1080980471888609364) (lf 57728185999369) (lf 57728185999369)) (node (lf 15369543813) (lf 8855364989270316662824) (lf 15369543813) (lf 15369543813)) (node (lf 7315693605) (lf 801728703729385480) (lf 7315693605) (lf 7315693605))) (node (node (lf 113809185431691) (lf 3539273) (lf 113809185431691) (lf 113809185431691)) (node (lf 8707709976289488486564) (lf 927847086018904128) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472298791108) (lf 8855446078252865290324) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040943787) (lf 114358605185036) (lf 16040943787) (lf 16040943787))) (node (node (lf 188435) (lf 3441023) (lf 188435) (lf 188435)) (node (lf 1990835) (lf 9371810764144247308312) (lf 1990835) (lf 1990835)) (node (lf 9003002018649834406036) (lf 950350790772703252) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 103365905481776) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 106113677910169) (lf 756694358199435294) (lf 106113677910169) (lf 106113677910169)) (node (lf 1126004373065121946) (lf 1144027563506122780) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1663131) (lf 116011094638640) (lf 1663131) (lf 1663131)) (node (lf 8523849851) (lf 846777896155938854) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1597579) (lf 139105067245805) (lf 7674674293757002055728) (lf 1597579)) (node (lf 1368227) (lf 878307491728326696) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 7379472335485979164702) (lf 17114341567) (lf 17114341567)) (node (lf 1827023) (lf 14161477688) (lf 1827023) (lf 1827023))) (node (node (lf 110512261243017) (lf 3309861) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 864774701003046936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874249) (lf 9298059827641410191404) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 8560081958509419560968) (lf 7986798631) (lf 7986798631))) (node (node (lf 114910844559503) (lf 3440993) (lf 114910844559503) (lf 114910844559503)) (node (lf 16040419471) (lf 1144046256412147824) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125265038) (lf 1004399483054063624) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127590573) (lf 801728704534691860) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101715094462601) (lf 131952335257712) (lf 101715094462601) (lf 101715094462601)) (node (lf 1098981675520901268) (lf 756691601501437980) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1827015) (lf 116011228725310) (lf 1827015) (lf 1827015)) (node (lf 16846315699) (lf 104466222415934) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 10000343173) (lf 1148555359906676926) (lf 8707908134668730171440) (lf 10000343173)) (node (lf 15369281669) (lf 1144021519279570988) (lf 15369281669) (lf 15369281669)) (node (lf 106115691323553) (lf 7822347315643144585246) (lf 106115691323553) (lf 106115691323553)) (node (lf 942181) (lf 1099000917779185732) (lf 942181) (lf 942181))) (node (node (lf 10403045515) (lf 3211569) (lf 10403045515) (lf 10403045515)) (node (lf 1400971) (lf 131951059927068) (lf 1400971) (lf 1400971)) (node (lf 8560262138234951729288) (lf 8265042170506912530496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282128667113555558440) (lf 747685508469276684) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7674638256168252833928) (lf 3195245) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1369129474381414440) (lf 7379409281792660979736) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 132505178595473) (lf 1004399483322499084) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194343) (lf 792723705108496420) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946378259) (lf 927848735823216664) (lf 1946378259) (lf 1946378259)) (node (lf 1515577) (lf 1080956277062172700) (lf 1515577) (lf 1515577)) (node (lf 1777877) (lf 122608164306980) (lf 1777877) (lf 1777877)) (node (lf 16443547861) (lf 15839002732) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 9597689991) (lf 3326217) (lf 1044942878306795588) (lf 9597689991)) (node (lf 31338833174537) (lf 1144021520621748288) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 8264916056523206393896) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 16376291444) (lf 1925283) (lf 1925283))) (node (node (lf 9731940485) (lf 3506497) (lf 9731940485) (lf 9731940485)) (node (lf 130304007577771) (lf 1080956279210246184) (lf 130304007577771) (lf 130304007577771)) (node (lf 13624713357) (lf 9298239982621621616704) (lf 13624713357) (lf 13624713357)) (node (lf 8855486620552901755048) (lf 6789167508031340363788) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182981046450943836164) (lf 3252619) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97318390276241) (lf 7600833261072361553944) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728707) (lf 950357387439915022) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 11141382182) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551960982613777399822) (lf 116553869975580) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819341483) (lf 1135012667535654940) (lf 12819341483) (lf 12819341483)) (node (lf 1007643) (lf 116011094556710) (lf 1007643) (lf 1007643)) (node (lf 17114783975) (lf 936852087592583204) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9740205152082650513412) (lf 3326229) (lf 8781695128555888640080) (lf 9740205152082650513412)) (node (lf 128104447402149) (lf 1080987063388209187) (lf 128104447402149) (lf 128104447402149)) (node (lf 6912860231) (lf 9298113868637915480104) (lf 6912860231) (lf 6912860231)) (node (lf 15906709733) (lf 1044923083607834632) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124972175) (lf 3244369) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488437388) (lf 1135012668878323776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970471896088716) (lf 9372026969911710318676) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727060930605) (lf 792721504877281294) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671562903) (lf 13086515228) (lf 10671562903) (lf 10671562903)) (node (lf 16443187379) (lf 9298059816646293913624) (lf 16443187379) (lf 16443187379)) (node (lf 974937) (lf 950363984912433172) (lf 974937) (lf 974937)) (node (lf 132507192074417) (lf 1062946279820984368) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 123708011454623) (lf 900827138461597726) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953559213) (lf 1144030862041055260) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 14966718512) (lf 8389402717) (lf 8389402717)) (node (lf 17114833147) (lf 1044938478783889446) (lf 17114833147) (lf 17114833147)))))))
set_option maxRecDepth 524288 in
private def p37052 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46e28c8c1c701e607aa8c7c5b30aae46528c1d18f181a460c62c87c318ba46445d951d3a11e47462198923124a237a8e7c5c90dae1fc28e6c4170895460e8c78c0d0f8631743d19183231e30343e18c5d0f7a466c63151cb923646764b98970a3371fdc847891b12e625c48e0518398be18748c1518f8f8631742ab87a3233a463c62c81ff03ee317c5a68bb30bfa16bc0ab919aa39320148e3c6130e2e20aa8c7d19d0f8631742ab87a3238e317c0fc8b4d176616cc30281570ada2424492896f22ba463a8e3c7c318ba423c48d897312e21ef463191bd8fee46b630c87d3082220d28ced18f0f8631748d687a3237a188c8e18c59039207bc8ce844b089a0dfc18283f0a38b246c84751c388223eba8dec4192379470630c87d3082a20d28dfc2c10ccd46f68d78c58a31b104c8c6519da33a1f0c62e51bb8b6e18aa8dcc5bf0c1218d28dbc835236b25c44b988d9086546ce209861b236317fc8ae919912d215fc4b5891d0c5546be3e98411233146b630185fd18c6317c8d5c61d22e146a62139152a34f121426051a592d625a28d1c91d211d460e5d991a30b8a18142ab81bd230615b42d890a518b5468e2e28157169a08148d0c60b0c69467e47e908e920f2584483519d87fa31648b18c65176610448ce5191882646428cec6050f461f4c8cc918ea33715b485a908ea33318643fb915d106a465e4b4896b12e946562b68193232724144b58882a32318143d181bd231a463e3de8c62a31b18643fb915d12d225ac4488975231707742c58834a313223c4b9891b0c55461e40587d90c42106c41e51718b8a45c28c2c56d2307241c4b0888d03a5460640c862b11fb23f44b4517f8fb21884362866710121cd441d517d8aba1efc3798666a2f70efc8b58bb2a2f31ec43dc8666a2ef249444a5175a162074a8b9c96b111545c63068634a2db31648b5871f077e0f0c4478b4d12e645b48b8814f02d645643028c5ca2e317340d9916f8b521fb28b6c9670f461f0c3de8c5d18c618148b1915d18c945ae207871f22d310cc8b3c88f22cb25cc46c516390164586212915f8c421f6441e515d8fee20628adc5cd080a318c30381b3029e45642118c0ca2b306f438f915783a6455644789731111454e0bf909489ab13542fd50cd8c3a43328a8c7d9229f1f0c2df87ec845b00ec116514d8c1e11ac2ba514b80fe228e451896310ad1ac635886af0b55214610f86b110a1452615c8666a28f02ec0725145822203928a1c33f21fb43f444d51418b5206d289fc5cd0fb21fba89ec6e9055d22be02d8215115e091431d8641045644d415748af842a228c452896312ca2264457822b0c7a0aba89dc0670b550abe05982aea27318242bb51378b921b743f7446988aa11a289ad0e5113123b648c88eca26743ec44c513189c213d42fd512f89e217ea896c489004944ae05880d2a25311542b38466913b085416280b3055622c44af889d0461449e05780caa24b1a0436f495d8eee1b7a428c06f04991fce428895c8fd71fac2ca87f2926f257c49b51238dd61c92890c1cd0396009288fc41707e1218e4b28862a23b184c414511b9162212c8654845908a002a88cc1cb07e9445e4518963222b22f419f4847908e002a889c68b0e49444634b910f8ec21aea886c95f1281442e8798346a213115433c856708d1231e27784dd0bf5221e4b188c690ab065442a8886905f17d427e4827904e179c41751078d461b7a3d6c45508d21eb4882c8eb12b7252c4ad5103a1fa24fa880c797109b23ac426895b0f5543e6373821921f122b6456896311c943fe43190fd92ca22fa4a2c851128943ee4b188a2a1f302c486882b0914f24f4381484b9096229a498c64b10a224c228bc45b00d6145c3558490a1ef1b9c15646ef8dda1bbc2fd50f5868243ce4518963117943c605882c7055543be45290ed92ca22ba875c8230e49232e42688caa1d3439443050e788b2013c3488478a1cb258c456450180a6093227dc5010bca13ea871c5cb0981438606990df9286219e48c8866a1bb219486dc95f11d1436610e804f0d22090286bc94121ab257c44e50d38cee00dc118492d909624b432550d18e06433e45689631279433630485bb0c65432e10c805b048943264b9888ea18f16344498961121d431602b86990489030e06185faa18718742ae85bb0b553a3612e82511d19430630e85c50c6942fe30e85330996146a854c61f215112c605d82dd01c912a625884a90b5542f63798754a177203c40686668deb42640f984c3838e009225ec4c30b2612f2379c6f50de617ea85cc5cb036942de2e581b6a16b2474361c96b12091b06361863b0d8142ce30081d10c5242c644588fd92d62472151c21d043e0a8a429c85311f942be1e7816b036916162c58585106942b630f8485099614c428d50ab900a0ad420383f6a153121428f50a7901620fa852c61d0a82182c31850a3899613da850c31f07ed427e7488e9b04c23a7a84ec88f12e622021f9c83503732254492897a835f06e42cb81ae87e30fcc2fc83f0a1371a5c3748732a133060c0e281f2a12f1c2c38e86668e3f186c0de90928e1b1c3438f8666a12b07240f65093881e4232848c75f0eb641b2847c6150b5e17f4315508d82f2077276cc5b70c4d02f605c80bd0bf53a2e10a822c9ccf3a2c019802d1ccd3a2e76c80291d15) (ReplayFast.packedGroup 6 0x32b2930c62315e607d48ea4923a4c2499c44a8c250c320f04208892323fe2cea491c6010b9a49b4613833d086e237c4928923211e189c6118c1f24df15743dd86110ae549b62e689fb13f249ae1e987bd24cb209c93287eca4cf108c9335269839244e63119095227207ca933c41120b5234646889730861496e2d9921e98c715743088c6281e705fc31181f503d606dc0d980f324b5498644a8c1d24c2108c93383c516b9499e40281c907ee188c0bf81f3018217341fa83bf145228b43de8375020e00940b381b500820e9284fcff304ee427a932c7110e0a4882930c423039232449308b5d15ca05d4311861901fa07cc2cb859d244e053c0ab8c8f24c71ef491552618c46454c92fc1f515c94976309882aa4b7058491f52599246249446f8438a4af055c0e951698c3645a292ac55d18c50fce30c83f2a36f18648db52538f6e1f24333525182da0594012524f899617ea926c1670049460e30a85ff0fee460a925c88f12e207742ef883487e70fcc0ee52498bce17a41fa5247a2ce10da922d1650869490e0a781d2a483026c85b523f811e021c012523d92e6234291dc749246d48e623e890b92e6242c2c652378fba1f7c33348e38bbe47022a6c61d0a9a170c31848e191c6238291ac97911f7255447d522f8f8e1844414521f82ae064a8d4c61b082a487a1e5c3cb035d460e41a91cb0c55319631184272129318e0b585768c4f16d4295862698bf03fc8564c0d8ac217ea5d9c6a90dbd286e05e8024943314fc28f4895a352319430c8bb3143248bc50d8c5f03fe30340de8415211a2254492897b2306318c90bc7f72381151e30585470c61460e8c18a1918bb184c5a6c401242d2b5e0ba819094372ecc312922f14362d348d48c650c322b5c606820b22b6286c5a68173176606f450c8c5d2352319430c891b12e6223c0ee840d07fa0d642244ad7a45e28640fd8ad6a45f48bc62f92338c3a17148d0522f94362d349178c0d02e62ecc0de91a918ca186430091bb123625cc447841503b948be50c922f18ba460c3f68597245b188c9165231838a009250dcbb32352319430c9231181a10540de8a1b18c6487e3fb921f211948c68c18c5d0b9a1fb450c81f7245f16842d4922d88324252915c6110aed478e08090aca2db042c0f9515b8c0246ea89cc0fd0425415646c88df12e62494447892323c60772630c55d2271316e8dd8173124e077444bc8e3112d316630585490c65286662c8bb314322d341e1916b22da303250cd18318ba316c62f85c50fda1f5c3f586a522b62ecc62c91a918ca07e4606871f112a24944bd91c10fee28646314c5ba2b6316462e91a918ca189462d8b4d041a10441e1905498b72ecc3008c59230631743f591a918ca18642088a1b18c61fdc8d6897112e6246c900862b18c216d462d4a1ba30631742e687ed0fae1fac3528a19880a286450d9097104d45b68d48c6518b2104462e9055884641528adcbb318b231747ce922b18b23ea46d68c5d230617348b687ed181a16a48ad9094a4570f0c5a65229880a3ea2469c96111a531761e68c5ca44f18042db91bb0326489648f922392c22212910c7db0fae199a90fc1b92381486e4b589691035317662e8c5f18b20efc90d521d8fee46d290dd1a918ca460c8da87f50fee318c3069219880a20a290bc805105131765d98c59235231941df841118ba47fc5a65171876e108c1b883f498bb31648b883bf230617340d1843311be2494491908f18b945ee46c88df12e62494447892303ba174c315517198b245c48bd5169a2d207728b8d1a918ca188c90b8c5f22e2318c3fb8c59077e46d620891b5235945968b2897088632364218521798b22ecc90892171699484e3119212a42f0efc8d48c65242b10448ff5213884642528ffc6190c0247fa908c62323ab108c8a951a9a352461c62c4c5b8dae316a404d1d5111d201e40488070ccd483e2b088070f41483633f86dea41725cc447871e98bb481c62e51ef8c4247ba904c0ff0a35481e2ae860f0aed48162ae85768ae711ac2b952038a6e132c27c52018bfe185446c891b12ce10d43168769103547f633f8724a3eb15742b9517ba2f630328f8c925124546a68c187d923ea1fb45d991a9181a0efc8b551a995ae18848f88b4d03ea46a28f8cbb323e247f462e51ff8b6e474431551fd943628648c187d923ea1fa4214855d0c4220f442085e71012201c35185730d06199a8f8d1830fb247d43f683bf0b66055c8f8888b12d6220c8fdc175032547c630291f0a3eb1f642e685bf0b8a2d3462e91f518bd47e68b98882a2af06f40b9915703b947de84e8192a3eb17f4847891d12d6222c5d991f18c42055c0e981bd181a202c8f840ab8c4210a43a18840815302a400680aaa3e7202c31091f1885220f28f7c429108147b61e18432a2ff1b3c8bf51eb911e25cc8f4c8d908692576351867f12b9479e1e987eca3c716043155183a306319440591e2a3cb1d4c42151e3a30631943ec8621107a460c2128c64a3c31ecc3df91df8e921d3c33351dd8f6a1f0433351db8e8620ea3dcc7d90c421ec43dc87ff23b546160ab85572309476e41d873b8e6a1cec33351d98c2a423c48d8973111e42328ebc5cd0365462e30c918aa3ab25cc48d518b8c56246c4b9888f12e2462a8d8c619236146e630391aea31b181c8c651958c3a)) (q (ReplayFast.packedGroup 6 0x1636488858c91e3243c2c6487592261632424c90d0b19120e4788482828721d40a1400b9092002a313c6150c4d4b460bc81dd8c360772967c5b70c53185431445738b7a183c2b952ab82fe07b241cc6191071424e30d909298b3187462c520f8b964aaa884c039221144f610c913ca14f1884853447988b211e23d0c5610f4105362b1814c84830874120424d843e093231bc61d0c6d18d630e86348c67187431946318c3a18c22bdc55d0af515d62ae85748af315742bc451b8c3e146a31cc61d0c71124622d84908a3b187c28e45198c3e146228fc61f0a3d148630f852090871884421483b8c4220ea41fc621107d07c631181f083d7188c0f550958c4642520f6c62303d907be31181ee907b188441e48418c4221022a0c5c30a81457e3ff915e8fbb1f7490750998c464262944d28919254b3602180a6a597010c27c52c98d6a1faa963c5c90dae1fba0f9c62303e54b060ed85dd0a1d4a6e242853b09814a26294929b02023232934c1751db316dc30a8195244a3b628f2c5b722da423a8c8c4cb09f945b642a8926a14b1b5c3f44971807a02824b4c61f090a16aa482c7ef0d6a129c250807308fa06d4646817f183a485c8f28c96911f16fc3e1816b240d18ae31191908a83187430585410c65063e0c7862b11171724852462b991e2254648862b16ba055c442c615078a49a2315c577192a323c0c78c910b5e18542e48607145228b4315891b12e6223c442888b029e0f4c4b486210fb225c448287a30fde1b2c369880724be307410781bd013642e40b8859d03ba10344218749251124160c78c910c2a15dc64a8c8f0b5e181c2e4862b110a222c0a783d312e224744b589050aae15a422f925f041e026c85c85a70a8a12ea4b8c1af01362b924b4cc910b5e325430386150c5624744b58969123625cc4b88c970fee45b440c488b992216bc64a86070c2a18ac48e896b120a222c48d897312e2155c2b6916d2582307492f92bca583181c8f34885992215dc64a8c8f110a063a886c70311d34434474488587a61b5c2d786070c2a1724315891d12d625a45148a2d0fd64afc3d192c0831f323c2bb8c950c0e225464588850b9a17145ae8c9102ae01e430a818e910b323c442860b0c3a18c42a48ae4a58b080c57251bb837a46a28d0c90912dd454e30e91a08a8f18742a34885991632448a9889500f2055c30a8577192a181c0c7d1bb123e258444283c5031d479e0de81d2a2db32546488c930c2a325c3fb91e70b5216843e588351066103420a872b183a32340e4916ca5871a1436f52c1a2ba325a8a9d15322c6325a8a9cc910aee322c5ae85b1192a181c30a862b123625cc4b892c10fee18548cd87d3183a20d43119152a583497c8cd8c1ca2a710348a951818c2a460295fc7d907a645fe3f687f10f6a45fa8f3c7a323cd456e30a915aa57b05fc63252bb8c2a18aa95cc5a709814ade1ae8212a56b186c0b981dca5671ef43f652b1a4460652957c8031002199a47ac96111e94a3e94787eaa4eb10bc93a8194a55b1c44956454d8c1a1532956c7050ccd4aae0bf81f5013606c2954c1bd25194a9e4b9861912e220d28edc62123b523264af88c8a3170efc3f64581a31616042bf83f2a5471864313891b12e625c43e98834a53b1ef4937c3d30fd5482631184850a7648223e3c5c10f8d499606f80248ad7155c2b55263a4ee10e2915d22b1109487e30e86350c62482e2a98208a313055c8c74c9b881e482c21849238c0a495a2d6c47d094915de93e8923112a4a742bb918916c60f1c0b9871f111e25cc440921f0b5a16e42d98c9b24de329a90fd21f0326329c925c14f248f16fc93151898aee46242d785b716c218440cb4c63881e4a5a2bbc923253a06f430d88950b9a15dc51a8a37080a1ef41e99265195e0f04849840f067a491a2bbd1890b5e1ef42e685772546318c3ec8cac8aef46242d7889512464a742c0857f0f7a18042e681bd0c36104c82a924b12e622242bb8c6319524a961e0833d086d15de3de85cd2546166c2bb8a33146210141e99264a54717348f351899246462494e52a1843a0e728c4c601037a462294fc7d90fd9462630d918921254a7649181bd0c3620146488601253a2d748dd929f12354a764918c91037a20142e6929d253f25cc447908ca53b1804444891b211e323c2ae87bb0aed423630d928d211a325c206915ea53714ac2948c8b215a3232942c39d250a0e7a427c00b1232213a94cc3c1086d4a5e30081bd18b7186c62d47c78f8e318a94ac67f0ccd4a4e0b98192a523482c48d4955884a2552947c777104d15de3088576a51b186c20a908ca51709dc747457783a6053c2bb52898cce0ddc3d052878aae053c2b6528580960902491d27d124548ae4b0922a9213249448448f992e623e2941c6a30ea94a0619e8aeea4ff00f4072527d8c1a065e40287bd2431063e0cb8581031d475630e81f923a949ee8ce894e9247101449149558c42255293cc5df0ba2074a93bc19324eb488c46e52638aba498a2b9c55d0ae545362ae914c92ab1d0c41f495392aa254a8b7c59722dd49ce40292718c261c5c412526d8fb61b143f4526982ea489a933c6131049248e4919161900a4582930c805084e457a915c8dd0871248e4918c2b192e2254659926116d20f1c30a81750f7a108c93485970b3a489c0a781572456) (q (ReplayFast.packedGroup 6 0x162425381bd03b6256407380c725b54a065ae8175094e2d742db92d325b2247c91192c1123a1b0c5e286010ada1e8c2b5845f2592322c29b8c8d08fa155c8b9891b11f2432430a85891216286460e8c8d08fa18049404a19837a286406389589433286407392db86aa04d296cc5b70c5d4b262e486dd259212fa96bcb5d178a055c8578c8e92db25b440c52d58d6a1fba969c5891f654b3e0de895903b6031c0738136a57f132c28c50fd82ae2f1287cce8b21fa0d2285ac629216a15b287bc18302993b6642789109d67230c19f4877908a21da56bc7ff1075162675990f90b122b5c5e28b5d0b6e3cd448f9223215e3b6279ac601259d3ace56b85bf21ee2f1456b92bf0b122d742db92cf123e488c7598ed9a5a60642759cb5d178a2b5c95f92cf123e23d42db8ed90b1216fc253814f1e6a17943e1857908be4b5464584a308f611f47598c8d022a146a96ac09d0dba1304964c5a50fdd3b665e28ad7257e16242df8b5d077e05d476c90f68b13162496490f8a11b423494687ff192d4b4e0ba8b5ca5932f1456b8589215e2d742db8601259e247c91192c111ea16fc30785450a6e322c646847d0f8647d422f92c909414b363f7845f0d6a1282960cb5d077e47ea857c60f1e6916265e28ad7257e01cc2538b5d215e322c2dc8588a57f16fc30090f68b132b5c2df90f716ba01cc0ba84a715ae2f14312820d16ba4b3c48f922311ea246c3078f350b7e064c1df87c323ea117c8578c8b0b1211ec23e8c8d01fe49a6265851a8b1318548578c8b0b7e128435a8589018e25642ec890b0f861f2c3f750af88d642ba79ac5bf029e1f0c9024ad7a4d23cd45e28b5d191e055c30285b30a922b5c6485269a4d23cd45e28b5d191e055c30285b315af4b3c48f922315ad3cd65e28b5d191e3cd42a485450a6e32441068c8b191a11f40ba81570c0a16cc967891d22e6246c47c86150aae242c940c7cb0fa6325c8f787270a1a17740e94f359e6a49a664891858b8a434e30586309e6b01cc5e28b5d191e055c30285b30aae129c30a8625259e083448d891d123e1b0c911856b08be42bc645849521a6037c087817524b6242c1d887d3192e109c84c816f1e69434e5e28b5d02ae16cc30292cf123a1b0c2b584a700e6117c8578c8b093a13ec37d90d28b1303f42c450d3978a2d7430292cf1242254c312820d094e03f409c833506d61dd464950af8dba12f2423c89f10ce03522c4c3550271054e015815300fe211c42c44a7894e2b922a9c5bf215d129e2538bc5031e16fc2a98c910c1218d22a9cbc50aee2d7444a8c950c0e434c64580790aa6148c8be4553978a063c3079185094e2f140c790cd1922434c64585530a4a3234265889516ba01e423a8e83014e017c032851a8aa7129c5e2818f219a324444a8b5d21a6322c03c8577192a181c8be44a796ba434c645889500f22f142bb8c950c0e162429184a70aa632448bec3c524d1129e2c48b5d21a6322c2dc889500f22f142bb8c950c0e063c64986b7094e117c91344a78a46129c47a891f0c5243e62a48c908b132d748698c8b178a063c2df8577192a162487c90af192208342928c8d01fe132c28e87270e82325c3fb915b1236467482a50f98b122d748698c8b0b72225403c8bc50aee3254303818f0b7e43e408a812d215e3244967891f11ea45f435a84a5094e11ec23e845f191a46142f2851aa2fb322c2dc80790f2645f4913c60f230b16fc3e191f4a2fb322c22f84a308f611f426e851b191943e603c8eb28b1322545ae90d3191601e45e2818f192643e408a81210b12149c2958c8d192242fc30784cb00ca42ce96684f88b132f14869889516ba322c03c8c930d6e16e42bb8c950c0e063c2df90af19224b3c48f88f524461294253858908be06443e190b2a2f700fc0218574a2af01942d550f99916324c0c785bf1d6614ac87bd0af192143c623991f4a1a72f140c790c58f8615ca859c14f0af142be3048630a0ab1f4c41948158f461bec40a4e8d8f6645f250cc617258125ce2e692be92d7185491349658c2a45ea4b1c61b22ad2586302918492bf185482a47ad8cf21eb2280c21f0a011bd631186f492b31854859494d859e43e24a5c3372501251e30f8a18845b19f411642af842e0aba49fc67508d124ee12d8e8c925f098c862492b843243c2494c21921ed249610a90d29233170485741df8c36077a317c6150c5d0dce10d8372848b085c12242ab84320aaa158c21905610ab610c82ac85670864159446588aa1192233c45508cd118e22a8462845708541154231842a08c2287c6170a1d15b62ab856c8ad3155c2b4462d8c2a18b241ac6191069076e30d81da83c3186c0f048378c3220da419c6191065144e30b85128a1b185c28645118c2e1442117c215045d08a610a822890eb249443a400b92be002a43dc95f10f5216e4af885a921f2594487484792ca211a473c96511cd21e64b288789137259444d491792ca24fa478c96111e124364b5890c828725ac0a148bb92d622ea3ccc9730f3117864b985e091af235c4a6491591ae24ea481c8d7120523be46b88ee920324644804871923221c242ec91910b921f64a5887c8c97258c325448392c6120a422c9631089244e4b1894690d7258c435479992b21e62325c9290c952446497864a921f24ac32545e1922a1782486c9170bc1) (ReplayFast.packedGroup 6 0xa9220dc41b26a71d0c8535351a3e2423a9a7c35b269b105c224534b8bfa18a29a4c809211d06e60dc8838a657063c995820715654d1e36a87eaa6574cac5e65345a3364d0e8c38b68a683307c64f919b19414cfe20f875310814cae9958bcaa67b1a8c403532ba11e246c0c7918726554cee46a88d322ee238e4bb88e2847308e414f5339995a238c6115337848e0a72995d19d21924cac4718bd2a66b1bac3335333922223b42325319a1ba1192964c2c107ed0ee6039818b26324b220c9c91f2446246c91e8175032606540a7807307714cc61a98448a65f0904996c6a9001a09321dcc39f054a0dc412183b8a6572acc0fd8ba0a047099c8115329a6522d842db8ca6a65316cc2d78b62a58b23bc45041db837a07720c7d2c503b6063c993c5c722a54c960bc92170fa623c44bb5309891a042485f52c5831e4b140ed52dd8b8e151a96dd1f125754b3e05b80e4a503148c2d284c0a147121428c4c95a55e20920c7c1db031e05ac0c781db0b821f0c9034c91a3e218b2647c08d03024c7a646c7d70f41322e2d481b2983b17dc27e4bc580922b9634684789453173436c83db0fe1289e940856c943311e434484fc8ad31b643f544c783e6040e08181070049063e5148a27098e15a46458c9103b61c5c3098a190a4614945728c8d0996428c27e804908f21a0c3488bc5031e02641b582a10f1a0c9409e4a29992a289c26385691916324464781db1432148c2928ae5191a2f140c78a2901320dac60e80ff027928665138569143232428bfc53509964b6a50ccc8f0b5e17f4314891b1432322a513c4c71922289c57250a38a6a428a453c64b114d178637285e0945b1f643f84a27991e423c48d90c903b607d45e28c1d031e28a45138c949453076c1e785af145228b42e692dd22fe4c2292fc24700e142361ed9055813206ba649c7ff14571f6441d44c7992215a46458c930a56131c64785fd0c4e246c50ccae503b6173450c8bc5183a063c0bf83db013206da50cc1db0b9a432464785af178a063c1ed8099036e06bc0b8814f14324b3c29b8c8c9433076c04c88f9219211f450c44c7991e15a46458c910b5e324c29585fd0c522474263814f03b62f148b991e724be3072263c4c7178a32442b48c8b192628ac6474c97821607ca515c52b0b5e17f4314891b2192076c57281f5183a289e0de908c8f9f164c2d381b4898f2f140c781db145228b4263819d01320254046820f0f9e323408584230de924163e989588f9f32446498c950ad2322c2958c8f0b5e17f4314891b233a23e45148a2d08fa1f3c64b87f70fab1cac82a47cf8fb2109c8f786f50e4e039c28944c7978a063c0ed8c95191e32442d78ae503ea30740de83cf1926093c2b48c8b0a5617f4314892112a6247c47a891b233a23e486485570c2a28ac5148a27145a173496e931f02e2168c0ee840d2336325c40588430e4e1d3c3a98749191a477423e850d0fd6241448584c70d6a11843e787d5121e1dcc45f833ea6471b5433353218996148298fc5cd07b606d296ec7d925ba105464b531d91f624822b4cc91191e2f142b4818ea637151425d813908de0364012456983b6027c2fe85af07b61b7495d891d0d8615a40a7856d0ad61e8c22f92c8a633117c2b545698ad242e298bc74f0e9245e298ad2251e694c4e2d28520a62318640ba87d310ea25ec419530f89964c363a28518a46b143491a8832a6171b641e887eaa613466c64b44a391ea128a2b4c5c90b4e16a425f85690fdd4c1e3dd91f4a60b17d427f5303900a2092980c05f0145076e0ed8ae4a5ff1f0c1e887eca5fb1f648f952fb901620f2943c7a3250d4be63fb8832a5ef16943f852f5809211e2979c04501c94bc62ed8832a5df177c41a52ed857e0fda946d0c9233a238e471928ca5d71b8c33586bd25d31c0c48b8934a5cf0fbc2fd52e5839207ca2c4c4150b124702971c4850a354b8693692dfa55e20a296ec7cb0fb2460c64b45698f4615a296bc4cf09f1494e35d90fd921e24d284ec6870e4915a622f856896bb13342fd47418c1a1cda2c4c97b22ee07820edc1db0c16162429187378b8a18c2253c1010a39076e253909d06d632442c4852316ba43f46458525191a132c96e8bc525ae01cc0ed8c950e2e184c27e810d25b5076e30084cb0b6e28a451687412576053c0ab891b191e43240ed851b0a3a164c245873724a6481a0edc0e701fe30740b981bd03b54b5e30085b7027a039c07f8c1d02e64b5a96ec589192243f46458525191a132c84e8523041a03fc96dc7450a3943f6253909d192216242918b5d013a1b6c25e845f08d6323c2fe85b7211e247436190fd0ad54b6630092d7a57606f4944c91b2192076a84ecc91251216223a0c5ff0b6e1d0407380ff183a05cc0de8191213a076a969c09d25a51d0628e87270e82325c3fb92bb1236247c8ce92231066162c0c852d38b921b7494d52c18ad64a06361891d2575214e286876d10a6255a2c4d2d30a921622918c183004925663fb88348b132d7464885b725a616242538a29145a4b5c96c891f244625640398089012204640c8817102e63074315923103d525665ae817519224b5c9408c8f178a2d7496992d9123a46948b98589094e256460e860125821e8c3dd8c9524f22062960c60f0b7e47d4273835501fa04d24accbc516ba4b6448d90c90b6e)))) (q (q (ReplayFast.packedGroup 6 0x8a2a14c5c70c69509e2e687f0a84b17242e680a6a84700d423290dd01995086162941f805a3a2aa0ec6772836435e86b8702a83302c4a0c541b80663a2aa0cc6e90686505e8f382b0a82b016c34c90f3868643cc12254138c761904381541180fe503e477885ea81b02c4158539d883a4e72a05c5c704063162287c47d0a4a143a9cec1fb273950261ac8201088d4ffe030819b27fd501e2df8611260d1cf639e848b0a31501630784cb0a6a1c4c23984f6a80712cc341804308f14c762da85250c5102fe0a380bf004925e6294872b12f220cc2bf85870c524c74286497992f225ec47d91f10a1a15f43144fbd9dc63f3c16b902c9f6f1b543f74f819f7a3e043b38fb69d23254c490401d802600740724e878d121a344134e859d0e09a412e82751d093a1e743826f04ae3a429f3d40320653a1e9f38e86a8073f9c1688ef4a8033f8477782d120554ffe01f80a69e833d047a982571f1d4fc69f88fe6a7fb3f7c1658eeca7db4ff49f68ee1059a3b5a9f6c2cf27d94ff67788fe30596404a998c3c926614fee12b825d1f9d4fe60d080a0a7ef01049fac68b048142d62d790b4a65716bc99553f38a6618c29f8cef50596405a9f7cfdf1dda0b4481453ed85ae3f2a05ec0bd25e54fae4419173039d4fa60468024a7cf098c7e053e5817a4f1407241d7a72e3a2a0e7c1cf0ba6075a9f1c04b009e15d29f0d36125754f7e2069296a7bb1b2439f8790a7b717fc31453d98bb614329ebc1c904154f562f385e907ed4f4e15a82f6837310540dc92a8a7a3154436d84c0a79f092435953cda2ee4aa29e5d099279207cc37a85f7091a146a9e4c5a7030a146c9e3c4d30049453628f851d0b4e17dc0f945bd8b7a45329e2c045009215d29e1c0f90269130e33f82a083df4ec40f881ef030a130a9e0c0f501f2009298ac0910112009291dd31524b520fe403883d247620fa9dfc5b725754ef648a88a0a73307ec9cc534982f206f420a934903b94eee2fa84f6a77310640e483f4a76f07240f753b588ca239c43640fb891a03ec28d5395813a4e529d9c7d323054ec60e2818303d9289e2fe8a26a75f1f4c1db53ada58a119287bc1c521ed4eae20c81eea7531af403f93a790ba24e29d2c2b507e14e8e40283f4a74317d441f539f8e5620e2918c18524614e7607e81eea737055c2d981bd23ed4e6620e80fd03e148e630b9238a31318140ba9188a6ff0ffc9bf5397a1aa21929cac6db0aa212f29c7d38f272e4e548035397858a0b44770539585963b8a9c7cfcf271e3f2a9c9c2c505a6404a9c8c2cd20594e3e1638ed6a3ef05cc8fb92b4a71b174495d51cb9072472c31446a78d4e1a942d5538b8eaa0cb29c4c5fd0ad92dee2d785b30b622dea990c68126414e1e10c82c504594e163e99343a68618a29c1cc49082a34028d0d1a122b94e0605982aaa6ff105c9bec2b507ed4dee15a82f4a6f30ad41fc4fb1893a3ec28f3d0ed117d32a630091e68c37103c0bc896508650ee60c7861b077232a23e2c7c5104d32a69ab8ca8a6ef251438153718fb202aa1dcc18f0772186c9b49370a6eb488c92d5371840e2bba9a1d2a712354cae404934aa34745cc8d153298c261c5c27b4b6582ae25aa5afc10b21590ee6995861b031e2d7c1dc935716c90ee69949357077132de2e486d7097132be0ba896a877332bc1e681570c0a423c48e86c30ada1e8c2b5891f2446246c30c855702ea1f4c442896b121606441dc889496bf063c9a1932b2652186c0c78cb716be055c302908f123a1b0c2b687a302ea22144b58895077e15a265bd187196d32762a58138877312541dc8c9c8c374cac0c7861b26e249f40ff8c23037a32ac8c391a919594dc60c7861b265649f49b8537382ae181420a8962a6e307fc9b88b3b037a2d9c8d49342a6e307fc10393710b66155c2e2937318521fdc305888b0c62307c2998c210e5611f49885373837a46a45785371840e461c579536f808e03929b6c0c100494d163de87eaa64319fc413461b831e186c651c7bd18b92d7e8c38cb295cf042c290461b8c364cac0c78ae71846329c5b0915b1236467465591870392106465687f70fa620cc393872b2642328a573c61b031e2b9c5b18b671676423c48d919d230e072420c8b690fee1f4c41987270e562d7c990c10b03e6169c99053418a2a155287ed0fd0d7d2b9e30d93292656063c5738c2503f62bb299cc10b26412b9e0c79341031e461c573464b8c962392573c1570c0a456c48e86c30ad615b43d1891f2446246c30a855702ea22144b58191112a0efc1dc8af326722b9a9a0c60502ae456c48e86c30ada1e8c2b5891f2446246c30a855703f605d44b58191110a0efc44a9187077230ac60f93398fa6125448551138de2444a30dd32b031e186c5b08ca722b6246c864919d03b2461c99c461ba6564ca40c7861b16c64d145b3517582ae18148ba461b831e461c9a0817302ae32cc4b583bf0c354dae0ab860522b624748b991e6a2eb45d48ad5341837a46a420a92971961186e0b981570c0a155c30d81d919664a5c8ad896b110a0ec448d891d123e225448586c3244615b42b581910f4612541dc9340a6d317142a353678bca18c29b2d35b104d471e4028401238d4d8e8479361a51a246a9afc5350a394d760318970a6b71e0c3f5535988ba17ea9abc3cd269f0ff49a753558792) (ReplayFast.packedGroup 6 0x22726a5ce4d2879352672690eb006e10aca39861d0c4636b46ff8e3d2902083ca2e812107be24ac6f98393054e374c16288949a8b1be43334d4380b643ca497c217125d347668e8dac9a7f048c9ae4d3d80c6028269dc12501c934e61628dbe9a6b38b46fc82d31b7d349602393f49a3f16bc9f04d1d824e083a68dc67d0cf619dc71f84f31ca1344e3428d0d808e0902495c61d0b46188c2c89479036522be090820e8bdb37cc1658d4c806f35146b88d0d1b5a24ac01b8d45085650f42f685eb1bba344ca3d88af2871344e30e85a30c4616441c9820d1bf6083a686cdad085618743118d12925700dc6a2892b1a1a354469c8da1061e367468d832128c5346e6cc831b064e0c846c88da91b1e1ba4a0688b121aa50ac6c683a90702365a68bd13528553436215861d0c463434689cd130236083a689cd451ae13436686892b006e35146b8842b0c3a188c6898115041d344e21594730c3a168c31185911c7a08340da83931a25343649580371a8a10ac6868d6728f650e471285ed0bd6345c457c385115d345ea3d94731a27349444a8321053934362159435125600dc6a29473023604b46b58d631a1a37a46d58d549257351401b8dad21d61874311842b041e046c6b840379a8a10ac30e8623006e50ec6a840379c42344c1bd892b006e17b42f58d391b1a35cc16883fb060a364a689c92b006e17b42f583f7062e367421594731caa50d4a29811b1bf2346c6a1492b806e17b42f5838906fa0fd201bcd45006e0e246b3803706fa0e242f685eb115f0c6c1fc40379a8a10ac01b88af061e3552457c42b1a8a00dc2069473115e34d46a88d4b1a1a24ac689889504aa3782689c61d0c460f3c1aa821092570b2c1818d5a915f10ac6a2830f006f37744578d391a6a34fc69d8d1d006e0c6c19388991a7a352487286e9055922be6ee8d17006624ac6c98d5d1caa347c45782550642375a457c229113243ec872831b115e37aa495d4730c3a188c4958d511a26514444a4d598f2e0dca689c26904ce09446b68d0d28d63562495c92b04ce34746d38d129a3b39541908d1a925700cc114889921f6439418d8327064224ac6c88dd51bde39546a38d1c9a2f36346aa8db506360c9c1908db31b9a36c449588b11096395468b8d1b1a8d395630e8623035204541084ddd9bba39546aa8db5058e0c6c6d94e5585a20b2c6ae831b1bd5377669a8d3f1a760b1418d8d3c9a8722546a18ddd1b7d35166a28e4d9b5a3886215947e9bbb0b446fc4d4b8c3a188c0d4812d042135166d694731a9637746a28e391c9a22541ef8e209c9b35346ff8e391bba352c215861d0c460f7c1068e551be60624699892b0052015403d885b116138866ff8d4d058e37ca6a2cdad085635142158dad1a9638e46f48ddd0c3a168c3118591041a06240da83971a9a39846e98d330cf600cc726822e9bd317b42f5948f286a04b4a1c83852921377671c8d4b08563774a4783091c42374c1298de8a91f18742d186230b220e4ca474ddd885618743119481041a525c6ee946b1a49525ea3985a30b220e4ca4a81b4a90352046ff4e558c3a188c72a820ea92b1a14a4a54398c3a168c311859128715256149949380820902a35c28728d5524618183f8a91f08346a281b49a9735346a5943d9c7a43ae6ff842d1c41395604c820c9c9b0154a47889e9a9710aca1a812d1c7250f47108033085651cc699826b00aa352c03d8859113650ac11782d7059619a4338867b1caa37cc7268e610de21e0c8754d4b8c3a188c6a5548f90ba01eaa1ecdd3085618742d186230b2250f2a46c85d113d36ae1358355112935ce1c4838b06f60e346c68d731b2e36ac019867b0462522e0a08797291322644438372a8330b1ca0c548785321e1c1b754858f060dbaa32c67b28c937d615b80249b771ab41264da7849e363412882691b1e51ac6d34d259a4a36ec6da826b1a3d36ee13882651a2d34966fa8dbb04ce3492a41c4b50149520671082731c9951fe1e9945ca8fb068c10640cb819608c2a3dc115286951e610781210369518ea318d92849719641258024a8ef1aa4126547580c6017c1965473880638e2a38c61d0c4608346d6546fa1aa2492a36d135046137766ee8df51b6a094c6eb4ddda8da36c41328ddca8db09641288dba929b19d44a6546b8d5251a6031824ca8cf1b9c1585465806608c2a31cd8f04b2366268dcd1b04a2096c68b4d1b9a36099c6d854618dc61c0aa2fc5072135517630e86230419516e8f38344a8b3015403d54578ec20d02a2ad1332899514e30e862328a30f3c10640cba72e032a9bcc5ed0bd64de2a27c6010b6a4f826fdc1150369352e0c4820c9a8f015ca234d458c3a188c096820e9a6f02cc1584d098dd20ac22b8c76104571a5c35e4037845208ac33d8d4b0ce2351c33e8d45005a00dc68485711a6d37866f0830f061235626f0cd6b06163782457d44f1bf60c8c1938dd7115e3572a27c6e9227a0ac46ae80050642511c6eb544d80b6511a2b8c5712805512e02d8244a8931a8c30f86210dd61ddc3aa54478d3a0912a22c40307ed510e374942ca8831c3c333543f80b61a64122543d872650e2a1dc3d3041950e60da820ca86f1fc43f686c523b94d2e2d7934aa86b1874311820ea8671f4c2d79182a863091435e942f922a22aaa16c0b3282f505c19f542b8066)) (q (ReplayFast.packedGroup 6 0x517265dccbb29ce330265dc52b197534ce1aa8d329aa34efc2e992b487e716dc0b984150fa64f846a885d307e554863e983f2aa3f16fc903551d8dae12f2a8dc07922f9542ea40950aaa3352ec36686d521760fdc1fa82c106ee2582a8bc6cf0fd554562db9480aa271a0c3c65511879a112285cc3cf217103de29d80f68da31b443638666aa1f14a4584550d899e03123b8c5290ee14d662af9358aa17423c5895509971214945c05507a1aa506aa82caf50a562bf2a81c5ff22b94636111918caa032bfc3e38af8a9ff0404a7ec5370a3b132c28e482d8e4620b247ec8fd103521f643e88eaa9f71bfc40d54f98dfe41d283ec24720f9501619b8af2a173027c85c530f8a6a4c3a9afc4cb26bd1cf62ae861f099614d439e9404a49f187c92754f788ea15d2245c48b0d6553d62d28070a9e71194a78c8e712695176265853121451d36265874d1819339667285bd19e95016a02945c981b199c85d8c0c89471494251931ca9cf14aca7354a586aa529265dc5291975528e1e794a2943716740c08a1aa7a70d3c9e954ef9c7a2f52976d12125da0092a76c72b17ad53ae0ab856ca717102c9c554e991e2247aa73c525199553961668f66a9c746dca63d4c7086553861af8f84a9bf0cec21a54dd85ae3dfaa6dc95f08695366295862ea9af1a4423c54d591ae22aa96dd2db11bd534e7418f4d04aa3d7a83fc16120fd53461a794cf856a0ca2a66c179081e0782028c5cb02d201429bdc34f26f5532e9219204a993226c11754c791b645cc93c4e919d221dcaa62d291211d05660ac8ed8a98708ec17a54c184b6351aa5fc33716b552f619e8772a977088c11083f0a4e31ffc93854b981f64482a5bc91d22e632a241dc32f00d301a4126473b90761f7439d54b58d121a1c8fa54b3808a05baa58c34f031d52be1a78134a95b0adc92854ab8d121c929fcc233056a100c17b46db8b4a165436d93f8a4d314dc93454a9a16a0bd2a53c6550e4952969e08134a27701ac89d4c5b8bfe316a83fc1cb20fd286650c84f8a94702540b381ae996b15248664c89a1e6322419b8cb4a943152c27d549f884a51e62019478a93b19c4118549b88063ea2a4ccbfb067a2eea4a5c94b21e62b7aa4bc42508e152461b9863f0461523e19a8434a7c70cec21c53c5813a04fa238c40327490146238917b278a4f8c02851eba3d60772319c5330c65521e2e3863288e711cc6d844a38946247a37cc6670e0e133626682c10df152062ff92ba9abb0cec6ae547f8aa21e4aa3dc33d087151e615a93d4a8e708cc17f54718466031c17a546390962192a2ed0bb0bf54d4e212935298c316ec630512d88b644b2a29c6fb102d51464318858a87b0d2c0c7543b8e7620eaa1cc53d219950d61628fe6a84305e48b4514b925e015c8a5541d866e10e290dc8db0bbe486aa0ac48f0d654ff629d90a8a7f3027426053f58d62093232dc21f0cb54fce25f878109754f6614592fea78f4cec20a83b6a723053c9c5c23307494d7610e822105e94cde11982f4a6570d4c2235329848e0a82991c05f01414bfe34782eb1a19238e080848c9127224c47152e3856a0caa20dc41b1721497e11d82fea45b1c2433340f7890a03da8d3c34d0891463610e839a8a73170c29c91a6a1e70cf419d88948cbf104c8b485df236d196e32d82210cbe4e2a875c45b0abe16aa85ac0d701ba009283fc375029b05f40a64c8b8b2a322a83ec18100e1416607c848924bd40c681390310ace3cc2742c05f007a0292042c9e113ca0092041c08300020212730c423276d395629d92e29ca314f431985930b2e146c2fb81ea9c9b0b5ca0e4e3f84ba505271ec60127c116260bc85888497087c1254e2d8262521a712c2c72819388601f93f89bf717f485a479984ce50822adc2c5272115662df92fe8287156c0a144838ab21e6222bc457090537e60de918c9b9b18846e64df3881236d269fc2811a7d37be30593f2845b171494f4215842a08b249fc035127d37860bf8de08fbb0ddc3ee4ded8e564f6441b45818fee104c2c0448d8a3e147424693c69bd7189c295892112a61dd26f4c205232937860fb922c9bbb149423e850c9baf072431188050c2617ea6eac1c903d518ae0fa817f036e18ac91f4dcd8abe116c2e687d90b5536fe82c842d209d107e20f915e9b6b1ef44134db38a9613e26d8c5bb0c1247d26d6c45d08b614f4080851a9b2715146c94daba0fa40dc3ae907e9b1f0a2c120493b9d0a363c49d8fc704ce3a5a6d4d3fd201d369e41a8da18b1607726cbc54b1b2d0fa61f485fa9b3314d46cbc45908ba4ca26c9c45908b6026c2e584ba9b23116422e86130e2e13fa6c7ce851d3e3f4412a8ff2996f116422d8cb69ae70a346894d71a65607726b6c7bd0b9a0f4c94f44d3880608cc1ce40f781ee134c28d4d6b88060ad417b8d67870e0fc26b1c403056a08f417a49618d9a4c8a40ec5b312c1205e40b85d11039357637f87709ab717fc6aad3610c5935462e885df18b5353623c84f69a971a1c1d24d399bf234e46f64d4998e610546074d3381124cda68ec73f0e72199a68dc38507e900de01b8e3892570c8c152489d844608841fc4037806e10ac30e86231a3a3524726842b113a525ca38489d9c9a00dc215861d0c46352c1ef8dad1bfe374c6f9820f28ba0484087892b1a6635c41cb802d1a36) (q (ReplayFast.packedGroup 6 0x414a55dc80915f2461c58a8de1159a2aec0de91a916262c4630981969613082c225499790122be41fe83cd239a265c4cc880915f22c0c5899187162a2aec0ff91bb15992c0e2e283cd0c1a10246f987bd2b6656f205fc0bf03e12bae0ff91aa92af1734935480996122c4440495891576573c58789572576456c2da8aa516061b5c94e495796122c4440495d3162a104448d8927251a238456681c92b8a2bac219843512ae0f0c36c929d15492c26ae98b1508221f4caea8aa52a1e246c8ce928d10722b34395817f0392108c64b8b08aa1f5624ae98b1508222aec3e995cf161e18b4313950f0a462c0c24292bf215a1c9c0858839159a25ec8bb871eabab5624ae98b1508222aec58783c323fd574e4049589161e457c20692fd159a35b45529297157557460e495c48afb1c642be55cfab122c3c3008abaa5034b6c21a48099626202458a9589161e17fc9408aa50b6e4aeca85c91b262f46748de52819626202458a87f72b122c3c3e991bd236a10448c1897d077e0f042da88e115b62c0c940843490134d4c5889589161e202455285b72a16246c49390c911c24c5c57595cd86760f0c21c5317884a202c55d82b508060fdc38f81c9159920269a98b11162620245669589161e10940bf92e502162c2429485ff262e24844a981c910161f648f78727063e35741fb840315d520262129589161e17fc3ec884115761d4c38f88092a1d572e1e8823312c20a7aac4d27d1626458c58a9589159a46ec55d55c98fee56eaae3cb5d0ccd571621190aaa88b0ad4a2255c38a661472ac4d2fd162a49f458987f72b76475455252818b9a0cd42ff8999132e1b7404f82a704662bac19d8b1112e62c5448291af12f61e8c8f89137250218b298bc62d2a1e148cac44ad78fb24c5c56b55c187b644daadfc3d323ad540e288891aa403480448252efa34a540a4b2c8d912ca257c8ce857f25dd56f641487eb0fda1a9495755bb878646d2adcd0751fce0b3480b482b900a101c41555b7909e22d28f4c4132a8647a2adac7130ccd128e2da847d094556ce3e0867f0fd54cce22a9332ab630d04460884b2899446e88d82aea91318f43239489046135162af85610bde17c46a247af8cf21ebaad7c68308f134de3738d36ab5b12642325105a1ca24a231cc5c70c711ebe2b39129220a1eba426c567109a44a2ad5c75b0a5f141c29755a98b2e568aa48c8b121aa2324a4855a78caa1b7aad2c7f30f55568e428824d00da16aaad0c41708e15156a2a822eab3f1a741288d42801f005c00780a4ab3b0b94a4a559b802e003c05055998eba5182acbc75b28c15656091803d0961564e0d684b701515236017948d00fd564607688711169563e00782b70481563645588b72b17091400282b0ab1310a43a9810b2299561e2098962a3f70f0c8fd454f8a9e56162e18630ab07080ca145389829e4e2296bc1c503d53946102942882c714f472840518136172c307846b0b7a151402884bb02c644b406c92d6a78f1f4c9e3487d82ba21f423447ad8ace1e5c3d6415b8282056aac0ceb1093a418a25fc487097d13462688520aaff105c2e75289837a4a24316557d837a4762a46d48d04290f2e100809b079506cea078464817f17341ec81b70366017c01f80beaaf710742275043aaf6410c3af903caaf71d8c3b09080a73305fc9cc557980aa55de014807eaaeb19ac34c849f0eca1af2ab9c66f2ace24baab8c8e7114955be0d480a09f7b49446304ed79f7a3b5a850c1c9101642848f74d1b8726346a92ac5c124a9369610283b89b47368c6d285faa54f1fdc20981bd23d610d42c592a68a2323e48ce8510aa2f1f6c3eb866722f2545a376c6f10dda0fdaab6c5cd0fd955ae134941aa5e302bc0674fd780c609f40534fcd9f9a3f5c12e8fc29f7b4bc47de82d11de14bc616b82d31dc53b5e7f18ed71f79255e19b8ada87771f4c1dd494f880e54d22e7c34d07fe111a2bec40b1b6914e64a7895711f247c4316862f0b9e15f428645138dba027c29c45118a2614442c392f09ca303fc72881fd0bca17a428d85a703d555a63a294feaacf22944738464aacb00a43359563893a1192ab0c6110f762d32922c411248a46f2aafc40f02f255760de91eaaab70f4c079c0f3038a18aaaacc60125754cfe0ab896283bf104c0ef52718fb24cfa3dcc7b924e1077e8ce90c903bd555e2a186d70e2e1e22aaac5ff0c59554e4b087f0a1e31efc2df90f0a0b3027482c4e5183fa39429c4c5af27111b6e2a886da9d0b043474253e58aba4f922c0c5ff0b014f260c193c8a64b186499255519d1a15caa55d4ab09f14c4e9898840aa9f1e44272878aaa9b1eec2b952f78b264bdaaa5c35b2a211d36209872b2a851886310874caa9305e4a90550f8c5a423ca8745858ea6551a0efc1df03c2177c2c25547884a2102aa2c5291ab94a9e95388d8aa8743248ce88371072177c6d055418e4e53fa900d19d2401259620988d911be25948ce91f1271a1612a9fc3bf0fdd54f635b8dea9daf0b5476b553b8fb61fc2a9cc961054d54de12482a4aa5f54bc8195535856a0d3c17d5533901a203c4b090bb0fb61fbaa98c7f7103554be1698fe6aa5b1e8c8ae552b8ea653faa94ce8d2a3d1dc639587708c3716dc1e1861aaa4f133ca92c2bf0189354644092232192247c6a8552391020652a73d0ad0626) (ReplayFast.packedGroup 6 0x1a64b0c887f059e3af435f86750586009c01780391cde3c5c09180e5259e566c77d81a72c2e098479e46bf8cea21fc16796190586093c35f8027005e3b0473886991cd23af47378123259e3cf477d4e699d8239c434c824f0cea0b3c164828b1e7a39a2760c24f0cea0b3c1648f3f1cea09f47608f510d323cf6b0690ca8d7f3ea443f82c92c321afc32186991e7a3cfc7a8827b04fa0e547ba8e750f523e0a79ec6bf0d32190c7d496191ce23cf414482791eaa0e543d48f5c9e7b586435f86990d2e3cf235fc67529e6093c33a86be9e7b3cec1868f4a9ce33cf473882791cdd3cf6140828b1e753c6e33a95669dff00f409192ce9d830b0c79f8ec31dfe0104b124e69858639bc73a8e631cd2011c8a24e73893a00bcab9495b807219d477e87af109a23b437f864311d724e435c47a98cea00bc13b846511d623b44ad89390f521bfc360487f9ece39cc7b4867510fe124cb0c8ec11e793bf601c91289d833dbc1c980391e3539ceb0c8f3d058643647b08f651dfa39cc13e8ec11e9d3bf67b08efd1ec93d86b0c8f3d07123d9a77ed6191e7a0b0c86c824f10fe124c77e8f4f04f209fc7b08f6b0ece3d9c360839312723c6c42e818b01053bf6b0c8f3d1d830ea47b183811ecd21feb0c8f3d10fe3b0413c82891e9e3d9477e8f692aca013c34895a52a3e11e2ad2c38707523d8a77ec87f2c323cf4760828d1ed609e47a786991dfa19ac1278e73093a1afc49a88e729ad3dbe1c983951e363dbcaff91289d83586479e86fb058643647b486751d823dac3428d130482581c02583951e363dbcaff91089d83586479e8ec12acb0e4c7b34ec19dfa39ccb0c8f3d058643647b4849d005e19d443f86fb1e365694b038ec12aca43647b495ff872a3dbc2b39622ab4b43647b4867525fe3dbc2b391292c463d9a43fd6191e7a3d9c1c9887eaac75814a6bc02f2ac521feb0c8f3d0df65804aff80471ece0e547b786731dfa39cc78d802b2c263da4a6b856507020e247b18f6502821e5c0c5815d2b4a21fab09d6191e7a3d9c1ca8f6f0ce6159cb099623a2020e047b15613ac323cf47b3839522123dba77ed6191e7a1bec1618041292a3dac33596132c023d84aff87671ece588c127827d1e9e1a6435d893321f6512c77e9625821a4b3ab11c2c3072a3dbc86c8f6907020e4c7b18f1b0ace44048845613ac323cf416194951ed619ac02086fb1b1e0a2c34786911ede3da4b1096071d820e041c99612ac43048cb0fc00f01c95876030819f014150c612b869900b650c2733c69900b6399a5d9c2831765586e34c80571ccd35660a08d58a28b02dc8a25619859a3dc2b0bcf43059a3d92b03d6071d915396a728fa6ac2b1a6473356139e363d8c2b39101127d363e0208d8eac233dc41658f4cac1f3d9c1658f44ac1b50bc35f560b90ae582687d892e961f1a6458756079f4e0b3c7b35605a9e21b02b01c93711615806b0082d5059e3d82b00cf6d058e3dfaaffcec31d9e0b2476041b7813206daafec43311ba488c8fd54db837a1804a6d55fba1b215e2afcc34b05e957de2099542a58b4b1410a55f58426083c0bf92e4abe7103c1e1939aaa53188c2ae880b0c1e17ec26785bf0fb247bca7b95290d5648c42d541b78b9a06daa81d503269506de1ed81b6abe31d743b38e468ad7055c2b548258c2215743dd9407118e2092a75c413252d4e860fd95d6a5f71f6497d50c1840e43029bdc6830af14b9e1f692e6a65708cc9bd496d8c0a53aa483c9070bbe25b2989d3a126250f261e4932aabdf1f0ca8f55ed8c1614cc27c41d18c0a055c0e855eb8dba574a89bc7d9226d57a69289204992b06f42c041a38b8e183431887bb280e068cab687eb0fb61a0c2728c9483db07240bf81f503d9579e37d9530abcb17341e981b49bab05fc0fa8dd4abc71f2cab655e182fe108c972555b8b9a556aaefc1bd0826075444490c9233a076c2c58958abbb02540da55db8f864952aecc0990369575e07e8e6088df17dc2f4854508de037c27c409388de024c25d55d5899642b424284f9021a12eaae9c5c90981558e3379562ab9f0724405842707ed562e34e86e92b15167e87d90e52196190415744ab8b3e164c2d385990d4e0a6425586deab8b0a5c36f4e67848a50bc35d482b805e399a38cc7191055210e214810b108617d42fc85210b4e07ca0d1d19503463182ac4d38f05ea063aa90c4e5104d0a9615382a5046e091c97655198f7a4c2a8e8d1d122b5326e6148c9b17a1543e01994fb8dce02c406994a7a1d20ac29d5c22304420fea9c9c94b031e2b6419c8afca12306048ab40cb85ae19dc06550738c9a529a50dc17d143541be35286a709523f8e2df84789f973f2c84890650eb2419a7e5d06920de1d94839455b9f964e4c2ad90069f973f3c7f182c91f954cc62df86112b794bbe8298fe704a6400a0f5c1c703d54af60bc81bd2a411f16135825f1f891c4638887c4a4d707d495e4df38c261c8c9814c978c02456258ac66721761ed41bb8c8c96270a14a3b4b0fa9e21afa57cc67705ae506a56dc1ff27552b362db918295770ff4552c417266118ce30586329333181ca7d480995762a944cb8b0f0b6e202457c9187162a0f344cc87eb0f461ef4589948125de24724cccabb154a265c587880915f20f341fe9187162a26641f98acd08320724a8c8adb078a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a744984f27879a1142791d0490752414a0dbc17f036d3c86294872b2a053c7e9a8897a9e3b07f4aeb4f1988463eba65ccb2704062aca614c60d185132c693e887e9853171490f4bd1880a47225b3c5490e812bc6085917e9477094c8104a3982e6197a43fc87f196228ec6148a3916ce0fcc8b18cb8947728e45b38af117a23c640fe81fb1962063c78f8bd114722d9c5788f1903f6063c1e181fd19623c7465c842714753c7e1e191d09e3b28e45b38f1b8786485278cd5d715e13c5e3e18578947328e45784ed1a162073a64fc16b0af128e65e88ed1185221fc6588601193e063c51c891b251a461c65c4ed1993e4e640c74cababee471264fc87f1da232c251cc87f196228e484792bb195616d40288c9e9da33b446148efd82fe07d49094ed197a206f420791d9111e32aa64dc17926760eea218c411251a0f0c218487fa4662f4464d818f15e2080c43f4ec78b8a37ba731cec71a8d326e919820715e121fe5b383c310fd32262e281ff22a521fe77e887f1f3a2bc40fe8c29037a3b449cd91f7195616e4304854f193d21fe0c483d11e2e10ac7318c9b10fe322278bd23303fa2bc277ec14f02ae32ac77dc7c318c13b4620692fb19723b4420692fb197248cc0ff8411031d3b4620a8c28947728ec614862503123b441f98cb89da3461c1064a3b8c4a062451d8a3903f607240c78bd1227205c42088b6512d632e4655814f2a513b36a98931712cd3b1e899941e9cc7398c5e84ec58c163942760c21f043a0a7a75fc3c3231107760de8ca922aa077275cc7db0d8a1fc274ad1f903213a061ad957a9cff200488e4e7d8f7a4d9273cd1f924b539de00d8023030e43aa73acff904d23fba738c7c51d2920f63ec90a7267a20f239ec60f0e7939bea0387bb0c223a1c9704639840618e2736c605267d398e5b38c292be632aa43fd1952416154a43ed22523f51ea633f87770e491b0602a849d00fe4e9c36042b38166141cac882b2815b58647a6887d015a21fc16782c91cda1ea47bc8ecd05860e546b987ea8f5339b443e887f059e0b24b0c82c321b20e4c1ca83810f523b0c7ba8f831e3a3dcc2738f7b1cc63df413f8e6e9cc7093c3b28e631cea09f4737c3a91ea11ea6161838121b20b3c13c87a91cde139c7638ec507523afa737cf951f1a0ea47ac47a98586436413c828d07021ea47c78f9707523d6a3d4c2c321b209e43488d8f0702093c1ca83930eca1ea47388f191eba3d4c731c49f0d823b0449947a9849e398c73c87a91ced398e73195749cdb21f4056887f05921bec16196071f423ddc7c9869121b2363c127828d04f239ec7d28f5700ae139c7d1849f2aea24e442e83a91f120e147918081831600ac040487d815a21fc1649619058621f47a28fa11eee0a2486c41ad835a4fd24adc69912b539a634b86bd1cc75824499495b8d7a50bc86548eb8eb61a7428380ed0e66235c43940adac323ea4056887d87123d3235fc78702560dba056d6191e9a1afc0568fa911d60e4c1ca8fb91f2e00bc793818b10fa0e047c7487d8ace19d443e48eb8d7e00bc7d4867510fe0b3c164839312b63b1c75c818b072a0e0476888eb1d89256e1618393005e19d46898395051a0e047ba8f1d1f063dcc0c588eb8ace21f60a0887c8d7f02b47d4887f059e0b2416186bf11d639d47318d731cfd23ae1619495072a3ee41c983811e4e256c7c746bfac323d3214ac9130e65066e3f19090815b3ea443f82cf0dce0b24b0c82c30336124c24e8497015a1afc1c48f3f1d7a39bc4758295007a587a056c3931e7e3af473788eb008a039496780ad001e3bec1278e7100b61a641228d8d914a322e87682b28d7f066c24e84931f5221fc16782c92c321afc78b8e6d1e423ae478e828b0082048c052838100c63c7c1d48f188f530ea473846bfac3221fc35f819b05860b3c75e8497093a0b2479f88eb1cde124c35a803d01ca005c0518c8b284d1afe0cd849d09263ea443f82cf05920b0c1ca86bf1f063a04768828b0082588235fc5671f520e0401c819b092e1274249867510fe0b3c3d48d8d0d7e3b126c6c04711d6256c73b828b014a02a40c091d692b7159c01c86750d7d23ae091812b1cf91ea62b380390cea21fc1648f730d7f4404234419b9f5221fc164961903363cfc1ca83931f06256c78e419b8d7e3ea443f86e704320b0c0cd8d8d008e4bfc120839307020e2432687a928d223ac7348f9107523e6a734c67508aa256c78f8f210f2e1a6413090fc8f53066c7d486bf1b1a0e241c0839325fe39a473c87a91d0139a60cd8fa90d7e36341c992ff1cd239cc4754e698d7e066c6c692ff1f520e041c483091cd23eb47c883a71f3539a635f819b1b1a4bfc7d4839307020e2473486750f523bf47c388e51d83221c6ac4e699e521ea47904d8d90fe3ea40cd82cf07260e5475c895b1da11ea64ad8e6d1e3e1e5c3d448eb9e32256c7ae419bac321afc43f82cf1d7a39a479d8d8d1b1619d41868f4b11d61194013802f007239bc78b812300c634fc052819b0b964fd2475c6970eb223b44754e69ac3239a47398e6e9cd339a434c961910fe0b3c75e86bf0d6a3ea433a82c3024600f47608f431dfe3bec072959b1e36069c78b4f1b80b602cc12184550432119447290fb108a432c0a0837b1e813b061678ebd007a1a6416182611e36432c9678efa9cd3) (ReplayFast.packedGroup 6 0x18a448d874d22c226aa38cc613002a007c6c8871901c9277628489db1346187432e8659230e471c20089ab13421d547b749db8a12275c4c589db22c626aa4edd21712f645dc954898693af142430e845d0abe375c4d189d7130616dc4ed89932902246c8ce918713561fdc20c83fd0faa552c4d049db88ba157c6eb89d7130616dc4d184592902247c911817523f60f0c0a78a6b1012496c4c349d7934611645178de11356264c3e98411230616bc7b08808937b0ff4aa545ad8d6e16b230bc5251b4514268b186250c3a29b430b85091ed227d420a87d3137a1fdc9a185b513ad26f63128a6d1a3e2772284c6170c4a29b48b1861d0a1226f45888a94937b06f420a8e3d251a0fcc8ec85b5123629844de45098c2e06f43128a6d22c6142430e865d0cb227b43aa91a9037a196400d8a65152618b40bc891b123a4a248649173234a039c84992d114be10341ac8331065e093415a8a3f1332276c93c8201029e42324f6c1bd0c4a29b48dd8a650c5a276c48d90c921264b441ae8a5f081a113a30bc62514da458c284861d0c2e273c50b87d313da27f46cb87f71b26283c533854b06da27fc23e85b50a4a4c749a18e4312361034485844f02ea26c26c9c72b25f225ec8f8915b0c4e26c46c989fe9b2f2c4450949ed8fa61894536841113da364c4ff847d0b6a149498e91831236284c47c919d1b2e37b45074a6381c2100c99549ed939e26c4774817507862d9450249db94ca285c4e68f6b296e3cd2227c20107b2113a284c5092bad275e4ed85b71b2626b2284c45d0abe375c0e486250c3a07d40fd8f870a121f64405842723de3d7c393860f2272165c0b889d713da27244f88a7914b70f0c5b249ed8c4a29b452d8f6913da14e46ae949f13a9296e7ca891f1242488c4a98a5b138a5514a4f89b294b716dc52d95451e2e29da52dc5b723f6055ca4f8a3293af275c4dd8a5b14ae292c29481571bf62d9429c87a3077e51e43f7818f0d6a1bfc3b645099f0e07ec0fa862514da11742af8dd70c3a197432c875514c6275c4dd8a5b14be295c7ca85b70fee14a42844a6388ba157c6eb81f51f1e396454789c913e214a4395915b210e246c2a288f9233a298c6ee85db235939667c7862503ea29b43fb8f911ed226b44f6862d0b6e1426395897912363964288850926213e467c781f50c4a29b4a858f949f1f07d43128a6d14ca27d44e68f6b0c5a21f62db887c9f0f4dc42a5845903f607d43128a6d08ba157c6eb861d1f0e297c4eb89bb14b61fdc7ca891d22e6469440d86fb294213dc063860f039e055c5254f87a6e211640fa862514da11742af8dd70c3a3e3ca508f870df63e447ca891d123e45cc8d292231f2e54c440d89cd1ed649e27cbc9c914f216dc78b4f95a2b626f27c8c62514da27c47b489f52aaa23f63fb88fc9f1f4dc40fa862514da11742af8dd7018e3e447c789f12b9227d27c8c9c9137a542c4e64f8fa2b624748b981cf029e055c7b595ef2b9229e24a7c0e10e46253a56dc1c915b53e3630092569f13465c40d4f8788b211743078db28c23184422c93069f0714a44d04f7b83ea05fc9204f79a32e54c27bac2c71da53dce80b9033059241d27b7c72b20ed3dae22c814f02ae29ac53e4a658a4a14a45328a6715253da6292852913b6299c4f64f67879a113a740c1f71d0129b653689e90c0e18145104a619b261164530940714c529b62ff8a6c98b317141038c589ecb502c4c34f63819e3d6e87494669b9b4da44f64cb7a6d22a4a537d369138906de0fa81b6937b4c7431689bd0a4614a465b89c494db18042fe89dc94d34da44d04a678aa232da523cfb11f75288622c8a89280e29ca4eec459002a008c00f801b010a501c4f849bf878e51ea4cac4590f971f0c6d8461d8f96277430e899514de17143ec8a20932b27744df8994940318344028f5e937f1f2c4df8f5b2b92291a4eec7cb137e3d6c5238a690b6e373453789dd193e29b24eecdcd14de1f2c4df8f5b148e29a42db89dd22b653ac48f8a01244620147af861114ce3c5e0ab91fa9b9b29a43e589bf25fa28046e68a6d22be4f7c4ee4dcd940227743e589bf0b6e520448e917308b232a40a7815714ce29ae2df8f16944347cc73b4995a4fa29b23e5c7cb14d228841018994944327745358a01144229bc3e58a691eb6291c954889712fa46f48d58a6c94d71f2c8ea8a6894432884517c17f1b9928867ad8a4713ba280438f90c911b222448d28179081e1f646b683d314da55b43d18f6314d6557440b94df254a0cd437d8a2f27f228827b1c7cb25ba29a264fc41127651f2e2e68f5b148e2774300845d0abe3d8c500862302fe37348758a6f0f96104464f8a670b5e4ecc6eb8a6c993f3d6c523841108b2501c53691990f46327a7b1cf5b148e277422c81bd081e47645338f618f86327a7afc62303924d6264fc5c1193d3d76a728f449eb70ff44ee83cd1eb63784500918714de3ba4533934914d208148e64f5b87fa27747748a67002a008c4df816f02ae3cca774c459244d3b7e7c2825d1ebd3b5676a8edf059a3ba27acc715245923ae37188ea9eab219c43880cf000203aa7a9c6ef23f93d4685b85cb25713d3e18d84489e970b6c6c74f278dce3892204c4091e4d3d0e1c887e89cdf39bc7a0c459280d3cf6a40857f12b139be2df8e6e9e774a849424f29842e)) (q (ReplayFast.packedGroup 6 0x191c1b948b3858e02c41ca8e570c7f3564117c8cb11660aaa004c3bf058e02c415480c70bde15742f18d091162439486a88bd045e002431f8d7d1a3235d41ca8d8700ea0ea46c08d7721ce500c256827f1e7213f268cc03304ca08a231fc8c921aa0b1c0588219006205046ac8373075218fc32482310016014c19f824f28ee190e6ef8de5072a36ba004c2c70162342487288bd045e190c45888c921aa1ba410c80091b0638a4724803102820e541b98dc70c7e0994745464384e6515a004c7971ab20dcc6c1800904e61d8434b866d24a508be6c480b1058e342445889371192435410c8031028235641b983a9078218fc3248643045e002c029910f1ba2346471483951c913466794827f1a313ca6a3b8d199bbe0e546f24d11818e178c22f85ef09fd01d622f80c70bde178c03a84fe8d2b0f0c03d40759be20b1c7c8867908aa02c410e855d0b3a163c7b48075049e09fc11986951a32053c2b381b516c2062c68883c30771346613f824f1be20b1c0588d190726361468783eb1aed346613f824f1be20b1c0588e2f0dd2342445b8f951a1e34641c28f290f2e34827cac2c701620fac6ef46959a46386c1f58dda80eb08747b48df1058e3e4403a8f391c223e4410e8f691be201d41638f391f2a225401a86949f2b09c46934f3987260bc46bd8d0f04e2225203ac2c7006a1154058855d0b3a163c0a78567036a3ce41c082f116c2225403a8271078e0ee468840758432348c7008e1b00ea0504adb8d089e73053c2c7859d036a15747088d271e7209c45a94f919be20874a4a82c31f223e547b48f970162442447290e51a1238ba7cbcf95292a3e4414980351be21a56058821d1ed20b0c33c84550d0a08642b0855f1afa38bc1c286e91c060ac43cb88b121b624b4232869509263d6436f4f959f2252541618df11f2a38446be83851c0651ac1d48dde9f2b38ac2b380b1127e239487294669f23525422f80c70bde178c17884fe9f1f0104147956e9f0f0e243f74f8391da250c49c94130d793e06a7886bc9d6721747594f7f8d1e1fba7bec67104ae1a6435e4f6f8ec60d0a7b5c67f0f021b7a7b4c6a30ac2157c33f93349ecb015403f4f5fa8261aea50cc5ef0aba178c50c4f399afa062c6934f358d3a5134774d4d50e653af6454887101d93a968168ee3059e401a74fc2d105aa372274dc43722ca20da1f5c6e91a8e43bc15843e987d60fa2475c05b015e23aa74bc14902dd3a4e24b8a6e92cb104c4b247af80721eba73ac5a92b51032e01980ca9cb3109c8504a6f807629ba728c02928b107862d781e09c87181ca9847b9811a41f22b5c5b30ad51d1e3a387b89bf719d4ad64ded85a255aa65bc67d196d37361648d369b5b0b9488947a98dd61ea2415c073105525b62d9896c9b470a6cac94d9980823f5a6cbcdad010935ce1758d729a4b0bcc6924d938c1e43c23a3cd99010918863a386208e77202c39d4d9182f24f1a6a6c5b529b134ee04e93d0996f00ec2344cb58fb61aa4a134c9b82f20772632c03d259d2a5601e80bb1a752a3e1ca95fa94df19f49d6821494d319dc7454a6785a60b5475e4a658c1e53da530d1530aa9213633c884c947f28fc530909f04e609c474b4a61947e3a4c7f782751ff128fe51f8a6104b609747524a61947e3a6c1319020947f0964130825f1d3d28ee51f8a3b1f9a09641308fd0947f28fc73a826504da3fca51fcfc31f8209cc7e34a3b84a2095c51d4a278cee507a512cf81144a1d743b08fb4944b3dfc3ac8f7c94033bdc84282d71fd127fe745863b289527b6249849093af32d430585411a99270e63285a923dd26b61a593f890871d4c421499781324c7a4c1c4290ea6042c989497f8b4a574a3a6c2330c3b0f3c14e4575879e5762284c72b0371114e8fa83990ae907860ab8a2682a711f4a74408593860214284861d0cba19649b491630eaa285c4e793691316283c395940b002a008c4d889950e9a2812042c08502a607848b18a5e83c3461c0a985090c1643044d541538a12182c28485c50c6215240a980851325054e28490c1132a265c28490c1130e00542848e51004626540b790c11062187432e86591306055c53493690e561d5479c4085a2c6142430e80850e3e432444b88d912fa054c30391bd22b2053c7b589cd196e103c95289ab144a080c8464153a6d2054c93e8a9482a71c7c44b897d081e1f4c93e939f151d0216284808524fa27c2042c9f5010a3d942844085a37a25f4470897b22ee25dc911840f02f2142430e8453002a008c00f801b135a25fc4ca83c3256a02140f08c9b086e17640e185b301d24c948fd819508fa096c0a945098a12275c546842513d927f619d955e93db14244eb92fb1519275e28489c3141227a40de91a90a122c4454449c38a12270c4ce89d7246627b44fe936925fa2a4a4fec1f914de37344ca83c302ea4da453b925b110246748de8a01151d27b64eb89c30c3a197432c875725fa1d544d5872b0822108c83d49a1934210e24eec5b313b70f0c91591fa93af270c4eb8c891325275e284899d138714244e18f1d2742293a4e1c50913ae11742af95d703fa07d44e18dd72b922a224ebc50922c63c7454649a1a6ea23723a6c16f02ae3ce238cc3fd2a2118a6afa8e608a13187422c850913ae262c4ed89a3280e20242fe85af13ba264c38c8f831342) (q (ReplayFast.packedGroup 6 0x2bc11085610abe1a0c33386f11d3e033a004c67b043619b421d80071be2343c00482d106720c5c6e382731b720bc41c68db71b9e07a43cb8d531b96018c127824d0c9a356446688cf12021fcc22087ab1b8511062ae804308f2124c257852f1b89002610d867b0cda00c40038df1088209941348e1706f60e34704800929163922220cd0f1b8e362c1398db9088206a42f9859d0bc60c5c18a81f30412083409787368cf7086c33d86a91a2336f41348e289a1f343c13482671a55343e68a82751b8d19ee10d824f049a018c33d8dbc91672f4c20a8ba08cf7099c693421b849e19eca3480071be219ec443824f0436349c17090d91a2234a210dc8b3000e37c433d88870cda093c138827504360b841c490d91a22385210dc031018e38ac7188e111c520df418b84fd1c063594713821b028202bc02a84550ace2114472893e91670e541c88d2704e2384227ec5ef0aba178c87384ad09f9221e11085610abe1bc434586668cf71aa433d827104ea385c1c48e288cf71aa433d8d2b04e6014a33dc64d049e001c6f882210abe158c02080631bea0902336c0071be219b4127867b1a1e09c46bd83891af919ee11080c70bde157c2b185e30082018c01282b72b1e436434584fe8cdb15741178d7505a209a41338d831a1e0c5ca018d4f1b0202bc33e867b0461191e37892948877001c6f8866d087635d43238251110d191e336822f087635d416886471a9e08a444f886725e1221e18c8d768c8f001c18f8df08877001c6f8831f0875190e12886428c7f0974a1f443b8cda08bc32380071be210ec31f888711663742465c05b042e43ec4228645289522ce16182510452227c43392f11aca0dec6af83b31165221e1618db91ac2384412880af00b60b9c1148e191132226c065886b117e03ac8b5833e8c7f10ec161866d045e001c6f8863f05ce0c646d78d571bc602bc492867b913e219c067443b800e37c421d866d045e191c0038df11c3e088406385ef0aba178c33d825104b609746e38d151ed2500c27f467b8dee088433d80c70bde15842af85e3110e232c6e386a31ed2199c34184fe9197016c05782d10452225444c889f07ae21ac433818f01d645ac89348879aa60b441e888948cf71a6433d837b071a221c6a98d5f1ade0b44a45822891670c746b4488783d21a64a2588a5113637b46db83b3063a370233dcdbd1aca0b441149133289519b60038df1063a19b41c4837d000e37c418c867a8f730974a31943e8cf7380c71183b31bbd19b60038df10c8e19b47098e1107c20c6470083b31bb519b6003831d1be1191e0038df1063a001c6f8843b07520eb471183e11c0918fe18c8dde88770c646f343dd85a236f21c0c403031d0bc61c0837b1b710026a4e82310cf63922003c0091c6a0e041bd80071ba2387c1638d19113243947938e52845f00cc0188d74800f002471a837b0706088c003859b0b1e18fa0f4c6710cda373a0aec349118201d649b86ba80130024707400780120b1c058855d0b3a0bc4117807507020e241ca8e0b1af237647008e0d0dd23424018869d04b222c41f5911b109621ec6908d5f075a511c70280071b2a10ec08a81e9041206240ae85671c0e439ca0190b90c8e225203ac0091c0608bc178838706fa0b1c05882a90aba377c7178e311c22096446583eb1c52349c03a94031c4d08be17880090f720f746de82f100121ee41ee822f04a2377a117c2c7016208bca1547b9858e02c47058dd91b6e34241288d1687bb0dec3dc8db91b5e0eb41ee8dc08f730b1c01986e11132346411482511bb51b8616380b1110d0bc600482c701620bc46be8d791b0a22cc1c08d091a4635d2178c009058e02c401882f10dc20df41bf837b1c5e36f47188d090cf651b2370c00900620bc416380b10dc21ee46bf83831cae38746a28dce9aff0b1c0588e2f1c2236f46a2cd091a4744d468c47b9870e0e0471846e1801200c4178821f055215842af8d230dc20e0471486a904fe1a1403a8d450cce389c38790d88dc3348c01882c701621b8468488b121aa35fc3dc8db89aff0b1c68c8dd08dc3087c16380b10ac2157c70d8dcb1c8e3464354889921ca0ac437086e70cce19fc7274d238f46166c2c792d4919719b47178e111a12580c69142f1858e02c41548e0b1c06342445890d5126e23247008d191b6e0e5470682f11c121a5c33688ca85e30e54706821f0d5209fc34280751a8a381c17890d89a471a5c465c273221d23261c4838d1b6e1ee470648b380120b1c0588d791b0a35ec684837d06fe22c46ba8d8721aa51923dcc67b04611eae2b387aa8c931ee40124647847a1c9c10e82a90b32166c3598e3505e23512321c25d1b8d18fe7b487ee80130b1c05880090c86191c3248d7b1c220e5431f8e1c8c930e241c88d7d0c7e38c2323cdb91b7a35d41c682ab1b9e22c44648d588c87002416380b1044a00cc32381410c8635ea323d48929220ac2321c2c7016235f46ba838d0066361c33d8231045f221c44c40539a460e246934009858e02c41548219018e17cc2f7855f0ac6002444388991a3222cc0188141045e35641b986490c8e0ea41d382b11162002c0298643043e1ab4192824d018a0c8c01282371b8122ce00483a9074e35dc1918d7e910f4394155400980120b1c0588d851c5e05044598dcb1a32226487288870562) (ReplayFast.packedGroup 6 0x106c5b78b530392108c89c85970b522de45c8898323de4dc45c18727171a14a429c8d5d16c236e620182b52b9d2de65b787d308221fdc8cc91b50f46462a5a9cb2f16de1804312820d16861c7c20781bd29b645ac44890c9066a0f048b9891b16a60754aac9555018e16d42918b79278a202220dcb8f165e106c5c68dc3165e2d0c6dc8dc48837106c5a18dc387fa370a20dd1bb083537168c38b909b873ea46e0c1fb101136de1e18db69b731f4c71e81b90b6a1c9c3958b7928ba2e0a6dbc4110b6e10cc6db95ba8843108497d4db78ba24b6a695c6d7013634aa0f4c97d03d136ce21a91b711ba162c2bf92b09b5f081c8ca4da181124ca26cac7f71b173e248e045d5a46a175498845ad8b7201e42d64cb7a58a32da6c4c2210446447a6c3c74501fe4d7a6c2ceb11fce09bc8384d839dea41d416790169b0324341b59315027935fe26580fa9a1f343c8058ed505963f626becdbb065135ee02b8699275135e6885943e921b11744864d778bca17a40624d759dbe3eea6b7c49d0f5935a651d90329acb09fc6b04a3b9476405a6b0c6a900d10cae533832a84cb09947ed8fd304e23a3a132cd611d4e09947504d6184d6408a6afc0ed10e2230a6acc63d0e65355e80b94352065146622d845d0a3202126a9c2911a25353e1ba91188a7f116c22e80850a7e4c32363c73f0d8e1e426a2c3cd268934be63d8c15177a4e6c5aa4d2d8f1e1a8c3c942b38dd20aca486c45b121a0212533c745010a34720e8c1bd02e639e40e84a3b858e3bd24accea512b228ec1638ef09477404c4acc2d505923b82486c53f0a35229e2e68eb922f2545cab641ef820607ba416c82d14ce3d241688ece905b3cfca6e8ec2817f107405f47df8d621a9c51d474f8e9e1f7caa347d1900a184c41647cd900a101497647a186ee1e82372c60f0b7e47d22c1d5e50242475a0f4c41312b21f343e885830fee186430381bd1bf24a9c0f495df112246944868e430dca19cc16a88a683d306f40f440bf83ee05fc05f92aa9a57172c94d47fba4f2206a2f0c7fb0bc2206a694c4112709349e0da8d23835e05fc1074d21a5f249ec3b64d1988164e421fdc80b07f5345e21a88d911be34568ce91f11e79343e76a82cf05ae3f22685c3cf2bb932e62e487d9214924fe20c891187fa112a467c5cd07a64aca464c75928c1228e33a803508c9221e3ac92ea907f01ec4518d46904719c41378e8a8fe70b2c6de47ad84c61b023d5c0b104aa0b2c1f547378f621e82360c029229512a634184a91fc616aa33dc3790f4119b60568ecf1eda0b2c7a446478b7e16aa321c685051a1b7a2c7c61309f114be12a948c89fb021441f875489870b246e691e706851106292951a8877048422643dd83f250a21d9c307202d0e361068fa887130ecc824437b864a400a173c7f1284e1714106422f8d16130a116c09906aa0a9a065d40b22c62bcc06587a3196246e406587a3196246bc30187c3179508a61e990528197032c44a83c12466062410181f9197245ac563421ba2c62f4a0f4c4131b422562065c1e901960f6c0678ab283d30f6c06580cf23aa08b46588ac7037a46a457940cf84064152065d1d5029e48cc1018ab31962181c8ac940b158d014e21184c680130f447db40079c6a0024029822f0196033c21d80071be20e241bd8d8903d20b9c3788229113e23b410d8e5f080a1c9434491091c81086e411909c83d3396c11488a1122a07a410d8e4a83d31b240f4437b88760024029822f0196033c11488a1128a0dea1c4c00900a608bc06580cf045222844a2843b000e37c444a82e706f7396c72982f18cee566210dc6712221033e0298dd08197014c1688dd080a710ec0038df10b32166c02980cb05e20dec067821a86f70bc40658053001210ec0038df10b32166c067837a85e3032c02980090876001c6f882f1112a0b941bdce2b1c5e38a4af886e30d2e19ac97486ba85e316642cd82c3043643646be8e2f1c521a2c4438e2700621d8412086b300820c5c69386c11ac90b8687f834284370b5471540cfa79e221a065c58f00a60e542cd8f8680a7031c2f785e300a613f427f4053800e37c406385ef0bc6221c17280530d921e0486c84f880a7001c6f88dad080a38d2004c0071be2093c004825904b6014c06782e50195033e00482511ba1014e067800904b6094412c843b0aba014c6ba86431b72372c68a8dc92806370c33a95991282436c8848dcf071a36f2029c00904ba096c12c82170876001c6f880c700a6086c6be8e111c5638bc714837d07221b8c34e84fd1c0638c471387970ce6159c22a891111da24fa10dc2e10712525470b40cf8012096416a80cf1d3e38ac1c48e18819f0b0c004825b04a2096412780071be21574065822f1aea190c6dc8d1507ba0dec1c68db71b9e500c33f86f1018e17bc2ae85e31b861eb42b38811101236cc39240cba7ee014a004cde7049e10ec0038df10cda086c33d8009062e1aa40f48e9f019e0994133946b1a5e342c69680af124a1d740658899113621ac45f850101d645ac1a240cf8d5207a474f8317006215746e58d53019e250c44f88cd1b921d7437184411b86500c68a82711b720bc41c688c91ab2373a220c6750e0507a611085610abe191a067c0af006208842b0855f10ce23b40f48dc32212033c6e78e9f0d0e1bc433341e990ce)))) (q (q (ReplayFast.packedGroup 6 0xf3c10180cf013234cca518161216a529253dc2b506aa41fc1e78403108129de213862894eb0f0c8b540938a8a072489c80f70b2e169c049923091ef572467d485588de44822d6c5ad00f2215447b43bd988a0ef467c4a33856a0dd442049e5829e25aa4f0c5f50bee0fd2420c2331a6652a22c4c5f510510b9e17385892465113e2278b8e8bab17d42fb937e8b130b9c10388088b0f1fdc25dc5b908fa1cac3e985d4889f46ec5c843fb8d461fc21ded1bb19f50b9e17383fd1f510b9e6e0809f230e33ec04f82e7162233e2173c09f188a46ec5fc4243a06610fc82d40ab8bce17d427c409f8156027c1218a331751090e404844f17b2103c0bc84bb17f60b9c5ff84250fb22104a95915f0e4e2fbc5fe85292aaa14e448d9545219248f447c8bcb299a424c15a834f01ce06ec2ee83fb065214341b882430b0e0ef2173cbd917f6103c0ec928d11b2246c9528d4d17762f941ed80990dba15147a895d30b4a0b9a25dc0f713c227948b1854b2ad20d745ff8bef251a246c83f8bd1247e2ff42ff87f7263a16245f280e70dae3274ae980df2259113e40481cd882e113a07bc0d9099e073407a9524813f02ac07b84bb013e28cc6188c471012180453a891b124e24848ce88e112a629dc62491bd189654ac61f85290e9e281450185cd07a61f64aa387270e9235748ee8c230fba1fbc20182b501c20d3c8ef868505e929de4a78c2329be10446b68c4a94eb189c3168c3b0a52478c61f497f86a2042c0428423080625fca5d810294931c1cada497f88061c6c071925e813f458c5e88a49146618046248c4b237a0f4c20887f7236a25ec9d983c123e216d4609862d18761b6429191cf013e25fa524cc3114673bf44044a31a2ca537a4f1c6d3162921de2a1809f2bd51f4664888de8a231a147bf44bb815603dc28887d122c61804207871f2192246caac862d0b6a21dc25d8cff19da45642948809029e478c67248778e3e22448b9907f07a606f4300895f086610d40ea880907820cd40639569010a21dc36c8099045a32741518237278121de63f8c9519011f468b088050c2617340de8601081e257c5e883d3080a1ef43e893030e3a1c2c43b94df086629d453b83c1244231f43f787a112c121de3008a31146632b42bb922127c257042da8c988a2306f443b91630a2121de43b916119ad21de30087d327c206e42da8727197a555ca2e8cd30e56331a3e8c7bd0fa1144666b91a919a9111e1078fa881ef03dc05543cb8a42021207bcde107b2461c5888511189634040de844719fe0ff483f80f712364324968840d2812202207bca7b14fa3534aaa8ced0a4614a44048cf50796132c07b80fb2499144658883d91bc2111c2888c49188e21dc404498381c6530a43bcde10fee0804abf8c231332259c4b7919d23e21f546a68c3f23c630ea288c447162212ea227c359089d12ee30087d327c246ec0dc85b519fa1c9c3958ceb28ba33ca223c3d9269d106e1e3941c838714a4288415f8e1e0ae417d40ab9622106c22385b70c4a057c0e480ab17fa2f64a40891b124246744a991bd17fe109c89c89830b524dc45f791ef17f614a43938d5d1b722f2a055c15f039205d42db86250c02456c48e891f124e469447a922311c2070c21191390b2e16a443b84bb0786065421c8073066a278c0558a4910161d3c4c191ef27560f44042874923ba1f747db91de949333fc9f18cad16f22022055c1c9084644e42d480ab0392108c89c8183030a29ec53e8a48965f03f464e8a4b81b24992524c6d913be0f443d182a7103208dc1ca87f525d9278e19a81c90c4a108c89c8183030a16a42d385971492202c3a7898323de1d0c9d580850e9247743ee91df13c643cc40480e11ac5278e0398c7d00f220244f18ce8949301cc53d8a7d190201e44048ced13c703f498d44bb8392189421191390b52169c2cb8a491496335c3a7898323de4dc4663874919a647743ee91df0976002463544bb8a5216b48be8809197a01cc2a2846d097521de0c181850b4e165c8ad891f244624748d2891b233a18043e991bd0fee20cc393887718d6278c66987d52672331a4f1d52d13bf16a42cb83d10db21fba43bc727149629240ba85b7078a0654404807300f203f4a7f8cbd198e4c6c395835d19a5070e8ad892711c2057c0e48cd50786108c6db8d0110164dc467e93e3288a21fa0afc1750b6e2cbc4ef89e317fa2f645d494810786103c6a8891b2526065462d90c9005607040e194cd02be015443b4b2fa2b6246c864919d165e2e0c6e18b8c96f3100c5bc4dc3a2b6246c864871f22c6335a5c6d16318952e0e1f991bd18612cbe624871f19a9111e20d8447165e370c5d44b618a422d4e2d392e4965f0fcc8c38bfe888f370c22345cf883226f2223c41b16a6173c597935702ea16dc96c80e70b9e0ff46c4841722b6247c911891d234a45cc3129187079a29f467f8b6119020d4c223820b16f232b437f89991952205c3fa814f0f460e7c1d2837506ee08dc9768089048e0a9419883290dee25825bcc2b501c24cda5b0c1750b6e0f140ca880900e601e41ac8ced215a151467a81390a52038480f83391959173e20b915b123a469448d919d0c4a1f4c1f987f710661c9c9ab8c47079a1f544cc8c3f184653fc10585ce96a7312494b918727052cbe8c38c4a883718945978b8f0c02) (q (ReplayFast.packedGroup 6 0x46ec5684add8ff6252c0f48add0c0a4754922833d1bc646ec5624de38676032c4d686fb1d992b760f4894b0ff6458c56e4ddf880608cc15a95f895bb18148ea8ad51bc606f4aaf8891066a0cf419d917315c62bcc0ea82b5080651c240ec60510391fee0f487fb22c62b745904ceb88e226b437683770fb63742376c47106ee0f443764add9556241e20889788ff707a48b187fb163e572455447fb83d21fec3fb95c9082246f44ba897d234a23847218999254a1bec54e89ad15351fee0f491630ff5207640e890712d91bb620189ad0dda33aa3fdcaad02ae16cc3fd89db0df61bfc19e8af3135a2b8a4a5c94b22c607a456e8b1d1296377c8b181e915ba37e2700c1c908464df26fccb190b5e423c71e84110fa6246c569919d273e2c2c6fac10b2bc1377e8b181e912962b748b181e916412b766ef8add11ba46ec5674add8b9a2b726f3c305202d2b763fb88dd133b05fc83f899d133646d4af081030782342c56e4ddf963e377c9088de59636423c48d90c91bc71c7c56a4ddf8b9a10ac1078de308062c6c847892711c2377c9f18af29bc710ac10783d30b9a414c6efc17f20fe269c4d583c115c6342c08195e09bb3084c7d4494b83d2458c4a58dd9164230fe2088c3f037a57cc8ec8b949bb3252c6ec8dddab9246ec67f8c9e9bb3284c56a4d978856084c6ec494b8856084c7d484031b2e0f444a5836f1f09365e21582131b2e37662088f189b2f10ac1098f9d1a3f0f0c5564c1987823062648c3c1236931e634186de98a71fb489287f09507087c10e829c8adb46842b64a7f8cfe2eca511c7d30c324aa40bc90c683d307a4a058a7e91c71f4c0dc8727251a2364208872b254a080c8ac916b029e0efc06781af23ae288c63c808f02fa14f44714a7fa2c607a453f8a8303d232445cc95f31e3a314a648cc9103d133d62d98f1699231f4c78e8c3f037257cc393872b170e0404ae14c3f882225e45a44a839506502c5ce4a83abe63c7462b4a7f83d229fca0591bb1e3a2a0cae48b4695073c7430287f72b9246f48da89750782469459c953113321bec4d68b3a94ff07a4a058f1d22c6365c53f8a832be62e6a541d1630c0a57cc4e5955f22b245ac19a833d0676053c1df8b5b16d20ad4201823310820dd41cd4a7f98aa2d2c3fd86ff185615240708c3e83d3458c0f44a11869e0ad40e480fd1dfa108c6ed909906520fdc197818519221ab485d48979a0e16bc847891b123e4324911871f1e2e315c77e8b9c8bbb537c43f41e9942217740de840f2126476444b8d051a062a0c53f81e88bbb28442ee860519ea376468f81bd2abe46a419e833b150e2a246ee8c849bb306f46118a7b95162a34aaf833d0676321c53d8cb299eb1814215820d1f52100c50984131cda347c589c9fd16c5284e0de8c23081e39b45cb4a11962617745088c4d18aa23746294a118c0a33d42088dd90b5e4ecc8e99281142628441e0833b1832377653d887e9bb3313c5048a07237a1fdc4ba91b5234a0f044cc8c1514f6309267ac3d3142e285462b8c51211e24744939173234a238464c8c1b14f6026461586ff1332205c93c87a3029e45bcaf24b138bba10ac1068fa90856083467f8b13193f2d145a58c9f16912c4e0ab8f2b0716327246ec4112865177677e85dd085623746ed497982ae16cc5bc48dd8c0a05c46ec8b1310262d948e984111735204e40989790b662e522eec5dd039210ac07e842301ee376c2d38c7d010a23742ed87f52756024c9188b7b12f2423c48d891d124e23e48ce917311c23e3464c8cf50fee10443e9939f170d33d60428b8917022d6c6ee809106aa0f4411b8727065e45bc16087b52a7125e64098d07172a104467a48138fee2e5c3fd88131d7d23762158ddb0b4e31f40428185084603f430288dd0f46207448489c7173a2e54049841112f1177621585df0bba2c4c6edc1c9084644e2589c60502e22c4c6ecc3bf078645bc5cd8b990f4646ba589d1b51a0a2d945cd4979a5462dfa2eec0fd08464b942d3818518fa05c42ef85dd0c0a23743d1890916262e745ca8979170d2c4e30281570786463a484c605235e20644b791f11212423c4b68b9691bb16a40b885970fd245bc58983bf07a246d46ec843911ba237c91191f124b6423c5cb4dd9866a533c8794ce5878245aa41dc40310160ad421283f703761c7c6728891066a45cc41d4dd18e4251026e7c3372531372e2ca85a90ae920ee40584250e9e100ca4b82b529760ddc1fb81bb03aa031c6b182f519e608cc41d92e29b93416c21690529a17059c6854dc78c1614cc8c849dd82ae27726e2c33b1eed1c3638689ac9b87181492d91930ad537060968117276d10a62148dc1276202140f74dc18852210c08585a903e135768f784270b524b926a8c4db09d617ea151c1a91f51028e00c821f00260874151829f06d6028a5aac3c116a933fe2d785b3168933d60ab8b7899e71d4c04291de99db053caf24ceb92c20d2cae587ef04924772674c33d15b93396207817923d52e3eaf98b8e993b0f0c7ce4c99878251ea648c34f216a358a63fc0ff29f931f607f926898b7100ca394c3f82ae16cc30291fb0ff6220c37d86c309f6117c2b547fb82ae16cc30291fb110645cc8d287fa987708dca9c4c23881e47625f7c5c5172315248694b8f989a2e0e0ba8a5a96f30f0cafe4a7d8466) (ReplayFast.packedGroup 6 0x11c41a882b51c0252ec1bb85f102064fd40b3823b09a2352c19547cd963217343fb899c854b2bc4042907f03b257844bf82a50b5e1dcc5909481124e238457183c1280a10e23b9d07f07a607240bf85cd0db2342c1ab8ec100a50a961e985cd054918ae77e80a28a17324454d43e78fee3242051c1db26d2076c5e880a28707031ca5041538e5a1cbc49840a3a2c6076c21580a31bb618ac215821329360e0a051c4230856376c31180fd06ba243428587730f461f043da80a3121a169c3028411235e3afc4e38b951a3a16bc940894702a60f9a3b9c5a90b3a165c4ef926d0fd239d436783290662088468e90bb0f411c763d1870b877e45ba051c897085603f4486850b1bb6060c2d3842318fa152c051462b8c0a241c555921d0c560f0436c8a9a8c5716a42cb91af243a1e8ca9f43e796b20cdc43f41538fa618642d381710b2e18142ab8d3b13be2dec3d191af172a2e1c5bf8153211d0e0e0b883831a3e0f9c5ce8b651a0d0e0e0b8838313be1e8c75f8aac89a30ad4201823b05ed028e0b880a309a20eac1c183e689a3169c2cb8d3b13be1e8c484881d2a12204a1c1c3ab07062d94a5f8b68870732cc19b8c8681470d740b880a3205240d41f383a70756406c1c189de87cf10e44d088df172e47c42d7948087570f0c1e08b5a8147169c0b885970aae028c1df83c3085a0f046df8b9717122d6c71d85af290234ec4ef891f17020e0c23e904b075623c2051c90d06ba169c0b8859707ce0cdc2688d3b0db2277c1e880a30f821ed48278d1d072a0cbc15382bf2629142e21184710806088c50844d196b648ec64343e796d248ec65941b98fa606e20f4c7370f7a184c981871d212e1c2c91086cd0fdd076e0ed927d03d1076e0ed81e922c6142c26887bd100a10143e68737082241fc1e9860507ce16bc84791d327c2246c48e83c115a22834507919d22e6305c8d69279029e0e9426acc8f046e03dc01243e7a0fe0f4c01b85cd189a2c5c5428a81037a4a348b591592abe22241e0814f03aa320c1cf83a5018e001c6e58c8f046e1fbc9e092ed004a44844b083e71aee1352285c1db22c607a4268850b171e10445c9957d168d142e2158ddb0392108c2cb85a9082225e45c989c523a6252c1e08b5689a3341458f84d1211e246c86485cd15222a4c1e980f30e3e3152268cd05211e247c9118cf51735101e61594c51965076e0f4927d03b50a9658d8a8b151a18ac62841dba2c607a420387cd0c0a10ac20283d30f7a076c1078f931bca0a942d7908f12362474493919d22e6238471e8411078246b4a6f8ac524f2346456342a5959e557c8ac833b19d2053c9c58aec83b707a420387cd129e0f4c3de9163054a142c40285cd0c0a1dcc2d7908f1236247449390c9233a45cc47084d1082632a494081db029e43cc0b8857489a304043de880509a11cde40287d706ee1cda268c3d30b9a1f4c20891ad250220e4a6f927921e61c9c4fd89f9029e13423b9c1010ee60f4c2e687d32abe45640dc833b21e6053c3938a35146e134604c8dcb0f9e1e843f784d112c11dce61287d30822537c46c919d2a8220e2285d07f080a021428585af211e246c493919d11c226c415a87731c7a1f4c2088c99273e30424d8d19d1c7a1f4c208939f29be3082285c08520fe142c15a834f0ee626c43e9955f03720cf43958c749363305419e83c12039142e28589fd194a14263e985088a17310461287d3082228c49cf42a58f7a41fc1e984051362423c48d891d124e43248b988e113660a944e6850b211a0d540a78dc5195230aa4d9d08f124e238448e9173123643243de907f07a610144d989cd856a142c9c58773029e32a450b49b38a16101496983550e3e30ac61e833b0a5614dc81442a5a11e24844a9892711c2246c864891f0b5e41fc1e984050aae021415282b50a161dce1a7809915062102152c3d3054a142e38f8c9918350a9683f8405100a02641aa8a83010a185438f8c43185614a419d94df27c640a420683af0762047415288f11e121ad42858772936329ec62847cdabc2042c0428107100a108c0e493ab02fe10141e9907f0f7a1f340b383a500825792289c6132405101e0f49163080d134e5c88208880f49f428984d3080e26cc2158213084610442028f9e880f10ac4d8820d080e277430289cd08262c4c4b28434939b33fc5a284112501101e203834f1eed26c62158ddb0b4e277420887d3086a236446f919d23e24e7c8478c7d1709134e19d84d3136226ce4d98aa726922a624d9c60502ae561c6db8ace9363574454e8db715d9134e19d833d13660cd448384110c0a10143de84d3037a45ac8ac91d9077e053c5b1938b16a9134e4d789b116722cec1e88a3309a526ce19d842b039257442118ddb21e6165c2d489071366252e40293ab080a1ef43d083d11425144e4a587fb100a10ac0e484231bb6144c9d585970b5227745cb89cd211e249c4708c9927c62d6c1df84050f7a1e84509c3f70fde0b044b0494b8676144c3fdca1318a22e0c5a54513885657446ed8cb316d205c452d41e983d22b7458e916303d2252c3fd8add0a25288e2d88a228a272c848ea851315a52c16943839a8a27104c2ab87d3251a06e446c87270e564a945858ae10a262c142d88a2308f6378e29992be95bb458c0f4894b0ff62b746f14df986964cda6f1cb1f23aa))) (q (ReplayFast.packedGroup 6 0x642548b47141a2064376814f26f512a62488b41167214a429c94bc892318042df915b123a45cc4a593ab0a2d00662df87d90f861fbcaa387530e921d3c73b87dd0aba002489b896113020064009802123ea061c24884a88b5b142c04985ad111e25e24c0c5e90bce10949d586ec92f310ac106840f037a3ea446d8403162605cc1e19168928f29d45ca48db94ea2e4a467ca75138116b6285888f0b591bb63ee865b99e6551a2d6c50b0ad3024c5a2842b041a313c3038c4d0f8616fc44b83c318a21f642b483d1182a326446d917312961f0c3ee8a09140e00dc3a785168ad3313c3038c4d0f8600dc2df855d0fde3e4c2018c250dfe4f8c7cc88db0c1e233c7a9450b8126028c28543bd813e0ef2285c56922c6027c32d91bb1889109e04f85ad14ea3112049c42724fa028c049842723aa20244bc850b15561f0c4a38c608a174da44bc8809132a17143e18c6102da05943fb81c92b924914285898115520cec54e842300a616a4376499d899625fe211810b16a6146a4bcd1d510121f0c63092fd155a26542e29369029e072458f87c3134e15cc58385b913b62de419e833b081a2b8c6758af2921b16fc3e195e8884f024c0518809121a024c6cb842692d7010c029490d82fe1f0c0b58f6120fe4954af284590bce010c484c1c908464eac263470b8f7649ca28bc55d1b26183c85d95c689ab1f6c91090bb16b9109e05180931012109c4478b1b155a10a68578818884f1f648f784270392202c9d5842b14ee16fc2ae8623085205fc51785ab0d56145c3079550885310ac10984270392202c9d587d923de210c214808509a9024e78e80930146242438548f781fa4ff2385c70b11ed233e8b9894a8e17209446787c30b7e10ac6ed870b0856376c0c2921d138e27244864841869e05941e88233108234cca56494b8bd206eca654947829e162e20883c3298e162a484c0a31212024a486d20701ee4942484c8f70fa610441e190af29c5162e8db84330b1615fc93b490788220f0cae491ff19f123de04f88f719f220145388a7303922f443de955b080a33dc6f98b8b0fa6104465383c302ea4f8c46c923d22e123de04f883114e229ccaad88f71715233e0bf81f502d656fa453c51b0109024e78e8092904b188c0e488051049024e051809326e2196c2df887d8c1e03f407b842306ba24349729099030a21dc012917b165d21de10f82210651024e77e8092903321f48ad46498c02456c95d85b51701024e05180928b5b027c5c54569813e33e2049c42b1bb603dc2cb85a7030a060c63e80850ad2196c04989cb004a0be60b68a648127196c31181c901fa108c2158ddb0b3a06140c185a718fa0be404281710b2e03dc2d690af0c9216dc2dc8a8b012633ba32dc09f19f50be604280f7056a0d3c070832f0652196c6dd86ad004a4c5485e8235027213a417c464993b62de419d842d12d634122d6ccad147a32cc01283c313ca29922b4c42b1bb6169c63e8085030606140b8842301ee03f40e4880b0e9e35749d587490126009426a809f19ee339c5c58cf10786149c2dc85ad18f64c541aa91dd07a21f7461d44d588ea478437243b1a34a579a195c0852781076e582839c820f026c2a895d28147076c9b4832b03b6028c08383b10aea13548dd93491631135630291bb2692104c8ac814f02f215d45448a87037a41fc1e9916b23d60f0419a8c850db2026426a82a6876310442ba83d308560ec4627908f23a6247460c86c30ad10ec61e98605076216bc8d891830f46578a1d8c575085610446278905235e48741e08975248a1e8c60a9173234a0cd44ef83b12a62053c37d81cf018e0b5462d8c248657458c0ed80a3020e0cac2bac8050f7a0f4c467929d080a065c367928f104e17a43828781113a1464910432b87a64da41954407a44250da195c32b037a101c6118d068ad328a42b485a90f464e241d844078656101c2ba85af252252022c1c0e702e24b622bacce5190d101e0de860508561c7c8ac8891029e45cc8d281d5018e0ec44ef87a3102e557c37d82d5066a316c20343b18b9a15d410795be8657315c9b4860518a216bc2ab832b07624a041e08c1b0db2520448e91a522e641fc2e688190f46277c3f78d0b0b4a285c50a864887630f0460d8c512902246c30a83af0762160c48548138fb61f5c7ac458388f621dc61e847d261e310a195cc510b5e520449388e1123a469401b8a17142a17348e98439081a0cd44098c1b066e2b54615840308e20ad470883770b060cac3d194531ad5160e1bb84030b521f6c7ac93d32a6a0e142c1432b8fde1b3c36295a30655204e62885af2902249c4708439123a46948b988190f46204a40cc6051032205c2ef86fb03aa26b416a840690271b6483f8a17142a17343f789df0b4a342c324cad501ee4f0432447fb8e3e459c6e7410783b6028c083842b1025041e0ed80a322c6041c3fd4897ab92313a3fdd3690ff5204e614820d24511f3695688268ee733945ac473987822ce2152c1bd081e0eaca10410781464da48b18ddd187d028e05183d303b6028c15281068c57299c22e8ae701090a960e48805084637d49d58085114e1c1439c84cc820f028c8ea862b0146076c8b182a51bea02141e985cd0ee6041c3e6908f1236249c8ce88e1237a21fc2088dcf15c1041eaf08107084641fc0bf86230806) (q (ReplayFast.packedGroup 6 0x1432086e9048a0dec83b49af925e3ac2350c28b051a251a02ec6a100ba09124d0c3051e25266e12c827120062656a348eb09303103c20a8cdc92f338fc801496384aa22524afd4ed17c1252e161836e928f5604838490784aa400a471c2cb1de9236e18690028f931f2454f48cf8506400a464c30d25dd225e18d905a910f43a4684484d862a0c7480190770d3a09643ae8d4290831d9c33596149077049c7d44823815a3e9a40ccee71faa0b2c8044807867240ca3ffc537099652e492747fb8c0e1bfc6ca47e99fca3bcc1659014856f0adc6be832e8fbb1054aa441a39e82068a3e7d1bb10fd1f2656c807915e91efe0a781572a3e0b9a3d0c4451f5112ee29384ba8ee7103c8b441c58306071489c474fa1b252821d5c4cb0a6e03ec1d547498392014a14ec5ad016e4dbc14e47398c1e4f92399c7f71331070e39581c28e3f10449cf470d8d3a1cca37cc0391099123628c848c80131f0400444cd901e133236dc66b119119861c98a8e8c931d7ca2f462b8b3a39d2308c2632ae90a9622d82a48bbb00b441145bd901a1e822d6c10d18c915ae302856a8b1700bc6fd457d8ce237b22bbc2e717b105a62e081688ad3193483745598f764cc229cd4bb25d9142e2a489d689a7098c73444a98b46286a245c671286111ce29d95d4889f1a5c44343978b7a0e5c2b9442fa176347437c442d848e0cc2214c5071e69109e4bb91ac881748c448443e78f9211ca1e5c4031c010ef61ba90f68757292c09c42a58ca2198431541e987864962067c45b08ba0f2a051c4110fee4802049c7d907561ecc051401980324da404940a38fb2202ca1d40938032028c30495db0125032e10194388127028c00c80930b8a10ac26991948147006493e80190126028c0f480cb22c6103c0de80cf19fa29e468095491012174447140cfa2d60efc672860723764564640814f019e2022065cc4718922814501916318960f9c9228c130676202453e80ca83d3028c0f4916314ea113a0f4c093014631245a195c91719006600c81e90e1600640f48093014610ac2be95190aee027c6228c7b081e1fea0f4c0930032028c152840b077a07a42149247029e1f1c213842f0fa610b4a71442f8f8e491c0a78411084d07a60f48429a48e053c64b41e9a48e053c1e887c70b7e184440c89af03d1109e40c8b4a88171f643ff83bd248e453c1c5922e877b027c152c81114420a941de840b248e053c3e38427085e10a44bc916a885f162c55344298f8e236c467924714ea2c4c2028840884f29d45cb440b8f8e491c0a78c510b162d121dec2a51022288467b8c4514e2103c67d928d03722364393872b0e6e4a94a6f8cf118f6329c38687db04921b3424542a58ffe0a94923922f07164542152cd6d19ee31145c5871f0786432446c842b1ada08348af840d085e0cf419d8d2f194e0f442058f928033024c15280a30032109c447842910620ef2214c09f19f629cc5388972884f109c41884a908521f0c28585730c91142e41889468953109c418874909521f0c39c84a92b9220c43a48573136112a64838b42884f109c21484a90c0242bc8ac44a98952341c5cb840f0c0e42bc4b144a98f8616fc01b87d91cee0eac936899b100d10a604f8a751715109e215820f171a109c2548429169512a63e185bf0aba00dc3ec8cb91cee0eac2ac926d0152568c4af8806884f1f0c2df8749140e28243ec83ab24da201a00cc093054a028c00c8831084e223c1de44278856083c29c8413084e142c7d484a918c6100c30089650bba2e6229cc83110761d2200cc2a501460064248c88f1011006604982a50146124421384a90a1600646318b9c803300dc00c87728a17109c254842b041e252c213853909532c64303803711b612a44a344918126028c21385690a16124462b450b89221d3a1d5c5bf0f7e1b3c3f442a58a16223c152410781361b5c3e78106854b142c04985ad26a626041d586490db60a943b9cc630ee50a9664a82a48db71b6c2ac46498c92318c5ce944f16fd192664a92910c910eae9a983ab112d1ce66db8b4887571f749a983ab134210b61e1873887571f749a98995085a49141d54995a6a61f743e185bf081a10445a58c1b22b632bc493814f11c2481421c9479066e30aa3eed3530ab21b6c4d887dd26a6156436d89b1132a0f0c4d049b1967e16d464f49a1a3a248745a54995a6a610444ca83c3169526562088b4b215e32ba4c0c0930b5a4d4c4a3874892f30f0c5aa4947928e06f48b583c323522e5a4afc21d29a627da403c80723b505a60b48a64912f2d246db8c568e932d1444b8c508b5b142c44785ad0c02024c215820d0e9220ec4a58c63173a2e6420881b912ca3554a6f92a50ec621fca708b58929706f43008c951f52186c5cd840f12be537c2018b6890771d3c5a487dd9e36315a3a7c42b041a3ea4201874f168e2d2c59d87d1867649123a7c74f2b9231523a7d15b124e23844df874f07a232723a7d5c918351d2604985ad0a16124429cc7c30c3614e438f916b21920efc1e0891b16ae556489b85b516f914e6300803709530064aaf883b21e500661e8801889231f64aa38753084a1d3c2df80371cee1f0c3ee880b09520f442488a0d1b261bb2248c60109222d0459c85290fa23262254c7d92a8e1d4c39384250e9e16fc01b8e770f861f7440587ef0d6a) (ReplayFast.packedGroup 6 0x1bac345821d064a09fc4ae8901a15a235e19184fc919708ac05a90331d6214043808ef5005241ac06a88651096218487288790eee21ac172831f1b5a3c4c09c83191022015405790031962096c5768a2f0a4a03b243ccef51d6240cc83b94c12006280c83b906b05ca0c5c78981390a3a141c57447019d62140483584f305e6349483184990e0212f45e34701805e093c13f900300ae1a5603f885710b243ec47384650c760912280c4e509da418c77a802f01aa219443088671096436c42d90e51186535c83885012006015c12d94c120ee1a5480b940d0c820912280c4ed1dea1394831821d0d5209fc7b584930a621194042863d0cf2503483c90170de24772115c0b51d6240cc83a822b1dea00a416a80d510ca218443488671096216c872894511863c9c80b870109f61a442808ef505aa00a406a8869128a2184432884b10b6219c46190e51e4e405c380906b0ed2504c18c900304b61dcea2582ac8a0341ac83a903320ee1e3cacb94c10db619cc801907120f21aa413f839107321b7c8298f33092609c428080808e030b5423490770d2b21ac014831f1e26015405783192006096c465807b067e03ac0ba81c107861dca234d5990db619d4339907120c641e402784ad0f862b92115d075016a3ac4819869505863dcc43c906b04560c6418e900308d241c4497942f0c2111a682d8701200508ae758887920d61da483b86e308d2436412788d720e219ac24f822b126624e487d8901298256ac54948d7849e354c13f900329821c3487d8507117a3c4c1a3831b1b9121e675884e720c611a483b8319063a400c82d8e7320e21c066a9856d875a414a234d0630cea3ac4234907104ea126eac094d729e208aa234c6e30eba00bc33a84551a26354c13f90532006085ca60869d114a22ac498891710f2239c46b870108ca11a439887a50936180c83c856d070e062c0ad90488d2b41d4819869520d61da44948bcf0f1e1e4c05a90331a26354c1278a7114ca405c26183271e2524a68198eb10d2a41ac83a8769016a03841718abf202e1e3c3c989291e2601546e680b3098622d4872825b10e222f43a1900301d60d14561832313f124a605a8eb120660c94801825b15620a4419389288d2b41d405a8eb12066139c831867514521a54838876704ea56047c194d68d2b40cc83a81d720ee139c831802f1a26354c127827f20a6400c02b8a65202e1b9c53883271e2650b42cf88570d2929c68198dc90892063a532c31d157637240c74a2989ce418c33a80b51d6240cc17190170dce28a48388767221a535a514c0b501c240cc75881d720ee1df455f8a2904e20cf482983cd156928a605a8233156124a68198dc908922ad247dc3ad064e416a2c6d1051131075e27390630cea566449e894121f6439486d94c129ae400c838827f1a260b8c80b8dcd1aca3c4a05aceb120663f9c0168267016a163477a93e703ae418c06a84e510ca2184433906b21aa212c87288c3283e18ec31e8f6f20ee28a418f83191e26512c801458da0663f9c133802d09da13cc83590630cfa126453784651aae23bc42f8f6500fe3c4c02b8a64816b3ac48198fe704ce00b483a82d314d2227c43380b501aa3bd205ad03320ea3f9c1698eb1005a099c534889b117e29c481990751fce19dc1698eb1005a099c53488a1128a566483b889b117e227c476889910d6439487d8e331c6e148c273906308ca126c24a89291e2601546e690170632400c18e944b067e416c34f83b5081e163407580f111f602d428649299fce40cc1698eb104ce00b4534889921ca0c7c4949016962719245074b0590ca43544e541a98352084a3d7c811051a190c12090d909261ef4025906320f21ebc79949f78ec227da573c11b1f510a8e05480a500c6400c13082a295bb1df44fe4acf823a3ea2562c6730e052a6e1928f12952727948014a918ce241ac78990770ebe141c374909b129224dc548824f04da566c151c2a320a52a4634b8f350d7a400c2498281001d2a3e3b58d78951719c434c8f7d126624d487d889b048a00047454a879a12000c7454a83a70e226487d90e52b1644f48018f13050e3a1253ec4291e2529ee75890632b0200bc3378f65274e15c253ccf8f1f5100e623280391e6529d601e8125290529ce34c86bd122a5632386d4c129aa1c32538d06b0ed20d0a532c3172005296e12a8a3d8602400a115c759045528ce18690769463122c8014a2f8052449ca288f64806302c43738f330e0600c48704a17806a285c06a863d0cde218483890e52b3a28a6a0690169427124c5094a218d160bb46c749dd815e277250dd077055a405a50bc0352632035250ac6db20ed0dee02b837b1e25284e01a82d51146437406a4a11863e41da507c30b1e25281e057863f00b63af208cc1190149281624b84649407405c0588d0893973f9c10a857d139527f635182932585075e77a802920663f9c9f382670cfa075c06a49f98826416a4fbc2752832405c014849d0cde15c46bd893920062174abc89e5862e3c4a4eec4971399276e1898f1293af035486f9596939b19bca1149c1816202bc4e049cb84a241c4a359002939304b47d446e18dc221824e3c1211f5127160998fa89383379c78944af895e418a4dfc2ed1b0926ce185900293631f8cad142ad863e3c4a155d0fb21ca4e0415582ad1e26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c02080b70586090413e9003049e13b477a84e520c600d422787319e2602bca2686e1a8c60332227c0b5014a01d43458041016e0b0c120828f20a609f480184ed206628ec18d80db875a416a05bc07509da3bd42729063006a40cc05b901701621b8406940b7816a029405b907713f241c403a868b008213b477a84e520c600d481982e5063e0904789827d224e1ee480140b780ea029434580b5008213b477a84e520c600d427484d91c6a38e405b901705ca090414783e914e102de058888701a5029603a84ed1dea139483180b520664f9c58280a520ee01d427693e71dea13948318035224e034c78980b10b19029603a84ed27ce3f9c77a84e520c600d405a90331396226444f90fb10ce449c0698f13000a02c480b831720060944a234075a06641d406d90710ece19ac03a906b014a3bd416a873120ee02dc22747b3822a3ea2398c66b0db6275c4a18003076b219c06840a580ea41ac83a80db20e219ac8198767076a02d405280b72006097434c873105863dcc18f8f13063a18fc45590fb122a22f435e8347092e3724831828f21b11cc649889f68b1b0c7c80b40b7a0ea40cc1928f130632405c7b988f2814b036c03a879320d640cc83a90710ece02d483b86e3014a0b0c7b980b720060974092c4290b5a3c4a05bd07720d60c5c2c640a5a0ea41dc03a851901b61e4c81990710ece02d41da8041043a21e436d80b7021a017c4a28025118a0294801825d0685029602f80411c6a38e413e80a52646172c0be93f480eb41d406d90710cd640cc3b383b5016a00e477a82d5024a41dc03a844fa006097434c88cb202e0c7c71f8f12824b41d405a83b501b600e477a812520660b5483887670dc61a5c36d893d1286251487d90e51226219c462844f2006097431f958b0e620d0478990170822225a227c04104fa046478980af01a1049605a9033142612ba01cd07520e2139c01c844f0cd640cc3b380752006097434c88cb202e0b8c050828f11290286171831d14e101d6031827d1b7500e6831907520e240cc83b80392006113c12e86970cd61d9c36d8075128100e6092804120ea40cc031827d014a02842498039089f0b0c54a8f72807319ac22786db04e6250482990db034e00e206dc3b5043a02d4342949501b60bec42386a313f21bdc27d84592806199c3d995ef0b7e48841c787ec908f036c1da80b505261a140208e351c7241dc423878f09f6500c25986df0ad24ffcaf74847a0ea40cc3ae80db1dea02d41da949505860a4c3428041096a211c801869d02323c4c0578d4301a209644349053128a19ce1c895990ce641e208cc05f0231211e25a80630d5202942a586de81b702d41da9495058641d481980e105c6405c373946b2006211c4fc906b0ed2036c12c905307220e3c6d19079240e3ccc33994030e06418c4a089d1a1b6442206dd075206602d41da884713f241aca4a821d00820a4c070946b2006036c16189d112623c4c02f932320fe00924fcc4b515b9211e81983b5016a5254171829301c251ac801907520ee1d74423878f177e21e412c805f14f2414a423c0b528ea29d22bec033108e15f24fbcf13063e405c465c6e726ee56321dad07520660ed483587691fce0b4c33b88cb20060944494907712623c4c18f90170dce1c0c49e894121ca4354a33800314d124c63b48d430686440ca09492984a20b4c33b9597127a250487d90d5288e000453448cba0ea40cc1da906b0ed23f9c169867711960c9418c8f13202e23ce37390d11b99232e83a9033076a41ac3b48fe705a61e3c43c831705ee2f3a43cd07720d61636789851d0a0e2fca1dad07520663f9c1da8ef50b1a400c38090710ece09a472686e30dce41dc18c90168b1b00cc81982d30cee09445348899113e22848728867128a3c9c2c64701a8d602d22c6d1272b32286a1dad07520663f9c1698677016a139c831803b06f641c43b3826914d222844a289151ebd0dee7f3803b20ea40cc16986770d6a065c801825114d229bc65b8899114216c487d89452b3241dc1bd858d202d0dee29180731c6638dc18f8f132896017434f84a511e6242c1da822b863a416a0cbc063050e29d205ad0331d6202d4115837b0586065c83585011dea28ec380907104ea127c43c8f13062e1b048014879805202bcabc945101991c067589033016a08ac1bd82c3032e41ac2808ef5005228ec380900300ae096c43c90770eee1ea418f8f13027202bc066886510c2216c435957701da149c2928741162d21e612d80570a023bd401487632982229445490fb10c6217445e80cd2aee0d1c05784991e26418c18d90d905223722380c6f10d160874354827f1252436428c83150cce0ddc4f0924909f114062798d2520c6093c24c850120e21dacab14501805e093c6a9827f20a6400c02b807f10b2239c232867920f20ea41c39048832f0b0c345821d09ca13b48318ef5147600bc378819720ee1de418f8f1300aa02bc066886510c2436c43594d720e21a8c0768503063a13f20cbc4ed1dea139483184e913ee41c43c086f1032e47f21bdc22b016a3ac4819850120d61c0477a802901aa2194430884b10b6439443c88cb20e209d424f9577145e0dea465c0b5045640cc75885010e023bd401480d510ca212c43090e510f2232c80b940d0c8224a4801805704b60912494c7770d46) (ReplayFast.packedGroup 6 0x400c24c852e8687017c83b807505860bbc16f8ef5202e27043748141a94e069a02fd07700ea41d4371805f058605041a1901704320b3c1668ef51fce35cc9ec828b1b1e41c483c90d90c9a19a434b906308aa0dfca3480b720050dfe83a907720e251a4801837f00b63bfc7894343858641d43718343051652546c7830121b241c4334868f2006418c34b830520f2085c22a8f1300b60dfc05bc26120a60e3c1be80b71e650dfe3ac9614868741d47f382d72b2a3bd214ac6770dc60a54831844f09ce1d6c8354295807651520a0c05f058641dc83a86e300ea3ac414a8141202e08641678ef51ae641c433586970eb20d0c8319581033600bc999824f04ee4bfc829907906fa1e5c82443439ae641c486c84e704f241ac801849f09a5050675890750dc601d41809003028241c4335875904c6066c2278ef500520d0c398414180ea0c048018057042e35cc342828d1dea090486c80290096418c7998455060a3c4c05780cd10ca212c86d800b289a44240a0825f20f241241bf9052852b3ac47f38295076a400a24dc19b089f139c1828a7d20d50ed683b825520ea017c1669017005a19dc1a194551e250d0e1828074852b41d402f8fe7059a029480b419b9d62126c831405fa0ee41d403a805f20e21b6c49e894121ca436c0cd82951d620d0c80183b5202e44f46848f1301623bd417585ac876b0a2c7a582db0d1e1a4444a907920c609848849053071e3cca1a1c301202e44f45074295833641dc36d894310ce250486d893d21f6535c8318295125e400a14ac07504f20c0486c901705d63bd4058802901a5066e83b86db127a439487d80751fce066c80b913d1e260c2c80182572b15069e019912a83371b6c4a090d51fce1774758893d21f601d4052900304ae2be4a268ef51e260b742d6405fa0ea41dc03a805f1ae61a1477a819b1d623d2c80b80b1076a34220cdc0751ae63bd483b802903360a3434286e306020b6c8018241112a436410b869d0096097c8318f3320a6115433a839106fa41e405bd049016b44243cb864a80bf41d483b80751fce02d4758805f1dea00cc05b819ba9f6405a092cf5b01a502de7f3807520ee41d405a8eb100be3bd401982990602400c1828f13015e23ac069906b10ca04c425a90d501522be497781a7124a3cca02fc2991fce19dc3718e351c72048c05b9017024a400c34e805f1e2644f488d88b725de25146d1959720d612d453a819b0151017e33b805f1d0a29d424984b320d6418cacb803b11d21192092c30b032e3c4c835913d219e565a05bc2991fce19dc37182dd112a0c141808f1320064bbc34e80b720d61d6cacb8507052a24f205bc123053212d435f83d9015102d67f3867720ee01d405b9017016a0306016867706163c4ca36913c816f19dc05280b5a006095473140a5860201d681980b500ea029483580b701820104345812520e21dac1a182c30482093c13e828f20060a1c83184f314760c7c789863f21f622f41a3831d1b910a1e34c876b0cde125c1434343a0660294835812520e21dac06080b700ea02d42278ef50afa405c05880d110ce230c1a1824f04ba400c0318dba8afb1a2c02082e5063e0904789827d12f1113e819876b09e63494831824f04fa19bc24b90030d320a1e35e8933126a43ec473824500021192092c0c1016e01d405a949505260b0c179895d1dea124c2598a1720c5030605b80a520d601d48198fe7018241c43b5812527ce355c18c831f09e6400c7899063092e122a092cfe7206603048388269014a41ac227807481833f9c03a80b70dd6029471a8e390cfe1a8c3bb80c105864f9c6ab87a9063e138427a822107d2201427e88290a36116c8bc40c1a06602d403a80b7024a400c12880c1202e0a1c77a803301aa219443090d521ca3a2c31e8e24850f40cc092900304a213cc831821514de226444d84930b3e22fc4ae8f1305360c9c6e4833e824b1ddc351867f0dd6087c143895d064a2402060c0b700ea02d481980c11dea00cc06a886521aa212c18f8f130632400c12889fe818308843bb86a30cfe1bac71a8e3909c213d417483e9063e13f453890ad0536257205bc0a520d601d405a903320ee14643b180b7058615f4020868b292a09043c8824f04fa400c06090171ad21ba409240c18d160104120827d20060a3ca4a9071043a36b430987011dea03047898507140d030602f80c1004a072c1ba880506360fd2380d053200638d471c84e107d2036a2bec2c320ee40cc71a8e391fce4f9c6ab84f320c600ec33e857d20e209a424b846529e215c22bec4f509c20fa4a3585ad066102de052906b206641dc3b18075016a02dc38090710f72405c374857d09e63494831824f04fa125c3378a7320051ee60529077016e1c043c8807520d640cc3b182e5179d1c0603a80b52b3a525480b82f30afb1ba477a940d01620ed61da88b4816f0294835807520663f9c05b907104d2113e2be8ef509e60b867499062816f3f9c052906b206641dc3b180b71e261c04acf9002816f0294835903320ee1d8c03a80b50e02400c12882e11dea13cc05b9063202e29bc2498a8285c300cc17080d4816f0ba444a831b053629c2052c075016a40cc27284ed20c63bd401a80a500821a2c05b82c314765254120907104fa400c2279077063e3c4c05786e10c7d113e05a80a500ea)) (q (ReplayFast.packedGroup 6 0x2884758803b1dea2704014830d2006015c06984e520d6127c066945100fd034e03a805f006200cc1768a211d621dec34586eb0e4a0294838830d0e02400a052c6a30f5d00ee5108eb109e635cc692906320e209e4350866f29ae2c3c801403380be01d4018877b1c6a38e47f38033049e232401a8eb1061a400c12b90710cfe12ac4ae8493096e12cc3f190630b5619a401d867d08ca405c4778869014a3bd416581a6814b00f4091961c806b3f9c12a88da80673f9c018805f00ea00d475880a50cd2405c0698ef500660b2c0d3886521aa3a2c10a867120c641c414c84b312b9034e18690031fce1384177812306263c4c06990710d320e24ab890ca81a71bac3bd867f0d460a64a4287a90956107c28d8754814b00c402f807509ca13b48318ef5060e405c16581a7272e085201acfe700be01d4018877b014a400c02b803520d619a480b80d31dea0b2c0d3857d10ca2184838885b0b3e19fc35195771e26124c05a95c520a5034e02b802d09e6418c33e84992822119201acfe70062139427690631dea19f433490170596069c9cb941e8063017c03a9075024a41c433580b71dea0864308824f04623ac4186900304c2414c01a906b09f61d9434890d91e960e3c1618031202d00d602f807504623ac410c80410c22093c83a812520e202dc77a813106260c1c7899017015e0b3ca3388b510ce034c01a84af0545184603a805f20ea049483880b71dea0c348018699061a400c1898f13060e405c37382cf223508c60929071014a400c03a805f20ea02dc77a802904623c4c05780cd10ca212c497423180ea0c4c02f4219824a41c402f80751fce086412b88da843301d402f9075024a41c405b82311de902de3358307202e086437386e11fce0bac308824f25fe436483c906308aa0c348018699016d18463708fe7060e405c37386111d620c34801869905d60c348018307202e3bfc78980b31b1a432a308c6e11fce0bac18690030e0641ac3088081126a414c473828929ae4364831470389ce1c0673990628103015c308849f1272217404083a91e660e1482446e1861a400c12b830d20061a641839017059a1b9c88d89da8d7f19ac2ee889f114223b44a294d70e06418c3b2834389ce41aa092d07500be01d43bf86a3014a400c06d8ef50d7e190c1a1807500be0c1c80b82cf016200a409246bf80ea017c052900301b63bd483a8fe705ae19a4a8790168cd301d4183805e86873ac44fc84b309f5034e05882cf01a50abe249885b2aed08c616b8af9113e219c0d383b281b71a8c3bf90751ae63f9c18390170dce0b341a1824f04aa3ac41898f13055e22c411880db20c508c601d8230868735cc7f38307202e0b34351877f06263c4c2cf8899144e085475890630532036e2598c78816b0c3c06d40a580be0c3403a405f80ea41dc02f80a514423ac405a90710686400c13184d31dea270401486e11a8d134e34b8eb109da13cc83590632b021d7c3378f8129ad0d0e05a907100ea017c0528a2105da09e469290d91dea418cac089c1139902d603a805f014a2884758868b05da41dc6b9828d1dea090486c89c10096418c79984550686405c10c86e909a6400c34e8c8b114a351c12f905307220df483c90490cf202d2269c0a500be01d4176868b051a4cba1a1c0a500be01d43c18141962236b2052c05f20ee01d47f38141068641c4052900309a63c4c182901705963bd427684f3071241ac83188ed0ebe125c49c8f7c89a73f9c1a19071014a400c12b867100be41dca2688a511ce0e2477a803328a90e2633884ed09e641ac831803b1409029683b834320e23f9c338814100be01d4052901705963bd427684f320d6418c01d849708ca23944898b12868705047f3834300be41dc03a87830cfe134c8018389202e0b2c77a84ed09e641ac831864b1d6212ac14c92bf0a5e4bbc77f8f130a0e2ee2325c67d0076095402b84992ace511a1c4c07500be3f9c1a1814109a6400c3c190770de20c148fe8f1300b60e2477a89c1006603344328861109621aca2680ed25de095428185071d6241ac09884b51c5a1f9c2228a608713184c02f90031c6a38e427083e9100a416c89883ed0711134e33f878320ee0c2c5d98f1309260c0480b82cb01663bd427684f320d6418c283803b0cfa1194472886b05c20ed6a358eb085c3015407641419fce017c1da90710ce2134c80b81412006095c1708ef5034e4e5ca0d42e189da13cc170906a8283017c2be8eb120ee1ba41a18075028213b4185803d02462a44072457d8bba227c43388ed034e535c22744d39fce0ed4838867100be41dc03a83051e2602948018257289a229444d82152836113e83184f31de90ed67f3834300be41dc03a8783076a405c374844f049e134c80192ef04aa3ac429781419dea27040a0452f82460dbc77f843d0665134e02f867f00ea1e0c83b830b17663c4c249913d116222d486d8867034e3bd42799063007619f4232444fa02e41dc44a829905063ac480187ab1a8e3bd445284f31136085483143b580ea017c7f39077060a3c4c1da83012006016caca8ef5138200cc069886510c221ac118906309ca41ac28380ec8463435433e8230876b3f9c1a18075060a3c4c83b8eb1005a0ed477a912710ca212c52d8895289a233a1dac07500be0c14789805509da13cc052906b20c6) (q (ReplayFast.packedGroup 6 0x90c819825d20ea1d9c71f8adf0f663c4a121c00f200600ac83880832066097483a824305860b5486c8ef520c600e4143906a848740cc12e90750ece00c400c8fe705a6225417f8a8b0682124c4608e85109618fc7894083a0663ac412e8057108241d2015c00f200604648199075006200640d48243112a00ac7588083055e31bc1e6905308920d2417d8f4f109a3c4a1a4c89505c60aac80b42af8ed21d7483589f920ed0aae819801906820aac45e408380563ac483a90330352090c44a8fe705fe020c83584e706f6418a041c1a90e9e124c2598a6f20c500ae08c80312066090c83a81a9003212d4015906b055a41dc3708493095a418c0418ef50e62503c4514083805641ac00c81a904860ab483b86e1095a418c017867509262254171901708ca0aac472402b80ae090c0d480190ed2320c0d3834920ee2304370885b055e124c03f808300563b448ad44b5a0ea40cc0d48031048600647f39143144d12ae83b82ad8eba069a121c25104b609647f38eb120a60e441c7837d20f23ccc82487970956124c25986f920c5046681990750eae046483887930f161a64335825d1cce1aec789893321f643944d78243063e00e480b8f271de9046681990750062006436b81a90956225425a8eb102321df4835877f05f624c4156477fa0d640cc83a874f9d0a24c478944b58dae12ac0d48757034e41dc3be906b0692230486a90db144e162c7f3906321ce1f0ca8f838f070a3c8a255ce391c6a094412d82591fce3ac482983d300821f9c3f180a706cb01848ab4243a066097483a803100323f9c169889505ee0c7c78981aba1ea18fa08cd075206606a444a8757006200643c79077096a56c478981191d0a010417f41a985860b541698ef51a263f9a08bc2c301c9003e08b81a9001e0d6483a8031003231bc1a7818f1b6a1bfc638400f8352045c00790750956090c3bf41a9806200640078ef520ea06a41b3836d031e0b5c3a78fe68353045c0188019001e3bd483a81a91fce06ac56c8365079a1f120d4c03100320b5c0d4889484870d34121477f912a436456f86ff05ba4974570473180ae55da255d003022e003c77a90751fce0b5c44a82fd15f2226487d83050956016c78944ab860e511c83b41ab8eae3bd480190751d6200a40d590710cd6090c1b290d92b0235ea121c731006106ae3c381ab009e13ea0d5c03100321a1412081a986ca2b6208bc00f1dea400c83a81170efe3ac40d489c920ea3bd43bf8eb1108e41d477a877f1d620cd482987c504c20b0c16d9071202e1a1405884ab1f5206ac1d68242835738e471a8213034206ac44794671e661f84a0188b120f2274483141a9a0ea400c0078ef50efe3ac497789c903511dfe12f802920a63ea43bf8133023641ac78980af11d641dc1839017059e3d8a3bfcfa9088a20f208bc00f1dea400c83a877f1d62272408b9003105e41c41309053108f0f343c4477f9dea41d4131825f20e2414c3c3877f20d641dc4758f131f52111408d883d87a6084a41dc7a120a520be1a89494822f400c7f392ef04aa095c75890710f0e1dfc835907711d63c4c08b81a99f5211140d447c59b1e525434787ea8f7316fc2e490e686ff179c41742dd8bce4c1214ac019166507ce2f48c1c81b7083c0bf81f2801f003c06d837f06b241d41839077200602ec16e84b126de00f41828fe71d623c4c12a829486ff0b741b1c83b06dd036e00780db022204ac09190752006405c789906b1d620dfc1b187b91fce35cc86c90710cd6098c3b2958112b51ee6166896286ff405c018801920ea1ee47f382eb06fd1ee616694b08a5f31bc00c8bbe887b336400c8c0081b7003c3dc834d202e400c83a837f1fce036c1668eff112a0954758437fa00641d46b9804721b241c412090630cd639cc05b864d1d620dfc297826120a5036e80b900320ea3f9c166889525de095c21e907101b60cca3dcd00300620dbc1758fe70e624bbc12a8eb10f1306a47d4473180322b620cdcc930622457a007c00f20060d74183907720ea02ec16e936f01ca3f9c024803d0cee418c7588255033641c43c3864b20d5003e398900306ba0bac86c90631ae641c483a936f016e39cc3c48eb10a86003a3d7c4df225d1cc6398836520ea405c7f382cd112a1e84977473186a200c483a90171fce0064166818e8e070c3418490a68dc31a14883425384a639c47fb425384a609543e28fd484a73a241298ea28d434bdcaf5466f8cde417c24f8ea88cdf125c24c8eac896f12dc836445188a2419a334c6691fc23a2413b8fd48cd319a4135826d1d5919a6828826f1d45191e42d89488c231a6433886bb277a506a2becf111d6e0b5c78144b79fc20b3480844af8aba191a228d00f059a3f7a06ac27d04f603520d5c1ab033a16aa1c4c753010a088418e883c85e30a4422442a39a2609041e687c10fd508c67a187f0843348c40f940d592561122068c0411a79000e068800301a9001e0038d40834f43d4a604125824a3ab41389050824b09d41398ea281a71aa43f389b080030bc449e894121f6435410a8a691ff60004a2340a58cee435c5134075862a112202fc10f08a100ee34e8ee91a8d00ce11090ba806301d402f80310ef61bac0198a2105da1a2c7588725014a41c401d826311b500ee03a805f00621dec01982ed0d161bac39280a520e2) (ReplayFast.packedGroup 6 0x2843d0834d20a64364831815d20e209dc3e28eb082bb35cc0a1c94d1de9049683a901705860b3c77a810d808e0a8a05bd075202e00047f382cd016e40cc17b88950163099c13480b0816f405c7f38081000228cc83a82cd00020284041c7a1010502861a688948107414c166826b06120c2c1ac8eb108963c4c0318e21227a3ccca3788b081030004041824f010209e413f8f7300763c4c192907520e219ac819824f0062006483b869702b9020e80b8031003241d4000808320663dcc05080b5864a3c4ca2d8dcc8143020c01880191ee6063c17d80e100620064000808101063dcc0c782fb0142414c57e8e391c6a034c3c540a1806200648198001014231bc139827101630ed483840a1a0ee40cc83a80010f161e3c0cb81d71d61020e0409075202e1b9c000830b1e26028404180b11dea0b3c69b88b7128a0e44562907881630bac1b140a18102405c018801920ea02840588ef5059e063c1a78afc816335cc97f87ea81430004041d0170062006483a835106ba063c1678ef51a1a0014326824c810341d480b8031003200047f382cd031e0bdc18680310032405c83a8fe7059a063c17b907720ea0b3433b90750dce00041858f1321a244f202fc1252056407413b8e9c80bb00bc0148eea801f50941184005801a005c0724001801e093c01890752006006400080812066001402f8ef505aa0174838876703563c4c041837b0169017683a90331dea093c02e8f1301060a447a74083a0ea40cc77a82d5006200647f38af9063e226c83b88bf0eba0d0202ec2d5042e00c400c8e331c6e093c02d80af067e230445e90d51096216c4358af9289601740758fe70c8a1a7c0de817905260a447589053005239441d48845031a062c0a1884880bf40cc0188019200641d4127805f20e21d9c0418f13014202c4121810d063e12ac75840b1a0e2400c1278fe705420a7c086803d07aa2a2c24993008143093c801903320e21d9c0418f13058616b49aa4083806200646bc405fa06641d4127805f0eba1da483b906b010602c414880a0816340cc2739063006200641d68fe6810740cc169841705e23f9a02fd033049e08ac789805f1fce0a64758829b1e9d017e121829100bd001604090330062006483a800f049e405c7b986e7000a3bd40589416800b02047b990172066400c83a800f049e001483886990cd61d9c46540058102001417b900320663dcc0008031003241d4007824f05260a44758844900760ab4789832720ed00160408f73202e40cc000900320ea003c002876920d6020c789811307ae0a72041c24f0075001637380310032093c1a088c1117a22fc42590e5122e0ac40029413048902060008353001d00060188019200641d4007824f000241c434c866b010240cc3b380831dea0b540ae40b59c7e3c4c01880191d62069c5084083800241c483a808120661d9c01880192006003c1278083016a02dc17185ad1af23c4a05bd07520661d9c3358699202e3dcc46540b5810600048389075010240cc3b380310032400c007824f1fce0a7c16981ab1e2604343c44083800241c483a808120661d9c3359003001e093cb0d8eb0810341d4000907120061a640188019001e093c0418ef501020a2c7f382d715f2063c44c82fd21f602d43ac877320ed02d616b86108103020c77a9003000241c4018801920ea003c75880b501020a2405b9016851341c483a8759060e41da040c28920a63ac4127808120d60d5c4e2802a816f0b3ca1e40b581063bd400090710062006483a800f049e3f9c16b8af9031e228417e8945016a3c4c18f8a1481070004018801920ea003c0418123051600f42588fe7202e0b34a1e4083a0e219ac801824f01060bac02391451e260d0c05b869912b61af480b8933060e43eca26907686873ac4ac0849f0685020e83890031fce020c05bc759016e41da041c0830712405c18390770dc6268412784291e6a122c835850309260d542aa43899d620b3437386be810719ac0188019049e0d840c782cd016e405c83b86e309350006018801920ea003c1278083206600043ae907707123bd416a818f05fe0bec149831f1d623c4c01484b5867e22fc43192f0871341d4041903300021da4835875d20ee003c36e86d50d9a1b6412784b5071200ec789811326810e2612186f70a6e0e243aa403ba06600c400c9075202e3dcc373942c8003020c819800f0db200c400c9075087a000477a82d528e6063a000c6dd0062006436c8cc12066400c83a824f045600041e88f130526414c75884c304860c7c089907720d61b8c292803a898740cc01880191ee6069c47d9076896b139c83190330062006483a800f049e3f9c16983ada2860852000d075200640cc1158f13006200641278fe705a6063c17b831f20ee0004494834285330b4c0188019055a2842115c0310032093c14c8fe705260a4475890530986405c1a388c11096530483b83ad04550a66018801905a60d0446088bf1096245ca09944a852f14ac57d40b595f2227c43382d7005a4bc2041c00f2006020c14b80b520a5020e1468fe705323ac401690750cee093c7898083202e0c1ca2a907681070b34041437b851e3d3a1a4c5a929e90abe88594c0850f167c88a424381760b8c9b7411990d6215a041c59f1132289a015cabf00322bf2007c00f2006046401590710106)))) (q (q (ReplayFast.packedGroup 6 0x6409286df0546217446182b9067d049613f828508920c5481980310032405c6ab944280370004092801a81a30ac41ad82b10eae400c7588031003240cc12d80d1055e41da068d0031d620ac481983a920e21a6412d875700ae00c400c80011af23c4c06882448753096c018801900021ddc3c09077055641aa158d003154a0ac41d49070875b098c4e087ab07d63f9c16190d90e010ea6758826300ae0d8c835849f2c160d021b1c00109da3bd4758826300021b04187c4e52b010ac61589003061e0d8a1bdc0011a4a0bbc8a28fe70092192c831430f861e416c7d484450ad90d8e1588aa520063ac4789837b20ee0ea483583630a0e015c0008d4711522174438834101da12644e0844e87530d8c1c4c00109da3bd44e080571a8e22a442e88712af203b424985031f5204cc2aa437b80020ac4552895d215a1a8c3758755069a107c3d4436384be0f3482942b1a0063ac401880192066096c15890770d3a0aac835903304b6015c0188019048a000415cc4ed031b00046b493e71b5a184c0c642b1a0062a941588eb12066000415c90710d32034412d805700620064122434389da3bd2122d1170489034618f8d5701a228ea15cd03304b6015c018801900020ae44ae906b09260b3c7598341800255dc03f8ef5005a34947f342b19d6240cc12d803100320004789834120e219fc158907729820aac45490fb20d6217445e82a3067e1b7c161907309da13a40c693e6868340cc758825b00620064000863f151e22a487d906b10ba22f419f82f189da0b0c7588ef527ce55e486c958085630004375895d0d4642b415842eb893e015c000892f1ce622a4831885d09e655dc77a42cfa0660004161831f1aae140451d42b98dd6145435182b1a30e1d52156c4e50e010aae3b182ae8547124c2568f65005e418a143c0310032405c51d828685170c8422642318cde08c2058d5b32442473a00dd47700361aa433f86df0b92087c3758f69289202c201dc6eb0cfe0a2c30f86ad043e257401d862b054500ee29d8e550b92065c2f2803a854725747b487e30fce25a214fcf0705963c0a0ebc1d71cc90a6e356821f0ea6235a121c68b0486199a0d3c1a713cd0a663a9832709f90a2e07087a885135044a6b4281a31a477213bc6eb043a1a2c27e4259870a3cc2121d1791cfd08c68328eab093a4172115d3d70bf5075e74c82cb1d11074680882cb1fc106b6338802d21f106ae05489710b92019425c41a9858e3bb20d3c0191499067e0c192d6832f116c22e88a6831b105c22483911699061e33f86f104421b1458a415d8966010c36f8a1927fe15a2007c041001d050e30985890b1d001e0038df681a34d5469240c184b2097482840b59be21fcc6a040a58f6239fa041cfe11dde0b2c8084075ac1e3b2201dd1792b7900e68bc92de802300440c34001800200ec18c8083000200e401d830104f601d40418001007209fc838907720ea1b8c01d83010f1619ac819876713ca00c400c8a5114aa295c13f907120ee1a5c13e824f060240cc10f8a7b068e1a4412488c1125a1e548df4039800200ec18c803b00020c5483a80010076020c180903320ee1d740188019007202941618345117e245c3398448814b0c04819803100320c5c86c8f1320c6029477a82431a2605748388a7b082e10ea052c6750eba0b54acc9103068900e618c8039058600c400c9075060240cc83b875d014a0ae41a288bf122e02d436d9070816b00c400c8a571c7238d410f86a90d0a1b7c2e480b1a442568a01cc031003241d4180903320ee1d740528c6f062e063c9c98f1303520b548388ef504ea3ac4a7f80391996141c83540a5a0ea0c0481990770eba00c400c878b0f1e06a41a288bf122e11a2041cfe720ea020c01d8001014a00c481982d30cee0c6483b875d0032067a052cfe7016240ca041c03b06020002040c2d71de900ee018801920ea000480b86e700761d5c040808320663dcc3b487670eba41ac838907713f209fc37083251d62124c2568f1300aa418c0598dcd285a19d401788b1116a09c486d885b10e2228c233807d03a203aa041c0810076405c83a8001010628ca050c2771075020e3ab86e70eb21d6c838906b0d520c2c6b986431e263bd424984ad01660b3c83182b1115a228a040c03b202e00c400c907500023f9c166808120660bdc3b3875d031e41c483b8125112a099c1da40818002020483a828320e200ec3ac8a328103405c83a8fe7059a020405080011466020480b90751fce020c00040818062006480b90751fce0b340c782fd000228cc80b90751fce0b3401d80010eb21d6c838906b032e0304758403b8002020405a824f014a09e413d844900760c8478940a5816a093c83a90170dce00c400c80011fce0b3433b80a52066050c0689076824b0a1409241438682230445e90d521ca2a1a092c32308910346127803b153502de46090d50f3102961278281014a3ac205ad0170062006483a8001024a40cc7b980b5024a000483a9017016e40cc7b9814305f600c400c9077031a41c433580d1033f0d0445f89172b3103468198e391c6a0004139827520a63ac40688063033e06b2068c001138e03420c6c001202e020409290331ee600c435482ab079a266c8294143a1b22254831814302bb344c68690710c9a09d44ca4125a0ea405c04080b7024a) (ReplayFast.packedGroup 6 0x126434a405d80720a347f38001049e006c758803109da0e2477a9077076600ee00c82cb287900e601c903300363ac4018801900760174801832520ee01a483882750ec231ba034c03b007201746b0900280bb006c018801900723ac4819825b15b231b4637803b00ba41ac294810118d101760188019159e2b6201dc0392066006c758803100320004789805500ba00ec838827518de1d8483b86eb06321ab4052868b1a4a0a6c77a8a3b0eaa140c1d4403b80ba00e48198eb11c7238d4151806920d6017401c9033003600c400c800118de31b456c87630a5204e483b803b18d101a601c80010cfe017435486df1c6a38e48198eb1054600e400d80310032151456c405d9d623c4c02a80392066006c01880190002400c12d8c6f00ba41c431f876b0d3222a4835824510ba0bc202eceb12066400c12d801b0062006401c8f13143a287c02a80010cfe01a437586a312ba028418e90ad09f900e601c80b3062e02cc02e906b206602dc838876b049e3ac4018801901a209ec7f38d570359034605b805d20d640cc838876b003600c400c8eb1093e1a8466040b78072093c059827f062e3f9c819801b006200646ab95892286000410a84f320c502ce02e906b0072093c819801b1d6200c400c9003055641dc167818f0b1a015c018801900020cfc12288c1117a18ec32090d521ca1e647128fe705e63bd202ec0392066006c018801900ba0c9483b80b320e21d845678afc816700e402e831700ba09fc000801b00620064276958880bb3ac4000900300ba0ab4838405d9d62400c02b8217000208bc01c824f2066006c0188019016641dc34e94c1048a22a4161885d016e1bc48fe84ed09ca13a44028ef527ce418c02e882901921154427807b0732054479940b78586355c51d829102260a72059c6eb0d46145418f8755064e0a6413b898f0226562201cd03300363ac40188019000200e483880b320d61dac24f8afd198204e427984bc816700e483890331e26093c00080b3031a41da059c0b31d623c4c18c86ad00021bac02a824f014a1a2c15c850305361d52059c03920e240cc7588f13049e00c400c800120062a3c156906a80733c4c127903300363ac40188019007241dc034827f016641ac3b185070a3a332a059c00109da3f9c01690330062006477a93e7096901a68198f1320ee000475880550062006471c8e3520060aac34e906b048a0b0c03486f123fa184c26c83e9066100e67588f13049e00e4801827f063202967f390330062006480b8d57285a0cfc31e80b680731a8c00086eb0cfe40cc7588f1300aa093c01c8197014208840598667014a1ea2050c6a300021bac81980310032405c05082c31aae1ea410e824281430914320942c807340cc35180010dd619fc7588055049e006c01880190142088405987a90c2613b42728039010a144c4c940b38062006400082c305d20b94122833f1dea3f9c31d950711810286819824f00d3000427682868037006c1ad801b01a20c2c068801b0602405c059801b1d6201a4050907080d303b400d80d11d6238e471a80010cfe04647f3826b00d104661a6932e81673ac4068801b01da3c4c0929077016641c402a811920d6127c324864706810466076801b1d620344789812520ee02cc838800109da3bd401480d481670154000867f1766124c18090170166061c83585070682046417041878166124c00084ed1dea55e442c86e91915049600d830d01a103b61a9801a81ab3ac478980550002139483195810511006e0688eb100620064000903300361d5c06a812504ce09d47f390711a4a1ddc3c08ef520ee41ac0768f13062e405c51d86e928b65032076c7770f021464692875700320154057850701da21ac45e8345030e28ea092c0d5003603440928f13064a41dc3ab8d610f220c5c8198001202e50641a1412581aa006c3ab90331d6200c400c812520ee0d1c46088bd10b621ac14590712a9e29ea145c05500021e048358507068203b424c80af089d049602a87570062006400087790eee41ac838849f06822174461834681ab034406a801b0eae3ac415783d520e10356127801b2066034475880011e26049483880d520ee1e440c6c4e514f5035678980d5024b093c0008777024a41da00dd03301a23ac4018801b20e209d41da818d01ce0c9414590770ec2320c56f81fb0402305c5ab81730b6e4b620c6c3b520663ac400d907104ea03440008f13031a41dc3b08a7b15be134c2728138831b40cc02a82750062006435683190646405c05982b1206600c400c80011a4a09dc0c6850306290ed606883b51d62006c8389033064a41dc3b083d5a06609d40188019062e0c841a38449118209ec86a8fe71aae17721dad0331d62006c83882750062006478983b520ee1a5c3b08a7b068e230445e893712260f54835849f0a0e35642b843d589ca00021daceb10036035406843a9815e0c566af833e857340cc01880190002405c05980ed10d622f419f84ed14750356819907104ea00c400c831901aa0ac66ab8fe72286177200dd03301a23ac471c8e350036093c151c27100d3034c829401b81a21aa4758801b05460ac403482af855e0342158d03320ee41ac3b180010cfe1aa47898507024a31dc85486de85471aa41518f1300d20abe142832108910a8e00d9077000219fc35490330062)) (q (ReplayFast.packedGroup 6 0x648b18c0922c6046400c840317a60cec0f48b3701a20cfe00c89f513e6556c56141ed911e423c5fd411987fa458c0f6833f023230d48dd8bdc8233458c19f87f703da17fc08c8403031e1bfca988967233a47045d14119a2c60cfc0f68343111e1fdc2ff91630fa6100c0c786ff0e6604644b3896f219246748f892a90faa20cc3138c2f0e4e30b408093fc8687458c19f81ed0076456c48e91a50e660e0219fc1ed0bfe297452f8ce11872100c0c78be116020b7c5bb83d3111e41fc66b830f211e1e8c48e916f22e603dc654923f19d90b7e0de93bf123a45cc4918343195107b619f81ed14a6295c16f955b15f90b7e0f68bdd0fee02845b985b705d61e8c6ed916f07a20e2caf782de83db1fdc2ff81ed0806063c37f953112ce46743ea83451bea2f5a1a2c5ff0806063c37f953112de47c4a8a8b2883db0d144478403031e1ccc4b3896f233a47c4482840d03da423c40443458fee17fc3e98403031e1ccc4b3896f233a47c43ea88330c4e456c5b6872716d623dc54f433f8bfe3384201818f067e2f8437f915b123a45cc8d2881b0bbe49e44918343829e57bc04f4341882a4af219fcb7706633bf458043278142100c5e6432587a21f049a34315803210ac59a887f051216dc0ba83c3067610e493188df029e47c4847831483d316dc0f49480863b0cdc5df4315abde2ff2187c6ff102e467c04f400980120bc2186cbdf050e33540de8d7085e31f6432d87b50dd90bbe04f8cd085d717fc8c042b3a2b624748b982b285d314ac2948b6b18be2db216fd15b123a45cc8d28403031e027c0ab92791332221463742cf844608741d042b9842603b215bc1e1013d0ace0de8ca91f1a0aba158c5bf259a1b92157d0af19a90ab62018b268557336c00c8c0285470e4c153429d84e63eea14dc14f02d632a48d182e6853302b47df405d8032017214bc3c518e108263c387ea8347572443f40a1a2c6028400c860b0412171c6f78ec52b06222c14b815115ee2c044c7847d23762bfc0d188090aae288a050d1630c1608247629583156a0a5c10485c71bde151c3058ec52b0600ac55c8ac30e5647a420180a0852f182c10483dd1d8a560c0c6420997de0822145cbf500323332144ccdf0032301a143cc3700322eba13dc7cf194108261fe860b0b8a18d410492fd24fa09ec141ca9700322a7a13dc60b0b8a18c42918def26d2222c13d80190506054457b8b010b0e00aa141c01915fd09ee5608ab52b922b0a13bc95f17b9099e03080652185098e0b0814c84bf17443ee4245ab922c8a121c6ff1d9908be2a484fa842f16cc0ab8e95039d085657a84bb15ed03460688bb083df21dc15b8024835b1824aed419b986200645d4418d959200645574187985a00645d2415195ea006455b41258e5211fc286411995922c0457f8809242e180c7bc4113882a30da088c31f276d03c617c80eda76207ba06ac15727d6496a052c40f014903462078179014902de1cb8ba4814b1bfc19d94df014a47aa059c72b165902962e9921a8143006419d8ab280f7006419e8ab080d303f4a57405da6e630da01dd1bb167900d65e19245178100c602a82b28003006c7588039007600c4182901700ba41c401a907700020dbc185811120060eb477a4001806a41dc01c800100620c1480b8eb105de0bb477a8fe70f5626ca02ec039000200c418290170076006c758830b200600d483b805d20d60dec77a87ab1fce0bb4573948480bb00d483b803900620c2c8018001060a405c01d801b1d6213b408f8ef506de1eac1768fe6806b00e418980318072006c758803100323c4c02e906b006a41c424f806920ee141c3af807a80d30c34801826305d500d602e906b1e26006c0188019006a41dc283806915f62bdc854950480d301748358f13006a41dc2838eb10072015400d803100320d3ca7f8cc9197601a480183010566405a034c0310032006c01d8c691d62095412f8fe720a643641c8838f20c641e42b98f330ace331a01aceb1007200ec00d80310032000403482ed069e00d456c40698d46257437587a929ce066c3aa405d807200ec00d80310032000402e806906de26fc56c405d9d6200e400084ed1dea00a4789803b0036017483b806906de0b0c16f9017227a43a49784069938a00e202ec03b0072006c75880310032000402e836f15b20bb401a405d8a8a257201dc03900760c2c01d8039003600c400c900300ba41ac050907700d23f9c14690710ebe2b9c57e40699d62093c01c803b060a400c05090771a8e22a442e805d20d6015c80b801b00620064016806900fe0a5c57e40a180760c4c01c4069806200641af811111c6063a02eceb100ae00e4000803b060a405c00d8031003213b408f8ef515fa0174838830f0f590176018801900362bec300800109da3bd412783351d621bec35a828d1bd63f9c57a82cb095a5234831403b8072006c758803100323c4c01d9003050641c402e907700d241ac3af849f0a0e01ee66090a9199501a601c803b20060a0c83882791fce3ac4016824f01a9017601c88db0077093c01d90711d620d8c175906a80773ac47898055049e00e400d828d1fce00b402e906b007641dc283944d11522174438807b01e206247d481d9041900ee7898039076601748358eb100720a347f3802d00020154127801b006200ec77a84f320c6) (q (ReplayFast.packedGroup 6 0x2af201dc0a1006e0ff405283810fee47044be88e122c62604193803b07a6028c0568019111e2fe430191af0f46373c5de86d90132277c11683932bc902b605091bb17b5029601d83fd006e0f4c2e680a1034e029407980ad00322af2056c3d30b9a02840d380a501e62bea052c9e90032293a01dc3fd007600dc1a3403b803200dc05083fd15f60ff401b87f7014600ec1a083808077028400c8b7100761e8c3e1881d19a100ee0508019149e293401d8cd12a3e0e2c2df855d0392188c3078d9309aa16f43f786c50a2d00ee050801916e205d401d83c507ae31b201dc60701aa370c92d80c708be220c1d894a0806f02b400c9163006e2b0c01b80ad0032458c05283b522c602b40788037007600642ff80a5081e0f4c05185af23b2474c94085df07820cd41758bc30f46066a056d16301e200dc01d83fd17c202940518b010b9a0f4c83f83b3037a297c52e85ff0b5e423c48e9173195207540a780c7015900ee1fe803a814b00dc078916307fa00ec05280190c362cda052d16307fa00dc078803b17c22ddc2ff82de80772ec400c8c38806f03c42ff80a3006e100c1fe80a5031e00645d0841312ca46cc21987a323364f841e08bcb0b6a22540b5803b178d029601b80a3014a02dc2098d17066e223c0d1919b1011068e2ff841312ca10cc1df8d17066a46cc3d1801923362eec0cdc0990db2277c1518996816f00dc05291bb2336223c2bb40ad8a9603dc1ae923f036a160c09c40a581e2029400c8411276616bc2da80b71751029601b80f101460ff4447819b07aa2b2201dc9df217100de078803b0806068c050842b041a00dc2ff80a5082616048d98d17055606ec0e0953105a60b5405683df07ca0f846cf8ecb1e8e3e2c1c9879706e63c9446688ed0f5e44247d540a58032091201dc0f107fa0ab41fe80a501e217fc01d82df1591029607883fd014a0ab65d183f31651029607880a107fa0834201818f0fee17fc051803b0b6e456c05282eb123a08841f183e50a7e1e8c8d295310df60d741fe915b123a45cc3618383013e100c0c7951f0dca0ab41c984df10590ab61fe854b05be1cf43078397185a185c61740f1a2c603c4156833f055a0ff4078916306610ab60789163055a0ac400c8ac28563458c07883fd16020ab605180f122c60ab400c840317a62cdc2db9481124e238420d8bc306d6247c91183fd01421b641e883c302ea065403982a71bb60e544ef42ada2c60ff40788b77055a335c3e1855d22c60ff40788be10b6e297c52e81c90c46028c8ad891f11ea1cf4af7860f072e364c667838b09aa0ac466242ada2c603c41fe8b7717c2028c0ab85ff22b624748b986c3234a49e41d7881a81e303c41d082ad20fe07246fa8423010a0e24167c3d302fe1f0c0b58f612bca0b3c02184c6871310441c493b287433bf4156c40301e210ac3fb85ff014602840d18ddb2b7600648d792450f460cdc4ef8b24834700640d182ac81e30e842df87c3039203c40bf83d320fe05ac7b081b5059e11644b540f187fa0e8405183dd156a02841fe82130806063c3e185bf0c4617fc078915b014a24741ef83e5234a18a484a87392a62277c37d8661060a20b2078c3fd136e26ec21180f087bb0e842df887d01450ac6292847d05610ebe37d83828743028c1ee83eb013e107c2ff908f123a4694a9886fb0fee16bc17587a31236155c201818f20fe07241e9817f0142263c4c987d3276610343148df500a62bdc0b395e50b5a025c0208af5074248e41f083af1a1d107e1e98e8087d70f7405180a107fa084c55a809f0806063c3fb85ff0b5e423c175891d123e1e8c8d292232a6202b41ef909502e216a44ef8a9f02ae2d940c883bf239e1f221eec0a307aa027a1ebc9df1bb50f562ff908f123a4694a9886fb123646743fb854b0fa620cc393835d0f1d0e0e0ab856b039e117c1c143b5911e2ffa1d9c88f19ad0eb635687908753152c3c787910d8a29221c4c5af10110aae4b38d1512dd02962ff915b015a23f2051c0a1014602940b9c3fd055502960519163014202941fe8cdd017f006460240a5814602841fe843d01460ff419386ff017e02941c0888f0ff61fdc0508bf90c06362a052c0a3017e0ff41c080a1064e46ec1c48173014a2f6a1c4c0a116610e06050837b986600645d54315a376309205fc0a301420dec21e80a101460dec18a8a81150a02fa1bdc0a107fa0c5405183271dfa1f4457d4327864e00641c0431587fa028c18a834781422f6cae48b30862b028405183fd087a0064201818f0e66259c8ce80190fee1f4c48287d525f21034664872702164534159c5370c51028e8b180a307fa0d14159831507fa028c1448287068e104c201887f06760d8e21a835f91b22594864919d0ba617446d3434797be223c9a48cd485670c541fe80a3056600641a142b3850e2f7c1598b74862b458c1fe80a3062a0d16671801918150c561fe80a305120c541fe80a3111e0d1400c8efd15810d16af08df501ce0d1218ac0a107fa028c18a801916ea376c2d48347229e1f0c1c5951e868f456c48f922302e2006466a82b70e3a496a18ac3fd01462f7c2018314868b33547908ccc868736dc59a429582162c2a0f6c60105bd07a614a8b7282332cac8f18b2c81a31e8c8b740a38232034405187f7235a25ec8f88db7003207b459940d18232) (ReplayFast.packedGroup 6 0xf3402cc03700770d649a6402f8b5e180495d891d0d8615ac48f922302ae05d40c8802f110a115448d919d0aae004c30a87d3007620cc485869b00b201fc42b885f08ae1cac5058152813f4dac55640398b82246468593e8804329dc3ec809e802700e400980d5003200849308330804300e406a862500421f649358a77013f00dc72c4013807237d401c817f010a027c40280131062040a04fc8310043035401c8019013e3bf44c74013802600844844103813e204406a80390c02006477e89932a020c3457e87d3020616bc3128f210e5614a407391cb081a18a2081cdf515ed027e00c803901aa3bf41e9817f0c02189430a899315fe2c044c8898d0fee41fc0e487d302b22414419840d0c52039c0858103059e2bdc013816710121cbcaf285570b5e423c03980970082246c48f81510386077447c850f094648e41b887a3099211840bb8483013d056678f849082ab05540ac417b844608740ed41118c4e14ac35b8e90820f107407640dd8eb240ea06acde1007103461ff91a6813f1cb476c817b090223c2029c6d728fd00e601c8db90c4a014c04f80c78426029601b8fa8813f00e402980370c4a027c1b384231bb603f40e081c507960ad4a5d8185101a0cbc85a8d6314cd027e0e4803900a600dc31186250846376caeb80fd069e0ad4a3c94bb0b3a0614a68832f1b7609246ef90bd01ba04a416f4039813e4dc401c409f8072014c3128ddb0b2e05c42d480a5013e376c2cb8037084652ec0e080c6813f0adc3d1809f23162d92052c039038200dc21194bb0c4a014c6ed859701a200645bb80a516e9034601b87bd0e6e49b43e640a58032014c3e986251bb605c42cb8037084652ec01c81c1014a2dbc063c2f910fa0ae2052c7f70032014c0c789b9136a00e43ab80370c0218542ab85af211e0bac48d891d0f4a1e9c8ce890b234a20cca98869b0dfa2bc44878b6d126a11f428286b916d61b5c2a19064807300e431280531bb616a42cb8037084652ec0e281c901e6029422e8015010a040c159897e814b0f4406a87b52aa500e600c8053031e00e40298805039200dc3128ddb0b5216740b88597113a498441287bd014a00dc0e4842301e603448ad891f24462474361891b0b6e185400c8a1f18e631ac3e98b6500760efc0638c6681a322140ab809e818f031c3f740a580322dcc5a78b7716de0ce4847892112a620143099303249e1bec3b88b6c8073108c029803906de00dc31280a48073014c00c803918e2063c66f8339017f00dc819403980a600dc312803906de02966e08000807302fc05283bf0c4a00dc8ad891f244616dc0ba819500e600e2052c0bf0c4a00dc00c8053031e456c48e91a5038a18046ed94bb0b2e16a40c280d1020e551c42180a505e2021410987c10a22292c3f787a91dad0346068915c820f33844038c72817f0064029818f006e18045ba8b73169e1bfc19c8a9f2a7a2dac2a282e92051014e2e7842100a502964e181112b9d014e05f8053162216dc9d08b1d290224748d291731236467458f87f7006e180405287d3120a20cc0838aef10361efc3718885195e073c56f83a71c9a0b541a9901904b23f3a029cb1100a5034e14280d2861b00dc4ab42df832e4f22158c19727950abe01b8f3a855b00dc6fc42ab9afe0012152c03713050a8e01b8e7c852f00dc3884295806e48ba122c037074508b601b839e83bb00dc1d241db806e0e720e1c0370735070633282a4837700dc8c641a7806e38e20c9c0370325068e2cd84d4833700dc0ed4173815e3d5206ac5bd12c21fba029d3a1017e03545908053020e2bca029c9ab134e456c48e91a522e6107401b89990dfe07242ef87f524f2205c8ba83f5029e1e8c1738375240e183c2bd859708ea014a06ac0bf01aa041e1e585f1083a11c41ba85d528f20ad401b94bb03920d3431183cd014a03c408192e5065e0ca40c28dbb0d5a377c4d690bd09da25fa081c10b010a040a078c03704760e9402282f481ab4e8405f915b1236467420e80d510fe1fdc3e987d510662ba4393810b09962d8206ac037083a4e840e480f32976456c48e91a512361ccc06a92e50b2e16a44d183cd014a1fbc2de896101e22b82079c80f259103c63df888481ab039c0e18294817f02fc9d08aa8817f2c449d0841d006e0f34224834d017d031e36589e2817f10745558aad153a1fdc39987d312ce25bc8ce91f10faa4be45518727021645342919554816f1b7435040a58f461f0c0f082e68147104c1b1405d8f8e334a01bc405006d00ee2ab81570ad6242c24a8190806f028401b8173007600dc8b183fd068900ee02e8037014600ec2158019080621fc0528287082602b421a833717822b0404c83d30db208b41ca839313be5792056c41306bd029601b803b003227c44f7805d2ab62b0201dc05d006e028c05283fd17be30dc1e9811302f207740a78aff111e55a4083803b0619029602e803707fa3bf457f405d80ba006401b834280bb00dc1fe8b7502ea2f7c0528113186e017415781dc814b00dc1fe8bdf16ea028c0508ddb015a2bfc0508ddb17be361c052828a815b277c3d187c3056d02962d38b7502ea18042db8c71052e110466186d70aa2574c039916d22b500ee6618525051500de8b180a1006e00ec05f803b22c6028401b83fd19b900ee01b80a107fa02941c0803b2376))))) (q (q (q (ReplayFast.packedGroup 6 0x77e0428df5002a007c07280d10b9a00dc7d48def041d074e3e98a8c831f021429a87450a31041e27690d281f70bf49f6800881930bc43e0851103b9024e2a8951c80ff0f1c2d785fd2576249c470891b247a10440ba83bb086e096c8f2405387a21b5411c40098012024c03f8019031e032451a80fb006e041c0e9887f03be014a0e9cd4503a6500c00d41df80fe024c576800900324e840c741d388b23a1c2ac4107801200641e6818e80ff002400c818f0126004c01b83cd005e223cab0887f230e01fc61587d3167616dc8c1840d0077112c01d820a8193002400c818f230e024c0048019031e03240178cb303a60ee40fb810683a703240048019031e00bc0498cb303a60f3449f41d381260024083cc2523762c4443f40c9812616fca0381d3019232cc3e1857902da21fc0498009062a024c51a8a3700120064083818e8193074ca03887f0b7e002400c818f0026223c3e1807f167615e461585b7029e1f4c8c188850191074e00494070032063c0ef81d3040207ec43f85bf006e0f343e1807f0af247d459d8c2b13f6053c0b681650bce17a42db88850fa6460c44a840d1a3634cc17541df801200640c781d303f6501c43f809300a5074e049888f0416002400980930f8600640c783cd146e16fc8fa85e70af205940b6817b006e106419593d48127024c3e580090032063c44593691d8e024c2a98523232a07fc6f48daf1962117c07d83cd1df61f0c0a787eb0d6a074c1938b3b1842309c2c38c1e83a7181c40881bd04f6074c44688f515d211f425085b9153903ee0048019230e063a049c00900320d049194053984a46ec659400980a6063c00484110435014e559805327422e82029c00903b2461c45940098012461c0048053179a2f4c559809317420fcc0e68b2680a7014c919409380a6575c5594053956600241008b27040e2f340fd8ba107e6461c5e9400980122f342e28b9115650026004818f00a621fc0498bd301f64ecc2d785b7061e0cc459340fb81262f4c0c7800900a621fc07d93b3156616dc2da8b271a562f1a07dcab3179e14ac8f18bc68127063c00487d9012616145e4409393aa274c2928529178e2f3c2e486d7197228b404983bf0699014e4e980fb179e1d1c07d8bcf0e160c3c559908f124e23840ef8bc90a4a1c5c5e3948f00a5077e847891b17a62acc0ef8d871741077e2918cab03be1c9c073851c81f7148c55989d513a614a4295834717922f1c5d0861309961724851954d01f611cc393830f10aa11b4655862117a50d1e55985290a562f2462f8bc6801300242db862f124e23848f6818e80130d1c5e98009031d0d368e9830e80132c9c4ea89d30b9a1f646b6897310fe2f3caaa892711c24a940048894868f063c55989d513a60d1c5d08db72ab62c9a1a3c34707e62c9a1a3c3471ab621fa1a3c7c726c60c3a1a0cda5031d0cfe01b95ce86632f244e98525156601445e341f1842607c2195c2bf08150c9e61581ff031e00645e9430f85ce063c00c8bca85730cd415c82c685d7105c29c42e994a600644f542df981e00645cf42cfa086411c845876b210d037606e9037207e1d6c82040dd81ba1d943af904481bb037481c42c79b561d8c3b4908885731d843b59082856f17b46e942b39eea3dc214dced7228e156a067c307060a033a142c6ff2a79020683a80811fcd09667a68fbf05ae3b4a124c5b70b6a2caa0f6c5b727b5075639381b8839f040419541c58d9a54da0e0c7db07f5066e4fa802f151906566988dfd04e2387a0c8c765205505de366953a829307740a481da81a30f3406841559fd6415c1358eb482a73e8c3b58fa4824b17dc2f484f905e613da084cbbd17862c941f98b9e813f1e4c273869280ff01fc447802e80ff0f3403f86250026105c01b871906da2c2203fc3cd082e1894009807f0416027c08480a9218a00ba084c625002601fc10584172afe027c3128037002601fc105802f0c0216fc3e181ed2bde364c17c8573029e090473d8ca91e8a45cc48e810904d63e4a084cadf0c4e2d42082c2ff05f608f48a440d1882e0342078c037089103a601b81dd102a0bda064c40d112a027e01b83c880db00dc6a7402fa6ae01fc8c382e70b5e1804017809f00da38f45888b20813f4f8458f406d8c020b9c2d7807f005e423c48e91a522e6246c47c81bd230e155c30a80f1134a26a40bc92d900da0cd41a6835315e62b8c37f8999061e54f465485e103aa176c3fc87a7160e0324a7380e9161901b617385af00fe00bc8c38601211e03c40bc92d901ce06f48ec840d13560f3404f907f123a1b0c06a8037020a2bccad082b506ee0ca419782a50d5a37444d682f703de0e1403680632bc9041617385af00fe00bc8c38601211e03c40bc92d901ce26a44d283cd013e204448e91a522e6246c47c81bd006e155c30a86ff13320c3c14d8ca90bc207542ed87f90f461e9c0ee8567019203a458690ad21ce054a074c52901d204940aa40f1a69200ba04fc5af1c7a027a017c013005e2c44569402fa30e004c56a898913162b441e685af0c021fdc017907f0fa6105c95d891b123a46748d287d525f21ccc5658727158e0d3415a832f0212041401284d1102a03c2017d18700262b543fb8a9903c21e9c3d2802e82b30b041944153a06241841638dad2019040e3de817a81ab088c10e819a80ff) (ReplayFast.packedGroup 6 0x11e2a580fd008e08740e4842301ee0862161c3731bb507a636c878c839b0d0c6054047808e010409c41938032004c66d4085871e0df487b405d85760312015c02b1736461c0f4402b9062008e0158023010a30241e48b1105ce301c8cd805d175902160158c0900460f240428bad111e0fcc59940858056008c02ed3a1157d00ae01183c90c0200bc015805d010a2e6c9df891d22e642bc6544085882a0fcc8dd8c9b24962e6202ec02b00460f2401786250f8e0ed2015c0230792004c02e802b168d017601183c9002631543e98a0d006e00bc8ad891b123a46748b9805d029e05b40b28caf110a49e41df8c17106a20cc56887c30b7e0da420687271b260d1c0e7842d06bd017601183c92bde00ba015c1cd15a1008e0118bdd07aa00ac61a808507be06f41f9841523b201745b9408580462f740158c3507aa02149e6897a810b0f540118cdf0fee00ac8e08c348057008c5ee801307b9008e1ea87d3005610441ee801905d21ef41618b33078616dc011882517f601fc8478085177e249c5f483d111c21b7421b833503250b0e00c87c717f617f416142e987aa1f4c015841107ba00641748c07159a2ccc1b7888f175a466c5fd42c3803216bc9f08efd17590a6e1619122824b0b0c14d4009824a0022225d3a5001103a6074800881a303440044449858641ca222c2c324fd01a6034800883df07bc004401d85860072002c2c30009110e161949288830b0c686410d8586043221ec2c325e50f2e1e580088877377c00442ad855a00221cdc39b00110e5e1cb800882bf057c00442ab85860aaa152c2a5001110e61618d52886b298c0044433929e002205ec2c3017910be16191fc88570b0ca5544298e9a0022210c2c31b1d107e1618efe883b54d4004441b935a0022205cd63001110261619494880f0b0c6894405a6f20022157c2c3055d100e16190d8880342ac00443ff8e1e0022179c2f300110bb61768008846b08d4004423b84760022171c2e30011038e071800885cb0b9400442db85b6002215ec2bd001108ce119800884830b0c12043fd8e1200221b0c36100110d461a8800887f71c6c00442ff85fe00221f5c72100110f9638a8008847b08f400442f585ea00221f1c2c30e49035e06b800885770aec00443e18e4600221efd27d076502862a980a10f765484a0343dd87660f245f7802a81c3038400443d790ea25ec41c4105820a00221eacce1003230221e4c3b30792316455f43c987660f2462c8b1d133e0d8a1e4c3b318b20f246448ad0879331648dd8b1e876710f41d98c4d03924e7458b43b396220ecc8c3843c877723441dcc411275d0ed644782e7076600bc2d785fd27c230221d9cc011a0a46ec68141eb83d600921d8c3830fdd0ebe6f88df7058a36f21d5ce3922610ea676e8e731df10e9e7d38f4505a63dda195c6f70471005600a832a820b00540824039802a00e21d2c015075103b600a80ec83df00540f740b1802a02c2140c015050100ce00a8032874700543ff4219802a08621d0c015080d0e7e00a83aa873b0054217439b802a204a1cbc0151ba10e5600a890c834700540d14393802a21521c5c015286d0e2600a8a48870700549104381802a1d221b9c01524610dbe00a955a86cf00542544363802a2c0a186c01506190d7e00a8538869f005458a434d802a3ef21a5c0150da10d1e00a9532868300546064331802a1cea193c01512c10c5600a9120861f005456b42fd802a4aba17dc01523b90bde00a923e85d7005492842dd802a3a3215ac015246d0ace00a90ba84f7005437a426d802a425a11cc0150ccd009600a802484573aac3af8eac82ab0554115826d04de3a9a115d28b1fb5086e15a8008840f03ec1838ed683ef124c36f40c3802a168c2ce80672242030c01241df997632fc664852719b1074ea828afa83370acc7c241978b2216843f6418f869600220b7c221043a4d749c7800882170bdc2ad800881cb179c9dd40cf802a08849b640858b6617f495d892711c2246c8ce923d0aae05d41e187d3082246b41dd91e5086e20e491c87fd0e19008e5d68b3307e6302200fc34f0011005600f80850a6e199400a8023039e065a00fc01f130e00644c9401f831e034400a801f01ca11742af80cf0216375c068865d0ca21c9401b82068217033c042810b083a008c00a92e50b2e07240ef8459033605bc68d85e708a5066e068818f16220f3406780850216107497285a90b2e2b6c0cb852308b6117429087270436002422c81f7070e1fbc2bc86b50336074c017898683a72a2454281d30dfe34820fbc18f0cba1944068801f002a2c443928037019e039422c82dd2771033e0688015003e03940048651019e07dc0fd8353047107de0c780d1002a007c07281df010a116422e865d0cb2194439281f70b1e082c298840906a61b7c6a240cf831e034400a801f01ca00240ef80850c3e117432e855f0ca2105c06782eb04f61c9420088050c2611340fb822a85d7034400a86511576090213dc015003e039410380a1041620b211cc241040e110c33641fb806e07ea10dd2710109077e05280851bea077c8c38b1103be081453684591ec20b9c0cd821b005e16bc9f089ce843728244f491bb1511077e0ef820e840f002407d80cf1dad077e0ef81f6840317348a0942683f7256417d800883ef021422c845d2bd9)) (q (ReplayFast.packedGroup 6 0xd741a8835b06ae3f9c2218241009637641e98d232bc902f61ae835b06ae2b6203acac108da2b0a01ac03720a500761df8075006e0d741a8835b06ae4da401a87b5017a110406d801d0426299c7ae8301099a0e741c186c525ee1aca06dc0bd26d20d441ab8441006e0d441ad835d2b720c0c18280bb096210f422781c307da036a05ec03706a202049b4803706ba0d441ad83570806110c1cc84fb0f0e08046ec403580ea0d441ab817b055e00d43cf839d0bf2179c0bd820903461b1422a837f01ca4b1c97a403586ae0d44157817b00ea02f4220803503ba052418383010176011401284cd06ee0e0c11c86c5282902f61048075006e0d441ab84fb0806020201ac95506ae0d441579369034e0a8c01b835d06b611040ee82cd006a011405e860f1d2d00d616681a7066a17340028f5d034206640aa93f50032094c01a4155859a06940cc847127ea094a03ac07504420c04378877b0f064d6cad992f707061acc17d40758f064bdcad9935b02aa12043bd803706ba0d441ad93690e0e0e0ca1382fb04261acc03a83091acd05561ab835b06ba12040aa80372b664da438380b1062202a43e482131cf5055624083571a4a1e143bd878306ba0d6c9b487070e2613cc188838326b60e8497b81ab05f6165c0aa86b306160c2438181f1042211fc7d743118b9a0c42240c03706ba0d4400e821d27e111fe208840f183511ce20184fa88e3083c187c30f18d90a0e1e2802a838f1bdc375810a805f27bc00c8a5880570a0c0159187155900ae0e38a9f01a200bc55584730dfe00ac9b48aa708e22a648dd8a9688e711cc23f8aa31d8e2a9c0178aab12de47c44b3919d0fee52042bf85b510662a84393945c88ff11cc4b3919d038e2a7c20b802f15561fdc4de87d5005511ce0178aab2a62181c54b402f88e62a5c00c8a9f235655840178aa688e72a5c00c8a9f08e6040c1054473952e00640098a9f15d62a9a238c013152d11b600c8a9708224ecc2d7849086c7004c8dd818c82070d8c1e6810288d302844044467811a0092230c2c10471001e01b800688bb52642bb445b806e38d222cc0371b35115e79782cb1e590f661ec95b28353403c0d49028816702cc59b44558caa19342df83b088a7328c6d640718b3a16642b18070853f0a7c75b444f807a01140d7444d8f0e1e0417f4437882210dc46c88df233a47c4216d38d2359105623d851e87c30cd419d80e102710f7e3e9871e8657198c19543c982f20f221eec3c301dd0ec60bd83b0802b088400a410d821a0342161c22105850bd69c782f48447088c3ce8238834716840d14281806e0a021eac5d723590f261e485d90bae1f721e4c6190fa623c444942ff9dae0bfa1dad1bb15fd0eb6024811686df2fac00c8cc280e301c4012435f8d520eb21a1cdbd1c560b4c6fb42cd9be238ac1668dbc86570bec2de431187a60e82187c01317690bbe18a83f885d33b4c7df82d51f090b1e19d82b885871a8c19542b995f6004c55a415d8d060572158c75d210d029e24980a683db006417741d383a651740f68afc84930ad4aa341ed95f614a457b41cd83be006417441c780322a5a0b9c019166d03fe187929e81ef1adc3ba40ef8fa628e2034c68b07c5016e0e48218808f011c78e8023006e01a402d853701fe132c904821d000241ac02089fd056241c4188876b2065016e023806901fa016c0098f1d00324e8466480ef19ba1fdc01b8023043a072421180f71dfa4b94079821916e2165c3aa804f008212ec35184bf197d01a69d08f1d008e008c02d8019002633740348119806e41da034c7270e5631fc664405b81de011c0118f1d2742016c3938c7f04ee0ae42ff80690a8a0d0c313891b124e467447081190e5603f4aeb84231baa04cc1978b372b9a086a08cd1bd17ed01a602380231e3a016c3938c7f057201a4163811080d303bc02380231e3a016c3938c7f05724e8413b849300d204642948110823304645fb4069a41e0e3c7bd405b808e008c78e93a100b62f6c034852b0a522f548f18bd680d303bc9d08f1d00b62f6c2ff8be1008e008c10e87d325f225ec8f8862703da4d2c5ea8b2900a215da02dc0ef008e008c1af805b0fee05cc0348411106e25f44708f1d0822011c01192a504662ef2034c04706be008c0778173003e038402d80fd00d2148c2958529027607d408cc119036f542ca8a4173806e1bfc83b907501d71a2c14d4069808e008c78e8069006e0cec088903302620002034c04701de016c0db85ff0fee03f4070801f01d605cc03481f5049234a20b9c12f2bad03ae0ec90871e2a3bdc81e8139027605cc4fe81f511520734840405b808e008c78e8c0501d62fdc294805b17da06de2a28111806e41aa02dcf1d180a011c01193a101de03ac5fb85ff01fa08740ec86271242254caa280e1003e0dbc02d8111208e1bdc5e181c7046a06dc161436f867a08cc5e141cd9b3218fc80240ef9e3a0d7c9d08193180603f45ef8dd5039903ae29b899c80b73b948238f0b000602bc430886b01de03ac281805b0eaa1ab47fa435f9e3a00dc3098047043a1ef441488271002200c34583e10002110c1e883270fd50d1e0e4842327450d0e5f6872b17c50ba61638bf10a4e2f9a163c52b0a522f8a15ccc050e562fc206ec0dd05721d9c16342e7870612ba023c35d008d071e06c81c72a19) (q (ReplayFast.packedGroup 6 0xdc79644ad806e3f9a255c0371fc912a601b8fdc81f700dc07d410b806e042a251c0371d75128601b8f30893b00dc6fb449b806e409224ac0371f3d124601b8d9c891700dc8154483806e4142240c0371fe111fe01b902888e300dc7fe446d806e3bb2234c0371fbd119e01b8f0488c300dc7ab444f806e3fda223c0371eed10f601b8e7a883300dc77143f9806e3a721fbc0371e1d0fd601b8f0287e700dc1fc43f1806e0fc21f7c037201d0fa601b8fec87b700dc80443bf806e39aa1dac0371e010ebe01b901c875700dc78443a7806e400a1d2c0371e250b4e16981d287430c2c068439d806e0344a9781d2803700dc00d436f997e004c5ea43638032004c664429f806e0a7a1afc0370392108c1fb40b5806e02d2114c03727e1073e01b8f92827b57bca01405b827a00dc1fd93e709ea1384389870726ae016a05dc3ed0451016e01b8e391aae4da422d83e9006e4f9c01e8d570176111402d8fa8827b00dc1fd93e71aae138427a935709da13cc389870706c600dc0d38d5726d2116c1f4822127ce02ec1af81cb027a073c08b435f806e355c11083410e7e0d7c8358fe71d62418c83b864b20050d8e110936901be02941888212827b00dc6ab93e70176045c09e805b806e355c11093e70176043c02d831104190d8601b8eb084a300dc9fd902b04a23f821aed07f08cd01d603a8abc85c3062c02b427da65a09020d9c50705c1052e24c81b32af105160a581450459096e12d805780ae20fa076c04101da09f4326824082a700dc0a9435ba6d236b20edc03727dd000601b83f11b5a4f9c01b871900020fc46d681db0de210bc22489e109da4bec01182cf0eaa0c7c28d897f0b260a54318947c852b00dc0a98f84846300dc9f34147806e08c2000c03707324f9c1ad881f0732000421e8037017602e469c83af226100061ad8821103e0d741cc803704a6088406c80010ac6051c1d54001806e0a54ac182f700010a5614a94b286b700dc1cc835b1aad0d761ae80370732355a1aec71706b71bc41578221017610f417d82210cae1cfc1d24253806e355a083c03700e6041c068810d079a094c00294770cd1041e8b180d126d2008c08185c515c2041c1abc03729f10d4601b9070868700dc7d2417b806e1a04019822307e9020601b8f72808b02040bd801d008a1e4a0cbc037003a0e9a0bdc03702f5012e02587ea810300dc040801d032d0b0e01b95b8838f00dc1d34197806e042c05d83431a6a10f426d824509d64b9a092c6d9006e101c83a8fe705a600748194045803a00dc36c84070096042c02282450d9e1b1401983431a6a1f8c1f68d51032d011601b80450db2101c08586c50d9e012c3f181250a96065e3c781c706560b0a025c0370db2012c203801d02161b1436780330686065c0ed83ed06ee0b0c6a8878e82f7007417f404b8d9e1b6418e824102f6012c116431d806e02020bdc6cf02f61b14185837708c10c2e01b8d82861300dc00041f1806e07c2181d59b08890b561b082a6859b04cc14c42c59ee23d341628f84857308340238212855f1a1c14742a38b8a041a147c6f107c507c60f8903285072dd461b8cdb07e6338a12fc28f0885064612f87690321097e83287672051095e20c83f0847f1504873422987de44c210ac01d0f1908466aa85d304bd0826594801316e107c60f88201806e3bd20f8c2d503a700dc83a4015806e0724211806d002a0fda0d5c01906760c720d2c75501b906666368019177905de00e894a829317340a4415587a6579420481dc82930f6c0bb4113843a088408540ed84fa51a206dc28b0a4e0dba050d163006b00d456480a115f62ad430080db10122c0401b898f06c635540dc8aff0e4e39bc0e940db81422bec2d785fd16024f8401a8ac881432c0455a803515920ed42348ab5006a2b245808ec715ee028457a854d0a122bf2050cec715ee00d45648b010b6211f41e44035806a49f415c40358572475415c9369057200d44049163160203b405040358572044c0d68afd0056036c15c85bb006a2bfc3fb8def11160852089d369057103b615c80ed26d22bf2076c2b903f21594076828315b20efc0158ab50b66155c57f817502261b0c8d2896d0e661e8c11981dd029252cc21d41138fee1f4c30c897510924be43ea847b0e4e378c57b40ed956a0ae40fc802b10122bfc3fb87d30c3216cc2ab817524b622048ce890b25f211ec393936915fa1f5499c8af681b7458c58040a18b8a2bf40158aff16021fdc3198541042900d605082b8803b4da41ad835d006a00dc1a880db003a1c4cadc8303060a18a206dc01d0d1e1a1493780db06b64ada06dc351006e007401a868b0ca608fc0768303104502f60898ce2806b4da401b835d06b6111a016c2210582092200ec01d034e036c0168155003a00d2016c0bd26d2036c00e8199006e08a40d58225006e0d741a8835703e24fc4adc87570f061dec83b90710d2e19c40d286bb1d6224d401694c883e300641ae835b06ae0c1c18190a71786084c8e141ab844a00dc1a887570f0a1e1cadc8305060241d47899071200619dc7334199803a066401ac3d30069069627981aa8333036c0d3801d02ab00dc8298037044a0d741a883570eae38d40aa80a909261b5c838819904ae28f49f84199883e34fc5188f1282ab08946c28eb101a6241a06dd369006e) (ReplayFast.packedGroup 6 0x40c981c1033201fc0a840a3860a126a03fc001021a00646db8b2b00fe2fa477e818701460cec21941c1a4fa064a03fc10d26d201fa0d2c6fb083601ea0c9c001034a061c0868019032606641ee8b2b04062ada0d2c10d00322fac3fb8193033207e40d24193821a00645f58411021a0064312819317d2345c19d833d156e10d403d41a5ab762caa0b4c37103490436086927d00022bd4000810d02d23c7461641698002330c0009163198a46ec5ea410d80022904086816903810436000810d030e2f5452081c126a633148dd830d1985070600081c1198a2dac0868187033216dca7741c1a2c200046618bd5021a061c8b191bb198905a60008169219204345ea81872552458c66241698002246c4448199021a2f540c38601211e06f43168cbd02a2077c2ae860f02d207046619243248d07060008bd52376331440583a283571b641e8823305a9064e8b1801900fe2fac0cc8bed03562f9444781928357066403f801917d623745f6407f803206644ec870b17ca15d43de95190a620a5c595807b0e0a0e0c03f833117d9069620883c302ea0eea0ccc001197e00645f34193836e2caa0c8c001042505661e18436821320c400c951900464d846a6954d156d01ee00081590032458c5e1807b033204240c982df251a246c8478190832704240ac80191dfa2ac2084c00102b200648b18bc30fa6104403d8199164a04242db817507862b3421181c9178214641b883b711aa234c8f88977085906464478bba82b3458c0008c73176a01ec1878c0f037a06646a491bb1c7a476463885b518d6501c2358c6680f7000403d801915b22d9c000815900f60064638860b0a9218dc0fe91bb181d0566000807b0032458c639407b80f61d042a48ab080f74da4000916317862ed40c9807b02b2064429e84310c722c920c9d163173e4da403d816302b106460008bb500f6056429781ab020214f4305940b23c6038498484cb21660f820acc00100f62f045e187f70a5e2ee4a058b250976222c5db407b80022f045e18bb50a5e01ec92241298f020342092c47f07f21264268410f8002064c5ef410d80020dba083c251090209a4275410380b60bfa079c001115d039609282fe81a313541b084990221031e00080c681931de40fd40bb80020e32054c7d9019101b609380a480b305f40b081b4809700040ef81cd00322fa45f9852507650056118868f002a110c1844015846e1a3c28a81f1051e207c184800102de005415f835d071900ee0208308800b13f43f286cb05fa4862000c4170076000402c804b1946001406884f707e2145c38c836906da100c6d684fe80b300141ac84171ece043c0908001043a034403686850872101c13f815900b101b6002918706b2105c7b3810f02520484000821d01a22aec2018d250882039403689bd0c9a193c1cf81a5004500060028359000100ee62c80048003105c588839d26ae034408682af034e116c11884f501760004122401180b6006a002c3cd0022034400282c303fe3b14445803b03220d4c08380a88077001401d40f18c9e569a002c01101e2001407980d104524da437881c081e7040c00240f18546001200dc0bf05a612b2002c005082e0d4c0784005800a4d3c00880d1082e24449eb80f300362c440e0831c8037006c068800506050706ad983e2800b004406881ff045207fc9a780d10322143c8c380110382001420f801a838317340e082050eaa539c62983832b660b0a102c6eb058500160ff80d1082e00141998cb5049907fe06882bf03fe111400d41ffa69e0344008831d01a256cc0aacb11051d043612980d08077034418e801182aa007401d8abb021a114c2e280a503fe081401d8abb034e116c1e6821d01a20b041058685069e090400886a684171fac3f887db05f505561e68190807705549b48abb021a05540528ca3043a00ec29d8257087e082c0fd83d90e0e0c420aacabb01a2328c08680a502aa14e429d415587422aec65180d1089204341e680a5111648343f58509087e055229dc03b07e10e8655d810d07410046006801088a72aec229804b014a034420181f1087e13dc28b84fe8a7310fc28a40a981520d8214ccd25053105561ad851480b30c9c0e283830655012e1c38c5d00770e1c1be838501a21fac8b781550322012c068841700b2244401d93d725ca03cc18280690615012e3f587830095064620b80f0806f00dc0c84257806e095a1c6c037071914d601b87e88a6300dc6da4113806e044a22bc03708ad14a601b8818835300dc0d44083806e020a226c0370899148601b857c83af00dc0eb44b7806e12da228c03708a10bbe01b82ee8a3f00dc4a34519806e4e8a1a3c037068d081e01b8206845700dc115416f806e05ba01dc0370075041601b8104889700dc22540f3806e03ca060c0370181074601b81d080bf00dc02f4143806e050a28bc03713c1145601b8d6882bf00dc0af450f806e3622286c0371a21142601b8d668a0b00dc7e542ff806e0bfa20ec0370839101601b84048a0700dca004501806e36a227ec03726410bd601b82f489ef00dc92444ed806e3b6a275c0371f8913a601b8ffe89c300dc77544db806e3c3226ac03720c5134e01b900c89a300dc81344cd806e417a264c0371ff5131e01b9068898700dc81744bf806e3aba25ac0371de512c601b9000895f)))) (q (q (ReplayFast.packedGroup 6 0x29fc294824f0146036402b818b08ae128a06cc3e9059613b2068cb910611028e25782e109d5024e272801509de56141844015803a004600a801109e6024c18485c517220082049c0210022028c049807e802300840e98015024a00440d68023006e037c06c80d10d0656bc27881d3006e054435186ff02260e543e182ab047e036c23f82c903e20fba068c125035a034403f423f85fa499a0f8c6f704ae4a0a0d6c01111160c22008c125002a00cc068801100fe051c9ca8406824b152c0254015802a07c2029c60d0611005628a8021002a04940d6814702721a2418b80f9051e201422d81a702de231c029804f062906b6092804b0041049600a8021047e04e418f8790802b0d8433f86f102de005403f8125085e0e0c365832b04d905ee2a78308824b005403f80210de2151409c80f902de0e4c18d80330d8e0d2c0d6817b0b790056010801502721e04025c5490611005605f81250042124c00a813f01fa0c7c080831704a200cc02542518de20942092c0150de20494128d3690e8210ba092c493002a0494010813f01fa0c7c08083170146012e0ef804b031211c4263846d0052096a00ac0210cfe1bc40b78781023a10bc30988050a9213640118015088e0ce403d83270d9a32341f68491068108fe2728781047d090e445807e847f150c28f807e83d7291c21e41b7823602920d6c5950b4a4fca0c6d3c3004104d609a802082d30a64162415182a21da43ad84c282a30ac423f40c1818213a201cc373007104a613982610901042624183af04ba113a083c3bf08ce09541fa40c784a2041c27440ad8a1a1272051c1290a3d02862a8807e8073067c0f54035a19a08fa015c48500fd0086050801900421f4c1404021814600ac00c8281007200640109369004628e4208818d236e00d43fb8ac0814700e400c802123aa06340bc91630cbe2b0a01cc01900424da4011916315860f0c01581ad24fa2024560860302a100d621181c9068e100419d81688043008401a80191586028c5608abd036e00e2051c021006a00644c280a300460c3406340a3804200d400c8abd1586028c0c680ad0826090c4048109254a01ea121c18d004200d400c8ac326c62af2051c0c7100a008401a8019158610441e595e108460d7c12180a2804300840504283847a042a010c02103f20634212840f09290a068b18ac284ff170c03f4277863e0c4c17a4269838e00645d34257856a1bb2011d163004509365fb80190399000600083628493000415c40bd800202f20f6c00103d9091600082828413000410440db8002036a01ac0010069028600080a0805f0004017424380020b1a11bc001068908c6000837a844300041444215800209da109c0010515083e0008286831b00040c6420d8002376a105c001227108160008a4483ff000452141f98002083a0f4c001149905de000817683bf000410641cd8002333a0e3c001185d07160008cd08383000466641998002336a0cbc00119a9045e0008b74820700045bb40e580022ca205cc00117bd02c60008be0813f00045d14081800230e203ac00119b9014e49d82a100f501161bb82ee8073000401a801900e900ce00e803309e608c4019870700a6100c36c87b9033100ce00e804500664da401c81f305fe150c348804f08f2000417f888f05720ba201cc01d00664da401c80810002072404f408180660204058807b003a00e40298103021602e418c81cb05ee039449d4103803a139c3c740b18066020400e803902164da40588103022e048418c861c822f007427381e8820700040e4820c816300e40cb4081806602e41d64039806602e402481170002100c01980b909ce012400e8053008a17e42f4936903d2020418f81cb062a360415c8367007241648734081803a0202029c21d0442014c10e82210585014e2798228808b007401985f9016e0114201810305fe139c05880530e86544a081c0b70d121c1c02940b7822613cc0b74045806617e402280b18e6a28aa01cc1810071027e10681c6808b00cc02987130d221a343418477008a368418a40538e860922019c03300a6116c0d388c680a700cc029801d00b5014e01984ef09ca014c04f836b01621b64aa740b18bd602c4873821d0f724c2c1e88eb905b902c604e83d1016d027e019805326d2027c87380b1079e031a058c21d0e0e02c204fc03309de1a24272805326d211ac03f810303820a34210935b00020e642b78d27013d070610e81c10f6e4f741c441c1a6d2495406341038002097c14883cf013f084c7dd8e83093e3eca019c033003a07c2029c01d0806040c019c4e709e607040298403013e00740858d2d0065027e20184f30d1a1a0c00e809e80a7071427984e706d60734348868302161e3418c8052839b07141b584f30382139c0ef810b039a00ca0efc4f3038a13c40e084e70f7217ac2f8836b02261b641e8878d0de60ec43e182fb178a1aac69d41c58382071410e869105661cfc0e284030d92139c2798214839b1cfc0f441c5838213cc27380450d1a0074022879b0226042c0198a670d8a1e320e0c45b09be13c40d385fa8137026c03f4147828e069625e807e83330f4410541938a8201fa0c3c233054d00860008020821b0f4411982ad038a077415e828080ff01fc086801922c62fb20a8c243237a25f447084111d9a4a940d2407f814a) (q (ReplayFast.packedGroup 6 0x21e0438020811f023c01040f581ea0082083c115004102a60dd80a8820b063c086400b8b5e002a081c1690335028e00980a281d72c4407540ff962210ba07dcb11089103de249847880ff130403f40f1897201fa077c46b00fd037e2a2807e81b71b5c03f409d813a01fa06cc6cb00fd0346369807e819b12cc03f408b811601fa04bc09700fd032e244807e8193121c03f40c18b9201fa05ec173020502e60898104816b2c4421540af84360fca051c625111e02ea04cc6dd00fd024e04c8020810710740104037806e074a03ec139004101b60278315118d00a618a86ef005101a627084a905a21342026c1e30099015e87384e521c501465108000809b07940f3827a80931024000402f8042012400c804d021e083c0de819922c608dc0178245017a38f48ec85b500a2065a026c05700d2083c5af93690442458c0264069a2c64da41108069009b0134109406980ae458c11b804903aa517202bc07f0092006403481170b72015c109802102c6083c29e9163046e04040dc83c90e4e1052034c0490032015c109802102c6458c05e80570426008429e8203290e179403f80490032032c0cb85b10aae058c1079163046e186408084a70a361c9c23d87d302f20f5a02bd3690442458c026c021046e1cac024805703fa013202bc2370e560124aeb804d8372083a024c0a522c608dc024802f009a015c107928d123601a460181f90422423c5fe806d00a3014403f406d8a4a55a41094069a6d2013202bc04900ab07d4010404da2c608dc05c841100920884026807b254a23648ce928d07be083c6fa8212809b0124026805384060082026cc03009205248b18237005e223c192834f17fa0acc16085af0bfa0d7c9f0820e80932cd40ba80b9078601241078423009a086c1e5844b067e1fd41b882370772234c213404d8092083c0e48423166a012c60181910416165c2d3804d22c608da026c5b70c2a05d405c87d302b20cec19b8c0700f6361c69d821300fe11f4292862f123646741ea890a809707f40104049966a02e40ec81df0092458c11b936904420cec218404981722cd41e18049084a03bc11b4049966a02e41e1844b06e2458c6c88236808f0af400a4045821204a4060848a806b0074064832c8063172c03f402d847a0f94085402984720acc02240158216094c1ff4011806602aa005c5fd25810016223843d04ea0d0a000c021000201b40084001802a0d84000882b000a002c1008029006212a41fa8035005a051c280867f004e14d424c80af00aa141c0d9886f10da21cc86d885b10c6240c232846300fa0334296867903c100b60008035040200840168010806b001401880210022002c01a80230df60cd415482d9117625441aa809300f500d600586f106c200040188021002a12a4002814708d210bc24c805302f601fa018c021010600c40148201000a0d8400a8001105600441278255044e05dc1808307020e132425880af009600d4238403184020b2c0008361016a0adc018826f04d609540e883db01a60362018c20106c200a4000829f00420b2c00a84d30cfa20ac008814b0a0200b609996108053000400883050451009e588829a80170d8400a80010022074c00580291402074c07d80270b16436c47f84992b560132014c0010022015c0104027860a1482005c4e105ae12a2002c001063a00540028010800300540088049000200163c28783028d00061008011002a0d84013804900020014005828d02ee1724068400b851a05dc07880690f7a050c08f81330769001600a8011028e008408f84db07ee35bc233400186c2009c00a8011004200040a38133014611843d6834280030084025804906c200840738137005a009c002811100221bec112833500020462002c011034e0124345828d0482116c10e801505361b8435180530a2600142e480ff08de42f2000c021015e015407380290e4e06cc283833329fe21bc436840d10c6033400c820503fe002c0df800104d24b4444888bb00620b62000c1fd000100b6024868b0df6089400a8011066a0aa46d682d90a2622e445d8951060e0d5403d8023005a011c04981470d6a1dd43b7850704d24a3412640938a46151407b807e80930d840138015009200440a380db0126008206dc0db09c213243d684cc81b7008409983a9068635bc23040a3804200540a38011012704cc0f5408381460042024c30b03a6009c008828d02ee0c1c024878704020e9c08c811111d606dc1d2404980220a340bb8015045e0c22013c01104f20c040bb8027059a004413c8015028e1a1413e403589324ed40d94027802209e43458241001a0054013801104f200740bb813300f6008c2a2807f0d6e29fc1a14027a8ee051a00ac0210022007400a80110046009c024812b024e0c2401a80830d06137c285408383a6141418384510eca12da026c3070099009e0088027004600540e98011040e01343ad8a0100af04cc12c404d896a0b5c255402786aa100a00acb1100420134013801509e61a24008829b07c61394235847501060d5402b40838022075c25f8241051a08ac011405780fe100c0788501093e020a026c689002a139406d4027802a13cc344809321ce11e4013804d09ca13bc26e805701b70a3c3a0830881470d5403d405780fe00442808b1103ae127c224842b0536020cae280f10a6a) (ReplayFast.packedGroup 6 0x36ec04c8130802b00e483f801300160f4c0dd8b11005e010c30287f70fa6005400095e5043646ec0c08231007e16bc84793b312362474206919d234a4be407487270476010419740158072001c04d4013801600e41e981bb000e05fcaf28097077a03c2006c03907a6001c01880a90017001c588802f0072006400581e907a6059c0b080f1046246ec03a82f10f82034489f400b8086053c005845f000e00e404d800d01b604ba006c039000e026c1844007801a001c011852b002e004c052801501c200340098017000e008c29580a5002a006c01482ac803700340098017000e008c29580430b62423c48e86c30c0a00e41e980d5014a005449089530b9a01ec35b801b00b200b401481fb05ea1bec345876d0e4e00f4af28181004a03d403e8035065900f6003803907a60e643f5956d0fb607da014c00d0026005c00380230a56029400a821a803700340098017000e008c29580430b62423c48e86c30c0a00e41e980d5014a00540d3891f11ea1734039819d010e023c08384a5008e11ec2d587db0fae02e200acb11005e00e400086ff01e6024c08981d3009a076a003c00d002e010c847891d0d86004c01c85cd0b6218140d383d301aa029400d807b005206740d080f3007a0054003864d08861f7a01ec00d002e010c2d8908f123a1b0c302803907a603540528029020e023c00980f3010e069c2e6804720fe086c18a80251aee07ec377839b071500a602185b1003601ec006908f123a1b0c302803907a6035400b85cd00020164014802d004a03e4070812100f900b61e9805480530aec06b802d03f60ff4188401b8072024c00081aa802f2c44017803f00710036006801f001a003e052811500010036052803900320f4c0d381e90b9a023403d8017033a068400680150c9a1954221801b0fbe003c0564015802a10240768044802b077400d82fb0de20052006c039014a005c0d0819d001a023403d801907a6069c0f485cd007a08ec11e81070212011c02e805f03f641fc0148d770049017e15d82bd004a0bec11c83790459017635386b10089011e2b185ef0be60174012403d8342067403d83d3034e17340ee81c3008e1f0411187df0ac600f401282bb01ae0bd201ec1a1007a001a00bc08d00f600e41e98001002e015611d8264802f00e42e6801907a60164000800d011a01ec0f480250576035c07a82f503f601f411e8017006b017c3c086a903ed005e51f832d006a032a006c0170002003200bc0870071003601c8181011a01ec0528019162200bc1e981a70b9a00340378055046246ec03a87d9032a16aa006c03900320604046807b07a6069c0f485cd147e005c00680f901c20d24038807d0d4e048409c851103ed023601c80950146023412380010851025601c8167012a00040718104814700e4051809300020aec06b82ac81e305fc1c040a3807200640f4907f004900e601c80190145010e01c80190086028e10480ba80870064051888f0389010607a8024807f0cd4085801d003e01ec01180010252026a01cc1890072004c05d40398072000400f803f00f601041b080bf04ea0d42020c361061201e406d403f807200040d58308807300e40788041008600fc0ba8073024608c400c80fd14d607147308157042e045425782d1094103c607880fb82120292078c123046203f40918231003207a40c4820d0392549c1b940c7818e11cc17f40c7809a0bd4378800f009a031c428946901e200cc07d404d8d16110a01cc123046200e400f80fd014a0424026801f0082022610d82f4809b048c1188189041a108c0c2818303dd00e60918231003207a407e80910112013408480d70071013600c8123046207a409a804d0276108c10c413b8576543209ac01903d2067c012812d85760ab2091c18903b202ea07fc0df0259037606e80ff038d040e1c295ee81ff012c91940dda2c607348dd927d0381028e05181ec81a7165c2d380f081971a8c0fb40c581960d9403f40a182ba04f2031d475014d003e02d80fe800b034c12781231aea0014692868b001e040c18b825f0269003e12782e5018a0fc2002cd7502460014512832306320fc2002c13b1aea048c223824f000a0b8c0074005800a01040118d7503f6018c069824f0632037405083d3014d04ee6ba8447049e0ce408183190046048406e412386fa034a062c3210189034e09f8446818b087c179813500c6010417783150bea0314012907f014e037c091400f81a6040c00294690d5e003c07082f4801f018c00740dd81ba04ea069d46b0286040c202845901a5050e21e8271039d04fe14e81ce82771e34011413985fe113433f81f6816b14cc2659369016a371a008c37f00220fea05ac6eb016904de07a80f905d504ce000801f01c201f2098c18f030d04be05081a4825b038401040b9872e02e2095c053264d04a62ff8284824f007c0c6412580fa008407e81de823b0474080807c804304fc01041238276008206fc0df004102860508020813b0274010408b8116008204dc09b004103860708020803f007c01041218a96008208fc5490041047629b8020823714f40104119823a008208bc11b004104560968020822704bc010410f82620082086c1230041024604880208203040401040fd81fa0082044c0890041042e1aa802081f303e401040d781ae0082084c1210041))) (q (ReplayFast.packedGroup 5 0x116c10e80f7011601b404140038466069c027869108b608742f387f50bf2202c159800301de0324070803d01be0dfc0a08005032609fc095804b00f6068c06c85ab00fe03140b88073020e543485f802506ea0fc42068007005e004c1e08e9b017a00b42d992748027006c00c8029002600aa017c07b00460cf401c801b003200a4009c5b32a860f14a9140078046001c01a833d078e49d46d985b30059001600180df01c20dfc1768691043a0acc40581a7009e116c0028569019a03fc03e806701ea009483f8248800b202c01e800301be03841bf82ed00461a4410e82b3019203bc00280570025001606f809b04920a52001c03d043a1a4402780f7000a000caf7838f05661a948a74003846601ec01186b702060874159823300f63ad4826807700f2038477c800310ca21ec0178f37071e0e6422a40058d22013c07b8103007a086c002403d81c20484008400581c2001408784e503f5001607085f90d220874159880f06fe0bb411980e1034e0284348804f01ee01ec10e800501c2069c083950d007a123c03082e6807b029c01282eb0299001e00380b28073001c22e4035800e0852018c00713b900be003815a8007001c001402d800e2ffa015c0070aed00a600380e48037001c0584019800e027a00bc27f0b7603da00ac02316220d5c0174013849203fa006c0310b8203da005c0f90629001e006800b08fa001c9b480230a4e004c070860b023e007c10d843b08160a9403d86b7002a005c07b401581c2086c0fd86fb05ea0a940af816f015613e40048015098a133c057885306ea1c9c012824b01f20cb200bc013003e001c0099227002e0f9c2dd82f90016038405280530036057c00c401b8026489c00b80071df6038408f813700f900661c187c304ce0d3409680a6802f007c05b4013800e4da4011811f001a02945888001005e045408486ff03a6004c293827f013a031c03d40139622076c1ad81a8801b001c052800d0c12004c00b8007023600040838109016a147200bc00702363bec0b681650f8636c430485bb0202086c00f8017016e12343a58751069d005ea5a82828027001c00c80dc801b001c00c80dd000e046c080800d02660404003811b002609fc01593670a35004e0528109049e001c08d8053002500560b7840b015e0ddc11c40138c164c2426592cb014d003608080070236029403d800d0122042404e860b0a3a132c8c880b509f20fac07b400d80f6042c0038101023601f400080e08017090c003c039000e026c00c800d002a01d4009808102f2010c2d792d901ce06f48ec840d00720f4c0058007162200bc00095e50436060401f832f0652) (q (ReplayFast.packedGroup 4 0x2ac0048025000a00741e98085017500161c3800504c602ea010c5e30bde13e200ec0e1034e004c00e400b8032007c070816f002a19fc1ff8383230a0fec011823505260264366832700fa0474092856101f203d42e6802513da05f42d59449001500760b780250cf60e5c0a286a68033005433f8021003a055402880190451008600a80490cfe016c0aa8252802b0054006c0e1003e003427d4015802a006e07d800080330434000401589f600cc00a401783b601a424b850280270d9489d807c801b000c17f400b9c8a37fc3b18e5c800b0e641c390f68007002c0708003034e013c348845b043a001406f84e309ae047c00380f70bf6072418a800d03be049a006c04f0d2200340c0925502d60e440da400581c2007c002807c8017013c10e80130016000c00280170032045c83f804f01c2069c22d88c703f603e4067401981c2008417682db03e60fcc1be8385035d005e83f8691009e003410e80df09c6046407b80c302d606c2009c01302320292009c00501c2000c0d3804f0d22116c10e80130bd207240e5831503e6030c03582ed07fe00840ef8017070616aa002c005000f044c0524005800a069c0278691043a004c18a806100ca001a009c0e1034e116c00188c70105001e070821d03e60ffc173400581c2000c0d3804f0d22) (ReplayFast.packedGroup 3 0x2048408f800706110006000800f0009000600280010012002c0088955000a00cc27d93690006003404e8093002e0924052400d809a140c0ed8069092e034c04d820d017500260118005000600dc167802701d61a24004800b0a0609dc034876b083200c41d5400b80360012004c003000a000423f81db0212054a002c003003e00341fd8023017e0d443b5811080070064070801f0112006400a918507f600ec00c80e1002a0b948c280030012004c00583fb003e19fc00280c10b9a032c0318124802703d4a86400581c205bc33f83ff0706069c00180210026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37052 : (runProg 6 (evenMask 217) (s37052,get4 s37052 0) p37052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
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
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [30, 39] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h27 h30 h64 h78 h87 h90 h91 h93 h102 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3137 109),(R Z7536 u30 30),(R u1 Z3 1)⟩,⟨Z820,Z4228,Z820,Z820⟩,⟨(R u93 Z1549 93),(R Z5183 u78 78),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2333 45),Z6494,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z165,Z3432,(R (R Z7836 u64 64) u128 128),Z165⟩,⟨Z1021,Z4694,Z1021,Z1021⟩,⟨(R u43 Z1802 43),Z5407,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2550 113),(R Z6777 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3694,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1175 87),(R Z4867 u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u102 Z1995 102),Z5862,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R Z2755 u38 38),(R (R Z7059 u16 16) u30 30),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u107 Z547 107),(R Z3974 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1338 90),Z5028,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2214 43),Z6206,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2878,(R Z7340 u16 16),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3201,Z7647,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4288,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1608,Z5215,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6568 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z188,Z3496,Z188,Z188⟩,⟨Z1038,(R Z4742 u8 8),Z1038,Z1038⟩,⟨Z1858,Z5480,Z1858,Z1858⟩,⟨(R u49 Z2591 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z390,Z3761,Z390,Z390⟩,⟨(R u87 Z1191 87),(R Z4903 u8 8),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2048,Z5986,Z2048,Z2048⟩,⟨(R u102 Z2779 102),(R Z7178 u16 16),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z602,(R Z4036 u8 8),Z602,Z602⟩,⟨(R u90 Z1357 90),(R Z5058 u78 78),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2236 107),(R Z6264 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2942,(R (R Z7363 u16 16) u30 30),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3262 u128 128),Z7679,(R u65 Z64 65)⟩,⟨Z932,Z4554,Z932,Z932⟩,⟨Z1663,Z5293,Z1663,Z1663⟩,⟨(R u49 Z2495 49),(R (R Z6650 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (R Z4766 u8 8) u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1888,Z5757,Z1888,Z1888⟩,⟨(R Z2653 u60 60),(R Z6919 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1223 u23 23),Z4930,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u102 Z2086 102),(R Z6066 u30 30),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2821,(R Z7296 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u45 Z631 45),Z4102,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u27 Z1418 27),(R Z5086 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2272 107),Z6318,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 (R u90 Z2987 90) 124),Z7399,(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3372,(R Z7778 u30 30),(R u65 Z116 65)⟩,⟨Z998,Z4600,Z998,Z998⟩,⟨Z1745,Z5323,Z1745,Z1745⟩,⟨(R u113 Z2518 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3619,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1126,(R Z4797 u8 8),Z1126,Z1126⟩,⟨(R u102 Z1979 102),Z5785,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2681,(R Z6962 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R u90 Z488 90),Z3861,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1240,Z4960,Z1240,Z1240⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6130,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2847,(R Z7320 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R Z749 u16 16),(R Z4166 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5156 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2312 45),Z6372,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3080 124),(R Z7456 u30 30),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u109 Z3145 109),(R Z7588 u30 30),(R u1 Z16 1)⟩,⟨(R Z824 u78 78),Z4236,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u90 Z1558 90),(R Z5189 u78 78),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2356 109),Z6514,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z173,Z3451,Z7843,Z173⟩,⟨Z1026,Z4704,Z1026,Z1026⟩,⟨(R u107 Z1819 107),Z5413,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R Z6784 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3713,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1179 87),(R Z4883 u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2009,Z5956,Z2009,Z2009⟩,⟨Z2764,(R Z7109 u30 30),Z2764,Z2764⟩⟩,⟨⟨Z565,(R Z3982 u8 8),Z565,Z565⟩,⟨(R u90 Z1344 90),Z5041,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u43 Z2223 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2887 u128 128),(R (R Z7344 u16 16) u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3207 u128 128),(R Z7654 u30 30),(R u1 Z36 1)⟩,⟨(R Z904 u26 26),Z4330,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u87 Z1618 87),Z5220,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),(R Z6582 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z192,Z3505,Z192,Z192⟩,⟨Z1042,(R Z4747 u8 8),Z1042,Z1042⟩,⟨Z1866,Z5495,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z6849 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z394,Z3765,Z394,Z394⟩,⟨(R u87 Z1195 87),(R Z4911 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2057,Z6002,Z2057,Z2057⟩,⟨Z2793,(R Z7186 u16 16),Z2793,Z2793⟩⟩,⟨⟨Z608,(R Z4047 u8 8),Z608,Z608⟩,⟨(R u27 Z1362 27),(R Z5067 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2240 107),(R Z6284 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3321,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u87 Z969 87),Z4566,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1673 u128 128),Z5301,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2502 49),Z6682,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z255,Z3557,Z255,Z255⟩,⟨Z1099,(R Z4774 u8 8),Z1099,Z1099⟩,⟨(R u45 Z1905 45),Z5769,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2661,(R (R Z6923 u16 16) u30 30),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z440 65),Z3821,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1227 u8 8),Z4935,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u102 Z2090 102),Z6092,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u87 Z2828 87),(R Z7303 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4116,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u90 Z1450 90),(R Z5095 u78 78),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6334,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u90 Z2992 90),Z7413,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3380,(R Z7784 u30 30),(R u65 Z126 65)⟩,⟨Z1002,Z4656,Z1002,Z1002⟩,⟨(R Z1756 u38 38),Z5375,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2522,(R Z6732 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z318,Z3635,Z318,Z318⟩,⟨Z1131,(R Z4806 u8 8),Z1131,Z1131⟩,⟨(R u102 Z1983 102),Z5803,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u49 Z2694 49),Z6997,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z500,Z3874,Z500,Z500⟩,⟨Z1244,Z4965,Z1244,Z1244⟩,⟨Z2176,Z6138,Z2176,Z2176⟩,⟨Z2856,(R Z7325 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z758,(R Z4172 u78 78),Z758,Z758⟩,⟨(R u93 Z1506 93),(R Z5161 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2317 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7478 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R Z7600 u30 30),(R u65 Z21 65)⟩,⟨Z828,Z4246,Z828,Z828⟩,⟨(R u27 Z1579 27),Z5201,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2361 109),(R Z6534 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z179,Z3462,Z179,Z179⟩,⟨Z1030,Z4718,Z1030,Z1030⟩,⟨Z1833,Z5468,Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6794,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z382,Z3721,Z382,Z382⟩,⟨(R u87 Z1183 87),(R Z4890 u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2020,(R Z5966 u16 16),Z2020,Z2020⟩,⟨Z2771,(R Z7141 u30 30),Z2771,Z2771⟩⟩,⟨⟨(R Z587 u16 16),(R Z4011 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1348 90),Z5046,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2227 107),(R Z6244 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2891 u128 128),(R Z7351 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3211,(R Z7658 u30 30),(R u1 Z40 1)⟩,⟨(R Z908 u26 26),Z4346,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5271,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2482 u128 128),(R Z6594 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3521,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1067 u29 29),(R (R Z4752 u8 8) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1877,Z5501,Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z398,Z3774,Z398,Z398⟩,⟨(R u87 Z1199 87),(R Z4916 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u102 Z2076 102),(R (R Z6026 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z2809 u23 23),(R Z7229 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z613,Z4056,Z613,Z613⟩,⟨(R u27 Z1367 27),(R Z5072 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u43 Z2244 43),Z6296,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2973 124),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨Z87,Z3328,(R Z7736 u30 30),Z87⟩,⟨Z990,Z4573,Z990,Z990⟩,⟨(R Z1677 u128 128),Z5306,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2509 113),Z6696,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3572,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1107,(R Z4780 u8 8),Z1107,Z1107⟩,⟨(R u109 Z1930 109),Z5774,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2666,(R Z6930 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z460,Z3827,Z460,Z460⟩,⟨(R u87 Z1231 87),Z4943,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2094,(R Z6108 u16 16),Z2094,Z2094⟩,⟨(R u87 Z2832 87),(R Z7308 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4128 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u124 (R u90 Z1454 90) 124),(R Z5100 u78 78),(R u124 (R u90 Z1454 90) 124),(R u124 (R u90 Z1454 90) 124)⟩,⟨(R u45 Z2300 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3016 43),Z7429,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z139,Z3388,(R (R (R Z7790 u30 30) u64 64) u128 128),Z139⟩,⟨Z1006,Z4674,Z1006,Z1006⟩,⟨Z1772,Z5380,Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R Z6765 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3642,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1139,(R Z4811 u8 8),Z1139,Z1139⟩,⟨(R u102 Z1987 102),Z5838,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2714 113),(R Z7005 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨Z1254,Z5016,Z1254,Z1254⟩,⟨Z2201,(R (R Z6168 u64 64) u128 128),Z2201,Z2201⟩,⟨(R Z2864 u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z775,(R Z4184 u78 78),Z775,Z775⟩,⟨(R u93 Z1513 93),(R Z5173 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2323 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7503 u30 30),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3181 u30 30) u64 64),(R Z7634 u30 30),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4254,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1601 93),Z5206,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6554,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z184,Z3488,Z184,Z184⟩,⟨Z1034,(R Z4734 u8 8),Z1034,Z1034⟩,⟨Z1850,Z5475,Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R Z6809 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z386,Z3756,Z386,Z386⟩,⟨(R u87 Z1187 87),(R Z4896 u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2043,Z5974,Z2043,Z2043⟩,⟨Z2775,(R Z7174 u16 16),Z2775,Z2775⟩⟩,⟨⟨Z592,(R Z4028 u8 8),Z592,Z592⟩,⟨(R u90 Z1353 90),Z5052,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2232 107),(R Z6256 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2916,(R Z7358 u16 16),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3236 u64 64),Z7674,(R u1 Z44 1)⟩,⟨(R u90 Z924 90),Z4362,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5276,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2486 u128 128),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u65 Z225 65),Z3527,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1072 87),(R (R Z4761 u8 8) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1884,Z5508,Z1884,Z1884⟩,⟨(R Z2649 u60 60),(R Z6901 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z402,Z3799,Z402,Z402⟩,⟨Z1214,Z4921,Z1214,Z1214⟩,⟨Z2080,(R Z6040 u16 16),Z2080,Z2080⟩,⟨(R u87 Z2817 87),(R (R Z7291 u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z617,Z4083,Z617,Z617⟩,⟨(R u27 Z1384 27),(R Z5081 u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u43 Z2251 43),Z6310,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z2983 124),(R Z7390 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,(R Z7770 u30 30),(R u1 Z92 1)⟩,⟨Z994,Z4582,Z994,Z994⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5317,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6705 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3614,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1117 u30 30),(R Z4789 u8 8),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u102 Z1972 102),Z5779,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u124 Z2672 124),Z6939,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z477,Z3833,Z477,Z477⟩,⟨(R u87 Z1235 87),Z4950,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6116,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2841,(R Z7314 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z724,(R Z4154 u78 78),Z724,Z724⟩,⟨(R u124 Z1458 124),(R Z5151 u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2308 45),Z6358,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7449,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨Z161,Z3413,(R (R (R Z7796 u30 30) u64 64) u128 128),Z161⟩,⟨Z1016,Z4688,Z1016,Z1016⟩,⟨Z1781,Z5401,Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R Z6769 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3680,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1144,(R Z4862 u8 8),Z1144,Z1144⟩,⟨(R u102 Z1991 102),Z5855,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2731,(R (R Z7030 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z3884,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u90 Z1290 90),Z5023,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2205,Z6190,Z2205,Z2205⟩,⟨Z2869,(R Z7336 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z810,Z4194,Z810,Z810⟩,⟨(R u93 Z1517 93),(R Z5178 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2327 109),(R Z6460 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3111 45),Z7526,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3139 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z821,Z4230,Z821,Z821⟩,⟨(R u93 (R u90 Z1550 90) 93),(R Z5185 u78 78),(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u45 Z2335 45),(R Z6498 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3433,Z7837,(R Z166 u8 8)⟩,⟨Z1022,Z4695,Z1022,Z1022⟩,⟨Z1807,Z5408,Z1807,Z1807⟩,⟨(R u113 Z2551 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3696,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1176 87),(R Z4870 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1996,Z5864,Z1996,Z1996⟩,⟨(R Z2757 u38 38),(R Z7073 u30 30),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u107 Z551 107),(R Z3976 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1340 90),Z5036,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2217 43),Z6214,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2879,(R Z7341 u16 16),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3202,(R (R Z7651 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4306,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5216,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6570 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z189,Z3498,Z189,Z189⟩,⟨Z1039,(R Z4744 u8 8),Z1039,Z1039⟩,⟨Z1859,Z5488,Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R Z6839 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z391,Z3762,Z391,Z391⟩,⟨(R u87 Z1192 87),(R Z4904 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2049,Z5990,Z2049,Z2049⟩,⟨(R u102 Z2780 102),(R (R Z7179 u16 16) u30 30),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z603,(R Z4044 u8 8),Z603,Z603⟩,⟨(R u90 Z1358 90),(R Z5063 u78 78),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2237 107),(R Z6270 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,(R (R Z7364 u16 16) u30 30),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3263,(R (R Z7681 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z936,Z4561,Z936,Z936⟩,⟨Z1665,Z5297,Z1665,Z1665⟩,⟨(R u49 Z2496 49),(R (R Z6669 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3550,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R (R Z4767 u8 8) u78 78),Z1095,Z1095⟩,⟨Z1889,Z5759,Z1889,Z1889⟩,⟨(R Z2654 u60 60),(R Z6920 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z429,Z3816,Z429,Z429⟩,⟨(R (R Z1224 u8 8) u23 23),Z4931,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u102 Z2087 102),(R Z6068 u30 30),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u87 Z2822 87),(R Z7297 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u45 Z633 45),Z4104,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u27 Z1419 27),(R Z5087 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u107 Z2273 107),Z6322,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R u90 Z2988 90) 124),Z7401,(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3373,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z999,Z4616,Z999,Z999⟩,⟨(R Z1753 u38 38),Z5325,(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u113 Z2519 113),(R Z6715 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3620,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1127,(R Z4798 u8 8),Z1127,Z1127⟩,⟨(R u102 Z1980 102),Z5788,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u49 Z2682 49),(R Z6973 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z489,Z3866,Z489,Z489⟩,⟨Z1241,Z4961,Z1241,Z1241⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6132,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2850,(R Z7321 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z751,(R Z4167 u78 78),Z751,Z751⟩,⟨(R u93 Z1500 93),(R Z5158 u78 78),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2314 109),Z6386,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3087 124),(R Z7457 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3147 93) 109),Z7593,(R u1 Z18 1)⟩,⟨(R Z825 u78 78),Z4237,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u90 Z1563 90),(R Z5192 u78 78),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6522,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z174,Z3452,(R (R Z7847 u64 64) u128 128),Z174⟩,⟨Z1027,Z4706,Z1027,Z1027⟩,⟨(R u107 Z1827 107),Z5464,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),Z6786,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3716,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1180 87),(R Z4887 u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2015,Z5958,Z2015,Z2015⟩,⟨(R u102 Z2768 102),(R (R Z7117 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z579,(R Z3984 u8 8),Z579,Z579⟩,⟨(R u90 Z1345 90),Z5042,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u43 Z2224 43),(R Z6234 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2888 u128 128),(R Z7345 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3208 u128 128),(R Z7655 u30 30),(R u1 Z37 1)⟩,⟨(R Z905 u26 26),Z4331,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1625,Z5221,Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6586 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z193,Z3506,Z193,Z193⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z4749 u8 8),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1873,Z5497,Z1873,Z1873⟩,⟨(R u113 Z2613 113),(R Z6850 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z395,Z3767,Z395,Z395⟩,⟨(R u87 Z1196 87),(R Z4912 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2066,Z6010,Z2066,Z2066⟩,⟨Z2795,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z609,(R Z4048 u8 8),Z609,Z609⟩,⟨(R u27 Z1364 27),(R Z5068 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u107 Z2241 107),(R Z6288 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7370 u16 16),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3322,Z7706,(R u65 Z69 65)⟩,⟨(R u87 Z981 87),Z4568,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1674 u128 128),Z5302,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2505 49),(R (R Z6686 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3559,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1101,(R Z4777 u8 8),Z1101,Z1101⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5770,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u124 Z2662 124),(R Z6924 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1228 87),Z4936,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u102 Z2091 102),Z6096,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R u87 Z2829 87),(R Z7304 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4118,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u90 Z1451 90),(R Z5096 u78 78),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2277 107),Z6338,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2999,(R Z7414 u30 30),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3382,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1003,Z4660,Z1003,Z1003⟩,⟨(R u102 Z1768 102),Z5376,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2523 49),(R Z6739 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3637,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1133,(R Z4807 u8 8),Z1133,Z1133⟩,⟨(R u102 Z1984 102),Z5805,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u113 Z2708 113),(R Z7002 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3875,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1246,Z5012,Z1246,Z1246⟩,⟨Z2177,Z6140,Z2177,Z2177⟩,⟨Z2859,(R Z7327 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z772,(R Z4174 u78 78),Z772,Z772⟩,⟨(R u93 Z1507 93),(R Z5163 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2320 109),Z6404,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7482 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3163,(R Z7601 u30 30),(R u65 Z22 65)⟩,⟨(R Z829 u78 78),Z4248,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1582,Z5202,Z1582,Z1582⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6538,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨Z180,Z3463,Z180,Z180⟩,⟨Z1031,Z4720,Z1031,Z1031⟩,⟨Z1837,Z5469,Z1837,Z1837⟩,⟨Z2574,Z6796,Z2574,Z2574⟩⟩,⟨⟨Z383,Z3722,Z383,Z383⟩,⟨(R u87 Z1184 87),(R Z4892 u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2021,(R Z5968 u16 16),Z2021,Z2021⟩,⟨(R u102 Z2772 102),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4012 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1350 90),Z5047,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2228 107),(R Z6248 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2892 u128 128),(R (R Z7353 u16 16) u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3232 u64 64),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u90 Z920 90),Z4348,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5272,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2483,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2483,Z2483⟩⟩,⟨⟨(R u1 Z206 1),Z3522,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z4753 u8 8) u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1879,Z5502,Z1879,Z1879⟩,⟨Z2626,(R (R Z6873 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z399,Z3793,Z399,Z399⟩,⟨(R u87 Z1200 87),(R Z4917 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u102 Z2077 102),(R (R Z6028 u64 64) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R Z2810 u23 23),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z614,Z4064,Z614,Z614⟩,⟨(R u27 Z1371 27),(R Z5073 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2246 43),Z6300,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2975 124),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨Z88,Z3337,(R (R (R Z7740 u30 30) u64 64) u128 128),Z88⟩,⟨Z991,Z4574,Z991,Z991⟩,⟨Z1678,Z5308,Z1678,Z1678⟩,⟨(R u113 Z2510 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3575,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1108,(R Z4782 u8 8),Z1108,Z1108⟩,⟨(R u109 Z1931 109),Z5775,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2668 124),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z463,Z3829,Z463,Z463⟩,⟨(R u87 Z1232 87),Z4946,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2095,Z6110,Z2095,Z2095⟩,⟨(R u87 Z2833 87),(R Z7309 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4130 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u124 (R u90 Z1455 90) 124),(R Z5101 u78 78),(R u124 (R u90 Z1455 90) 124),(R u124 (R u90 Z1455 90) 124)⟩,⟨(R u45 Z2301 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7433 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨Z141,Z3390,(R Z7791 u30 30),Z141⟩,⟨Z1007,Z4676,Z1007,Z1007⟩,⟨(R u102 Z1774 102),Z5381,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2527 49),(R Z6766 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z328,Z3652,Z328,Z328⟩,⟨Z1140,(R Z4812 u8 8),Z1140,Z1140⟩,⟨(R u102 Z1988 102),Z5841,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2718 113),(R Z7006 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3881,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5017,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2202,(R Z6172 u16 16),Z2202,Z2202⟩,⟨(R Z2865 u64 64),(R Z7332 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z776,(R Z4186 u78 78),Z776,Z776⟩,⟨(R u93 Z1514 93),(R Z5174 u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2324 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7507,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3182 u30 30) u64 64),Z7637,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4256,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1602 93),Z5207,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6558,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z185,Z3489,Z185,Z185⟩,⟨Z1035,(R Z4735 u8 8),Z1035,Z1035⟩,⟨Z1852,Z5476,Z1852,Z1852⟩,⟨(R u49 Z2587 49),Z6819,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z387,Z3758,Z387,Z387⟩,⟨(R u87 Z1188 87),(R Z4897 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2044,Z5976,Z2044,Z2044⟩,⟨(R u102 Z2776 102),(R Z7175 u16 16),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z593,(R Z4030 u8 8),Z593,Z593⟩,⟨(R u90 Z1354 90),Z5053,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u107 Z2233 107),(R (R Z6258 u16 16) u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),(R Z7360 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3258 u128 128),Z7675,(R u1 Z45 1)⟩,⟨(R u90 Z926 90),Z4364,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1654,Z5279,Z1654,Z1654⟩,⟨(R u49 Z2490 49),Z6607,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3528,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),(R (R Z4762 u8 8) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1885,Z5754,Z1885,Z1885⟩,⟨(R Z2650 u60 60),(R Z6908 u30 30),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z403,Z3800,Z403,Z403⟩,⟨Z1216,Z4922,Z1216,Z1216⟩,⟨Z2082,Z6044,Z2082,Z2082⟩,⟨Z2818,(R Z7293 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z618,Z4084,Z618,Z618⟩,⟨(R u27 Z1385 27),(R Z5082 u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2269 107),Z6312,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z2984 124),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3353,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z995,Z4584,Z995,Z995⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5318,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3615,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1122,(R Z4793 u8 8),Z1122,Z1122⟩,⟨(R u102 Z1973 102),Z5781,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2673,(R Z6950 u30 30),Z2673,Z2673⟩⟩,⟨⟨(R Z480 u26 26),Z3847,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u87 Z1236 87),Z4951,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6120,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2843,(R Z7315 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R Z746 u16 16),(R Z4156 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u124 Z1459 124),(R Z5152 u78 78),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2309 45),Z6362,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7452 u64 64) u128 128),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3415,(R (R Z7816 u64 64) u128 128),(R Z162 u8 8)⟩,⟨Z1017,Z4690,Z1017,Z1017⟩,⟨Z1784,Z5403,Z1784,Z1784⟩,⟨(R u49 Z2531 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z333,Z3684,Z333,Z333⟩,⟨Z1145,(R Z4863 u8 8),Z1145,Z1145⟩,⟨(R u102 Z1992 102),Z5856,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2734,(R Z7053 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z3885,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u90 Z1334 90),Z5024,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2206,Z6194,Z2206,Z2206⟩,⟨Z2870,(R Z7337 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z811,Z4196,Z811,Z811⟩,⟨(R u93 Z1518 93),(R Z5179 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2328 109),Z6484,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3113 45),(R Z7532 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 (R u93 Z3141 93) 109),(R (R Z7556 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z822,Z4232,Z822,Z822⟩,⟨(R u93 (R u90 Z1552 90) 93),(R Z5186 u78 78),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u45 Z2336 45),Z6502,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3434,(R (R Z7839 u64 64) u128 128),(R Z167 u8 8)⟩,⟨Z1024,Z4696,Z1024,Z1024⟩,⟨(R u107 Z1815 107),Z5410,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),Z6779,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3708,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1177 87),(R Z4874 u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2002,Z5865,Z2002,Z2002⟩,⟨Z2762,(R Z7086 u30 30),Z2762,Z2762⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z3978 u8 8) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1341 90),Z5037,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2221 43),Z6222,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2882,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3205 u128 128),(R Z7652 u30 30),(R u65 Z34 65)⟩,⟨Z883,Z4312,Z883,Z883⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5217,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨Z2435,(R Z6572 u30 30),Z2435,Z2435⟩⟩,⟨⟨Z190,Z3500,Z190,Z190⟩,⟨Z1040,(R Z4745 u8 8),Z1040,Z1040⟩,⟨Z1862,Z5489,Z1862,Z1862⟩,⟨(R u113 Z2603 113),Z6843,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z392,Z3763,Z392,Z392⟩,⟨(R u87 Z1193 87),(R Z4905 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,Z5992,Z2054,Z2054⟩,⟨Z2782,(R Z7180 u16 16),Z2782,Z2782⟩⟩,⟨⟨Z604,(R Z4045 u8 8),Z604,Z604⟩,⟨(R u90 Z1359 90),(R Z5064 u78 78),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u107 Z2238 107),(R Z6272 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2952,(R (R Z7365 u16 16) u30 30),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3317,Z7682,(R u65 Z66 65)⟩,⟨(R Z959 u23 23),Z4563,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1668,Z5298,Z1668,Z1668⟩,⟨(R u49 Z2497 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z244,Z3551,Z244,Z244⟩,⟨Z1096,(R Z4768 u8 8),Z1096,Z1096⟩,⟨Z1890,Z5760,Z1890,Z1890⟩,⟨(R u124 Z2659 124),(R Z6921 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1225 u8 8) u23 23),Z4932,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u102 Z2088 102),Z6076,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u87 Z2823 87),(R (R Z7298 u16 16) u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u109 Z657 109),Z4108,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u27 Z1421 27),(R Z5092 u78 78),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6326,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u90 Z2990 90),(R Z7402 u30 30),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3375,(R Z7782 u30 30),(R u65 Z118 65)⟩,⟨Z1000,Z4620,Z1000,Z1000⟩,⟨(R Z1754 u38 38),Z5326,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2520 113),(R Z6722 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3632,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,(R Z4803 u8 8),Z1128,Z1128⟩,⟨(R u102 Z1981 102),Z5801,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u49 Z2687 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3868,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1242,Z4962,Z1242,Z1242⟩,⟨Z2155,(R Z6134 u30 30),Z2155,Z2155⟩,⟨Z2852,(R Z7322 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z752,(R Z4168 u78 78),Z752,Z752⟩,⟨(R u93 Z1501 93),(R Z5159 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2315 109),Z6394,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3093 124),(R Z7458 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3150 93) 109),(R Z7598 u30 30),(R u65 Z19 65)⟩,⟨(R Z826 u78 78),Z4238,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1572,Z5193,Z1572,Z1572⟩,⟨(R u109 Z2358 109),Z6526,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z175,Z3454,Z175,Z175⟩,⟨Z1028,Z4708,Z1028,Z1028⟩,⟨(R u107 Z1828 107),Z5466,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),Z6788,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z380,Z3718,Z380,Z380⟩,⟨(R u87 Z1181 87),(R Z4888 u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2017,Z5960,Z2017,Z2017⟩,⟨Z2769,(R Z7138 u30 30),Z2769,Z2769⟩⟩,⟨⟨Z585,(R Z4009 u8 8),Z585,Z585⟩,⟨(R u90 Z1346 90),Z5043,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u43 Z2225 43),(R Z6236 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2889,(R Z7347 u16 16),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3209,(R Z7656 u30 30),(R u1 Z38 1)⟩,⟨Z906,Z4332,Z906,Z906⟩,⟨Z1630,Z5268,Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6588 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z3517,Z194,Z194⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z4750 u8 8),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1875,Z5498,Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R Z6851 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z396,Z3769,Z396,Z396⟩,⟨(R u87 Z1197 87),(R Z4914 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R (R Z2071 u8 8) u38 38),Z6014,(R (R Z2071 u8 8) u38 38),(R (R Z2071 u8 8) u38 38)⟩,⟨Z2801,(R Z7193 u30 30),Z2801,Z2801⟩⟩,⟨⟨Z611,(R Z4052 u78 78),Z611,Z611⟩,⟨(R u27 Z1365 27),(R Z5069 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2242,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2242,Z2242⟩,⟨(R Z2971 u26 26),(R Z7375 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3324,(R (R Z7726 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R Z986 u91 91),Z4570,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1675 u128 128),Z5303,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2506 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3560,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1102,(R Z4778 u8 8),Z1102,Z1102⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5772,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u124 Z2663 124),(R Z6925 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z455,Z3825,Z455,Z455⟩,⟨(R u87 Z1229 87),Z4937,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2092,(R (R Z6100 u64 64) u128 128),Z2092,Z2092⟩,⟨Z2830,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4120,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u90 Z1452 90) 124),(R Z5097 u78 78),(R u124 (R u90 Z1452 90) 124),(R u124 (R u90 Z1452 90) 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6340,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u43 Z3011 43),Z7424,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3384,(R Z7787 u30 30),(R u65 Z128 65)⟩,⟨Z1004,Z4668,Z1004,Z1004⟩,⟨(R u102 Z1769 102),Z5377,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2524 49),(R Z6748 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3639,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1134,(R Z4808 u8 8),Z1134,Z1134⟩,⟨(R u102 Z1985 102),Z5806,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2712 113),(R Z7003 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3876,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1247,Z5014,Z1247,Z1247⟩,⟨Z2178,Z6152,Z2178,Z2178⟩,⟨(R Z2861 u64 64),(R Z7328 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z773,(R Z4176 u78 78),Z773,Z773⟩,⟨(R u93 Z1509 93),(R Z5164 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2321 109),(R Z6416 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7492 u30 30),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3179 u64 64),(R Z7602 u30 30),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4250,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u27 Z1591 27),Z5203,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6542,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z181,Z3465,Z181,Z181⟩,⟨Z1032,Z4732,Z1032,Z1032⟩,⟨Z1841,Z5471,Z1841,Z1841⟩,⟨Z2575,(R Z6797 u30 30),Z2575,Z2575⟩⟩,⟨⟨Z384,Z3733,Z384,Z384⟩,⟨(R u87 Z1185 87),(R Z4893 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2032,Z5970,Z2032,Z2032⟩,⟨Z2773,(R (R Z7162 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z590 u16 16),(R Z4024 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1351 90),Z5049,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2229 107),(R Z6250 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2893,(R Z7356 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3234 u64 64),Z7661,(R u1 Z42 1)⟩,⟨Z921,Z4350,Z921,Z921⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5273,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2484 u128 128),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u1 Z207 1),Z3524,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z4758 u8 8) u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1882,Z5504,Z1882,Z1882⟩,⟨Z2628,(R (R Z6877 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z400,Z3794,Z400,Z400⟩,⟨Z1201,(R Z4919 u78 78),Z1201,Z1201⟩,⟨(R u102 Z2078 102),Z6032,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2815,Z7266,Z2815,Z2815⟩⟩,⟨⟨Z615,Z4081,Z615,Z615⟩,⟨(R u27 Z1377 27),(R Z5078 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u43 Z2247 43),Z6304,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R u90 Z2976 90) 124),(R Z7388 u16 16),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3339,(R (R Z7747 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z992,Z4575,Z992,Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5309,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z3578,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1111,(R Z4783 u8 8),Z1111,Z1111⟩,⟨(R u109 Z1936 109),Z5777,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2669 124),Z6936,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z466,Z3830,Z466,Z466⟩,⟨(R u87 Z1233 87),Z4947,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2100,Z6112,Z2100,Z2100⟩,⟨Z2834,(R Z7310 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4132 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1456,(R Z5148 u78 78),Z1456,Z1456⟩,⟨(R u45 Z2306 45),Z6352,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R Z7444 u30 30),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩⟩,⟨⟨⟨Z149,Z3403,(R (R (R Z7793 u30 30) u64 64) u128 128),Z149⟩,⟨Z1008,Z4678,Z1008,Z1008⟩,⟨(R u102 Z1775 102),Z5398,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2528 49),(R Z6767 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3654,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1142,(R Z4859 u8 8),Z1142,Z1142⟩,⟨(R u102 Z1989 102),Z5842,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2719 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z3882,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z5019,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2203,Z6174,Z2203,Z2203⟩,⟨(R Z2866 u64 64),(R Z7333 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z808,(R Z4188 u78 78),Z808,Z808⟩,⟨(R u93 Z1515 93),(R Z5176 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2325 109),Z6456,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,(R (R Z7511 u64 64) u128 128),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3184 u30 30) u64 64),(R Z7643 u30 30),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4274,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1606 87),Z5212,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6562,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z186,Z3491,Z186,Z186⟩,⟨Z1036,(R Z4736 u8 8),Z1036,Z1036⟩,⟨Z1853,Z5477,Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R Z6820 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z388,Z3759,Z388,Z388⟩,⟨(R u87 Z1189 87),(R Z4899 u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2046,Z5980,Z2046,Z2046⟩,⟨(R u102 Z2777 102),(R Z7176 u16 16),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z596,(R Z4032 u8 8),Z596,Z596⟩,⟨(R u90 Z1355 90),Z5056,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u107 Z2234 107),(R (R Z6260 u16 16) u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3260 u128 128),(R (R Z7677 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u90 Z927 90),Z4366,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1656,Z5284,Z1656,Z1656⟩,⟨(R u49 Z2491 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3545,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R (R Z4763 u8 8) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1886,Z5755,Z1886,Z1886⟩,⟨Z2651,(R Z6917 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z404,Z3810,Z404,Z404⟩,⟨Z1219,Z4927,Z1219,Z1219⟩,⟨Z2084,Z6052,Z2084,Z2084⟩,⟨Z2819,(R Z7294 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u45 Z622 45),Z4088,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u27 Z1386 27),(R Z5083 u78 78),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u107 Z2270 107),(R Z6314 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u90 Z2985 90) 124),(R Z7392 u16 16),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3357,(R Z7776 u30 30),(R u1 Z104 1)⟩,⟨Z996,Z4586,Z996,Z996⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5321,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,Z3616,Z285,Z285⟩,⟨Z1124,(R Z4794 u8 8),Z1124,Z1124⟩,⟨(R u102 Z1975 102),Z5782,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 Z2674 124),(R (R Z6958 u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z483 u26 26),Z3849,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u87 Z1237 87),Z4956,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6124,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2844,(R Z7318 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R Z747 u16 16),(R Z4164 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5153 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2310 45),Z6364,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3037 107),(R Z7454 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3417,Z7833,(R Z163 u8 8)⟩,⟨Z1018,Z4692,Z1018,Z1018⟩,⟨(R u43 Z1789 43),Z5404,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R Z6773 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3686,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1146,(R Z4864 u8 8),Z1146,Z1146⟩,⟨(R u102 Z1993 102),Z5858,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2743,(R Z7055 u16 16),Z2743,Z2743⟩⟩,⟨⟨(R u107 Z542 107),Z3886,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1335 90),Z5025,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2212 43),(R Z6198 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2872,(R Z7338 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z812,Z4216,Z812,Z812⟩,⟨(R u93 (R u90 Z1546 90) 93),(R Z5181 u78 78),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u45 Z2330 45),(R (R Z6490 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3119 45),(R Z7533 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3143 109),(R Z7569 u30 30),(R u1 Z9 1)⟩,⟨Z823,Z4234,Z823,Z823⟩,⟨(R u93 Z1554 93),(R Z5188 u78 78),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2339 45),Z6506,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z172,Z3439,(R (R Z7841 u64 64) u128 128),Z172⟩,⟨Z1025,Z4702,Z1025,Z1025⟩,⟨(R u107 Z1818 107),Z5411,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z6781,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3710,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1178 87),(R Z4875 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2006,Z5868,Z2006,Z2006⟩,⟨(R u102 Z2763 102),(R Z7098 u30 30),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z3980 u8 8) u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u90 Z1342 90),Z5040,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2222 43),Z6226,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2885,(R Z7343 u16 16),Z2885,Z2885⟩⟩⟩,⟨⟨⟨Z35,(R Z3206 u128 128),(R Z7653 u30 30),Z35⟩,⟨Z896,Z4329,Z896,Z896⟩,⟨(R u93 Z1614 93),Z5218,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2456 u64 64),(R Z6574 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z191,Z3501,Z191,Z191⟩,⟨Z1041,(R Z4746 u8 8),Z1041,Z1041⟩,⟨Z1863,Z5494,Z1863,Z1863⟩,⟨(R u113 Z2604 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z393,Z3764,Z393,Z393⟩,⟨(R u87 Z1194 87),(R Z4906 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2055,(R Z5994 u30 30),Z2055,Z2055⟩,⟨Z2787,(R Z7183 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z605,(R Z4046 u8 8),Z605,Z605⟩,⟨(R u27 Z1361 27),(R Z5066 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2239 107),(R Z6276 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2963,(R (R Z7366 u16 16) u30 30),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,(R (R Z7686 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u87 Z968 87),Z4564,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1672,Z5299,Z1672,Z1672⟩,⟨(R u49 Z2499 49),Z6678,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z247,Z3553,Z247,Z247⟩,⟨Z1098,(R Z4769 u8 8),Z1098,Z1098⟩,⟨(R u45 Z1904 45),Z5768,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2660,(R Z6922 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z437 65),Z3818,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1226 u8 8) u23 23),Z4933,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u102 Z2089 102),Z6084,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2827,(R Z7299 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u109 Z659 109),Z4114,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1430,(R Z5093 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2275 107),Z6330,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2991 90),Z7406,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3378,(R Z7783 u30 30),(R u65 Z125 65)⟩,⟨Z1001,Z4652,Z1001,Z1001⟩,⟨Z1755,Z5373,Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6724,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3633,Z300,Z300⟩,⟨Z1130,(R Z4804 u8 8),Z1130,Z1130⟩,⟨(R u102 Z1982 102),Z5802,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u49 Z2688 49),(R Z6992 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3873,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1243,Z4964,Z1243,Z1243⟩,⟨Z2175,(R Z6136 u30 30),Z2175,Z2175⟩,⟨Z2853,(R (R Z7323 u16 16) u30 30),Z2853,Z2853⟩⟩,⟨⟨Z753,(R Z4170 u78 78),Z753,Z753⟩,⟨(R u93 Z1503 93),(R Z5160 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2316 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3098 124),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3151 93) 109),(R Z7599 u30 30),(R u65 Z20 65)⟩,⟨(R Z827 u78 78),Z4240,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u27 Z1578 27),Z5198,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6530 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z178,Z3460,Z178,Z178⟩,⟨Z1029,Z4716,Z1029,Z1029⟩,⟨(R u107 Z1830 107),Z5467,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z381,Z3719,Z381,Z381⟩,⟨(R u87 Z1182 87),(R Z4889 u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2018,Z5962,Z2018,Z2018⟩,⟨(R u102 Z2770 102),(R Z7140 u30 30),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4010 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1347 90),Z5045,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2226 107),(R Z6240 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2890 u128 128),(R Z7348 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3210 u128 128),(R Z7657 u30 30),(R u1 Z39 1)⟩,⟨(R Z907 u26 26),Z4344,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5270,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6590 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3519,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1065 u23 23),(R (R Z4751 u8 8) u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1876,Z5499,Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R Z6853 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z397,Z3773,Z397,Z397⟩,⟨(R u87 Z1198 87),(R Z4915 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R (R Z2072 u8 8) u38 38),Z6018,(R (R Z2072 u8 8) u38 38),(R (R Z2072 u8 8) u38 38)⟩,⟨Z2804,(R Z7218 u30 30),Z2804,Z2804⟩⟩,⟨⟨Z612,Z4054,Z612,Z612⟩,⟨(R u27 Z1366 27),(R Z5071 u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u43 Z2243 43),Z6294,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2972 u26 26) u60 60),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,(R Z7735 u30 30),(R u65 Z71 65)⟩,⟨Z989,Z4572,Z989,Z989⟩,⟨(R Z1676 u128 128),Z5305,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2507 113),Z6690,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3561,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1105,(R Z4779 u8 8),Z1105,Z1105⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5773,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u124 Z2665 124),(R Z6928 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,⟨(R u87 Z1230 87),Z4942,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2093,Z6102,Z2093,Z2093⟩,⟨(R u87 Z2831 87),(R Z7307 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4124 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u90 Z1453 90),(R Z5098 u78 78),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2299 45),Z6342,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 (R u27 Z3015 27) 43),(R Z7425 u30 30),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3385,(R Z7788 u30 30),(R u65 Z130 65)⟩,⟨Z1005,Z4672,Z1005,Z1005⟩,⟨(R u102 Z1770 102),Z5378,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2525 49),(R Z6764 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3641,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1137,(R Z4809 u8 8),Z1137,Z1137⟩,⟨(R u102 Z1986 102),Z5810,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2713 113),(R Z7004 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3878,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1253,Z5015,Z1253,Z1253⟩,⟨Z2195,Z6162,Z2195,Z2195⟩,⟨(R Z2862 u64 64),(R Z7330 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z774,(R Z4182 u78 78),Z774,Z774⟩,⟨(R u93 Z1510 93),(R Z5172 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2322 109),Z6440,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3102 124),Z7502,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3180 u30 30) u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4252,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5204,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6550,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z182,Z3467,Z182,Z182⟩,⟨Z1033,(R (R Z4733 u8 8) u78 78),Z1033,Z1033⟩,⟨Z1849,Z5472,Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6801,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z385,Z3735,Z385,Z385⟩,⟨(R u87 Z1186 87),(R Z4894 u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2041,Z5972,Z2041,Z2041⟩,⟨(R u102 Z2774 102),(R Z7173 u16 16),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4026 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1352 90),Z5050,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2230 107),(R Z6252 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),(R Z7357 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3235 u64 64),Z7673,(R u1 Z43 1)⟩,⟨(R u90 Z923 90),Z4352,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5275,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2485 u128 128),(R (R (R Z6599 u30 30) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3525,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1071 87),(R (R Z4759 u8 8) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1883,Z5505,Z1883,Z1883⟩,⟨Z2647,(R Z6892 u30 30),Z2647,Z2647⟩⟩,⟨⟨Z401,Z3795,Z401,Z401⟩,⟨Z1212,(R Z4920 u78 78),Z1212,Z1212⟩,⟨(R u102 Z2079 102),Z6036,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2816,(R (R Z7286 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z616,Z4082,Z616,Z616⟩,⟨(R u27 Z1383 27),(R Z5079 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2249 43),Z6306,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2982 90),(R Z7389 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,(R (R Z7762 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z993,Z4576,Z993,Z993⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5312,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),Z6702,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z276,Z3613,Z276,Z276⟩,⟨Z1114,(R Z4784 u8 8),Z1114,Z1114⟩,⟨(R u102 Z1970 102),Z5778,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u124 Z2671 124),(R Z6937 u30 30),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z472,Z3831,Z472,Z472⟩,⟨(R u87 Z1234 87),Z4948,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6114,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R (R Z7311 u16 16) u30 30),Z2840,Z2840⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4152 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u124 Z1457 124),(R Z5150 u78 78),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2307 45),Z6356,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7448,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨Z157,Z3412,(R (R (R Z7795 u30 30) u64 64) u128 128),Z157⟩,⟨Z1009,Z4680,Z1009,Z1009⟩,⟨(R u102 Z1776 102),Z5399,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u49 Z2529 49),(R Z6768 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z330,Z3660,Z330,Z330⟩,⟨Z1143,(R Z4861 u8 8),Z1143,Z1143⟩,⟨(R u102 Z1990 102),Z5853,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2720 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z3883,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z5020,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2204,Z6178,Z2204,Z2204⟩,⟨Z2867,(R (R Z7334 u16 16) u30 30),Z2867,Z2867⟩⟩,⟨⟨Z809,Z4190,Z809,Z809⟩,⟨(R u93 Z1516 93),(R Z5177 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2326 109),(R Z6458 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3108 45),(R Z7522 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3189,Z7646,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4276,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1607 87),Z5213,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6566 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z187,Z3495,Z187,Z187⟩,⟨Z1037,(R Z4741 u8 8),Z1037,Z1037⟩,⟨Z1856,Z5479,Z1856,Z1856⟩,⟨(R u49 Z2590 49),Z6824,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z389,Z3760,Z389,Z389⟩,⟨(R u87 Z1190 87),(R Z4900 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2047,Z5984,Z2047,Z2047⟩,⟨Z2778,(R Z7177 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z599,(R Z4034 u8 8),Z599,Z599⟩,⟨(R u90 Z1356 90),(R Z5057 u78 78),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u107 Z2235 107),(R Z6262 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2937 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3261 u128 128),Z7678,(R u65 Z63 65)⟩,⟨(R u90 Z929 90),Z4368,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1659,Z5292,Z1659,Z1659⟩,⟨(R u49 Z2492 49),Z6648,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3546,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z4764 u8 8) u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1887,Z5756,Z1887,Z1887⟩,⟨(R Z2652 u60 60),(R Z6918 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z405,Z3811,Z405,Z405⟩,⟨(R (R Z1222 u8 8) u23 23),Z4928,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2085,Z6056,Z2085,Z2085⟩,⟨(R u87 Z2820 87),(R Z7295 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u45 Z625 45),Z4096,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1413,(R Z5084 u78 78),Z1413,Z1413⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6316 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2986 124),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3359,(R Z7777 u30 30),(R u65 Z115 65)⟩,⟨Z997,Z4588,Z997,Z997⟩,⟨Z1731,Z5322,Z1731,Z1731⟩,⟨(R u113 Z2517 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3618,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1125,(R Z4795 u8 8),Z1125,Z1125⟩,⟨(R u102 Z1976 102),Z5784,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2677,Z6961,Z2677,Z2677⟩⟩,⟨⟨(R Z484 u26 26),Z3854,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1239,Z4959,Z1239,Z1239⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6126,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z748 u16 16),(R Z4165 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5155 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2311 45),(R Z6366 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3042 107),(R Z7455 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3420,Z7834,(R Z164 u8 8)⟩,⟨Z1019,Z4693,Z1019,Z1019⟩,⟨(R u43 Z1801 43),Z5406,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2549 113),(R Z6774 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z335,Z3691,Z335,Z335⟩,⟨Z1147,(R Z4866 u8 8),Z1147,Z1147⟩,⟨(R u102 Z1994 102),Z5859,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2749,(R Z7056 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R u107 Z545 107),(R Z3902 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1337 90),Z5027,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2213 43),Z6202,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2873,(R Z7339 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z813,Z4220,Z813,Z813⟩,⟨(R u93 Z1547 93),(R Z5182 u78 78),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2332 45),(R (R Z6492 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3134 109),(R Z7534 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37052 ok37052)
