import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s37628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 129756331606096) (lf 57349)) (node (lf 57728185999399) (lf 1080963977066709046) (lf 57728185999399) (lf 57728185999399)) (node (lf 614467) (lf 7379535385880762466334) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 130856044576828) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432581) (lf 3457357) (lf 882796790993616934) (lf 84122371432581)) (node (lf 11068532865974057336844) (lf 1008922875703066708) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 59928820162635) (lf 7822347321140702724136) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742763) (lf 7231916385199915925512) (lf 7315742763) (lf 7315742763))) (node (node (lf 936845489248256136) (lf 3441021) (lf 8781695110963702595632) (lf 936845489248256136)) (node (lf 134152365310100) (lf 864793392700719162) (lf 134152365310100) (lf 134152365310100)) (node (lf 1744981) (lf 1116992771199696950) (lf 1744981) (lf 1744981)) (node (lf 141303419347153) (lf 1153018271025725452) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3959644171) (lf 1008895936929988632) (lf 1153051260938453072) (lf 3959644171)) (node (lf 33539064422427) (lf 7379517368183718068248) (lf 33539064422427) (lf 33539064422427)) (node (lf 680011) (lf 8265069196502723313736) (lf 680011) (lf 680011)) (node (lf 1007731) (lf 104464611000356) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1089541) (lf 3211559) (lf 8707610890496253411364) (lf 1089541)) (node (lf 101716705222823) (lf 1008908577555374138) (lf 101716705222823) (lf 101716705222823)) (node (lf 5302198343) (lf 7822320294045380313118) (lf 5302198343) (lf 5302198343)) (node (lf 7047274567) (lf 140753864646772) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3408215) (lf 1153018273038991402) (lf 9597722763)) (node (lf 34637770711055) (lf 83572548010008) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 900822184887795758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 893005) (lf 8560145008904202862600) (lf 893005) (lf 893005))) (node (node (lf 10268876933) (lf 13087408174) (lf 1098979471933276216) (lf 10268876933)) (node (lf 105015642841255) (lf 927851484065415240) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 9150449853951027707962) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 8707800028486463782924) (lf 16443662515) (lf 16443662515))) (node (node (lf 120956615032972) (lf 107212987531294) (lf 120956615032972) (lf 120956615032972)) (node (lf 499771) (lf 864774696439644184) (lf 499771) (lf 499771)) (node (lf 1126020867216195738) (lf 1117024657037197388) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 17249001711) (lf 97867943788586) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 13221601413) (lf 3408183) (lf 8707655926492527198244) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 1008911876090232867) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 1080956277062221864) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 127552476479496) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43432789794827) (lf 3162467) (lf 8707746001783609655338) (lf 43432789794827)) (node (lf 106114751733905) (lf 1080950781652107294) (lf 106114751733905) (lf 106114751733905)) (node (lf 62127843434573) (lf 1080973869248479278) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 91268860657676) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893319) (lf 13087408204) (lf 1098982770468175932) (lf 10268893319)) (node (lf 66524816023593) (lf 1117009265485086804) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728663) (lf 8855392020763685584954) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 8707601871202370748430) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 900812289283219496) (lf 417827) (lf 417827)) (node (lf 106115691372703) (lf 7822347312344609701912) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517712) (lf 116008409333780) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956250849) (lf 114361021104176) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 8707745998485074772004) (lf 13355835527)) (node (lf 7315218469) (lf 1008916280780783688) (lf 7315218469) (lf 7315218469)) (node (lf 128107132035209) (lf 7379562412976084877352) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388457) (lf 747672308961034248) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 927828394321764486) (lf 3482023) (lf 936845484885508144) (lf 927828394321764486)) (node (lf 12550824083) (lf 109960827043886) (lf 12550824083) (lf 12550824083)) (node (lf 123709085524113) (lf 864791189114060854) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312605488510992464) (lf 8560027917512914272268) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573028832560971784) (lf 878288798956634136) (lf 7674728344649111994430) (lf 10330573028832560971784)) (node (lf 16711688377) (lf 7379454317788934766616) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 7822347334334842257472) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466033208) (lf 9932603412) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 100616656707719) (lf 131954482479150) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702576) (lf 837756396002197534) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 950356289538883622) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 134152767569976) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 129757942218856) (lf 1204357)) (node (lf 57727649128485) (lf 864793393975787578) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 8264979101420431556638) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 140750239719486) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187435657) (lf 3440975) (lf 1153025969352065062) (lf 110511187435657)) (node (lf 61026184060971) (lf 1117009268907638868) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535388872717) (lf 9150539916047970631720) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 828737102253850632) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3383707) (lf 8707691962986127622194) (lf 12013707411)) (node (lf 31339772796967) (lf 954865385248292922) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 8265096208204882935862) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314353) (lf 8707691942095406694412) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1532059) (lf 1080971123154092056) (lf 1153051262549065832) (lf 1532059)) (node (lf 105015911276715) (lf 8264961083723387158552) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 8855392028460266979400) (lf 1007643) (lf 1007643)) (node (lf 2056379) (lf 129753378816036) (lf 2056379) (lf 2056379)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 765702100633337892) (lf 4630585349)) (node (lf 101716705222821) (lf 1080971125435793466) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893181639) (lf 954849988058906654) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 7231754255613330292744) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3359067) (lf 8707691958588081111082) (lf 11476787339)) (node (lf 1450033) (lf 1080947483117223960) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 1008908577555300398) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16108069098) (lf 8707800026287440527368) (lf 16108069098) (lf 16108069098))) (node (node (lf 117108257235077) (lf 102264245534755) (lf 8707746009480191049784) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 1117002668415320136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 679959) (lf 8265042167208377647162) (lf 679959) (lf 679959)) (node (lf 8121131123) (lf 90169483231246) (lf 8121131123) (lf 8121131123))) (node (node (lf 10551960982613777399830) (lf 1080953531370700830) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244527) (lf 8855301930079440338968) (lf 35738356244527) (lf 35738356244527)) (node (lf 794717) (lf 9150666047623862812768) (lf 794717) (lf 794717)) (node (lf 16577847487) (lf 107763548586026) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 8707691955289546227748) (lf 1006706695)) (node (lf 90068884532267569981440010) (lf 1080969471201902627) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527523827993837576) (lf 819747496258879528) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751488355205487820840) (lf 6125057697579801018376) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9961593105863866925062) (lf 3178857) (lf 1153035865225297962) (lf 9961593105863866925062)) (node (lf 105564995911824) (lf 837761899331797032) (lf 105564995911824) (lf 105564995911824)) (node (lf 53331750395977) (lf 123151745384494) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796814) (lf 104463000387596) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10671546503) (lf 116559172468820) (lf 1071964470836232252) (lf 10671546503)) (node (lf 11511308769138242289688) (lf 6198817661073102192664) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1108004269683425430) (lf 9150666026733141884986) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 7986896951) (lf 792711603769704462) (lf 7986896951) (lf 7986896951))) (node (node (lf 1466531) (lf 1080956280485314600) (lf 1466531) (lf 1466531)) (node (lf 12819325111) (lf 8855392002071987912728) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214430691536) (lf 14161412144) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 1157561459784024256) (lf 134152230699056) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1122313) (lf 3293509) (lf 8781695104366632828964) (lf 1122313)) (node (lf 4094042149) (lf 113262784528460) (lf 4094042149) (lf 4094042149)) (node (lf 8560262138234951729288) (lf 8265006128515753967656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 1153012773199069192) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114908697059469) (lf 3375481) (lf 1098975073886765104) (lf 114908697059469)) (node (lf 12416606357) (lf 123154966773806) (lf 12416606357) (lf 12416606357)) (node (lf 1008921229322158224) (lf 8855301946572114755638) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419363565) (lf 747674507984289804) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 119309428007061) (lf 878301993096364056) (lf 8707800055974254477374) (lf 119309428007061)) (node (lf 106115288604825) (lf 8855193843688383250456) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272265) (lf 8265096213702441074752) (lf 15101272265) (lf 15101272265)) (node (lf 141303956300009) (lf 765693304540315668) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1035920284480454790) (lf 864791194952532022) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 141300197744825) (lf 954849988058660894) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 116010288382000) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 13959299132) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 134156257230956) (lf 1204359)) (node (lf 31339370061833) (lf 900827140340645946) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 864777994974527518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 140751649931332) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379382255801213173892) (lf 3244369) (lf 8781695105466144456742) (lf 7379382255801213173892)) (node (lf 34637904994319) (lf 1117024662070427760) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344237589254090412032012) (lf 864791188308672558) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1153022668803866632) (lf 16040943787) (lf 16040943787))) (node (node (lf 46730922074117) (lf 83572547674136) (lf 8707800049377184710706) (lf 46730922074117)) (node (lf 93696104730989123407855654) (lf 900825488254632000) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 9150593966940080570422) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464107210014896) (lf 882782497342455820) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12550627475) (lf 819744752982736926) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 7379535382582227583000) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056413) (lf 9150666034429723279432) (lf 2056413) (lf 2056413)) (node (lf 7852630077) (lf 96768163708966) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 8707628904894762926116) (lf 4630683653)) (node (lf 128105521160357) (lf 900825489529700416) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893165191) (lf 8855392005370522796062) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 90169080578056) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 936842186350624810) (lf 7453250302387237781643)) (node (lf 35737416622121) (lf 819742003264143390) (lf 35737416622121) (lf 35737416622121)) (node (lf 1071971074416656582) (lf 105558217064494) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856929871) (lf 1153051256106614792) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1745045) (lf 105562780467235) (lf 1153035866164822072) (lf 1745045)) (node (lf 1515577) (lf 131951059927116) (lf 1515577) (lf 1515577)) (node (lf 974871) (lf 1008908577555447866) (lf 974871) (lf 974871)) (node (lf 7852564565) (lf 107761669537806) (lf 7852564565) (lf 7852564565))) (node (node (lf 87421510402190) (lf 819747494782369827) (lf 87421510402190) (lf 87421510402190)) (node (lf 35738356146207) (lf 7822320290746845429784) (lf 35738356146207) (lf 35738356146207)) (node (lf 15101305045) (lf 950357387305697292) (lf 15101305045) (lf 15101305045)) (node (lf 140753999085758) (lf 130853293113386) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 936838887815741476) (lf 4764852231)) (node (lf 1053944578863022218) (lf 1116998271643877440) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595147973) (lf 9150404808059149271080) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205353373736) (lf 738665109706276872) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113809185431687) (lf 3342697) (lf 9003074050948594499626) (lf 113809185431687)) (node (lf 1080969475564830864) (lf 927833891879370792) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 12396716465226540220488) (lf 7084387493895012302902) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856946225) (lf 130851279847436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1253401) (lf 123154966773827) (lf 140751447654460) (lf 1253401)) (node (lf 16711622839) (lf 7084261376612771282968) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 8265042170506912530496) (lf 8120901717) (lf 8120901717)) (node (lf 2023667) (lf 1044913185855340558) (lf 2023667) (lf 2023667))) (node (node (lf 15369314469) (lf 107214866432046) (lf 15369314469) (lf 15369314469)) (node (lf 1581121) (lf 6862945487022662680606) (lf 1581121) (lf 1581121)) (node (lf 140752589619408) (lf 14161576004) (lf 140752589619408) (lf 140752589619408)) (node (lf 3252619) (lf 129754318340146) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869319544422404) (lf 3375433) (lf 8707628905994274553894) (lf 79791760605869319544422404)) (node (lf 7315365937) (lf 123156241842252) (lf 7315365937) (lf 7315365937)) (node (lf 5302231115) (lf 7600959370658021179432) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 7010528434717234380808) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 97316510998665) (lf 3473785) (lf 8560172052492199690288) (lf 97316510998665)) (node (lf 16443138197) (lf 864791193677463606) (lf 16443138197) (lf 16443138197)) (node (lf 696403) (lf 7822320307239519846454) (lf 696403) (lf 696403)) (node (lf 132507192074449) (lf 765688906493804556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7969822186296669536392) (lf 878307490654584856) (lf 8707908145663846449220) (lf 7969822186296669536392)) (node (lf 9150449853405433495704) (lf 864774695634190360) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 14564270233) (lf 9150593972437638709312) (lf 14564270233) (lf 14564270233)) (node (lf 141303956185273) (lf 8707800032884510294036) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 26940786663461) (lf 100060658843683) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231119024) (lf 7084369466302363254814) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990851) (lf 1062965522482430002) (lf 1990851) (lf 1990851)) (node (lf 3244303) (lf 16375513148) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 6494001601647080685604) (lf 1335435)) (node (lf 97318121824421) (lf 954865386523361338) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026930679425286276) (lf 8855301933377975222302) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 1099005866588143720) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399556) (lf 3473749) (lf 7010555475006696325162) (lf 7379454317793767399556)) (node (lf 61026049810471) (lf 819738704729260056) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 954863182198259758) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742797) (lf 1062924286098374664) (lf 7315742797) (lf 7315742797))) (node (node (lf 10268876947) (lf 89620802043934) (lf 936849882932019256) (lf 10268876947)) (node (lf 105015777091763) (lf 1008911879311720512) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 7600923351756606799930) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818463007429755056) (lf 1071933684510588940) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10335977612) (lf 864780749256523806) (lf 10335977612) (lf 10335977612)) (node (lf 1126004372998013082) (lf 8264979098121896673304) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728667) (lf 1008922871206674508) (lf 1728667) (lf 1728667)) (node (lf 1711434935858593852) (lf 107763280150566) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 11074084997) (lf 3195187) (lf 792723698397610020) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 107215269232704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 837761893560336424) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 101164197019656) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731940491) (lf 3473761) (lf 140748897353770) (lf 9731940491)) (node (lf 7583703081) (lf 86871082893342) (lf 7583703081) (lf 7583703081)) (node (lf 1071970524325265550) (lf 1080969471201902638) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856700463) (lf 6789041407241773760524) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3691192343) (lf 109962102702152) (lf 1153051259327840312) (lf 3691192343)) (node (lf 31339772715033) (lf 1080977169931173966) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023641) (lf 8265069188806141919290) (lf 2023641) (lf 2023641)) (node (lf 16712114405) (lf 17181032462) (lf 16712114405) (lf 16712114405))) (node (node (lf 855771350710796430) (lf 837761900606865448) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638307647519) (lf 927825091357147160) (lf 34638307647519) (lf 34638307647519)) (node (lf 778319) (lf 1098994316951322636) (lf 778319) (lf 778319)) (node (lf 17249018049) (lf 101166881374256) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 140748494700580) (lf 11208302727)) (node (lf 3288686605) (lf 927851487487967304) (lf 3288686605) (lf 3288686605)) (node (lf 128107132035269) (lf 7822257249148155150376) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 1153011673687425032) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 711647915559436422) (lf 3375473) (lf 8560118009296671146032) (lf 711647915559436422)) (node (lf 11289920815357025861650) (lf 1116985076229275688) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506252353743) (lf 8264979114614571089974) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 6493992581253686394892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573011789929414664) (lf 131954482741360) (lf 1099008059235991612) (lf 10330573011789929414664)) (node (lf 136901614297257) (lf 8855148807692109463576) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288921) (lf 954868679756578880) (lf 6510288921) (lf 6510288921)) (node (lf 2039929) (lf 1153025967741452302) (lf 2039929) (lf 2039929))) (node (node (lf 30239724216359) (lf 13086851118) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738222010417) (lf 8264898036627138740254) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892581) (lf 2097363) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 107764488110136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454791) (lf 3490121) (lf 8707655927592038826022) (lf 92918464454791)) (node (lf 7315169293) (lf 954876383787122766) (lf 7315169293) (lf 7315169293)) (node (lf 15772278987) (lf 954855485617045544) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579047833768) (lf 8707628889501600137224) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 792713258540826760) (lf 3219847) (lf 8707800048277673082928) (lf 792713258540826760)) (node (lf 16443023509) (lf 954863186225037366) (lf 16443023509) (lf 16443023509)) (node (lf 1745107) (lf 927841584031563830) (lf 1745107) (lf 1745107)) (node (lf 132507191877809) (lf 792710504258076684) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080595987) (lf 107212584878104) (lf 8707908152260916215888) (lf 2080595987)) (node (lf 34638710399003) (lf 1008889885857529880) (lf 34638710399003) (lf 34638710399003)) (node (lf 761931) (lf 1008916274136842312) (lf 761931) (lf 761931)) (node (lf 9187586568371679461560) (lf 93469494558756) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 31339370061863) (lf 954863187500105782) (lf 31339370061863) (lf 31339370061863)) (node (lf 140750441873584) (lf 8264961087021922041886) (lf 140750441873584) (lf 140750441873584)) (node (lf 7315726437) (lf 116011630624828) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 114362363281476) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 130855843250256) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1080971125167358006) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 837756397210255390) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 134154579509308) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325701) (lf 3490125) (lf 1044926379994873894) (lf 92919001325701)) (node (lf 26941189349415) (lf 1008922877850550356) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710789) (lf 8265069178910537269288) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 7674638242969750470664) (lf 7449960491) (lf 7449960491))) (node (node (lf 936845489248239752) (lf 3473789) (lf 8781713125362212110384) (lf 936845489248239752)) (node (lf 134152767963284) (lf 900822189719748666) (lf 134152767963284) (lf 134152767963284)) (node (lf 64327135043605) (lf 7822347328837284118582) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347121) (lf 828739301277106188) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1302683) (lf 1008889885857701912) (lf 1153055658985029712) (lf 1302683)) (node (lf 34638576115755) (lf 819738700165857304) (lf 34638576115755) (lf 34638576115755)) (node (lf 679963) (lf 8855365006862502707272) (lf 679963) (lf 679963)) (node (lf 1007675) (lf 107763145932836) (lf 1007675) (lf 1007675)))) (node (node (node (lf 872488965) (lf 3227943) (lf 1153012775078117412) (lf 872488965)) (node (lf 97318121824393) (lf 1008913531397734458) (lf 97318121824393) (lf 97318121824393)) (node (lf 6912860231) (lf 8265042151815214858270) (lf 6912860231) (lf 6912860231)) (node (lf 7047274535) (lf 6051162634893771505672) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3424599) (lf 8707664936990316838954) (lf 10403029131)) (node (lf 61026049777679) (lf 927825095786348568) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 102259682132014) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957302051044) (lf 8560172030501967134728) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1253525) (lf 100066498052150) (lf 140749836877880) (lf 1253525)) (node (lf 105015642742935) (lf 954873081829687368) (lf 105015642742935) (lf 105015642742935)) (node (lf 729111) (lf 900822185156345914) (lf 729111) (lf 729111)) (node (lf 16846315699) (lf 8707908114877520871436) (lf 16846315699) (lf 16846315699))) (node (node (lf 14765162636) (lf 927848736225869854) (lf 14765162636) (lf 14765162636)) (node (lf 532541) (lf 7600923333064909127704) (lf 532541) (lf 532541)) (node (lf 1810525) (lf 8855392031758801862734) (lf 1810525) (lf 1810525)) (node (lf 17249001663) (lf 101166478721066) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 1153018272636338212) (lf 11074183301)) (node (lf 8560118009301034107016) (lf 1008911880586788928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874249) (lf 6863008542915004121128) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 129751499767816) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603750407) (lf 3228003) (lf 1153029268155433002) (lf 25840603750407)) (node (lf 132504104607913) (lf 1116979578671136798) (lf 132504104607913) (lf 132504104607913)) (node (lf 53331750412361) (lf 1117002666804314158) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194319) (lf 93467883945996) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282175639) (lf 113259361976387) (lf 140750239547452) (lf 12282175639)) (node (lf 66524816023577) (lf 1080987065535823968) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023623) (lf 9150539925943575281722) (lf 2023623) (lf 2023623)) (node (lf 8121147507) (lf 747675607495917582) (lf 8121147507) (lf 8121147507))) (node (node (lf 1351843) (lf 927848736896958504) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 8265069170114444247064) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 1062965520469164052) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956250817) (lf 127555160834096) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 8560226089090658467876) (lf 11208417415)) (node (lf 4093992973) (lf 1080973874818842696) (lf 4093992973) (lf 4093992973)) (node (lf 8560262142083443769540) (lf 864783492532666408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 7010510420318724866056) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927828394254614662) (lf 3506545) (lf 1044931877553012784) (lf 927828394254614662)) (node (lf 16308986035) (lf 9664299054) (lf 16308986035) (lf 16308986035)) (node (lf 132505178546321) (lf 7600923349557583544374) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488510795824) (lf 8707601870102859120652) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84122774184073) (lf 878294296514854936) (lf 8560172060188781084734) (lf 84122774184073)) (node (lf 12416524441) (lf 756688305382555672) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 8265069192104676802624) (lf 14564368585) (lf 14564368585)) (node (lf 113643491687329514818043960) (lf 129752305074196) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 127005875314855) (lf 136352529055790) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047669808) (lf 864777994169073694) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 116009617293350) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 17181376568) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 130857453863016) (lf 1335429)) (node (lf 31338833158153) (lf 864793387533336634) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 8855274911780210950174) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 140751649882174) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261177481) (lf 3457359) (lf 8707745999584586399782) (lf 110512261177481)) (node (lf 34637904994343) (lf 1080987066810892384) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928820162573) (lf 8855446054063609479208) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 7674674271766769500168) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 10939924547) (lf 1062947375842558002) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 1008908580776837178) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974708232082422267924) (lf 8855392018564662329398) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132506789224625) (lf 8781478918390379118604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671579283) (lf 1116999920173121560) (lf 1153055660595642472) (lf 10671579283)) (node (lf 105015911211163) (lf 8855256894083166552088) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608356753915930) (lf 9150539933640156676168) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846315707) (lf 130852890460196) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 7010528450110397169700) (lf 1409392645)) (node (lf 97318121808009) (lf 1116994973108994106) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503794375) (lf 1080950779504328734) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1152998479547695112) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3391835) (lf 1153022671085568042) (lf 13624270987)) (node (lf 3288719401) (lf 1116976280136253464) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967755) (lf 1080966172666970158) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906717924) (lf 1153035862943596552) (lf 15906717924) (lf 15906717924))) (node (node (lf 14295441557) (lf 102265521307706) (lf 1153029269094957112) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 113259361976396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778311) (lf 8855337977568157040698) (lf 778311) (lf 778311)) (node (lf 7852679253) (lf 93468018163726) (lf 7852679253) (lf 7852679253))) (node (node (lf 10551960982613777399822) (lf 1080971123556745246) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244511) (lf 9150449835259330035736) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 116007604027400) (lf 6241820749) (lf 6241820749)) (node (lf 140754267586798) (lf 114360618450986) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 1153022670682914852) (lf 2617319431)) (node (lf 102266058326154) (lf 1080969474624847936) (lf 102266058326154) (lf 102266058326154)) (node (lf 99135754527527676485877768) (lf 7600878305864728363048) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 6272631650169745866760) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87420906365067) (lf 3228009) (lf 8707908131370195288106) (lf 87420906365067)) (node (lf 131954281685160) (lf 864783497096069160) (lf 131954281685160) (lf 131954281685160)) (node (lf 62127843418185) (lf 1008922871206674478) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 114358605185036) (lf 1974385) (lf 1974385))) (node (node (lf 12282224791) (lf 116557896908867) (lf 140750642249788) (lf 12282224791)) (node (lf 12953526455) (lf 711652307095502872) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 900825483691229248) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 828740400788733966) (lf 7986798647) (lf 7986798647))) (node (node (lf 1351717) (lf 100066497314862) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 8855446045267516456984) (lf 12819325087) (lf 12819325087)) (node (lf 123709823844560) (lf 679996) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162371) (lf 17181311024) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 8781713118765142343716) (lf 40134926082057)) (node (lf 3288637453) (lf 116553870311459) (lf 3288637453) (lf 3288637453)) (node (lf 8560262142083443769480) (lf 8855301938875533361192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803241) (lf 6494019600652427411464) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 97316511015049) (lf 3408249) (lf 140749300006960) (lf 97316511015049)) (node (lf 16443187379) (lf 131951059927086) (lf 16443187379) (lf 16443187379)) (node (lf 1080978823360086160) (lf 9150449851752004452406) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192107217) (lf 1153012773467504652) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 828746454143238280) (lf 837759151089598488) (lf 1153051259730493502) (lf 828746454143238280)) (node (lf 136902151184553) (lf 9150341748868272947224) (lf 136902151184553) (lf 136902151184553)) (node (lf 16711950553) (lf 8855392024062220468288) (lf 16711950553) (lf 16711950553)) (node (lf 141303956283625) (lf 792714902304587796) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8486322021408760414342) (lf 878307492667850806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197744817) (lf 1008893184392413214) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990891) (lf 1062965522348212272) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 15570108476) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 17181802604) (lf 1335431)) (node (lf 57728186064937) (lf 102265520750650) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111478853765) (lf 7600923336363444011038) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 1062977062656868435) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454313395251101828) (lf 3375445) (lf 1153051258119880742) (lf 7379454313395251101828)) (node (lf 61026184060943) (lf 711652313672171544) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827885064449117683724) (lf 900819985864507438) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250155) (lf 882780298319200264) (lf 16846250155) (lf 16846250155))) (node (node (lf 1243006692703223812) (lf 89620399390744) (lf 1153051258925187122) (lf 1243006692703223812)) (node (lf 93696104730989123407855638) (lf 105562780565568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 9150666024534118629430) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8892402629997261095088) (lf 936825693676208140) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550627467) (lf 878301993499017246) (lf 12550627467) (lf 12550627467)) (node (lf 855786745484361882) (lf 837753098675372056) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810587) (lf 954876376337989708) (lf 1810587) (lf 1810587)) (node (lf 1711434936395595868) (lf 101166210285606) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 8781415881189735350308) (lf 4630814725)) (node (lf 128104447385737) (lf 900825483422752832) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 8855446048566051340318) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 91268592222216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3375457) (lf 1044928579018129450) (lf 1155085)) (node (lf 62125695688745) (lf 837756401773658142) (lf 62125695688745) (lf 62125695688745)) (node (lf 936862535504150670) (lf 927847081589604398) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856929839) (lf 1153055654153191432) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295408773) (lf 105564056191040) (lf 8707908139066776682552) (lf 14295408773)) (node (lf 35737953558569) (lf 136349106503756) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038938879508502) (lf 1080966172667117626) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13724918087124272316500) (lf 114358739402766) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 104464276209814) (lf 819747502097350696) (lf 104464276209814) (lf 104464276209814)) (node (lf 34638576148527) (lf 8265042148516679974936) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843421) (lf 950360685840629772) (lf 1843421) (lf 1843421)) (node (lf 137455464202430) (lf 134151828045866) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 1044925280483246116) (lf 4765048839)) (node (lf 1053944578863022218) (lf 1116999922857476160) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 110514274869385) (lf 7084387486198430908456) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 7231862342004387381256) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113810124972175) (lf 3244399) (lf 1153051258388316202) (lf 113810124972175)) (node (lf 1466419) (lf 954855489643642920) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 7379535399074901999670) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 17181016076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759301641) (lf 123158389719136) (lf 1062977062656868412) (lf 31337759301641)) (node (lf 106115288719513) (lf 7379409281792660979736) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385241) (lf 8855337980866691924032) (lf 5973385241) (lf 5973385241)) (node (lf 16577880247) (lf 1062927584633257998) (lf 16577880247) (lf 16577880247))) (node (node (lf 15369281669) (lf 107215269134382) (lf 15369281669) (lf 15369281669)) (node (lf 35738356260921) (lf 7084306415907579953182) (lf 35738356260921) (lf 35738356260921)) (node (lf 843877) (lf 15838576723) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 17181327410) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205152083657170950) (lf 3408201) (lf 6789194543922755797030) (lf 9740205152083657170950)) (node (lf 7315267597) (lf 123158389325900) (lf 7315267597) (lf 7315267597)) (node (lf 7181279307) (lf 7822320299542938452008) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063144) (lf 7231889363602151653384) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114908697043081) (lf 3506553) (lf 8707746005082144538672) (lf 114908697043081)) (node (lf 12416491669) (lf 900819990696493110) (lf 12416491669) (lf 12416491669)) (node (lf 680003) (lf 8265042165009354391606) (lf 680003) (lf 680003)) (node (lf 132507192074417) (lf 7674611223571009454092) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 972878684850667656) (lf 900809545872900120) (lf 9003074065242245660740) (lf 972878684850667656)) (node (lf 1531963) (lf 900803493190025240) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 9150666030031676768320) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360920) (lf 1153035863748902932) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31338833174565) (lf 100060658950198) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922744) (lf 7379517371482252951582) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 116010825252920) (lf 1990819) (lf 1990819)) (node (lf 3293455) (lf 2097212) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 6789149506826970382372) (lf 1597579)) (node (lf 101716168335525) (lf 954870335869190202) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 9150449838557864919070) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1099008065611399276) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3490133) (lf 7674638261661448142890) (lf 1138699)) (node (lf 34637770743823) (lf 837753103238774808) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 1008906378532012078) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 1071931485487333384) (lf 7584194637) (lf 7584194637))) (node (node (lf 10268876947) (lf 86871082819614) (lf 1044936275599523896) (lf 10268876947)) (node (lf 101717107957927) (lf 1080969473349779520) (lf 101717107957927) (lf 101717107957927)) (node (lf 729171) (lf 7822284280641524072506) (lf 729171) (lf 729171)) (node (lf 7852679219) (lf 140746884087820) (lf 7852679219) (lf 7852679219))) (node (node (lf 120956615032972) (lf 878307491057238046) (lf 120956615032972) (lf 120956615032972)) (node (lf 1126002723126591642) (lf 8855274908481676066840) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056395) (lf 1080980466318344268) (lf 2056395) (lf 2056395)) (node (lf 1711431637323710524) (lf 127554489745446) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 7010555471708161441828) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 927848738507571264) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 864783491727212584) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 9127297032) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940485) (lf 3490145) (lf 8707718980185845383210) (lf 9731940485)) (node (lf 7583834161) (lf 927828394321231902) (lf 7583834161) (lf 7583834161)) (node (lf 1712209) (lf 927851479636181038) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995278) (lf 639588116927201292) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3691241495) (lf 109960827043907) (lf 882809985133166652) (lf 3691241495)) (node (lf 66524279136297) (lf 1117005966950203470) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777815) (lf 8855364999165921312826) (lf 1777815) (lf 1777815)) (node (lf 16712114389) (lf 6272631653468280750094) (lf 16712114389) (lf 16712114389))) (node (node (lf 303139) (lf 878304193193394216) (lf 303139) (lf 303139)) (node (lf 106115691405495) (lf 954846689524023320) (lf 106115691405495) (lf 106115691405495)) (node (lf 778271) (lf 140751649472524) (lf 778271) (lf 778271)) (node (lf 17248952545) (lf 11811651632) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 8707718976887310499876) (lf 13355786375)) (node (lf 7315267627) (lf 954873083104755784) (lf 7315267627) (lf 7315267627)) (node (lf 114912455598217) (lf 8264979106917989695528) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 6272640657369000624136) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7600770206283894702214) (lf 3408241) (lf 8707691961886615994416) (lf 7600770206283894702214)) (node (lf 12550856883) (lf 100065222246446) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573265) (lf 8855274924974350483510) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695729) (lf 6789140486433576091660) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028832560988180) (lf 136350381768824) (lf 140753326932028) (lf 10330573028832560988180)) (node (lf 136901614297241) (lf 6715371531134182948888) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901705) (lf 1008911876090331200) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077753) (lf 8707908115977032499214) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811084653856798556166) (lf 113262784528430) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11806208975238779568176) (lf 8855193846986918133790) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 950356289404665892) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 114361557975096) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110510650499207) (lf 3375437) (lf 828753594928267302) (lf 110510650499207)) (node (lf 7315365901) (lf 1008919579315667022) (lf 7315365901) (lf 7315365901)) (node (lf 13893197963) (lf 1008898681950797864) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052578913616040) (lf 6789194527430081380360) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 936828446616682632) (lf 3375485) (lf 8781587024572645507120) (lf 936828446616682632)) (node (lf 101167016476820) (lf 1008906381753581622) (lf 101167016476820) (lf 101167016476820)) (node (lf 1728707) (lf 954863182198439990) (lf 1728707) (lf 1728707)) (node (lf 141303419347177) (lf 7231916387398939181068) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080595979) (lf 927848735823216664) (lf 8781695128555888640080) (lf 2080595979)) (node (lf 33539064487979) (lf 1080947480969199640) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 1080973869248512072) (lf 1007709) (lf 1007709)) (node (lf 9445854497302006923448) (lf 96768029491236) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 26940786663433) (lf 954870335600754742) (lf 26940786663433) (lf 26940786663433)) (node (lf 1597507) (lf 8855256897381701435422) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 127557509644348) (lf 7852597349) (lf 7852597349)) (node (lf 3227925) (lf 127556503011396) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 1106053) (lf 3408153) (lf 134154378182736) (lf 1106053)) (node (lf 31339370061861) (lf 1116999922186387510) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 7600896314765679738910) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 17180549180) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370117) (lf 3359055) (lf 1062940778772791334) (lf 110511187370117)) (node (lf 34637904994347) (lf 1080980469741125716) (lf 34637904994347) (lf 34637904994347)) (node (lf 42336231399437) (lf 8265096200508301541416) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 8560081958509419560968) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 3506557) (lf 9003074054247129382960) (lf 3422724115)) (node (lf 1499191) (lf 102264245682234) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 8265069186607118663734) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057660081) (lf 7674674273965792755724) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269907) (lf 1008913529116033048) (lf 8781713156148537688168) (lf 1269907)) (node (lf 94905178124558541550665754) (lf 7600878297068635340824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007691) (lf 9150512912042392404040) (lf 1007691) (lf 1007691)) (node (lf 2056435) (lf 114360215797796) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 6494019616045590200356) (lf 1409359877)) (node (lf 128104984289447) (lf 1080966172666970147) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302181895) (lf 8855337962174994251806) (lf 5302181895) (lf 5302181895)) (node (lf 7449927719) (lf 6789032397843495747592) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3473751) (lf 828755793951522858) (lf 11476770955)) (node (lf 61027123585039) (lf 954846693550620696) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644900102929465358) (lf 927843783054671918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302051044) (lf 8707745983091911983112) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14295441557) (lf 100065222352950) (lf 8707718987882426777656) (lf 14295441557)) (node (lf 7010591510958326464662) (lf 1008916277358231624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680007) (lf 7600959380553625829434) (lf 680007) (lf 680007)) (node (lf 9224480056519836713138) (lf 1153049057351761932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 954870333990141982) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7822284261949826400280) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 8855446074954330406990) (lf 6510321749) (lf 6510321749)) (node (lf 17248936127) (lf 11408998442) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 828752495416639524) (lf 13221666949)) (node (lf 1400875) (lf 1008911876090257472) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 7084369471799921393704) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 134149546344456) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43432789794823) (lf 3309923) (lf 8560226092389193351210) (lf 43432789794823)) (node (lf 132503030800529) (lf 92368640786472) (lf 132503030800529) (lf 132503030800529)) (node (lf 62127843434569) (lf 113254932774958) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943823) (lf 96766418878476) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671546515) (lf 113262785069134) (lf 936856480001851452) (lf 10671546515)) (node (lf 66524279021593) (lf 1117015862554853472) (lf 66524279021593) (lf 66524279021593)) (node (lf 1630359) (lf 8855446063959214129210) (lf 1630359) (lf 1630359)) (node (lf 8121147495) (lf 765690006005432334) (lf 8121147495) (lf 8121147495))) (node (node (lf 1368227) (lf 1008898686447255592) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 8855364980474223640600) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 140751649538068) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956119745) (lf 129754184122416) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 8707800041680603316260) (lf 13356032135)) (node (lf 7315365931) (lf 1117002669690388552) (lf 7315365931) (lf 7315365931)) (node (lf 7969930299079227113608) (lf 7600923341861002149928) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899561) (lf 8560036922513145774088) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 79724190736521) (lf 3277173) (lf 1062946276330930224) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 113259361976366) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353681) (lf 7822284278442500816950) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488242360368) (lf 1153011673955860492) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 101715094462601) (lf 107212584632344) (lf 8707746012778725933118) (lf 101715094462601)) (node (lf 16711622825) (lf 7822176175558769311768) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 8855365002464456196160) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543862660726840) (lf 17181081620) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 819747502366670982) (lf 837769597188259894) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1441187618913452080) (lf 900806791724908574) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990887) (lf 950357389721616432) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 12751192124) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 17181769832) (lf 1597573)) (node (lf 57728185999397) (lf 878307492936286266) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412128261) (lf 9150422816960100646942) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 1062957271447396420) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261243017) (lf 3490127) (lf 8560226090190170095654) (lf 110512261243017)) (node (lf 26941189316623) (lf 1080987068958376032) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 9150666016837537234984) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 8560117987306438590472) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 107215269134371) (lf 8707718984583891894322) (lf 1220629)) (node (lf 34638441930791) (lf 1080966174814896186) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 9150539923744552026166) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419117745) (lf 1153022669072302092) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671579275) (lf 878294296917508126) (lf 1153055660864077932) (lf 10671579275)) (node (lf 138001528610987) (lf 9150404799263056248856) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810643) (lf 8855446071655795523656) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 17181212708) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 7674611236765148987428) (lf 4630618117)) (node (lf 128104984289445) (lf 1116999922454822970) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512007) (lf 7822347315643144585246) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 639585917903945736) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 3440987) (lf 855777391849996330) (lf 11476885643)) (node (lf 4362477615) (lf 756691608480841758) (lf 4362477615) (lf 4362477615)) (node (lf 131405666967695) (lf 1116994970222805038) (lf 131405666967695) (lf 131405666967695)) (node (lf 16108069092) (lf 8707908112678497615880) (lf 16108069092) (lf 16108069092))) (node (node (lf 1220741) (lf 102264245608506) (lf 8560226100085774745656) (lf 1220741)) (node (lf 9076653869361651826838) (lf 116557896908876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974919) (lf 9150485882748046737466) (lf 974919) (lf 974919)) (node (lf 8121131109) (lf 96766553096206) (lf 8121131109) (lf 8121131109))) (node (node (lf 10551960982613777367054) (lf 1116999920575774750) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211759) (lf 900803493458673688) (lf 35738356211759) (lf 35738356211759)) (node (lf 761941) (lf 1062965519663857672) (lf 761941) (lf 761941)) (node (lf 140754267586750) (lf 127554758180906) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 855774093315112996) (lf 4764803079)) (node (lf 128655344099490) (lf 1080969471201927232) (lf 128655344099490) (lf 128655344099490)) (node (lf 99135754527527676485861384) (lf 7822239234749645635624) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751456828358694338600) (lf 6493992579054663139336) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113809185431691) (lf 3260777) (lf 8781695107665167712298) (lf 113809185431691)) (node (lf 131953274978448) (lf 900812294115098664) (lf 131953274978448) (lf 131953274978448)) (node (lf 62128917192781) (lf 1080980466318344238) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 127552744914956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159239) (lf 116561319952468) (lf 1044949469739221052) (lf 12282159239)) (node (lf 12416639145) (lf 6715326495137909162008) (lf 12416639145) (lf 12416639145)) (node (lf 6510288981) (lf 7600959383852160712768) (lf 6510288981) (lf 6510288981)) (node (lf 2040055) (lf 1153022669206519822) (lf 2040055) (lf 2040055))) (node (node (lf 10773348921001831055364) (lf 107214597963822) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12819292319) (lf 9150666008041444212760) (lf 12819292319) (lf 12819292319)) (node (lf 140752589652184) (lf 1728572) (lf 140752589652184) (lf 140752589652184)) (node (lf 3195139) (lf 11945869362) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740061028098481635332) (lf 3211591) (lf 1153051257985663012) (lf 9740061028098481635332)) (node (lf 7315267621) (lf 116559171977292) (lf 7315267621) (lf 7315267621)) (node (lf 8560262142083443753096) (lf 9150449844055423057960) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 6789167505832317108232) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059465) (lf 3424633) (lf 8707718983484380266544) (lf 114908697059465)) (node (lf 12013838485) (lf 136349106503726) (lf 12013838485) (lf 12013838485)) (node (lf 1080987069898670224) (lf 900819986133090358) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192107185) (lf 6494019602851450667020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972861642219094152) (lf 878304192119652376) (lf 8707800059272789360708) (lf 972861642219094152)) (node (lf 136902151184537) (lf 819738698689396760) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101272217) (lf 9150539929242110165056) (lf 15101272217) (lf 15101272217)) (node (lf 141303956283609) (lf 8707655917696434176020) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1035927981061849222) (lf 900819991971561526) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197695665) (lf 1080950779504082974) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925315) (lf 1071972721602969648) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 15838576700) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 17181818990) (lf 1597575)) (node (lf 57727649128457) (lf 107214866579514) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026937276696404162) (lf 7822284265248361283614) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676933) (lf 1062977069569114216) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793297612932) (lf 3391829) (lf 6789194546121779052586) (lf 7379454317793297612932)) (node (lf 34637770743847) (lf 756688309945958424) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114947084) (lf 100060658843694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 936823494652952584) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243039678052057092) (lf 83572547936280) (lf 1153055656971763762) (lf 1243039678052057092)) (node (lf 93696104703966975552176150) (lf 927847086018904128) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 7379562422871689527354) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445818464107209818288) (lf 1044912086343712780) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403094669) (lf 837759151492251678) (lf 10403094669) (lf 10403094669)) (node (lf 1126004372998078634) (lf 7600896311467144855576) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728715) (lf 1008919572671742028) (lf 1728715) (lf 1728715)) (node (lf 1711434936395595836) (lf 11140562982) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 1153014974101405732) (lf 9463472261)) (node (lf 128104984289417) (lf 900827140743299136) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120453701) (lf 9150666011339979096094) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 93467615510536) (lf 1908841) (lf 1908841))) (node (node (lf 5167489029) (lf 3408225) (lf 1062942977796046890) (lf 5167489029)) (node (lf 62126769446959) (lf 864777999537930270) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071971074416656526) (lf 954868679756480558) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856897103) (lf 78074720927756) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1237015) (lf 105562780491840) (lf 8781713129760258621496) (lf 1237015)) (node (lf 35737953558553) (lf 954876380364570702) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777875) (lf 1116994970222952506) (lf 1777875) (lf 1777875)) (node (lf 16712114419) (lf 129751902421006) (lf 16712114419) (lf 16712114419))) (node (node (lf 104464276209806) (lf 819747495654899752) (lf 104464276209806) (lf 104464276209806)) (node (lf 34638576148511) (lf 8855337958876459368472) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810645) (lf 116007872462860) (lf 1810645) (lf 1810645)) (node (lf 17249018097) (lf 17181261866) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 1062939679261163556) (lf 9597689991)) (node (lf 3288686629) (lf 109964249628744) (lf 3288686629) (lf 3288686629)) (node (lf 128107132035271) (lf 7379535391378320605224) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 8560027915313891016712) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124955787) (lf 3285391) (lf 1153055656434892842) (lf 113810124955787)) (node (lf 11289920815357227327522) (lf 1008898685172187176) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132505178595529) (lf 837769591349788726) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913457) (lf 6125057699778824273932) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759285257) (lf 131951059927075) (lf 140753058463804) (lf 31337759285257)) (node (lf 136902151184567) (lf 7822131139562495524888) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288969) (lf 9150485886046581620800) (lf 6510288969) (lf 6510288969)) (node (lf 2023655) (lf 1071934784022216718) (lf 2023655) (lf 2023655))) (node (node (lf 1026913085091496068) (lf 109955995164718) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356260913) (lf 7379454321087469649950) (lf 35738356260913) (lf 35738356260913)) (node (lf 942183) (lf 15839420524) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 12348522552) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152083657170948) (lf 3424585) (lf 792724797909237798) (lf 9740205152083657170948)) (node (lf 4093943821) (lf 131954482479180) (lf 4093943821) (lf 4093943821)) (node (lf 5167996939) (lf 8265042157312772997160) (lf 5167996939) (lf 5167996939)) (node (lf 8855486620552901755048) (lf 7674611221371986198536) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114910844559501) (lf 3539321) (lf 1153029268558086192) (lf 114910844559501)) (node (lf 16443187365) (lf 100065222426678) (lf 16443187365) (lf 16443187365)) (node (lf 942163) (lf 8855337975369133785142) (lf 942163) (lf 942163)) (node (lf 141303419363537) (lf 8707628891700623392780) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 972878684850651272) (lf 900827138058944536) (lf 1153051260133146692) (lf 972878684850651272)) (node (lf 34638710399027) (lf 83567984361496) (lf 34638710399027) (lf 34638710399027)) (node (lf 9150593986187708924056) (lf 927851479636213832) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9445854497302812360888) (lf 1153051256911921172) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 22542605918217) (lf 107214598144054) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441922736) (lf 819741998700740638) (lf 140750441922736) (lf 140750441922736)) (node (lf 1597603) (lf 1062950674377629752) (lf 1597603) (lf 1597603)) (node (lf 3326223) (lf 129755123646526) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597587) (lf 3260709) (lf 747687702123823140) (lf 1597587)) (node (lf 92919941079177) (lf 1008908577555300387) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276495052932) (lf 900806791993557022) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 140753326932051) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3539285) (lf 8560081977201117233194) (lf 1006739467)) (node (lf 61027123585067) (lf 864774701003046936) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028331806735) (lf 1080963973643681838) (lf 61028331806735) (lf 61028331806735)) (node (lf 925805) (lf 140746615652360) (lf 925805) (lf 925805))) (node (node (lf 1220755) (lf 107212988088350) (lf 1062950674377441336) (lf 1220755)) (node (lf 105015777091751) (lf 1116998270368809024) (lf 105015777091751) (lf 105015777091751)) (node (lf 778329) (lf 8265006138411358617658) (lf 778329) (lf 778329)) (node (lf 16577896691) (lf 8707745985290935238668) (lf 16577896691) (lf 16577896691))) (node (node (lf 14765211796) (lf 900809546275553310) (lf 14765211796) (lf 14765211796)) (node (lf 4362575931) (lf 9150422813661565763608) (lf 4362575931) (lf 4362575931)) (node (lf 1663131) (lf 1117009263874179148) (lf 1663131) (lf 1663131)) (node (lf 17249034479) (lf 129753513033766) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 10000375941) (lf 3309875) (lf 7674638258362913259556) (lf 10000375941)) (node (lf 8560081976655523119240) (lf 954868679756480547) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 92364077383720) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 107761266884616) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 79174300680324) (lf 3514795) (lf 7674728333653995716650) (lf 79174300680324)) (node (lf 62126769446953) (lf 954849992085504030) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523156041) (lf 954873077803057198) (lf 44535523156041) (lf 44535523156041)) (node (lf 110620845065368920025317422) (lf 8707502790911056789516) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893331) (lf 109964250185800) (lf 1044939574134423612) (lf 10268893331)) (node (lf 66524279136281) (lf 1008922874427998292) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728711) (lf 9150512904345811009594) (lf 1728711) (lf 1728711)) (node (lf 16443547861) (lf 738668408241160206) (lf 16443547861) (lf 16443547861))) (node (node (lf 319523) (lf 878307491728326696) (lf 319523) (lf 319523)) (node (lf 106115691405471) (lf 1008889885857775640) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 950356287928270862) (lf 1843297) (lf 1843297)) (node (lf 17248952513) (lf 104465416306736) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 7674728330355460833316) (lf 10134610055)) (node (lf 4093992997) (lf 954873085252239432) (lf 4093992997) (lf 4093992997)) (node (lf 128107668971721) (lf 8855274917277769089064) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803301) (lf 6494001586253917896712) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 927820697673220230) (lf 3441009) (lf 855780690384879664) (lf 927820697673220230)) (node (lf 12282388627) (lf 102264245534766) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595473) (lf 9150422830154240180278) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722499121) (lf 738667308729532428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84628054252196339615170568) (lf 136349106503747) (lf 140753461166140) (lf 84628054252196339615170568)) (node (lf 12953526441) (lf 6862945483724127797272) (lf 12953526441) (lf 12953526441)) (node (lf 5973286937) (lf 1080969471202000960) (lf 5973286937) (lf 5973286937)) (node (lf 13872496543863466164312) (lf 93468420816916) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88859811120682653817520134) (lf 116561319460910) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11806208975238779568176) (lf 9150341752166807830558) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 116009483075620) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 127555697705016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001325703) (lf 3391821) (lf 8560118003799113007142) (lf 92919001325703)) (node (lf 11068532865974057386020) (lf 1080977173353726030) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 1053955576127045770) (lf 1080956277062467624) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 792708305234821128) (lf 1925227) (lf 1925227))) (node (node (lf 7674638247921714299016) (lf 3391869) (lf 1153035865627951152) (lf 7674638247921714299016)) (node (lf 134152768077988) (lf 1080963975791640630) (lf 134152768077988) (lf 134152768077988)) (node (lf 1990867) (lf 1008906378532192310) (lf 1990867) (lf 1990867)) (node (lf 132507057856721) (lf 7674638245168773726220) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959676955) (lf 954870333587488792) (lf 8781713142954398154832) (lf 3959676955)) (node (lf 33539064487963) (lf 6863008534118911098904) (lf 33539064487963) (lf 33539064487963)) (node (lf 761883) (lf 1117002666804346952) (lf 761883) (lf 761883)) (node (lf 9445854496202495295672) (lf 101166076067876) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 57727649128487) (lf 1008906383028650038) (lf 57727649128487) (lf 57727649128487)) (node (lf 565315) (lf 9150404802561591132190) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 129749620514876) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 129755526299716) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 1138821) (lf 3424537) (lf 17181573200) (lf 1138821)) (node (lf 26940786647049) (lf 864793387331960867) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 7822257243650597011486) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 17181597756) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001391241) (lf 3408207) (lf 140748628918310) (lf 92919001391241)) (node (lf 26941189349391) (lf 1080980471888609364) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162629) (lf 8855392010868080934952) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 8707655911099364409352) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 3539325) (lf 1153051258790969392) (lf 10134659219)) (node (lf 34638441930803) (lf 927843787484020794) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762089264516544363790356) (lf 8855364996966898057270) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314385) (lf 8560117989505461846028) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269899) (lf 1080953530968047640) (lf 9003074085033454960744) (lf 1269899)) (node (lf 94905178124558541550600218) (lf 7822239225953552613400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 614427) (lf 8265096218100487585864) (lf 614427) (lf 614427)) (node (lf 2056427) (lf 127554355527716) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 6789167521225479897124) (lf 2483101701)) (node (lf 101716168335497) (lf 1080966172667043898) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217785703672605851654) (lf 9150485867354883948574) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 630578718649188360) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3490135) (lf 8560118005998136262698) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 1008889889079164952) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929432590) (lf 954865381221548078) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957302051044) (lf 1153029265873731592) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10268876933) (lf 107214598701110) (lf 7674728341350577111096) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 1080973871396290632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974931) (lf 7822320309438543102010) (lf 974931) (lf 974931)) (node (lf 2007157) (lf 1153051256375050252) (lf 2007157) (lf 2007157))) (node (node (lf 10551960965571011592206) (lf 1008913529518686238) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244535) (lf 8265006119719660945432) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 8855446078252865290324) (lf 6510321741) (lf 6510321741)) (node (lf 16846282943) (lf 104465013653546) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 13221798021) (lf 3277113) (lf 8560118002699601379364) (lf 13221798021)) (node (lf 3959808043) (lf 1008913531800387648) (lf 3959808043) (lf 3959808043)) (node (lf 99135164195684672269221896) (lf 7379517376979811090472) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820872) (lf 17180983304) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 43433863667727) (lf 3342691) (lf 8707800044979138199594) (lf 43433863667727)) (node (lf 132504104607889) (lf 819747500822282280) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192783) (lf 116553870311470) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 9395732492) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 116557896908835) (lf 1044942872669356092) (lf 12282159251)) (node (lf 11511308769138242404392) (lf 1117024658647875696) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2023575) (lf 9150593969139103825978) (lf 2023575) (lf 2023575)) (node (lf 8121147447) (lf 8707628892800135020558) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400995) (lf 1008913530189774888) (lf 1400995) (lf 1400995)) (node (lf 105015911309471) (lf 8265096191712208519192) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457315920) (lf 14161362986) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303419248833) (lf 130853695766576) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 8707908128071660404772) (lf 7305658333200028598407)) (node (lf 7315218445) (lf 1117002671837872200) (lf 7315218445) (lf 7315218445)) (node (lf 8560226109437932765320) (lf 7822284270745919422504) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 8707610875103090622472) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316511015053) (lf 3252619) (lf 1071953475719888944) (lf 97316511015053)) (node (lf 12416606373) (lf 116557896908846) (lf 12416606373) (lf 12416606373)) (node (lf 1080987069898670280) (lf 8265006136212335362102) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312604388730732592) (lf 6789149493632830849036) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 101715094446217) (lf 819744752580083736) (lf 8560226103384309628990) (lf 101715094446217)) (node (lf 16711622809) (lf 8264898033328603856920) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 9150512907644345892928) (lf 14564368537) (lf 14564368537)) (node (lf 13872496542763149099064) (lf 738671706776043540) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1035927981128999074) (lf 878304194132918326) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115691389105) (lf 86866519244830) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892547) (lf 950360688256548912) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 13153894460) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 130857722298476) (lf 1138823)) (node (lf 57727112224777) (lf 900822190994817082) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 7379562407478526738462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1062965523690389572) (lf 15638241477) (lf 15638241477))) (node (node (lf 6198790635083801870468) (lf 3539279) (lf 8707908129171172032550) (lf 6198790635083801870468)) (node (lf 61026184060967) (lf 1117015865977405536) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 837769590141796398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 8707691939896383438856) (lf 16040943819) (lf 16040943819))) (node (node (lf 46730922074131) (lf 136352529055779) (lf 8707746006181656166450) (lf 46730922074131)) (node (lf 93694038668630720082395158) (lf 1116994971833925690) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 8855446061760190873654) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014928) (lf 855760899175579660) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550660251) (lf 107212987285534) (lf 1153055660998295662) (lf 12550660251)) (node (lf 102816351084699) (lf 7084387477402337886232) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810635) (lf 9150593976835685220424) (lf 1810635) (lf 1810635)) (node (lf 8255348845) (lf 93469628776486) (lf 8255348845) (lf 8255348845)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 8560054952304818077732) (lf 2483200005)) (node (lf 101716168319113) (lf 900825483422728227) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503843527) (lf 8265096195010743402526) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 1153002877594271752) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3490139) (lf 882798990016872490) (lf 13624500363)) (node (lf 7583703087) (lf 86871082647582) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717199) (lf 900825483422728238) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 9003056017858387312648) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 107214867136570) (lf 8707800052675719594040) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 123154966773836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 954865381221695546) (lf 581655) (lf 581655)) (node (lf 8121131093) (lf 9529950222) (lf 8121131093) (lf 8121131093))) (node (node (lf 86441664369572064459407374) (lf 107213658374184) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211743) (lf 7600959361861928157208) (lf 35738356211743) (lf 35738356211743)) (node (lf 761933) (lf 950350790235832332) (lf 761933) (lf 761933)) (node (lf 140754267521214) (lf 129753781469226) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 882795691481989156) (lf 2617368583)) (node (lf 128654337392778) (lf 1080971125838446656) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912455614661) (lf 8264961092519480180776) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487591464) (lf 6789140484234552836104) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 87420906365063) (lf 3309929) (lf 8781713122063677227050) (lf 87420906365063)) (node (lf 131954281685136) (lf 92368641032232) (lf 131954281685136) (lf 131954281685136)) (node (lf 62128917192777) (lf 1080987063388209198) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 129751768203276) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6715326495144419672198) (lf 123156242235488) (lf 1062963868517138492) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 6862900447727854010392) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 7822320312737077985344) (lf 5973385289) (lf 5973385289)) (node (lf 16712130743) (lf 882783596854083598) (lf 16712130743) (lf 16712130743))) (node (node (lf 11342749829) (lf 102265520603182) (lf 11342749829) (lf 11342749829)) (node (lf 864796144299327646) (lf 6715371534432717832222) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 140752589652176) (lf 13154017348) (lf 140752589652176) (lf 140752589652176)) (node (lf 3227907) (lf 104465550524466) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205152082650513412) (lf 3342663) (lf 765703200144965670) (lf 9740205152082650513412)) (node (lf 4094042125) (lf 116561319460940) (lf 4094042125) (lf 4094042125)) (node (lf 1663051) (lf 900812289551695912) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 765686707470549000) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114910844559503) (lf 3449251) (lf 7674728336952530599984) (lf 114910844559503)) (node (lf 16443138213) (lf 837769595913191478) (lf 16443138213) (lf 16443138213)) (node (lf 1080987069898621072) (lf 7600959378354602573878) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419363561) (lf 6789167508031340363788) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 972878684850667668) (lf 864780748853870616) (lf 9002947964452679057476) (lf 972878684850667668)) (node (lf 136901614182553) (lf 837753097467314200) (lf 136901614182553) (lf 136901614182553)) (node (lf 16711885001) (lf 8855446067257749012544) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283577) (lf 882786895388966932) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1384489) (lf 900827140072210486) (lf 1384489) (lf 1384489)) (node (lf 106115624272048) (lf 6863008537417445982238) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925283) (lf 116010422599730) (lf 1925283) (lf 1925283)) (node (lf 3195149) (lf 15972810812) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 17181868148) (lf 1204363)) (node (lf 57728185999369) (lf 927848738104918074) (lf 57728185999369) (lf 57728185999369)) (node (lf 954873085387358340) (lf 8265006123018195828766) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676901) (lf 1071984262045827155) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793767399558) (lf 3424597) (lf 792726996932493354) (lf 7379454317793767399558)) (node (lf 25841409253391) (lf 83572547764248) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 927841584031383598) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 1044909887320457224) (lf 1941613) (lf 1941613))) (node (node (lf 1243039678253408260) (lf 107212585435160) (lf 855785088431390776) (lf 1243039678253408260)) (node (lf 93696104730989123407757334) (lf 954868683783176256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 864793388137316410) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818464106941382832) (lf 1062926485121630220) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14832279693) (lf 878304192522305566) (lf 14832279693) (lf 14832279693)) (node (lf 1126004372998078618) (lf 7822257240352062128152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056403) (lf 1080977167783411788) (lf 2056403) (lf 2056403)) (node (lf 1711434936395464764) (lf 104464745218086) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 6789194542823244169252) (lf 10000343173)) (node (lf 128105521160329) (lf 105564055633984) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259987013) (lf 819747494782418984) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 96766150443016) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1207006482449645572) (lf 3440993) (lf 1071950177185005610) (lf 1207006482449645572)) (node (lf 4362477609) (lf 900806796556959774) (lf 4362477609) (lf 4362477609)) (node (lf 1071971074416623758) (lf 1008911876090232878) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856897071) (lf 6051171644292049518604) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2080579607) (lf 107215269789760) (lf 9003074058645175894072) (lf 2080579607)) (node (lf 66524816023607) (lf 1008919575893114958) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 7822347331036307374138) (lf 1777863) (lf 1777863)) (node (lf 16443662549) (lf 130851414065166) (lf 16443662549) (lf 16443662549))) (node (node (lf 104464276177038) (lf 878301994170105896) (lf 104464276177038) (lf 104464276177038)) (node (lf 34638576082975) (lf 9150485864056349065240) (lf 34638576082975) (lf 34638576082975)) (node (lf 794719) (lf 1062965519932293132) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 97868346441776) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 1071946878650122276) (lf 10134560903)) (node (lf 4094042155) (lf 927851485340483656) (lf 4094042155) (lf 4094042155)) (node (lf 114912455614601) (lf 837761894768394280) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 8707601867903835865096) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113810124955783) (lf 3342703) (lf 828759092486406192) (lf 113810124955783)) (node (lf 11289920813158002606098) (lf 1080956279210246184) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858284177) (lf 7822257256844736544822) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856716849) (lf 6272631652368769122316) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330428896601853558792) (lf 131951059927107) (lf 1071986461069115452) (lf 10330428896601853558792)) (node (lf 101717107875993) (lf 8264852997332330070040) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120967257) (lf 927847081589702720) (lf 8120967257) (lf 8120967257)) (node (lf 2023607) (lf 140747018305550) (lf 2023607) (lf 2023607))) (node (node (lf 1368103) (lf 109964249595950) (lf 1368103) (lf 1368103)) (node (lf 35738356228145) (lf 7822176178857304195102) (lf 35738356228145) (lf 35738356228145)) (node (lf 106994141370981130044981282) (lf 2097235) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 104465953177656) (lf 3293443) (lf 3293443)))) (node (node (node (lf 84122371432583) (lf 3457353) (lf 8560081975002093977638) (lf 84122371432583)) (node (lf 7315365925) (lf 136352529055820) (lf 7315365925) (lf 7315365925)) (node (lf 7181295691) (lf 8855337967672552390696) (lf 7181295691) (lf 7181295691)) (node (lf 9150634525732254580904) (lf 8560054936911655288840) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 114910844559497) (lf 3187075) (lf 8560226095687728234544) (lf 114910844559497)) (node (lf 16443187349) (lf 927841588460765238) (lf 16443187349) (lf 16443187349)) (node (lf 679955) (lf 9150485880549023481910) (lf 679955) (lf 679955)) (node (lf 141303419363505) (lf 1153014972490792972) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269787) (lf 89620398833688) (lf 1153055658179723332) (lf 1269787)) (node (lf 34638710399019) (lf 954846689523777560) (lf 34638710399019) (lf 34638710399019)) (node (lf 778333) (lf 954873077803089992) (lf 778333) (lf 778333)) (node (lf 9445854497302812229816) (lf 91270471270436) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727112241189) (lf 927848737836482614) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231119024) (lf 7822239229252087496734) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8929278100447367282850) (lf 1062965522885083192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 17181425726) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 8560036937906308562980) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 1008908582051905594) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 7600959365160463040542) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 140753327775852) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 3359063) (lf 8707655929791062081578) (lf 2885804043)) (node (lf 61026049810447) (lf 900803498022076440) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556295) (lf 864793387331960878) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194637) (lf 7231979435594699227144) (lf 7584194637) (lf 7584194637))) (node (node (lf 14295408787) (lf 9664225326) (lf 1071957873766400056) (lf 14295408787)) (node (lf 135802102669479) (lf 109960827076680) (lf 135802102669479) (lf 135802102669479)) (node (lf 729159) (lf 8855301948771138011194) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 1153029266142167052) (lf 16846332147) (lf 16846332147))) (node (node (lf 14765211788) (lf 900827138461597726) (lf 14765211788) (lf 14765211788)) (node (lf 4362575931) (lf 7379562404179991855128) (lf 4362575931) (lf 4362575931)) (node (lf 2056347) (lf 1080987063388209228) (lf 2056347) (lf 2056347)) (node (lf 17249034431) (lf 96768432144426) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 8560081973902582349860) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 954870336271843392) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 1008898681950552104) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 114358336749576) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3539297) (lf 8560172049193664806954) (lf 1171471)) (node (lf 11216124835161333678120) (lf 1008893187614048286) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53331750412365) (lf 1008916274136809518) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194347) (lf 90169349013516) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671562903) (lf 9664299075) (lf 1062953972912341052) (lf 10671562903)) (node (lf 35737953443865) (lf 1080980468466057300) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023635) (lf 8265096210403906191418) (lf 2023635) (lf 2023635)) (node (lf 1117027414004498644) (lf 8560027918612425900046) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 352291) (lf 900812289282998307) (lf 352291) (lf 352291)) (node (lf 12953575611) (lf 1080947480969445400) (lf 12953575611) (lf 12953575611)) (node (lf 12986944728738600517712) (lf 116008006680590) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248821441) (lf 107763951239216) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 8560172045895129923620) (lf 11208351879)) (node (lf 2885984269) (lf 1008916278633300040) (lf 2885984269) (lf 2885984269)) (node (lf 119311039013001) (lf 9150422822457658785832) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388489) (lf 6789149491433807593480) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927828394321764490) (lf 3457393) (lf 882802288551755824) (lf 927828394321764490)) (node (lf 16308953267) (lf 105562780467246) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353737) (lf 7379562420672666271798) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 7674584201973245181964) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330573028832560988168) (lf 136352529252472) (lf 140753863868476) (lf 10330573028832560988168)) (node (lf 12953526425) (lf 7084306412609045069848) (lf 12953526425) (lf 12953526425)) (node (lf 8120901657) (lf 1116998268757835840) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466164280) (lf 96766955749396) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88859811120685952352403462) (lf 123158389325870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 819741997224280094) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 1062965521542905892) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 129754720993336) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187370119) (lf 3440973) (lf 1153022670817132582) (lf 110511187370119)) (node (lf 11068532865974057385996) (lf 1117005970372755534) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 44535388921925) (lf 1116985074618302504) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 7010555456314998652936) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256140) (lf 3416479) (lf 8707908134668730171440) (lf 936845489248256140)) (node (lf 134152768077972) (lf 1116992772810670134) (lf 134152768077972) (lf 134152768077972)) (node (lf 1728659) (lf 1080963973643862070) (lf 1728659) (lf 1728659)) (node (lf 132507057856689) (lf 8707655913298387664908) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3959644179) (lf 1008889885857439768) (lf 9003074071839315427408) (lf 3959644179)) (node (lf 67624059232307) (lf 7084369463003828371480) (lf 67624059232307) (lf 67624059232307)) (node (lf 778315) (lf 7822347338732888768584) (lf 778315) (lf 778315)) (node (lf 2056315) (lf 11006345252) (lf 2056315) (lf 2056315))) (node (node (lf 31338833174537) (lf 1008913531129298998) (lf 31338833174537) (lf 31338833174537)) (node (lf 581699) (lf 7084387480700872769566) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 129756532932668) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 127557308317776) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p37628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ca952c7510eaa17da407c3af101e4a92978c2d306254bbe93783e2a3e713e48f952ed824a159c28a52eb89be496e2b485c8901f203c1cf925aa5d30624931485d90be2172973c72f0ec149b645d839f24d9222e470888aa5cb0d7c0b552e389ca173a8d1c3cb23454b862ad92df8c7e1d9296ec3bb07dd0f060c183c08b7f155426785bea5b7102c24752d9a322007a96bc4dd096d4b5609681d4a5a7048c0b752d18a5e0562967c40b1ff14b362a392cb877a468a948c85310b6242445e880f11764a440d452c9a4ba04dc45f81a91033217c40c484391de210a963c8b7258b23bc40352c38d364632960c5b325514afe08f801ea46348c40d4526da4da0f7a95ec8ff11fa1e6295dc85310b6242445e880f117606a42be85c2a57315ac92b52b78d8612c295ac3c50366167c3d652798b6e05f42e088b3121204dc1db9278a5670f148cb527ba4f6203a958c7870f0a17da957c4fd0f0a1c9240bc81724da0f82873c29f21cd4ab63c483cb0f654aae06984b2a55313e428a52a78f223f12952c13b249d4a8e30586a4a5433f5c1ec8fbca53f01a40af529d89f2144294dc8bd11754a662a9815aa34f469c0ad5297826e493a04cc42d0a91025e04b800501314a5619a83dea47b197491e5293866a0f8a948c5230b854a3e39a87390bed4a3615a83e2a51715ac3db9256a5130b6c1c952878f060e7c3cb52858f720f141b083f2a5070b6c1cb52818d7e1b042fb527f8ae605ba93ec1730142015408c527b921222ca93cc80f03510f061e0814b036549de2b99238986b052461a5275831a032c0d852738b660672922c55309e24912938d19907be49be45d926d917a216a935c56f0cd21dea3e2c56b0f8949a63a7814b05b60d441945267821a0672932c0cb0176007a931c12303394986092819ca4bf0f1c0a591a2a4bb15642e1525b9212214c1ef41198242046400f52598296465a92bc5b30b994956214846aa4a747043cb525191fe23f2927c5bb075605f40d447c58b661f142e6524d913622f44828796912b2254925c8ff10e549268e09198912f23bc44b524789e21534284865123314916284815b100b225447f8804a4871e243a687b9077e1eb2920c13f02dd48fe3cb85c32383470447e523d8e9a194c2fb878724771afc3d55239828605ba91bc7270f2d48d645e8816a46722ec45e88f2a4630f7c917c80f1212214a916c1430eae0ca2915c5630b6a144a914c3430abe057a913c0a523d9207e0378631903e23dc3f2462f8c6218bc2a452258f12488e3ab87aca44323cc90fc8bd101548763058672a4371a2c0528250a43302b42d051f98c5a1a448fc81eca42f1a2c12652158e9a1de2909c7030f910b4637b83eb05a148463a7920f8ade19bc3bc520d8152093a434c8b110d1206e411881aa417188c3265209885a007a903c3fd0a0610428e4c5630a911df602291c88eeb1dd429c877c9197239c46552058d0a1a920c9c1930322007a3f7c8f90fdd1f2e3e58002906b017c12785e303d91f363e68002857f20d415f483791ee20da406c15f0fc71f8c406441d88061072472c86711aa2392463c05f03d1208e47b881e8fa31f4441147dd8bae1f7446352038d46480634386890b4120d640f88f7106947ee10c81c323fe07542ec85db23f547fe002800703d2178c127483b8d16093a3eac7d510751ffe20180470c3a106220dc403008e187420d47d98fb21ffa8fec68b0d4d20e641088f9107147ee0f491f9801e093a8fbd1c5034147d62b191f38b6a1452432c8e710c947c60e180470c3a07528f7c695015e0942461c7d11186175a8f6c691049d1ab62d885610b951aa635485db0d5947ae484880e81c31e2468f40df81be003c0704e71a3d639c426584bd167147ae7388b2709822c828f4c341066e0d0c5ad518f86760d145bf4e5b9cb6462a73fc4cb0c7e45e2738cb2b1662131458f4e638096188c0ed4c8d991a1cbc6434e5ba31a1b348c74285850a396c735828b1ce10a1673f8e63050a397273fc295050639fa8f3c535030e479605785a0a3c71c84306873ea3c302ac2d0425381521a2c12951df87c62f7647688ef10ad1f865ee8bd5184e190461247df91e223cc3ef87e110ee202c225852f02b9477647891db91c221da8ecc56909c2172a61ac0cf23a12f7661a8bdd0c7e2f6a61ac6430c8a30d233dc7070cf319ec2ec8678a3af1c3416851d583fa07c472a51d38ad61f042e651d1830606c28e7c6910d914736349824ea3970e6c3c6c78d0f1617da236c18d003d119e236853708cd4726201850f0c321072347c4030c3a04c420e468d8d1e1a342d051c78ae205c28e2c185030e007a8e1c57102e5194645a864f91fe22522e9c6510ba6193a8e0c8ff116946fe34d8d0ea37b11c424851bb88f612e28dcc1c3038a08fa446c7e1111946de1b1812b02e146d626991b3885212da8d8c42909a612ca8d7c7890f5d46b672e8e7b04023a128d5c69104a546a62dd855f026e0d0c0d6815f234f203c4848802872b15cc0b941758496093c0c486930d2a16820b5c1750a7605aa1c9c3950b3e0e4a8d2c60d0ce1468e0c781b2a3430234234519f8abe0cf43b0519d875e46528cdc5470a720234091857786c605c228ec4f10a3a15dc28451998b6e15342d285c2a32f060c0d95195827606a28c9c5590b7d464605180a70b41) (ReplayFast.packedGroup 6 0x1ed440548f98b724e7247bc5a911f923be2db92ba91db16dc94847df8aba1f7a0bac1c702e9239e2b8937a91c3156493c48d78f6a48f246ac5a5248d1a3e01f868e91a313549a14835838e20d2462c1c7242d23060e391f8917b0d048c748b183f64752457c2031cc5217e0e391fe8b8f159c8db41ab8b7606aa2e2c5b70b8d0b5e0e082d685ab070416a42d983820b620edc1bd03b5077e0de81de849306fc124440f87fa103a208c3fd0821142e278850a894716e4251450989e21422282c4f10a0912a62db85c4835f16ec0d741a78b76069a0d6c5bb0359129e2dc84a8894b16e425344a18b7212820e6c5b9094906ee0dd81cc909f217c42748a7917a229a437c8bd10dd21e645e88788f9f239c3e747fb91ce1fea3e6c8f90f99218e47c88628ff323e43fc488191c22202418c8e11061228647788a0914b23bc47648a391fe228a43ec8ff10f920be47f882e90a32424452484992122122419c90910651f6e42887da915b214446b48ab90a22342435c85110d51fce45887f28fd722c43f5484791aa211a3fec8d50ff9175e47b85d68f9723dc3e545d79182175a454c8c50bad162e456858a914f22bc2c548a59152162a451c8ab0b1514ce45285329143228c299486f914e14ca436c8a10a65109e43684268fb721bc21340038fb6000a3e9c7d300051f3e3e78002a77b188c0eec1bd03b916fe2db85bea77704ec0d4c5bb03514ee62ac85c18b6e17029dbc183027e06ca8cfc747233d46762dd919ca6bf15cc9af53618ae24d8293bc35b24ed48ae27c922aa41b071c906521186b24842463c1c5118d489e0e3922684a7071c12951cd838e47328d5c1c72355105620184148e4b13f4392410b89fe042a0eac1c303a907ae0e281ea83db07140f6424b838e092a0f4c1c503d1079e0e281e683cb07140f2451989f21462289c4f90a25145e27c851688fb101c23e44178806105a20cc403083109360e3824c84a3071c128424f838e093a172c1c905c94c961e39324a55f1d44957521b838e486a8f7c1c723dd4ed605d80b92767007c08c813d02d94b8e2d992e2a76316cc27287bb0b9d4ebe3db85cca75b15bc3348778a75704340cd53a98f0e1e14360923d251e1dd228ac5650a294e9e0be83a526e114562da84f9026214529d2c6a90d363f7a9d1c01f274305148e8539f899a1a6c8c0539d834e161c251539b8852135c235473b88e2123a28ac73b0a294e6609c91938ab216dc0af92c72325203640688bea72f19a43b95395a4ea007a92cc3cd24b14e4e01a808ea723183439f85e50ce54e3e09c8316a71b16d405d812f03354e2e2da819d033e04bc08f93888a23191428853898172007a9c3c4290a914e163938778a707212c408538180d24dfe2048464a6eb2414441c8bd1105497644d8904a497492c43e48bb8c2219d243bc1d9210d202e3bb877b0e6a48f2404c8950889201e2db925d117622dc45e88ef11e6201c9a8451189f201ac2af834526ea14c4296815f1012202c47088bd10ee23cc224876708121c9c28840cf8196033c00f53518abe0d14035864526a14df609f91a28b8716dc2e1537b89c602240b6854508d523f62ab88fca6f30cec3a38760a6ef0c9c3cb537589f2157c1a2864526ea1d9429788f111e6238445e8877101611240ab8409021a144a9bac55f068a01ac322815f24421d9247ec8fd0f2d4dce1a79316a6e316ec09b81a8a6df2f741ee536d821a4aa29b5c10d02dd4da6322876490eb23bc43a5367a58e055a9b2c55d02bd4d8e40388ef10ae0f7a9a8d35102bd4d8609f808902d90f6e19983daa6bf1d3c1ad877aa6bb1d5c1e752ab8852135c955535b86764d663a38764a6af0f34911450789e2141a9aac56d0b994d4e2388494a61716ec98553518a621d929a7c42108954d3637388ed11de23729a5c1c305f94d263a68776a5ab0bf496a82fe8faf000c45887d6a45b0f2491652c98b764b228f6c1c723d94d1e09b815aa68b13c40868508a32b16ec1dc9194a68710a495b53418a8a05b244dc8bd1135221633c900c907724244424161838e20ea0abc1610a46055a142c06b05094cfe3b992af24794cf641f8852a6774b1442b5339917e4cde42e83e487b70ac41d683da91bf238446f53358a76151c3bb522d85b648b2999c74d0f594cc609f81b102e605bc0659330a35b41dc10b91aca663046c980532f90ba0f8a996c4d523654cae09c83150406057a918c5bb246148b61a7922c91fb1d84193c32711f94ca61d5813707be48bc9275327a4a2215298dc55f26354afe9818760826704cc95f532582964c8e0c781b8a64318fc22252838f120624941531f88de1682976c4f90b6a4bb298ec7bf06960fca98dc15b24421d82193c8ff11d50c961928547064d4c663de83f2a62f04940a1856702dd4c562c88593072d4c4e278872f0a114c461cf83dea44b0f24912530f8ada4b4a986c18903394b4e0a1834f25a54c2e0d4922f07c54c2625680dea60f0b6c1a782fea60b1f1c97153038c9e23aa980c08100ee007a91fc5b70aae16a491f51f589f247d297fc56d0f7e173297ec5b325661efc29d85cca5f70c4c1c28841109723fc42552f989e2102c28252f7806a02f241fc909107d4bd64758760a4fb16cc0c1813f0ada465c8e885cd07d2067c93e819ca4c316d493052f385ee067244fc909113e)) (q (ReplayFast.packedGroup 6 0x547634d87830f31546e2b484df0ba15466205872f22ed4afe95f8504aa2f229c48251a782fa0ed409d91a7277549362d6872f249a1422a8ac74729d5544e3c387b2aa23092ca83550f8d421e62a86c66d09c6119aa83d5072a1e543484b82751dd9543e12a826b04d23bc2a86c25d04be3be2a83d50720723b641319024aa0f541c76b826f2051542e12a826d04d242d2a84c25d04c24392a83c25904ae3b72a82c107029d1f8e04584668a3b155ca82443789e210dc449889d0c9e227c3f188eb02ba10ec3b1450b826e469c9b84439808a107221bc4f10a3a142c21c815d10061f8c44f88f5086d10e621c8441113e23a43b155058aa2157c5e3445d8b56142222ac45d08aa1522a81c5a50a11540643e8494a9ff097413490a0a9fb04e40ad54fb8816141aa7cd29b0b8153de3b094f5a4661702a79c72f287953c62af88a5258a1d94298815aa9df001c127549588165252a76c4d90b9d53ae2a894e98e5e16b4a1e531b82724c6aa73c40b275553962b485cca9c710a426a846aa9c30ebc09d88ef07bd470e04683570286470aa6fc189295152bea5785c2a9bb104c097922aa98f531c23154db87760b6c98a54d98ade19a423153a98e9a1eb49d487b0a9af494440854d5800e0242a69c54f27fd53469288796890b121442854cf8152007a41ac0a91069533630393c8a997175c43054c9814a093a9c9c0592725531e01d841ca98b101c2d054c38c361cfa21bc4370ec553069e19233233152fe2d285c0a97b49ec8cc54bb8cca1dd2a5cc3552971505e3979416a9731d3c3dc934907861dec3d687b10e7252de31492b0a96b4ac43d554b38d2a02bc12747dba3d64652333c5db049d196e32d86670bed000e3ed8002a9631a142fb54afa466467a9a4c7b9269152b619282fd23f60e4aa55c2db29531e241cb54a7868a19043b341d7916e4b14459883f0272056c0af810d00d20bfc12082d303ae0c52a52c1d5000a07a2a51c66b0ee9528636386c50bed527e30a8418a93b1aa47f6549b881645d2a4cc9010f25525e47d8792a92b16ac8de93fd0a09524e2829491a6061d72a47c78310a121be43788f2909f213c483548d8f6e4d2240cc81911e9522e94d85c2a9130d8c0b554878282024aa24c567024a51249f1c1250ace4f8aa24c5b52892144aa42c7890f65520e0a18172a90310a4258407d80fa05040b6547f8b0a1252a3ec8a510ea4e72a16c69b285a123aa3dc905253612a2a3cc08902d53f662058fd8a8ef11c442854758a72151c0b654738082105aa38c54702dd51be210937aa8db16942a684c908164feaa35c0d1003d5006a008508a8d3017c0f654678eb63f7aa32c64526b5518e2b98367101551863da874d0ef5202e3a6880aa8bf021c0b5545d827e49d461a8118a8b71d343d554598a6e15140b854578cca17daa2ac40b22d9514e30e841ca8a30bec8f18302a89f222c45c544d8a5e128aa25c4bf26f5512602081a2a87f048ca1f5447876a51160be93baa76705049d954438c6a1d72a20c42909d950fe1b3816aa87b4afc284543b80821062a1cd25d0f254eae43e864f0932141c05993aaa86f028405e54358b66067a0d9c547036550ce1d287b0a863137c2d985690b954efe9df8508a5a31134225850325a150be24a942d8b0a1e4aa15c757079a1ecaa14c3cb284f1e243d654258f5a1eac1d286af035a0734a11c88b1029026602e8098a68b1c9c9a247538a621d8216fc75305be1c92a10d1910179398e2b08e62a44350349109358a83f00dc048541d8f121682a0dc60d234a17962f2873e85bb22542824147828e0b72a0cc0a923d923e6409888911f1505ea069221233d4dfe2a984f1026e16ec3a3919f11d223ac44f864f083e4dfc2825415a54a1eaa9b6c72726d912be34684af08f94d6619e9358a82710a4259541188165012a07c6190839503609c833d02bd502e21084a2a70b4e143c954098ad61f042e854078b664762484c14d121150162d2872f233219463288504a807141ca00c64f116a170a9ffc40b0a0e123c9fec88111314e8e61a80e9017202ec9d153cba79647429fdc5070c9e4fe645a85c0901316ac20588090a0d4fde25086e1111b223447153f582621cfa9f9c0bb0345492e222924b091d4fc607991f78b6647da9f7c145003d4fb629d91d0a7d715bc33792bba57611a29f4c9010f2d4f9e0348158a7cb18d43bc42dd85ba042a9f1c5b50a264aa49f0c61908314f7e1e681b28fbf1f7c3b253dda60614129edc0bf0842129297ac5530e5e16b428492450c9e14c497a53d98ad64f5e2d985caa7ab1d1c2a984f10e5e16b48cf88e911d6227c32784390a094f4e31f912ca7a311c425153cf8b4a1cbc2e086510a114f360a2810aa79702fc251523da47a14621bfc37f10a14f263eb88a8a78f10ec44f53bf900a05629ced3bf0eb94e664529399273a10243938518a78b1f2c3fb53c38e5e467a9e0d2330b894efe2968444a73b18fc3b3539990ea229431f84450a5a1d929bdc47109414d0e176821f06554cae16d8324a577150c3bc52918c1e105293cc1d1039e1072923c0b3237948f63ff83028f9b0094087806f0f9a1f9a90bc42908c547fe19c9398a3f300dc01d8512a3ab016c2a451b78d3640028c7c727021a145a731c5b10b9124260a3801e91ff123c250883b10f523f619c932a9017) (q (ReplayFast.packedGroup 6 0x298ca8c8a86a25b0db43a687b90621423689690f703f24232b31c4032b6150e63979438a6930db42b99348acc3048c0cc517ba2f243dc368917aac8b08ac0ea55a38b4e568aad0d5a115193976271964e91633974b2288b1203e081c732565f880610142b88468acbb167c2c8819cacb70d7416183f8acb3072cac682772b4d595e1c585a0ac7b1d5cb1e5655acaa12fc2648a58acab29a42618a54ab63159cad856538b4e12fc2389501297d594644088b8ac9f100c20280890ae21192b26c4dd2c9557262b895c8ac97101c20292b6ac93003400a80952c8f138c04756459cba3a1481f81f520ed5366201840529b1590e11692d4ac8308b4b06563f8ae613ec202874f2c7b050c2a4563b82960cb2b1cd24307860b92b1bc2af213d58d651c840b147d58ce0528250ac630d0cab6562f819a11ec25954578f6a516aa1cc5ad2872142290bc4d5242d1e6e2d885128cb31964a2b47958f2a15ec3cd562d8d3a1b8ab15c5b326a94f3e2ab93ceac5315ec2c492c8ac4f18343b58676ac4b001400780bcac470104a52c615083918ae31582190c225292b10c2ed072d587e125824d000e5842b0ec24f0735586e0e481c7073558660528160915f06f4457539381e24e4ab0bc5e3049d585647783e2ac27071c12885ed003d567601f959cac23176c0ea560f814a092ab06c6112c1700fc0ea5339a6724662b04c62b03cd581e38d82d8ac0b003c127560382fa4dc2b00c611046657fe01c81d4a43b1bec90e55fd80b207aaafdc62d03cd57e602f81e4abef01640f455f580b20792641c0c7190557ce024806eabe310cc273481b9036579a1bfc37d06fd57be2aa8d4eabcb012caf243078c5a07a216ac383060e0b52af6c04b03b957ae36a95e98c3e192aaf3c04f0546579631281daa97f1534a5f55e398d2319425f8c62abc3192caefc8ab1051577631688c6abb702a402f80e2862315cc3bd430f862214c418755058ade15cc04a416382c65412287c2fd0a1e0beaaecc06500be12caaebc6170d555756345920caba7108426184a2aba31ae426381ccab9729bc536801e8647151c3d587ad0c5a0c8c0f64d97ab9635ec2618d96ab9b1334ae655cf898213146bc55cd898e133c6ba55cb897e13246c152bb8ade4aeaae4c08911ce05b432f8545083a1192ae3c60b0c261dcaae2c55509861702ae1c5550b89570628f852f0b8249ec0d447638e8e19143b155bf8ab618fca3e55bd8ace0204094816ca71b04942da85670a264aa430c938d033602e420c8089276605b2addcef9207209e487246658cca1de2adcc68b2b6f185c35355b58c8218fc63a500ba01e3f1c36d900aab670d7c1f955b1824a144aad7d5af208e407c0ff8e54ab5f56bc0f9820b1cc956be74681f520f956b646f88b8ab0f0b1c1fa4e5d9cba08240fe82151c913976ac3820f03ee397284ed09d2b5a43aaac3d5871c9956b682182751e01427684e905904d63c6a84ec26904de3b9238cc7192166414c12a90e28e331c6412b8269205d1c6681f825d213913a636184e90e3156ae01b8094ab2b565481a8ef704ea42e2acad59504c609747725595ab2a4162ad4c30302120b92ac6d5a92b1a3bc41308edcab1b099cac655a99e2e415412f90b4ab4f569c13182752061569e77a825d1dc5569607380f50965568e2ab84cd29ed5686547863f14c1567e7f2825d1f4d40ee81d959f20b609c4826559f84d209b489f503ba07643b413b90dcab3b185c0ea5599ab32566c53184cd14a9566e26784c914e956665468a61098a29eaacbd4f71359565678d825f2171564e761825d1d7d56468288f1304d64382ac7c2472171563613c902893cb27944f39280ab1753d43b255898d220932ac3c203203151a63169468ab0b16c42b085ccab070734ac0c5790b8155fe3d787b10eaa4ac2abec5a70b8155ee1e280ce81af169c26685c081ab035c06a801eaaf3179c2f686c8aaef176c36455758742091c85a55738b6a4a72aa7c0c703594f160129371035a160c0bd81790092228408a83ff27894db645292c526d94f062ab84cf27824b7a18ac1bd03820c52a80d501116918e631c954eaae316d4986556f8ffa0452ab6c55f02b555ae0c4819ea6db157c8cf936d02b54c6e3a3931aaad316442c98398aacf138c336846aaacb18bc0f6556388f6007aab0c56308d5557e12786910d161c52aaec7bd078a0fd2aadc03d0082144a9f9c5b5025e4fcaaacc183033d033ea9f80cea71747149c540cf819e11b6a9f81b7036a052423641a3a54a1ec20ccc1990b26068aaabc7830f2d555605080dca4cb060c61a953f036a49940cc555389aa1b0c38b54cb892a126423994cb082155462ac85c2aa9f13242d485590b6e464c0ad80250876110444f858109ee123c34c88a90fb20452aa6c7bd0f59552e1de83f4aa93032c8d555479f6e3eec1bd8f9eaa8b2044a235543831e06d2a5ec53b0a8a11a29ddd4bd27755436045950ca8031694a00538981764e229e6c18b279955063b083270f3554fe0a29196aa7b060c0ce553b8772332aa9cc64b2a6f01bca9ac7eb119d54ce3c492cd0f5954c625684ecaa5f11c40e653ef82924fbaa96c4db0b9d54ae2a8855b176154a629c853b2569549e43787648367164c2c883c5036654961e287aca57f1cbc95f55238ad213842e855218c7e4032a8fc8a50ec9) (ReplayFast.packedGroup 6 0xedc6664a27944e0f0c9418b9b16f61aa4b78c3b70d423fd2512c5af0aae170c27894050e5e2892513c5af0aae170c45991eb144e066405c834b07864a0c1f7824b05825cbcb0196f1076e0d14620572f8d52317435083451fbd289e2d785570b8622cc8f58a272c060edc57551a583c646925b4d72f2551289e9418b0c944b22d492888b30b7616bc0be878310a22556241879291fb16bc2ab85c3116e4b1445a864f12aa23f4086813126265cc247ec5af0aae170c45b92c5114a22d443e88b323d65ccc3a3813b288e23f428085b52d5e2e6c5138a25233e4d6419e936d0e521cb42b186391a5523f62d785570b8622cc8f59733288e1aa445b88a5116a494443e875911fa2f245cd940528221cbc1df94df0d4210245da966f26f2404425d8b6923c61f8a47ec7470d5216bc2ab85c3116e4b1445288b3107e1d64a60919f26b20cf46a086a1077e537c7ef82d306ba23f464657338d52066405d80b90eb2280450186a11fda0e8466d83bf29be5abc1708d0b003e5014a08872f2d62102467a9011097601ec8f1846692ab16bc2ab85c3116e4b1445991eb0b762aa457e8955026e5304a068747067a4d1c9e283b915d55cc65e48d0b067a4d1ab97c56324795cb61df81890f120e64091835f033251c405291ed29095cae2da97298ffe1462b93c0890ae20664b92c07f27695b562b8808900fe5b540b65723830e0614091807726025b1cb90c1c305f55c7e2648b26ae3b350469592cf89924b3ab8dc72725d95c660be8cdaae2f10b4b685715897618d42335713848e0e1ab88c07b08d55c3e2208498ae1b169caa8570ba68e5c269639550ae0f47e40b65705864e1d7ab81c8df10b14b86265863f25c214b44045701975e2dcc34d80c72df15af639796bcadff51ccb738416adfb0e7c99456fb87ba4c9c3ca56f98d725bdc44686e2adef1ae4a9756f5a64e0f82b79c005000e036292ac56909a64952a11d423094551fe9a68764a67b4cf41894f71a2fe3dc4281916c8af715eca3f56838b661584b4156f19fae3f541bb8fa2addf0c9c3c956ed89962c42b75d0412a12427a884d11d21520dec88456b782465adab74c3a12a395b9e09681989e8f3d4c7a0825d1e8d442e88590bb221a0dec89f510ba21642d41ba90a2a2170e0c1bb910aadcb42a43ad90d0adc7101427d8548adc3169c2df5279a4f2090a9eec55127b94ece29d93b2adbf0b84b6d56dd8a6a15040b656db827a042aa38c53928e159e60749678adb3050403356d78b22167c0cd56d5acbe15c404480bb276a17842f4841d0ce652f2b69c1c9038a0caa874c59f033d3dae86f90e90a063daa9a0c537268159c62168066acbf0224b38965eada311ac23296cf8c1e1072b66c055006a024ab65c18702460d8c97b816aad8b5b148e456c9856e313ab63c18503920b942f891c4ad8b15c4ad8812508a605b2b61c4cd09822cdab60c4f10b56228a16ec55b0b5e102c397807585ba1112039c12b2d510006039800100e91d7e3af85210ecd5af62d585512d795afe3a383372d455af631f840b27bb4f743b3548f82fa523aaded5b12d6a56f49f054398aa250e24c9c3ab073e264ab54c36328bd1c8618182fb0e420b924c9d51d120e2174b5449919322264c00f56bb8b762bbc57b8afd2cfa1e0c0be84712a2d5ae61d583af15dd01fe0a0807f02d94fc62b685b30b96020403b93f0ad6f0234a4456b5824a47cab59c12306c605bab58c5af0aae170445a925110fa1cbc9e7810d2cdd5abe2da96ad83125aae098819ca827135ca0956a9873a0aec1ee56a788e21a6c31f969cad4b2f245d88bc10d3618fc265847108424fdab51d26729d55a862b484d30b954eae2d7840b257d4b862d592e108164eac475569f8e4e5a6ab4ec55b0b5e1cbc205947d10fe123ab4dc5b32d3549762d7872f08164a1c92e8504a3bb4aa43cd872708121d9c8ee8444ad37158409892a8a9f716aca7d56998292041c00f476386761d8aa8ec5af2a3950462aa9410a94f157ca5352df8aaa4b7a910c55f244120262a788089b2f57346cb55cf898e573aaebc68b2bad54ce1e59532aa130954a8454058a9a5012a55c3c929554d662af9358a81b157ca06442787fe109aa96c5b32a594e4e11193928647018c191416380ae058aa95c55f2a555a5e054824aa5070f24941548d8ad652329efc14b27bd4fee2a685a527f55a5609f92ca8f3715843cd5563896e12d42189562ad2716fc26788b911be1b9ab48c2c32d1f1ef41f8568d8eaa1d4495892810f5d472627c91c88a53130c21084a0895f47ac2dd8783249e05f429488508157168405584ae91ff11c447f568b86060bec390873ead13063c0d85687827e05cc93a9300ad0b100c2da96838262144aae9c4712ba55a0627d84050ae659fe3a68548acfb0e7ca8e52a1a5420f4c1ea8fb8acf703fc07c808b09cd59e625c84e6acef431c87c8257229d59d62ac8553150559ce20195b1001a17c42f385df024606640b5947928be03c40ea83f90606589c896873ea30f19048c356718bce177c33b8e5d0ce553e6a7c8904a49b1534926566f8b5e1e4c2c284952cdb02cc0cc566b8d421a7453a566983120efca545277824649dab33d2510f2556c62da95b0accb100c20285e70bbe15a4270846308ca022c339518b8e5e462aa8cc5df0be21cfc2018a9114ea)))) (q (q (ReplayFast.packedGroup 6 0x22dc45288b323d61c9c61887bd2e960cc43b087410a62272c5be896702fa4a04a1981a893971ef4b8787b113ca4a04b0183b713955d2eb99970f15315cce3de969123e20bec0e492812d1a1ec2b87c3a52c062bba618c1890f7a0efc3c49737235e47b41cc4323ae1e0c8ca208bf686475c3c19194410aae169c6188bf2ae1f0c8cb8796e52882169c6788cd7170e13244708c98ae1f0c8cb72973306965c3ab9ec7bd07f15cce19196e526325c3ea088a2519a55b9698681992d8b16443de83bf0f5e489cab456998f7a0efc1f9555f89922bca191d441064554c63c183a1247d51c6b7290caa8b3213c1c3544186964c661e19318a6370e84a8751a186960eec0c482db262a0e4c17d81a12337029401f80bc8647466c19147158cbe1c5423c86aaa337066405c84e3058e1ef47e58ff32abe095c7da50c98d425ac2542c25721910c8e54284bf15f22bdc191930d1ecb163c4684a859eca1d045428af89ecb06640598af915321ef42ab85a70b8222dc45288b510fa3d9480384d515ee46f4281876106620d141fc82c3158d369e1ae83ee950b1ef419183f1877e509a191cab1144a2bba0a2c7bd077e0fc2070c0e1028a23f46b78123276e169c54283cd19d21d1c2ab85c1116e2294191876126f20cc463592412d6e159c6a986511ad52a162648d5326c22c6a47ec13f25650526a2e9360828b03840a28d6f175205246748747067a23f4086813129d635aa47ec1832982466c6b54149a4b203820a2c3c1028a05245e58d0f1b1a157c19e88fd0782343c3a3973c91fb0f04687874703064eac8cd8da6829323f40a48a8491fb05240c1819d0b6a23f28cdc5b5033905262ab85a7029230c6397865082930f040a494c11769052628085570b4e1cbca384145828a2f2c0a48da70ec704c42da953c82930f046878747067a5cf41e08d0f0e8e0cf42d5855f15162a340c1819d0332164495f8409078a49940c183c5256654fc0da853b0a8a151c0a480a10f66007ca988762828b30c40a28a85826204b45428a872af62cfa0a2cc31028a1c9c8fa88fd950a2a1c47e8b3e98631cbc0a24987830630c48cb48fd878a49920a2c3c1028a23f44c34c31836a0284b4c49878782060c0ce810d02622f24685833d263523f62ab858f0b6a2f24685919f11e64a6cabe84bf167e4aac6d14763806a11920a2c5570b4e0f042e188b50c9e4c4c08692b3029205142d385570b8622dc45281990ec65ccc05c80bb233e261c4c4801e8ec72bf48cf8aa88b8f11a4a20846681c330c447e8d6f0aae169c60c87590f920c8c0708ce90286171c6a984c90ca217046b588b72b6216d42b3812527c610248fc947d02e219141ab8c6a8b8f050c3ab96c5244a347c5128d6a81c323f461883230eb21f246b78c1923360382191c72f2342159c6b540e18aae169c6a984c90b8222dc45288b323d61d1c3b186510ec21d746358d6b066218d4ad893e30ffe020c11f85c70646511c070519b986223f42b8919b23431c9c39796b51ad5466e618875911fa1f246b785a71832468427c85b5024615c43a38d6f0aae170c45988b723d62294a2393790ec21d7468f8c6b066218d40c4878923360234a2c947908d616843d584ab09d9468609d85a71ad613c42b887470aae16dc2e19405116622dc204889f114a107c9bc875d18d618d48d04c3191fa30c45d44c8b8b4e1324b874c3191fa30646b787590f925c3445b88b323d630c467492831a3e580c1db8cb898634b1445281370aae16dc5248747067a5034a60919f288e4d1c9e28d6b0e4e347c08683a523e626a629c942691fb16bc47e8c8b1866155cba589a917f60d4c98b8c310e5e1944612857125a55d2e2ab88f3253655f42648c2515824b960448bdb82464b924d4c557135626a42d7812306be06640b580352de230c4397865126f23094b5b8bdaae9311fc42857478eae0f0c0a18353033205ac0b7971d8ae25c72ba2c61508715d0e214962ea8e3342c3288cf49917048c1af819902d651c4645814325a615c41e1971d806a0fbc19680f1044601640494c8b824606641af816b006a16ecb96971d151a2a2c6878d4502fa1e0cb788da70aa21cbc4aa88eb26f2322c0438b42ade3048cb784955a4a2193c2d785510e5e14144aa96c0ae731a84b3b46518992102c32885c0ae3b155cb96812303320d7c0b580350b5e170c45991eb2e72511c586947901e65124a39971cae73048c5008a0319b6289468596f18ace5124930807f238923f647e8b592de22fec619855f0b5e170c45a92512506302c3c1834b0b5e5d0c61885b502622da43939738ae8749442d7872f2e731a843c956f198662d642d78139067a157c3ac85c3298222dc61888a50b6a04c48cf935926da1c9c2b18b6906ba1f8247ec8fd2e724a0c6a283c30d525bc46675741896a12e421484eeae7f4814a8986a2ae735ce45e5573d821a04c4a758da6ae7744748ad83e9227d5ce6687833d0e8e04dc2af973b2e723514a2383b51026229496288430ec24d64a068313062e1c9c169820305fe0d74645573b821a04c497a8da6ae7306241df8789072e343c19e96af0d52369c350872f1fbe0bac80857378f1247941cc573588121462b98c6a123195cbe3508794944f1a84b3748fd91fa155c2d785c3116622d48f5864f144e04340989313179204c49418d412c06) (ReplayFast.packedGroup 6 0x38421d87bd06460efcac38afa887704c421d809919b110ee1a5843a81331e0c0be85bb193634241db8098887710ec5ea409992aa2044b01400381c2000c04c916b0f7a0efcac38abea2d71ef48988c088133026400180e1295e45aaaa9c7bd077e561c55354af8f7a0efc38a95870d86037c57483b91eb2031c59b54158b6a4da68fa9728a5e3184c39f465f8d86197a91ed0b9214209a481a4e0582fa1e0c2d783a1263623ec4248e04a34310c425c516ba2d61ef45858ca9058e0fe41ae8c5b05563f2a8b5c7bd22630e847f949e58b6a47d428c82d30ffe0c0204cc00301c202645fc89e507760b6c855d315261927965ab83c3069627925ecc5b50b4127965ea9691068a2f6204cc003013227945c44e05870e091c5bc49e593ca03826ebc2c707dd27961a589e5058e2a9a453cd290c8a316a21dc331068a10ea04cc00301c202644534a278c8a16ac20593dc914f289c1a588a723420d2c5ea83450696468421d4a278b5e157c2dd8cf315f60b1cb9e833106ba5b946278cd90c8a01ac0be8783263623ec482890110f222943b2852d0a4e112cba48448914f0b1c4f240998006038404c82c71ee616bc2dd96e519b205f43c1931b074224143de8a271c0a229a0ebc1e1003d026600180e103ae026457d834b17ab0f0c3de875713ca1ec489195890dda42ac1329138944f11bc23888d11a09075e1a28331000603840eb8afb08770f0c3de875713ca5a443d88c3f18b61bb41db86a122d5075e0018099a3422bea001c0990e8e155c2d380e1000610ec0eb8b530992170445a88b710fa49444528bd5144e1c9c3978b550b6a48f25eac33106ba4da2310c5dd05c9075e2ab85a70f7a075c16383f507f206641df835d0172092c5ea84c90b8222d445b9251114a4d64322931b17a1075e2ab81d72afa132455b41d7916e22948cf872726b218d419e87470aae075c55b8645155910ee21d813b0f7a188416383f507f206641d283bf066202e412585570b4e375cabe84c917222dcc1d0958e9baf1d1c45988b5116e20fc92888a506261d8416987270e5e0c04b958426986316d428c46218876155c2d38621169230c42e04b4989922a7a310c7bd07e2160c39785390e4e47cc552443b8aae1d1cb8688b7114a467c393833d26b218d40eb813b258a057c45991eb288e16dc3de8621058e375c7e583f5114208541df843b18a91886b8688b7114a467c39787bd2e1a22dc452919f0e4e0cf409d8557258a057c9a38747116620fc18a91eb288e16dc9e2974b077247cc29c83f115b9000e04c80e10006188454982c7033202e43de83f907ea0d741df8b49169e2d2c12597328cbf2344aa9859b08f2197ca0a4715877e46ba310c7150c4130b642192f08e2b138c16385570b4e5b9489887270e5e47d4603931b120a4a6cabe84bf0e2a30b2898c5570b4e467c47588f324a24a6cabe84bf22621c563de86c311a21c54aa95131a63630123fcc2e1003d18862ab85a7295e1c9c39791f51579000e00186208c4f2d940ec8b768007000c09d96e5058e1ef41fc83f506620d741d286270e4e1cbc8fa8b9716ca2ddc1d0968e8c4f10cc3a385570b4e16dc3b088e911d623cc41f864f24a24a6c18983172afa12fc02984270b6a158cb42819d0b3a4c6c8984427a6362e5a029c4f108ba141444f8105081a014c31381130ff2109a310c6210006155c2d38c310b855d362c7859d033930c645991eb288e2a6a310c0030b061c9c39791f51549160e2ab87bd077e46bc36185832afa12fc55145838e8e22dc452876126f20cc4b488a94800704ec21987470aae169c2db970d067a22cc45a88b7107e21f445292c5062a4d648cf940d268e18d43938069004a47d4ba682c709c6040c61884670166160c2c3817902f61024248889f097e0ffc310804d00055d36397974a83af0b0c0eb574b8aae0cf445b92c5268e50343a3813b116620fc18a91eb0b6e4f141dc8ae683af0d740eb5369a6d22d225eacc0117ca2f54b99c24705564282b47c2ab21d551661db9602939710ac31943238f7a489204cc9cb01c20c8c2da855701324c34a2085a717e6557c5f74f73869627961e1968e81330c8c2da84f929ba158c8fa922b2d0a1c9c39e87371ee60b1c98684e30332067405c818513ca026294fd31b0742091ca2c40998aae169c5f7899101324c6a7b9c323245647d439b873d0ac65a144f28ab09397038419185b50aae272c163930d033a05dc7b9929f28825c3e2d38b8116fa557e26494f926371e0c98d529fae1a22cc8f59371074a1ef41fa4f738b6a06740bb930d058e155c8fa84e30e4e30c4a208f72a2634fcc4b58b9527160344a094f738ac65a149f984f90aae169c5be89670f064e2c98d809980f610b4480810108d622948988098986304dcb8688b3116e47ac9629371034e0e9405f83ef02020cc494f49cb81c20c8c4e58c311ee60f0c2da834b247a1cdc39e891712261ef43ab92810f6144c631a87410eb93dce1e1970d116647ac1a591a11ee613245819603076e2b827b9d68f0586025c3de87570f621be48988f7302aa3aaa618cc310b4e557cb878a9889d313a4388570f95de238456d4c318b6a13e461849cb8646158c8fa922b2d0a1cf439b89e5139550ce0c2814693cb0d2c1e1973293970c8c91591f50e6e1cf42b196850b6a13e42d385570b86)) (q (ReplayFast.packedGroup 6 0x26044208759178606640ce859f030a061ca28835d06960bd49c895b50d36404c1f683e907eb1efc1fa568f8c824022b3cc5db0bd61cfaadac35d0b661d643df85cf0b9a5394a8c85370a7214ec3d589c92b1f0f9c3d649c9abf6272404b88b115ad272605d80f301d222c403389c9003d554e2a8855f1791514604c85b3130206740c3818503324c3461f94512aa655d630d960aaaa716cc3ac819d030a4c34b4582fb0bba0b941e19552a8a31d6416080bd007e00d4b45945105f608fc2ee82e50642554e3df83f2aa773d8c0aa8e42987f1efc1fc4b798d52404204cc84107a206940a2869b0d52404c42086a90b5e26041e881a5028a1a6c04c8b7906ba0fb41f4834b20221cbc6428d09057254ec8764b7986ba14743ac872717864e441a582eb20260cc41f683e929be2f5c3a38bd50f06316c32082b921fd02661e881a5028a1a6c4208c3f16f20264aa9930d077e0664ab480a5017a00fc1815553908226041e881a5028a1a6c04c86a920221cbc69f940f87423fb204cc75910822de41e881a5028a1a6c4c0819917862fa404c930d077e537cab491e3014a162c8f68035290a14e42e3940e81331d645e18727185e0fac553875917861a6c7ef833d1ec6055472193932aa60264a2055539fda0c94177968b1f12176c126946b84ba3ebaa07c4ef2002132c5924c2f8d3616bc1f7946b1fbd2fa630c804108392f0e6fe92f096f326043ac8b79261a0efc0cc956907de02ec05c824f0582176c2f581d50e7e0c0a5bcc8410d520f440d281450d3626045f48303033202e45bc82c101ea03c4b0691f108ce2f0a5f4c7590d52066405d80b916f20b0407a80f127222f0ca07846696f30fbc5f48b57185e2de415790e493032604aa2c7bf2b0952be2af81370ec220640d754978b5e12649ba879293030f440d281450d3626044208c3ea6d316d417a9368a91f1d5c3d8546b874a0f0ca2087830f2623ec8f59603288e2e22a20cb99067a336288ac7830c4e525a61fc6a9202526061e881a5028a1a6c4c088410eb230fc1f4957106ba1aa488a91f509de19e473f8b24a22b0bac7f68ff5222a3f42926d1ef014a469e2d091a18f0e094288ac3751615320e6418b8906762d9a738c6130c2a14626fec5dd0bd61a8a61fc3d1034a051434d8981108230fa641c33d068a313a61fc5b516d21cdc39e819d030e06142cf81992ae21aa405e800b001a00fcaad94dd05f614e427782e507861ecca508e71200126069f989812d365a0ca03873d0831260642086a907a206940a2869b1302404a617c3a1173126061e881a5028a1a6c0cc88410d5216d4986898106620d2c1ae83ed07d22f5c6178b9916ce0ed415c90ec985f1d1c34d80b30b5e157c5e191f524561c9c204919f17aa23ac2c2887d092d2f5e66c8c4f07420ae48724bc38eb219e4ada9008930321041e881a5028a1a6c2da819d0b3a05dc9f986a9261a16bc2dd8b690e7a1cdc5eb898513022e649c596e907421e0c47d8dfd10a211c45e194a101a246825ebc69b0b6a06742ce819901721aa49868fdf067a0d145eb922b17d20fbc16080e7049647c461f8f472826320a5f4c3c319b2092caba8c9a97af1aa434d87591fbe0d1419e943b0a2614dc5eb82c101ea19e473f8c7497af1aa41f783c30f4a33ccb3c824b09965ce25abc33d1fbd2d561608b4987860fba420c3d1034a1b2c00187c70b66173c2e68539033a167c42087c70b6606740c3859f0332173429c85cf261a4c1405e803f0f5a1eac1f391ab0dd61a848ad96eb04ae434a420c3f90df21eaa313c5bb291d129e2a8855b1b0d12061af973c800703840018145094e1204313884128d62a4a420c627021a0cf43a394eb026251ac55e4627821a189c5a78783026210ec5aa46278e8e043419e94eb0c4e1d1c086833d29d604e42d382c70262301c3de83f507f20e941ae8be917ae076418b88410cbf494498d4481890251ac1918ab08c4f04c455e4481890251045584481826216dc08682c70f7a3dcc1fc8bef17ee0bdc17487830e5e4934240837d2229129e5ab84a7067a1d1c08694eb026230ba253cbf9064604346048783026230bc21dc6a12871051600180e1028a129c21d4583897e55f2253c10d1c12129c098946b0b061cbc55244a7821a38243a3862702622a949e794eb097e2d2419d8913122e2a8c25387bd0cbd189e0868131058e38242d3813b0e8e1ef4ac383f9074a0cc41ae94eb0c4e0c5c420916ba4a2109a704c13b2e1a0cf4963956c8877051400180e10876554c2dd8b9902fa1e0c0988bc712aa551221dc747021a0cf4a75843b28d604c459e443b8e8e043419e94eb0abe04c48d38d3e828b000c070843b1c12051454c916b28d71ef41df9586a2d716ec0868b7d02fa1e0c2408131170d12062ab85a709013826a2080e097ab5bbc3b0458b814a02f2066c0cd28d5120627893cf262650e424088970b15129e16382c3152905162538557021a5c3445b92c5268e0d1419888b50c9e169c9898323026231341618144894f155c086970d116e4b149a38345066222d432788b323d6169c98984a70262335c62693a72d21129eb868557021a22dc962934706624c6221dc5bb01c210ec5c487bd06460f0c3ab8b990f621eb40be8b790d5e1b0c3bf85af076e2f0c7048471018e228c4088887035e14bc253443b8006) (q (ReplayFast.packedGroup 6 0x1f323edc7470abe467c5ea88e90b121f6abacc0032eae339c1dc8cb6985b1cf48f94099876a1d1c09b8003288e02644098c2d2eb15d5e9419756aeb31c9c3978d69026250541805757800634740be9731196e4a7e3c185af253d5d561d78803258a47ac41f8857035a0c5c14683e2a4270e8c35082ad2246447490990d6aea7162435092bcaea30ec41d78c9a8fc7135c3f1551f8982031cb7b53f79212078403c80d10862019a46ec6e127ee2374296951eae9f222c44c485188e220ec428852526f55d2e1d78cd8ae9335a41d58d3eae7b2e9c1d58b98ae635cc4b99c3b1075632a2b98cd1d076e32da287c3432df9000e3ac80030a1e16cc2b685cb261e048c1af8bdb25d205bc939819901e600d40a096cb01265b1c22d82ff05f656c40e1861b238a17c439f572b8d3659bab94c1ed085e18b425c41eb8c5e07aab91c5df0bce19cab77c5df0bce19c2b72c12303322f6c01a835f2ce65c8ab65c1232d525b2a96ec5e10bd219ca5e1c5e10bd207140e186710475143e001835f02462f0c1fc819917b65bbc28783d10eb24b7407086a90d365ca48c696e92e5a5d1cb725729a2721c9c3ad8303231208acb0652dd8006048c0cc8bc306be0fe45ed803501e2143c3ac82c3017a003c049857125a65cb4b944f71800a02f26fac4b90dea12ca5e1c00306be2f0a5ebc74729e52f0e287800307a21d640918bdb03321ef4070972d2e8e5ca41f787a517860bfc18186a903921a6c01a8bd72c0202f400b801b01420b942ee841d03aa02342778e7f2ac6361cb618f7097871d640918bdb03325ca43ac8bc32cf21a6c01a8123049a2f5c05e80172dca580430d81d5011a13bc73f8d2925ba32fa5ebc69b0eb2517ca3c80f30cf22f5c73f8df5067631d2b94c0352dde5b9411596e903aa188417f56ef81e200d400b80bcadd308acaba56e5ad16188417d5691ace602e498049558b7605f43c189548a1f000c09295710b6a598c2b395b10a1e5124001450fa9ba01fc930835f26e65bc4b6381c30a1d56a622d845924f1554e0239452aa33102c7fd54ad882e10543ff803b0c1e090aa35c6eb0f5551462ed85e30ce5510634f86e6a81f20fc18b531388c219e2981c1551c894b76123869f2c6d44dead482fca26b028406c51338b6a04c45b4512583ca079c031862ea213501c665d3f3026231ce2b092c127c21e6a61fc0f516af04c40cc49a988b647e420c4819832a1682249c26920d90bc62498579093102668cf8819288d000e04c800305e11f7e3df83bf135217323bed519068a0cf462644858c8231ca001c00322121a6c61f42f18fbe0bc439787270132000c34d86cb090a2d5c3be86a9226a260464191391a120fac66583b922492d5e24282f10fbe1cbc5e387270132000c34d86cb0d520d744c08b571a11320e1df83ee890b026400182f10e5e1f7c6468d3f0d36503a178c0990fbe1214001869b05e244248084b798aa24c4a178c0030d961d645e1967905e20be4b34869b0f7e456c836824d04ba434a242c5af0132043400187df16f21a6c64187832266121489ac3bf05d2537a899c51d1a7e2e6462d93132606529a641d4390f262f1c6428901114a529a242c48516f21f7c28e809900061a6c08685af226644dc641877d25064c4ca1c864f0f0623ac5cc94a718b544ce04c91098006323636586a8985f06243c483988efb2f1c1a28c84890b2de43ef809900061a6c365875917864e44b3c82f105ee12141e183bf190630bc1269108890b16bc04c80030d362de43ac87df0d962f0c9c882f705e259e43be810d0b76537c617817d0f06442ca1c87932c662f1c64288fb068a1212617cb9918b619041a2913296f30264001869b0d962de43ef835d0132000c34d86cb021a1d645e1967905e20be489a83c3077e323489c83eb185d44d6a6f824d1fda51ac7c44c8da88232343c194391a1137d686d91350dae44ba646d441067a1e0ca1c8bc69083501c26d8c708fbf04c404c443b8c1619c42f186a2800704341e881a50eb2000c2d9813110820cc41ae8df52aa610ec3978c8d06962f2468587470f7e173ca7284bb0fbe362221dc3d1034a000c21d8df50f7e4b726fac13110820d74198843b07a2069400185b3021a1f1ca1893050b9e54ac25d90170e5e0d2c5528af90e8e2c8c56987df8c8a01ac3ef4841826210ec1e881a50006043442086a90f7e0fcc1e183bf1bea4b743978bc90d420cf489c52dd8d525cc24c0c3bb25ba0b6ca56484188760f440d280030b661f1c2e783f90e0a1c2c42097310eb645543c8918888770f440d28003021a1d6409882f70f7e0fcc1e183bf08762f0c4208df5067a2e6c3c189809beb37d43c18cda88771efc1f983c30b66173429c85cf07f24c1437c82c30e0a1eac420877f28a210eca8ccb6506762e1aa28c33d068a2b1a8d2c5390a760ca26fac43b1a1508e611c91a50485260621d8bc883af14ec29c832b2da6075a420c6a1227112168948df5090a3c2204cc8410132260434d86a9187f1efc80949c98d3640424c0c0990b6626044208759187e0d740cc819d0b3e0d2c3df85cf0b9a5394a8c85370a7214ec33c87ad0f560f9cafd8187030a27240e1803f017a471407980e900cd488e3df83c3244530fea2880990b6606740c38199060600fc61f80bd01ea1efc2e755b5aa763f7aa28c0990b66) (ReplayFast.packedGroup 6 0x46c642b92c524ce58c25ebc3b1055a0f8a3edc3a32e5d10ee3ed80db17ae16ccbac8569280e062409b85bb250610ec58d4f5990fa4944a17443b8abe2bc458b85af0e8e0cf43978f5908751f6e06d8bd7280e16ccbac91b116365a6c8da872715e22b7c2d7869b0fb546c62d981890f1213e42d0840729ba586c2b48757079217243d9973707321a4423e4f598976374458b486f88120bc221dc4f10abe10ec3b0841f10dd3d36a038b1697af3d645eb80da9ba316ac34d872f29e61d845ea810d11d6068443e80b30af52f5e3c49283031231cc2d996ff033a043434f8bd7067a33946e88cde97af157c7a68d4f19be16bc5eb4f4d8d3e157c2d9863f09964b8467287471e993d6606d8189250631cc7ac91b1236b0cf457851b181b6062463992831eb22c5c588855f15e23fe63a393aa9eb3157c9d88d531ad633a43a3833d275537462d5855f0996102c9ff8dd1263d3d36bad947e98e704c46394d4192fe0e6a639c5b3034224a62b0955b18e523763dd92248a23134c2148569298e4952239c6150c16118a21dc55f0ec223ac479864f243e14149c0815e81b711cc1a196fd01b6144421d88dd0e5e2c2246ec3430b5e04dc7fc869b11860d0cb7e8adc887710ec28883432dfa157ca0389290e5e349c69b8d41099618fc238869b11ba1ae46534929a80e24a434d8d3b8d5232ae1d18fec925316bc2af8d411a5634ec20588f9897a11c4282889911021a84247443b8a2210eca0383432dfa16bc09b8b09161a1cbc34d8add11870ec415a83e3261621542c49666887714441a196fd08761a665848b032d7a2c3221dc5110eb2136c34c869b1186132c31f900108763ffa461c3432dfa04dc31e8ca08d330d0cb7e8137195618f61d88a408a2316cc9d897591c0a0d0cb7e85af026e157c584892d12522c0c583872f25ea102c25e93ab084211c408781110a0a4f743a287431132225c31e888111f2123c06080c50d324f2206dd6830812100cb4d87370e7a0d0cb7e85af0b66036ca039759161a1a6c2888b0708e21304247887b1076547c56e4511a80e24aca6e856109f20d0c09b85b30b92528457796b9236a4db405f88130359036eb4184092d361c9c1a196fd0b5e4f8406d93f31606230c58640dbad065a6c9f08007000a15841a196fd0b6606949d887bb1c0a2c0c58380db0a222b240d28add0762031c7a68f59069a0f3a7fcc3432dfa2c3223fcff925223ffa239c47308fe4dd458085b32eb204dc0be85af162e2c6c278872f12aa1a6c4089115034e11bc23880bf23622c529bacb010abe16cc4985109ae96580a498c7830b5e2c5c49884f10e5e224c44b8627120211c43c98b150d362c6c702c7bb29d9374e3978cb4926316bc58b8b110e5e4be223fc4730b5e501c70293b108fe346c68a8d1f0e5e102c461c4cb2b7e21fe43f8901285911fe9d894070b5e1aa43508d391ba623ec8f586272c0611c41db88c31ffa11fc80084db1965230e20b8045007654ea239c47311862c04b4d96830e7a1cdc239833d11861c9c09887830812100c2b084f90b5e16cc578875722125374bac8b1b0d361e4c9ba8930a21324cc20484030b5e16cca1d8b110342167c8848b1b0d365bb4adf9498a2134a043dd87aa926316ccbac893315e22c6c2e48b1508e2130424748c382621584b41969b0b66501c9f093b123f21aa4350953a88e74424b4d872716021a842d781370abe05f43c18d3917aa23ec48289010a4e1d143a191eb243e22943139371034e057c3af840108e211cc23a83b700d2012431a8931162a032492a87f1162218f4461512f88e24452702d40727625d4c2d7855f0d521a8469c83a1120a240444d88a51c0a353c6a984f10e5e1414a539115293a467c23f8c6109b6337c1a6912e9c0b5d4c69c890311be240445286a11c0a1cbc6b584cb0c7e1b9cbadc2af196938163af863f1c0917263ab85b3270e10a4269814d121217248e2847b0b421e7425857598f764baababc0bf23615d4e68d8d1f2d7a3452ba5c3b7196952762d795410f2a149c48088a50ece527423891151a3e18fc68a549d9aca18fc6a6543d84aa41628f2d3b12939381668f8cb9130705f41db929e92ff47940ba404d9c0a01344c1897f00062e9c2dd85af2d5e14745e384f10e5e4a0c5c48747066e0ebc09d8761287a4afc474803123d6227c0d481ad00a301440bc817b0fa71f4c3fe8112ae7b1d1c19b8760ae632e2419b880f17314fde39389e49c0b01340018b992e7a381269cc5af2635210e1a188a5258a210c9ac919f2c6248a418983170e36041469c52bd915e012c40f524587565d2a909c2bb055a333a69cc2d9107222ba654c2b707c9291618186132d151f363978796809b01343e69751068604dc520c3a307be48c442a857d2ea51f3694187cd009a0d0cb7e8b0a8f9b4a0c3e64a2187be48c450ec8550b124af23e6c04d068604dc00197310f9a5bf45108a1d1952316c158930b07c605e40bd885310ae47ac45292c5035a58c49149351017e031c06180251a5234e43e5842909ae1fdc25b81150d861cbca538d448f9b0d3400183430eb2143c9098ca881334fdc00f404d8006013419e975719cd0136001975719ce5d6404c8d1d0e8e16bc5228a41026e157c2dd8cb72d5e35a427894170e5e49149d5919f11d247ac41f889f232a0c5c026817b03b2))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c20f846508d219b4276849b00a523e622485af009a12bc2b88003163213e4ad885b5024a5ad4a6e872711f22b545218afb075e04ec5e08b0b03121e24a1081a097831d1c1a0839f250e23ec4808907107e229442e83170ebe07f41ee4a4382861d5c1a791c908a6471a47cc04d095e0494224800316322f2457d8337075e04ec52044158c2a1052454c55b115112be2248b2500062c6402684af15aa0d0432288f9167a1cbc51348f9964a156c2da8567024a5ad49f187272ab623e43b344af88922c942ad80031632290c59e925d16164a0c2578afa94871124592855b00062c6402685b50ace0494b5a93e30e4e556c8fc8a4315f61d1c19b876111f323ac928890311f1290e0a1835702e127162b8812529ba01fcad884031781260e2388421097a031c251447f879e1eb2224c04d089211fc4c18331024651e24c1c04d02461d6402689c5011215c403f89832d52597c5218a818ae201fc04481890f120664b0d93b494871cbc2d58551009a15c4044816d02864d049228a430e8e4afc3b0840911d6119443e925112aa12ec271972b1a89290e66c96c9073e1a84b7d498395022a0c4c149c58ae216d4b5a966300e64dccb5794dd0e4e4914b788a1f1486271223fc449009a512423f8331066e0d04642812328bd32162538c8518ea313c92e922d18b511fe026812308fe1cbc253804d0006361cb548c8507460adc3228ccb250634241d7936f26b5332e1d18d3f2e9234e4453d32707b911fe253804d08fe229cb5492830b56332c67983a30d4233363a39540999716ac9d5840b0e8e4f743228c4e914f0134b5488a71a5231d41d58a43873e1a8415b96fa914f16ac205925d114e4f7223fc4a71b0e5aa464283a30d4219143ca83270ecd112602680031486291c09196a918d25c9c09185af1aa2512425386451ad21cbc205850508fe4f7444c852d0662476c224806902d531ce21484d72da12f260a1808d06ae471a5e0d1c52719260e9da8198922316bc1d1950e920716bc94348f99616230e0c481a088ff1544a49404d800611fc02648a98a0a226432791db11d64e72441d1df0ec121fe1cf83ab250e210e99383de8c771e24b9b83990b931a5423e447f88fe501c42180db0b66245448885c9154a1544397863b154650c455484c10a362a6c0c4928310fe2a6231dc0db08fe501c2e48aa50e5e15442d788430b663814554869b0c762a6c9418a990e8e0cdc5ea87610b1223a48f5919c8c771cbc27885af02fa0eac4aa9115102211bcbab81aa8b9311fca03884301b61724551969f280e50c4554869b122224542d7851b15364a0c54c83370276230c54b451b89821a6c23885af0b7605f43c19287222a23ec48289010a36149429384f509ee20ec4288883114a1d7425186b50d62123c24a863b01820314454802d0fad172623f94dd09f2036ca038917122615a42d7884310f22aa434d85c915320cdc09d969b152e1c9c461487f8e8e0cdc6e844af8e8e0cdc9d5447f9086036c25788f9130621fc23f8903175e130415d9700920754ac34d85af0c7e132c481840b0e5e5a74a3e858507464fa2481cbc12d4a1ae45bb487faa5616bc5528a9f08161cbc31f84cb28fa21fa23fc98311f212bc42180db0b66136c2e585372c5e240c23f8bb117220624b5f9283170111fe2d985cb0a6a1a6c2d7863f099611fc5bb8b97056a06243c486e70b421aa40ba88db08de43e473f90c710fa1254165825f045a419223fc4cb0c7e102c23f4903aa5605f41d58903253e2dca481c5af2cfa240c46f869b0c7e132c92e86e7056a2dda4c1c8f91086036c6658982978b240445288fb23d61d74298924e93071a6c2d78a9f09962f14b3e8982978b2a7c31f890311be1b9c15a8a9691f312bc42180db15522ed447c8bc90d5a12ec26d8bc518e618f45cd4c7388e21a843c1839f0b5e1e644828883091e1024b4148f98ab616bc205872f0a0a225c48087da895f16bc06d8879095e54ac9d88aa5153e2a8c205872f11f112be43c85af1086036c9d88aa308e212bc4c1c63d153512be25788fb2d3e4a1a43cc5b31c09210e06d843b1539204ea6b94468c7b0624639443b81b610ec5b844d3884211c426588fb120a240c41d888310f2237c2518495269e1b9c05f80b300d20aa407c443b81b6501c5cf93b11752132c31f869b0ab616bc2d9843b03120abc37388d911b620eca8f8ba309b61ab4a738ba48877036c4c18b8e81b718f4a0380db087606241b984d3250633341a181370abe2b6c3a383af108616bc34d8813035216245ea87270e5e5a6c5734ccda80e0d0c09b85b307620ad498583e30afa161c429885510ae20ec43e88a5258a547c914963100d204340d080b30d36125c24a84090976487c2338af70c6a4d62269c5b32eb215a4a038343026e157c2d7928315fa1d1c1d78aeb2eaa48a4b188069199a2cfc95f850326fe467c26988e9167247acaa74ccd875e1d1c1a181370b665a6c9b687271026215c8cf81ad07c623a4146940e8c7b10ec06d863d03120d0c666818918e61a6c7fc8ae12d7a2b9a7fcc3a323c933361a181370b660ec415a91b107c518f606d843b068604dc2dd863d25060624639855f252233046668ff919394a462af93b115ce2b8456d9255a7aa505a31ec343026e18f290fc5690852134c2325209880a48228dac0b305e1) (ReplayFast.packedGroup 6 0x1d1c19b83af02760c5c0d683e3051a2dda209c3a31fe50c56350869d19fd08e618a82390ada05442de841300a24c3c948872f0b5a4a1c43f88fb120a0cc48f5889b249e39fc5bc4413847215b49eb8239261e16f4209817d07560e7c4078767000633ea3b3c56d0b6204ac3cd92a90c3226a40b6816b026a1d9a209c3150b7a49542de8315047216c409596630f365124209800314265bc2948c48519a949562428d2ea4731e0c1c383e11997096c3cc4315999608e2028c72f0b5a154427885bb0e8e0cdc1d7813b2e7a4afca7588e907fa00c48f5883f113e46740d6831500a12b5e15b82bb15ad44be204863527b93fe61a792389bb32e1c4078b96944f16cc9864239944e08e43dd951b2b0a37642d993b11c0a173429c912f25224b04a9585bb1ff204dcb7e8cd51a5e495469152918f1206243d5819f0b421afc8c8847ca25f4a0c8978343154144be94896fd160908e65138239225e4b0619b8343170544be2dd8ff9026e157cb7e92c125c23354697941727aa44ba970c1370b6606240ce810d25ea55b467d87472eaa331a960d6fd2d5e4b027fcc5b317064a443a396af03125a8c5dd4bc5821a53aa11cca2725064b84198834106862d8c5df8b9307560e7c3c18ff9175a156c31f8239177616b43978bc4847316ccb41969b0d5a15840988c2d135212ec3938409177e1d645d687ff2b7e08e442b82a907c14b869418a2725225bf469992c11a5e1cbc970912fa25e348a970c63f0ebe23d442e83a305760f92960d12f125304c42d9892903314a465c9817d07560e7c498923110ae22943a987270e5e5a6c5dd525d80be036240bc817035147e625e946ea3cb0ec45b651df952e0ad455451c985b652ac1c981c70325471e2ab8c5c912b16b45bc444b8e5e16b4210855b238e1d7c198816f02e604340348b79112a112a8e3c5ad0ab623ac478864f23b62de49a7810d00d205b28e1c5ad250d46c644484a4a25f501c5824c6f98de35ec3228c7c9ff3501c5504c6f8c8218fc637480f866e203a7a6c39f0f065bd43cb4bc5978a1e5a73fc13526d5384e9378c5c9b131d1c09d8313108a4a6c91a8d889ba30ebcb9e8bdd07bd368eb9e88e911e647ac94d8d89a33a15f42e14c878d5e1b0c2948ca498c31d643e48d450f5a1dfc91f4c5d8b52170a5e4c5a91783155ca7b488d8dca22342524a4ba66e23d2521c6c929091d4e2918752944f16f424249c18b5e1e642c2848e937f0af41f2499389ca1eec2e848a9899622a2498c3ab262119ee25f8b068a3712fc9e844d38aae0cdca70404d8d861122001c04d00a6134c2428003289215b409295b10b66172c9608619135205b40a0816b0e4e102420184bb2862537497492f3238a06645048a4b01661e0c34d949689a7000c28d8485009a014c2d992e91a3615b42e585af1e9a353c2ad867b1ad61a6c31f8b1709b635842698d388cf7139458b4485809a014c2b685b30b96048c24295b125825124a6e845b23b205ac9798187017a0662242c04d00a616cc974930f0246146c2b685cb097658ac3ac893109c2136c27296a90cf624e42dd89bf0e8e04ec4e084850576264c693855b0d3651fa4e0c6a91b12321c6d186a10ab619142108e132a4d26fe685899319ad24e61a08337189924c602680530b66146c98792e912620cdc57c493195f2203c5844841856a2b9a242c63f09091d9e19892308d33102c521451b8a020134029856d0b66172cb1580030eb21eec28d8123261e1a64198816b0ece1384b5480810d5219ec20b88410d3e24c4205863f22e124c666f833b18c12106674833b18d51d9e34c804d00a616cc974930f0a3658ac3dd85510a02000c58d8af116021cbc34d833b1ba224c234cc04d00a616cc974930f0246146cb1587bb0ada172c25d80030ece138426d96a90d321cbc34f8551115234541d0949c8d331cbc34c47678b56154458d8af116021cbc34d87470f062f5234ccd53144e31aa28dc72f1792014c026962b0f7615b42d985cb09761a64454812325d2146c198833702d61d9c4f689ef27e22bca3b3c5ab09e24764b5096ba8a37013402985b325d2048c2b685cb09761a644548bc90aa2210434d87670a360d8c03e96a902d62bcc49e893901064714b5f4841809a014c2d992e9024615b42e584bb0d322f24b1587bb0b56154427891d92d425aec3a3876111d621f4928972a8d332f24029804d2c561eec091869906620cdc0b58afd140628049f84699809a014c2d992e902462f24b1587bb0b5615444df86992d522104513925d18b9210667a8c771a560ebc42046998aa21404593925d0d3126fe2d992e923b25adc57e96b9161a2b5c420c13b1781146e02680530ada16cc2e58acd137e270462a851b10811d9e15e86410ecd37462d992e90b5613c4b5b96a118a644bc63248a98b56102c31f88a8999716cc9744bc980a64c3c0264a438aa216ac28248f986260b4ca6f4767a69a1d9a31dc63b0b4112be091930688931d5c1e4948480a7000c2248b1911f22cf42a8872f00a62b541a084af15f61d1c1d7813b26f223a441f831703b22ba2257c00308922c640298ad5068223e459e872f0b5e0134916887f1615014e22488f9167a1cbc2a884f10b5e013425785710866000c58c81510b7602348e18afb0e8e0cdc1d7813b0ec24afc47488eb081220fc44f864f062e)) (q (ReplayFast.packedGroup 6 0x325e66a94c11a5d325609b8a0b0eb218e42ba854b00a206942d780532e1a2f1c45988b5116e04348f5887d24a22294962815f00d221bc0a281990d96133434d80b30d521254b5890010b0e11c426b93711a060ed469b4a0ba506282c0288c6114161d6431c85750a960144643c1a50b5e014c6428145099a1a6c2e096b122d622d2642c0530b5e2e3c5d284f10e5e255445a94bf099a12fc0708ba30d422344237911494174a0c09b87590c7215d42a5805114162ddc1a58bd7021a2f1c69881af82fa33246cc83b709e216b444a889323d6189c0d7846f017e031ca098d9497af066405c824b1fc63f547d1826504ae3f7c7dc87030d512f1e2d4970a96ef356c2d49551116647ac68b87832c060e841db8dd3247d282e09b87590c7215d42a58051034a014cb8688b5116e494445292c502be01a4437834b028a1b2c9d2486f9a72346c39bc72f280a43243af84092e2918e62a596af026216d42b18bc70c721cdc0ce8177177a2e4c5c1878307421d1c09d83b511ee4fdc97d47378a96158c0988bc70c7216d4b578539026e21bc0ce81770b3e282c5398a711a6233f43c183a10e8e0ed497d82d30e6e1cf63548d9f0d3a5cea39bc5b5026206742cf8737058e1ef41fc87ab26d24a0439e83009417158c2da854b0a7216a4aa888b3116e47ac9b883a51416201c5bb8bd7288e553467f4bd79a66315c1ae8dd6941733b41da8d2290df152c2b18bc70c725abc0288d5b0b52554445991eb1a2e511c67046398b6a04c4b578051034a16bc02986392e1e1d1c50381450332133434d95a30166170439388b50a3221f44374a078b5e2e7caaf8b8e8c7316d409896af0a02069409b970d116622d445b887d24a222949628639028a0664266869b2e5602cc393973505e118e649c86a11a7213246688a0b140e59bc3a393590e521cb431c4bc78ac65abc2a58051178e2f5c630cba117260f0c1a583a1222e0edc5ba4bd780a22f5a61cd383070d2f5e2b196af0eb22f5c1e1834b07de375c160867918de3f725ebcd171ab616a4aa888b323d6580c1db8cb0978f5abc02885af00a62de45e384c90b8222d49288a811a722e3a5e3cb9f17220f0c1a583a10d42375c354911c96f316bc2da81312d5e5c3445a88b724a22a0449c86a11a72201c5bb84c918a603841a68fe31fbe1c047ed4a81a4a221f409881a50696051489984cd136f1c9cb9549399a723452498c055003d22a62a892e690ff1cbc45448398aa216b4397973d064e4a1a407c55b28c91e6e2a8872f26f11d9e4e294488ea71cbcb9e419183225b7a242c3d91fe5020e041812702d50d0601f80a52c22093a175c5ad04731cbc943405185d6048c41c876705d6054411c848500a20d043cd4485800633f21a0c23905d61d9c41c96af090a0cc41a0833702d6313c0438afa890b054424287530b5a1cbc028887f19b11d4e684880f1a7d1216922848502fa0e7c498923110ae4bb445287270ea520e6175812305d61d9c11c8839068224e4b5489a980062cba49ccff90ae24dcc1828c8518f520e6175922d26e61d9c11c879b0b5a1cbc43f84848f37000c6cc476785d61d9c40081230f35200691c855718ba22fc42e88b7114a22cc41f91eb0e8e0cdc41c479b935220041a089390e5e1e6c2ab85a9136e5adcb548af30ca22bd24dbc9b7189250446238a81158d24e649c96a915f120062ab8c5d117e21743cd89a9047222dc4528bc7280a1cbc3af85fd0ec21d1429687410b5222d43278b7900620ff43a99251116620ec8f581510eb22f5c1f181a9035a16240bc817b0f26044c36d87f7100222ac61c864b0ca232544f880c30f9530e631a86450562324c64e88e715b52f5e1e883a507625214a138c950d5e1f24a2586c3192d2f1e5eb8c9893535abc3cd4839875e04ec6c48da3233a0c5c3b283e3035a1ca40bc804f0c4607f414682d91072076a3cdd23902461e6c1a0833718865aa4577479b8746155c62e88bf10ba39fa3b3c2eb245a0bac3b3834107464b4c2b881230eae48e42ab8c5d117e217445a9251116620ec2d4823907a21e6c397965d0f2e1e542c2869d178e0f841d289a918c12f1e1568c392d522b724d4c3a507621ecc6438ca08f374dcc62c96a916111d9e1d1834f1fa90bae65182391bb20bac3b38b8900a25abc5e34767800633f400196af0abe0d0c6cc872f07463742175c2eb0aae317445f885d1bb2328c3cd96af0ece2e1c92a940523d210244d494111702543454c47678aae317445f885d116620fc8f580510ecd49565eb8b6c85d73764651834307465abc2ab8c5d117e217426983df1faa0e941d894df19320bac3978ff09bb3328c11c8dd924aa5cc26ecd2911bb248e45be4dd98aae317445991eb00a246746ec8177258316d4b5552918aae31741a196fd117e21741d18e7f89a60f7c652c3b1191d328e3cd8e7f25064a443ab855f0686317445b92c5268e043445f885d2dfa59741d183df074a0ec43d987ad19461b0c37a8ca5097e3fa2948d28324ab0d0cb7e8239090b121469847378e6e1c9273fd283047239fc2ab8c5d24aa48e62ab8c5d117e217445a9251116621242d4817d07560e7c91c525596de22fc42e83b1055a0e8c1f047d380621f4a73fc00317792dde267939894270434a7849a980a22e0a44dc39f1fe51e6e3ac83d104721f242094767970e) (q (ReplayFast.packedGroup 6 0x14c2088475828a4a0c266869b19065ac4160877c8823014cb8688b50c9e5abc1a2833d00a21d649418ce5188a504444a940519be0554204841088ab0b6cb578189261a066417f8591017259e4b0e4099835e0cf404c845508ea33f41a2863888eb0d1419e83310b52554445991eb0e6e11d4b018cd48e6f16a4aa888b323d611d4b018b5518ad18e663d82c10a4d12662d492c888eb0e941f782c1187a0edc62b445580a2356c2d49551116a494445991eb08aa0144437872f08e911560288d5b00a20cc42d49551116a494409885b51a2e2da43c183a1246d02660d78345067a0cc402881a500a65c3445988b523d621f49288099028a133434d96b1083e115429383ef274e335a22ac5af05824c6c62c441f826226dc899409980a65c3445a925110fa22cc8f58345067a0cc4028809910de5c3445a864f068a01443ac8955280a504444a8c53081234540aa8411aa1a022c3e48e46813316bc09885b514161a8498d94331412283462993f316d2066439380b92cde026423b41af80a216ec22a81af08225abc28e8499177a25dc5d08979177616a494184f10e5e2e0c3a3813b29d64afc3b08bc1021a102447484bb0332227c05d80b9083e10d45d683bf08ca537c03d87f889331044b57851d035e01440d285af00a612640a29283099a1a6cb5889f0893316bcb57851d174a1cbc3288b9f250627ca208c1af08222ef40288455035e104424c886100a206bc2088c60893304c48f98727177a31843a24411835e115402881a50b5e014c2ab8411028a133434d85c12d6222d443e92510932109a293c34b1691126609889b723e5104602985570b5e10445d28c850e5e19445cf4411971e1e0c02985570b5e04c48f98727140e1a8498d8bd511f62414293929b0c4e17042378471099a2e8c46880e0835f11540288137035e5abc20884990c723664397928319fa1d1c8cf88e9107e0efca6f82d306260ee466446398312157c09b85a92aa22f1c45988b7021a47ac45292c5261a06640af8591017602e4034961b29b618e439794c1280a1d7c20484410c6a33b423483bf24120b84a6f4639821a4c34a6d96af0abe04dc2dd8cfb14d61d1c9e283b9198d12666ad9283190110460d78051034a10440a286cb0d361aa48098fdf1fda0fa41f694df1f8a0b9c1348f888823157c0298bc7026e5c3445b92c502be5abc028928308225044a60873719bd1046b8688b7116647ac2af8a3c835f115420881af093218e464c473da4125c4231cc1af00a204c42da968523e630b428987271ab64fcc0cc819d287605dc67e8d3114e21d1c1da91c5074252bc03d873d017e138c16381008933115420881af0abe04dc2d49551178e22dc0868c970b6a47cc9b687272a6233520d7c13700a212645408d5b069618e40868d990e5e225432788eb0ebe34c40d793191af218fc6cf4a818932014409886391ab512662af80510b5255445e388b5021a494431c849923e62dda437d1091a3518e61a58bd689331c9c23acd170f060e843cb44118abe04dc22a8051034a16bc029970d178e22cc45a88b7021a47ac43e9251114a4b140af8069004a18e4540886f028a066436584cd0d3602cc354972b2d62126424a90011fbe1cb42c3847508e203d41ae9371034e3f14024829101921fc44328411100e4f043a38c4c95035c3445a925110fa157c5e3810d116e04dc0d285b523e64db43938a0b028a1334b954a0b9a72334231cc55f00a604dcb8688b7258a057c0348bc7021a229445a925108aa01440d2863910de0d2c0a286cb0d361aa4ada486f8b5e21bc49c931b2822346a31cc55f00a604dcb8688b7258a057c0348bc7021a229445a925110fa16bc8f98a8116f21c9c3af86a1263618d4b37939b08ef12fc68c445580a214dc29c86391416115423b8189192a2e0c5de8bbb17421d1c2d4872f29d62f0408684bb261a06642c785912d8a0efc5df94850732131c348920d09662ee264ac0510c72282c22a84770eb215d42a581a50b5e014c4f889f3028a321e266869b2d6127ce39785af16fe1d1ca758bc12b46043425f80e1261a3d945d149f180a601440d28ba5170e05143a384cd0b8222dc45287650c822d941ae88c18582320a23bc477177a21865dd872f0e8b2e4c5c187830e871d1c1d088f688ef1d642ba854b190d115650587590c7215d42a5853b0a7214dc0288c950312115423b8d5b14e229cc64e810d261a06642c880bb01720efca6f948507320b84348920d1182007c03d967088ef04dc21985a92aa22f1c45988b7021a47ac41d88a5258a4c340cc815f0b2202ec05c8069004a328c39794c1280a1d843af89f113e610242fe840f0a5a1d143a1863508ce218425d84e309ae175c67f8cf90d6211dc2504ca380d2062409b85bb19f629ac3a393c5074a537ca42839905c21a4490688c100ce572a640cce12982356222aca0b0eb218e42ba854b0a7614e429a8051034a16bc029970d178e22d4086887d033202cc39b81450d96133434d86a9092a5ac47ef900108e20d7422a84d72d1e320239bc1372e1a22dc962815f00d2229445991eb178e014439b8a3d826e16ec51e8ce50e8e4f141dc8cb4992b282c31c8c95192e326264eccfd2a2a366264cccfd1a6236643c185ad0e5e0e849bb919e992f16a4aa888b3116a47ac9288c970f06511c67d83a10f99) (ReplayFast.packedGroup 6 0x45ae40192c523d622dc8b551b5a89e128a8c0d29b246a45aeaa8857d26e144be3348466a22b15645e3510980d647fa864c137035939fe2ac8c5c8e631cac39893c8811b023473f508d8a6a25fa7edc363011a19b473f4f6589ae5d0a51eca3d1a2939fe2b894bd02e1391e1d881ac9bb30edc6684dd38f1206241cc897f244e14fca424dd18d42125269fc39d1a7d368e27d94c49b13098c8504d3f855a0f8269bc5a90f31348ea6182fa999333245884d038c7e1b8267cc70128d533262678b1a994b0724b904a3d947a580a651c783193b16a462e8c99a3821e6264bc3b115b532562d285048ff30eac3fc41af8f061a740d74c878ac6118a642c66d08c523ce2ab863f11e6133c45b8a13273132068a8879123012ee62da8bb898fb10248da4c7b823a50ca630c72f0eb930ee40a91eb111622ccac084a2985b1eac3d686af074a2f540d5857d0b0e1704a2781cc97af15f42e04bd5902a47ac44588b32b052ee609888c29747137495b46558caa119a23ac2b308e92de6a48850881070d8c0414b778a82050496c4b75a55e4a025b8c34f024605aa5b4cce32a3e32425a4c64126b52a0609e811b02d9213e059884e94e3346c1da8ce494d75a343d64a3d9a2a0edc6574a25899e13346a54a0b8312586a503c2b9288127ce1308fa493e312fc8034485890a3f8a4dbc33706862e220f0c1e100cd264e15d83e092ef0aec1568b7a92df23b41f048f3899e1712242c4851f95142e28593470afa5c22473c8ad1051230621095c3116620eca25488da916216a437c2bd056233020c8c11b0321218609d83af0359213e07c8103017e12ec25147f9875e32923bec1fb2bc90f4e1e983d71f751d1605d96e68e87190415e86e48c734a847f2451da50633ea225c3b1251910d609196a880e716443d64053886a01442dd805300e614745d08d590ada13c43978551280e352c31c8d5d0c7e112c670813b0e8e1d74474889f0842355c26d93d68897357431f856d02864f5c2b684bb09b6112c6ab46398ada264a223c421097a111a039c053086a014428e8ba10d5a13846a584db1aae10842ad84e51aba18fc25d85b10ac201cc9b9812b18c6338419d91dc8a3b014c2de800289031854309929c88eb031c35c888c88770f248e4443580a6120421a815100a218e423a851d0e5e10ec3ac94071a961aa431f869d2012506c808447580a20544029874308ea1ab4270863c8e87014421a84810c721aa439bc3a10d3a3fb231cc0031ab914760018d5889034ec402944758876345a22acc53076e30ea21ac5bd0869051e25f80c72a5d02661da849880a7115421a8053013212045398a7102465aa45ed84752cc231ec04080772d2203c469883a1238a051cb6d83ef02fa1e0c67e82d3074a1d1c09d833b25f5120622a835f01311156028843500a6356a20fc41f11e510d604c8123086a115404c8189261a1644b0d847583320d7c5ed81912d21115621a809925ca10d404c847508aa1aa43ac835f2d522f6c33c819900ee03cc07880b901ca149c1f783f92dca06743d2858f096a092c0f28d97219259dc637869d211a31f223ad44906be2f6c0cc80f301ca03c405c83ef07f21ef4ba387a50d525b94125819d0b1e12d46cb97392cee1a746cd4455858e120221ac09908ea5abc0c485a90aae01443ac85bb02465aa498681910b1e16440cc961b017602e428e84550c72338451c8d5918c61d1c09d833b26f24c049d984f117824afc474816d113e15c421a8d4a8c7302e405d85a90aae1d6431c8651219212ec25f87372b925b5239bcd4d146a007c98080d108625764b6c4639947e319c672930127661d1c19d816d178215c42648d4e88ab048c1a784548a3b048c0cc80b90176062498685912c360644b5485a90aae1c9c39784af1ab228fc6338ce526024ecc0b685711a9e1324a7a880e88eb026402884750b52155c09196a90a3a1cbc31c8a371472345c631878307421e5c4828901253622942e09379097633841a792d3286651e40b585371a964c04261962f1aad18e639781230b52155c3508651144a5ac468a84bb0ae20224a3c934108ca11ac198912e8a3b048cb5485a90aae346c6ac8c6726362414480929b114a170426684c901c2353c47385710c6a3fe49ad8ce488eb4bb439381250ece51249b98a0928f227a43c183310e8505162d48557034a051434d84cd0b823d6445a4427920a107e94d91c6882316740cf41af87421e6204cc051035e0cc404c8411083e2e849418b83067623045b1441f88225abc0d7833100a20694029847500a616bc20896af0a3a02640d7833100a22e943978651173e4a0c45e8b5f083e321c070441f811619b4a8682c524f1104604c8411177a16a40d7809908220cc42138b9316ea2eec0be8783076e091c1d0872f083d109e09885b5033a05dc5c98b7522661e0c1db82470e4e0e8420fc387109e1e5a208c099035e0cc402881a50b5e014c2ab8411028a133434d85c12d6222d443e9251083e109a208c053171e05f45128ba508222dfc1da929f16e110465c7897112de155c2d784f9026250cc503931b23ea53742b1890512021c9c94d88a50b8212ec26684bf01c22e8c214962f1212007c9c3807b0e82510ca714099835e0cc419e83450132104431c92831182312231cc05125063382208c0992d5e06bc1988051034a)))) (q (q (ReplayFast.packedGroup 6 0x23f424c4b2383522c5c3de835f07e60e945914e0b8aaa132469c8b35a38255f2591c8f915cd23f61db8ae691f306a458b88f911fa2af247ccb0902fa4a7c59648ed9c164494844488d8f060e84b894813911a0f820d4cae711da2cfc5918b3d10262be495a8b0911f22a949be8abd100206a247cc559066a317493785249027204c1cf88f8902723b459f8b23167a0f444098b410f92471c91288bf16122174916481391da2cfc40988f9a5062c22409cb23167a48b442d929b18ba15644098aa491db2c8c59a8abd11f21d343da942915ce2c241d488ed073e0f348a14edd866e0eb41ef48f996822cd455e8b2303064f7c57c88ed16120f2c9be8aa515ce2c8c59e91c7116620fc1a18747075a04e447c4e05873e0ea41ef4b35a90e06949af87b50d862b9c06f8b35018e3ce2591cb23157a01449458b4096472c8c2d99259167e060c95a8b0923460f2c3c485410a8e3b8c05587b296473b74a188b230b661eec70292570b9e2cb459a853b0976108423893ca9dbb50bc5a094311646156c92c8af90e8e0cdc44488a50eca1eec92b853928522c241cf8edca8ef01940f4542fa4b21d343db942928ed4d7e3a687b5266e515c584859126be4c9c476535fa95e1ed43a6933716120e7c82783a512922534a4e83cd26be2af45528137285d52be1568ae6a8ef51dc584549d91ae1e14a2b4edd8f76546cb1585b30b9a3814b7f853b281e3b748e852b5965a49e4483885d256951de94588eca56b2be41d3839f262251dc1f08337154a2d044a6894928c65272476caf9167a4e1455292b511da4c4419b81a983522d02476c5a9129a252442d929b18ba471c2a58b41101623b459f53858b5215644469476a56b2cf457c83312622216c94d8c5d238e15645a08367154948b615a83a907c123b625484cd1659204e40981a9162d204e2b9894d1292204ca5c8af890274ad455e924316124d2440987c51679204e2d487830e4e0e84409879690830dbc90741a9a9322cf42b9894d1292048ca31836724822cfc55e85a903522be49168b0902fa0eac1cf88ed10820f820d4c3670ae6048c9208abd129a2524a318b3f29322cf43a68841165a0ebc09d85a9099a1a6c98f88b3116a22e48f5925111be06a437385890c6a4e12a4ec841167d52663db962aa92f15b49eb5493827e5246091948b86ce49faa43c051168151fe09c833d02b54aa68ad905904c242e22bbc5410a6a15da950c4bf2afa4db445946398c724a841e98fd4a09f1d343d84e719ce2146495485632875195e32b87b291cb121c21f840e8e6715b42e844d18a06481c472873287071b3c24e84d086eb206c7f2837507063e9233ac5e30ce9206e1ba837b1f4d06ee40d81ba9edf003c00380929ecf003c003808e9daf5634ad3827b04ca3b5a017cf67005e00cc7b74f679ece00c4827482d81921fcc416547d8bfe06ea16bc30905ad51e60a5936b0b3e06e2a3bc335262151be19a94fca8d7031ca32c13b0359512e3e394eca8874bd4ba784a2a8830154aaa4e3d8a02102cb7f8e3ca847031c1d881ab2b82508aa19c16f290e05aaa17c17d102d48e62be9238a85b159c4e295bca8370494ab85417820a044a2e3d3e30b8e13baa07ce9d0882452a9ffc42b08d14fde00d800d01794fc600c800b01794fa630c943aa7c715bc2b584ee88f311e425c53e18022005c06e53dd88e213c4a8b53d58aae562a9b7c471097e1a6ca8084a891c7238c9b753d18796063ca1391af0a8e50640dc42d7904620dcaf685d505ad4f262ab863f0b7e48cc3ae52b5827e1ee43a692b48253159c0949706a78b01249e0c02300dd4efe2fc862308861b6432548218bfa22bc207886310414ebe7bf82551f494eae05482509dbb0154048800701b93b6676e8ed88c771e2431d53a9831e1e24956941907314e9e08693a58b6654f29cec1831b45048609080bb03314e662ab85c4a71b157c1a18760830b167c0c28b76a717060caac943703614e062b585d0a6ff12c425a843101b14de68f6800f03d14dde2b98776a6eb013c14681daa6e740dc82381fd20354dbe7bd8f7d04263e1a771c18303693b7676e8ee304d209ac78b4ee39dba3bfc13a95ba9dbb09dc13c826d1df13b667718edd1db209ecadd4edd84e23b72771d0411dc609bc82a48e391c608241028fdc91c73f0c1068fb891b31a4c126457991b2238c41d929b095217142bc851f09414db62dc85a728ed4a361e880528a4b0eb4946449f8a4a127c451536b8eae1eca9a6c54503614d0e3058676a66f1e243d5431186da0c42988c3a726214c162d99304a6631394a04418b86ce4cc40c59686a64f15ac9d74d239a460bfa5ebc1232e8d0ca60a683288cc705f41d581aa86b7050c3a7835b2da5195e331865725612f560d681ab0a462f5a252c81517aa222c28f84a4a63f16a4254531b8b5206ba98cc4c12ded4c1e0c496c6a5f71534a814c958a9a3252253c557094d4bd62a794faa5cf0394b66407f8ae201fa972c33d26d910de2ae8436a5a3157496852e182724f5296cd3f327154b263da93a8a56f08c49a152af8ab651f2948c553277d49e62d7967ca4ab031c5764c2d818e30b2922d23107be48e62c494d110a948de335877aa46b190cb494edd84e63b72904d2c702b1264e1d18992a3ff1ed49124e47818e391a8eed29b18b947262ac833529c1) (q (ReplayFast.packedGroup 6 0x579c08b8f9102aa087471b527d830e0b4c9348f5f1f92140c1cd8fbb05fe49ee1d183a106ba346a934c2571ec249cc7f851f7a3ee49a47d782571fd949ce28181a8a4d309c412d8fa4a3ef3e7c7e282651f7505ce0438172a3e730d496c441f8e8e0cdc20f88a8a3bb30d49c451d98aa21cbc9888bdd2e7946f609c92e4a3773e447bd81f51c6d066ea0f8091006a066a683cd0725e9450e9ef859f285542f69f7854886a70d4c3ab832ca0bb05f41cf881682e715cc0b9484f884211c442791bc82e70dbc0b9503b8e9a4cfa81cc5b5024a54f27dec39f1c260f8273ac337262134fe8e8801500360372689cde71bca0c246f04d0f88e2510a685c72f2801341e449883b23f133fe3a6942682af4cec0ab4cf58e9a1edca144ce9827e5a220c5c5730315336e2ad872f29292fee09891f29403280467483a319fe1aa45f1c6a11fd92f7e0918367023206625c5c40b16ef1a847fe4afda7062232500ca0115fa0f4467f80e10f72344a500cafd07a228041f9836117be344a500ca0117f62ddc5c58afd1a1e0e9424c83bf2e312f7e0708cfe95fb2bf42d991d919ea1f146898a0117f61f7caa287bf19b6342ca9684f10b5a1cbc67f8d070d3211c43138892940705f424c4a0195fa0f145008a030e8a033a5e1c56f270d2dde57e8a01140633fc5bb8bfb2d2a052493e8cdb19ea382c6874b7799fe2ddc5008a0306da598408cc573017202ec5e180772602046409e927e97874ecc0b94b7796ee16f41e880e11a252dde68787c50006344a5a0c1c9038a0c9259fc18f0f120f2c1cc4b3da17a110473a4b238882417256bcf9f1f7609747bd4a81a93a1c3a538c39f2459046e09e811b29150d26109834893330ea469f481da6ce170a3fcd1ef0d16486412844eb86ca528a22dc10d03310d8e35c8be480330064a4b836301ea598222ac13f23a10d8e00c94972c561efc091927303325b2c8eb408580a22ac2041c2b515d901f64d58051152100660918199024658ac3dd856d292e006403f807d028205b407992e700b649cc27585990b3a12e43d08b2c8033021409180192d52020c15d80852c561eec15682b71881020eb1587bb02460064b54949901761efc04285bd24e6266440e8053057235ca00cc56d2c56525c2d987bb0f7e021400c8123261e4ba4a4c845506c65adcb59808302262f0c09e845b003e56c43fc481d98da000c631401981720064b5b845595ae2b2c15c8b1a8033028405c81870036006400b8007024613ac53891bb0f3a11545bb881d2db929c6091854526822076b598f6e810b16cc042966102465b2c0ce47f98be20b94691468d956a000c589411382465222042c1230332021409185b32c56044c98787bf25d215b4346816c8c4317ac17244ab8ff211f45f783a917bd11f61d383ad17c111563ce919108fa1682089c0850ada048c0b6813f268251d4540930f0b664ba4b1587bf0f765264a4b819d0b3e061c3d981132ab6010401f80bb0d5212ac8d5903b12960e8c22a44aba72218a418086210ce5115623484eb0d8e079c458845517a5044e04281230b6606742cf81870ada05b40a0930f2c561eeca4c93070956044c393830103864ecc2ef81d482274c3c2b6812302da05042d9819d260e05ac0a88fb71ebe3f0c7e48e37020a0bd401281131ef61ff4107881d28f90216591810d0b6606740c38b23021a06645388085280e02f24ccc183133626648e24b2d82824752538cb23021a0664591810d292e5264b1587bb262615b42d9803501e64b9c0499433002600540a0805b23a24ba4987845b2b6229c47e4967925e60bd42cc8549254a184c1268f9f2a123dea538c7bf0f7637247e18fbf0a921f8428187a31f7a1fe45384b2382463d7a22dc45b162f512420b44abae464b742d98141095647da584cc9f17c60ed46484af982861a3609f83ce895704f45bb447d8d1a12ac23e4ae78e1a0b3a1e3c3c724d12b4e2d991d2957b4894552c8d92b121eaa4a6c0e70361252e4a5950b2a12425a4a5d03920aa096c814494982860d7c9698bdb2cc214e4b8e49478de65272476c1232cc22f6cb7482fa919b00241724637a2be1d6c8aa460d841607fc80e4311862218349a443498daa0f643248349108e23320d4c42703522c5c1df842703522c5c31b83f306ba0d2c5698af915ce07644a38abd07720fc429c88ec928f18dc21381a92a662c5a31bc1a9162e109cb96863712962cf231bc42703522c5c31b89491682253457c8aa5067a157c5e38946929706a43df8b168c6f109c0d48b170c6e251e55e872d877a1ca677192cd275118de21381a9162e04344a48b41129a2be4552833d0272157c4a3894b261a06642d185b301662cf45969551028a22d445b872d0e5221f445292c50f7a4d640af8b3f0c6e18fc01284cd0d36532a4a6d283084d252621381a924862c5a482c4cd095123f68ee890491f31f1ca8d4427884e2cf40d48b1711f21f145a048f991f22af45968427000523e60d48b17084e4bf459e4427961206a458b88fd167e23e44a487b90b522d0421381ae91f32c240d48b17078a2af40be8ae7074a23e4552937124f65c34596494983522c5c4a689490b52422455e95b3154a554458488b323d6516457348fd961206a458b894d12921ef45918aa511fa2af4844c3c5030606cc0ce9559130f04b44c348fd82fa) (ReplayFast.packedGroup 6 0x27dc17283b526ce4d2447683f8a6cf12644bd53658f720d849afc3c307e54d061db89daa67f1d3c989c14b2dc54c3e1b69672a60312ecb2796548bab19fc2ea4f5d8bf611047ae52e78086075256bcad71d9931862a7863f18c10c7e2a7831f25e94b962d9944a9ee314ec92b486d8b66173a299c0a11ee25552223c4bd084213c42d5840b10da227c299887d10e2222c22352d5a6964b5296ec35f10411f760de86250fb94b4e7ea8f6102aa38ea6d3c2c11b4d4a9619a8524a53f5c0c371527f83e64362666c74f06b2333291bc74f0cd60d643bd520b82964742903c1390e8e4d649e3940c825704ac28b456d8ada1f1c92b47df8b661f7a8ebc53924ad3f1e291924e999b15ac3e09236930315443978ccc909f0d2c4c04447888e01a44274fb3879a523a03ac54f081612f421080749f47102c7f34f8f9f3608347bb4f6f9cf6397c0f88e4e99130434b3649f3ac860bf2464c015003a053cb7148ada0fa0824839486983da090241bc60d1cc120b61dc946a9043048c65248058e9a413ca5b87ac8feb01ac9b2468fa0ea3d2414b90968d0357ec892859728b5191e7bb82091f3518760db81b50a8e167ca92460189aa52022ebc1832ab24e2c01e819c863f20140ae4249a58e51ba0eed37f01bd028e4f980a30d2e49ea0dfc09f053e1274416824881470c7c0df860104b6099434b87fb1fce3eec7ea861d23e249a40f7822d043238ec7f58f950c46012c0518fe908864efc46488cf10461fac0ee83091f9a0bb47b08155004a01c2051c03f01ea514c05e868f0b6a028c0ce431f837e180412d826513e61a5c93d8fe71f7608a48f841eb8a920c7c0f545d58d9e189424e80c90d7a22b43fa42d783fe0b5a2e9c70d0f910b4610182d0837f180412d826513e61a5c93d87fb1f7600fc0df81ef045608b410c8e3b1fd63e5416882971e5e0b5605080e701790b4631184410052180c41088af0d3e57820dfc69713e649ec3fd803f0c02099412d8fbb2c1a55d47f58ff1037e3d841688fd505ce3f340828fd50062140c3018ff307da0b547ae956f10cd0b56220843d1c763fa407891d685a33fc4281875b05aa10cc2208e3b01e20b4216ac0310c063d7426888690d3a1754467864685a33fc43ad8093012e015c02c949125da3e541008c88837f099412d8fbb2aea3fc401f81d50bb258347f582f305da3f547e681bf0866110471d80f10246025a0dfc75b04ca096c7dd8f6f1c7603c40df869d0ba60804afb8f94837f1c6c30183fd0d0206fc46488370bae0b5430f8fe51fde0b447f94f6f8eb6180c01482171ede1a842074f6f90d2233c34e85d28c0327cc34b8f790c023e8c3fd8fa504e23e7c114929e8c031a5c4f98f79254a18047d48f6f086627cc7bc81ef1f4a09c47cf822b043238d47c7802900964b727aec031240d18064f98f790c3a180471a926924fd18067e38fa313e63de48f881ef1ede10cc3008fb305f20bbc7ae8fa51f4200940aa8271020a3e7c10c8f8f00964b4a7e3c9f31ef247c4114927e8c0327cc7bc91f10c023e3c10c927e8c0318044f98f7923e207bc7b7843300963f1c7ae802502aa01c43f688ab1f4a09c47cf822d1f5a1d6c90552b5820a0b5a7e3c60113e63de48f881ef1ede10cc1768fa51f4209c41848f9f045a3eb43ad86231f8e4ef27b7c9f31ef23dbc3ff8fa89edf49fc4f98f79256a08b47d682191f1e3dbc71a804b04523e8c0f7802908824b767d287911f660be41778f5d1f42055408292d380e20b5c3f252b593e63de434b92a58ff64a7eaba8fb30f223e927b7cf6f24ff3e7c1388fa49edf27cc7bc80390d2e08ac3fd80f11ede02f20b2c05702ca023a93ec0f5059d218e08296068c9701c43f387ed10c622ac207869f0c951fee3fd8ec71d860994767527b9ef23e241328f7ea4e749cc4f9c27713e549ce7d7825d1fd949a601c9644a397472c7bc82751f49472e131825f1efd405e17981989f8f577c3264f2d82625052795d00908823ff256bcfad04c63faa415d01128ce40223fdc7fb1f5e098c7f647fb84f6099c7d24349a02e40343ad8fe2822f045c1a4868504de1f4612c8fa48d0b3b1c12b8ec28693045c1a48f9e8c9317ac35543499d8a098c7dd4117822e0d2456b8257275d0d2608b8f9f1ef209a47d24117a3ee00fc30b80bd030e045c1a48fa9258210721a4c11723ee00fc30b80bd1f4a1aa436580a11e563e7c0c3959d03de1f4417c82f51eba06747d186ab0b6a1a14b3c8fb10eb219ac7d685fd0c3e19241a488c902aa208c71a95e7043a3e3a3e8c1171f6600fc05e91f727ee4fc43e88fa105da3d74a0a92728fa33ecc6e380a7030e185cace82d30d56178c34391cb0b4216d40cb8f5d05fe140c93d4117807e02f48fb8617022e065c3fd82571b921f423fdc6171b9a1f468c886870d55045e0df803f017a02840c3809b23ee56740f786170d521aac365867d0d0a045c177819d0b6a2fa4b3c87590cd61f441fe87fb1ec23cbc7f78fcd1fd600c408285fd0c3e192446488230f96579c0248f95043a38ea3fdc2571e5a3f1c7db8fc3053e0dec2fe861f04921924465882a822f47dc30b803f017a1aac34286870cfa5054a2981170fa33efc12b8fe6822f028404d959d24fa49a47968f5f1f8e3f247db8031053e140c1738fbb1f72045c41583a10491045e0f787d10ff6))) (q (ReplayFast.packedGroup 6 0x100c28a963511fe3ea414c8f9886ff145451f40c58e9a06ac0a789712516291c2ac890d06e60d142dc840307f617b42f8801d0036177c2b7875f2dc6293c09a84c70f0616a42e088b3116a494451c86a308e2547434d8793018214544cd8a3f267e13c4b6082e506fe0e0412890a281831a6c8f585a90f06131c2dc817d034e0304062936d10a24dbc27a84f71c1a1ac435a802d29990e16459858286db3fcc7da837b1fa50c2eb2c8ed6853f04fc69f41ab83560a7c185812306da0dcc00e85f1060a0b940cc816b05f60bfcb74876b07f10c2e89681ab8356053c49b429f835658fc49341aba516053c1a2930f1472291c20195b1147e15342788783254205f4a49899a829f06ac2b5830b053e053c1a2838507c21d3446443e192f217b42ef84710b5e0f844c486a324f21a6c47d87b71c3a189a1f0c917075605f45348135073e003400a87c1120e3334272897512c6025425e905d246208447554385803206ae0d5814f130a0c2c14f963f13fe04ec0be83ab073e48c419989c7086a254a185c1ab029e285c9458984853f06ac4d3814f003225820d5c345053e06acb408135080a13ec2b9963d0e9a16a41cf87830b72100c006801d003600544258991074e268c45988b5117e212441d925110ba1e6494383e107be1c9c198833326ee26343da812b108226ac4d2899f0da213c42a684210a52227c2c3830b0709268e2d495c50952267c25d964f1239212e2d4839f0f060eac0be924f20ba0e1e408884b24a2332c1c341ab853e053c1a289610b5206acae28a3b095106ae0be83ab116647ac0d580c712c90a7e0a783450b52285c3a68373080617b400d851512fa29ec45988b51076494453e89890f6a268c4b2825112ea25e48fc95d308160a7c8614a7da4f225e253dd5c5297e28ee4ba84bb098e53644c44a17827e5a024fbc14b1a7d268e20184050ade19a4a6c926b08d20d94b24490789be53623afc4e329b1053e1a285b90f06053c1d5929702fa204424c928b0a2a2a0c27885ad114611c4539414f8e9a1d7c0a783451346269c3db856b0e9a14541a889a5291a1dec2d687270c6a470c483885d13ee26ac935899f00ea26824fbca71131d268e2ac8c5d117e21744d149db8752263a4d1c999131d053e0a8800d003a006c00a814f26ce268c4c89385134d268e1cf83ab02fa4ca424c833513fd1d7e4d1928b068a1d7c2a9925913fe27347098998937f256493c894093470d143af833525164e141cf85532622215442b9251258a470ca3785030806452c53987b52a3a2a323afc9a32572268c3af8a832cea1d349c28c5d13f622cc0a5931326ae0f3441d856f0b3e523c52e81b90d5e130c9ed49a38ebe1ed43db8a87150659d41cf8c5d117e21744bdd22d13b9251619f89be8ebf1594b42434593b60d149458a7e868b276c3af897b068a28ec2018343128a268c53d8a1724b227dc3a3968314f929ee4ed8a798f1216cc0c48da294d31d3c9b34a5988163a9a4edca690ebe25ec1a28a3b14b229fc1a18a7b0ab2317445f885d14f2276c50b4a798ebe25ec3c487410b6a29e4a60928313ed276e70289da94d3296453f89a3128b0d14029894494b329ec8bf875f12f6268c6418a170f121d341a28a3b0ab216a462e88b3116a47ac43e81891b4616d453c8a69250627dc4648335233a53842b7858714b25954328840b230f1e44247517f94f6320c50b8d0b8e9a50a495687b52af1320e3af897b068a28ec64189a3270a49644fb4c838ebe4d044bd4bc7a44a50a44644a7d94f2270e454872f11d623b692891c28ebf1d7c00c8a7a8ebf1d7c53f84032b6229e41a28a3b0e5e01444d193b7068a28ec02889a30796496450b89f7073e1e0c3a3833711ed1d7e20195b114f20d1451d84fb080a15ccb40963d027e27dc4d183af277646642c488b524a224445344741831e368a21bc557021a342a1a2c8ed14fe4e4453d8437068a0cc45e38a7906ba1cbc4e18c83021a4beca75864f0e8223ac1df87890f5a1d7c3de864114f9320e1a28331178e0d744e188ed14fe29e439785f10bbe1cfc21b81890bda179c0cc819d14d25b1453e86a30ce61a6c8c34345886e0d145e3969919052f1e9c88a7b11da29fc2ab8437080656c4b42957112f614ec0868bc72596268a1a2c4372d5e4e4453d88ed14fe16a42ab8a790e5e29a43288a59190625144768a7f080659cca86897b068a270a641c437272229ec4768a7f275e0434534819914f21cbc2f885df0e7e17b453e8c830d46133434d917f01ea13b29d7c8ed14fe29e49c88a7b2753155c68553918fbe10da9c1c5b12cc510de4768a7f270627dc3a3801d0be20b949c3897b067a10dc4d1876314f22f149c8443791da00742f8938305ca4e1c4bd89f7142e0ed40be8437093229ea9c8c8ed0be2177c39f9383003a0b940068d2306024e2e1ae81d4a70f100c2f8835f2b62048c691443791da29fc201968314f21cbc2f885df0e7e16cc9c189f7027616ec3a3801d05ca00342f3801500321efc4bd94e5067a296421b810d1a460d744e18677012a19140358eaea7072f5c4bd931d14f6285c1e089a3268305f49a084988257159c095531d87864c729b3c56b2dc549ee06e91d091db23b49218a16a4e749cc93d48ed86c223b44d193658f720f141f948ed86e61f1453d83610be200740be87b926ca) (q (ReplayFast.packedGroup 6 0x1e0c201923f0e4e1cbc42892591349109e1a2864105ba1f5435884f70f2e0dcc2018783073e48fc393872f10a2109a3cbc4031cba543492c805312c226842ab858313b622fc42e88b323d60d0c94b83e3131a0ac44c744f78d621f5416e879709ee29cc92c8003134d1e5e43382dc8d631f5416e86410d621e5c433d4311cba254a3cbc4f713fe26144db855f0e8e100c73a8857114a5cf4454872710a22a0a27bd40709ed1ac63ea82dd0c820d142ab86b110ce171445a92510f060e7c2d482390f2e1c9c3994867897e27d2428c5632ae51ac6428884b0d61214619b87470aae100c006801d080a006c00a84e31cea215c42d88a525361d948cc85830c6a321cae546b186e639d442d929b2332109a27bc403001a101400a856909ee137c358480f8ae258f23eac0c50c82203c547834505ba1f544c5884b1512466445991eb252e26b49c2925914091f564258a890faa2a4472e895e8fab2a3c26387d5297d203e06282dd280e257a33bc9a7088b000c53942dd85ba03142228641068a1f2433b880f10a22a3c53385a9098e570c0d7c8b524a206ba428c5f10bbe0b740628641088a1f2433b873f2dde2144ad0918b150521461a280c50c82111416e87c90cee203c26384a7073e16a42e088b5117e494442e92870e5e25ea407ca6315222a3454384c3297e1cbc47688b48cef03141a284030cee298c5488a8d098616a4ae188b5117e494442e92870e4e04ac4c483431c0a278233bc0c5068a19dc5478a67098e570c3eac8b524a249e453b4677818a5bbc20185b50f060e7c09885190e4e19dc91f95a08cef0e748aa44c58faa219a16ec641018a0b7400c897514ce157c3288a5d0a1e1cbc8e1899f12024964452973d13dd0b7606284450c820d142108677101e194403e84c510a2014c31f89a505ba2682428c5b9135a2a2453b87830b5e49e40be93dc903717b42ef86a2901f16cc0c1939d101e21443cf881b0b9d21462d98183232e14ec9eb881b81d2067a33bc5b30036005433b939d01ba203e8e88ee30a761e7c92b46778032031440744458c82031422293b10cee0064407c91712be143c48e46778f76006c00a92570a7649ea222c641088a29840628a67073e1e0c201923f0e4e1cbc2238a5c888b111433b83450aaa160c459883b2ba602fc8f585a708e2130c32080c51036203c4288a05074e2224a2289ac911311549c2898a90a3214490589ac90a305f4a1189e290934e144be480f8aaa160c459883b23f21abcae980bf117e217445a925100a6169c3c1839f0f2e504473a8727101d206e2228677068a190406285550b0622d492885a70f060e7c3cb895f0e4e100c39784470351203e20187330f82111c4d247338806111c4fd4677868a111432080c50ced1ad685c90eb04b6456a33bc4c30f060e7c2d495c3116a49443cb8727080629dc3978a6f088f04c4618444594e603141a2864112a6179c2ef86b50cee271c5478645097a156c21084fb080a111c44488a510ea4b149ad844526a227fc20589850e662a0a223ca8f0c8a12f42388421094602fc00189a723a240347ff870d088d1cce2b3963c8d6b0b1425e8471151e108400189a7088e474405f84a313be223c42e8998888f2a3c2ad85b90a7604d40a589ff0e8e111cb428a828d63023c2324641926e206c06286b5148e1ac44de8a53068a1ccc3dd8a4f2cca21243208a3513d6156c21084c5101e23c48ed934f088a01ac4b893832c691cce4de8a53080600342f385df002a1ccca91958512e228d433b80952c6a19140358ea28d6b031440d86b5068921262f685e70d92450a358c6b114a51ad652986b1109228d4b2f8971146a294c35a8a3f1097158cb4246b5a4b228e44f584bf0d6921264de8a530986570c45b88a5101e49644f548418e5e28fa40dc937103610d44b8473394721ccca9195850976139451a8a3f2d4e293a40dc937018a0d14201881b149e543451a8841148e28e42728a53080617c42ef84bd0d5a28fcb1a873f0e5e45ba420ca4f1472100ca868e0b1469206e1b985ed0036094449b80c514a6157c40d884113d61d1c19e884b0272274c52989eb0e8e1b2c1a285ed0bce00540f686c91091212e36580c514a60d14b328a47098e16a49ea48498d721b2c2dc96ef146a43348488e170842131414b88a1236121060628a53126e4964358481b8d9624dc0628a53068a100c2f684050bce18d431f8a352cca022c5238469098e158c51f8a390b4a52fc23888b310761ad44f589d30d922384ae8899b017e1f061e694788d6b52fc45b88a527851ac6029899a8ca31584b4244f7880610142b484df190913d62a6865087c33f9440d8fce86ff145454141ab8bda179c6eb86c8829f2a1c3af8a5c818b03141b080c5029e4a2c0d58917068a006c00a837f123a0e061e280dd1dc50dfe4a9855906fe256426385c5116647aca2c892086ff1d343dc855924d6248449e9459018e10842618c3a829f03142f68373003609441b085ed0bbe1aac3a687b903564a2c2f8801d07f24d941f982c7078658e4b3588c90ade566427390c7229e0dec88840c5829e24dc945814f148e28e42d3834508e2031451a84c3035625c42dc87830702266c0be93b9116a5b041bf4381829e4a2c5238a390b4e0d140628a3509860dcc2f6801b0bce005492c89d304a207b43508a390842) (ReplayFast.packedGroup 6 0x38a0a3c1ab028e038c060834514460d541e489df134e27fc09d80c72486291c3c4874d14e611c472388151116547c54687b5284a12ec25e94d914c10d560a380c11446038c3a685ed0bce33fca4287b50d9106ae0a380e3018206ac9458a228357342c071414781c60de40a384a51a1606aa142c559254a49bc06b41ab81820d140068015142e25b42908a0d078a1ee482781ab0c3a55241aa836b28d226ec4e895790ebe0b1c50880950509148650b896d0ab212fc2d385c1117e21742908a110ade1d7c99f8a2913ce4a944e84521942e25b42ac84bf0b4e170445f885d116a4944459883b0e9a2304ae986af017e1f044f3833507460f7c1f283a50f66413c3bf87b50f321b4451444a9897e169c290852d0b82513c9bd44a58182342c50a414786f2038c0a38579095227641a28a75098e030450a86b92af2031c3a68449290a27d41d284a48953038c1bc81470af203041a285a7097e219c44484a9114322cc41d951f13a122260718379028e219c2bc92430e9a0d14abc9485074a2222252c4a528d5222625f85a7095222cc45f883b10ba547c4c989d290cf0d1425f85a70af203045149243149e12a445991eb2af2278422480c710c228022bcc9ab068a15e435c898e8af3219c1a289a113561d3440d84bf080610144608579133e1b842b786351192022423448678bda179c06089970d9211220a3c37901c603040a388670c82265a433c3450182038c1bc81470c821d7c50a8a110aaa160c459883b029f574c06389d0828f1d7cb2a80c1068a1abc4338147134223044cf41478ebe051c52a85552caa0d143a6878913b21ed461641478ebe59541a285150d96051c41d88b30b0652fc2aa814e828f1abc3af91f9028e275a433ca1514220e162aa91f910760e121bcc37901c519063a687b5266d13de2b7846887f70eb4949437981822504497837912b2490c1a284bf08e224dc1fd891d263e22cc8f5883b1242031ca268e4687f7030411c892e86f30d144a084bf0b7a17b42ef86cb09da1a8c8db436d818224ba11cc74d0f6a50a20d7c703200d038e0d78a7712be0304516834506da2a3c1bc8a67097a038c9be89ac81c7257c1a280c1145a278c11c85ed0036179c00a81a501c63ccc2728a910d9219021bcce5d2cc90db61a280c1145a257c0d789e3047229dc201801b002a4c049be80e32b622a2479894bf081622cc533883b06f108e605f80c719d226b20d7ca77018228b44af8239151e0db45338345097e169c4c5855908e203045168583116622d445b883b10fa4b140d78a5306f2497c502946f021a0df61be8198835f0d142ac8583116620ec25f80c1145a06bc1bc437d816637421bcc9ad12be0d1400d801513c6038c063951f1e66138c54841af877a4b34aa180bf035e1abc956436d86da5abc544436d94ee102c20185ed0bbe1aac5bb423994ee100c2f685df280e19443558a6717162a220d7c5a9277222cc41d952f14ed03163c48740818306bc11c80c501820db44d6895f0f7a0f14ac3436d835e03141b68a8f068a05f41bc898b09320edc4f1437982fa1e0c20195b1151213c42a692a114ed03060d780c506da2a3c3c1890f068a100c1fd85ed0bbe2a4453b86a306f205f4060898b2b622a24278854d2541030634d85a90f06554409b88b3116a0304b334379835e0314548878306da2a3c1a28a7708e21a6c2ef85ed0d4617c411c83730b7200744d683c109ee0f1495982e5131614ec2ac96850b062a2445a92512d8254741bc837d22190db61b680c5035e08e43288a890b6617b42ef8a770d461efc548869b08065394a4d8a6686db08e40d780c50f8e4b8c4af41b388061ef41e28dd7036654a494e82f70a250b76201897912ea25f425e872f081645ba0d7c1af05ba08e43de8373003a17c417285ed003609441b642dd835e08e43de83730bda006c1e182511fee3ed41bb8ff2835f219c16e817d111206bc546898909320edc4f041af868a06bc444844505b9222611c82dd018a16f400187bf1111223e3978a86911319442f885df0e7e16cca7296ef069240341ae8c6e90cf08e406283730cbf17c400e8bd705ca4e1a1c0c4bf13410b761c0840310ce56c44d2855105ba197c1a2486787020b741a289610abe197e48e93b1134e26842d385830cbe22d21c0c2dd0472006c00a955d058e0e02424d0b1213609a481646b18036005407480dc85bb08e435892fd018a0b74358c3450d62269c4d581af898e155c2d481af0b81206e34d89a08fab26ac2ab85a90b8222dc45284032b2e4b7c4548727133e21444d246b18472206c1e28373003a17c41e082e50bda006c128966b2215190635c8f3689ef08e414f842786be59ca16ec9a1135617b42f885df0ca21cfc35189a50e5e272211cc4f70472109c3ea82dd018a19043589259134d1ac6b3289f7123919060018a732cca250227bc239084e0b7406284f713fe599449344f78472109c3ea82dd0c82031427b8e7510aa49444df966524f229ca27bc9592cca2a3211cc4270faa0b7432083450aae13dc42486b104720a7c2e288b3123a47aca23892684731ac42ab82390b89212627b87d50aae190421382dd018a0d143cb82392732160c2638a74847308e44258848847322d492885a50471212642489fa8f2f0224089965e8d63131c4ac44f78faa190416e8051073e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f61d7847c86231d3418844f58b4e13d2057c0af0b9114b6b2580c08a4359340604517918e178c90645138aa22de2285c4c12df113462a892be8987156428544afab5252b2222c5ab29a5109e2ac9346877b022cab3437d82624da21bcc6e52b5a52fa1b6c3b715f90dae0be85a9073e25ba1aac5b508390d1602096232ac2527a102d0470406406a0fcd1bb03f208147bb41f983f607e47b74205840a3e4a16ec60709a10a7e14f82dd235a084c1088e6485bb0a7c72f9073042a41f214fc29f05ba07ec0fe8e8c85bb0a7c73d820321b10a7e0fc820103fe3a120d9c29f03664dcc0fc8201207d0a7e14f88ad040a083483b429fa0364064109901e836707c40fb927e83573a440fa904a831b12fc59c4147ad2e051a0a7d00b029e1b4436a9008829f3f143668fc2828f06d40c6824a828b3e547dd828f1fdd03b680a8f39093a401a071cc150e5e306a062d1a30a8e4ab2060c0ed01825abc07180c50366155c0a7814701821d641a285f10bbe1cfc0a2884f0b521cbc537897d0e6611c425f85831c1222d4086887d06f905162f887590bbe1cfc2ab814514de25f42c188b7114a467c42789fa828b17c43ac85df0e7e0f4442793a9021a06640598145035506ce0a380c5088a038a0a7c4270182506c0a383d101c60d144a98941035216a42ab84af08e2160c9e788b5021a21f498681990166125434d96c501c1051e53c80c081db03b4062805101c503b607180c500a624da060c14f01da038c06083450b721efc3de8a231452155c2d484c70b8222cc45b88a5258a06cc4b6829f13ce4f0c0a38a1a853f03041a280e301da053c3df87bd036625b45118a29098e155c2d485c1116e22943ac85f10bbe0a7c50d873f279e1cbc08694a706965a2c4dd85271fc208ac981429f8182038c076814f0f7e1ef40d9896d144628a42d485b52d0a158c508880711e626ec497833116a9051e201814706d6158c50841b38eb2197a076c0ed029f0314071805306d903b61b680ed018206cc5118345029e284427189f11429053e07180c10366288c2ab80c5068a130c2e288b31076053c50a41b381da4c141b640ed81c6030407680c11452031407183450256288c2ab8a151142160a095c56924ad03b6514875914225bbca9040c581c606cc06080c512da157c0768a230256060c2d9829f141a0d0c9ef865113ce286c3a3926729d10a7e09580c101da031497e8a22818b06cc076812b01c629e44c280c507824b2c4ff853b0e8e0cf4b428a83178a04ac0628199261a0ef496685ed0bce5214b6286c8818b29e4076812b01c606cc4c28a4706860a7c4ff87470272031454188a911d220fc1e594df05a60c4c1d689de818b16d4062429fa4be04aa0d9c12b26fa03b40608019144503b609582dd01da109c14f80ed81c603041a280ed06f225b450883550782279c3a3833d125e130c2d493d50c7e06cc5144355868a03b406083791422130c210896d01c6155c2dc8a1b09e252fc459835509531d1c09c889e87034a7417c851286f34b34a1483bd259a1ef42f685e7148503b6071837907020ef4aa192cb0a7603b43ac85e70bbe369c33982c70f7a552a076c403080a118c076846887030e04393840310a212a2257c4bf128112a61c080e3094b1cbc0d4438190960de41de80e3068a00341e09543070225f44b485a90e8e25e425f93cf17820434198930d03320fbcab480e70b150e061e080e3068a0e044fd8747067a16a45e084bf14dd0e061bc83bd0be2038c3ac85df0e7e550c1e08557068a50040868199035612fc358900486f3038c060896d1096286c1e094c113cd0d561e089e685bb04ac071855701820d14201840505ba28341aa896d06860e0425280690b52170c45b83790e4e12a450d856308d2145c31a8a1289530b740608a0d01c61cbc1bcc0e30aae03042d485c3116e2294b9e8378894b16a41a185570806170c40e88b7021a2294962922b2452286c29888a8870325b450884c32b8622dc96288a51166155c2dc840306d60de692c89e686d750349ac92070882373a1aac0c102560b7450680e30aae0d1420181832b62286c2d283551422571445b88a527be1d4c4f343558256038c3ac8797053d0b763c487410b6a17c407187590bbe1cfc3c487410b46155c2e19259116e22941e585bd068a100c20293b7035612fc8d1853b0a8e50a495687c90d5e1bd437788c108c60b7452e93c313dd06ae4fa8979298229ba0a3d19f231e51fa095c345028e269c0d5835506f203044cb801d001a005400d836b1322038c2ab85a90b8222dc452812b0702266a095c74708060cdcb9e88a90e4e04aa1c0c3bf06be375c48e43798986247472e899e86d70d54060899701c612bc3ac84030be2177cad8873e86ab051c1a280e30182265c4d389610b52155c1c085c1116e2294006801d003600540c48355134a4f0ca55899086ab062420384fb0b6a50720d5c1ab135617b42ef86a31036404a0d5c345028e269c4d584c701c6100c0d595b1134a1694a5f88b510fa268440d8471092a32249e741ab8182265c1a28147134e26ac26380e312c206ac3ac800d003a006c00a844913221d1c19e87d483570d140a389a71356131c07180c1132e1d64006801d0036005435787a5134212a43ea833d29be0b6c4c8412b825626920a3c0c114f2265a071c1472516) (ReplayFast.packedGroup 6 0x366c66383b1056a0dac697851d1346366466383b1133e366c5378a6d027606a44cd885310b623bc8f5929b23021554430931f177635dc05f84bb01121fcc07d499b80a23674952899b1775267e4d0899f177629b45379462933f268c6cc8559133e47ac4d3c8b318b9267e4cf8d9d026e4a5c6978641198e1b0c7238d9293474a2c4d0cd9d133f4a340d4499b94de29b45ef48f391e62d824cbc9971336414c13d8ee0933709dc13c8f14932f3c8c833827522a526460fb8e5e931f583c76c498d8ffe0e024c5cf1b22b6099c85c4989807a00dc07d481d8ab220724bcc0d309ba12d496b859d269921262c9839a84ab21244bc825d04a925e64bc905086d30da4a2f47f3817602242b893b5138a5c5a15fc1fd051a0afc3f949858096188ca9c497d9cfa0974735497b8a6e14e43194293a16e0a4c7a2475f8ebe43ac6c48f0092d3101c4b440b18b1e164c058475f8ebe42e41378ef692f3212412b903c84ab42c412a90e092eb25d44bc825d04d23e7a4bccf7b04ae3de24bacf7f1f4a09547dd4971a47a25c4a1e90ea92e353fc12b904292df101420384b10181252e4a5896f12e2095c138903092e34104132902492df252ca8582772dd508c6118960c8c1353bc0ea454f8b56153a019c0330c1206ea341c683208a429412a90d68d071a0c84a8269204d1a0e12e8257206d06fe34181be92d310144b480c08ebf096412b8f1a8ea71d4c4b7897104b21d7a4b8c96f216a09bc77a496f84e209cc12d8ef092db0a34837496989ba12ca4b2c0a31fbd258e265840b05e125860518fae815b092cb4b80ad03610cb63a7832c927b05f461c9446926311c42224921a0123ff421e90008bcb17642f2490f86123f3a486c3bf0f1224347fa890f0386185c49095b90d161ef4535801b049d24861df8fa712423b241318fe492430efcab48dd2921f0efc7c0959f077e3e044868ff52c323b2413a8fe4921b0efc4868f8104ee3f92486c3bf01463f9413d8ec9007e029412785db03aa369c05e490783120e621a9c3c306a51c863908f8f1f251c863908fdd03e63e1a390c1f704023df209ec16f027a1c82194c329064923fe995844905b60ca63168328918f4ea40d443e185f61c840ce8011260d0ca60f381e90eae0ca21bac3e106ea231c1bb8fa091f70ba40cc48f396c6102c5b2472585c61c92478c5a924f21334a3d48ed8a061e4a295c33714961d92255c4ab0a5623b41d983b917fd23b66ec8bf091cf1f9c8f4833f06662e32472c56f0e9a1ed49cb46638796198a207c603005a103a3f7c0a901b91f9e3f38b5f23d22daa3f3c7e7188a0cf463647e7866a47a462840b78fce1fbc05b48c980464af2439c56f08c9207e02588af0886009440f444d90e61132463c3751f991e163c287872502068a460c4cd166a5472432c8651cc122b6a2c8cae9143101406085210dc21b0c25c409982fa0262448d1c10f252196432908291132d3c1d48b4a90cf080c8714865841e4072332c3650cc90c6627e84ff07120c64172485184e637fa427c7911c31211e0fe87f2904b211c412484b89f214f429a94a5082a00ec235481b843a57da403c5990b1a067a3f9c62326e91f8e01d94a48efb16642c6819c851f0a3c3be44fb8c5213ea3eac58d0a6a03d42e547a9863a57d23d0c5990b1a068227dc4fd09f6182ca584797806a13ec27f80a112611af66e081551b5518c60fa86248707121c1c146258c4a579c47386bc80db18c4036477f893a579c41387f301911d7e12b8f168ea71d4c3af8eed04ca3be23afc27b04ce425a3a9ceff213e098c8724743814249723a0c4f917b11b8600a801b01b1153e2a792f88d63150c3d484b08d3302a406c45318866527a1c6c38d2cad0e0e298843f10ca22441c1467395d20ad45a14663831e52a21eac0c107aa198c26e89208cc714b41ea44d989b2502230ec72f0d310f564ec83d513c2030430e89e30b661944b5089dd10fe275a30ed28b07ab19cc4e989210bbe17b44f089df0182101c202861d131e034c95584b90966275c35784bb0d621554ae189d90d4622d445b88b910fa494496288df24f21b8437189d1031e33a41e583d5037225947fa8441026a0f5c0af461d93b2177c2f689e113be248433989d30cc6275c26795c31172237c45b92c5116a494443e88b323d615540608407080a49e434d86a313a240043a084b90d5e187437086e313c6190c3a689af07aa102c22089dd0e86159404396e3178e259409a87a502be0f5c7fa43d5880a030420384b90d36100c8ba89c10f4a0f547fa4743880a030420384b913a63ac43d28ff5075e0f5c4e683591d1d1d0606080bf095a218422489cc8dcb110475446638b52030420384d72826593c05f89652aa222cc8f5866310c2274494189cc8ce724842ef89e113be030420384050ce6135c25889d9099a401c3d087a52e7e46da339c9d71242177c2f689e10182101c20289d90d4619cc34d84b1097203bc0a790130f725bba339c6af13c2277c4ec96e11172237c45a9251099e1a6c68189e3248619ca30ec9e10e8626bc06084030dc21b8c68186350c3a1f8c4eb46b18182101c2028ba313c21a6c4ec467393be4c6c4e8465f926e18764ac82b5124114ae2558b08893f14ac24f44d18b5a13422e4c55f28fd01d62d5807486a7050c1a945798eae2af2298c60311c9)) (q (ReplayFast.packedGroup 6 0x4134130913e90cb332c4324cff9ea63aec13c8f3c83cf07940f3800f2c2d33ee2ed835499d31eac99b88d8990b32148424cdba0a609848594ccb999607dc1018e50999b3cf41308f449997414c74b81f5210532a6a599697015232a402e806109624b2c06f4cc7a29e414413c8f1299531fbc06c84b10a8a4b2a643d0b104c24142642d01d04c241ba641c6a1029126362b0898c92db003c003809492134fbc8e841b9a7de06e2141c9091e8a0a0c7a14909850e25b2391c3910e460b923c3c9090655068e3c487872562068c0f183ce86fb0df4aa946338a6e14e431994b495a32b44551806b16412cb6b15812b012d024e04980970ae62cb263cc67f0c4931be0fe8e608527380c6fc85031b810a261498289050e3d520b2c059006a03cc0b24b3184da3fb220cc433083107ae22081ea8f1b071c3c691a0816f0554a0b409d8046027405b93c4915f22bcaef878a88b311643ff445f80be1fba22bc6eb240907ae01485fd2be654d4af5416582ca024c22b845f03d506360c68b3098db1b34af44c3b8c2e49a245dc043033118a63148233117530e661c84cd2e3d10462c7841082cf059c0cc4c399662133c58f4c318c2a50ea616c6c30c8121de0f288769853503c8aa4bdfab9e36042658d9497bb132c5974bd9866e0cd46d4949317952f5e55a8adf018e2c525e3ccfd000634425e2c0971d3a2a9c592806b15a92eee57180c71655288e0be8a2293a327446034b8b9742000c5d54b79957e2cbc0018b4496ef1cbcb824b6b9a361cbc6904b6581463fb2135c26b1efd097e781904504be42924eccfed13b23dfa5b1cf03208a09e488e4b558d3a1a846cf46498bba19225a5c69d0d422efa59cc69d0d42357259aced92a0e12048fe4b09852a425a1f2c2ad07c92af63a3813915792bf655782b515812af61d6831292f302fc28d418f831e25e2540cc9b048e33623eec747066e220a364c7dd105117962f296790d91290e521881494db0f7c5ee938c86d70eac1b545d58546175216ec7b514d9020e0418b1c806300c416e4a7f92de558a332c7390cc9239e1e888e6870700a41c1478b84064efa207c48d081d1c963c5872494fb1b0435f86c3018217da53dc0ef261129e62af920694df10cc71e45d5809e17524c0c5ad130129b64b78a8094d71ed481d46578e9a195a254c55f095129a60ff92b4949712f466d4a4780a22a4a312c49d05461892521c88b1409063e1d383ad15b902ae0c78789264a02ac2244a3b85c24f32502c4711409062e20284070315288e1d5881688a7114c0494a17aca2123a509c0c109ba25ba506c5550b85281625e940a93ff01ac19f8e3893ef1a6c5c149f18d86515a4f5c33f1951279e2649108808f011c23349e3867e0ac41f249e1896603023f9c69b0fe527364e682fc93bf0ec4156881293bb0ac45b649db884212f468749d984f23b1a4ebc53b0a8e1dca4e9c6690ade485a4e8cc010816300a4e6d34505f518be2a4862f28ed27269f286e6938f0ad440949c58aa61e124dfc6c32659020e0418b469013108425e8808937b0ab457649bb8eae0f34b1d49b79ec23f9c2818ff09343268495649af9e92439c84b49ad879646ba4d1d42913430f2c2a39322933f3e447e182031c6d0d6e1ad963f28c5228620388a085bf0d443da87750ca6197446b92b105bd08ee9298c5c8123004c0e2800b038646e411d82c50121266e958945a92f32bbc1d48ada92e30c247db4885856a2b6a402d3570b3e4f7a3f9c4cd0dc51e66a37933b0a491e1619a936328dd130626086b9253e0f723b2c3370a491ca6ba084ec8b931b0c4bc455b8f0a29aa295c5570b521e0c1cf83dd10aa215c42d9251114a4a6c3cc87650db2170228ec7a51fdd0fde919973c87b7184430d877887871ed467f4311a13a58644b8418b897203020a4c14918521fcc6ac818b1a5e24340a48c29031634bc9418cc7077233ea0c5c3a1029230a43f98d5907ee36740c58bbb225a1ee45378a6d062220141e18cfb26921c9c1ed8d990b52511c40892512aad062e0a48c2907b636640be818b09310fde1ed8d99029230a48e388b323d60fdc5dd9459198d0fde0a48c290fe635641ed8d99238e22cc8f5944717ae33ea0c5c3b7198d05261fb8d59031605221fbc3f70e8a06a21fbca6f14da55ec0d4418b87961ca428e8d5907b6062c0d443db87ee1efc6ac83db1852266c0a443f787ee35641ed8c290a560526697839f029114ae8d18547285111d6393928687ef0f6c97e8c2887b70f6c5dd852b2c550f6e1ed8c79035214aca918d7707ee367499893811b3612ec26d86431b26108423a8cc687ef268c6ac81a9260a06a429595231aee0f6c63c86450eb222121edc1a913463564160835d0a560fdc4d18d591fc60f6c19e83c319f514ae4d187bf1ab10f6e3e28d9c831736643f98c2914de29b40c58d9d238e0cdc45b88bf258a21749888d2f26fa0f2c5dd85c9021a49920c5cd990fe630a45378a6d03162eec2ac938518ba34bc45f823910ba366c9528cc682931fcc61481a924b233ec66381491b3216cc9d89407264e366c6bb8d9d056a156c31f87470a5505263f98c290352496467d8cc7075a052462e88bf10ba0f7c1ed833518f210d45dd414994de29b42aa85591aee05245dd499b87961e240c185b3232e0314771854101551fce4d18d99133e) (q (ReplayFast.packedGroup 6 0x35020ded3e9033104469368c5c821f1ed47f940c9837a070418740258092043c012883f09e204e408887d70fe220f4064828d1eee0c5a064c827009220fc06482d9113e0c5c21181da85b320f441387490e960b6418781db83f6076a7bbc30f0e920b62476c4e3225d15eeaa98be906050616178857b11d905be09885b50ace56c41af966125ba556c201816f030a4b027a0c1d11f0122462a685a5112134be48082ea8a3b1d1461a814b18f64e52275c51d1fe511fe3da84eb0c8211fc6974f3b873e288a09ed24306c204f274cd1251d3119661b2865893931c9c3c889c89dab0f2c062413d8ae644b4091813d17b51b5615486d50db91b7e35a825704e2434a36cd2a90db241b413290348db3097413b90d2813f027c2ea46d38da643dc87f86cf22011b4e36f86d90da6440a36fcf7721f11b768bd86d70dba461236ac6d50dbe45f275fc2031da93af61328f3a9d6f3af475b827b1e813af613b82751d7939a6734827704ea3b3a734cebf04f63e2272cce5904d209dc7e24e599ef609c47c44e3384f6441a710cec51d8e09a475f4d99815252cc8e685a0871f0e3c846498f931e252a61cd1cb2b2636625e6ce3317992f7661c8b2517ba2d0a708c6e10315231e0868131118d32263b181a894b3258c64492f48f9f025c52c41118222043c3e7407f80fe4982105d07f1cd2082c81148918d36224406b4dc59c4238442818dc482130c0c08482fc83e707cc72c4bc18b4e2f027fac5a70b4a05225e3cbc717f126a64d48abe9ccb1f1cac2407f824a537403f415d8b5215640ae407f80fe47126a3cc091a8e000c6984075953e2a8c03a8aa0840f39941038e31042a3e1a7f1d6af03510fd61df83f49c5f3acc75385031c5d3f762a98508884f5c242134fd3a54e3f22719c0e1177d08260fe8e32840f399410482071c813f3e558800315e9391671d8e450f22390a7d7c559026e2034aa84fa78ab204dc904955086970d2c9af4fa18c7e4abc45b4f9984e64382630c74718c13e4e34d92da939b07240e189cc9f1f18d4046413dac0204f27c0c73906053de60e4934a9eef1b3487d4ed79c563c3410b8f24943b07242f081c30be61cfc17e428991a22c52141c28905051c46afd96090e2118de31b9122818b031450e8b3e9b1b4f4476b4165844e05924c9c33d132522f619f88bc931b2f7c6c645b18b6226326c4c0e9286d31b61608d8883d708540f541e18bf231b20a6c14d03c1278607980e513c202ec05c890887c34c341f0413d9ff204f24c2c203130918c615186309193080c464481f8406207a32cc7250cb21de27b7c5a710253d4e0518ff49deb1324588455b8e5e23f223fc3650e7252ea0d1d4630f6a1d341b28ef51de219ac23f873928c2156c3d381a29e7b14540d44ef58cd63bd24e3c3b1138d3ce67b690f30a06441279bc54d2bdd3cce2818fbe927b1c9c47e43b5876a24f264cc5a50d3a32648cc4f31a4924c6a11dc5a9047523f62d488fc85bf1ed41a8875705be4cd4b6948ff879223fa795c06b099e190c96846b9a97e56b4b164379898e1ae41bc488d82fa223277ac34d0eae1ed4275926b0122518439a8739114229f477a4f238d3a58da77ac1a328b523f647e95569de31ed42754eed879a4eda295c3370e8e0ea415a852a82bb057496385c0937b26f41b54ee180a22afa76bd589015a151c6744ec98b524c6c26394f8911b0edc446436d82fa0db4a2c4eab8146404a754d19515bd3a8e29a817511b2479a74cc1d920f13a4e970922091530ce457840b7804a02da0d1c1a30c650c9e39785ad11520c9caab4e198b5a3862748c13103513a3e05e9421014215048e8419b83063a3c00a819a9d1f060c0cd8da3000a004c02a89089d1b338419c8c629d1316f434648bd82a222f419c8cea9cf72d440298baa9cd7055471b4b7796ee1f3218fc06b063d399671b8fc3041e3dea346c68d16392876a0c95428b0b4bd422288970b0a240448849938e8e4e3a225c44b245e391a40bc69d0576264c40b857d1439397e3978148948f291c5554e5d9e56390a71cce391799394692892789c7b1dac1204e3996b2000c5df4a23826e288a70ece371f7e11047e14e198b5e052270bc8bd0fcd2e2e5c58b508f9b16b43e64e0d8b664fb42e54e09876246a26ecc0a31c85375e594806b155506fe02481be9b9f133458949e78b4e279a687cd0f1b9d374e2ec8dd2831b06345a14dd38bc61aaa6e8c68b0c2e18226cdcd9b099212fc6a644f789ee139a6d2c5370a86571a6cbc0e5288136366cb8d8d1b3e12f46d24dcfa29a3a54220914497bf57345ef4dc184b23c4a4f0c405080e27826d1c00f29a936761dd824c8d63029497b442f89621ac421794b49b37354425e8d6282e315040b84d99a3963b1a4d7c2791e350a26afd8289135d18b631693789b2b17642ed960503d11a3e7a9825b1e89015e02b91d485070a0c3474d9380964f026c4c6110e8a07526bbc00f244a46aa6acd3152ad534fe91388378e2a583a35ec6bd1be51836852911d04c241120fac1f5106e41ea0facd3f03ea18348224d3f9ca207cc7444d11a0ae098485b4d0f9a1e3442697c73514f934468a384431d25343e21e843f1d2d336e66d91529a17394474c82611cdd321e643914e9a07340c8298e51042e4112681cd030416083474b4d03a236083c7444ccba15a) (ReplayFast.packedGroup 6 0x10d4b05465187b64b9a300c60120ce0974865460184ee099481745118a22331a2fac0f12cc11446288827704f63b7a2f8c2571c9517b66e9934286f3338c1bc8c908bcf09dc13d8eda8653280434d8ce080bb00342a0805d0326478400f41e3864a078c19445df99922c622dfd1af0e9a1f22296c00d27de465a105c53f0eed07ce10c960a8357082c0d581ff03e5148629090591dca09ec83645218a4226bc8ad452184ee1482291c5230959149e7f98f8d04ba3ed2291c8c51871148613a8f268a23419413a8f20895b39a44ec44a59fd209ec765440788822322202c6a10d3a34ca0c6c18d2d8610142638b2e880b5b0c5954403814640021fbc3ad139d0aee2d488170576148c40943d5932a0144515437f848e0e7485c432f8eae07140e483cd02960cba1a5c789141508d622d80e701ea38320c5c1c70386541a0afc3a1118103062ec957680fb0094430401d801a071ca67401ba26e4b5446681d4802b156409b83af066a45ac0af400d801a01f4328834b06fd003611a855700fa100c223872703160034b57892e801b17b42ef86ab00fa03040068407003a101400d80152d5e2d5cb0995a523ed0d2e3b1807c846b100c03e84470e4e0d2c3288a8f2d0a152c0c596af1459062e1d088fc80fb17b400d824f0bbe17b4355807d07462d9203ec00d0bda006c2ef823507aa0fdc33b86a50d3a062c256807d094a1ad405e407d895a19dc34e85ed0bbe1a9403e834b0182100c2f3851109b65994338892114cd14469fb85be895b1efc03e44a580fa16f4397800308b626921fbc52d07ab08d41a5884114a508d611a83d500fa17c41a585df0e7e17b400d8a390f8e093c355915f21aa09948c643d5846a01f42f8834b0bbe1cfc2f68a390d46129211ac5df0bda0f54351807d0be20d2c39f80c1080612b452783f70d36599490f85110cbe5c8c11a9104895b177c2f686a300fa17c41a5873f094b59ac3df918c87ef0d2c5298a3f146a21fc52743d580fa21e4060407d8696030420383f70a4e01f45298a3f14721cbc27a8a3511a20fdc03e834b14a628fc3978a390be2177c39f85ed0d461f249618a4e80fb01f41ea418b8696397c53b407d80fa1484293818b02921cbc2ab80c118ba076c45a89f524a20bac0268a14831701f429080c1080e062c5098601094a149c2d4855712de12ec2e088b7114a22d492889032e7a12b427a8a1b089227ea256ca11089227ba0c5c07d0d86030203ec5ed00fa1abc1a583f70f92177c35185270a42155c2d485f10e7e0304201805103162a1c33b8a75135645dc8c684870b82460c45a84ad24a2268c1758a2883170ad42ab8c5d117e22e442e88df14e21d943f98a15244a27d203ec18b12de0d2c1fb87c90bbe17b435185210be21cfc06085e70bea034c26b867100fa014c72d872f134917d61a583f70a4e16a4290855712de12ec2e088bf10ba22d492887c90bbe17b435185f10e7e17d4543814924f21d9450d92250e6517d60c586e10aae25bc25d85c1116a494439782eb231a17d44d68a148beb1a6c4ac45218a4e0d2c1fb80c1080617b42ef8a8914ee153429086a30f922a449cf80d70d360ad445a88b922ea494446f840b24f21fcc5338a2d0d5e135c4d68e108a430d2c290895e8a4f2a0c4a9834b151e0304203837f14e6034c955896914c221fc54643f78a5a59ac2fa85ed0bbe14b4352800d0036093c29383f70ea5149e2f6801b0bea0d2c29685df0d4a093c2f8873f0182101c20295a50a4e4344882825722b1149e2fa8407080a0304ad285ed003614b42ef86a50d6a093c1ea800d0bce005433b8527055e3c8c4a581ed03aa41e46d382990f4a440a35ac0c1080e17b4202801b0b7e569412783168cef0d2c4478a908beb14b42f685df0d4a006c00680bd049e1fea2dfc5ed00363c9c8ad8263049e434a296c5f10bbe00342f6801d0bea006c00a85210a5a29f43de80bd0d561c54b0987530586075435a44d98992515222dc1832869108e1d287ad0eae12aa1bfc34b0cee2a3a1a5c51506fe116c1a5842302922a1c52e855511410d2e3eb834b0182100c203840509ae504c075887286ff116c26c837e88b7136421184030bda177c28087f108b629845468a7308161a8c34d8ffc88b714043f888270d5e1f5c15484230b4a116c52a8a752b3616fc45c88df2cd61b8a22dc54d0a021fc4203834b080a03043eb95a508462284531845b28d91fc63eb834b0182003420387f09143209c35787d70552227e06b88b911be1fca413c7d7069625bc077818a8fe315bca0980eb18e51f5e2ef84230bda1a8c2f6801b049e47da1fbc2c103aa0fda3a4c44121e513661a580c109b64f62211c52106970d2c3a480c109b2254a1a5c74908460d2c06085f10bea177c3da89f114fa1e2482783a5126e24bc9c28a03124e3ecc48e47498e92108e21189168e934a2c3a4474b887a3a823a4c95312823cf41a58937233222d492889590e9249e44974749869624dc8cc88bf10ba25649418927066a14941ea46df84ee410a35ac01b2a221c141fb434b802a007400d800d2486584c2f685e70bbe4a1405187b906960f5445086e103da1a9479a8f9d052e2582211d3f72cc10fde2f6801b049e0c2a18bc6df0d6a4284132910685cb0b9417f430f875e491216cc57101125c920edc55707ee471a0e0c7890312)))) (q (q (ReplayFast.packedGroup 6 0x29b632492f08bcf179c7848275209129ae77b8a6784ca3c9a531ceef04ba3b6a530d4b311b2486412540179d6e33fa004c017001202f252ecb0921b9296652c826504ba416a52cd02b04ee42ea52ad0eb1c663c024d2c9a51f11294e3818526949f1c2c37e8ed88e7712fc39d4a4b9c260f8a124c559049239fa521cff3202609dc7c64a3f867e1fd24b1d2f527fa258a217c19d033e00f42c542dd93e2166c3da86c305ba10bc2584a3993e2166c3da86c309ba2e8c16e842f9b4a10ba4fdc471097e0ec4063851f035a2f5429791b493e71d6c89e49058b4e24120abc15707c51c962f987248ca307144fd439185e619421c7c391071d1cb6014872c926312f4498468786ca3d022d0c03f1b110ef60e1803f186202f4b1185632b3a1aa41de842d0b6a185c355868909f21a1c33385a0922f0d0c53641a388fe068a40bc3a3102d10be217891690f73de44f9454f881621ec44991870a9d28d606389db948643224bec1a91542102c54f489992222cca440cb3b24aa2b0a424c5e10386071c2f786ab24e520162c888488aff17840e185ef0d56252a0cdc7bb2b0a06a44ed85b3274a4d542eb897d021a50c40cd8a9f068654544028af28337276c2eb897d033616cc9aa8aa106864e940869515100a2bd20cdc9db0b66173429d91d1017e50c49aa819b0b9e12ec9d2845b007a561420b94ed0bae25f4059810d25ea102c2d58893113220ec4408a0509222a8c2bf83431d4e4b848958ad1069a2bda4edc5b3286253b48e995850b66173429d91d1017e06a49d2810d16522ccc4ed8b3a8baf16cc3e38f710bad25f622d85b323a62c74a188b110166060c4be92c1035125f65898a4b10f22c52473d69b035122f64be8e4c8fcf385c47388bd0fcd28b66e38a2d04ae09946f54a2d9bd2096c6ff48bd917a2eaa514c067003d27ee9f089fa8c1b1834514902704ee42a2514c25d04ca41224f5c3a307422c02136c26d1bb6377c1388ddc84db09b413482771bd509b66ff826d1bd1213e2cb859513d6213c6fd4a239d3a3acc3c88eb0803b015400e4a1ba96647b49bf47258d4a1c9250ac12d023a007a509c2db06e109ae5098e2104de09aa509ce211f7609d47bd4a11823a04b400e4a0b9e4209c477e49fb8142017c00f49eb9c2a16820b8c53502e1222e1d189ea902b3fa476582751f09147e8f588b3102a222c2c1851f0a3527d60d48b1108162c4a4f7c441087a3a2a032c0652ac927662b99240939f00dcb2395aa935f3bd458c49ab935626b658c84cd163526ae6ad8dcf1ab926967c58f831e5238c41c18f849347480430a86aa8b7f16fca42499b8f6a4cca4c3c8d10b3627c2484c7b50d863eca085c10b003d04be09784f90266240c030890892ef5c6c0d4493792ee24dc8768257217524de138893692ef44fc856825b21b91b761d48fbc8db7185c90246d58dce56b42e246d38da61b5436d86dc92df0be417793cc92d30bcc17393cc8e5b17f42208984818b1cb44b78b5912d22ea406283cb16f625dc5cd8247130e116cb079097046a0b3a4c3c96912de2d6406283cb17362dec1238ba912ee060c39680e11fe61f243cf8aa9177e1aa45a58e0b1bfe439485a8bb5059602b4126824b12fe022c33785db000e0d54a5e40c592d22ea4396896f16b249640628a0117361aa45a583a7227d25a6396896f16b20f4497e89688e5b25bc5ac83a107462e6c3968ba892df25bc5d483a30d522d2c7f6496f834a25bc2de87c51c7125be4b78b9b07420f444b4c6a9169625a45e6496f87a2490c3ef8bcc87b70f6c39c82fc839307240e1812306ce0bea2fad25710da14ec2fa845a886b1f5c22d40e1886a25bc1d08d451b3e0f4407092431b5125be5aa8d9f086a0f4407086a91b5225a63dc915a886b35bc1d189691fe61f249418a011ade484c3548b5521ca0b3c165843506ca2f2c19a911c92d325a46198d6f1a8a0e7466783a924262a2c4b78a0117b235bc9098ccf1a8a0ea41ce83dd10aa494469c8d9e92df147416783cd21b925a66b78d45073a484c5458a2317962d0c9468da9023359841b3811892bf3b64462950692b30b6c17e495384e63fb24a4cec504e23b3a4a3cdd715b12506b19896512c22d940518f53201220ac1bb8c5f042e08046ec8f9d2bfa25249c9493784ca4262497c0f31ece02f240cc19710310b6672c8fed1efe09b47dd400d801a0b6228ec00d0a39249e00691dc923b00348f9407f801a01fa06ac00d01a90b7e00682de834700340d14659801a1962217c00d085d18ce0068632922f0034abf478d801a1e323c3c00d0f0d242600690bc9207003448441b9801a06e246bc00d133523360068b74819b00340664119801a0462460c00d14d522860068946911f0034a4e4657801a195a439c00d2111218600693888877003421d41d7801a075a420c00d130d209e00693b2832700340c9480b801a4b62067c00d019d11b6006846c8cb7003432d47f1801a4b223ebc00d27451eb6006945c8e670034a5046e1801a518a35ac00d10151a96006928e82670034099469f801a235a33bc00d2561199e00691c48bef00342fb401f801a007a32fc87d0c9e29622fac0e923a10da6265869f22f10d7e176839282df0d7c091816b0bea00341b4966102de4b7408c86670cbe19c6ace91f68ccf0c0c52296792992252a32fc0a50cce) (q (ReplayFast.packedGroup 6 0x70c8fd80a52c665a5c2ed926914450a4eb2086c909f20a3c20d853f0a8237cc1498df91bde37ec30d95752dd207cc2bb8dab0d7a0cac6f1844106122e02364c58d0b320bcc0ce465b8b32165ca64839a8c9320946ff82671b6918466dc827b1c350a3e27c9553051d181e29f85350ef237e47018df31bf636d46f1848d0eb6080463f45a18c2221ea27ec4fd10a237a227ec26f04f637aa147c8070efa010c0e1853d0a6a0a3c27e8a2d2336029432480e901e6288c234821f2c1913f63be80430a7a14d4b20846908c608ac091892e851f1df429e85350c6e0a3c1168c3b08d10a3e3be863705da0be40e184fd0b4237e47018de91bde0ff4303871b0f2e580427d865b043e36ac700867d1bc61b2414747978efa0bcc2d08df305f2380c29f8637241e185c02181c30b2e165429e858d0a6a11a42318dfb0f2e03cc22b875b1d1e36fc25c88808b4314f429a85a108d2118c079919b022d16863be863705da0bcc0e185990b2e14f429f85410a6a580495b84fb0cda087c23295b90b42371c1cd82571bca37b46f08d131b7a0dec1518c8e904b09941318db68c9314f429a84650be35804231442f89f206a21f9cdb50f2236e21f5cdc704c636ea1b4c36904c610ba12cc2590d1620941f583f30c921aac30985f087e720ac0c683f307d70964462882b07d60f9c47d8d588be336742f8482b87d609ac412d5d704b3209441588bd04c609647dd48bd904a0fac76283eb1056095c763482b87d63b0c4128f9f04de3e92412c8250c2e29b416186a8904b0fac61c47b3831a3fca394c5ef0d551ae68708275207917c617e8389226d171e8588dc121c115ee221898489db119cb118345085a202a26cc8bd04d217c472643eb87d61aa2236c3ef031a0fca1f5c7bd07d50fb6a1c81a887d75864293965b2b390d7e15682af16350d4e03d857500ad06360c687bf05820b1c0ef83eb0f7213641a9945129924a8c2564353858e0d4c35484ac86a752cc07880f501ce489cb0c8a27096a0d7c29c854308d626320a3ced5028d06360ef818d0f7a11b20c6c7bf06a6077c1f583ed038e52cc05292272c1e53248e681890bb61d040c68ee3108232a4358857b06065a2c386876b0b8d06361a980a5031a52cc91387bf14361c34ba09625226906363de87bf06a6077c26c9619031913663de81df08db1aa4939418d89da06345134377aa7e0354236436994c63c0a1a9c36906a61aa21b4c1df09590d7e3d9948511b10d4e0ef83478e0612b2186c5d7132e083410b8e231a0609ec72b41df87d60fb40ef82c30e061c243e1830d0ff6582caba835f0bb2176c4a0430d85861ca214ed11d04ce3c0a14ac44313de449a0efc6a903bd092e8a089f3222d077e14e8219045608b40f7824b07d60fb41a9836905f20f440518fdf1ea637647ce8961201220ac186804b0c460a541a3882503bd0da605195b486a7092c1f5835306bf55a41af4353853a0b044878369286e086412583eb07da028c7ef8b651ea63cd47ce896106ee0c341508b6f06a6323a1b4c24b0ff50a7612583eb07da0b348f8816f0f7e31b45398a6d0c36111c3fd91f1059a0aa407880f508ce0a741b486b911e61a74ada82ed0726442c62a8c5709b23162479c2cd1882028c53b46b98d7223cc0358dd891e735ec66086a114ed1ae635c869d2b6a0bb41c9910b14ee328235cc4cf00d638fa1b4d1f108ce2d5407095b505da0e4c8858c5b1a520da4698429d818a2d2c14e8bbd17662d9c1b4c64306d10a767fa829d099e48d4479916c853b2dcc5d68bb1099a1ae48b4829d218d29de7a989610ff60a6c0738f3484970fac12582c10e530d04b0f819905da3562125d5d707d6466c125819929660bb46ac95892d2e1ca453b84a504965a5ca59958914ee1ca4800424b8b6650d4ab58187049529de25d818d23662f72539c61714db243c0ea4a4582462912535d01b04ea3b9a047c057011d0d7e1af930c803709442ed85eb003529667ef8f9d03fe390a487c043007e0662302c30d121d06ee3028f951fde06ec7974a29a0c609dc8bc4a279f0a400413b8fe89447150429e84ff145125f629b853b00cd23e652c8cca8dd73d1c66682770dd51f1e64387c704ca09dc81647c7a18e097483247af9c96099472b46eb9d7a3d1a31bc61725cd1806853911b04c60974783959d208d01ce2e885cf0a7201ca2e6c7b10f5e14e42c885cc8baf179c5b1442fa04e3bbc13a90a4871b433c8ab825d20d50d2642093a4850752cc1c68a6080eb1f1c03a83f307f20b1c2d9925710da1c14141834924e50e2e3008cda869310bc1c58ea285071f1c03a83f90586495c2d9886d0e161c14141957506910a0eab581990a423a8c17c863714d609ec131947080eb399447c835d144e4c14972856d0f8e2cb443684bb0bae29b403a86970e0a1bf44be86eb24ae14e43ef8f7319d22c0c06f8ae107420a0a4bec1a92a5619144be872f1d5d25f60d4806b15a22a844be8471084216ac92540758f8e23e4732835d144e4c142eb92e50ada06a45368b2d14e619143978a2300d601d2539c7c711f2289c98285d70ada39941ae8b2d035229b4539872f22b20e843ef8b0294e729cc53ac6a1163d29ce3508aa100d6288a536c5bd159e000c5564a278f8e495c29c8e650b660bd43ac967914da4bcc17b8a270b3e061c128958f1295) (ReplayFast.packedGroup 6 0x85c72442c1a042419c1018e5684cf099c160429d831a2b9a133c29d04ce09ec852429d9dde099414e42c1a1523c24131911c83e7110446787eb1b2503062fe85fb0bf245ca039c1f306ba0c8c1f385cd00e61be406080f5059903060f9832307ce173412c82c101821a443fd42c183e60d7419183e70b9a01cc37c82cc818307cc160835d00e60c8c1f385cd058e136c060860904b21fea039c1f306460f9c039432383e60b04179819903e60b0412c83270bb60fd419142c184b20ddc12c81f307ce17341ae837b06160b0429c87550ba21be48e784db05990dee12c8d3f24e50dde3ef898e864f00fc9c54323ac6647da0f9d1d703e609642ed8eab07e209320f9c1f32516551450e41f383e60fe216ad18d0eb646220f9c1f304b20b0493941f3a4ae07cc16a42c187e22a920f9c53503e6590401f960b0c660b0405e85b323221e9c23642d585aa1eac2cf943485ab49a492b92fd0b66173ca1a8a6d121e29ec333821912f90aae0a3833f066a2b1a149c8a9028d09fe9609515035109f61a4845a83bf1c9c39788e6828f244c0a3827d04fe077c54e427f84fa09fc9458aa684ff09fc54d8a9704fa14540d4854d05260aac28a81a90a9a0e7c1588a95127a3bc2155ca9704fa09fc54d85150352153436e429395362a5c1d491df1f7909fe13e85150352051c3a68cf504724ab455380c523be1abc2a6829284fb051c555827d153a4bf4553855725fa2a9c48988731daa1ef454d8aa102be031213ecaab028e3b540a38a9715360ea4550878304fa2a9c0cd93a5018a0434098869b07d909f61cf87830aae044491f83310e4e1cbc89981a8828f2a5c0a382ad055e0aac54e80c5152a1ef4b2d4147828e09f454e818d04fe0e8454d81892cd21e2438a83bf0732489c47d846c84ff09f43d98a9c84fb0f441d182cf1fe61ed4523414795262a5c0a38a9b076e091c1d0888d109a20c413e8a9d06d6437484b8de9154e16cc141427d95360e8413e80c50f7a43aa13eca9b07422a5c123869d04fe09f405981cb12bd051e5498a970f12051c54e83bf24862aac48683b91532488c9b58323154e1abc06285570527227c550414795262a5c1d88a47074643ac3db87b5154e0aec062413d8b32015c33340ab873e2aca051c0ab027a24d4051805112b9028e051814712160ff420085a90dc224fc4ab89050d36133450b417182fa16dc2d486270f0622cc4518c5d10223f1a09ec147027a05c449680a312ba155c05584f3080216a431389a682e35cb40a3c147124a028c05589150ab216dc1fe84f307fe10042d48c5d013222cc45a892d095221f4327895d248624d48e48249021a0664b57893f016606a424b87911929051e05180ab122a156427984010b523174459862705a902ae05180ab1286246c1ff8171122a115405f8293064e255c48d80a302e224549be892d028e24d42d480ab1286221c41d925111664a1cae2872712764bb447281a90e5e2572193c0a3123605c448a9259124a247c9be892d028e24d4295949312b905c60a389350156250c48d80a307fe100473f88b3107605c44ab84c70942128c35780bf13421f044969385124905c60518e7f116620ec055894307fe05c405f82938a3624fa0b8c147126a028c73f88b3123605c44969385241624920b8c0a30b6e13cc1ff8239264a25742548924828f246c48f81471daa24b20a3c247078224941d983c5028e0e8485640ab9236242c0b8895d123e02ac49a83c1078a249476a8377028e24b412c890f076623e2055c183015624549be9259125a249419b8747073e0c9c14940ab8146247c2ab8343015624b41d481108157028c2db83fd09e60ffc73f9405116606a425484f90b6a02ac492432b8686155c1d68a4a852749840d44171923605c449a890b03bf1ee443941719236028ca4989150ab2247c62e88bf10ba05c4492890912ae29c41e3892c82e3028c2ac8c5d117e21749c292a5125a08e44ab40a392a2028c945895c814705c448a855f014624d41fe82930e8e24940ef81a90b5a1cbc28288971202470c16ad28312590a4e051893502e224541a183fd09a206a40efc1df0ec6246a0efc0a300a224d20b8c01912a1028e4a880a3263a2492051c95107fa13cc1ff85b30f8a257403a89572a8a06a42a892fd25fe1efc48d8915025621b42dd84a9127612ec438932080cf201c0b8877d05f20bb403381df0aee028a0b8c1710d521c0c7038293085e0b146e883ea85271aa40b884f92b3a0b140d4428f845a0b2a0b8c77d02e216642cb863705da201c147839b0d16196a147c2590d521c0c16289eb1c0d05c60b882ed0ef905c66ea8171051e47ec3248dc6851f181c35e853f0a821b24195858d09f20a3c20d81710b320a4c16a837b05f20c241f9827b1bf236ac2468ced0882168442746078d7a1b2427c828f083605c411582f92c02181c3c886108d7b05c43d0437b9b6609ec6f942d59bde09ec6d842939bc609ec6d7417182e2019e01f81c30b32165c27f853d0a820e6c32d91fb014a176c00f926905aa019a0b8c5771b8e05c417c81df04ca37320efc53f0a6a1b24b2087790aee371c27c8df11bfe386c1bd83a316d6077c70f41718aee371cb2086c909f20a3c20d86bd02e21c6c7078df71b8637c470a8dad08820554149837b17211c6e13282928d7b5ba417f4577807e))) (q (ReplayFast.packedGroup 6 0x33a1ddc3a114110c9e1938e3f22c211048b34327864e3a7c2219162864f10fc3a542bf838e15fa15cc6a11d19087611795fe83773e741388f90806709dc7fe8f9d1e6a00cc807402f9fda3dfc01781ba82df47bc8d3414f8bb6582a074d09b04c63bf2036c18d01d201b46e484c70a0a02940cb817481d31414263818d01d205bc0a783ee82df131c28280a507d2093c2f5816f0f86583c1c495711a4505be26380e90a0a029412785db2c16063403683e91f7258647e2816f043a3e44b078389077625c418a416f8a0a131c0c6806d07d23ee4b0c8fc51ebe39ac5ed8b4a81d3063426384530a0901b615f84c70a0a02940c683d104b20b648cd814f07de093c2ed85eb2c1601b4080969707120eecab882ff106a38f4691406d898e1414b07818d098e141415f83d104b20b640a7806d233603a401f80a507de093c2ed86910bd605bc98683892ae20d5417f8d230f861dac06281eb04e256d20a7c3e9064e176cb19930d05ce4c52036c2b9055e0b64052824f0bb61a44b05814f08b2087c28c900f1ffa390cada8f9d2bca00a4036451984e21b447f743d1898e065c28280a502c205d41e2cdd504e2373215fc505098e06342298505098e063415f83e9064e0b9c17985db215658ca15fd6192c0202941e883ef049e176c348960b029e0874295827120123e741e28519057e3cd2295c0a507de093c2ed960b043a5804b0c8691029e0f447f58f95078a146415f8f2e8a33039402a86988a0b063412c91f689e713cc282826f04c63e7a282c7d11f7513ce3428ec4898f063412c847b88f63fb47e2826f1d9d11ee23d827b129111ee7dd82731d8d114eb0c82d8886f09448d5951286af133480042c791122d42106c5fd086d050ead7820d058d04a623d801e824b050c27c81250b6a56c498b8567285a58f4094835702da016c22944a3a79a249a058cc350306240c9d088610162067a039c7bf00e50196032854880db012c03644a1894209cc137915a89433c9c1388f1a81c7038c6088c0f182a13d460b44918382493204ec443013910de220862303e619320f5cfe71fde38ec7f58fbb03d63cba217c3a526d612aa20dc49d05463312200c00315c50ffe0e181c712950cee35c8efc85130ff458c8af116260cec58e83ff238e22d445b887d114a4b1414481a90b6a10040a38199233e4d64a0691bd01661e44645856316211006499807e86772c4c2d48af11266145437081a9028e04e4200841b1622239419d87350e725b5c53e9456883724cc370814715e213d44f387271de22b2a19dc9330dc2051c3da874d162623942b78669130e49ac39a873917d22c541988a7d097e235c8c9806927fd0a262ab8af10e8e13c439784f516220a242c788d1162a12fc5e4833d067610bc0a34289a61a067458081770b3a1e0c950828888031ed43a6810d28da2c4447282f724d50ff658c8401163a14540d4854d15e224cc62e88b323d6106c370949316362ad41fe84a088372c642008b1d0a2a06a42a68c5d116e4b1445a864f0b522bc40a381390836043497d815b0a0e05643938331052610240348acb27d627d220dcb1908022c7428a81a90a9a317445a9251126610dc580841b0f2a124458d847f07e1106e58e8437160214540d4874d12661c9c251847f06ca483c181841b15be0b3c1af8f6a89472c7428a81a90e561c9c57881470272153462e88b7258a22d456582930fea056c588803111ca2c6c250878f24a221f45898dcf138112862a68c5d116a494469b84918d362c4a21bcaf1028e04e428a81a90a9a317445b92c5116a49443c188fd0e4e10dc56582930fea2c444728b1b2a3a2c4a21bcef119322c6a200cb190b5216dc57883ff0aae100458091c711fa22cc45a88b70e4e1cbc43e88a5258a06a42da92ed0a3247d40cc814708122c440599359281a29e4221858109222c4a217d6b7159510060af83ff1632471c45b88a515e25abc0d494c1280a1e6c0a3840913ea3f6c56543fd8b123aa20deca15147501fe97681252b6201fc0de41078e9a2f0a02ec05d020e468a02ec7890796468c02e8ee282bf2c6c1fe815f16250ffe4638b1887fb2c64b5781a9086e2c643ac8b1b0f920ff439396af035216a42ab842f23310ff61fe81a925da0ffa1fec7590f920ff458d8b190b52155c200810d085e26ac2e0442f916a22dc32788a50a0a48942048af10e8e467c5a48c610ec21d740a38acb16220cc47c744019632373c9e743ff87fa051c2af81310b6a2c6c58c91f50a32177c58884091f4217121fec7590f921cbc0d48bb9026216d48fa8e710bbe13bc640415f96020ff400c8b190aae057a1fec5af0d362c043c186cb028e157c1fe8b19135a035c45a887d24a21e4c393872f035216d45ab813118fa14621fec69b0eb22c042de868d19121e0c9d3943887eb06640ce955b0ccd011e01c804687e7176c12843f19fe61ed41b887e71fa90cb61a8832c871b0e341b4826504ee40ca04fc369203a40a404f9054869f0d3c522425d9a161ebc13b825d1cf10fb638687030a210fae1b887e704bd0f1e1db84bf16f10f061d18b1c876f2cec0288aba8767456c8aa914b210e0b4474e439b9c4a098c7364399a27209ec786437b8ade1dcc4e586a486ef083c0fb8e6686d334441c643239dd23c6463c8f16859b1c2c386877484bf0da412f42c78402) (q (ReplayFast.packedGroup 6 0x18e0318b0480cb4a2c43c85b325d600640a3819b0b7a06a40328b33163e2cac55c850f0b722c1446e8bbb15c63f3c9708e0880cb06a427882cd251621e42d992eb0032051c0cd85bd0b5601945618abb156e16e42388421097a153c1cf84a9156623747e74065803216cc97585bd033621e4945806380060a9202ad6610fcd002603294190d96001c36086c3001207bc03187bd0dde1bd43d28065244e01547f6809d04e63c4a04ec007244e3fb406c89531dd23aec78a809d108e08bc4148e2711561e2a06cc007244e3fb410d8273013b3aec78180df1e1d01567f690e321c2437477c848b00aa3d2406c90751036027473e40d985422b8a02acfed0bf23be4870845f00aa41d473e80230af5019603187a50dea1bbc3da87bd0d86001c7f68753007e019487190e101b2194402a81eb20ea22bc73e40d9a12e43747a4829b15da2b7c617818e80cb018c3d2879d0f6a1ef403280d9126e241c1488aed15be063e0c7805124162aba06fc29107ae2b7a032c6c31fda0154032825b1cdd0196361875300c61bbc003803f0ca2037c3d286f503863fb412d8937216641bc858828b1082207c7b440638942489c18b4009800e00243de84a106820c5a004c10f0d86002403195dd00aa01940db821518dd06de0db81fb210e1bbc84141b79d3a1bbc74b4065a1d641d473e86ef10cd018e00486c30d82001c16680630dde1bd43d28fbb1fd608540fe806505620ff40db920b17ad06de7a1881b1c5901960e18aed15be19140288ae1155e011c0db8455030606e429d85451ece11aa031c0090d861b0400382cd21d63d5c031806522aa1bc48a88ae915ca12fc5714065842a07f474e881b210d00260048ff280c70a34143908721721c446bb830680131b0c35f8007059a1bbc3ce87a50012577406f806306822cfc0328ac483d7297483a406595962b6456a8ac90aae4edc1d4814706860442031c0df0ea64eac5658ad9158a06241cb93b705de284c12589bb075a2b1a02ac0551b2e1fbc3a9400995962b645628051155a115490587e706e22b1c1d69116800f0024003806300c905a680e82791dd1019616487bd0a4220dc36c4063800e1bdc0604007800e3b62004c4ad0012001e4a580a5000e489c0324009895a001c004922702d1002600382c3001212b416686cb0db21bdc3da85d30e120da43e3838b0c3e3fb433f81ef0a661bac24e86250d76234c46581e10866110c21e93e904ba088c8404009895a0b343618319137e018c161800727e200249f481690db21ed42e9870914fe00d47f68d0f14e905a60528065a99252ccb0791cd0416176c2f587410c821cfa031c3190d8612b44a580a5067609440319485235e150ca598df480c70b3425683190676252c1ff89bf0d86018c2a187550ea21e8c23c85f70cc213a2031c0a504a201343618641137e4cdc03284b71bea1c1c2c78595047a090c0f580630a924c340b496af0ae907ae0f685d9287607aa032c6c3014a094499b804d134214dc2a2853d00ca08f43838a1a84a31b0c12891ef0d2611e425a854308621eac21b8707047a090c18e972886771ac44a54319895a0284361849b03de1b2c7f683192d2e0da44a586d90cfe1c3438487c70716187c35d88d31196078422192f704b90c660508ed52de602f2166c87925161eec0cd82cd01be22047ab42cd83363fb416686a115710b360cd88790f7616f400180df17763d5a039c0731d110a96440814716522ccc5618b3b15da0ec44ed404f809e0a8c3bf426d80da0fe2126c6ed0e061eaa0eec139056a0fec1d6933c837f564419d826904de3b7a0dec689103105be68e84771a2d047e07380f112f904667af8e6b1f71042605c8c35037a249a06cc68f1e91030636c92270a4100ce7f8901104e23f22017c80b023e003c39e402183920462003ca4305b21c3437b82a9049a12b40b7810927e20024003858b286e0e343e386eb14fe127458a8021185e0f2c1db402196762c1c59b8ae516562c541ce8557054a3dba003c4ad000e583c939400782de0b6416484ad007a0c0c1108301006a010401080072c4a290c38687090dee1b2c1b9802f07960364019831904d900ce233838d07161f1c12e844301821bac0df898514ea41c2017c2c9044207bc61794b31daa07744d28033005d09b60c480a5239a0e244bf81970601093625685b30f764bacac29473049a052436c80a50b1605d401e8dc4849b12b42d987bb0d421b640528e1f02e906561c48621049905be0368a42821306540b784ad12960424913871282df12b40b78303007a162c939420b8b2616640c48a60832b0b64166816f86c20d94164410982121dc4335960d14850426329865d0cd63de429c960d060604243b48709129609b4052878d032a065c40c816f0d2a1c942fb41098cd614e4b068303021214d417e92732966583c391819710320e3c105453586061d3c3bb8535032e256453092728a8347c425645398a723b6429fc7090a4114e632e866b1176075215dc2bb05ab434c13d8ef68577098c533420f87460aea102cd691ac212fc0a44143828656bc10289911c9d08161078204841b3ac48ba91891e4e424c16a820c8a57085c8c4451981e20b22282c5e10bde1a8c1ff44a189422952263cdd30d5619dc91d4459964638fa1f7c057003d0fa61c2952f195e031c60743d18e8a) (ReplayFast.packedGroup 6 0x2c009401b80162e1a009cb890a9a2e241d189df16d900465a6800b867e0e8c7ea4005819e096401685b3280e0014034800b2dfe00449d88a012516004c5fa8bf717e621fc5fe4013a51a019c3f38cf71a1a3f64680401180ce501c5f88cdf16fe1574672801115a60942008c06719c2102c50083290c86132c32f844c80171ab42b085b109ca03dc0798b34800b501c12c80051252019c0168cdf16fe01ac6708a6f19c9001600580110b66004c0cc819d03120014b0585dd0c360b92002c013001600142d983e08027002c00794070b6604344948013286a55ac403859f01b2006c12f87f90bad006e17c86370036099a009d407005a002c494810d01b2004cace93b1062a32aa06cc067280e096401687e7067e2b4c9ec8b83170e2e0418a84bb0b09004e00785b30026088c3ea81750c19004e15b80de80170964a03800b00261d143334013a80e096400585b3286a09b40ce400b80ce00b4009800b13d2259c4f6809513fd033e12c802d186a033c2f085e9038a002c2f98967194a3de49fa85151c32043439389f91fba193c45a8e7f13fa501c95c8235012a589c14f40cf80ce050c4f095590b4607e401b80cf082230d412c95ab2556116c086891d005a057406c8ce719c2339467184bf279e33aca8281aa81b3019c0f2802d03ea1f9ca8280d883eb01a483d912303ea207464d82b121ae03ac3d28f4b0546447a0facb8917062db45c284bf0562446407b90d681b300b406c833f17122e0c5c384bf297e0f2c35a88b516fa3944500415d80ce050c4f095590b46104461a825903f256ac955845b006e00b40ae87e72a0a0e8c0d5c067021a247461a8ce719c233946718c9116fe15642c18a15116a49d432785470a121c9c9d68779140218d4159829a82bb019c0a189e1082230d412c81f92b564aac22d8069021a060c1d18ce719c2338c5bf8559097e160c0ae88b3026a14bc41d89790361050e03381f9123a30d412c802d04e6116c20882791dc6474407d80f9074a151425d82a905060a1c50081e5028607d40d586350f921dac3d283cb097244dc6fe829b05220aec152839f19b10aee1cf8cd6854b4bbca5f429b80ce339c1bc8ce485230cfc4fb8a588517019c1654287949e1c14186428380ce09e48e885470a7607e413980f901f6096448780b11ba20b2c1c8870d0fce07aa13cc1f9039f30d40e74273986a09b605c8a1483f300b40cc80bb0172278448195f901ce0a7cb0681f884b300b412c845504da20843d6819901ca05aa136cc3503ca1154a4981232cc24d8407380e5057e0424251969705ce252c2f688b084b3048c010884900322f1c0cc825901761d9c0068b1704da2fdc5f9941117f909b60338251251a343467b83a31f4509660338bf519c2014468040dfa1ae18e46f382830d0629cc06f425180a633aa016c02d189e4a2c0338251140200b46278019136631441b887e7158e014ca038bcf188e19e4624843509964f4a128c02d189e4ec4563402d986e019c622826d179e0144628802d04a209645ad8e7f116647ac86489b3018e312c51c8ac6805b019c622826d179e014462885a9136226d45008c49186e241434d84cd07620ad445988b5117209648f5887d24a2237c5ad93710dc64324b14858702f205ec35b86b301861e4c28a8495091e3134016873084db26cc0878c4307960f44563410f80ce31144d9839f0f06043c628923f0e5e313448e8ac6821f019c28a8c4d0a9a31141cf826d1f7a30dc15a810f140109b60338c45075230da12cc021158d09460338c45076230da125d53703c1090e37587c7093a0e32017c563005d088e11186a8845f17843944223ac32294a10dc067079d08362c890e8839f032c50a4071897213da036c31100e1019e036806704b2290a0c7c5db0ce901c6038818f166241620c7c18f092501c6875818f220d019e106806700da09b40e78070841b405c033c20d2c16176ca64822300ce086c236406787ce0b9c1c980668447083433841cf9da609ec1319013039e3ed2106c20d04370efc033420d86ba11b20f5c3992245073e30b95b90d160b0c30441b9900a55aa0c6c26f12a501c60368ff280cf09640388067031a3aaa038c07104d9019eb07806680e301b418b835d00da019c0a78a4280cf019c03684a080cf06340958521048a019c0dc81d1045608b40e78ff300e229820dcc12b2c3e1482038c35500e106de0db81b91f323c4a0dcc27b141506de7f690f904de3c820a7c14f2c65037e06f826504ae436a0c7c2710dbd04ae15d898a81bf425413890a881b30cfc1998b84813b03cc358407180e247ec16a4071a02e0e640388ed704f614ac7584071813a036413d8eb122ea4624849820d0052110402582f900e23dd43f28a6905de444a06ccf1f1e4e3c947158eeb0c061104014804b0c46192a04ec09d04f63b4a04eceb1041a055417c8f7480eb43d412b90c280cb2a1487e406380c61efc3e28075025615b4732965b2dfe2ccc59481a9128e1f3a031c7bb00ca006404e958503524a2c43c86970b664bac0a3819b0b7a0a941a1806311ba3f3c1d1898080c74a2c43c85b325d6066c15281a90e5e10542de806325e21c7c38e85b319f2173a031d15f22ee0e7c03189d0813b4a2c0cd8e8880cb066c2de928b0d1a0b342d992eb003201949458879033616f41cf863d1566))))) (q (q (q (ReplayFast.packedGroup 6 0x5f41d585150042361c5d985ad252e0e1c79d41ab94be06ac28e8b248357019c1b98d5104ce40e4a4981ab1b1d099e0338d5119e60e9c1cf837314be2ecc19a8b25123a30d40d58d79197e363c12f80e10f6a448c1b2887718e9097e1cf9279056a229a12ccd8f251a2c9212ac067059d076e02e8c2703b6050c12a8c2500ba309c0ae8bf30a2a4a0c6108c010a9a3b2212ac5a902ba2fcc02e8c27156e00845a98e7f116a49448ff8c0108ea0b7a0aecab700ba309c0ae81dba516308a0aec05d184e050c0ae85151841057660e854d0b52309c25f8583116a21f492887db0e5600845a98249021a00c4923819880bb01740c2815d18421cbc61191c703b622d45f9925105d64a0c600415d80ba061412a83a50b6a13e412c815d180109660c4863a84ab16d4611855704aa2d4c1a181112d5a300212ac99d0ece2ada0c2c05d030a40e49db8eed26fa129c1d281ab04a309441cf8cd3083e349a128c25119e2156c6694251866e07e49388d2683f30cdc08841ab9a5233cc41c8d86830b01740c292590355002637b8008835733cc5c0834303f2334c1e589ed035507e62ab89ed02220e940d5c3d115e506160c281ab03eb34a41e58a5f07a22c920d5ca5f0e8e0cdc4e18d87123a2c920c2d1c703b622fc397885d1cea06146938a0f123a2c0a0c2c3cb06960f440d483cb030613e42da863a80bb24a40c2805d03564ec455b41ab9252061402e81430686308439780192a561d6461281ab03ea2fcc9418c01073e1e0c5bb87e1069a44842f2911e83eb1cbcb9e88f510ba1d945f241ab86c6309202ed3a5021a116c01e85b324b206ac67889ed112a017444b8d2f19a506ae9d2810d08b600f41a180192a5616cca8a8a5b069201741d28d27073e1e120c2c0192a562ec45a9872f274a043444a864f24b223acb9e8b8082bb0ea45f2414380ce35340a18d8100322ebc0ae8d850686061460f93a5021a49646779515026235fa0c2c067030a05760a1928b1b01050e0ae8d2502863b5460f415d8286307c0ae8d850aae2c840338a571a9a24746bf82eb0e5e240445292592e7a33ba0aec0671a9a050c60f8a5729262ebc9c28cef0a3a2c820a1c0671a9a05746928051028636120c2cd8500a62c820aec0671a9a05740288d8482bb06140ae8bae830b0084590415d80ce35340ae83b11975057609b855902ba360c47780671a9a4a0c67792a5197505760338789034a295c6a691ff0dc2266c65d8cef03462ebc1d28109056231c20a1c0671aea353452b83ab02fa23c424c8d830dc22eba085c06700a5042609d8559066a585206fcfc91e663d7a06cc6fb0dfa004201cc03500723b62067c7010d5101ae12a87190886136468740138d4a1dd2008d14b1d3a10fc8a8400b8cce042a002c067005a096400283710022002c198928b002616a4aa88faf116622fc45c806900d620ec42e88df019e28044458cdf19c215bc2668a070c6a4e6c5b440cf80ce00b412c800506e20044005928b002616a4aa888bf10ba22d443e83311f5e01ac034888b19c2337c350856f0cd223b4a7184090e76338a009c9fd0026033c51c8d04819f019c67383312dfa336409b80cf19e628fc40191eb1c8e326a067c9fd0c82006e47286c10d7e1a92009ca0100ce339c09b9751102d002e005928b1711002e0338515170e2dfc198854d18ba22fc42e800b13ba0f8a008c06704b200445a68b83000a259c1e883a506e214545c38b7f066200b40098a01057a1a6c1f1885510b6197c94d8b812332501c5c4401380ce09640028011169a259c1e883a506e214545c38b7f0662004c1d192708023019c12c800506e200b4008801b00264ec45fc401380ce09640028371005a30d49988ce713fa326c158801305d20bdc50a92750a76230200dc5150662280400d8bf717f2501c95c8bf32dfe2fd43b886432a31006e0338515019e006c673843527b1006e50082bd019e006c00940cf93fa08d42824013a74a004a00dc3d1074a280415e8c35021a047450a892724ea116c09a8d0919fa326c18f91bf19e63d9468283a30981004e03389fd19ce1d140cc80b90212583c1d18a811206039c84b401180ce09640028371005a156428a801100363fd42e188b5117e494442e888b1daa004a00dc067140215641988bf117ee39fc15e88bf267221741cf83e317de0e940338a010b7a16fc357889f17e9004600885590a2a3fd42e188bf10ba22d492882391116004e0338cd11a723382008c06717e239fc45f885d1115002e03391e516fd00160678259005a0014005801300222d32009c00b000a096400980510a2a2e32009c00b000a00b4008c33f27e616d409896af16ae0f84ace814f12c9002e0338005019e2fc4029851519d500160338005019e0964016800b17e2339c5bf8ce50b5a014c09b8ceb00221d14aa888b5116e21f43279251258a004c66f856f19c2006c26684bf1402338c33489d318e657d4aa987208037019c12c8b7f0ab216b4670802d0036056428380690422085c20488ed14020ca436a401b80ce16b4086819901660ae40c2401380ce09645bf85ad2aa222d443e802d00d63e9c086819901660ae4670840b09920bc2008c06719ce019c672874500a633ac2d684271f5e0434034806b0332337c059856f19c231cc350965319c5002e00280cf04b200b4008801b0b5a) (ReplayFast.packedGroup 6 0xb2e0338d1c8587019c50442c180ce327a15ec06719610aee0338cb48573019c65b42b780ce32e2159c06715bd0ac60338c1a854b019c60b429f80ce306214dc06718290a460338bfe850f019c5a8428380ce0dc2139c0671ae5099e0338d7084a3019c6b5423b80ce347a11bc06719cd08ce1198237060619ac11b823323c60bea0fac74312f5076e03383a30775066e03383c0830b265c432818504ee0dda0c2c865132e0b0413d8ebf1c4505f637d831082e758641354171811200920aec9311a0e1b34404406b80d6050e2338024801b053cace91f700ce053c091803f2c1a47c40e182c90a3203d4073800d16e202c401284ab079e0c9a090c0670f921d7c25095b9213903561c28024815b019c3f986af0b7d024661487011a1d01761a18abc80131ba40044053875a4a52012c053004a3284012805d00a62e4414180ad01ae05f40488e7f117e217450780d51a5a048466982ad07f504861e6811186a21fc206ac02500ba014c5c88283015a035c0be80911cfe22fc42e83a3004a014c04880ad1dba496466940538f0602441cf8283015a035c0be8111028615649c2823b0e4e014c1418cc305be324a029c283015a035c0be80910222050c73f88b524a21e0c1cf855904761c9c9c281210306014c0c287cd197a324c2da8131088e482c63d81a1008203520a1c05d16e5044604882ad022202441d48283015a035c0be85a900ba3ef47a6854b0a9a1c9c5fd8bb0822302441d48783073e0a0c05680d702fa16a42ac9385102608ec08882b10e4e0d0c92c8283015a035c0be810f1de233da090c283015a035c0be805d01220cbc4b9938513d9035e9d8819a815b01740298b53004a30041418091073e076c43c817d0ab24e1447e8bf30e4e0b7c613805d00a62d4c048828303b621e40be8e7f117e21740128c01068638145f2405d8506014c0128091003209640be805d1802309c2ab839f015a308449e92ec815b00640be828304b2014c02e8c270aae00946008091073e156a02ec01902fa0a0c12c8025012240e49db8eed074a01740908d2c80bb0a0c048825900a6009406b85c900ba02b466140d785064edc1d28eed003205f412c80d68243155c12840d781222ca4579855703f102b6b30813f030625341ce82ad048e02b484b405380ce014c13380251a56024406b83ab02fa280c06280511b220dac1cf886f18ee2c9c0b98af91fc9035e029826701220094695928b0032364428780c480a7014c06b826d01220484028817080a7024412c805100a62ca206bc053004a2c0a029c067012209b40be802501ae283c0298d2d0dc2145451c8b9102ba050c09b88b323d6391c65040d780ce09b406b812100a605c60338091075609b40be81a506d6280c5db81a3056e2d82090c091075605f4501897281af019c02980d70392299206bc067024209b40be809100a60094370876701ae362c20b8dcb0a9a35f47f381710906328a012c27302fa0a0c04885a9074607d40128ed5184e0a1c4ef8cc2850f09cc1418025012207d40be85590a9a2edca0d8d8a8507099c6bd809104f31aa41d18be284e7099c1368b2700ce09b41338ed5184a4a2c0298d9084db4ec40314025804a0242133c091046b1b2c34e8d3a839b08d415f4181827605fe1d7881682bb466473f8bb081af02441cf8d2c8123019c0ae8183012206740cf8a31023a249c588409180ce05740c1809102fa16d479b8d4b04ce050c6cd8583116620ec76a8d1501ae1abca9780bf036a1e9489840d780ce057492c8cdf0b6a353c048817d02fe2e7ca608d550b22515c06b417f80ce352c048817d0b6a3cdc13381430b0622cc41d88b508e2366c6a785a30b2205745198a2f02a211549be80bf195e345428d81cd26321e0c212849f0d5e354c0c0817f28ae35549e787d32809099e033815d04ce2e7c22a80d31621099e033809102fa16d46a7859102ba496466f94c11aaa27c406b415d80ce2c44033809102fa303c0298d55146628bc0108515173e353c2d48137233222cc45a91eb10fa05746a982671a2a4a0c6a58a2519be1a6c65783b9232a58a40d6858702f205ec44880c3092a123c20685030f9644547d387e506724f12133c067012205f40298d550a2a353c8cc88b323d600844568b9e82bb019c048817d181e014c6aa85151a9e466445991eb00422e7c51e8067012205f460780531aaa28c451c81430a2a353c8cc88b3107619046a586af1b360fa206bc0671a9602440be8d530b6a3cdc06b88b524a23b5449c4091a516019c6a58091181e00645cf80db1aa902460338b1100ce4e9422d8a3104e500968ff817d047209641338025185a0572012c51506e616dc1d7813b01223fd41a5874d0c821ed451c86bf0d82050c35287250d3e1dcc3ba854b0662170c47783e3116647ac41f919d28ca20b4064817b16e632f44ea8015004a0922048c06704da19ac1b28091034509b61d78147159a04241588ae084cf27b423f800515e509660e486e083eb3b541a5875900a205f402e826717e62f941568ab7075a155c1958b530ece308439787dc82fb05f412c8c2282fb05f40fa426780ce489402687c884b3019c13382591aa1099e033817d1a52354465f928319e62c940108bb31daa308c6bc81ab82720cd41d68a4082fb019c0d58c231aa2096459280671aa20e7c3c181ab1846)) (q (ReplayFast.packedGroup 6 0x21643a3883311be00241538b2f03b21a6c56a86e30d0e1cccb61425b83f20f2c1a5827d04720384087937d028e0cd408681310352154c3cc8ae8847308e4126c085001107e608781f9049a051a06ac0d528ad0936124810d270a060c0ce85910b6a06a4a6080091daa24ac582824d13e2515c58380d58d5e006c06a424da70a3b545828add050a2c320fcc10f26fa40e49db81a9074a1534091953d0b1e024c00483370e8e1cbc0fc8bc9160a1324266867b004a23445864093aa7a163409f857313b2024c0b6410fa4b2248c083824d0a2a06a492c810f04720e6457d91991172237c5008885079602b457a410fa4b22bec1268aef0a2a06a4a49814704b628041cc8553073e23f43939199117e21747788adb13c6043a12dc399073e466445f885d245a2b6a126c00924b2091c57d91c7116a49441cc8183258206a41758ed515dd091e0c181a5258201720b3c02503522cbcb7f8fa2820f4a2c123409382ce00d422a8d97027e1d341b78107012508ae09b8559067e58520efc429004901ce3ac81df24b201ca0efc05124b22afa039c073045502160ef814703121d6496092831daa06a404294c11dc208ae028805c83bf06243ac801926fa49840d492632506163c4d480850e8e0cdc40084d115721cbc20595a317820f1c01288d1158102ae02880aa82af48c491c83de80e7018c0398ac107165abc0974073801216f400180510719017600481a900ba4e940868895112e2404123834b07d20bac495405d8032051c004838b123206a4397807302ae537c16992831562467c474883f00ba2aba0abc14707160d0c0318ab3155e0ea4115412f8106055c0ef812f0d362ae4123c07304f9077e1cf8763156504be2b084f90b66018c7f68481025e2acc0c19202825f04bc0abc763123104be0048019028e0d0c031807304fa2abc57e83a92d3e5bea041c051001101ce0398009025e055c1d280830792077a115cab315fa0e7c45382ea83bf002400c8147068616f40ef8ab3155e097c55c40838106055a0efc0030a1e2c12041c3a50b7a020c0d481df08022aba0efc72f0032051c2af85bd056a077c3ee8ab083bf1cbc001828d15e9020e2de8fcf0e8e00640a383430abe018c2de969b0e4e220c0418afc82af00640a380631582143c58681892956280457581df051904be00c8147001201cc1a18063079a0f2c09781a902ae28048ec8b0c82af04bc0d493a5021a0f2c1e68019028e00240398343074a055a0cdc569004904be9d2845b0b6613e42b095850f3e1e8c8c8812e82af2254a8a889d110a2bbc42e839f07b901ce00c8147001201cc9d28183079a04341cc833d04fd020e15a840080a7496c0124009876e002403183010032051c0298157161e020c1e68ac315da04dc92791eb10a629c2041c157161e002400c814700c6256c1db827d1586020c79d4157a506014e004895b00a6055c1e5827c82af0edc004806306022bfc0298aed075a020c00c814702720cd42d98ac307f64c2c225885510ae15f42c38589167621f492892c5033602cc599869b092a1e4c24b84cb0e4e1024012969b243e06a4034850302ad066e4618bb9021a4a640d4405395fe2c3c1db83a7001200640a3833500c60c04576825f166500261bd8b47168a0edc0cd800915fe014c5879385028e096c9db84552d2e2bb41bf82470f461e7c164824d000e08ac089425b80a62c3c3c1800915fe066c5a283b71586511c1da836b1022096c9288d3680a70edc5a2800915fe014c0a3941b03524df45619199075e4eec45a858924a22262029c3b7168a066c0048aff1cfe22fc42e805315d900260cd837b168e0e740048b0e873b0e741db8b451cfe22fc42e899915d90e760cd837b168e2d141db81471dda2b0c00489bd161d0026912800908910dee365831f03363fca156c6690f6a23943a6856f0d02006c39c837b0bc6235a123c39d048e0ab484b43e587460f92146c3b90e8e0cf42af8137233e220c47491eb107e06b41468992893b1d3436286c709371a9432c4301a5162d1a170c2e10601081638994190ea5019e03382048927019c28c416f80ce05ba02ac06700a90b1e03382c6851f019c14740e380ce038a149c067052510be033842e87d7019c1f5435f80ce0d7a144c06705110ff603383fc87e3019c1f8415f80ce057a245c0670fcd120e03389ae88ff019c2df447980ce26aa23bc06724f9108e03384228347019c0d1447580ce3cda236c0671d19117e0338e7a889b019c5c5443580ce578a212c06716d510860338b38883f019c255441580ce4d72041c0670105036e03380da881b019c63443ff80ce29221fcc06714990fa6033893287cf019c52842c980ce0b221f1c06718c50f860338d5687af019c60843d180ce357a1e7c06719c10f060338d5c877f019c6ad43bb80ce28da1dbc06716390e660338af0872f019c580438f80ce2c621c6c06716250e2e0338ab4870f019c565438580ce2c6a1bcc0671acd0dde0338d6086e3019c6b2436380ce32ca1b0c06718c90d760338d18869b019c609434980ce2c5219dc0671ac50cbe0338d1a8657019c5d2432980ce35a2193c0671ad90c7e03387c88633019c635431580ce2f4a188c06718cd0c360338ba08607019c5d342f780ce2d7a174c0671a410b960338c5285ab019c66842cf80ce345a166c067171d) (q (ReplayFast.packedGroup 6 0xcac18687e90816000202ec07300fa554c1388fe71c7600a402e82f505de186c0b580631faa3f345368b4b282e0414a8687f7004a0b5c2208f95043e3faa02ed55300b901f67b182711ec101d602e8ffd1c8640247e88f5d098a218a02ec27100b901ce7dd8fc500e60bd43c8803280e73f1471b8f5f1f76554c0b581191f722d2c64180df05de186c7db8a6d016e0414a8687f7004a0b5c70e821f0375019eb07819880cb09c472e4063ab6a09c4969405d936e320a026c4671a1e009200dc3c51b91005627180248023060c05d8ed52c1e00440e281c3039a4b040ed82bf045e00547f68c85129a03c407a80e70f8e0974375853b0a8a06d4b6887a5096e0da404f824317be19fc318401180223b54b078c3510161f5c4f080b90176240c073804d124e060c9ef8969003647da026c94b0d521becb11806a803729cc3548dd30df621a2008c0b90176240c07380d313c2249c3eb8c3510163b54b0785f5062e01b453986a92c4628544b789692a1a1214012801100ca01d4033843f1c5d00560e181c7045e1b62004c2c923e23b3407a80f108ce00940048015087e3fea00ac2c91d9a03d47ff400985923b340788e40800f01cc0268093000e2ac4041800900e6001c0498ab100fa4a2c57d8e7f116620ec00a8a0100ba12642c389230c8230b400d86af15ee14a4012405d80e6001c9458015140200241d283c2802b01cc0038afb009a024c5588c9700fa39fc45a92510b5200240c480730126001c558962915ea1a6c3c9872700c500260398093000e2ac403e804d15de143c94b800923d622cc73f928b15f5001e026800701060174003807d009a0cd4051928b2dfa2c2c00a8f3c80bb017479e807d009a001c02e928b06e6028c00a808e80bb09340264007810a3f8c042878901262464280805d157e001c55c808d158230b406a8aba811b024c03e850100ba013455f8e7f117e217419a8525155d0176945805c810b01f4026809315664e1455f928b0119018e03e92c100c501f60a3807d012e002203ec07d009a024c02880c9010a2aca064c073012601340288ab10e8e0cdc3c1839f138625dc47b4097809a096404b40ab9db247f4a834097a87e598401a858b07461aa45b2407d8126006455f807315f601f4004825901c20604026407d812600644d4406380c60e8c0264015866a0ebc2a985bb277646640849181049200540bd88b3108a47ac064807c811f013459781ab15d1018e0d48063011e154c2d6804d012e4a2c041409780e6013457d89c715b5023e09b85ad009a0ebc8e4833502ae2884397869b00124a2c5974063826e05442d68073009a023c03191c9061e1cbc004928b01c23bc41f8406380e6280403183f115f63bc4003408f82a201cc0268343066a0aac0048ef1140101ce039804d015614541a89277028e043c04780971faa0cfc56a921102cd025e08780ab012e0132047c0ab021e01340478097873e4a0c585408f811e1c9c0399277028e024c055810f157e04dc28a81a90b5a0d440268fd51c7605547ee8893250647ac9278b0a811f1c9c0399277028e024c055810f157e04dc4a78515035216b463d874f009a01a401a9291021a066409280e1012e04f40ce858d011e015c91b801f014a0e8c5b28703022d025e01a807324ee043c1a88c7b015601342b7876d012e368c7f981d7073e0b6c58541258156043c365804d04f22cba01ac12d006a0662087d28b00e502ae02683a3009a01cc28a81a9233222cc8f59277028e02ac94b85a90a9a4a0c7f987b5161a271c56e40ab809a01cc28a81a9233222fc42e928301262acc1cf8ff30f6a2b045388aae80e701340048073000f013400480510126021455987830156155c2de8ff3247e328c18f87270e5e1a5c0d48f2d000d02360318009009a0d0c049808d161a5bf4560408d810604bc02e404d81260e2c1f4838d011a12ec02683b725160e3c23c84bf05ba0d22026c38d000616f425f847909060d241448429009a234436183970b2a166c9b5880f074a280c0a3408d871a024c1c5808d0012000c00485572afa22d42de815f0512024c1c585af07d24a0c1cb895503520494087408d871a16bc945838f011a0e6428a928303520e5c0ec835b1e620e120ecc09307164a0c1cb928b071e043e0a388e105650236945838f0e9a0e342d7809307160c1428a81a90a9a52fc45a864f011a0434091946d0a12051c012872703b24452056c7810e562242046d28b060a0a241c78515035252fc45c88df071a0e1434d83fd0e9a024c1c586a9056609541af83b921f21b9c27793e30c6a02b41b284af011a27240a38107ac522242056cdeb05660c1474c83868127043c182809307d2041c144847901260fa4083838f021e0c14144815f076e14540d494bf1172237c1fe838d015a0e841cb40ad87d2041c1448385071e0f2c056835f056507661988293241e0e1a049c0932516091a049c10f03f207640498b0b1d220e7c1d3810d024627140a34093a74a2c2c0ee81472072024c0d48839001107761cf83a7060a054419a813903ba00243a389c303524c4448b88530e4e20fc4f2831283bb4e941cf894f03ba1ed48918365055a2f120eec39f01c2210ca8e8b2e83b3096c59f83cb069609f411c847f0d5e07e4070810f26fa051c19a82450cc60b4c1718ae90ce60eb429281dd10a6) (ReplayFast.packedGroup 6 0x27c014804d045a29ca014c4bb00660aa40e580230d2e0124140882f11b638ec0418ee90096009c788802901de3aec0428f15011e1104101806f0fca208caf386e2809300cc71d80830046012414780270066013430b825501de3d3c7a88f4323fa115c2038f4505323d52024ce3b0046185c041802700920214026805f08ae3e5403182a3052e42da031c8c915ad017e0138096809356e4011ce3b0106009c05480331fda013402f8ff3012e01247889081228e0954101804b004603bc464824b1e9e0a848a487a52275012612a80ef0092103c43587ed00c63d447a182031b25018e207886b0fda4f140f7828a809300a475d8f151dd2012410182d104960a8478c87a51e1d017e01380a9009a00cc37c870d1fda020c71d806300be452c8aa8f1b210e45740f981e0815300cc0078085851e00ca041c03323f62d940198219004e0a2c3158705009900de0f78219006d010605291cc804f001c013803301060b148f88085008203d403a8e0701821b6438780a50c1e0d540ba40858066020c16291f1004e0c2c2908709017a02a40c28084817b020c01982c523e2009c18594b3041608343a040a990be365420e40838106010402281988107020c20b8083004e3fb401982a9280e3fcc18f856f084210746418b552d9e4ce430c83310179020e0198c3f0d5a02a47f940278106009c5ab40bd9fe6485418f40ab8ede08fa04fc2550065020e01397450331009e01980270d521c1437f8344804f30c4019842d0856114422786a90e06009c0f482c5000d00ce05580830066588c27c8c3100821aa415f80bd013e0d1437d866d2c1a01b204fc083015600cc04f8c30817b18541aa842d0cce268a05bc469004900ce05586a9000e02ac0418033004a138c32a912f016e5434026921d00d902de026950d2c1902ae0418dcd23ee0b64000820b032e0bb42484083810611ea054c515063d020e27986a90152001c04180ab09c6009403687ff006502ae07e94190e2d020e05480070e02020a054c60b0d16001caea80fd0dfa1a9a051c29d08ee589438286f91852421c8ae86d9004a0a8c05284d501ba3d5a00bc017010a001c38684e300ea08f43ff8025012f38ec7f584411fcd023e788872d1e29021600b87010e1a11ea041c0fd2baa081200bc017000e040c03a8241047a0df40264017802e001a013c027004a455474e844322a1018e8aa8e9d0406421a013c433009a1b2c00382c523e2455482c8e9d004e421a01bc037000d017e21987ff185100de00782c5006e1c3407a870509c6148401291f1185100de162800f0d9601348f8801722aa3a74843915120b2110c013c5ff004e261200bc2c5009a47c436580750dee1c0c18583ed132e082c00b920d0332067c2ed804506a9005e7f681690bf2007400b84430646008c4c2401d9cc23a6c74a8c791c59003e3848ff2800b06640028037001e047400e8096801f001c042800e80b71ccc25c400f81fe02a40cc81230262017c0028069011e04340cf858d0b46003c4e784e300b60d4c03186390f461212031c45f01c6042c7d3826680b7066404187b5001f03fc25d8199024604c402f8005006e083404784110156028c02d87750e9a1de429b95050ade003c02c84e709721b143d28639016e3b640d9869700c502deadb9621086e1d4a02dc461031e025427392a300b612e43148ed88157023c09040a98332048c02f8005006e023c0c58183120606c47b3896d0a76151c07f846109c604843bc80a38e720be40554005800a02440c58199039e001a002c0050122062c0cc811d025a03340034005800a017e0cc82f304d5001602f8199000a03240698ed905f23f7c7f087911fa90016002819880bf017c0514005825a001404884f3031602a412995db016e0bb476c405f819e02f40cc8331025a048c08e8131000a0244047818b0192284402f80d31db2554c00380cd1db20be40488e45074a02fc10880d507b23fcc7f68ec71fce1e9424681451879035620682f707c60d8418a81530a3e06b2069d5d50121033e0cc8091014603245088c35000d02f671b8331000a024405180bd1f2207fc06483891f6e0c241e4802c81930664a8382ed037102f60cc805f03ca284419081b8814706640518090816f086c20a878681475a5c04b409f89c6001a002c199000a025e3a986372a0d024e0818006800b06640968091031602a4508852d000a0bb4135406380c60c62002c0070122017c1928d59000a107c7eb86051f2d024607c8006811f50d4042c189030e0664a88890f0c6e07541f987528107427431b84a080eb01d4042808d0106071c22980f31fd202e405d959d03aa47c47f6861b1fce01742238487004a052403d8a15136d02363388974810b01d404289752b3a2d92042c075010602141a082d8810b071c067804d09da30c2041d60d12ea0b6437d860b23f901f685783831e8901d607a80f1017602e41458dcd0e061c245b28175009a33eca644073824605ac033c00d06820b9c40292e880c700941f1840d0622197c23a8ff527f101767f48fe7087a3faa019c0d9012100060cc890f014a082c0ce80bd0b6a554c033837300e601f402e8ffd000200cc281807507120b9c31c816b00c60caa03ac07d2aa60bfc11880748003390caa98ffd00523fb403e82f505de05ac0318fdf1fa2505c1ec82110ffa)))) (q (q (ReplayFast.packedGroup 6 0x3840518335018a01d420940a3800e026c1d1809729c247242aa81710189027e04f8069012d027e73f855902720cd4406409b853e09e461540978746003a04ac6cb063d023e337802481131b0435f86a505bd021e01284e1000d021626f80248107021c003407d8216001a03ac31f00430084003407181fa001a035c5c701d209bc12b8ef280cf58640354063967a10f42218e7280bf431485f843f1ced005e233802500be018c00b8e8280c710f42218e8080bf119c01290f71d0a10fc878405b84d23e0a02acf8704d23f0a027c43d1f7d01367c282691f81012e3b580aa80933ac42209174806f00dc024818d21bd012601b818d04f643ca023c4410da9010e1648009051500de77d8f1d04e23c42014c35107922d043ab922508920b6c944831f0d220d440f191a5093623fa008c011186a08340cc80290012062c50a80cb24ea03fc2a38cf908f500a60088199186a010c06580370022010c0cc8c35142230d40088043019600a40cc4043a4b2060c008819f0b6a50d40cc841123a24e840da853b0a8a151c02580470d520a2c021804906160c7c3d2819506ca199417e84390ed60134231898d0a21010e0258047051647442a3853b002206640c1943505f2010c11682290ef20c7a014c0290615013607b80708097060c0da91d10a8a004420884b90f4a0124021c0110332070c0218d8d0161011e0c18011286a59ec02340498d521482023c0110009009e1d18026807b15c40124033844e1ea2017c59b0d8214dc5d1805b03ea0832009c7750e72004c35f88d6804f0e84165400b86ce0e52004c00b0e0600bc3fd802f00161c0c38686f7058a012c8fd8009001e3fb407595ff0bb6093c04d8fef094a3e542ea8f2e801300bc005870d0e06002425290008013012c8fd82c5007a00bc005870d0e121bdc3818009004a011c23381d501d6176c127809b004e00cc76784891ff900ce13d8032804f00f4005870d0e12119c0448069058a012cb0f8047038e01ec0c98049005e009cab581990b4604341d183d7077e3e9c1864049805e50d2019cec11d6a17547684009809647eca59800b0e0600f438687090dee0b14019800904f646148b88049211e122407584b508363d6a019c433058a012c017800b0e0600f4221843d006657fc2ed824f2cc225b2025c02f068e002a01ec00b0e0600bc1628540805f002c38687090dee1c0c16280e700ea00f402581c72c1e53242ed802e8097002c38182c50dee1c2438680e700ea00f48f89272807b124c0598467004a01340258341007a0022026c49308ce0094059804f0682002459e82650099013e23380251452013413b8458809b1b948b6404b8096110c21e8e5304ee3a92025c04904ee417c8348e5507063cfa024cead087e45c201ec443087a3a941328e72805f02ec0c4943b083a0d54017819c806738a413d8ea48017002c0e3834b03b600ca005c2c5001615e47558a730a4d002e01382c5007a22843a6804d2bf61afc36080130d4a275c3b9804905ce0bcc46681d3009602e408f800a809700f445080270e9a013435f86c10026405c024c0270e9a013437680c0807b0b1401e804b2cc2122c024404b807a012a026d33704361ec2025c22314850126162966105060fac89185e71efa079c0b086ed0dfe1c14aea827514d6026c7838f051d723c2c0fb804e807b0b1401e80490916012c6e8834103d5012e16291f10066259437f87052b3a30ec300846707360a540124049858a59842498072807b0b1414180672cc100ce00780f1025630ecaca4027986a00440cc8027019600cc01bc1c3142900ce01980270022066461a8a11061500ce01380cb0022066461a8029845e2852013c2c5005229cc0134029858a47440a585470a7600440cc80290e1a1484179839100aa07aa014c011058a474407d8455186a06644c48095095a151429d91f10be1009e008870501f603ac07887050e060b14013853b0a8a04fcaca868b02c225b423986aa804f5a24291402386a20e945a087f1021a0b1c28a874f0046302c6038c090a9a16948cc801d116e22fc2048875258a21740138bd1128a0cfc7958791103a056c0128069026a15bc95d832d0c5e195c27d8df6804f145490889d080470d441d28b410fe20ea41d58beb17da23c45f3401d8b4a500a00bd0ef088243da007c0270066008c0079641009a03d412a8033001e008c0139641009a03d401b82c8801f00cc011800f244e005c3798b650c16481200bc0330046003c013804d01ea1be412a400f802e00cc0118027001e013407a82c900920884a64960f0bc6162cb12803d03da0b6c17d40178066008c013800f009a03d405182550066008c013804d01ea0b240f78029002e0eca007c033003a003c12a401d8066008c07380f50092017c0f782252c323fb4025801d1d361b3c74a404b809200cc01180f500be532433e96191fda08940f780e7004e3fbc02591451e9e4204367862480bf01d47f9404b9fda039c07a8fe907063cba024c04900521aa2024cf7f004600cc7f6836904c242e402480f5053901267f682610066009c011825d21720134858870900fa039c12a4023804601243544023804612b2024c023006600a4024870d0a41012601180290066009c29f804c8053009c02480328047009c01980230052012638286ff009900a601180270066) (q (ReplayFast.packedGroup 6 0x33740298085005e337403ec26d013d014e04c8012805f00bc6568053002200bc6068085195a0ec403e810d002604dc69a8a2b004e5c348b584c30ab227ec45988b502b20cfc69e91eb0c9e01a462f81ad18f604c409680bf1a864bd40ef80b1029a04a4259407d805e32b4044802700a7014c03e802080a700440178c0d010a0ec40098d3510f2014c51a8d3c811300440178c0d010a0ec400981371a6a169c4fd95511a7a22cc8f581ad017e01f4ba680210d86039c25a402f810a01440098085002200bc013855f18ba22fc42e834307ca2f82017c07d004200440428051180621e460287bb00a600bc50291f9017e1abc06c80ec805f221c327861d005e301a042c08500220a42042c2cf05d201f401080c3004e471c45a864f01120664059887d0b521a8404280e705d201f401080c3004e16a48e388b510fa193c044819901661a8404286c30012004c09b88b323d6035c26480c5019601343938f2c81af06940ef80f3096202fc2cd842f035902161ae816f26a5014e2d987bb010a014a061c5bd01ae03bc148407d80fa030c07a80511a6903de2d9808681eb03d4061407d81861b2c03e40c385d2004414880c301df000c16740c380260ba42af801105221b2c2de85a9063e170c45a864f0112030c0ce85910b6a108c167832f084a041a061c1770b3e108c24c4089821a2254098832e807700ec06040878336021a017c0d91cc5004e0618b9301de0b340288b9d059a03e404f8b7d0e9e069401380f7004225ac3da808905be2dbc44794570e6a1ce41a889fb00261dec0178b9481f303dc01085bd01ae2d3c5c9800325162e7207bc2cd172603d6365827881e7077c05884b681df00445a740eb8a2a3162023d1991172237c2a6815527f623544e48791008e028a00ac0152516009a00ac0eb002a008416080c3059a004414881370a2a0cbc2a985bd0b4a170c45988b523d620ec43e81a70b0e57441ae80ef097602c47c982ce81d70054160801105221454063835d01d6009c010832f233222d407780b1059e1a6c32f40ef804e008420286a906ae0b3a00ac2c100220a4428a832f01860b341618ad3004e16b4aa888b323d620ec00a80ef2192031c16e835c81df0e94088841e802b039c00a82cf13060d72075c5b30ad603942e540e9802a050a070c0150041030e00c80272cc202e405d80e1018601dc07480d3057e01fc00f8c7b018a027c66e8cd52822335a070d661017602e40918019004e50fc00781db00fe209c01e8097018b0cbc167842509e9030e0e49661010201dc08d80b9003d027e1d1809e807b00f4074816c813f004401380c3018a027c5a740c58186031401391c909a62e72061c0c501860f5403f40c58a2a030e00880c3066e009c0708c07143203146a183af0dc2083c01040e186660cdc19a8331004e16942a680e1075e4eec8cc8589116a193c4e680eb004203bc12c812318be020c0b540ef96ba068c5ce40eb804e204c64e86d109d63f92070cb4f17a2020c08940c3804e030c50c83f724e1030e0618011004e031423e9270818b009c5cb91c9180d030e00880c308fa49c401340c3804e00442d48c0700a20ebc09d8fd51fca3fcc6a18a210ee213ac3708feb0d9a0082013c011004e030c6a3402798b60b2c0628b99067e0044604813701c2009c66c83af148234c2013cc5b059603145cc833f06a2009c7ea40c5818a03860088d46818b096416582791a61030e0618cd90022287c1658027001e020c5cc81a30131030e0088c0901862e6409b82cb143e5ccc40b81a30041030e1ac85730106520a05ac079003d026e0ef84b6810f021c2e54099804201f409c817e80fb004413c8c0280eb023c012c0a303be0092037c0252d9e02f2010c011013601d4010807d04e5008601080eb01c201d42d4809b018a554445991eb00de2804014823b28b20ada037c075056e01d4062809b01d6038428a82510b52554445a887d116647ac8ca858700de028c1e084c908161084247406f80ea031428a8251013204340374099813603ac07080750b520314aa888b50c9e145412888b7258a04dc2ac874d02b64bec19883390e4e1de418c808f28da0f02037c09b01d6038403a85a92aa222cc8f583b92192030c05f882d06e246540bd81790b0e58a404c823b031222dc96288b524a221f409b83ff07f20f04210879301de02cc05a81a10f96163c3f2806f0a06123c25d84c901e3077c259406f8ab2056ca368159067201ba077c559092a125c25d84c90812140c0ef93e7017903ae03a928b04e601f404d40078202001a058c0b1000d005600a80068117022c003407b80f6001a074c171000d039e26e800681cb136c00340e381de001a06ec0f5000d0366272800681ab03dc00340d381e2001a068c0f3000d01e603c8006819f039400340cd81a2001a05dc0bb000d02e605c800680ef01dc00340818102001a008c011000d00260048006819716bc7ac405580aa3faa026c04d1fd103262da83f4803b153400e408d811a13ca060c433082d00962358024817b119401240b189ae0092055c66d0049022e045802480f701ec01240a98ac60092051c56f004901d604d807d014601d4500809b00fa02a418f922511363522054c0e10042031403a8a01013639fc45991eb252e4a0c13c8d3280eb026c03e807501474a2c13c8da080eb) (ReplayFast.packedGroup 6 0x1b401682bf0076374c04080710126001c03180bb2c46212c30a83450a6202a4355867700c206f4064403b80660b62016c02d00430084044886c805b00cc01680d1006900b60358033074202940118035001200b405c80cf00760f8c2068435099201f404d403b80660afc045805d0076013a035c0330071003601982bf2cc202e405d800d00d6020c03b801f011a02aa035c033057e01fcb30962300d601b406f808100c501ae0898a72801b598405d80b900660afc035808300ee007c16c800d015501aeb308033022601cc16c405f9fe63f2c12b82711f6a575c809401780be005c15e405f806600d400b801107ae017c186836d0141017e03580cd012200cc15f807f00be0d3c4a5405f817601e40418077001a017a03cc11300e500d623d84f32bae09aa00bc0170122033200bc01100660334044809f002e01e40409619006901e60668017006611ec035c0c50141005e01991f70022022404f8033010201c401a8975017629cc63d8016806b00d4264806a802f0afc05c83bd003e01e400b40cd8eae00cc15f806d0af20c5c30b80cc806b00d4002409f813e0a92033c4c90011018e033806281af0204038801680a3014400b405d80ba039a04fc3bf0006099a035c06b037e575c0db408d811a027c06b82d881b31b2caf8402181b20082009c49d002500a600986cb005100361b9800c81cf08cc01040df82fa008206bc373029d03362638020818b0dccb0740c38696004a05fc1c1002502f63658420816b55ac00940ab8322004a052d6af002502869418012813f0dcc90d40998f12004a048c7b5004102263dd8020810b1c1c01040818e02008203ec6c3004101ee335802080e31bec010404d8312004a005c00b0099018e03895d5002d017e21d801280a358648f68026802f003c00b825700a1013e0278fc280bb01e450a405b8862033425940599772004a02ac0450a1a0302029c805002501460a1806300bd002e0a08077001501361b3811b003e049c040816a807300b47dd40358116024a004c0090072100c0d786a8801300d400488150d9600d425295b920010026010804d00123f02026c2a9005900d601a8039805a3f0201ad227200658648008a272c823ffc366803380120082017c0ab004100b6019802d006a00bc23d91f70036022c003820b0002065c6cc402f805a00cc01a804d2bae00bc27980ab0116001c07480a1077900d64ba826b05b21a2c35486ab015618540458066806700b4026803512ea0b6434586a90d5619840194035809a00b401c847b006a00fc0e8841880730134aeb861709e600fc20c805104ae00e2028cfa9087a10fc7d696011c6901367f4804d04e2095c80095d71f5500d601a827100730174b00800e806b24847fe9601087e390a017c617004247f436d86d71fde095c7d8402d805a25d416c868b0d5600b402682d9005e182c019c61500aa017421e805a805f00b400280b901760afc4ba82d90d52486c345817d0d56184c30a814300f6007c50a82e0805b00141a0808c8047008c0f7808c8057112400940238056008c0f7960d000900ae01182d90d1605f4951402383de00b40158035040e01f43238023007201640e2894b1db2029400f84ff060e014a011c051006a081c015807d0c8e00b40198035005601f4323802f004501f60fe81f11f0d01460b98035805a07bc01a80512b3a185c0468517043a0242028c035005a07bc179808d0c5a11ec01380d1000100d6015802d006a014413881bb03fa4022028c0510c2e0872028c051042a0822028cf9b03f6390201acf9503fa3faa015c02d1f8600d44cf8f9103ee3dec17a8fc903de014403e959d1d8a0bcc1738f5f1f6e551c082802b10c620f43ec81150a021f8c06f407d83ee3dec17a8fc9254e3eea01acdc9005a07bc0178035063a008c028820700b20c1c0b980539db2059401340518682001201acfbb005a07bcafa95f9040e0244ace82f51fa500be01681ef06360b9cafa8206805b07bc471802d2b3a0012016c02d1f863ee410b8e3703de08047c88059060e009c0688004805b00b41388fdf04264022013c6d3004d00b67ea82131fd5009e389802080470dd41c98012802b077c05880bc802700d401681ef000a066408682a900fa0044029802f002605449458015004e0cfc0288bef180e466446a88bf0e4e008c9974051802600b419f8035033204340f78005055201f41158427076216946534035805e00d401681ef01a6023490d814f05b100b6016801100a6022405c80bb00a20a444ca8bef18f602d404b4051811202ec05c8051004e004c042855d005e14547fa85c3116a49441b28053013e043465280991f5e02fc03c80d3003e31ec16a8cd507a658a448840bf806a00ba04cc099005d027e0288027002600bc28a8ff5013d02260288027002602142ae802f0a2a3fd42e188b50c9e06640868089013f3e9c04cc069006902260088c0725ea300a042c02f011600d604b8014805b00bc07589b900a600b43a78051004e169463d8515002600445e8808500d200d47d380a3021a06640688c5700764b3a042c09705c900d60348035027a3e9c0868199033a02e42c683ee80fb1454017405380a2027c00a802e80a34a2c017c085005e0144044402f810a014c03e802f0131014e0178053013300445f7405380a60212044c085005e))) (q (ReplayFast.packedGroup 5 0x22d432780330006003c15480dd01c602d420881990b1a16d4086805525ea00e4033801700ca1abc31a8049062200ac25c83650a6e151421892152aca0be4025400f800e02642d38a0d1172237c45a887d00660134007806300da005c0c6804f092a0aec2378740801f001c2d38a0d116a21f4019800300c6003c0368019031a013c13482f119160aec72b84090b6a15941c04019800e169c50688b911be22d443e8e870032322c05980b500aa066200ec08f0116009200cc00700663a1c3a480168007001c00185bd0041000e0038019000600b200cc01f005a16f40d28019089a0f9c01180f701ca1ab400e8089000e00d401c8023021a111403b846f016604b4072943500b6199a016c0070042004400382b100320a1c016801d00c203da011c023003e00b609880888047007c2de80110032113400e802d00460d32016c007003e16f400183790047001c04480f7021a01e200fc021000d0076003832701b60a6a003c00d077602441e78071000e0074186801900fe598409180ab077e052470c80bb0172007c005814107a200f43a3872f00bd0076038800701220f3c05281491c3200741df85b3010e0224945810d07a21d1c01780850a25007600e8071000e02940a4803b01220f3ca608fdf07a20d941f180430045007602c803b00e202441e7846d067a0f4494583bf003a0434a9d808b01a200b4800401d81220f3c19e83d100e2001c0528e19029200441eb95511f4e00744598409008d01660388007009a00441eb8059029238640cc9435021a0efc00e93a9084e3e9caa8840907a222cc023d1eb057a01a41988091079e00441eb874d00e200ec7f6882d009e0f84023802d01460052048c0a1011b01c400340898b660674038800700990216393872f2d360522010c021007201c4809402581620092018c87d0072032c01882f0808b0114060408186563e9c14d40078e6e001a03ec0d9000d011e0238006805300a4003407b815a001a03cc15d000d01de4b1800680e724140034071991a001a036c65f000d01ae4e4800680cf1fcc0034065a46a001a031c0bd000d018643f800680bf4f24003405daa3e001a028c50b000d013e157800680771a7400340398d36001a01ac4cb000d00ce2668006805f18fc003402d899e001a010c095000d005e3738006801b08d4003c033006a001c04b803301a20e8c01c4007800e00b400783a10149001e003802d0066554c01d804f001a0384042800f00ca3872006c00d005a008400395530022005c01980930172014431a960d00f600bc04f85b700ce0f3c18681491d260f42027c03300bd00eeaa980332bae035c02f40078066) (q (ReplayFast.packedGroup 4 0x9c05b82ef013a014c05f400f800e01c4879840b01460b6439c81d107223ce2002c00503310026003800100064a2c01c8008800b001c0008003251600e4002833b0572013c004c00900220a92004c007018e0142002c007023a04b4086800100064a2c01c80711fda00a411b851506520ae4027800504c609d400882a507720024205804522ca430401b9061032a47ec179910f21160c24894400980e2028c0ef80b100de058c045967f008613f2002c00700e23bfc03b801d0085000603880070006001405180330b4e1d6400094bf116a22e443e88df001e02cc0318fed05e21254204846f08e200541b1807b019600243a6804f00620b6403582f31ed900560588015019e03c2007c007000200cca5f88b50c9e15340cc810d08ba1c9c0018005014611ec25682f305da1d341ed887b2429002600380030e9a018c7f68005014600cc154806b06ca010a000c007002200140198073001222cc058883b001e034406e91f700360b6402080af10320002007c007016a16d414d837700ba0aea002c0070066169c001800f00d2004404c80c30e9a005c00c800901a203540cc8005021a020c0404019800e169c50688b500c601b200bc04d000613e42da85650e8202d40ce8057014e04ca007c0070066002400385bd00fa169c50688b911be) (ReplayFast.packedGroup 2 0x6808d000e0004001928b0072145419480c300e2001405982b9009e002419d800f0086037405c80d306ca002c18195b5021a01dc03a400f800e0004001928b0572013c004833b000a01c401c851506521d3406182d91bd6554c01f90f30816028c0ef800f03aa0d940478013242a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37628 : (runProg 6 (evenMask 217) (s37628,get4 s37628 0) p37628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h78 h80 h87 h90 h94 h102 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s37628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R (R Z7384 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z998,Z4498,Z998,Z998⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5259,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6590 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z178,Z3675,(R Z7532 u94 94),Z178⟩,⟨(R u22 Z1121 22),Z4674,(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨Z1946,Z5397,Z1946,Z1946⟩,⟨(R u49 Z2688 49),Z6822,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3876,Z7679,(R Z404 u80 80)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4849 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2155,(R Z5684 u102 102),Z2155,Z2155⟩,⟨Z2880,(R Z6981 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u45 Z638 45),Z4102,(R Z7839 u64 64),(R u45 Z638 45)⟩,⟨Z1474,Z4993,Z1474,Z1474⟩,⟨(R u45 Z2306 45),Z5797,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z7299 u16 16) u80 80),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7407,Z35⟩,⟨Z1020,Z4535,Z1020,Z1020⟩,⟨(R u43 Z1789 43),Z5279,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2578 49),(R Z6710 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R Z7577 u64 64),(R u65 Z221 65)⟩,⟨Z1165,(R (R Z4743 u8 8) u102 102),Z1165,Z1165⟩,⟨Z2017,(R Z5533 u87 87),Z2017,Z2017⟩,⟨(R u62 (R u22 Z2754 22) 62),Z6858,(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z3996 u8 8) u87 87),(R Z7739 u94 94),(R u78 Z496 78)⟩,⟨Z1397,(R Z4869 u8 8),Z1397,Z1397⟩,⟨(R u43 Z2213 43),Z5714,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),Z7023,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4224 u102 102),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u62 (R u22 Z1528 22) 62),(R Z5013 u102 102),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z5832 u102 102),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u127 Z3242 127),(R (R Z7321 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3574,Z7430,(R u65 Z68 65)⟩,⟨Z1040,Z4569,Z1040,Z1040⟩,⟨Z1853,(R Z5336 u87 87),Z1853,Z1853⟩,⟨Z2646,(R (R Z6774 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨Z315,Z3765,Z7614,Z315⟩,⟨Z1244,(R Z4780 u8 8),Z1244,Z1244⟩,⟨Z2052,(R Z5555 u87 87),Z2052,Z2052⟩,⟨(R u127 Z2818 127),(R (R Z6918 u16 16) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4020 u8 8) u102 102),(R Z7774 u94 94),(R u107 Z547 107)⟩,⟨Z1431,(R Z4891 u8 8),Z1431,Z1431⟩,⟨(R u107 Z2234 107),Z5739,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,Z7078,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4279,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,Z5036,Z1604,Z1604⟩,⟨(R Z2457 u16 16),(R Z6198 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3307,(R (R Z7337 u16 16) u80 80),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,Z7470,(R u65 Z127 65)⟩,⟨(R u22 Z1102 22),Z4604,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1882,Z5373,Z1882,Z1882⟩,⟨Z2667,(R Z6797 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R Z351 u87 87),Z3830,(R Z7654 u94 94),(R Z351 u87 87)⟩,⟨(R u90 Z1286 90),(R (R Z4817 u8 8) u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2093,(R Z5664 u102 102),Z2093,Z2093⟩,⟨(R Z2861 u64 64),Z6941,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4056,Z7797,(R Z591 u16 16)⟩,⟨(R u90 Z1452 90),Z4943,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2269 107),Z5768,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3075 u64 64),(R (R (R Z7179 u16 16) u80 80) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z970,(R Z4408 u87 87),Z970,Z970⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5224 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6354,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3337,(R (R Z7360 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R (R Z7388 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z1002,Z4514,Z1002,Z1002⟩,⟨Z1731,Z5263,Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z6625 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z185,Z3683,(R Z7545 u64 64),Z185⟩,⟨Z1152,Z4684,Z1152,Z1152⟩,⟨Z1956,Z5405,Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R Z6839 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,Z7693,(R u65 Z440 65)⟩,⟨Z1362,(R Z4853 u8 8),Z1362,Z1362⟩,⟨Z2178,Z5693,Z2178,Z2178⟩,⟨Z2884,Z6997,Z2884,Z2884⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4108,(R Z7845 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1503,Z4997,Z1503,Z1503⟩,⟨(R u45 Z2311 45),Z5803,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R (R Z7303 u16 16) u80 80),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R Z7414 u94 94),(R u1 Z39 1)⟩,⟨Z1026,Z4540,Z1026,Z1026⟩,⟨(R u107 Z1815 107),(R Z5286 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),Z6724,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,Z7593,(R u65 Z232 65)⟩,⟨Z1201,(R Z4747 u8 8),Z1201,Z1201⟩,⟨Z2022,(R Z5537 u87 87),Z2022,Z2022⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),Z6870,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z500,(R Z4005 u8 8),Z7750,Z500⟩,⟨Z1409,(R Z4873 u8 8),Z1409,Z1409⟩,⟨(R u43 Z2218 43),Z5720,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u62 Z2947 62),(R (R Z7053 u16 16) u80 80),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R Z747 u16 16),Z4238,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1574,Z5017,Z1574,Z1574⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5863,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u127 Z3255 127),(R (R Z7325 u16 16) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,Z7449,(R u1 Z89 1)⟩,⟨Z1068,Z4573,Z1068,Z1068⟩,⟨Z1861,(R Z5355 u102 102),Z1861,Z1861⟩,⟨Z2650,Z6779,Z2650,Z2650⟩⟩,⟨⟨(R Z323 u8 8),Z3793,(R Z7622 u64 64),(R Z323 u8 8)⟩,⟨(R (R Z1248 u86 86) u87 87),(R Z4788 u8 8),(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨Z2060,(R (R Z5561 u87 87) u102 102),Z2060,Z2060⟩,⟨(R Z2836 u87 87),(R (R Z6924 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4026 u8 8),(R Z7779 u94 94),(R u107 Z556 107)⟩,⟨(R Z1439 u26 26),Z4921,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5747,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u43 Z3015 43),(R Z7109 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4298,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1611 127),Z5043,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R Z2482 u111 111),(R (R Z6246 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R Z3316 u126 126),(R (R Z7341 u16 16) u80 80),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z7480,Z141⟩,⟨(R u22 Z1106 22),(R Z4624 u102 102),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1887,Z5377,Z1887,Z1887⟩,⟨Z2671,(R Z6805 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z383,Z3858,(R Z7658 u94 94),Z383⟩,⟨(R u90 Z1336 90),(R (R Z4821 u8 8) u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2097 u102 102),Z5668,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2868,(R Z6950 u94 94),Z2868,Z2868⟩⟩,⟨⟨Z607,Z4076,Z7804,Z607⟩,⟨Z1456,Z4948,Z1456,Z1456⟩,⟨(R u107 Z2273 107),Z5774,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3083,(R Z7218 u94 94),Z3083,Z3083⟩⟩,⟨⟨(R Z985 u87 87),Z4474,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1658,(R Z5229 u87 87),Z1658,Z1658⟩,⟨(R u113 Z2514 113),(R Z6458 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3355,(R (R (R Z7364 u16 16) u80 80) u94 94),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R (R Z7393 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1006,Z4520,Z1006,Z1006⟩,⟨Z1755,(R Z5269 u102 102),Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z6650 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z189,Z3691,Z7558,Z189⟩,⟨Z1156,Z4712,Z1156,Z1156⟩,⟨Z1965,(R Z5522 u87 87),Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R Z6847 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z474,(R Z3973 u8 8),Z7719,Z474⟩,⟨Z1382,(R Z4859 u8 8),Z1382,Z1382⟩,⟨Z2202,Z5699,Z2202,Z2202⟩,⟨Z2888,(R Z7002 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u109 Z663 109),Z4206,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1510,Z5003,Z1510,Z1510⟩,⟨(R u109 Z2316 109),Z5811,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 Z3176 62),(R (R Z7308 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,Z7419,(R u1 Z44 1)⟩,⟨Z1030,Z4554,Z1030,Z1030⟩,⟨(R u107 Z1828 107),Z5299,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z3756,(R Z7599 u94 94),Z244⟩,⟨Z1206,(R Z4772 u8 8),Z1206,Z1206⟩,⟨(R Z2043 u111 111),(R (R Z5543 u87 87) u102 102),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2790,(R Z6880 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4009 u8 8),(R Z7758 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1413,(R (R Z4879 u8 8) u102 102),Z1413,Z1413⟩,⟨(R u43 Z2224 43),(R Z5727 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 Z2963 62),(R (R Z7061 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4265,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1580,Z5023,Z1580,Z1580⟩,⟨(R u109 Z2356 109),Z6058,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R (R Z7329 u16 16) u80 80),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R Z7455 u94 94),(R u1 Z101 1)⟩,⟨(R Z1093 u86 86),Z4578,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1866,Z5360,Z1866,Z1866⟩,⟨Z2654,(R Z6784 u94 94),Z2654,Z2654⟩⟩,⟨⟨Z333,Z3800,Z7628,Z333⟩,⟨(R Z1252 u87 87),(R Z4792 u8 8),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R Z2072 u8 8),Z5653,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2844,(R (R Z6929 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z565,(R Z4031 u8 8),(R (R Z7786 u64 64) u94 94),Z565⟩,⟨(R u90 Z1443 90),Z4927,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2245 43),Z5756,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7140 u94 94),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u90 Z924 90),(R Z4380 u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1625,Z5197,Z1625,Z1625⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z6266 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3322,(R (R Z7349 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z165,Z3652,Z7497,Z165⟩,⟨(R u22 Z1110 22),(R Z4630 u102 102),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u45 Z1892 45),Z5383,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2675,Z6810,Z2675,Z2675⟩⟩,⟨⟨Z391,Z3862,Z7668,Z391⟩,⟨(R u90 Z1343 90),(R Z4839 u8 8),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5674,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2872,(R Z6962 u94 94),Z2872,Z2872⟩⟩,⟨⟨Z615,Z4084,Z7823,Z615⟩,⟨Z1464,(R Z4969 u87 87),Z1464,Z1464⟩,⟨(R u107 Z2277 107),Z5780,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3096,Z7279,Z3096,Z3096⟩⟩,⟨⟨Z990,(R Z4481 u102 102),Z990,Z990⟩,⟨(R Z1673 u94 94),Z5248,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2518 113),Z6518,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3385,(R (R (R Z7368 u16 16) u80 80) u94 94),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,Z7399,(R u65 Z29 65)⟩,⟨Z1016,Z4530,Z1016,Z1016⟩,⟨(R Z1780 u102 102),Z5273,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2556 113),Z6682,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z193,Z3712,Z7570,Z193⟩,⟨Z1161,(R Z4739 u8 8),Z1161,Z1161⟩,⟨Z1969,(R Z5526 u87 87),Z1969,Z1969⟩,⟨(R u62 Z2742 62),(R Z6852 u94 94),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u78 Z486 78),(R Z3982 u8 8),(R Z7735 u94 94),(R u78 Z486 78)⟩,⟨Z1387,(R Z4863 u8 8),Z1387,Z1387⟩,⟨Z2206,Z5710,Z2206,Z2206⟩,⟨Z2892,(R Z7006 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z4214,(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R Z1516 u94 94),Z5007,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2324 109),(R Z5823 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (R Z7313 u16 16) u80 80),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3555,(R Z7425 u94 94),(R u65 Z64 65)⟩,⟨Z1036,(R Z4560 u102 102),Z1036,Z1036⟩,⟨Z1841,(R Z5329 u87 87),Z1841,Z1841⟩,⟨Z2636,(R (R Z6769 u16 16) u80 80),Z2636,Z2636⟩⟩,⟨⟨(R u78 Z275 78),Z3761,(R (R Z7604 u64 64) u94 94),(R u78 Z275 78)⟩,⟨(R u22 Z1214 22),(R (R Z4776 u8 8) u102 102),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R Z2048 u111 111),(R Z5547 u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2797,Z6891,Z2797,Z2797⟩⟩,⟨⟨(R u43 Z522 43),(R Z4014 u8 8),(R Z7765 u64 64),(R u43 Z522 43)⟩,⟨Z1421,(R Z4885 u8 8),Z1421,Z1421⟩,⟨(R u107 Z2229 107),Z5733,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2987 90),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z776 u111 111),Z4270,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1589,(R Z5029 u102 102),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6094,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u127 Z3297 127),(R (R Z7333 u16 16) u80 80),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R (R Z7460 u64 64) u94 94),(R u65 Z117 65)⟩,⟨(R u22 Z1098 22),Z4596,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1875,Z5367,Z1875,Z1875⟩,⟨Z2663,(R Z6792 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R Z347 u87 87),Z3826,Z7647,(R Z347 u87 87)⟩,⟨(R Z1279 u26 26),(R Z4796 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2083,Z5658,Z2083,Z2083⟩,⟨Z2852,Z6934,Z2852,Z2852⟩⟩,⟨⟨(R Z587 u16 16),(R Z4036 u8 8),(R Z7792 u94 94),(R Z587 u16 16)⟩,⟨Z1448,Z4933,Z1448,Z1448⟩,⟨(R u43 Z2249 43),(R Z5762 u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3052,(R Z7151 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z941,(R (R Z4392 u87 87) u102 102),Z941,Z941⟩,⟨Z1636,Z5203,Z1636,Z1636⟩,⟨(R u113 Z2506 113),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,(R (R Z7355 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z173,Z3658,Z7508,Z173⟩,⟨(R u22 Z1114 22),Z4652,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u109 Z1930 109),(R Z5391 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2679,Z6814,Z2679,Z2679⟩⟩,⟨⟨(R Z400 u80 80),Z3868,Z7674,(R Z400 u80 80)⟩,⟨(R u90 Z1353 90),(R Z4843 u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5680 u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2876,(R Z6973 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u45 Z631 45),(R Z4092 u102 102),Z7833,(R u45 Z631 45)⟩,⟨Z1469,(R Z4974 u87 87),Z1469,Z1469⟩,⟨(R u45 Z2299 45),(R Z5791 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3102,(R (R Z7294 u16 16) u80 80),Z3102,Z3102⟩⟩,⟨⟨Z994,Z4490,Z994,Z994⟩,⟨(R (R Z1677 u80 80) u94 94),Z5253,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2523 49),(R Z6574 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3413,(R (R Z7377 u16 16) u80 80),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R (R Z7385 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z999,Z4500,Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5260 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6594 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z181,Z3677,(R Z7534 u94 94),Z181⟩,⟨Z1149,Z4676,Z1149,Z1149⟩,⟨Z1949,Z5398,Z1949,Z1949⟩,⟨(R u49 Z2694 49),Z6823,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3877,Z7682,(R Z405 u80 80)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4850 u8 8),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2175,Z5687,Z2175,Z2175⟩,⟨Z2881,(R Z6992 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4103,(R Z7842 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1477,(R Z4994 u102 102),Z1477,Z1477⟩,⟨(R u45 Z2308 45),Z5798,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7300 u16 16) u80 80),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R Z7410 u64 64),(R u1 Z36 1)⟩,⟨Z1021,Z4536,Z1021,Z1021⟩,⟨(R u43 Z1801 43),Z5280,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2579 49),Z6716,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3719,Z7584,(R u65 Z225 65)⟩,⟨Z1167,(R Z4744 u8 8),Z1167,Z1167⟩,⟨Z2018,(R (R Z5534 u87 87) u102 102),Z2018,Z2018⟩,⟨(R (R Z2781 u102 102) u126 126),Z6864,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4002 u8 8),(R (R Z7740 u64 64) u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1403,(R Z4870 u8 8),Z1403,Z1403⟩,⟨(R u43 Z2214 43),(R Z5717 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2937 113),Z7027,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z4228,(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R u62 (R u22 Z1534 22) 62),Z5014,(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨Z2329,Z5839,Z2329,Z2329⟩,⟨(R u127 Z3244 127),(R (R Z7322 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R Z7433 u64 64),(R u65 Z69 65)⟩,⟨Z1041,Z4570,Z1041,Z1041⟩,⟨Z1856,Z5352,Z1856,Z1856⟩,⟨Z2647,(R (R Z6775 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z317,Z3769,(R Z7617 u64 64),Z317⟩,⟨Z1245,(R Z4781 u8 8),Z1245,Z1245⟩,⟨Z2054,(R Z5556 u87 87),Z2054,Z2054⟩,⟨(R u127 Z2821 127),(R (R Z6919 u16 16) u80 80),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4023 u8 8),(R (R Z7775 u64 64) u94 94),(R u107 Z548 107)⟩,⟨Z1432,(R Z4894 u8 8),Z1432,Z1432⟩,⟨(R u107 Z2238 107),Z5740,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3002 43),(R Z7086 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4288,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1605 127),Z5037,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6218,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3308,(R (R Z7338 u16 16) u80 80),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z7474,(R u65 Z128 65)⟩,⟨(R u22 Z1103 22),Z4608,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1884,(R Z5374 u102 102),Z1884,Z1884⟩,⟨Z2668,Z6798,Z2668,Z2668⟩⟩,⟨⟨(R Z352 u87 87),Z3831,(R Z7655 u94 94),(R Z352 u87 87)⟩,⟨(R u90 Z1287 90),(R (R (R Z4818 u8 8) u87 87) u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2094,Z5665,Z2094,Z2094⟩,⟨(R Z2864 u64 64),Z6942,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z593,Z4060,Z7798,Z593⟩,⟨(R u90 Z1453 90),(R Z4944 u102 102),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2270 107),Z5769,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3076,(R (R Z7184 u16 16) u80 80),Z3076,Z3076⟩⟩,⟨⟨Z971,(R Z4412 u87 87),Z971,Z971⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5225 u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6366 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R (R Z7389 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z1003,Z4515,Z1003,Z1003⟩,⟨Z1742,Z5264,Z1742,Z1742⟩,⟨(R u113 Z2549 113),(R Z6626 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z186,Z3684,Z7548,Z186⟩,⟨Z1153,Z4694,Z1153,Z1153⟩,⟨Z1959,Z5408,Z1959,Z1959⟩,⟨(R u113 Z2714 113),Z6842,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,(R Z3895 u8 8),(R Z7701 u94 94),Z455⟩,⟨Z1364,(R Z4854 u8 8),Z1364,Z1364⟩,⟨Z2179,Z5694,Z2179,Z2179⟩,⟨Z2885,Z6998,Z2885,Z2885⟩⟩,⟨⟨(R u109 Z657 109),Z4112,(R Z7848 u64 64),(R u109 Z657 109)⟩,⟨Z1506,Z4998,Z1506,Z1506⟩,⟨(R u45 Z2312 45),Z5804,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3150 109),(R (R Z7304 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,Z7415,(R u1 Z40 1)⟩,⟨Z1027,Z4542,Z1027,Z1027⟩,⟨(R u107 Z1818 107),(R Z5288 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z6730 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R Z7596 u64 64),(R u65 Z233 65)⟩,⟨(R u22 Z1202 22),(R Z4748 u8 8),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2025,(R Z5538 u87 87),Z2025,Z2025⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R Z6873 u64 64),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4006 u8 8),(R Z7753 u64 64),(R u90 Z501 90)⟩,⟨Z1410,(R (R Z4876 u8 8) u102 102),Z1410,Z1410⟩,⟨(R u43 Z2219 43),Z5721,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u62 Z2952 62),(R (R Z7055 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z748 u16 16),Z4240,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1575,Z5018,Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R Z5994 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R (R Z7326 u16 16) u80 80),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R Z7452 u64 64),(R u1 Z91 1)⟩,⟨(R (R Z1089 u86 86) u87 87),Z4574,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1862,Z5356,Z1862,Z1862⟩,⟨Z2651,Z6780,Z2651,Z2651⟩⟩,⟨⟨Z328,Z3795,Z7623,Z328⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z4789 u8 8),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2061,(R Z5572 u87 87),Z2061,Z2061⟩,⟨Z2840,(R (R Z6926 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z557 107),(R Z4027 u8 8),(R (R Z7781 u64 64) u94 94),(R u107 Z557 107)⟩,⟨(R u90 Z1440 90),(R Z4923 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2242,(R Z5753 u102 102),Z2242,Z2242⟩,⟨(R u43 Z3019 43),(R Z7128 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z883,(R Z4374 u87 87),Z883,Z883⟩,⟨(R u127 Z1614 127),Z5047,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R (R Z6257 u16 16) u80 80) u94 94),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3317,(R (R (R Z7342 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z161,Z3641,Z7483,Z161⟩,⟨(R u22 Z1107 22),(R Z4625 u102 102),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1888,Z5378,Z1888,Z1888⟩,⟨Z2672,Z6806,Z2672,Z2672⟩⟩,⟨⟨Z385,Z3859,(R (R Z7659 u64 64) u94 94),Z385⟩,⟨(R u90 Z1337 90),(R (R Z4822 u8 8) u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2098 u102 102),Z5669,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2869,(R Z6958 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z612 u80 80),Z4078,(R Z7814 u64 64),(R Z612 u80 80)⟩,⟨Z1457,Z4949,Z1457,Z1457⟩,⟨(R u107 Z2274 107),Z5775,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3089,(R Z7229 u94 94),Z3089,Z3089⟩⟩,⟨⟨Z986,Z4476,Z986,Z986⟩,⟨Z1660,(R Z5230 u87 87),Z1660,Z1660⟩,⟨(R u113 Z2515 113),Z6478,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3357,(R (R (R Z7365 u16 16) u80 80) u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z1007,(R Z4522 u102 102),Z1007,Z1007⟩,⟨Z1772,Z5270,Z1772,Z1772⟩,⟨(R u113 Z2553 113),Z6673,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z190,Z3707,(R Z7563 u64 64),Z190⟩,⟨Z1158,(R Z4734 u8 8),Z1158,Z1158⟩,⟨Z1966,(R Z5523 u87 87),Z1966,Z1966⟩,⟨(R u113 Z2725 113),(R Z6849 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z3974 u8 8),(R Z7729 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨Z1383,(R (R Z4860 u8 8) u102 102),Z1383,Z1383⟩,⟨Z2203,Z5702,Z2203,Z2203⟩,⟨Z2889,(R Z7003 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u109 Z664 109),Z4208,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1513 u94 94),(R Z5004 u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2317 109),(R Z5817 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7310 u16 16) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,Z7420,(R u1 Z45 1)⟩,⟨Z1031,Z4555,Z1031,Z1031⟩,⟨Z1837,Z5303,Z1837,Z1837⟩,⟨Z2626,(R (R Z6765 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z247,Z3758,(R Z7600 u94 94),Z247⟩,⟨Z1208,(R Z4773 u8 8),Z1208,Z1208⟩,⟨(R Z2044 u111 111),(R Z5544 u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2791,(R Z6883 u64 64),Z2791,Z2791⟩⟩,⟨⟨(R u90 Z505 90),(R Z4010 u8 8),Z7759,(R u90 Z505 90)⟩,⟨Z1418,(R (R Z4880 u8 8) u102 102),Z1418,Z1418⟩,⟨(R u43 Z2225 43),(R Z5728 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2970 u26 26),(R (R Z7062 u16 16) u80 80),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4266,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1583,Z5024,Z1583,Z1583⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6062,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7330 u16 16) u80 80),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R Z7456 u94 94),(R u1 Z104 1)⟩,⟨(R Z1094 u87 87),Z4580,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1867,Z5363,Z1867,Z1867⟩,⟨Z2659,Z6786,Z2659,Z2659⟩⟩,⟨⟨Z335,Z3821,(R Z7629 u64 64),Z335⟩,⟨Z1254,(R Z4793 u8 8),Z1254,Z1254⟩,⟨Z2080,Z5654,Z2080,Z2080⟩,⟨Z2846,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z573,(R Z4032 u8 8),(R Z7787 u94 94),Z573⟩,⟨Z1445,Z4928,Z1445,Z1445⟩,⟨(R u43 Z2246 43),Z5757,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3041 107),(R Z7141 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u90 Z929 90),(R Z4384 u87 87),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1626,Z5198,Z1626,Z1626⟩,⟨(R u49 Z2490 49),(R (R Z6277 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3653,Z7502,(R Z166 u8 8)⟩,⟨(R u22 Z1111 22),(R Z4632 u102 102),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u45 Z1898 45),Z5384,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2676,Z6811,Z2676,Z2676⟩⟩,⟨⟨Z392,Z3863,Z7669,Z392⟩,⟨(R u90 Z1347 90),(R Z4840 u8 8),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5675,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2873,Z6965,Z2873,Z2873⟩⟩,⟨⟨(R Z616 u80 80),Z4086,Z7828,(R Z616 u80 80)⟩,⟨Z1466,(R Z4970 u87 87),Z1466,Z1466⟩,⟨(R u107 Z2278 107),Z5783,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3099,(R Z7282 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z991,(R Z4483 u102 102),Z991,Z991⟩,⟨(R (R Z1674 u80 80) u94 94),Z5249,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2519 113),(R Z6534 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3388,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,Z7401,(R u65 Z30 65)⟩,⟨Z1017,Z4532,Z1017,Z1017⟩,⟨Z1781,Z5274,Z1781,Z1781⟩,⟨(R u113 Z2557 113),Z6694,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z3713,Z7572,Z194⟩,⟨Z1162,(R Z4740 u8 8),Z1162,Z1162⟩,⟨Z1996,(R Z5527 u87 87),Z1996,Z1996⟩,⟨(R u62 Z2748 62),(R Z6853 u94 94),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u90 Z488 90),(R Z3983 u8 8),(R Z7736 u94 94),(R u90 Z488 90)⟩,⟨Z1388,(R Z4864 u8 8),Z1388,Z1388⟩,⟨(R u43 Z2210 43),Z5711,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u49 Z2902 49),(R (R Z7008 u64 64) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4216,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R Z1517 u94 94),Z5008,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2325 109),(R Z5824 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R Z7315 u16 16) u80 80),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,Z7426,(R u65 Z65 65)⟩,⟨Z1037,Z4564,Z1037,Z1037⟩,⟨Z1847,(R Z5330 u87 87),Z1847,Z1847⟩,⟨Z2639,(R (R (R Z6770 u16 16) u80 80) u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u78 Z284 78),Z3762,Z7608,(R u78 Z284 78)⟩,⟨(R u22 Z1216 22),(R Z4777 u8 8),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2049,(R Z5552 u87 87),Z2049,Z2049⟩,⟨(R Z2808 u63 63),(R Z6892 u94 94),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4015 u8 8),(R Z7769 u94 94),(R u43 Z531 43)⟩,⟨Z1422,(R Z4886 u8 8),Z1422,Z1422⟩,⟨(R u107 Z2230 107),Z5734,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2988 90),Z7069,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4272,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1599,(R Z5030 u102 102),Z1599,Z1599⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6098 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u127 Z3298 127),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7464,(R u65 Z118 65)⟩,⟨(R u22 Z1099 22),Z4598,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1876,Z5368,Z1876,Z1876⟩,⟨Z2664,Z6793,Z2664,Z2664⟩⟩,⟨⟨Z348,Z3827,Z7648,Z348⟩,⟨(R u90 Z1281 90),(R (R Z4814 u8 8) u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2084,Z5659,Z2084,Z2084⟩,⟨Z2853,Z6936,Z2853,Z2853⟩⟩,⟨⟨(R Z588 u16 16),(R Z4038 u8 8),(R (R Z7793 u64 64) u94 94),(R Z588 u16 16)⟩,⟨Z1449,Z4940,Z1449,Z1449⟩,⟨(R u43 Z2250 43),(R Z5763 u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3067,Z7163,Z3067,Z3067⟩⟩,⟨⟨Z959,(R Z4396 u87 87),Z959,Z959⟩,⟨(R Z1646 u16 16),Z5204,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2507 113),Z6302,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,(R (R Z7356 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z174,Z3671,(R Z7522 u94 94),Z174⟩,⟨(R u22 Z1115 22),Z4656,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u109 Z1931 109),(R Z5392 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2680,Z6819,Z2680,Z2680⟩⟩,⟨⟨(R Z401 u80 80),Z3873,Z7675,(R Z401 u80 80)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4844 u8 8),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5681 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2877,Z6975,Z2877,Z2877⟩⟩,⟨⟨(R u45 Z633 45),Z4096,Z7834,(R u45 Z633 45)⟩,⟨Z1471,(R Z4975 u87 87),Z1471,Z1471⟩,⟨(R u45 Z2300 45),(R Z5792 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3103,(R (R Z7295 u16 16) u80 80),Z3103,Z3103⟩⟩,⟨⟨Z995,Z4492,Z995,Z995⟩,⟨Z1678,Z5254,Z1678,Z1678⟩,⟨(R u49 Z2524 49),(R Z6582 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3415,(R (R Z7378 u16 16) u80 80),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R (R Z7386 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z1000,Z4504,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5261,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6597 u64 64) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z182,Z3680,(R Z7535 u94 94),Z182⟩,⟨Z1150,Z4678,Z1150,Z1150⟩,⟨Z1950,Z5403,Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z6824,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3878,Z7683,(R u1 Z414 1)⟩,⟨Z1360,(R (R Z4851 u8 8) u102 102),Z1360,Z1360⟩,⟨Z2176,Z5688,Z2176,Z2176⟩,⟨Z2882,Z6995,Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4104,Z7843,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1489,Z4995,Z1489,Z1489⟩,⟨(R u45 Z2309 45),Z5799,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R (R Z7301 u16 16) u80 80),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,Z7411,(R u1 Z37 1)⟩,⟨Z1022,Z4537,Z1022,Z1022⟩,⟨(R u43 Z1802 43),Z5281,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2588 49),Z6721,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3721,(R Z7588 u94 94),(R u65 Z226 65)⟩,⟨Z1168,(R Z4745 u8 8),Z1168,Z1168⟩,⟨Z2020,(R Z5535 u87 87),Z2020,Z2020⟩,⟨(R (R Z2782 u86 86) u126 126),Z6865,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4003 u8 8),Z7744,(R u78 Z498 78)⟩,⟨Z1407,(R Z4871 u8 8),Z1407,Z1407⟩,⟨(R u43 Z2216 43),Z5718,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2942,(R Z7030 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z724,Z4232,Z724,Z724⟩,⟨Z1572,Z5015,Z1572,Z1572⟩,⟨(R u45 Z2330 45),Z5843,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 Z3246 127),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R Z7444 u94 94),(R u65 Z70 65)⟩,⟨Z1042,Z4571,Z1042,Z1042⟩,⟨Z1858,Z5353,Z1858,Z1858⟩,⟨Z2648,(R (R Z6777 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨Z318,Z3773,Z7618,Z318⟩,⟨Z1246,(R (R Z4785 u8 8) u87 87),Z1246,Z1246⟩,⟨Z2055,(R (R Z5559 u87 87) u102 102),Z2055,Z2055⟩,⟨(R u127 Z2827 127),(R (R Z6920 u16 16) u80 80),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4024 u8 8),(R Z7776 u94 94),(R u107 Z551 107)⟩,⟨Z1433,(R Z4895 u8 8),Z1433,Z1433⟩,⟨(R u107 Z2239 107),Z5743,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3007 43),(R Z7098 u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4294,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 Z1608 127),Z5038,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6230 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3309,(R (R Z7339 u16 16) u80 80),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,Z7475,(R u65 Z130 65)⟩,⟨(R u22 Z1104 22),Z4610,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1885,Z5375,Z1885,Z1885⟩,⟨Z2669,Z6801,Z2669,Z2669⟩⟩,⟨⟨Z380,Z3847,(R Z7656 u94 94),Z380⟩,⟨Z1306,(R (R Z4819 u8 8) u87 87),Z1306,Z1306⟩,⟨Z2095,Z5666,Z2095,Z2095⟩,⟨(R Z2865 u64 64),(R Z6945 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z599,(R Z4068 u87 87),Z7799,Z599⟩,⟨(R u90 Z1454 90),Z4946,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2271 107),Z5770,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3077 u64 64),(R (R (R Z7187 u16 16) u64 64) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z4470,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5226 u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6450,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3351,(R (R (R Z7362 u16 16) u80 80) u94 94),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨Z1004,Z4516,Z1004,Z1004⟩,⟨Z1749,Z5265,Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z6637,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z187,Z3686,Z7552,Z187⟩,⟨Z1154,Z4696,Z1154,Z1154⟩,⟨Z1962,Z5412,Z1962,Z1962⟩,⟨(R u113 Z2718 113),Z6843,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z459,Z3934,Z7708,Z459⟩,⟨Z1365,(R Z4855 u8 8),Z1365,Z1365⟩,⟨Z2199,Z5695,Z2199,Z2199⟩,⟨Z2886,(R Z7000 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u109 Z659 109),Z4192,(R Z7851 u64 64),(R u109 Z659 109)⟩,⟨Z1507,Z4999,Z1507,Z1507⟩,⟨(R u109 Z2314 109),Z5807,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,Z7417,(R u1 Z42 1)⟩,⟨Z1028,Z4544,Z1028,Z1028⟩,⟨(R u107 Z1819 107),Z5292,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z6739 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3737,(R Z7597 u94 94),(R u65 Z237 65)⟩,⟨(R u22 Z1203 22),(R Z4768 u8 8),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2032,(R Z5539 u87 87),Z2032,Z2032⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),Z6874,(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4007 u8 8),Z7754,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1411,(R (R Z4877 u8 8) u102 102),Z1411,Z1411⟩,⟨(R u43 Z2222 43),Z5722,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 Z2957 62),(R (R Z7056 u16 16) u80 80),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R Z749 u16 16),Z4244,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1577,(R Z5021 u102 102),Z1577,Z1577⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6014,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R (R Z7327 u16 16) u80 80),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,(R Z7453 u94 94),(R u1 Z92 1)⟩,⟨(R (R Z1090 u86 86) u87 87),Z4575,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1863,Z5357,Z1863,Z1863⟩,⟨Z2652,Z6781,Z2652,Z2652⟩⟩,⟨⟨Z330,Z3797,Z7624,Z330⟩,⟨(R (R Z1250 u86 86) u87 87),(R Z4790 u8 8),(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨Z2063,(R Z5573 u87 87),Z2063,Z2063⟩,⟨Z2841,(R (R Z6927 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z558 107),(R Z4028 u8 8),(R Z7782 u94 94),(R u107 Z558 107)⟩,⟨(R u90 Z1441 90),Z4925,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2243 43),Z5754,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7136 u64 64),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4376 u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u127 Z1617 127),Z5051,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R (R Z6258 u16 16) u80 80) u94 94),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3319,(R (R (R Z7344 u16 16) u80 80) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3644,(R Z7485 u64 64),(R Z162 u8 8)⟩,⟨(R u22 Z1108 22),(R Z4626 u102 102),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1889,Z5379,Z1889,Z1889⟩,⟨Z2673,Z6808,Z2673,Z2673⟩⟩,⟨⟨Z386,Z3860,Z7663,Z386⟩,⟨(R u90 Z1341 90),(R (R Z4823 u8 8) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2099 u102 102),(R Z5672 u102 102),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2870,Z6959,Z2870,Z2870⟩⟩,⟨⟨(R Z613 u80 80),Z4080,Z7819,(R Z613 u80 80)⟩,⟨Z1458,(R Z4967 u87 87),Z1458,Z1458⟩,⟨(R u107 Z2275 107),Z5776,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3090,Z7234,Z3090,Z3090⟩⟩,⟨⟨(R Z988 u87 87),Z4478,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1669,(R Z5231 u87 87),Z1669,Z1669⟩,⟨(R u113 Z2516 113),Z6482,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,(R (R (R Z7366 u16 16) u80 80) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z1008,(R Z4524 u102 102),Z1008,Z1008⟩,⟨(R Z1778 u102 102),Z5271,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2554 113),Z6674,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z191,Z3708,Z7568,Z191⟩,⟨Z1159,(R Z4735 u8 8),Z1159,Z1159⟩,⟨Z1967,(R (R Z5524 u87 87) u102 102),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z6850 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z3975 u8 8),(R Z7732 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1384,(R Z4861 u8 8),Z1384,Z1384⟩,⟨Z2204,Z5708,Z2204,Z2204⟩,⟨Z2890,(R Z7004 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z702 78),Z4210,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1514 u94 94),Z5005,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2322 109),(R Z5818 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R (R Z7311 u16 16) u80 80) u94 94),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,(R Z7422 u64 64),(R u65 Z62 65)⟩,⟨Z1034,Z4556,Z1034,Z1034⟩,⟨Z1838,Z5307,Z1838,Z1838⟩,⟨Z2628,(R (R Z6766 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u22 Z266 22),Z3759,(R Z7601 u94 94),(R u22 Z266 22)⟩,⟨Z1210,(R Z4774 u8 8),Z1210,Z1210⟩,⟨(R Z2046 u111 111),(R Z5545 u87 87),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2793,(R (R Z6885 u16 16) u80 80),Z2793,Z2793⟩⟩,⟨⟨Z512,(R Z4011 u8 8),Z7763,Z512⟩,⟨Z1419,(R Z4883 u8 8),Z1419,Z1419⟩,⟨(R u107 Z2226 107),(R Z5729 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2976 90),(R (R Z7064 u16 16) u80 80),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4267,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1584,Z5025,Z1584,Z1584⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6066 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 Z3295 127),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R Z7457 u94 94),(R u65 Z115 65)⟩,⟨(R u22 Z1096 22),(R Z4592 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1869,Z5364,Z1869,Z1869⟩,⟨Z2660,Z6788,Z2660,Z2660⟩⟩,⟨⟨Z341,Z3823,(R Z7632 u64 64),Z341⟩,⟨(R Z1276 u26 26),(R Z4794 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2081,(R Z5655 u102 102),Z2081,Z2081⟩,⟨Z2847,Z6932,Z2847,Z2847⟩⟩,⟨⟨Z579,(R Z4033 u8 8),(R (R Z7790 u64 64) u94 94),Z579⟩,⟨Z1446,Z4931,Z1446,Z1446⟩,⟨(R u43 Z2247 43),Z5758,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7142 u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R Z932 u86 86),(R Z4387 u87 87),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1627,Z5199,Z1627,Z1627⟩,⟨(R u49 Z2496 49),(R (R Z6278 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3324,(R (R (R Z7353 u16 16) u80 80) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3654,(R Z7503 u94 94),(R Z167 u8 8)⟩,⟨(R u22 Z1112 22),(R Z4636 u102 102),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u45 Z1899 45),Z5385,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2677,Z6812,Z2677,Z2677⟩⟩,⟨⟨Z395,Z3864,(R Z7672 u64 64),Z395⟩,⟨(R u90 Z1348 90),(R (R Z4841 u8 8) u102 102),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5676,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2874,Z6967,Z2874,Z2874⟩⟩,⟨⟨(R Z617 u80 80),Z4088,(R Z7829 u64 64),(R Z617 u80 80)⟩,⟨Z1467,(R (R Z4971 u87 87) u102 102),Z1467,Z1467⟩,⟨Z2294,(R Z5789 u102 102),Z2294,Z2294⟩,⟨Z3100,(R Z7289 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z992,(R Z4484 u102 102),Z992,Z992⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5250 u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2520 113),Z6553,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3390,(R (R Z7373 u16 16) u80 80),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3493,(R Z7402 u94 94),(R u65 Z32 65)⟩,⟨Z1018,Z4533,Z1018,Z1018⟩,⟨(R Z1782 u102 102),(R Z5277 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2558 113),(R Z6697 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,Z7573,(R u1 Z195 1)⟩,⟨Z1163,(R Z4741 u8 8),Z1163,Z1163⟩,⟨Z2006,(R Z5528 u87 87),Z2006,Z2006⟩,⟨(R u62 (R u22 Z2749 22) 62),(R (R Z6855 u64 64) u94 94),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z3984 u8 8),(R Z7737 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1391,(R Z4865 u8 8),Z1391,Z1391⟩,⟨(R u43 Z2211 43),Z5712,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u113 Z2921 113),Z7018,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4218,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u22 Z1521 22),Z5009,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2326 109),(R Z5825 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 Z3239 127),(R (R Z7316 u16 16) u80 80),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,Z7428,(R u65 Z66 65)⟩,⟨Z1038,Z4565,Z1038,Z1038⟩,⟨Z1849,(R (R Z5332 u87 87) u102 102),Z1849,Z1849⟩,⟨Z2642,(R (R Z6772 u16 16) u80 80),Z2642,Z2642⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3763,Z7612,(R (R Z296 u86 86) u102 102)⟩,⟨Z1219,(R Z4778 u8 8),Z1219,Z1219⟩,⟨Z2050,(R Z5553 u87 87),Z2050,Z2050⟩,⟨Z2810,Z6897,Z2810,Z2810⟩⟩,⟨⟨(R u107 Z542 107),(R Z4016 u8 8),(R Z7771 u94 94),(R u107 Z542 107)⟩,⟨Z1423,(R Z4889 u8 8),Z1423,Z1423⟩,⟨(R u107 Z2232 107),Z5735,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2992 90),(R Z7073 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4276,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1601,(R Z5031 u102 102),Z1601,Z1601⟩,⟨Z2435,Z6122,Z2435,Z2435⟩,⟨(R u127 Z3299 127),(R (R Z7335 u16 16) u80 80),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,Z7468,(R u65 Z125 65)⟩,⟨(R u22 Z1100 22),Z4600,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1880,Z5369,Z1880,Z1880⟩,⟨Z2665,Z6794,Z2665,Z2665⟩⟩,⟨⟨(R Z349 u87 87),Z3828,(R Z7652 u94 94),(R Z349 u87 87)⟩,⟨(R u90 Z1283 90),(R (R Z4815 u8 8) u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2085,Z5660,Z2085,Z2085⟩,⟨Z2856,(R Z6937 u94 94),Z2856,Z2856⟩⟩,⟨⟨Z589,(R Z4039 u8 8),(R (R Z7795 u64 64) u94 94),Z589⟩,⟨(R u90 Z1450 90),Z4941,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2251 43),(R Z5764 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3073 u64 64),(R (R Z7175 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z960,(R Z4400 u87 87),Z960,Z960⟩,⟨(R Z1647 u64 64),Z5205,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2508 113),(R Z6314 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R (R Z7357 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z175,Z3672,Z7526,Z175⟩,⟨(R u22 Z1117 22),Z4660,(R u22 Z1117 22),(R u22 Z1117 22)⟩,⟨(R Z1939 u102 102),(R Z5393 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2681,(R Z6820 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z402,Z3874,(R Z7677 u64 64),Z402⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4845 u8 8),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5682 u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2878,Z6976,Z2878,Z2878⟩⟩,⟨⟨(R u45 Z634 45),Z4100,Z7837,(R u45 Z634 45)⟩,⟨Z1472,Z4991,Z1472,Z1472⟩,⟨(R u45 Z2301 45),(R Z5793 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3104,(R (R Z7297 u16 16) u80 80),Z3104,Z3104⟩⟩,⟨⟨Z996,Z4494,Z996,Z996⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5255,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6585 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3417,(R (R Z7379 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z1001,Z4513,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5262,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z6598 u64 64) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z184,Z3682,(R (R Z7538 u64 64) u94 94),Z184⟩,⟨Z1151,Z4680,Z1151,Z1151⟩,⟨Z1955,Z5404,Z1955,Z1955⟩,⟨(R u113 Z2712 113),Z6825,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R Z7684 u64 64),(R u65 Z434 65)⟩,⟨Z1361,(R Z4852 u8 8),Z1361,Z1361⟩,⟨Z2177,Z5689,Z2177,Z2177⟩,⟨Z2883,Z6996,Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4106,Z7844,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1490,Z4996,Z1490,Z1490⟩,⟨(R u45 Z2310 45),Z5802,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7302 u16 16) u80 80),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z7413,(R u1 Z38 1)⟩,⟨Z1023,Z4539,Z1023,Z1023⟩,⟨Z1807,Z5282,Z1807,Z1807⟩,⟨(R u49 Z2591 49),(R Z6722 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,Z7592,(R u65 Z227 65)⟩,⟨Z1170,(R Z4746 u8 8),Z1170,Z1170⟩,⟨Z2021,(R Z5536 u87 87),Z2021,Z2021⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z6868 u64 64),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4004 u8 8),Z7748,(R u90 Z499 90)⟩,⟨Z1408,(R Z4872 u8 8),Z1408,Z1408⟩,⟨(R u43 Z2217 43),Z5719,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2946,(R Z7033 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z746 u16 16),Z4236,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1573,Z5016,Z1573,Z1573⟩,⟨(R u45 Z2331 45),Z5853,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 Z3252 127),(R (R Z7324 u16 16) u80 80),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3585,Z7448,(R u65 Z71 65)⟩,⟨(R u22 Z1044 22),Z4572,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1859,Z5354,Z1859,Z1859⟩,⟨Z2649,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2649,Z2649⟩⟩,⟨⟨Z320,Z3774,Z7619,Z320⟩,⟨Z1247,(R Z4787 u8 8),Z1247,Z1247⟩,⟨Z2057,(R (R Z5560 u87 87) u102 102),Z2057,Z2057⟩,⟨(R u127 Z2830 127),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4025 u8 8),(R Z7777 u94 94),(R u107 Z554 107)⟩,⟨(R Z1435 u26 26),(R Z4898 u8 8),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2240 107),Z5744,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3009 43),Z7103,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4296,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,Z5042,Z1610,Z1610⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6242 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3310,(R (R Z7340 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z139,Z3637,Z7479,Z139⟩,⟨(R u22 Z1105 22),Z4612,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1886,Z5376,Z1886,Z1886⟩,⟨Z2670,Z6802,Z2670,Z2670⟩⟩,⟨⟨Z382,Z3854,(R Z7657 u94 94),Z382⟩,⟨(R u90 Z1335 90),(R (R Z4820 u8 8) u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2096 u102 102),Z5667,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2866 u64 64),Z6949,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z605,Z4074,Z7803,Z605⟩,⟨(R u90 Z1455 90),Z4947,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2272 107),Z5771,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3078 u64 64),(R Z7193 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z4472,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1656,(R (R Z5227 u87 87) u102 102),Z1656,Z1656⟩,⟨(R u113 Z2513 113),Z6454,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3352,(R (R (R Z7363 u16 16) u80 80) u94 94),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R Z7392 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z1005,Z4518,Z1005,Z1005⟩,⟨Z1754,Z5268,Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z6638,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z188,Z3688,Z7557,Z188⟩,⟨Z1155,Z4700,Z1155,Z1155⟩,⟨Z1964,(R Z5521 u87 87),Z1964,Z1964⟩,⟨(R u113 Z2719 113),Z6844,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z463,Z3962,Z7714,Z463⟩,⟨Z1381,(R Z4856 u8 8),Z1381,Z1381⟩,⟨Z2201,Z5698,Z2201,Z2201⟩,⟨Z2887,(R Z7001 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u109 Z660 109),(R Z4200 u87 87),(R Z7852 u64 64),(R u109 Z660 109)⟩,⟨Z1509,Z5002,Z1509,Z1509⟩,⟨(R u109 Z2315 109),Z5808,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 Z3163 62),(R (R Z7307 u16 16) u80 80),(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,Z7418,(R u1 Z43 1)⟩,⟨Z1029,Z4553,Z1029,Z1029⟩,⟨(R u107 Z1827 107),Z5298,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z6763 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R Z7598 u94 94),(R u65 Z239 65)⟩,⟨(R u22 Z1205 22),(R (R Z4770 u8 8) u87 87),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2038,(R Z5542 u87 87),Z2038,Z2038⟩,⟨Z2787,Z6876,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z503 78),(R Z4008 u8 8),Z7755,(R u78 Z503 78)⟩,⟨Z1412,(R (R Z4878 u8 8) u102 102),Z1412,Z1412⟩,⟨(R u43 Z2223 43),(R Z5726 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 Z2958 62),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z750,(R Z4260 u87 87),Z750,Z750⟩,⟨Z1578,Z5022,Z1578,Z1578⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6046,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R (R Z7328 u16 16) u80 80),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R Z7454 u94 94),(R u1 Z100 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4576,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1864,Z5358,Z1864,Z1864⟩,⟨Z2653,Z6783,Z2653,Z2653⟩⟩,⟨⟨Z331,Z3799,Z7627,Z331⟩,⟨(R (R Z1251 u86 86) u87 87),(R (R Z4791 u8 8) u102 102),(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨Z2066,(R Z5577 u87 87),Z2066,Z2066⟩,⟨Z2843,(R (R Z6928 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z559,(R Z4030 u8 8),(R Z7783 u94 94),Z559⟩,⟨(R u90 Z1442 90),Z4926,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2244 43),Z5755,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3035 107),(R Z7138 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u90 Z923 90),(R Z4378 u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1619 u87 87),Z5196,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z6265 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3321,(R (R Z7345 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3651,(R Z7492 u94 94),(R Z164 u8 8)⟩,⟨(R u22 Z1109 22),(R Z4628 u102 102),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1890,(R Z5382 u102 102),Z1890,Z1890⟩,⟨Z2674,(R Z6809 u94 94),Z2674,Z2674⟩⟩,⟨⟨Z389,Z3861,Z7667,Z389⟩,⟨(R u90 Z1342 90),(R Z4838 u8 8),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2101 u102 102),Z5673,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2871,Z6961,Z2871,Z2871⟩⟩,⟨⟨(R Z614 u80 80),Z4082,Z7821,(R Z614 u80 80)⟩,⟨Z1459,(R Z4968 u87 87),Z1459,Z1459⟩,⟨(R u107 Z2276 107),Z5779,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3091,(R Z7258 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z989,Z4480,Z989,Z989⟩,⟨(R (R Z1672 u80 80) u94 94),Z5247,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2517 113),(R Z6498 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3373,(R (R (R Z7367 u16 16) u80 80) u94 94),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z1009,Z4528,Z1009,Z1009⟩,⟨(R Z1779 u102 102),Z5272,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2555 113),Z6677,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z192,Z3710,(R Z7569 u94 94),Z192⟩,⟨Z1160,(R (R Z4737 u8 8) u87 87),Z1160,Z1160⟩,⟨Z1968,(R Z5525 u87 87),Z1968,Z1968⟩,⟨Z2734,(R Z6851 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z3976 u8 8),(R Z7733 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1385,(R Z4862 u8 8),Z1385,Z1385⟩,⟨Z2205,(R Z5709 u102 102),Z2205,Z2205⟩,⟨Z2891,(R Z7005 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z715 78),Z4212,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1515 u94 94),Z5006,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2323 109),(R Z5819 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R Z7312 u16 16) u80 80),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,Z7424,(R u65 Z63 65)⟩,⟨Z1035,(R Z4558 u102 102),Z1035,Z1035⟩,⟨Z1840,(R Z5328 u87 87),Z1840,Z1840⟩,⟨Z2633,(R (R Z6767 u16 16) u80 80),Z2633,Z2633⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3760,(R Z7602 u94 94),(R (R Z269 u8 8) u14 14)⟩,⟨(R u22 Z1212 22),(R Z4775 u8 8),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R Z2047 u111 111),(R Z5546 u87 87),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2794,Z6886,Z2794,Z2794⟩⟩,⟨⟨(R u43 Z519 43),(R Z4012 u8 8),Z7764,(R u43 Z519 43)⟩,⟨Z1420,(R Z4884 u8 8),Z1420,Z1420⟩,⟨(R u107 Z2228 107),Z5732,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2982 90),(R (R Z7065 u16 16) u80 80),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4268,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1586,Z5026,Z1586,Z1586⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6086,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u127 Z3296 127),(R (R Z7332 u16 16) u80 80),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R Z7458 u94 94),(R u65 Z116 65)⟩,⟨(R u22 Z1097 22),Z4594,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1870,(R Z5365 u102 102),Z1870,Z1870⟩,⟨Z2662,Z6789,Z2662,Z2662⟩⟩,⟨⟨Z344,Z3825,(R Z7643 u94 94),Z344⟩,⟨(R Z1278 u26 26),(R Z4795 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2082,Z5657,Z2082,Z2082⟩,⟨Z2850,Z6933,Z2850,Z2850⟩⟩,⟨⟨(R Z586 u16 16),(R Z4035 u8 8),(R Z7791 u94 94),(R Z586 u16 16)⟩,⟨Z1447,Z4932,Z1447,Z1447⟩,⟨(R u43 Z2248 43),(R Z5761 u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7144 u64 64) u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z936,(R Z4388 u87 87),Z936,Z936⟩,⟨Z1630,Z5202,Z1630,Z1630⟩,⟨(R u49 Z2505 49),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,(R (R Z7354 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z172,Z3656,Z7507,Z172⟩,⟨(R u22 Z1113 22),(R Z4640 u102 102),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u45 Z1904 45),Z5386,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2678,Z6813,Z2678,Z2678⟩⟩,⟨⟨Z398,Z3866,Z7673,Z398⟩,⟨(R u90 Z1349 90),(R Z4842 u8 8),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5677,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2875,(R Z6970 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z618,(R Z4090 u102 102),(R Z7832 u64 64),Z618⟩,⟨Z1468,(R Z4973 u87 87),Z1468,Z1468⟩,⟨(R u45 Z2297 45),(R Z5790 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3101,(R (R Z7293 u16 16) u80 80),Z3101,Z3101⟩⟩,⟨⟨Z993,Z4488,Z993,Z993⟩,⟨(R Z1676 u80 80),Z5252,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2521 113),Z6554,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3412,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3498,Z7406,(R u65 Z34 65)⟩,⟨Z1019,Z4534,Z1019,Z1019⟩,⟨Z1784,Z5278,Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R Z6698 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3716,Z7574,(R u1 Z206 1)⟩,⟨Z1164,(R Z4742 u8 8),Z1164,Z1164⟩,⟨Z2008,(R Z5532 u87 87),Z2008,Z2008⟩,⟨(R u22 Z2750 22),Z6856,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z3995 u8 8) u87 87),(R Z7738 u94 94),(R u78 Z492 78)⟩,⟨Z1395,(R (R Z4868 u8 8) u102 102),Z1395,Z1395⟩,⟨(R u43 Z2212 43),Z5713,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),(R Z7021 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z4220,(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R u62 Z1523 62),Z5012,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2327 109),(R Z5828 u102 102),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u127 Z3241 127),(R (R Z7320 u16 16) u80 80),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,Z7429,(R u65 Z67 65)⟩,⟨Z1039,Z4568,Z1039,Z1039⟩,⟨Z1850,(R Z5335 u87 87),Z1850,Z1850⟩,⟨Z2645,(R (R Z6773 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨Z300,Z3764,Z7613,Z300⟩,⟨(R Z1226 u8 8),(R Z4779 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2051,(R Z5554 u87 87),Z2051,Z2051⟩,⟨(R u127 Z2815 127),(R (R Z6917 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4019 u8 8) u102 102),(R Z7772 u94 94),(R u107 Z545 107)⟩,⟨Z1430,(R Z4890 u8 8),Z1430,Z1430⟩,⟨(R u107 Z2233 107),Z5738,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2993 u126 126),Z7077,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4277,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 Z1602 127),(R Z5032 u102 102),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R Z2456 u64 64),(R Z6134 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u127 Z3300 127),(R (R Z7336 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z7469,(R u65 Z126 65)⟩,⟨(R u22 Z1101 22),Z4602,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1881,Z5370,Z1881,Z1881⟩,⟨Z2666,Z6796,Z2666,Z2666⟩⟩,⟨⟨(R Z350 u87 87),Z3829,(R Z7653 u94 94),(R Z350 u87 87)⟩,⟨(R u90 Z1284 90),(R (R Z4816 u8 8) u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2092,Z5663,Z2092,Z2092⟩,⟨Z2859,Z6940,Z2859,Z2859⟩⟩,⟨⟨(R Z590 u16 16),(R Z4040 u8 8),(R (R Z7796 u64 64) u94 94),(R Z590 u16 16)⟩,⟨(R u90 Z1451 90),Z4942,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2252 43),(R Z5765 u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3074 u64 64),(R (R Z7176 u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z962,(R Z4404 u87 87),Z962,Z962⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5223 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6334,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3335,(R (R Z7358 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z176,Z3674,(R Z7530 u64 64),Z176⟩,⟨(R u22 Z1119 22),Z4664,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1944,(R Z5394 u102 102),Z1944,Z1944⟩,⟨(R u49 Z2682 49),Z6821,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3875,Z7678,(R Z403 u80 80)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4846 u8 8),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5683 u102 102),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2879,Z6978,Z2879,Z2879⟩⟩,⟨⟨(R u45 Z637 45),Z4101,Z7838,(R u45 Z637 45)⟩,⟨Z1473,Z4992,Z1473,Z1473⟩,⟨(R u45 Z2303 45),Z5796,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3105,(R (R (R Z7298 u16 16) u80 80) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z997,Z4496,Z997,Z997⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5258,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6586 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3418,(R (R Z7383 u16 16) u80 80),Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37628 ok37628)
