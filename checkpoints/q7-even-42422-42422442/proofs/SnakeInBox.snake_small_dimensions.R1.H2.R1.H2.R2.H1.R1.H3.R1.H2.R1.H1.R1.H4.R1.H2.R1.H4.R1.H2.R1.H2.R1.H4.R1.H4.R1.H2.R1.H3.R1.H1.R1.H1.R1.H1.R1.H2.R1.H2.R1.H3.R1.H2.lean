import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s35337 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 96768432144426) (lf 57349)) (node (lf 10847144912192706764834) (lf 8264916043329066860560) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 100949364644900102929465414) (lf 8264961094718503436332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177963) (lf 7010555456314998652936) (lf 16175177963) (lf 16175177963))) (node (node (lf 13490004101) (lf 3506559) (lf 1044939579771912254) (lf 13490004101)) (node (lf 26941055115281) (lf 138546786926620) (lf 26941055115281) (lf 26941055115281)) (node (lf 9002984002601856041108) (lf 900819985864540214) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919390896) (lf 1044938477039058956) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10035389090457605734408) (lf 139651063988264) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 139101174472877) (lf 1144050653250650140) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810525) (lf 7822347334334842257472) (lf 1810525) (lf 1810525)) (node (lf 8523833451) (lf 114359142055956) (lf 8523833451) (lf 8523833451))) (node (node (lf 1777825) (lf 1116999922857476160) (lf 1777825) (lf 1777825)) (node (lf 15503843527) (lf 9298167906335885885470) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 116010423418930) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 846770199440212004) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3408225) (lf 127554758180906) (lf 1335443)) (node (lf 57727649128485) (lf 9150404794865009737744) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434569) (lf 9372062976718496792620) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574827) (lf 104462731952136) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 89620801110044) (lf 16376103028) (lf 1155085)) (node (lf 132504104607917) (lf 16912449564) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023635) (lf 9371846809433940754486) (lf 2023635) (lf 2023635)) (node (lf 8389566549) (lf 91268994875406) (lf 8389566549) (lf 8389566549))) (node (node (lf 114910844559501) (lf 13423370312) (lf 114910844559501) (lf 114910844559501)) (node (lf 69823216672799) (lf 9371720695450234617886) (lf 69823216672799) (lf 69823216672799)) (node (lf 778271) (lf 9298276011418640646208) (lf 778271) (lf 778271)) (node (lf 139105067245805) (lf 1044926383753330726) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1279072873654419468) (lf 1135023667417153620) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 99135754527527676485861384) (lf 16643981352) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 1728700) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 882808892064038948) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3195245) (lf 7231979457584931782704) (lf 10000375941)) (node (lf 59926403964965) (lf 9298059812248247402512) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858284177) (lf 16912449594) (lf 114912858284177) (lf 114912858284177)) (node (lf 1080995317913796814) (lf 738678309214519308) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11610988677) (lf 131952334995484) (lf 8781713156148537688168) (lf 11610988677)) (node (lf 7852154917) (lf 136347495383068) (lf 7852154917) (lf 7852154917)) (node (lf 16711885013) (lf 1116998268757737530) (lf 16711885013) (lf 16711885013)) (node (lf 8523817079) (lf 129751902421006) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 878307492667850806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 21475369008) (lf 9150404802561591132190) (lf 21475369008) (lf 21475369008)) (node (lf 843877) (lf 9298113889528636407886) (lf 843877) (lf 843877)) (node (lf 14093884494345342271550) (lf 1098975076840013872) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8191210140627843072142) (lf 79167521783824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7969930299079227113608) (lf 138546787074088) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 720654014831771656) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 127554355527716) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3506553) (lf 9003074054247129382960) (lf 13355786375)) (node (lf 103915728511141) (lf 927828389891653660) (lf 103915728511141) (lf 103915728511141)) (node (lf 679955) (lf 123159530176596) (lf 679955) (lf 679955)) (node (lf 13577312605488510795824) (lf 846770197829599244) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 927828394321764490) (lf 1116982328389730334) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16577454263) (lf 954876376337989660) (lf 16577454263) (lf 16577454263)) (node (lf 104576584825608356753915930) (lf 1080987063388209210) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693419988264583272) (lf 8560036929110215540756) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237127) (lf 131954482479162) (lf 1237127) (lf 1237127)) (node (lf 1613893) (lf 8855301933377975222302) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 14966390792) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 15570567272) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 8264852992934283558928) (lf 417827) (lf 417827)) (node (lf 15906513093) (lf 1117024657037197352) (lf 15906513093) (lf 15906513093)) (node (lf 7449960491) (lf 846766899026231304) (lf 7449960491) (lf 7449960491)) (node (lf 3522875) (lf 8560145025396877279270) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 936852087995236394) (lf 1106053)) (node (lf 100066766635142) (lf 9664151568) (lf 100066766635142) (lf 100066766635142)) (node (lf 100949364644899552838074382) (lf 900814488306401324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091621) (lf 7010564463514253410312) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739467) (lf 13087408144) (lf 1044942878306795588) (lf 1006739467)) (node (lf 62125695672337) (lf 900814488306286620) (lf 62125695672337) (lf 62125695672337)) (node (lf 729111) (lf 1135007169977466934) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 104463000387596) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059469) (lf 94568939208748) (lf 114908697059469) (lf 114908697059469)) (node (lf 16912982188) (lf 86865311236126) (lf 16912982188) (lf 16912982188)) (node (lf 8389369941) (lf 9298086860234290741312) (lf 8389369941) (lf 8389369941)) (node (lf 17114833147) (lf 747687708834709540) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080612379) (lf 1144021520621748288) (lf 2080612379) (lf 2080612379)) (node (lf 1646665) (lf 9372026940224896368670) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 14161313828) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 6567833613938326896676) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 134151828045866) (lf 2483101701)) (node (lf 10994736873683535806474) (lf 1008885487811117072) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843434513) (lf 116560447045686) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503521126143666995278) (lf 127552476479496) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 80999653353768227677749252) (lf 107213926793244) (lf 129755123646526) (lf 80999653353768227677749252)) (node (lf 131954281685164) (lf 900819985864507420) (lf 131954281685164) (lf 131954281685164)) (node (lf 1630359) (lf 9150539923744552026166) (lf 1630359) (lf 1630359)) (node (lf 139104664576213) (lf 8560081961807954444302) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6493974569610265067656) (lf 15033720928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 140200551833759) (lf 109961766567966) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 9150512912042392404040) (lf 1826975) (lf 1826975)) (node (lf 139104664395965) (lf 103365502828586) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10551960982613777399822) (lf 1135030264486920288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035271) (lf 864791188308672552) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 14966833214) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 1098981674178215972) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 9002866888664269963312) (lf 13221666949)) (node (lf 59926672416781) (lf 9371954874934276915216) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206729) (lf 116561118134336) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 103364831576076) (lf 1974385) (lf 1974385))) (node (node (lf 43432789811215) (lf 138551552344092) (lf 130857722298476) (lf 43432789811215)) (node (lf 169332575715348) (lf 954868679756480540) (lf 169332575715348) (lf 169332575715348)) (node (lf 1843417) (lf 1008916274136809530) (lf 1843417) (lf 1843417)) (node (lf 16712130803) (lf 792721505279934484) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190509573) (lf 1008913531129298998) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953575585) (lf 900806791725006878) (lf 12953575585) (lf 12953575585)) (node (lf 1892581) (lf 9150666041026793046100) (lf 1892581) (lf 1892581)) (node (lf 140204310388927) (lf 11946688562) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15100813471) (lf 864770297587531792) (lf 15100813471) (lf 15100813471)) (node (lf 8560262142083443753096) (lf 954868679756480552) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388489) (lf 6124985639985762959368) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391797) (lf 846770199574429734) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 855787295239290930) (lf 13356032135)) (node (lf 130304812916909) (lf 1116979577059786780) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728659) (lf 139652204838996) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 93467883945996) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9346855575561) (lf 1144003926154002462) (lf 9346855575561) (lf 9346855575561)) (node (lf 1581239) (lf 1144027563506122780) (lf 1581239) (lf 1581239)) (node (lf 2056413) (lf 1117024657037197370) (lf 2056413) (lf 2056413)) (node (lf 1693419988130267224) (lf 6567833605142233874452) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10671546503) (lf 138549404860474) (lf 10671546503) (lf 10671546503)) (node (lf 15369576645) (lf 8855337962174994251806) (lf 15369576645) (lf 15369576645)) (node (lf 7315726437) (lf 14966423564) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 15973220462) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 9664004112) (lf 1466531) (lf 1466531)) (node (lf 14832672909) (lf 1144050653250650152) (lf 14832672909) (lf 14832672909)) (node (lf 16040943819) (lf 90169080578056) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 8781695105466144456742) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 7231979454286396899370) (lf 1597573)) (node (lf 1035927981061849222) (lf 131951059927056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532684431) (lf 8265042159511796252716) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091565) (lf 882808890184990728) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403029131) (lf 864780748316999696) (lf 1071971073140834384) (lf 10403029131)) (node (lf 62126769446929) (lf 475164) (lf 62126769446929) (lf 62126769446929)) (node (lf 974871) (lf 7822284278442500816950) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 130851279847436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97317584773263) (lf 1008913530458210348) (lf 97317584773263) (lf 97317584773263)) (node (lf 35738356244511) (lf 1008893184392364062) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843421) (lf 9150539929242110165056) (lf 1843421) (lf 1843421)) (node (lf 17114816747) (lf 103365100175396) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579283) (lf 1117002671837872200) (lf 10671579283) (lf 10671579283)) (node (lf 57730333745221) (lf 11543085096) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003074085041038983332) (lf 14966669354) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522845) (lf 8707655926492527198244) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 9002812845468741419056) (lf 4630618117)) (node (lf 1053936882281627786) (lf 1143993478645497872) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192721) (lf 138550679928886) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090831) (lf 720654015100207116) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9887652997285959254020) (lf 107214597963804) (lf 130855037943876) (lf 9887652997285959254020)) (node (lf 1080969475564863632) (lf 1135007169977434140) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6510288981) (lf 9371954895824997842998) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 936852086116188174) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674638256168252850312) (lf 16644595832) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 139650863194270) (lf 136350046027806) (lf 139650863194270) (lf 139650863194270)) (node (lf 1585320401457348696) (lf 9150539933640156676168) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054572732) (lf 1062942981286101034) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88521357615247) (lf 1135039060579942512) (lf 88521357615247) (lf 88521357615247)) (node (lf 128107132035269) (lf 1135007169977434152) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 15839420524) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 8781505953182282924068) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 8560226095687728234544) (lf 1006706695)) (node (lf 97318390292621) (lf 9372062961325334003728) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 138551351017536) (lf 15101206673) (lf 15101206673)) (node (lf 62129856913489) (lf 1062937482385784844) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87420906365063) (lf 819744752982736926) (lf 87420906365063) (lf 87420906365063)) (node (lf 11437260579116744491030) (lf 1144019866924613660) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761931) (lf 1008919572671742010) (lf 761931) (lf 761931)) (node (lf 17114783987) (lf 1071944682177413140) (lf 17114783987) (lf 17114783987))) (node (node (lf 116558232961156) (lf 1144014371850010678) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115557105825) (lf 1080950779504181278) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876131) (lf 9298276029010826690656) (lf 1876131) (lf 1876131)) (node (lf 1148553160883421374) (lf 134153036365940) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12953329809) (lf 1116971880478375952) (lf 12953329809) (lf 12953329809)) (node (lf 1925323) (lf 1135012667535654952) (lf 1925323) (lf 1925323)) (node (lf 1117024664621465828) (lf 765699906710355976) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 96768163708966) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061023700435124228) (lf 3473789) (lf 7231979458684443410482) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 100059182333980) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762089264516544363790356) (lf 139653010145376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507191877809) (lf 9002803818478277361676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 44531361898505) (lf 100066497314856) (lf 44531361898505) (lf 44531361898505)) (node (lf 16644571318) (lf 1144030862041055260) (lf 16644571318) (lf 16644571318)) (node (lf 1826971) (lf 1144050653250650170) (lf 1826971) (lf 1826971)) (node (lf 16712114393) (lf 96766955749396) (lf 16712114393) (lf 16712114393))) (node (node (lf 1237141) (lf 927847087293972544) (lf 1237141) (lf 1237141)) (node (lf 15369674949) (lf 8265069173412979130398) (lf 15369674949) (lf 15369674949)) (node (lf 7852630117) (lf 14966439950) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 846768000416923684) (lf 3293453) (lf 3293453))) (node (node (lf 125905692565637) (lf 1008885487810969616) (lf 125905692565637) (lf 125905692565637)) (node (lf 990906280788394124) (lf 109962706092076) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 9224444023324234301610) (lf 7010510420318724866056) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178821) (lf 130853024677926) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 104465013653546) (lf 1597575)) (node (lf 26940786663433) (lf 819734300911386640) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125265038) (lf 9150512896649229615148) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676909) (lf 7231979435594699227144) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 1116999919636250640) (lf 15570796648) (lf 11476787339)) (node (lf 11216124835161333661712) (lf 14227767324) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1777863) (lf 9371810780636921724982) (lf 1777863) (lf 1777863)) (node (lf 68727597867093) (lf 855771899660582926) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 97316510998665) (lf 1335354) (lf 97316510998665) (lf 97316510998665)) (node (lf 69823350956063) (lf 1144001175226744862) (lf 69823350956063) (lf 69823350956063)) (node (lf 2072797) (lf 9298167925027583557696) (lf 2072797) (lf 2072797)) (node (lf 1711436586065756268) (lf 1098968479770247204) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10478164980977407000588) (lf 1008922871206674499) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135164195684672269221896) (lf 12885426216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 14161428530) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 7010564478907416199204) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3228009) (lf 936852088397889584) (lf 9463472261)) (node (lf 26941055131685) (lf 8855301925681393827856) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948559) (lf 14227767354) (lf 16174948559) (lf 16174948559)) (node (lf 140203773485263) (lf 6493920523659648335884) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11610988683) (lf 116559171977244) (lf 8781713142954398154832) (lf 11610988683)) (node (lf 133053122240674) (lf 113254932627484) (lf 133053122240674) (lf 133053122240674)) (node (lf 8120967257) (lf 900825483422728250) (lf 8120967257) (lf 8120967257)) (node (lf 1117027414004498644) (lf 107761669537806) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028272) (lf 7084369466302363254814) (lf 175926223028272) (lf 175926223028272)) (node (lf 8302034753247350751392) (lf 9298276015816687157320) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2089087) (lf 103365905481776) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 1144050655733727352) (lf 105014031999119) (lf 105014031999119)) (node (lf 128107668971721) (lf 116553870164008) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487820840) (lf 720652915320127496) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309867) (lf 8560226089090658467876) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617434119) (lf 3408249) (lf 8707908134668730171440) (lf 2617434119)) (node (lf 130303739125925) (lf 819741997224149020) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178546321) (lf 116562057658446) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695729) (lf 846766899294666764) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113810124955783) (lf 900827138461597726) (lf 113810124955783) (lf 113810124955783)) (node (lf 12282388647) (lf 1080973869248479260) (lf 12282388647) (lf 12282388647)) (node (lf 679963) (lf 1144027563506122810) (lf 679963) (lf 679963)) (node (lf 16577781943) (lf 846766899831537684) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080563207) (lf 113260637044794) (lf 2080563207) (lf 2080563207)) (node (lf 614467) (lf 7379562407478526738462) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 9372063014101892137072) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 12751994942) (lf 3227907) (lf 3227907))) (node (node (lf 1008911880453079184) (lf 711647909854298128) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15906513099) (lf 1135023662652096552) (lf 15906513099) (lf 15906513099)) (node (lf 1117024664621449416) (lf 1044923083607834632) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3359035) (lf 97867675353126) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205152083120300036) (lf 3383707) (lf 114361155321906) (lf 9740205152083120300036)) (node (lf 8707709976289488486540) (lf 116553870016540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 134704470204565) (lf 138555109113976) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 97865930522636) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 44533509398541) (lf 105564055535656) (lf 44533509398541) (lf 44533509398541)) (node (lf 11585104751532957909034) (lf 1144037459110920220) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2056395) (lf 8265042170506912530496) (lf 2056395) (lf 2056395)) (node (lf 8523849851) (lf 1098981673104474132) (lf 8523849851) (lf 8523849851))) (node (node (lf 1319061) (lf 1008913531800387648) (lf 1319061) (lf 1319061)) (node (lf 5302198343) (lf 9150539910550412492830) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 116009483894820) (lf 7852564517) (lf 7852564517)) (node (lf 3326223) (lf 8781397866791225835556) (lf 3326223) (lf 3326223))) (node (node (lf 125355399856260) (lf 1143993478645350416) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472298741900) (lf 138550008840236) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13429734148749317144620) (lf 846770197561163784) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342661) (lf 7231916403891613597738) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 8707664936990316838954) (lf 90117)) (node (lf 10847144904496058220550) (lf 9150359758868735950864) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100948774286038799349235726) (lf 8855256905078282829868) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484331) (lf 8560081958509419560968) (lf 16980484331) (lf 16980484331))) (node (node (lf 13490069641) (lf 3539327) (lf 1062953978281427006) (lf 13490069641)) (node (lf 62125695672361) (lf 139646432772124) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 927841584031416374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367650955440) (lf 1062952875548573708) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 79724190736521) (lf 13087637548) (lf 79724190736521) (lf 79724190736521)) (node (lf 12886450348) (lf 1144052852273938460) (lf 12886450348) (lf 12886450348)) (node (lf 6510321749) (lf 8265069192104676802624) (lf 6510321749) (lf 6510321749)) (node (lf 8523833403) (lf 127553281785876) (lf 8523833403) (lf 8523833403))) (node (node (lf 1777801) (lf 1135012670153392192) (lf 1777801) (lf 1777801)) (node (lf 13893165191) (lf 9371954882630858309662) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 14161510560) (lf 15638241445) (lf 15638241445)) (node (lf 3522833) (lf 7010528450110397169700) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3440993) (lf 9003074050948594499626) (lf 1597587)) (node (lf 57727112224777) (lf 9297978747454954586128) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523123217) (lf 12214288438) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574823) (lf 8560226073697495678984) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 15944059559947) (lf 107212987154460) (lf 8707800055974254477374) (lf 15944059559947)) (node (lf 132503030833297) (lf 17046683676) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728663) (lf 9150512902146787754038) (lf 1728663) (lf 1728663)) (node (lf 7852564565) (lf 846770197963816974) (lf 7852564565) (lf 7852564565))) (node (node (lf 97317584773257) (lf 13826023502) (lf 97317584773257) (lf 97317584773257)) (node (lf 106115691372703) (lf 100066161770526) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843423) (lf 9372062987713613070400) (lf 1843423) (lf 1843423)) (node (lf 139105067245757) (lf 11141382182) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 114912455614661) (lf 16912449576) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 1540191) (lf 16577847527) (lf 16577847527)) (node (lf 3227941) (lf 936852087592583204) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 8560145030894435418160) (lf 11074117765)) (node (lf 59926403964941) (lf 9371846788543219826704) (lf 59926403964941) (lf 59926403964941)) (node (lf 132506252353743) (lf 17046683706) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788374734) (lf 747685508469276684) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 774698310208405636) (lf 131954482479132) (lf 129757942218856) (lf 774698310208405636)) (node (lf 7852154901) (lf 139646432919580) (lf 7852154901) (lf 7852154901)) (node (lf 1777877) (lf 1135012667535654970) (lf 1777877) (lf 1777877)) (node (lf 8121147447) (lf 130851414065166) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 900827140072210486) (lf 1220629) (lf 1220629)) (node (lf 12953575613) (lf 9297978755151535980574) (lf 12953575613) (lf 12953575613)) (node (lf 876645) (lf 9298276019115222040654) (lf 876645) (lf 876645)) (node (lf 115457101795695841518534718) (lf 11812470832) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140077751713934) (lf 9663905808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560226109437932765320) (lf 139646432919592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 846754804398145544) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309873) (lf 129753378816036) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 129754184122416) (lf 11208351879)) (node (lf 97318390243469) (lf 954849988058529820) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 131955623329876) (lf 1745107) (lf 1745107)) (node (lf 13577312605488242360368) (lf 7231889365801174908940) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 927828394321764486) (lf 1116999920575774750) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12282290327) (lf 1008919572671741980) (lf 12282290327) (lf 12282290327)) (node (lf 1827037) (lf 1117015860944044090) (lf 1827037) (lf 1827037)) (node (lf 1693419988264583256) (lf 6494019607249497178132) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1499287) (lf 136347495383075) (lf 1499287) (lf 1499287)) (node (lf 11953940559313576148996) (lf 9150449838557864919070) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990819) (lf 116009215295500) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 1099008062188847212) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 9150296708473952649232) (lf 1351843) (lf 1351843)) (node (lf 14027366541) (lf 1135039055815114792) (lf 14027366541) (lf 14027366541)) (node (lf 16040960235) (lf 7010501413119470108680) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 104464745218086) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 1044938479052324906) (lf 1138821)) (node (lf 126456052375714) (lf 105562780467216) (lf 126456052375714) (lf 126456052375714)) (node (lf 131405666967751) (lf 1008900880973905964) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177957) (lf 8560090965708674318344) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885787659) (lf 819744752043212816) (lf 13154877508) (lf 2885787659)) (node (lf 35737416572945) (lf 1080958476085461020) (lf 35737416572945) (lf 35737416572945)) (node (lf 778263) (lf 1144014369366425654) (lf 778263) (lf 778263)) (node (lf 16443662515) (lf 127552744914956) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417992841) (lf 107213926907948) (lf 88520417992841) (lf 88520417992841)) (node (lf 138551351550124) (lf 864777994169024542) (lf 138551351550124) (lf 138551351550124)) (node (lf 6241820701) (lf 9371873836529263165504) (lf 6241820701) (lf 6241820701)) (node (lf 16980599027) (lf 765702107344224292) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378259) (lf 954873085252239432) (lf 1946378259) (lf 1946378259)) (node (lf 57729259987013) (lf 9298275992726942973982) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 14966620196) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 846773497975144484) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 7010564485504485965872) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 1080943082922786832) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192777) (lf 123157516910646) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573198) (lf 129751499767816) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 9887580933094851559428) (lf 1335324) (lf 130854635290686) (lf 9887580933094851559428)) (node (lf 131953275011216) (lf 954863182198259740) (lf 131953275011216) (lf 131953275011216)) (node (lf 2023575) (lf 9298113876334496874550) (lf 2023575) (lf 2023575)) (node (lf 139104933028069) (lf 96766553096206) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7674566190327676371080) (lf 15033172035) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105565935550622) (lf 116558836432926) (lf 105565935550622) (lf 105565935550622)) (node (lf 1843297) (lf 9371873840927309676616) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 855777398426681386) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10551960982613777367054) (lf 1144037461594194016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912455614601) (lf 954863182198259752) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 14966882372) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 12617809956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 104465416306736) (lf 13221798021)) (node (lf 59926403915789) (lf 9298239956233342550032) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948553) (lf 123158187999296) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 855771899526365196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961593089371192508422) (lf 139651063988252) (lf 134156257230956) (lf 9961593089371192508422)) (node (lf 169332575600660) (lf 1008911876090232860) (lf 169332575600660) (lf 169332575600660)) (node (lf 16711885001) (lf 1080973869248479290) (lf 16711885001) (lf 16711885001)) (node (lf 17114800375) (lf 103364831641620) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704491029) (lf 1080971125167358006) (lf 5704491029) (lf 5704491029)) (node (lf 106115691323553) (lf 927828389891883038) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925349) (lf 9298239993616737894484) (lf 1925349) (lf 1925349)) (node (lf 1148555360443678942) (lf 104466222415934) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 106113677910161) (lf 927820693310242832) (lf 106113677910161) (lf 106113677910161)) (node (lf 1663051) (lf 1008911876090232872) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 7010429355525432049672) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424565) (lf 93469628776486) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 1044938479589195826) (lf 7305658333200028598407)) (node (lf 130304007577741) (lf 1134993975837704220) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 131956428636256) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 846773496364531724) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 26939175854093) (lf 1144021518340046878) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711688375) (lf 1008922871206674460) (lf 16711688375) (lf 16711688375)) (node (lf 1810587) (lf 1135039055815114810) (lf 1810587) (lf 1810587)) (node (lf 16712130805) (lf 7010555462912068419604) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282224791) (lf 139648916504634) (lf 12282224791) (lf 12282224791)) (node (lf 13490495621) (lf 9150485867354883948574) (lf 13490495621) (lf 13490495621)) (node (lf 7852597349) (lf 122606285078542) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 16375873652) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 819734300642836496) (lf 1351717) (lf 1351717)) (node (lf 15906414733) (lf 100067101294636) (lf 15906414733) (lf 15906414733)) (node (lf 16040943787) (lf 6494001586253917896712) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 9003056034351061729318) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 8560145027595900534826) (lf 1138823)) (node (lf 26940786663461) (lf 136349106503696) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297862) (lf 8855337969871575646252) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177901) (lf 936852085713534984) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476770955) (lf 878307490117713936) (lf 13960183888) (lf 11476770955)) (node (lf 11215908654132547092496) (lf 12885426204) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 103367511432038938879508502) (lf 8265006136212335362102) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 134149814779916) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817679) (lf 1116999921515298860) (lf 114909770817679) (lf 114909770817679)) (node (lf 69823350956091) (lf 1080950779504033822) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980386013) (lf 9298113881832055013440) (lf 16980386013) (lf 16980386013)) (node (lf 1144052860663513322) (lf 855774099891798052) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 10671579275) (lf 1135017070347386952) (lf 10671579275) (lf 10671579275)) (node (lf 57729259970569) (lf 1116987273641295912) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 116011094638640) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 9002803831672416895012) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 97868346441776) (lf 2483200005)) (node (lf 1053936882281627786) (lf 7379562399781945344016) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12396716465226540187664) (lf 139650191573046) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 140203907735783) (lf 78074720927756) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9887652997286160605188) (lf 10939219996) (lf 8707908152260916215888) (lf 9887652997286160605188)) (node (lf 1466419) (lf 1144014369366392860) (lf 1466419) (lf 1466419)) (node (lf 5973385289) (lf 9298276005921082507318) (lf 5973385289) (lf 5973385289)) (node (lf 9298276040563618513108) (lf 1062952875682791438) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7674638256168252833928) (lf 16912769148) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1144019871287656606) (lf 138549069316126) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457348688) (lf 9298167929425630068808) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1139548160517701820) (lf 1098971778305130538) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 105014166282395) (lf 1144046259834699888) (lf 105014166282395) (lf 105014166282395)) (node (lf 114912455598217) (lf 1144014369366392872) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 15839518828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 9002866882067200196644) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3506545) (lf 8707800048277673082928) (lf 2617319431)) (node (lf 130304007577771) (lf 9372080975723843518480) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948497) (lf 139650862661696) (lf 16174948497) (lf 16174948497)) (node (lf 62129856913457) (lf 10738565132) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113809185431687) (lf 878301993499017246) (lf 113809185431687) (lf 113809185431687)) (node (lf 11437512784544503578662) (lf 927851479636181020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1007709) (lf 1080977167783411770) (lf 1007709) (lf 1007709)) (node (lf 16577880247) (lf 10738630676) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 1144021519950659638) (lf 1237015) (lf 1237015)) (node (lf 12953460897) (lf 1116979577060016158) (lf 12953460897) (lf 12953460897)) (node (lf 1925351) (lf 9372063005305799114848) (lf 1925351) (lf 1925351)) (node (lf 9408965512754617893054) (lf 1540256) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15100813457) (lf 1143993478645252112) (lf 15100813457) (lf 15100813457)) (node (lf 1663115) (lf 1144019866924613672) (lf 1663115) (lf 1663115)) (node (lf 1080992019110461640) (lf 792721504474628104) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408183) (lf 846774597621006374) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 8560145031993947045938) (lf 79791760605864921497911300)) (node (lf 6936768500368374268044) (lf 3892641820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632852) (lf 136355548954736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 96766418878476) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44533509398543) (lf 107214597963816) (lf 44533509398543) (lf 44533509398543)) (node (lf 34638576115755) (lf 1080987063388209180) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 1144052852273938490) (lf 1728715) (lf 1728715)) (node (lf 16712016089) (lf 846774596413046804) (lf 16712016089) (lf 16712016089))) (node (node (lf 1319063) (lf 954868685058244672) (lf 1319063) (lf 1319063)) (node (lf 14295801989) (lf 9150512888952648220702) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 116009215361044) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 7010510435711887654948) (lf 3326221) (lf 3326221))) (node (node (lf 94569074278532) (lf 1080943082922639376) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062963874826322060) (lf 123156845821996) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1941613) (lf 8560036922513145774088) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 134151559610406) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 8707746001783609655338) (lf 1204363)) (node (lf 57727649128487) (lf 7084369458605781860368) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092016033906830) (lf 9150593961442522431532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484269) (lf 8560145008904202862600) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476885643) (lf 1135014318145765392) (lf 1071986466303623276) (lf 11476885643)) (node (lf 11216124835161333628944) (lf 15033171996) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 2023641) (lf 8265042165009354391606) (lf 2023641) (lf 2023641)) (node (lf 8389599349) (lf 10738581518) (lf 8389599349) (lf 8389599349))) (node (node (lf 114908697043081) (lf 1597498) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638576148511) (lf 94568603549726) (lf 34638576148511) (lf 34638576148511)) (node (lf 794719) (lf 9371954901322555981888) (lf 794719) (lf 794719)) (node (lf 1711436586065756252) (lf 11007164452) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1279072873654468628) (lf 1008922877850550356) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135754491495030974873608) (lf 13825065000) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040927463) (lf 14966734898) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 8560090981101837107236) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 1044938479454978096) (lf 10000343173)) (node (lf 26941055131661) (lf 9150449830861283524624) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448465) (lf 15033172026) (lf 14027448465) (lf 14027448465)) (node (lf 140203773452495) (lf 7010429357724455305228) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 95117487743109) (lf 116561319460892) (lf 129756331606096) (lf 95117487743109)) (node (lf 1089971177395601554) (lf 116553870163996) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901705) (lf 927847081589604410) (lf 8120901705) (lf 8120901705)) (node (lf 1135041812513980628) (lf 114358739402766) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10403111059) (lf 100066497347638) (lf 10403111059) (lf 10403111059)) (node (lf 21475369022) (lf 7379517371482252951582) (lf 21475369022) (lf 21475369022)) (node (lf 1013431976714764448) (lf 9372062992111659581512) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14093884496544902529118) (lf 855780696961564720) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191075032088930599054) (lf 1144050657881211000) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107132035209) (lf 123151745237032) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 846753704886501384) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326251) (lf 114360215797796) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3424633) (lf 8781695110963702595632) (lf 9597689991)) (node (lf 103915460059277) (lf 86865311154204) (lf 103915460059277) (lf 103915460059277)) (node (lf 132506252353681) (lf 131955220676686) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722499121) (lf 8707601870102859120652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 711647915559436422) (lf 954870333990141982) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282388631) (lf 1117002666804314140) (lf 12282388631) (lf 12282388631)) (node (lf 1007691) (lf 1008922871206674490) (lf 1007691) (lf 1007691)) (node (lf 9372063017957968363702) (lf 7010501419716539875348) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3691241495) (lf 123156241842234) (lf 3691241495) (lf 3691241495)) (node (lf 1614019) (lf 7600923336363444011038) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 9372081028500401651824) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 1044949473497514064) (lf 3252619) (lf 3252619))) (node (node (lf 303139) (lf 7084261372214724771856) (lf 303139) (lf 303139)) (node (lf 13624713357) (lf 1080987063388209192) (lf 13624713357) (lf 13624713357)) (node (lf 7449976939) (lf 10738532360) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 855787294433984550) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9731907719) (lf 3408255) (lf 129754318340146) (lf 9731907719)) (node (lf 8707709974640019669132) (lf 123151745089564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 139654620758136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587536) (lf 855787292689154060) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 44533509398537) (lf 123156241842216) (lf 44533509398537) (lf 44533509398537)) (node (lf 11585104751532957909018) (lf 1117024657037197340) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1663131) (lf 8855337980866691924032) (lf 1663131) (lf 1663131)) (node (lf 8389615723) (lf 12617678868) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220745) (lf 1080969474624847936) (lf 1220745) (lf 1220745)) (node (lf 13893181639) (lf 9298113863140357341214) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 122606553661476) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 9002758795676143108132) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 94567664025616) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 139649520484396) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590572) (lf 7010528434717234380808) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424585) (lf 8560081977201117233194) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 97867943788586) (lf 90119)) (node (lf 88859811120682653817520134) (lf 9371720687753653223440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465358) (lf 9150404810258172526636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 96766150443016) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900799099506311300) (lf 107212047613968) (lf 12752224318) (lf 900799099506311300)) (node (lf 35737416605713) (lf 11543085084) (lf 35737416605713) (lf 35737416605713)) (node (lf 729159) (lf 1008906378532044854) (lf 729159) (lf 729159)) (node (lf 1085497268139327664) (lf 12617613324) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88520417992845) (lf 819749701120606252) (lf 88520417992845) (lf 88520417992845)) (node (lf 16913006781) (lf 10603528222) (lf 16913006781) (lf 16913006781)) (node (lf 8389402717) (lf 8855365002464456196160) (lf 8389402717) (lf 8389402717)) (node (lf 8255332411) (lf 129752305074196) (lf 8255332411) (lf 8255332411))) (node (node (lf 972865490509791368) (lf 1135014321366990912) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 15503777927) (lf 9150666011339979096094) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 1728672) (lf 16443613413) (lf 16443613413)) (node (lf 3358995) (lf 8707628904894762926116) (lf 3358995) (lf 3358995)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 129753781469226) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 9371765723749927010320) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192783) (lf 105565330604086) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 114358336749576) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 15944059559941) (lf 10939072540) (lf 114361960628286) (lf 15944059559941)) (node (lf 132504104607889) (lf 100059450884124) (lf 132504104607889) (lf 132504104607889)) (node (lf 1827015) (lf 9298086854736732602422) (lf 1827015) (lf 1827015)) (node (lf 139104933028083) (lf 93468018163726) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114910844559497) (lf 14228676692) (lf 114910844559497) (lf 114910844559497)) (node (lf 140200686117047) (lf 10603675678) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827023) (lf 9372081002112122585152) (lf 1827023) (lf 1827023)) (node (lf 139105067180221) (lf 792727003643379754) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10551960965571011592206) (lf 1080987068958376032) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595147973) (lf 17046683688) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1827004) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 1044938478649671716) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 8707718983484380266544) (lf 13221601413)) (node (lf 26941055082509) (lf 9298086833846011674640) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573265) (lf 109964048269376) (lf 123709085573265) (lf 123709085573265)) (node (lf 1144046262788341966) (lf 765699906978791436) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1171471) (lf 136350381572124) (lf 130857453863016) (lf 1171471)) (node (lf 7852040213) (lf 900825483422728220) (lf 7852040213) (lf 7852040213)) (node (lf 15101272265) (lf 1144019866924613690) (lf 15101272265) (lf 15101272265)) (node (lf 7986896951) (lf 738678309751390228) (lf 7986896951) (lf 7986896951))) (node (node (lf 46731190509587) (lf 954870335600754742) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115691421873) (lf 9371765731446508404766) (lf 106115691421873) (lf 106115691421873)) (node (lf 876647) (lf 9298167936022699835476) (lf 876647) (lf 876647)) (node (lf 140204578889967) (lf 103366039699506) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10805829777) (lf 819734300642738192) (lf 10805829777) (lf 10805829777)) (node (lf 8560262138234951729288) (lf 900825483422728232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 7010402333927667777544) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326257) (lf 130852890460196) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 130853695766576) (lf 13355835527)) (node (lf 130304007577765) (lf 1008893184392282140) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728707) (lf 136353669906516) (lf 1728707) (lf 1728707)) (node (lf 13577312604388730732592) (lf 8707628891700623392780) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 927828394254614662) (lf 1134996726899245086) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16577388711) (lf 1080977167783411740) (lf 16577388711) (lf 16577388711)) (node (lf 1810643) (lf 1135030259721961530) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 8707628896098669903892) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671546515) (lf 136350381572154) (lf 10671546515) (lf 10671546515)) (node (lf 11953940565910645915652) (lf 9298023791147809767454) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 122606285062156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 15839002732) (lf 3227913) (lf 3227913))) (node (node (lf 1368227) (lf 9297870661063897497616) (lf 1368227) (lf 1368227)) (node (lf 15906513037) (lf 1144046255204073512) (lf 15906513037) (lf 15906513037)) (node (lf 15906726059) (lf 8560027915313891016712) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 107763280150566) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1062952877561839658) (lf 1204357)) (node (lf 126455045701766) (lf 116557896908816) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912858267791) (lf 1116987273641410604) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823917) (lf 97865662087176) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885804043) (lf 878301992559493136) (lf 1044949475376562256) (lf 2885804043)) (node (lf 62126769446953) (lf 1116987273641295900) (lf 62126769446953) (lf 62126769446953)) (node (lf 974919) (lf 7379562420672666271798) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 9003074034455920082956) (lf 16577880243) (lf 16577880243))) (node (node (lf 97316511015049) (lf 954857689941966892) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564735) (lf 900806791724859422) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 8265096213702441074752) (lf 8389369885) (lf 8389369885)) (node (lf 16980599019) (lf 792723705108496420) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 1008916280780783688) (lf 3959660571) (lf 3959660571)) (node (lf 57729796874309) (lf 9372062969021915398174) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 14966636582) (lf 16443547813) (lf 16443547813)) (node (lf 3473693) (lf 7010555471708161441828) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 8560090987698906873904) (lf 1409392645)) (node (lf 94569476931722) (lf 1116971880478621712) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750363153) (lf 131953610063926) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541540430) (lf 130851011411976) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 9887652990688889487364) (lf 1597468) (lf 134153170223166) (lf 9887652990688889487364)) (node (lf 1080969475564863632) (lf 1008906378532012060) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076798002143725928598) (lf 9150593966940080570422) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028053) (lf 846774596010393614) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638247921714299016) (lf 15033983072) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 139650863194294) (lf 123155906297886) (lf 139650863194294) (lf 139650863194294)) (node (lf 12986944728738600517712) (lf 8265096218100487585864) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054703836) (lf 882798996190953514) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664369572064459407374) (lf 1144037463741677664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128106595147913) (lf 1008906378532012072) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 15570985064) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 8560145024297365651492) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3375473) (lf 8707746005082144538672) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 9372026932528314974224) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399313) (lf 131954281152576) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946257) (lf 882793497290637324) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87420906365067) (lf 10940039198) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 1080969471201902620) (lf 1499191) (lf 1499191)) (node (lf 1777865) (lf 1117002666804314170) (lf 1777865) (lf 1777865)) (node (lf 16712130791) (lf 855771900063236116) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 1116999922186387510) (lf 14295408787) (lf 14295408787)) (node (lf 12953559217) (lf 954849988058759198) (lf 12953559217) (lf 12953559217)) (node (lf 1990885) (lf 9298276022413756923988) (lf 1990885) (lf 1990885)) (node (lf 1148555360443547838) (lf 107764757299268) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123705863954577) (lf 1008885487810871312) (lf 123705863954577) (lf 123705863954577)) (node (lf 12175328513094792527882) (lf 1080969471201902632) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803273) (lf 81372987424776) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506485) (lf 846773498109362214) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1098981675117740082) (lf 1122313)) (node (lf 103915460010125) (lf 1144001175226662940) (lf 103915460010125) (lf 103915460010125)) (node (lf 51133264076821) (lf 136354475212896) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192074449) (lf 7231916387398939181068) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361898509) (lf 1335336) (lf 44531361898509) (lf 44531361898509)) (node (lf 2039991) (lf 1117009263874179100) (lf 2039991) (lf 2039991)) (node (lf 1827019) (lf 1144046255204073530) (lf 1827019) (lf 1827019)) (node (lf 16712130793) (lf 8707655917696434176020) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282159239) (lf 900825489529700416) (lf 12282159239) (lf 12282159239)) (node (lf 125908377215173) (lf 9298059819944828796958) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1004417075643023374) (lf 7047258181) (lf 7047258181)) (node (lf 3195149) (lf 6494001601647080685604) (lf 3195149) (lf 3195149))) (node (node (lf 3020234789) (lf 79168729841680) (lf 3020234789) (lf 3020234789)) (node (lf 15906611341) (lf 11543199788) (lf 15906611341) (lf 15906611341)) (node (lf 16846250155) (lf 6567788562548890320904) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 127554489745446) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 8707718980185845383210) (lf 1204359)) (node (lf 22542605918217) (lf 138548129792016) (lf 22542605918217) (lf 22542605918217)) (node (lf 8191291231262545068174) (lf 9150485875051465343020) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484325) (lf 1044938476770623496) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 900827137522073616) (lf 1062977068025610344) (lf 13624254603)) (node (lf 11216124835161333661736) (lf 13422362652) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777875) (lf 9150449851752004452406) (lf 1777875) (lf 1777875)) (node (lf 68727597867123) (lf 81373390077966) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 114910844559503) (lf 12215148598) (lf 114910844559503) (lf 114910844559503)) (node (lf 35738356211743) (lf 1116979577059868702) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810645) (lf 8855446067257749012544) (lf 1810645) (lf 1810645)) (node (lf 2072701) (lf 1044925284241702948) (lf 2072701) (lf 2072701))) (node (node (lf 86871821664394) (lf 1144024269602144328) (lf 86871821664394) (lf 86871821664394)) (node (lf 57729796874249) (lf 12214255656) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 14161412144) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 96768029491236) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 855787295105073200) (lf 4630683653)) (node (lf 128654337392778) (lf 7600923328666862616592) (lf 128654337392778) (lf 128654337392778)) (node (lf 14027448521) (lf 12885426234) (lf 14027448521) (lf 14027448521)) (node (lf 132507192058063) (lf 720657313635139596) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95117487743115) (lf 13086703644) (lf 8781695128555888640080) (lf 95117487743115)) (node (lf 3959873587) (lf 105557411708956) (lf 3959873587) (lf 3959873587)) (node (lf 8120901717) (lf 9372062982216054931510) (lf 8120901717) (lf 8120901717)) (node (lf 1135043461982863588) (lf 12617629710) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 139648580960286) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 9150666034429723279432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9335178535360133824700) (lf 11409817642) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014166282383) (lf 1135043456478969976) (lf 105014166282383) (lf 105014166282383)) (node (lf 128107668906181) (lf 105557411708968) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 15973736558) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195179) (lf 104464611000356) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 8781587024572645507120) (lf 4764803079)) (node (lf 103915460059301) (lf 86864103194652) (lf 103915460059301) (lf 103915460059301)) (node (lf 132506252353737) (lf 123158724870216) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 6272631652368769122316) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113810124972175) (lf 89620801339422) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512784544503578646) (lf 954873077803057180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761883) (lf 1117005965339246650) (lf 761883) (lf 761883)) (node (lf 17114783975) (lf 6125057704176870785044) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080563219) (lf 109962102112314) (lf 2080563219) (lf 2080563219)) (node (lf 869299194305052832) (lf 1134993975837933598) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990887) (lf 9372081019704308629600) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1062953976402378814) (lf 3187075) (lf 3187075))) (node (node (lf 15101075617) (lf 86871082516496) (lf 15101075617) (lf 15101075617)) (node (lf 13893197963) (lf 1144024264971190312) (lf 13893197963) (lf 13893197963)) (node (lf 1117020816129425608) (lf 103364831543304) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506487) (lf 7010564480006927826982) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205152082650513412) (lf 3539325) (lf 9002866889763781591090) (lf 9740205152082650513412)) (node (lf 8707709976289488486564) (lf 105557411561500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726246480931749908) (lf 138554572243056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856689) (lf 7010564465713276665868) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 26939175837705) (lf 10939220008) (lf 26939175837705) (lf 26939175837705)) (node (lf 67623924949035) (lf 1117015860944044060) (lf 67623924949035) (lf 67623924949035)) (node (lf 2056403) (lf 7600959383852160712768) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 7010564470111323176980) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1237129) (lf 954870336271843392) (lf 1237129) (lf 1237129)) (node (lf 8412670170696942895236) (lf 9371873817837565493278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 14161182740) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 7674593222366639472676) (lf 3162383) (lf 3162383))) (node (node (lf 125355869642914) (lf 1116971880478474256) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062970472298791052) (lf 131952938975276) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 68727060930605) (lf 8781397851398063046664) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 846773498377797674) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 107763548586026) (lf 1335435)) (node (lf 57727112241161) (lf 7379517363785671557136) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 9371954890327439704108) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 8707718961494147710984) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624500363) (lf 1144003925214478352) (lf 15839232108) (lf 13624500363)) (node (lf 91882494649641645356941328) (lf 16107044892) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1777815) (lf 9150485880549023481910) (lf 1777815) (lf 1777815)) (node (lf 8121131093) (lf 846766899428884494) (lf 8121131093) (lf 8121131093))) (node (node (lf 97317584773261) (lf 12886237248) (lf 97317584773261) (lf 97317584773261)) (node (lf 69823216705591) (lf 774706001218994206) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 9150666030031676768320) (lf 778319) (lf 778319)) (node (lf 1711436586065690716) (lf 765703206855852070) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1279072873654468620) (lf 1080980471888609364) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527523827993837576) (lf 15033172008) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577798375) (lf 122608298721342) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 97867541135396) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 1062952877964492848) (lf 11074084997)) (node (lf 59926672416811) (lf 9298023783451228373008) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085573321) (lf 16107044922) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762366017742) (lf 8707529812508821061644) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9731940485) (lf 123156241842204) (lf 130855843250256) (lf 9731940485)) (node (lf 133052920774802) (lf 123151745237020) (lf 133052920774802) (lf 133052920774802)) (node (lf 15101272277) (lf 1008911876090232890) (lf 15101272277) (lf 15101272277)) (node (lf 1135043461982748884) (lf 9003056021156922195982) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12013723795) (lf 107214597996598) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 7822239229252087496734) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714698912) (lf 9372081006510169096264) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14093884496544902398014) (lf 1044931881311469616) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140627843104918) (lf 1144052856904466556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906121) (lf 131948912001064) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487591464) (lf 7010393326728413020168) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178801) (lf 8781695104366632828964) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 127555160834096) (lf 10134560903)) (node (lf 130304812884139) (lf 864777994168942620) (lf 130304812884139) (lf 130304812884139)) (node (lf 8855446076609906933904) (lf 136353267253326) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129454063665) (lf 90169349013516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600770206283894702214) (lf 1008913529518686238) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16577388723) (lf 1135017065582231580) (lf 16577388723) (lf 16577388723)) (node (lf 614427) (lf 1117009263874179130) (lf 614427) (lf 614427)) (node (lf 2039929) (lf 8560027921910960783380) (lf 2039929) (lf 2039929))) (node (node (lf 1237139) (lf 123158389325882) (lf 1237139) (lf 1237139)) (node (lf 1630403) (lf 7822284265248361283614) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 9372081032898448162936) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 13959954512) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 7379409277394614468624) (lf 319523) (lf 319523)) (node (lf 15906463885) (lf 1117015860944044072) (lf 15906463885) (lf 15906463885)) (node (lf 7315742795) (lf 6125057697579801018376) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 1044938478783889446) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13490004103) (lf 3441023) (lf 134152364916786) (lf 13490004103)) (node (lf 8707709976289488437388) (lf 131948911853596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117540287063797563540) (lf 139654889193596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587504) (lf 882808890453426188) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10035389090457605750796) (lf 123158389325864) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11585104751532957843482) (lf 1144046255204073500) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056347) (lf 9150485886046581620800) (lf 2056347) (lf 2056347)) (node (lf 8389615675) (lf 9002866873271107174420) (lf 8389615675) (lf 8389615675))) (node (node (lf 1777813) (lf 1080971125838446656) (lf 1777813) (lf 1777813)) (node (lf 15503794375) (lf 8855446048566051340318) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 122606956314666) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 91270471270436) (lf 3408145) (lf 3408145))) (node (node (lf 30239321546759) (lf 774698304637599760) (lf 30239321546759) (lf 30239321546759)) (node (lf 61028331806735) (lf 819749694074175532) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788193594314358828) (lf 93467615510536) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3457353) (lf 8707655929791062081578) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 882808892466692138) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 100065222246416) (lf 127005875298439) (lf 127005875298439)) (node (lf 100949364644900102929432590) (lf 9371765739143089799212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726061) (lf 846774595607740424) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 878288798419763216) (lf 936856487249707076) (lf 1138699)) (node (lf 62126769446957) (lf 819749693805658140) (lf 62126769446957) (lf 62126769446957)) (node (lf 974937) (lf 1116992771199549494) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 9002866868873060663308) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316511015053) (lf 878301994438541356) (lf 97316511015053) (lf 97316511015053)) (node (lf 138551351550124) (lf 819741997224230942) (lf 138551351550124) (lf 138551351550124)) (node (lf 6510321693) (lf 9150512907644345892928) (lf 6510321693) (lf 6510321693)) (node (lf 8255266875) (lf 134150351650836) (lf 8255266875) (lf 8255266875))) (node (node (lf 1269787) (lf 1144019869408149568) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 9298239963929923944478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 1826976) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 93469494558756) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3490145) (lf 130853293113386) (lf 872488965)) (node (lf 1400875) (lf 864770297587777552) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 113261912113206) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503584177088541573222) (lf 8781695088973470040072) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 24740957921293) (lf 13086556188) (lf 127556100358206) (lf 24740957921293)) (node (lf 105564995944592) (lf 864791188308672540) (lf 105564995944592) (lf 105564995944592)) (node (lf 2023623) (lf 8265096208204882935862) (lf 2023623) (lf 2023623)) (node (lf 136905641320661) (lf 846773496498749454) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 114910844690577) (lf 15033172003) (lf 114910844690577) (lf 114910844690577)) (node (lf 140200686117023) (lf 105563719991326) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089183) (lf 7822347338732888768584) (lf 2089183) (lf 2089183)) (node (lf 139104664527037) (lf 801734202898137130) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10551960982613777399830) (lf 1117015865977405536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 110514274869385) (lf 100059450884136) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 14161526846) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 1062952877159186468) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3342701) (lf 8781505959779352690736) (lf 11074183301)) (node (lf 59926672416805) (lf 9150539902853831098384) (lf 59926672416805) (lf 59926672416805)) (node (lf 132505178595473) (lf 113262583201856) (lf 132505178595473) (lf 132505178595473)) (node (lf 1144045712696983758) (lf 792721504743063564) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 17043571204103) (lf 136352529055772) (lf 134155988795496) (lf 17043571204103)) (node (lf 169328146415636) (lf 927847081589604380) (lf 169328146415636) (lf 169328146415636)) (node (lf 16711950553) (lf 927851479636181050) (lf 16711950553) (lf 16711950553)) (node (lf 8523800631) (lf 765699907515662356) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704425491) (lf 1008906383028650038) (lf 5704425491) (lf 5704425491)) (node (lf 12953575601) (lf 864777994169171998) (lf 12953575601) (lf 12953575601)) (node (lf 106994141370981130044981282) (lf 9371954912317672259668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204578824383) (lf 855781796473192498) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12953329823) (lf 79168729743376) (lf 12953329823) (lf 12953329823)) (node (lf 8560262142083443769480) (lf 927847081589604392) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803301) (lf 78074452492296) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375413) (lf 134151425392676) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 134152230699056) (lf 11208417415)) (node (lf 103915728511117) (lf 1080950779503951900) (lf 103915728511117) (lf 103915728511117)) (node (lf 1990867) (lf 138552693194836) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 9002776796880513089548) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 1135014319085289502) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1117005965339246620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1144037459110920250) (lf 1810635) (lf 1810635)) (node (lf 1693419988264484952) (lf 93468420816916) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12282159251) (lf 136352529055802) (lf 12282159251) (lf 12282159251)) (node (lf 14295834821) (lf 9371810767442782191646) (lf 14295834821) (lf 14295834821)) (node (lf 1876069) (lf 14161117196) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 1099009161700474990) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 9371657637358869921808) (lf 1400995) (lf 1400995)) (node (lf 15906611397) (lf 1135043453861691432) (lf 15906611397) (lf 15906611397)) (node (lf 16846282987) (lf 8781388844198808289288) (lf 16846282987) (lf 16846282987)) (node (lf 3408193) (lf 8560226090190170095654) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 12617859114) (lf 1335429)) (node (lf 1035927981061849222) (lf 123154966773776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967695) (lf 1144008871808286764) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980517101) (lf 855787292420718600) (lf 16980517101) (lf 16980517101))) (node (node (lf 9597722763) (lf 89619861815312) (lf 1062963873886077008) (lf 9597722763)) (node (lf 62125695639569) (lf 12214255644) (lf 62125695639569) (lf 62125695639569)) (node (lf 581655) (lf 7600923349557583544374) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 129751768203276) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059465) (lf 1008900885470511148) (lf 114908697059465) (lf 114908697059465)) (node (lf 35738356244535) (lf 954849988058611742) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 8855392024062220468288) (lf 15101305045) (lf 15101305045)) (node (lf 17114816755) (lf 801730904363253796) (lf 17114816755) (lf 17114816755))) (node (node (lf 3959676955) (lf 1080973874818842696) (lf 3959676955) (lf 3959676955)) (node (lf 44535120437257) (lf 9372080983420424912926) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 14161362986) (lf 15369543845) (lf 15369543845)) (node (lf 3490077) (lf 8560081973902582349860) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3228003) (lf 8707664940288851722288) (lf 2483134469)) (node (lf 128654404575394) (lf 1134986279256539152) (lf 128654404575394) (lf 128654404575394)) (node (lf 62127843385361) (lf 136351656640566) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735787) (lf 134149546344456) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887652997286160605194) (lf 100066497314844) (lf 129755526299716) (lf 9887652997286160605194)) (node (lf 131954281685136) (lf 1116992771199516700) (lf 131954281685136) (lf 131954281685136)) (node (lf 1777753) (lf 9298167919530025418806) (lf 1777753) (lf 1777753)) (node (lf 136905641205973) (lf 97866064740366) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7674638256168252850316) (lf 16107724912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1144019871287656606) (lf 131951999451166) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12986944728738600517712) (lf 8855392028460266979400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054703804) (lf 1044928582776586282) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88521357615255) (lf 1117024662070427760) (lf 88521357615255) (lf 88521357615255)) (node (lf 119311039013061) (lf 1116992771199516712) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 15571083368) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 8707718976887310499876) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3457393) (lf 107763951239216) (lf 1105927)) (node (lf 103915728511147) (lf 9298275985030361579536) (lf 103915728511147) (lf 103915728511147)) (node (lf 16175079633) (lf 136352327729216) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946225) (lf 1044923083876270092) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113809185431691) (lf 13087522846) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638307680295) (lf 1116998268757737500) (lf 34638307680295) (lf 34638307680295)) (node (lf 2040025) (lf 1135017065582231610) (lf 2040025) (lf 2040025)) (node (lf 16712130743) (lf 1062937482922655764) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 1135014320695902262) (lf 14295408773) (lf 14295408773)) (node (lf 12953559201) (lf 1008893184392511518) (lf 12953559201) (lf 12953559201)) (node (lf 1876163) (lf 9372026976508780085344) (lf 1876163) (lf 1876163)) (node (lf 1148555359906676926) (lf 127555966599272) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 123708011454623) (lf 1080943082922541072) (lf 123708011454623) (lf 123708011454623)) (node (lf 1695947) (lf 1116998268757737512) (lf 1695947) (lf 1695947)) (node (lf 9150666052579048063176) (lf 738678308946083848) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522869) (lf 8560081975002093977638) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 12617924658) (lf 40134926016521)) (node (lf 130304812884133) (lf 327708) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135043605) (lf 138553498501216) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 8707655913298387664908) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 26939175854089) (lf 1597480) (lf 26939175854089) (lf 26939175854089)) (node (lf 2040001) (lf 1135023662652096540) (lf 2040001) (lf 2040001)) (node (lf 2056415) (lf 1135043453861691450) (lf 2056415) (lf 2056415)) (node (lf 16712114409) (lf 9002803822876323872788) (lf 16712114409) (lf 16712114409))) (node (node (lf 10805764245) (lf 900827140743299136) (lf 10805764245) (lf 10805764245)) (node (lf 117111478853765) (lf 9371846796239801221150) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 14161133582) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 6567788577942053109796) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 864770297587630096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062970472298791108) (lf 105564659515436) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 15772246187) (lf 846767998537875464) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 129753513033766) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 8781505956480817807402) (lf 1335431)) (node (lf 57727112241189) (lf 139647641436176) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297806) (lf 9371846803936382615596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590573) (lf 12617580552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403045515) (lf 1008913528579162128) (lf 1071984267280367720) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 13825064988) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1827033) (lf 9298023804341949300790) (lf 1827033) (lf 1827033)) (node (lf 68727329415253) (lf 792721504877281294) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88520417976457) (lf 13087719478) (lf 88520417976457) (lf 88520417976457)) (node (lf 69823350956087) (lf 1134993975837786142) (lf 69823350956087) (lf 69823350956087)) (node (lf 16980353237) (lf 9150593972437638709312) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347548) (lf 1062939682751217700) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279038238836817932) (lf 1008922871206674467) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99135754527527676485877828) (lf 475176) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 14966718512) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 846774597486788644) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 882808892869345328) (lf 4630814725)) (node (lf 1417261) (lf 8265006115321614434320) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 13422362682) (lf 15101206735) (lf 15101206735)) (node (lf 140203907735759) (lf 6272559594774731063308) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9731940491) (lf 105564055535644) (lf 127557308317776) (lf 9731940491)) (node (lf 100067571941522) (lf 109955995090972) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510288969) (lf 9372080996614564446262) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461982863572) (lf 104463134605326) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 82814444134824463330082835) (lf 17046986878) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 175926223028272) (lf 819741997492781086) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714764496) (lf 9372026963314640552008) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139544861982818492) (lf 801737501433020464) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 105014032031887) (lf 1135043458626453624) (lf 105014032031887) (lf 105014032031887)) (node (lf 128106595131529) (lf 109955995090984) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 16376389748) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244331) (lf 107763145932836) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617368583) (lf 3375481) (lf 114361021104176) (lf 2617368583)) (node (lf 95119232770189) (lf 10603446300) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 139651399532616) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722695761) (lf 6493992581253686394892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113810124955787) (lf 878307491057238046) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819292339) (lf 1008916274136809500) (lf 12819292339) (lf 12819292339)) (node (lf 680011) (lf 1135020364117164090) (lf 680011) (lf 680011)) (node (lf 17114783927) (lf 6493992585651732906004) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691175955) (lf 109964249595962) (lf 3691175955) (lf 3691175955)) (node (lf 565315) (lf 1144001175226892318) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 9298276037806919712880) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 1098982773421408318) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454609) (lf 6715326490739862650896) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027415749) (lf 1117009263874179112) (lf 14027415749) (lf 14027415749)) (node (lf 1117024664621465800) (lf 855771899257929736) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522871) (lf 8560090982201348735014) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205152083120300038) (lf 3359103) (lf 104465550524466) (lf 9740205152083120300038)) (node (lf 8707655931444491223180) (lf 109955994943516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134704738771093) (lf 139654083887216) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507057660081) (lf 8707664920497642422284) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 44531361882121) (lf 13086703656) (lf 44531361882121) (lf 44531361882121)) (node (lf 11584834533905444192282) (lf 1135030259721961500) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1728667) (lf 7822320312737077985344) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 97866467393556) (lf 2056315) (lf 2056315))) (node (node (lf 10805747849) (lf 1008911880586788928) (lf 10805747849) (lf 10805747849)) (node (lf 1630279) (lf 8265096195010743402526) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 14966489108) (lf 7852564549) (lf 7852564549)) (node (lf 3293455) (lf 8560036937906308562980) (lf 3293455) (lf 3293455))) (node (node (lf 1026915284114751620) (lf 1134986279256391696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970471896088716) (lf 136350985551916) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 110016824881924623630630956) (lf 91268592222216) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293509) (lf 7010555475006696325162) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 114360618450986) (lf 1597579)) (node (lf 26940786647049) (lf 8264961079325340647440) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412361) (lf 9150666019036560490540) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 9002866866674037407752) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 1144021517400522768) (lf 15973449838) (lf 7453250302387237781643)) (node (lf 106114751766673) (lf 16643981340) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728711) (lf 9298059833138968330294) (lf 1728711) (lf 1728711)) (node (lf 68727329300565) (lf 90169483231246) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 114909770817677) (lf 13087801408) (lf 114909770817677) (lf 114909770817677)) (node (lf 69823216705567) (lf 9150359766565317345310) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 9372026958916594040896) (lf 1040479) (lf 1040479)) (node (lf 1711436585663037532) (lf 103365234393126) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10478164980977407000588) (lf 1117009268907638868) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877768) (lf 16107044904) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 1540179) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 855787294299766820) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3178861) (lf 12617908272) (lf 13221568645)) (node (lf 24741897609229) (lf 9371810759746200797200) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595529) (lf 16643981370) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788374758) (lf 81373255860236) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11611021453) (lf 123158389325852) (lf 134154378182736) (lf 11611021453)) (node (lf 3422855189) (lf 131948912001052) (lf 3422855189) (lf 3422855189)) (node (lf 14564368585) (lf 1080969471201902650) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 127552879132686) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 864791194952532022) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028272) (lf 8264961087021922041886) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976446263456) (lf 8855392031758801862734) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14093884496544365527102) (lf 1062946279820984368) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8191210140627843104910) (lf 711647907975233552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443769540) (lf 136347495383080) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205353373736) (lf 76974940848136) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211569) (lf 9003056033251550101540) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3473785) (lf 8781713125362212110384) (lf 11208302727)) (node (lf 130303739125901) (lf 900806791724777500) (lf 130303739125901) (lf 130303739125901)) (node (lf 696403) (lf 138552290541646) (lf 696403) (lf 696403)) (node (lf 13577312605488510992432) (lf 6494019602851450667020) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 927820697673220230) (lf 1080971123556745246) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819292327) (lf 1144024264971190300) (lf 12819292327) (lf 12819292327)) (node (lf 1007643) (lf 1135023662652096570) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466164312) (lf 90169885884436) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302679) (lf 131952334995514) (lf 1302679) (lf 1302679)) (node (lf 1663171) (lf 8265006123018195828766) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 14161084424) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 1099005863165591656) (lf 3326211) (lf 3326211))) (node (node (lf 352291) (lf 7600770206279531741200) (lf 352291) (lf 352291)) (node (lf 14832771269) (lf 1135030259721961512) (lf 14832771269) (lf 14832771269)) (node (lf 7315742763) (lf 6493992579054663139336) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 12617826342) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9731907717) (lf 3473791) (lf 936853188714823742) (lf 9731907717)) (node (lf 1450033) (lf 136347495235612) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 864791188308705334) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8892402629997261095088) (lf 936852085981970444) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10035389090457605750792) (lf 131948912074792) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 94905178124557991190806554) (lf 1135043453861691420) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956932425629850) (lf 9371846814931498893376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523833459) (lf 104463537258516) (lf 8523833459) (lf 8523833459))) (node (node (lf 1319049) (lf 1116998271643877440) (lf 1319049) (lf 1319049)) (node (lf 13490512007) (lf 9150593953745941037086) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 122607358967856) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 6494019616045590200356) (lf 3457297) (lf 3457297))) (node (node (lf 56628540153895) (lf 7600833256674315042832) (lf 56628540153895) (lf 56628540153895)) (node (lf 61028197556239) (lf 7822239236948668891180) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091627) (lf 846773496096096264) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490121) (lf 9002803834970951778346) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p35337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47440d3525f90da21ac38e520d8df2483292ec7032419496e3f287eb10f220a43c98827034e1354298520d862e483490a51cda39a21da92cc7e50671495e1608f1aa4ab149c19381bd09fa1d32915d22b0f25494e2078640a4a31c443878564a43b119c38786908f371e6c90e833ca49f035420a524d88c6145423f524b88c611fa23dc36708f549262be861ca48f02840ce5245833a0284094524388c611ea920c829104d48fe09c82b6a47b4884298523b831a066a8f2c5c723c945fe2cd857d22fd48e62448530a46f05e477d5235856a41ba917c6cb0a4e1a943558709245d47ae22f91eaa4671bf438d5231856a41a2917c74b245b18bc3198564a44f147c913522b90f2207a8f7c51f23dd48a60b581bca44f14c440f887923df1e4c43b91eea417147c90551f18a1a47c2908c523242148960c980cd03751f5e3f787d6a447434c910c33b243f209c90ec8290fd5486e40f921990f221da90bc5190c1e1cca90ac51f0d8e0c5c39e52138a3e1b1c190873ca3e30c648f852118982143c29d520f8e7a483643b88790fca0cea905c505239647d4435848710da20842985209831e1bf4290815b056a0c6c17d87db10da1e540d352078d8e0c5c8fa51ed8a4647b2902d0fb0e35480e436886aa4031484188818f034d47fe437881308e547f641090d2a3f71c6c87d90d2a3f30ad417d481390ba204a8fbc45f096211cc88090d2a3eb147c37c91cb0e7a47ce435886d10f547c628f86f9239621ac436879510f647be0d384910e7947b626391d8a3d711cc409885d0f16066a8f4c59b0e95479e38d853121f743ec43551e58d96149c2e085650e2218bc3a551e388c61abc2f38564a3c31a943558564a3bf20a43cd51dda1fa066a8edc86d0f114766289853aa3af1b8c8eac827105221828e9c3150c2e474619d91cf8f26473643c87e4a3971be438d51c98312185c0cd91c78f26471643c8786a24f148c89351c3832606f20f7c03703dd470628a836708f946fe049912ca37b16ac2d484aca37717ac31f51b98dae1d328cad1910d16008c2b2420f83ca16ac107517d83ca45f417284ad0b5646528bec1e504160bc4366917ca36f156c2af813f057946d604980c2a367162c23c86bca36315f42e851af8b0244342ea425f820e030a119c5e50126097c119515da2ba1e828d6c5a70c7d46ae04d84fea353132c25643f98b4e17ac1fc8210a34f179411751a586222c6a898c1e92261468e2c586b4a343178c13d519f8bc246628cec5a122bd466e2cd863ea333023411451978a1e11fa8cac0690419464e04c823086cb0d5c1b2519183d21a2c15d47f7903a1fda8c7d15b0f3d46361ee83ed09fd462e2ef85faa3130d1c157518786fe00928c2c08b0161460e3d0915d0529460625f84aca2ff199c2e9420f80d2083a8bec5ab095920e642a8838a2f7178c30e476d90ce1db28bcc87910ad45de3db875b224945d62ad863ea2e703ac14947a98f5221943de82928eaf1d5c00351718b1218728b7c5ed09fd45b642a8842a2d7454c14d457786ae15dc23783648e6f13e41fa472f8e5e13a439b516980d212b28b3c59b0ba545962cd85d0a2c74574420516183c6010c13681f28eab177c0ef8754a2bf018c106515d90ce1efa89cc2090416004c2a982348eab022c3aa4847802a05423aac5f9107e1d5489c47618ec2211a8adc8650f511eb60f1804b0b1e07e23adc75b0f5920ce2a38761106545661ae8065082216941c351578bc618fa8aac29522a71ea443287bca2a3006c15e514f8f561ed643387b4a28b078c8a681f70a92152c8a2514d8012002c10685530461452e2f28230a2931ecc3b5514786b6012c2c783748f6721943d95145841a0fe6009823087e70fe427383f2a28717ec8a0c0b1227f21143b8c81d0ee144f63b7913b90aa1fd289cc7b3045144de0f1804b0b1e07da89ac8430f4721543d151338bde02741195131827244be34582bc905f1d6c4178546a25b17ac118512b8bf244a63d98865107d449e28784bd0a7144960ef80570405448e43c879281c7161c39640e181c2004c07151218d161ae2523ca470d42293a88fc0530b2e080a5c9cb930b6a305288ec09d09fd446e04c85e504692da636086e7161b0cfc42d885d0fd117662ec8b0d16d616cc5b4511990be1ff642887fca22f148c26284570a7117662ec8b150b622c4a2ecc5b50b6e2e122ebc5d90a92175a88ac52308c612f42564de58436084c6f251138a46131c29d51118a4610dc1e78414a21f024c12880c2a21b0ed41d284aca21717ac32051098bda08c2883c5e70c79441687081c32207064c01243c986fa0dfc10843c3879212641e145e78bd2179c27f5101904216fe43688108b7b16fc2a085bca1ff0664409885d0f1543f63c490fb90da2082245c49109161cf287cc52506f60f3c21a8414a1ef148c22485110a6d43d61e783eea1e70bbc58a50f18d1e0af2322c5eb0469190e32285530c8543be290818f0e0606a4876c73d21d71e6c4148880a1d31b642b250e7831a0bea872c09b0465438e2ca85e10c5143860b281910385437e2bf85cea1bb180c30a85648c2f14840c490d48c0b181430b8564a1b70c3c86cc2b505a9435e15a82c8a1ab0c5486850958ca2193484a50d38a3612c42818530a1a3056c0d340958122025427f50cf82720aea866c1db03dd) (ReplayFast.packedGroup 6 0x12b42728d830e66071433589fb1b25281638486cb0a4e1d2c31b863306ba0e1c00b932a92172424485932a8f272fbc3c48793140a4c3c60e4a0597de1e243c98a0506262c745c8833117e6148c289853708b627ec153830320692c765f787890f264bbc5f94a05a61e302a3c9cbed140a1e4c5fd4a0586260c3c60347938e0628123c4cb9117de1e243c989fd8e1230523c9c4cd0f25209e415923b0f231fbc3c84793895e1324413933b0f25209e60c8c108f274ce4604478997de1e4c3c4882710ee2fca413cbf70a364a1c41388290fd62fb48d2833a8f134bbc5f98bef0f261e2438491b913fa2fda501c15f038a020c0c249fd8a364a1c41388290fd62fb419d830f17d51e265c8878910ef144c9474789982e1e24501851b09724a1c40f882710f220a443b87eb10c22c846078b1d06324b3c13f828b13fa116460d4b21a47a0cec1888b209837303c58e83190d821d04373861f0b5e1a0a60bcc1b181a30843818313140b48f4243920e8f131e24501cc0b21a230723c4c51b09724a1c410882710da20a43c487eb0682141c1458a03140a48f44fe4a0382be07140418185028648ec5f647939406149c9378b9117de1e4c5f94c158606485a501cb9117de1e4c5018c15182e3024868c51f21a1306660c8c0a94072e445f78a03261e3062868c7032551280e6068c0f1816280c2db84bb0a46144c29b831916d2116c14589fc9833306c60e85b709761b043818313180b1b9c42b8bfd90f2147c43b873c97e3148c8ec4a0398164bbc58e4793a67a1c245f8851b096e4cfc35f8793250e16dc99b479397fa063499f86d70a3630141878a03163e43443c98879103e4c9460c4a038a0e146c19d87eb1052209c9358c19263e280a99fc5270e9a1d2c18686372442306625b85070a364a1c297841f18312ff625b85270a36303494385b7103e209c43c88290f26218437393210d7e12445fe874d23720c3458e8189034d4cf699e8c15182e302425c923ca67b12dc99c933b97f648f6283851b062648f299cc4b70a36303460792870b6e1b0499bd1d50dcd4cd6307872ea6671c0c28f831d0d8e1cf2998c5070e064cbe0c6831f244f489c996c489090e43b2995c4cf0a4e1c24365922f0e961bd433383030e5d4ca6381831d24f94c9e0c89102a64b149c31b874b0e9e1b5c195532389721c0c18f9226a49f14a41bd8441249d4c8636186e6a37314a419491b8a63f14a431b80d50e96129c93a531d817a0092238c45f08e14c6e0c492a6a4df144c9374c0785da301a953c521254d4c66290833f0fca1fa443c885d0f26216c0d384910dcd4c5e8ed87e6a62b178c94b530d8a26132498653138b664172609c5b30b6e304a988c5b520b94c3e289930d8a4649ba985c379073d445e0e99116a4d313049345309867649843f3849110da483c3c492e8a60f0a3419f51eb829647aa982c14b03354c0e161819a8ebb001c40e875ca25b079c896447f88c6145c23f53018106116409852ff8286066a97ec5210642434297dc18502c60bc297cc4a903094bde0bc8ef0902b20a440a52f58bae3d823c1c7ef0f0537d603280de9bcf389c6f382171be9201643c8804a5e7179c2cd863ca5e300e406152ef8a264bb629181c9099214ea8a5c1e722954bae37a921d23c94ba626f84d3033549a62319268a5cf117c25a814b0d3a142c239447b88c611ea8e0c46323814b962db84bb00de0de4211839ea5c71fb41a052d18a364b424fdc28b13f5213e428884ea5c31464307872ca5bf1b342e086f4a5bb12b437a85cd070d4b6e28c872ca59f146c96752d98a4e1b2c3a652698d5a49a296bc5190e654b5694392d3904e20a43f58340a5a3488494352cfa52a4a1a930c52124c1428e325865121454b36074819ca56b1b8c435d2b510d5473e19d91cf24014b2e19d92b12593480c3f352c7863e43b628f90eca58b4a8c371520f8a3e483a961c6f925831a6c8f352bf879e13fa95ec4fb07ed4aee0a68024a5731aa42b251d78972434c34e91d6a507146c28286f925051c5e2848716a56f052c285869d23d54ad64368858a5671e3c41488728e2f1be4360845f096a1a6438b52b18dfa4abe34d871aa4e749cc36f50eda1da069a956c6d72513149c94452ab8b62198a954c6c10626483a953c79b034d4a968e6833ca503130c926522989d6138c91448118a464a0238bc47310222054436882910b221ec43986df0e76192c38b52a38b7e2162950c07f00f6009294fc69d0dc54a7636091f4a3cf146c25c850523cd4a6e16a87d385f61f4c3edc86d0fb51f4643c87d0a2f345e43e85299a432215a94bc6d10daa159294ad21f067d4a4e26f921288ff130c23f52918d261b8a947c52308aa131429b47ed8fde1fb2946c87f10132144404528b8c1e114c1fa52898e121d32931c5210642498a86cc6c321b14a1e25c85070a614a1628d86c30e060c74941c73d243614c2940c45b0a7949fe187833aa4fb0ad4873527b897616c4373452d896e10ac29652798b42174a93bc70b0e6149d62238418a4e712341cf52718a2249be2278536a4db17fc386872ca3df160c0fa51c5833647148f752638df2498c868526b896e10b429752698a2e11fa91cc7e50fd621e44148793104e48e40d3519788c6465a3cec7ef0f39499e28884510a71499636686c90ac9498e8759212a4c3)) (q (ReplayFast.packedGroup 6 0xd843499242a74f0ca40de53a58b361902432c0c910c94b169628472a7471004946873aa74312ac0de539f8ff60e629cec4f907ed0db625f86af06da490a9cdc0a107ed4e6636b83290ea54e5e0c7934ea72b1be49c6c6c127194e4e4048798a723242c27f538f89221b8a9c6c6250e754e2e01f803907e54e2602080c2a70f0f442b25385a5ce1a74962538389b61cea9c0c4df0e794dfe891921925274a4c97e51a7897a469a9bec69324954dee2ed85690b7617e440d8836a6f31be49bbc6c10e754dd604c912ca32b1e5c4039194a6e717cc33053718e064dbe360873c93f71a4c4fd536d86f610529b5d2df12161cc29b4c3d307e14d9e1bc840282db1a642d8927282cf05b40b35365898e14da9b1c5070a6206249b0c81f224606929afd21b0a614d763e890d8a6b7140c34e933aa6b32084297535782ca00929aac6f90e794d4e974871aa6a30f3c20946bd818a0de420346b78d7a153435b534f8e060c6c876515da19a457414e534d89ba100a99dc52f220211ca992c16502814c8e2f386408f0b1c243a7475d8eba1e1298fc6d70e994a1628692328dbf4a1436f52878b1e07da942c48d072d49d6891881f0a6949ae384874aa4b74a3c3a55239879e10528fdc143249947de01d803f08f947ae03084aca3c70dc492151a78a1e14da0b3c1670049466635391e2a32b147499d5151a63e4c928a6c50b23d544e628291fa8a37146c92d511f8a3648e2882c529220943be0c793229bcb0a3498948798a0647da436c4b92509219e0f491948eab090c3aa4865863e43ba42ec52524e9216e28d926a83df15ec0f748558a1a472a428c51b250d212e0f291a69093079c89c484183ce469a41ec1dd233120c62b9836487f3079c1fc482d84323792414c01d22a1207610e911e8fdf079c8a641a98a4206a229ac51b0a69080e0ee820284030774100422983be08a2115c1df04550d8e1ab836288071474201447388be11ca23ac45f08e914ce28d85328e7b147c39e41ad8a4206b20d2c521034906ae29081aa8e7f147c39f473b8a3e1cea3a1c51f0e85102628e8408880f147420344018a3a1002202c51d08091f863f787e08f9f1fbc3e7478190521e023c7c8290f1d1ffe41487fe8eb321543ac476590aa1d923abc8670ead1fce43387f28f43219c3d0481b90ce21023bfc8510efd124e42e84928fc7217442d47cb90ba1f2a3e4c86d0f91138643c84e0826f21e409b47d990f21f623afc7e30ebd20663f1884a90071f8c41e47f98fc61fe23bbc81d0eed1d9e40e87668a8f21942a3480190ca21223bac8650ee9151e41685468f0b20c42a344e190361382249c81909250f3640083cc8ebf200c1e641378f0a04da003c75f000d1d663ac8006a58f1b04381818f258d08160ee82048a5b146c296534b82b6069e29081a68a5f146c29742db8d1604f416d82baa69312fc28a847aa68f057c0de47418a3e1d0286ac52121a947a629391e8a4cf148c9334a03899a280a8e1c529238548fe0f4923ea3b3149c8ec4577806a15da8cfc1df233d464e0f39192a2bf07948af51bf83ce46fa88dc1e7223544862c69120a25f07a489743c983ca0f229a2c5a7221544260f39108a1e307a4878464583ce19120fcc1e303f10dd61ad83748d23119c34850e583ce43920a0c469028107d60f181f483ef078c0fb41f383c607ca108c1e5042108b60f3822c8a7b148c29e453b8a4614ea29cc5230a7114de2918536841b0794106420b83ca082a104c1e50411120e231848288fb118c23e448188c6120220ac525082914fe291853e870f0d741c3423583ce08d2117c1e7045d08c60f38230882f149420b44138a4a104a20cc5250831106e292841a8ea7149c3a9474b8a4e1d2a3a7c5270e9d0af60f482bc857707a415d42b783d20ada15cc1e90571433e0f490ce838314a40e041bb8a5206ea0dec529037906fe29481be8e9b149c3a647518a4e1d4291ec4c524794d0e38492d8a6830c94956521d8da24872119c1e7046546760f2919ca267079c8995145849a451287bc4c521ed438629490e0a67f05740c241c38a52070a99ec37d09594cee0d284dd08054ce61bd8441078d4cae1e783f4a61f132c985c5cd0de94b569128024a5334a6437152cf865248a2954c5550ba147a636a91e8a51f1ac4354922ca4e31c248dc45ff8bfe4a5a937c52506f612b2912c529244930763508c1ca47b148c28884490a7147fe1478662a2db17e43fad16d0fe947be286923a982f1a8460b51a58312498a60ec45f0a1a30726c9c81510e5360e29192709843160c2e94c1d8e36052c8ff46e5a5461b9260dc0cd01a2009204bc097032930661e183c10afe167c2e84c178a1a47aa298c51b0a61305636186e298231bf48f34c0b879e144421b83ee98131b0437c850d0d364ad438d4c0790b21b7a5fac41f26152c860f191ee8f131e241548bef17220c0c590828d207d2c863c48bf4940b146c96a49fb8286492a487c31124c2122498c490d8fda0ce2485c70d0e1615923c9c43b07dd1e263c984cf0f111fee42e87fa8f271e245f78b910f2628142e688770d961bd435683030d261c2496c82ed0656243c485818d0e121b2c293874b0a0e27ec1ae932b121a12c48f5490f921e24449954a0597de1e4c3c48b910e121b2c293874b25b20c0c50289fb163b0bb419549fb82be) (q (ReplayFast.packedGroup 6 0x30ea601d511056a2a44a8e9511150e4a2425c8301069a545c2838f430a623c6c41082bf048a52aa543c301150e2fb2600c21d1ed92a1ea8e830126824a2424d8bf10e121d3ca8882b5180212e4543818d0a0e241448386d10d7e2e44a908c03245a182495b8bfeaa4312e42d9951fa66e14c2a8ed34126865444a8dcc2f26860ad461f54bda97a2d02a8cc01b02a1545e255849b03e600f40238184aa2b0254a6b80c2aa27490c0a85511a6824bf47a4550f8042008c94b550d81aa1902a85c58903e954260208150aa0f003c0089296aa0b169c9e241a1a90e43320cbc19709aa06822cec59d0db5540e25c85308c13145c30486b10e59540620284d10a5d53fe0a191c0a9fb0c9c60d54fb8d264d22a7cc3431ea553de023804b08f953d62ab855d0c8153ce2a58640a9e3084436a85a70ea551460ad86c309720c84a289423a84614c22ffd28f0bfe1a02a77c7330bfe1cc2a76c44b29d7183c34254e98a0a14ba26bc79910121e5c29080c906f2124c26b8402a9cf12f4287853aa9cb136c20054e38fc649eaa70d2190e754bf615c868f0d1a1d32875c32121d64bf2a6fc90b27b553768de8210a9b712a40b4841507aa00928e0c4bf238153662d786e6a9af0104022847ca4b716c48624c1ba982306a2ffc7090bfe496a60dcc1b220753040e081bf02d2440aa6ad2970ea1517e021945ea9a7023c06f54d18a9a0ae2a67c8030f4d53363819460a99713e41f754c9889a0f0aa63c3ef09f24b82a0bd417269553161c180d308293e0e1238f82a8b71b04a2d544b9e8a3b2c15f8f108faf4ccc3eb944aa9871b1c94154c1832205940de54bf904614c2a5ec2b516a54fee9fd8362a9771164099532583224c92a5cc18f0dfa1f4a3eac31b02b652340c787d523be06b2a5bc6e310d61c7aa5ac5192967186c39940a58c360fda003c0a5000d1f3634e92e702961f32a58c5bb00e652be3b3883aa95b064427f54aba3b606829c2c4b5270952a63088732a94f12d495b54a5a5ce31a2a48d48d29224ec2a02d2890e121b4439894050e65528e3508c78a6af05a49ab54958a225252a50d3290fb621ec99947d3856a0c6c3e9948ca93f1b0c3608ab2a93b4e8429d949b8936127492a53a189d613a419393a129330c9c3a6544d8a225132a4bc4c508ae14fa372c4b50dca11caa4ac4510a79524e03683c0a91b056ca465491a3be1f529a7c6c7269d523e34d8c10a91b0c6c86c548b8a0a4ad2a44c6b71ed5521e3d1876ea90b09cc88d827c8f9b1f3486b54838d861b0465b52b58d364ad2a3ed47d290a520c7fa5485847209147305483847e39aaa3ecf8b28fa3e02a40c239048e4032a3fc241207951f611d8e58a8f7155435c5479808e51de2c681f6a8eb51d4591831f184551d618e8321164951ce15a8f46a8e3134c298546fa43614ba1d4c3b9075212b2a36c59f0b3a12b2a35c50308e551a62c686b8a8cf4a8c23954298afe50a2a32d0a120de0b047d55453a8a63d42a31c6c728c350ec297545f8b1209c40fb545d8d821b0c512545b8a064b126c9cd9323954a6634d86f925321cf2a2cc6e328af47542975455801608c2a29cf4505823c42a03c093280d514626a84d321d91f5e3eb8882a89f1f3c43147cd902a1f32a26c44f0a79512e18e90d8a56b4ad495847b58f6a1efa74bc6c325324cca718c18d0a1a06726e0ce311b8203d474b5449886214ca9eac50727a9511e18a815b0a360ceaa17c507285e2142a22c4990a6d510e3b085f8a88344a4114543f8f6608a287ac60f21e950f637c831f250a47cc39e543b97fa207a880d10125cd47f68ed91fca873146430783eea86f11cc164c8170f9e0b22a1ac6990dc550ce26585cd077d50c628590d3285f20848ed93d4a85b480c38d400781460d8c3fc8006a857010c061482f813200921e6c82f079950a62be872ea84f1be460e51718bca45c2a12c0930461508e9bf881ea84310e420b541f86be13faa0ed40f0a61506e281852ea83318dc2095417a456434a875d0eb0e8150561a49342a8271a849195411879e0fdaa07c31b031e207c891934aa52721f4949540d831e0c7c3819226a817010c0fb54098d821b8aa03c54b046150162c286b8a8071614a00c5e30ac94ebe06493af08094ffe06481a4a7fb07dc004820ca7f71fe43d353f9a09e11bc778463b8c7618e42b253ed8e961d3430f830d27da101a9fbc19301ae06ea97ec18925f94eae31286f924324eac39f80c5061a07029fac189034d4fce1c384aca72f056c9cb53f18dfa13829f7c7e30dcd4fb6405879d03514fae249887ca7674ecc0d253e98afe437c9f3c5550d691f8617d87e110e94f9625a8c16a7c70f4c1fb53e1a7aa43f429853df90c24f769208530a7b71a2435a53d9811e030a9ebc37b08254d4e8ed920326a51b7e28a924d08fa1a4c1b086dea7ab06240cd53d3a48214ca9e8c6370e9517fe30485fea79f126c2558184a79b183c2298684a79713ec1fa53c9808a162c1ba53c786ea161c1fa53c580c608429e1c5b7264143d621c90f48bbb1774270527380de16dc93953c1a45614ba9dfc709277b1b2c3a553bb880e03bc33153b98d8e4d523afc75f000d05b63fd87e302d94ede0a981a4a76b202441253b3891e100a9d8c31b031e4d2a9d7c4dd03494eb6186874ca757486440286f90c4a1cec2468406a753) (ReplayFast.packedGroup 6 0x5232aefc6c123ad0f5606783d508291c7e287847c85f311e41ba42f785f2137c17b46618512198238cc71909a61c7a330c5f50cc1577626491d8abb7486c99955d98012002c0724933926624d42b253fd8b42160c9fe55d5845a08bc00595d4abaf17c42b2553d80ae54f240ec1dd103957562a581f69afb35f46bd4d7f812608b26becd7f047235f2ae9c5832815574696990d2ab9f168410555cd8b06572e01e81f6ab931e943b38070ab8f1d9c3d255c58cf20ac2ae1c675056157061dd8084ab7f16841084d6b819235aaac2d58516cd1d562b98754ab7b168402f8210ab5b177c114558dab5a5632addc62518bd56e62d3820aa87f1784a1f55b78c4a2a5aadac063041156ce5938c470192282aad8c5db0bf156be18c8321184956b629385292b5a310c18c8b24ab5b149c294831106262cd2871c3fd21c556ae02f820cab53017c10447b58f6a0a62ad3c05f2b4b168410655a389de138ca5455a18a4a149c5d2959f8c4a2e6aacec05100e14e5e3639396ab3712dc67b559986320c5c1898b36ab2f521c05455958a4614a40ec55938a0e12dca1155918ee202a2ab4c5270a5255a429385292b222c2c18f8bd2ab23149c294831106262c62ac7c321063a2d1aac6c5270a52562e61a9589964e0c7c629532f8a1a1bf4997558780a6558aac2c31b1989560e02f95818b4e0832abfc08d045155f60298204aaf70e542dd557981ce0382abbc5250a4e190aabac5e1045155ce32995718b2a16eaab7c0fb052d55b602b9562aad72e5c5d2831f160955a65da8b092acf0c645e1556580ae080aab1c599040555863038564aabf023c06e555d80ae165c10155578a4a149c2f59556aab7026432241998312141c0cc5559903e506e258941aa5071b1c2589282aaaf169c32355558eca1f02aa9c2030b76554640187b0aa9f169c8af42d3899214ea168c2d309220b42aa6c03106c644f4055554b80524332aa4c06900c61052aa3c5e504a6464aaa2c5752a82550e89a85f8a4a7178c2d3866924a5550601790cca25b169c1ad81e7225a242c04d809d0a3213faa9fc0570b2e54f614b9153040554ee2a085450bf154e63fc8768aa6f022c11455358992499e0e99266a4eb03242139275035154ce1bc841f080554be25c84b71a69549e26085170d5a490aa8dc6350702104a9c8c519272154561db8581007e0dd2a87c57d0b0a1bd2a86c4b7083e14baa74c4b729d153c625b8534a76b018ca78487f884a189443f873b090e123429793b5080121fe43f88811012490420084850a5d541e261807f029e0612835c5071fa748842984c1f9cd63e2c125903c950f08bc11a809304f9263612c950a812f146404b4867909e209204bc98d183e4a243848a870e6215742a786d52682219c04b8a8720dd26362a88a8725121b5436887090e9e4d0c7e9895713193f4e543809703d2078c4768f9720d607940f482171fa541ae0f4906aa80b161c2c5872e9bd72b642d98a769bbb29f42d88a7698033004110821b044a3772600cc010446085c6f54ddfa80a40fa600cc011bbd50167d582451d093c868058fa5047240ea73dcfa51d02091481d4c1f950e1c2473d85190c2a1cca609cdd91e42085478a4b939722304c5c98c1e9c173e746f6ce0b0446085c6f64e0b9fae0854705533baa363eaa98ac1271ea539ee54392890da21c243a79343252e178c4c6c7330e5e145c35c496192c2263473082411cb12636121952692c33a0c7d3823f2019257610b821b1f15255e33391b09297269c2d8898c921316240fb490589624cea04bc519012d23de179900e91e71e0c41548b5838e06f204bca8725121c243a787330bc6126c9a1940501c6543c35f84a12682149c04b9315003e0d7ca9684ff032a071c1aa866b116a0ad44a6894b129223cc25388b0916b4a2435f934312ce258447b895d116a129e2839520812f2a1c3848733012e4d0430d8905056a242204bca8725121b5425384a109361c243a793430a4e08dc28c94050e66038c2f195072a1e54bc4ab8e7b0cd6190421d83cf09fe1054a8680969cf70d54a3e81cb012a06548c64957a5121c243a78a8712ae08dc28c95151cf6403ca97c7090e9e2a1c39985e303ce08c400f931492af08dc28c934112ae4c5449d87090e9e4a2454387332a0e54540f380170daa546ca975531886e14daa8dce85047e403a4abc2370a321c24543874f25121ccc9a185e3242e2584a8a87312a361b541af835b07e2190421a90df12ae16c484c552f9f3e08441678f70aa5b07545f8495d92b6257498a496192be258498a552b8b1a07d2a94c1ed0f9f1a743e750839f4639fc12290389cf708dc1798e7b048608fc84195071f3d549e1258f80aa374d0c9a0951aaa4b010c0f95315950e4a2424d87090e9e4d0ca02873301c64c52a8aca872512128424d87092686149c28c95152809541e2f185892a0e07daa91c09527112a1e1a78a8681c7145c35880e32485545e0c6914caa2343f40ce5359a3b64d623e7d2e70296205c3e782ca950f0c04384874f1eda2a1aa55c2c11e0d300e7ca8e5d04923f0a543d28906024d041a6951718062a1ca8894ab184554761798f34a95752ac17990011f0e0b0412390290e4e4092a55d019209608e411e823b1f6a42a4a2f8e88a8af515c3734f6d8bd608ba601cc032a220ad4944849b17e2)))) (q (q (ReplayFast.packedGroup 6 0x16dc37054c986ce020ca64570d85160d02b85c36707855c261eb84fe961b2c343704c19a6920d9c041844d18315c1e05f8132ae0b050ca174bfd8dfa2ff438d5703852203243cd5701886e14e29cfd39f10455bfe0478132adfb0cd4b7756fb89f213a49a4836727b616141f756f98a0a14c2a2cc50509725162b7bc69d2d814b8e3f186e090c74b8c43156f58a220b4ab79c7ed102d4b2634d833b0fd21f8c9c792c909aa49829c7c489271d5b96b729260ad674ea414896b2ade3102c25653ef89224fba8d1c47d2346492ab77c3051ea55bb6959819c90e3213c43856eb88b21a12b74cf431bb6087c78d56e794de0a2c4e156e58fd25ad624496b4adc74c5c1a056e18f22202a9d4c5b109761f8c9d4848d24f55b7e1468340adbb12d434e818922995b6e188833aadb30a2c19f56d7861a0cfab6ac4b9288d5b4e2d985b117892ede5db85b319953aae7398e0501d23aaab68c6d926795b3e1488c6aad9b0a2c5ce490d921a205ab65c7092d930cac3a656c7854652eab62c32f2d8741dc77f82bf1f695b060c783112d82122493056c18622063c19d92612d6a1fa2b5fc4c5087a14dab5ec7e32d7716cc37056b9961a1b8ab5bc29106815ad63f1938ead671fa41a05197897a465a8c3c35d230d5ac63b68762a7531f8c3fd86e927520e5ab57c29118e95ab6916874aad571b5c3a556a984723eaab53c6f90dfa3312b52c57d0b9d5a8e14685b3121d5a860ad926099630c6418a8cb0ad3f31ac1468b9cad3b1b543a9569b8d62492ab4cc31518555a5e38494a8ad2b5a5465e831919cd5a56188831f1a355a4e2a896918ac61ad2306c54b0c1a08d413b568f80864a629f3c54927cd1f863f09232ad1b1a6c34e8d4aad17153c2ab85d0ad13155c2b086db1bd51c4e2b0855d06be1c4ab43c54f0aae173a713c55706ba15741af8e26a58b12d49625685811e016c06d54bb810652ea6bbcd8b1aee0afc6cd56838b663d82b40c5b700de38a2b3fc6690e9559f63608703063e3012b3dc54b0aa6174217fc04703f107861dd85d683bf077c0f082feacf304e415e56778412082c03391bc813b027411a5675a26613fab39c1e303ce09cab38d491196159beb37831f063632c2b37cce706423212b36c5b1216d59ae0648402a63f0c9498f56698d861b045d956678b1a5996131940aacc71b5c3a853f18a424fc2696c4b5097634b2b30d4b917754a662c681f8a5271b0494c47978f2e4a4ab2fc383083559761a48f52acb71c2439956598a4a0dec8c05657a1f648cab2ac31f26e1594e1868096aca303249f6564f80be0212b26c58d0d69592e34e847288f712fc23d5649a3ee0612b23c86b0dc1588e18a831119155666acc962316ad4b2619d92610fce137c90192ae97fb4b2419e4b6986322ff42448b68921f063c48756458632498426f920eac870af41734bfd8d820c6419f92a70fca137c5fe5641862658fe9529616ac7b448c90c81a909be4dbab1dc18f2c730c443cd56378d361a746894deb86ba11942564ddd9bd616dc6ee533f8a4e118c28b8709012902d605a80bb0049406e261814d267d39c6738846f1c713fe67fc82490476406a7fcd04d04863fe2b1ad50b03ea163439656339c42429c1118fb4a5f3126497c56238622588ab18c05b0072021294fc4b5253d22e643d87db05f522c645c88bb004901e645888af004901de03b800100f11b8637084870dd14fc60c793f0ac5f23444698024ac5b0c4418a8a1891cb23944738024ac57058403e8184a6db11049b653a38d821c0c31293a2ac531b5c36882baac4f0c4c1878ab2ac4b13ec0dd5623861e0c4c5a2554584965512a9fc21b2a7d58862839422ac3f1b0ca90545b8972516a3e9c18f0fa54d6e25c935aa2731a8489c55c5824a5712ac7c3172b1d5686ad08b9ea8ff08eca9b49058a062412230c23928fd04de2308136a3e306248f856098a4e582217cc58b05f1587637c921492af166c4ab55318a2254c245ac15f1169586e01e81f2ac33026411653a782d64e9a0f7c1db03dd212e129884aaa5b094c4204831806220c238bc51f0e2d1c7e25e871ea93b1324a9641cf839e52729b2c51326c9585e381831326dd585625a960aa82b50548f656138c4a539439f5431829650c2913c6f90632489a3cdc79b03515846296842b104a213c332560f83aa539ab06c6d50da24944916874ea303118c8c0406180c20e9c1c3560b982e137c60e560988ca0d7426786cb095921fe381887eac0f1a7434d89a0ac0b480c8e54f79897a143c921445786b60d742ab854f098a115c2e883be9be71a648634de79be6379c10e82231ef1533626390b58a2214ea859c44d2be13fa61ad85610a9e130c35a92428e271c4c27f4fbda166414432790b49eef1b04a664e278c7e106a701c4fd0e6537ce7138fe9042a3ef24a5c94b1349300622c95f0905b3004701882d1eee087c6f95603863e580639e95ff8922069aafec453287157ee5438274abf3149c232835d2bcb1b5caf255f7887250e2afac4c308f957ce20e943986b60d7ca1c55f186b60d74af7c083099a0f02a0cc4471f1d3f3e1ad835f0a32183c1fb4f8f86be0d74a0c4e039802380c7c782151f9d50ce1ad835d286557b62819511283557ae22980c2abd3130423e55e7899e11941ae86cf2bcb058c25655e38296142c8e455e1a2f2) (ReplayFast.packedGroup 6 0x5ca638486092c195c5e1c4973aae271a4ca04560dac1a1d32b52c7db05f9341620f8d04ace33c6c1098f22aacf483ca17d731067549160238150a1bf47a4b5290df0e590be602482f8986f092c79f4811885620425edc42b0a692da642b942f10c1243eb388ce69023207ca78439f986e2044487839f0dd249145b495dd17b6062425d93df0b622ef48688be497b70c44ab34b69831212ec5ed8bbb0b622da298cc14324754bd618c833a90231ba4408839f173a4916487839f186e12ecb8b8b9696d30c449ef490f94de0e7e61b83890dba16dc97a8c37097616dc5b4818927be4c6418c86e91022243c638841d16d2062461b85b70976141c428881f1042208c415912323b61f8c3fd87ed0dce124424681a5073e03140369244a6330c643748811121e31c45b48189186e16dc25d850710a2207c41088231056448c8ed87e30fda1b9c24881a5018a0d0413f971296d330dc98c890f0b6e2a8cb948b68a6331ba44878c3710222a6cbab85b709764c6455153efa7ba1faa9efc33b24c24fbc3f453198d82301437384d327bd30163608c04921f243c61b86e903121c2436e82f10b6e3d848f486d70e9a0c3416f93191e455d7628c80bf0c365c5292bc04703e5243e37495dd0e1230dc2db83890dba5d7417886d7121e2afc55e828d0856495ca78861f10561d4c3f696d6a4af10ac92b94f0aebb1c247b091e90baa50a42c18f1b06060bc415186d71e861d3410982df1e454c6625d83890dba16dc7b093190baa084c2c18f1a921f5ca44874c37aa6a30dabadd1d319015d666ed8f1b042a3c8ab4ac4b92d295d5e18c8aa2a48b49141a0575582b60c540d5572994de0a3454e404d899a053c02652ffa5fe492ab4ac7e50fd650be90c92412e5146060f481e505cd30de61b942f23025a54b5090d12d825b7434993491a8d5a868688af8ad2b30dca17918101065a54b5091d30622063c26692610676054c3f387e9030a476c3f1814324764e3c28586932692329ab50c311031e5a845565695a3020c440c784cd01061ba40b1818502865a5419d87e50fce448c8ed81a9032e0314050844d02555a563848a7b2d825a8c349869d15e62bac28b8f530e5a4cfe3088302a30313340418abd267e058c8c081852d2a339c0a1975386761b0490797318fce476c974533f957a474c64251818a4e256c04186e902c61b5cb6e8cdb0a2e406ca839181230e4cfcb98542fa85e30dab8cc311031e447cb6d542fa85e0c440c784b901065b04b6d92610d261f943f487eb223e124489187d90fc6490426986e7035214d417d85af018a107415983c3026204ac3d6945304ce0c0aa17d42f2e315d1618a8c22a85f13340418163030a050ca178a90ac470c64b115257ae8a209261bcc3718aa0c440c784b92e2e5b04b6d86930d3a1f9488f8ad50fb2140426984c324860bec3d6925690cf219c3315745909e5d12408c51310215d463499196ae9f0864ac3574da2464802ba2c5b3051a198aba0c2df0e995c1e2269706a48b09fc92254d98e124b82a44c4e90e991ba63749740a76f141c0c4808325fe061299cd74d17951ba636e86e90d3211aca444d018dfa1424a1646e9adfa54d43748d0d159212e428281892df2207c41088232246476c3f19247276e343c680973b19ed3406a9a8d0d0972113404184cd1eba04ac21280c51a02069499c849129b14ede37496fd2a6a343456484b92df24edc67b88230fc658dcb878bc8a76f20848ed84cd2e8e4edaba1c69b0fc63052374c6dd2d221ba4b7e9742ad071b742eb8cfb2d062f12b48c44d2d211ba6374973d8dba0bc2b48d1c1029e5a42374d5352dfa312cb7e97450dba114c0b195072d225cf425d869b0a1a5be4410882324061f8c37486e10b6e472c5e946e98dd25d12b7dc82123b64f52b48d34929925bec2bf9690ae7b5d14a9a96fd19f212e4374973cae8b058ca8384530dba54d4b7e9745116e29d4282869b2df62b14b878859240648cc55a56fb8986145423191c106ce020cb7d814d078212948c380952e630f4cb98574da5ce4a8cb5d574ba0360092ba4c5870b0a490aba3c14327a95cfe34d8c14ae7b302467f46e98986058c23196fd0a4e1b5c2568377098612e4b7c88230ff61f8c410920323b614349ea8143276e0614b9f806d0dd216dc9588bb48dd31ba4b9e839cae7f4ac465c53b79042476c40f91230a1a0624041973f030a03149db480b90161e740d25745adfa2b2a91cc43b24715d0eb9d8c44ae835bf4628573f88b2491c095573d86c21a4c240573b8dba175c7b097398b6216dc5e64d3f8aa61872697cd2f0856107c6694d2f998e1094665495592aa107c4ac4d279a4e10ac20f8d3e9a4f34bc2128d26ae6b5cd44305737a56216dcb235735a4825c42b99c69918215cc6226836707e15cbe25a886b8a121a6460a886b24654f0e25d93c2ae5b114c099572b867a4c5c0ce5713ae260672b94d47126dd4f1e9e383f0ad5f5abc50a572782b64a9ab92d1d31861449e2289126ae471a64919572188a60fcab72d6e506755c7e8e98c2aae3b44fc2fc571b8a9e0092b8cd6d518455c5e188906aae2b0f3c21d83f4a86b12d4a1a563b82a64982b1cc511089e14e2a6bc0a7033947de06482912c753d3e14880c92c710dbe2d98f4e809b0dbc8fb94d729ee0132b89c0a1025d5c4625c96f8ae1f)) (q (ReplayFast.packedGroup 6 0x13443a957858a0a14ca3fec0c9224620149a6830d0ea2187c3fe5393a69a207c9c956318a0a4b8a8f1c6af0982478ab11d6232b3151ae258946a9a5b12e4696562b820658c2aabc4cd2c5517be2f7809ca5bb4b7c96e46df89761b7a9ddc429277549ce25d927282db12cc0b652278a0a489a896d5572259135e21184d6a9b70594a6d57838d060f8433e5781891a1d0abbfc3d10be1595e28296572df15df63569348ac07063c90c91230e06580abbdc6a119b959ae18c86252bfd43b60ad90eca7270324213977b0a6a1354268848503524e4cb35475389121d4a405c4d50a651d4e064880b08091ba606484272ef614cc186881f0ea6448c402861f0dd15dce9bf9772891706a40d584df091553c621694f0aef7109c299934d103d5de62e2837d077d5dde3058684aeeb498419d84df285b50b43f355ffa246486439f874109be57faa38c58d0d75146e18c87e50fd6146c90c924128e2122a72cc2491cb15dce40f8532aee3161435d576b86be0d6c1fb57618df21c72ba2c46908ce0aeab09c741091a584ab2fc381082945461e7965e9a0b45446828cfaa2a310ac8a850ed8d8e43b2b9ec4c124995cc62e683c2a7a74f4c44057178032007c1ae80db08294d364029123019206ac0d4848f26994e7e25c939ea43f487c29a4b6989722da2b7dc0e91c415b1e28292b0ad4b0f4c04f541f88ca507ab41c637248d592e2188534a97f52fc519843119f554ce1e895298b4a1902a90c7090e9618dc319852708c6130c94784ad002e0e1aa8fc3f707e60f3c22e55019f0e3f0c1218e5ca97f10b42158a38a8b7183c22583eea843119c35c53b788764ece1e78416a75f186c39a539f8a06592a87dd0fb0e394dce18892c8a6730c44ba252e38dfa4afe2fa871ca54717d484e529f8192323a948c3cf08720fd2923c3cf28413f9e29292be9f73109c0648f5b900a448c26f84db276527f61b9847c8dd31ba44fe4d0f8fe620da4fec427275d25ee06487fc9067187c9b947fda75e1ba624784068d2b1a5441946d3879e10d49eb43a181924eca1cfc7992246202440f95008333047c08e868481cb1ba41cf85190332039403683a10da605eca9a8bcb0b6e2b2c3fe8d0d12ef1a7497392a30dc11ff6a9a8bcb0b6e1464261924d08fa1a4c1b0929f06f2340c1e7928b2e2d1b4ea9a8bcb0b6e25dc4bc806d017e02dc08d810315962fbc95081ed0f9e3434261814d249a11f4349836107b64a7c1bb837925210e8636983a101ca06641c486e9073e1ff4687842b12f65db4624497b9fce29d23fec07f0a32114c307928b07e613e41e987ad06ea162c39a830305461832369c9fd01ca046c1d0819907120e7c36e85d72e72343c2158f5a87431b7417880e502f61ba41cf819901ca130c231806d09761464926847d0d260d6c1b092471f724a2cb9c86e1253e217c1bb87fd074210742158d0507ea25ec29286030da54a2e28c928a9f7303940cc84bb07120e7c36e811b13fa175cb9c8fb925c6141ca5f524786c212ec1e79247253e16dc53a8bc70a0e4c0620f939f2a194a7e25d86e122320e72923c3d1079e13b41ad846306ee0de44b886d293fb066425d80a1253e27f2072d53501ca5d82687cd0f159943a628396fb0a5d343ebb68d0e9a0b10ac68240e5873e066407297169fcf2b2434e941b23aa5c3a7dcc0bf017a29d45668bef03e610ac0f68fb881cb1b7417886e90c1e114c0cc84bb0a320e7c07281890a0e14c440f8823224620143f18fe702560fd406283cb079e0694a9984912e8e2f1a7f3c0e50a0e066425d924681cb1ba422994390c1e06641c48519073e068c4fe812b07e60fd43d684f309da0f3c1e983d101ca002400b806500c61b4c1ba858114ea16dc6094e239c463ee410a8fe68da7058c2618371095a1b4c87449fd8dd2066425d839f017e27f453a8ad10b6e59f455a529f8312141ca888530a523105468152478a6220848ed8189248d33e62d8961098335a9443d4199ae7a33e460c9535073e066468a8d0d0d3a4ce45654199ae62020c2668163030a050c2268cf918320e7c25c92910312141c298881f1042208c89191db0fc60664050812b018a0694248929f2a425db45e45291959a2b24a338a74a2a3109467a4cf98dba0bc460c9535073e1ba40b19731010613340c2814319f22fbc4fe915125222f2ca948d0ca523133425c976aa2a3516c5654cf9817e5b1a60cccf909861b7460c8cf9073e5a0a67cc6dd05e20e7c374851908a6183c0b195070346454498086c1098654d49db85af299233e425c8ac50a0e4a429dbc39f0dd21464229860f02c6541c26195352a3e020c9a4836720361a4c1e083ef0dc20f4c42c918723b625dc9db88b6aa3f0e7c374851908a6183c0b195070346454498086c12a6a33e425c951f15894c06261898719fe020c1b3901b07820fbc1e99186a2a3114ca1c87090dae1d2ca6c9151251e005c00e896d01ca53243379300aedf0e04256576da202434aa8fc5072a3d5d1e2db86e6a8b72b24568869d28b54a4629888211046476c3f192910a2e5d1abb5c5070a6220848ed93b6ae8f5d1c92553e182864f82a33c4b90a061a74a3396baa53f4a7c68757698a5e4754b5d57678e1218249479765a43a48b2bb1c5b70e063012bb0c39f18955d7e3849216ae77141cb0f5731873e31128a8c70922a1) (q (ReplayFast.packedGroup 6 0x292c2dc58d05fd5e562b69794b0b3456c3d991250a8a20f27bac4a5093212a424f946d075a174a711d8591eea0874711585983d6088c7115857840655442dc569d841656e4b4e58558a2a0d9c1f75853a9ce05e48cb5745ae8a433c34784feb0a351f41398beeb09f58244c4584da26617948d58230a3ff16cc8ff584b862a0c44643577baef633bac24c017003a037ac23c5df011602c4c22d1490451610e23382bcad6b446497252b582be06ea0d6c4d703594a6e1488a128fbb1bf434d82b50d861f7426a92af256a21a4244935c8fbb1b0c17d929b2d6a1f72b03c6a1270154a6b039528b08361045c586a116f1610634d869d16f560fe72380e91ba560f699c8b23061e2c92c1dc3932a99579629395e4a3d705848f55695ad2a3c327bfc2431efd34fe2a48d3ead2b3c9411f8e46948f291c34e8a0cad1b58dc69086a11a2154a64cf86a1136d5206b468d570d4235228d4cc35164e0c6c612509b895a179ca94509782c6057c1954bf396362fca5f5c42f0b62414258dd6f5150a07543c496f5150a072458d81d517de474c5f582ed17ee2a145f78bf90a1a2fb418892caa12b0c640c486f9241e12449305091ad2a0cf2847c7531eda1d2a7d3c5d30ba21b3c8d44f8b9f164254846864b211d3e2e84890970cae426a7c0c11d020e06ea230cf81290211847fa4f819f163e9c11e8f80b04319bcc10583980f6020c0ba93f2ae9b062460b930509125d343c353058a164c12c1bc429090960d626786cb02be14a40e482d309ca13a427584ad277a45640dd5833839214fac18c507239160be0c08173095955f6014957d231e4332c16c2612c3545f68be9676b05715d41259540ae031444b8052bf8a1a4afa8eec14323b960a601d8150b04f1c0c18e88b9856a22e49994da79b4e59dc7f1579f8dfa439a9f7c343069a412a9eed3ef06794b3e24393dc9beb10dc9d9440d839213240b585230dae0ca49d392cf2f3e470c27b8539095a10346fa58258d8e0c5cab3582380d20832c10d1e50e1e4ef23f0c6fd0fc14e0637e82b50fc14d7ebd4881ea23f12e49af96168a371f9428d911f2432121c9c051cda39a4ccac0fd09d1f566076120900e998b3314b01881eb0374a5c9355819863257fc92c5817a4822142c0ac60b0ac94c0625b83792601604e05c80c10049604614a87c10eb655b28bbd1771079603e3658750b01b0fac241580b88ca119c27984f52bad55fe2ef957eb0130e3c1b1453f899214fa219c64d07fa10cac03c6790752175a794c49d05c6083a78cc2bf05863c62179cf4b05e63ca28bec2e322f9570e40c8628a0db184c1f9420f841e084403384ac9f530edcbfd4f9784d2570a779c0c3012206ea76ccef31db23ea41618f969de741b477982c11df141b616282bf20d960167a18e9b01d6394ac01c64f2b61600632695b087731bcc1dc85d6800b1ec43dd8203000a08a2bffcf531eb20d147a157fd839a525abfdc5810ba95fe60e982d2afef13348c3802500fa0f02bfac04907e15fce1938096afe3016ca6957ef832206eabf6c1d505a54da60b081c501a206ea026c083099a14541b391c1089a01341e0814d230e02dc9b4551d9eb254747a457eb8482462abf4c2d7056d5f9e10a821f1fa15f9676982bf1e915f8e7d58efb057e41babf0ce170726422a1e2c37d07895f7e00a801b01bd5f76329865921915c1e0419706aaaf002400a81512aad5f6e15b923f027a06129b0c18926c214cabecc6a12a2d5f5e361948aafab0744041829f2e0d515e25c9456a8b31a6c3619458afa7476c41085329947328c66a92091a855f4634d9458a1d312e487457cf89724d8abe6c6c3165a2ccca458b2491e723cc07e57cba1fa47babe4c8732482506abe3c1c702be1b2c92a571b83c65c6c0fc57c5a0963f8c10d82190426429c7108fb52f8700f4be0c58303f11836023860caf7f11a42318150af7b5ef482e865120ad5ef632a8653216d5926261814f2c915eee34582b8af73057c91281bb0262064495052b9831e056c18d81ac8c13145c30492b90e595ede028802701d201cabdac56d2f362072bd9c09904695e162139784902f4b9c0a588170f22065a72cc00b01bd307e60f8e58a83b2fcca0e8bf6af6307b478857afae8a3662bd6d7ab2436585abd5c4b90a695ea6402921908095d4628691db240647bcba89232af4f1e1c43491ef250a5d460a19750af4b130c28a91a2af4718dc9df57a18d7657a435a538384425502946c0890159307e9468c1f048a3a0a946c24b048e39aa72ccfa71cb2307a405d1bd27e51d4e2f6822e8743201489183a08e87145c384872c891b118c23386ba880b101c202848d2705123e25481ba8813109c242881f10161d4a0d5c1ab0352123c24884dd09be10249468742af3f057c0e481c0af3b1bbc2bf93e70ba95e6e3d587f306c55e66006800b04aa08c42ad82bcaf2f009c2b4979587260d8abc9c25912115e4618b92a52c395e3e18a815b26355e3614892d3a5a651228fac48723e95e2e2f29192a91712e4a45522ba76248acb88541d96362a142838bed09720ba4a0e8beaaf13141c43657878a0e14c2245c319091524fe176893ea65b48bca6c45cb8b9617149284cc5831e1c0c996853489174864891848a92f733143128cbe890b2014891897a873f1e641cf8809090a101a3a9c5330a6a) (ReplayFast.packedGroup 6 0x1c2490088ea91cb236447288a2a4030cbc31290aa91cb006400f80110046239446e85232bce58bc187920111b606342849606a4030d6c7bc88a30d260634286938091b3248ca0988d906b64804473952711b6434c40f9219241550ee1869222a4430c4cc6b520b866a0044011801f0032482c475933305da58ba905c4cf08ca0d7436595e52d954806491941311b2133c19a846506ba488490586cb2c1257940a992012246207c869943b2d9661daa1dc50731914886188892328262364662940d084a57cc28198dca4170c4491198d291b31414b8c92210dfa133c1ad80110046007c00c88d911d6207c189920b24321a4c999962f2bce138c921913911b54886b04815306ba119426795e50022008c00f8019287658bc187922111b31414a8685332f0a236420e95f1110d50ee18891cea827637c491943b0a0a1bf429484cf02be37acc71881f104248648ed9203319a1c6c999869331ca504c4d158e586b6120498c88cab1c7133c282950d0a52057c6f586bf0dfa14ccbc2841d31c60c4c90758e3913e57c44ca543b8a5250ec4de95e7129e4ccc440924130ee63862838503319161de491950d132614cc20e8427084a57ccaf88a4aa877133c294815f1bd61afcaf3835b2a4e61dc4a989450e060c4ca1d90d2b0ef61dc92e98d2b0ef434cc3b882ab1bf057cb0455f39246107c20e95f32866264ac6ec35b133a549c4d858dbb1b243dc4c758d9898e360ac6bc7030c4a1cfac6ac0c9065e3adac69c35b1346549c4de58cb86b6632ac68d1db319f1f9c19d58cd8d7e1b3c4a983130e79632e4d49527133563261ad80110046007c00c88b12a4e2322c63c18f282d63161949342b187113ca1c5435a86a1a646808858a9870c5ca6158c18a1e3fa2c5fc709250d62f6367852902d637aac5dc4f509de12b25fac4b717e962e67a1821b1e45380e2ed85750bee44d4aa5462d89d6380a315c62b0a8a18b2c5bc31119d962d6130952ab167145c92158b18a2214dac57c5130a6d62b640c87bab157093c15447798bb61de2c54c4c70de9629e12695caa8ff177ca3f57c98a0a5f24a0954f9a4fa052c9744db981d636e272cc151001239621a4c34929f1540e381936f2436540aa68c6a128d52fee5fd835b2a4d4dae15a8f48a6ab5be4243935497f713049b54bf9897630225fbd4d103f12fb61778bf917e62fb4beb8bf697f32fe4bf98bfab11714647f34bfb97f62a14c458bed031a22e638188b8b14b48648ed92e924294d7e212862526bd493e0dd84fb249d628e2d88c049beb187c0628df4b1431ab4398561385220c5c92cd61324b1437e38490dea9cb0de4210862529ca4ddac4fc64320c962762058642b1371c0c26c589989f60fbac4bc5f32735463e214918eac27486440286250852584a952c18924c1463e18c81aa880b057c19681bc8357189420280c903551366952873e89af463caa5449389ae124c26c93feacc70ca4b3158958a225fb2222c4451e99624ea7b9476a2d31b0cbaa815b09ad202e8b4880aa38f052c48241a783124f548e381a6a95b11a4a5658918962545ac47c6cf0959623634e82c8a1eb146487a50db8fa2436ac45c31d17d90b26973814b05915dde2e49776834b069440f84890a5d62162569159038546668cc86f4af6b149cadc967709ea4ef2bcbc2a506a9554616f95b88f031e0419b536baa4e1ab428b940526d5477e8ef93b0a9df07040df84ab09fa5262994c20b2b6a08242ab800922054a1e00f8023032a507a918d329031a1f7c3c79304a24b542ca95872e9e9b074c29f4f33889e469a797c30f24613cb625d84d69e4f145c38494ee9e3b1a9c9164e4d8afa199c30e4e4389fe1c2488342059c8608141219885046e393478891371e99393678d9161226e3932727c5970b76554489247798c9a16641fe80cb0c5220643bc4e43840a090cc4282371ea6390c78d8b2122c2393a785c4c32485390e7a98205048608f4c428e431e1a45847234e439ea608147858243046e45840f9982d03ea00246dc8549041a3b1c7214f0bb10a3c6a763c39300565ed26e8cdd1106d39160258237250d37463f99794840b62147858237040a2c847974205b10a3c2c11b925731163744c428f0b046e44dc7968ec72a4a3914bcb87f122b607cc006952b03ea3ccc2a682c31e4e0aec16682d91e3a014c2cb821d04095e560159794b11762147859889846e586aaa9c2170b2e015caa958878026030ac2bc59700ae615a12fc08f04bd62161208f34b10708dca9540758ff21da403a58818b2e615a7cbc34d1f2d0bce1798f44b0ff61fc72282391c8161fe122823b1e1561f67298f4304763cd2792d87d0492090c792587d9e6208ec79f587b9c8e394411e8e44845708ac894c57522525faac3cc1d301c961de3f6927eabff0c64aff58758a0e063405395110a6510163ce88830f3220240648625080952a618094a8b0e74e9c27e9398b0e30c64b019258835b056c363832103594d7e9af941aa5d71b2c975586f884e5eb2c36c189254e0cf424887e50fce48648ed92e90e7961ae28b84fea44f062491352b3a5662152c29c6ad30a561a689193f4b0cf1e1c8ed921910421cf42438530b0cb074c8f6586383120c640ce8787224648649fa849126a923ce4798532b0c3031407596d70385617e1968f4a8f031e043f5585d8a32))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c31284d887ff12fc893835b118e141c28b847d2486050c349923b0f0e1e2c8ed92190f96208486b894d1c8626ec29887030626121c39e42f581ba14d4435889505ea145c1ff851d134e264425b835b0986231c23e85070286209c5ed451d9246037448f853510d6225417a83ff0a2e0d6c261847d2486050c349851d0972109442c8c150dc216c44a18e432f5a265242cc0110046007c00c885710b2218490c87c92482585c42888cb1c86435c03c451d912a0bd428b835b0986490c349847d0286037429a886b2d0e252c6f98e430dc2252442c87c921ad0ffe28b89af134a0d6c26188c308fa0634428850723b90bd629a898f01ba5a1c491855d0aae0bd44c5899d0b620ffc31e8d0113450ffe48f886b112a14d44c7851905ea266c693899d07fe14a44c585b106b600441af8023003e0064384941f1162061c42885071042476c0ce89b127350ffe4cd88db062233144d18527317d0bd6490845f10d6247c29a8895131e34b406e9687124626dc9e08503083e14bc40f8825109e4f1c44988c30a524864b0b89230a3214741ad835f0aba1584011801f0b6226c41fb83ef017e048408488cb1152047c1188709050e301ca0f92ab1ff63aa415d818707fe40b417a84e0936317cc30d89b12c21224e28c835b00220d7c00f845d11254f1e48f886b131e248c9e0841f1a5a14bc41587ed2db6228a9e0c86b117d26de44a891f0a6a21ac4db4df38aba155c4d28923135a18f4680c625218926de496850b031a14644c78923083e57b4050976b0be6186c4978cf913630a1c481498f81ba24c244ac86b01ba14d44918895131e26c44d389b7133e1094be449b18ac2153c43580dd0a6a225435996871362252c4d48df3133526c62b0854f10d6248c06e8535112a263c35996871362264c2d89529218d26c649180dd0a6a21ac44a898f084a34b4282852f1042480c91986991249263e4c789af134a26c44ce841f28361a646808820912b145406e8fe890d7037429a9687123e248c44a886b0ac211941ae854f0992235caf298c10d664f04463894d031a0c3c288953511324bb4b8188e2a7830d7423284c92bca235c9e0899312865cbc4c553c18b624f046f98924a783235c49a486b88ca0d744c789af0976132446b95e5318226c4616886b1339225629a892f01ba24c448f8923112a43449c9c80911d60c44b819879113d225648f855d0a6a155c31e80dd2d0e248c9778895132a16c484c83071e9a227c148851120ba09a4133976a912b189444a81cd1ed12256312925b06262254148963ea557108495552b99f863a3c11f90249f9f24c407288ce9e9b0734a4a45358a6a116e227845b1e9914d6490892301ba24b495c841f115a063428384b70a6a20848ed819d111202847e780a71262240c49a86132e665dac28a8924a69f403c81f823d21394ae620f92b90aba15842ab854f2bfa24ca95cc6fd0a0a53a441091db24061c742f988ad06b638c40509720a50f114c05f906ca24f14547f44e4388ca0d7426195e49ad7130c28b847c980f15742ab864130e526260e6912692f31c7ca3c8f7892eb1c6c9018c0691af149c289870925de4a1a449c3f107de186c061444f86b600441af801f0a22360c87b844f097a4f1c1f7861301851e7638485270a324a1a389c0a72a21037617780dc835b0c6c18e88ea81bb06b4491871301ba1e74449897511ae057cc278979084e23744bed3d3266525d64bc842706364e4a06ec79d099e1c4c0d68923003e006417788931282579cc5e88d701ba07646b5496f803e00640e3815f01be070246fd3c127e9237646e88bf0a1a142cc6548dd8a0a63823cec713124606b4177879c9013063c0c688a28f3b1e74859896e8f3b25e41ad879d130a549c4ba850311ba448c90c88df1012235a46fc4cf317a057c4a09333309d23764bc841f2ab225d246cc4fd0e5920269d8940d1282058cc27479d92f242cc4b784b7083e1e7446b8505278220223cec5050dfa133c3ce4809a7620bb44a0479db17a057c4a0984f063a518a389c1ad12460bbc389953511251e66a5089888e271c4c46f88d68e27148caf389410346032495c8799130a144c9b29287083a1bdc38489890e2663644be47998dfa148caf3894101924ae4232835d0a2263644be84290e26613c255982f22251c4e3ce88830f322024312831f2f02101a0d6c1ad0e2623642918e4311ba0c4419a8923003e0064af3894f0a26619494380dd111a1c24c6a41ad8e26236472188dd1246056c0d6818f062254d4c6c92a711360a444d841ad82b6148c0c783110a266194943934f0e12227cc619703019263744d998db096606b2a09c6cb2d911c4e46c8e4311ba063c1888023003e0654389963b2c111c4e38a852308ca144438953818dfa143471891ef0e3a00b4045920b815a48068a495ac91b323642678e4311ba248c232835d117e48044d291d3129257944d6966b0fca5b7c47e52019c86237446c88bf031e0c444919201112e03240d491230fca5b6447e5201899e0d6c1af846506ba114ca1c89a90a1a48044a495e52bce26b427183f10142618a900d439241226a2721c8d931be237c4d685292bce2524a5088be91cb1a8490348df83925bd246ec8d9066a248c008835f08ca008c00f85570032237429195e72c5e0c3cc6c88df11ca144c0ca92871c86) (ReplayFast.packedGroup 6 0x238e0c494d691b7057ca838c1a91af056c0d348cb80724f62464c0390126046c06148c78af64fec0f748c3a1863f0c1118e2a917f0d2419648bb8aea4332458c8a9290e60aa454c02f01da02b2453c13f225d228e12382491c81227e15f82c31f8d226e28a89fc91334fe48334897a16a117244ac51906112236a558ede910f58644434885910a586444648938aea552a446c349110a221e0df81930459221644283492ab606fc0c98644910b093c12e825504b608dc79183492982223478d83350426221471a88871da1221615f82c504260d24a6083351e9244bc15b8f631ece0b343278599110922367648f0d057e0b1479b912f1e81221e767982b0c9e460a442c29522a60802436cf691eba19347b248098a9a4aa2403d24129e11e769608ca8890b1324c57439f814e03f219fc80710fa53920d5c429035506b60c481a8834b142447240dd8a22073488940118022246a03cc5152bd1008e2838189084e03241cf84850349004606e8931115a248c3ce88090a0e12e4212852f103e48644368821240603740d68011137a4a14893833e802306b43ce892300f2004440480dd0046074489390b32d0e15842a786b30a0e12e4212852f10461fec410920323b606340cd88852a524a12442c99313420de42d8839708de3d7a011c1ad0f3a248c0088809084a14ac06e846506ba221422e9127099a5794a948c1100462682442d1270ac2153c3599529217d21ae266835b06ba21aa0d6c0790a32221429381ac910b1e74491850709722024212852f103e486449c886d8e064e32404c011125d113e22788208f3b24b4c4a80788dd3050c349853489b30fbc1f880bf0c39113e286835b06be476c901819d312e1c72191d1f30e390bd61a48354835b5fccc5f4011915a01e417481ad00f2248c06e832300220bd436186c112a50bd649180dd035a300403c83230a0e0044490841f097224e448b8703063a5182008c1d10a4e0ba4008815f2fe64e84a4d8deb1fd21afc17a948b00471f344a7401183a230042b0802305760044a4882b5291e3d1447383ff8686025a008c18d09720044011801f003258bc4a1841f256e43a44a2814309861362191c3ff125906b61ff892d00f203744918323089e22b43ce830d084e12e4283852f103e06b404b886d06361ff436b894f224e5ccc4a241ad8f3a06b437480110046007c00c82e92c5d1e7621384b91012141c297881f269a21b43ce8f7711d5202640484b924ea228a436c8e7224e5ccc46d46e98a0e43bc49c444f889e0d2403c444f92de01e2191c07901ba1ba444381c7089e227c442850710da0c8c446444f803e006422746e9910a141c0d190ef113e1e74893889b2e66283222bc327116911561a481c0889f0c9c06f94ee86470c8c4b743ff80f20754a26433f93461a644de42f593425f5c4a2407987fe0bd448f80dd12460cfc22784cd08aa01e40c688510a0e208441591db0fda066c93f814309b22514600845689b30d6c23e84810a2e1a4c608894e80f312e40088023003e006403c830f1802229c4428427243e5b6222ac44f099a0d6c008802306ba007c00c84d9117e01e422a887731821b0c1df88c9116216bc284889289b3113c1ad818d0dd2142c26c8949061e300447e889705160cdc3f391db033a0284053844b07e6184c4884893896a1bf434c89748dd3224c43b845531822514c1986e891270d6c1af899b0a2a516c89346e9a3a6236a227c46506ba1334af290d118021ba422789ac8dd31ba4283911f113e24041458a048dd32214c3788ca867f0bd485983ff05ea247c06e833f0dd2224c87b889691272254285818d096a0d6c1af8893134a0a44b2089ad099a57e44a486c3061e5ae4b9586990142029c4d4985d1221225644988be8dd30cfc48f80dd12461ba445d88bf110a0d6c7bc88c30ac2153c35a829111ae232c18992588dd30cfc17a80dd0dd2266c449c4c506b60d74224886bad160efa374c33f05ea037437498c113522166a7d94ff0a691ba617a891f067e0ffc49184bf06b6145c23e92430d26050c86886e9136626b497793928dd311941ae88d72bca1ba44a487c90fce49fa374c46506ba235caf290d712910cfe1ff82f5123e248c19f86e90a0e214441091db2476050c8e089248dd312e445d88c3110a12fc212964b2f5a208441188cb24061f8c37488c90a0a53ec91946e989720d6c008846500460d7400f80190a2e490c3498c152bca01e219fc3ff123e0bd449180110046007c00c850308ae230c44284250522447c29988cb104220ac90187ed2e46232438486e900f20c3c19f46e98dae248c28186e9114653d49cc44578a0611941ae818d10a2447cb9988211056476c3f6819d24fe115c44f886b1119115e050885110561fb493f842730ea115c449890306b60d7c42c80a4912711941ae89bd10d71334af248598a3224d222bc35b06be253cc2e890687ff0bd448f80dd12460ffc4cf8457134e140c4638859135e1094299881f105648643f6922113761334afc927f129921660c683ff133e0d6c6008899084e57b405080a71226112c83647cb861e631a22bc0dd1246247c17a84d908ae26ba26ccc01089d115e463818d0c92115c44c923d03923d3c47143ff87fe13644d345358a1a47bc28ec79110ea48ca26cc50f3182445c46b8877113226ec4d782910e06)) (q (ReplayFast.packedGroup 6 0x1ad417682b89c63060c261817d1e7237547658f1f029608645ec4e279e8a3b2c1618f509c0f0cd47a9818122f937ce6f9832909fa05ac0e18e071a0230440e286d7066a1c2427a852703020bb48be82e721e25f7c9378e2710561fb41a08a1505162e8a713c50710a214c425b8d3891ef23dc8374e0f8fce0cf2703cd010e12381a6f9cd010e1237cc703c1c918dd37ce68081c51822141c3848d011be60c3470781b50e1e0ae419a83050dee310450a818d056a49f475687df02fe1e3c9668e069be71c3c15c8709066a0c1469687091be5383e3848c309be73cbc6184deb89821b2c27e84e90a4e16948cc4d2d8e123102680c7092df933e63ec87e4998b477c3ef4c118e122a82603c2231ee12f6e7ed90350426086c10c8f9f21025f0c70749fd88d2610a4dec703062626ee19d920f259e1faa12ec25d108126de07a80b2935b03aca9e49a38436557249cc5830ac924c6498879e926b0b7cada446588ce1194a0149338b320802498c7b32b5924be3fb8845107654ec2dd492d9a1e16ea492c7670f860a4a490c46308d2491248fc56f042e165c2dd491b824a046c13b49178caa0a5a477c57d0ce6174a473c59b08ce11942be940091cb19ac46ec5e30c81233e02880ef00e522b602097be8b0b1c9c2c2443381e210ca22dc0ed08b5222681e8e6b04863fd2419c833048a092411d8f84906720cc72d82391cc920ce11e82471ca916162c2848c904b15242a5863e90233fcc863821d1c5d006600c801f01b520360c4879a8ef30cacb5583308d6712140ec463b8c7e46ec8d045618afe1ae22a7c75b108513662f09587229e08a2245c02701ee01ca22dc05708b510ce4ca838f22762034219445b81121de2227d6cf141d104e7388e6c873f61fcb4a41058c764efa07ec01101fa10e4082892d01fa15742b085570a9e0e7c209893128662484216845b1111104e07e855d0ac2155c2a7844f09150e7e07e855d0ac2155c2a7848b01fa244c49c8105125a0e7c48f801106ba0d7c209861f0a4a13644989433124253a440f92192c3a579c48b44d98a0a12e4a379378873f0e7c07e855d0ac2155c2a7845b88b6122ea1c893288b700441af835d082a035446780fd122624e4209861f018a041449686f9089e24c4a198921096e22b4bc39363103e1244a70444f820a24b407e8913127200441af835d0826187c25c937911024904bc388ac873f03f4489893900220d741af84130c3e0414496839f124250cc49884b9120e24d4b7c921b26f10e7e4448105125a0e7c2168f5c873f071c473410588b603f600880fd086e144429e801101fa10dc1ad835f0a220fc41ae9111020a072447340fd925e00441af855d06ba155c49680fd073e247c227863f129224e420980c501aa1104467892109162042227c01101fa136406a88cf018a24b41cf891f089e24bc45686b312623f3c42897cf0226208c248886b0fc649ec49046b3802214941ad95272bce2494af1891689b322b449780fd073e247c49684d9119e0d7c008835d26da2484472881f224614942328617122e579caf281811f9d1366496801106be4db449088e510561fb40e2815f1236070493f8329122d113e07e8011087613621cfc0fd00220e7c22095f0873f24b4490892f08560e7c46780fd00220d7c1ae843b082a22b406289a302b60ba448b439f81fa00441af835d01aa10ec20a40fd936e24bc49688331242239441187e301fa24e417789310d8249ea0b6c289073d03f622780fd31be24c207ec44f136e155c2a7892f111224b42188833124223944118825109e05b436e85cf115a248449697f3126a141444480fd11ba33e207ed7f3126a03141a4892d11122484472882b0f0620848ed843100220d6c1af85f30d66103c477864f01fa02841fb84eb116923be92d89208d6717cc1ad83f3014238c448d416d92925fccc6f893106ba00441af841b0c3e248449785570a9e1b740b6444f8aae153c497892d111226dc419892111ca20944278823103e448c218801106be0d7400f8019119e036c20d89490c3e26f4227893102db173c2d88663224e24c42d889350ac2153c49286b30d3205b40778ebc889f26f449a86cb12364ec437e8917089e0c94a444833925e222441988dd851e23ba419c92d111224bc218801106b60d744198931099626ec06288dd135a20ac3c180ff086a524a419c92d125e2224218801106b65eac41588250f06213c4dd80c501fa028421a86d310660fca4ded7f32682246c46793b1122d26ee87c8010936f24bc4968889123e22b4283978c936720ac3f696b693635b5c9a144d986be153c2ae892d06b624d426c88ad0a2a24944d7c4b12c1526b6299892c889f0d7c008835d082a43e421b8921125a22b4472818d089d146e18c851a935312ac79449a7b07a46a24d2c1cb29f9268e2839360918f00dc46349a184aa57524cfc32729dd267636b908e9337241c99649958ae660224c9c5752fd52646122938286cb15ec1b2498f847a55fa4c5c25922e125be36598a892a7178c726494f85ae0ae24a6c1032d09239e1af88e692971c54b7e49499c4e00424a2c03d2531250e13195d2924714548f149139f1e0042488d4190021241eafb80109207457c2a991929203004496e400786ae001a475c4bb2e8d239eb8b801091cb12dc5ed4365806e0d9246fc50711bd) (q (ReplayFast.packedGroup 6 0x1a4c3d694528a3b0c945a6841b0e1214340c684e90e1e12ac0a1851d033521d615c923519264b0464a47918e120c145a683250836063428681bf0e1e13a497682d31a2612ac0a1819b0f2221d46a092b116c6482464a4d4189d21c243878ba29a275a346544d098992360a20dc1bf083630d2482c4c11a11106e20d84e92fda30ea20dc32505de241461f401986ba004448880190c6e106a684c36d0d5e1bd25a6cb4d1521340625c869b2e6a305266fd7d7153d2d366808cdf064a48246848b4d155e523c5564b4d85d22d32684c2ef1699340627e8b4d08ae337c1928a65291e0bbc5344cdf9caa2d3266ec143246d335e52a920914e133161a79084969b06fc54949058d361bdc8f3474595560ad455d43258e122a8427e832508ae3902192c709064a06fc3a28c508fa745f417347458e1213a4bf68c6e864b1c241928b3286db16042bf9242864b0db43a282e9064a603c38487d30f0e476c89188212f0e122425c93f519de0c6c65947d3b01e1c3c38486f709d21f4a192c70f0e121bdc274830d064a241417787d383124f5498281430956353466f87d3195524160c4878722464d2c61847458e1206fc37b8cc30b96325c38784e92862344c1768d212e0a12aa2e5c31b198a49f2203d0fd0a110db61b682ef0e8e0db427e88b51c6a1c3c38486f709d20ba42e58507080e2d0c659818909724adc65593e10955101e3848c411c6a0db420382e90e1e0ae49b545cb99ca2e046a887d3195d101e3848c6f03a21d1c27e88b50e122d34203814b18cd101e38485cb0a0e187c2038d010e8a4f545bd47458e12141c2e5861f080e34043a28d092a2e241466b863719b934269ea98409a031d143c591db102620842978431130a4e7c6ab86371a8526166a086371a951d1625c84b11a99172e5178a0d09623402203c507084e008c5aa8b8b031a12e49ac819a86db38d43a287470c3e06fc387870909fa13d42748527198634640c685071cb62d940af9347038607140628a3d06da348425c92b71a26130c2558e4d095a050c68483770336109cb70840686db1c244c289830e8a1c3c38884f509d2149c26784ad0b4a456420885650b960db468486f51a26109c34991c69cb706fc3848e351a320c143a3870f1cb60bb4384870f198606342748d2109724adc68984ab02f23d4a71ac747037e1c3c38484e91caa0c1497682d316ca396c17681790956344c0a58e349cb7330c15c8c97056a0c6c8344e5589d25fb2726c4fd09ea5964c424e41837e1c246284e358d6e0c14b468ef89a03063452792b714193376517843119d514ee00680848a13141c42d41bf8e120cd41828d01037e05e438782ed0572142438484e918225f8a284c4cf0d961c3c38884f50a4e1bd40b99609127106fe29d8709066a0c140df846b0d4232a20dfc5091a0206fc29d87090e1e1bdc2748179067612ac3f287e719ba2bb43ec91db2406063417d8e318a1a307698192848a1334040df853b0e121c3c37b84e925921a6c19d87e724064abc284850d02f206048d18c1c980f301c7ee4e07a5420612469c5a5070d1e762058386837f06fc29d8709066a0c1438784e91a0205e43ce88d3095632a635b90a0983b298c57681c923ce2baa469c2ed037d1e7617686a10d361c3c0bc870909d23194255c4c3234506fe186853b0e120cd4182870f09fa1bdc27482b9267206fc79788d309564d1c52c8b410d36479cb0a8535167e2cf40a184c9234512ae4698709066a0c1429d870f05720c340df8f2f0dee12ac5a68e07183a1e740a585348f3b1e746534c1d8d361a846544b4d8e121c3c27484c31839234e4698709066a0c1438782b9061a06fc7978c29037e1bdc29d8709066a0c1438782b9061a3cbc5a691391855381e55691391555234e18684fd09d21304469924b307a37ce0af81790379234e3848335060a1c3c15c9339037e0c3479789151be6637c4694df38d5e1304365830d24a260f40af98bb0b4a603a5a6c4e9222612ae0e4983c893b057c0e481bc837f0c3427e983d037e057c0e141bf98461c3c15c8709066a0c140df82cf20dd06fe611849d169a60f40df830d0e120cd4182870f09d212ac60ec179234512ae3658df2837f1c3c15c830d0e120cd418284fd037a06fc25587512a0a3d141678f1e969b127499c853b0dee381c52d8b4d183a44e45a74c1d8d42143437b8c1d03a627646968d8316a1307637b84e922262d4c25a8c1c9c0f0c3427e93470a761bdc0e48c39227230ea696d42d2d6d127618684fd093a34b40c081bc9be71d44a828fde9a5b14ec99c84c3095e1bdc52d8c1d169927ee28686f709d2476c901819b13f61c6a608c7ad0b1a5e8249cc6ef28da3b640f189388d6b011cbe0453b982234b40c486b504fe37cc384853b05da60f4b938c308a771c24620833505e2304469681890d6a09fc384870f09d20c4419b87e723b64c1463c8c6725a22e8c261853b18dd34b66f9870916652e8e0c0817905da468a35acdf318221c2419a830509ea149c70386b5030205e45998d2d066a1c3c38484e906222e8c71882ed05720cac7978bb09c632f9cb6e91a317b12e8e19a870f0e1213a45ed832b05da31e4b6e91a318cd1ad629384f50e120cd41828c111c0e1c24718870f09d23ce478f86b502f6375410c8ba28d6b3b2c0a58c6708fa492c3d6858b2896) (ReplayFast.packedGroup 6 0x3a3674682c31ced479e48494770e5d478e8b5955ca3bf014c2cb94b086bb0d7c1ae51ddb1723d82805c23b201546a681f8e839d06403a3bbc0cb0eee1f0a8d0c5430c51466e8048239207146662d095bd278a04c28c9d00f2d5240fa884c093046644243995183854a114c30791330d0246fc9455175a8aa07da8b8c1cb117f22fc1aa51538c8a57ec0059298a29f1a042cd86849f9b145c38586a90e613f267e482391f990d761ae8f310021403660f8d7f08c13a0e11d8e849cc313e4a8d890a91132224730900d04763a0a806d00d1cc3092411e8e60a27315242a58646a24f118cc3550ff873e3e32878c5550db2590a7c6cb911e863c8c7c1821b16423d827c1d6711e853cfe8b081f3007a04a2798c44708293c5e007802102a13bce00a800902a13b8e0a5850b21fe4b9a728c4c31dc5391e7c18f8c986f08147238c371e7d391e1028f30986f08e478b48a3986e228c78b82451ca130de7868c371c8d395e01c88cb1de520ce4198e56845b08b4b0c9023813606ea7ffc3cf2a353b8e28b9137312662ca733c517090538de77182491c6d38f67ff8e670492408a71cce390476090c7764e399c7208f471e4ff790a232127bfc239048a39a2737d0f11f29397e2f186672335395e7378e5704963dfa72bce570482397a7c6cff71f1924c6045893130554446a3685d4a1fb006c00680c2a1e3400411f8e72a1df418c1258e72a08b580c3c34ff7a08a09047fb50e98016546272ece5d1f2a08ec7c350bf8e561c94c26501593fa42fa7d7c5c123c13e0e7c18faf047240527c1c23d1f05439e2c6940aa1cb0ae415b855b003608c2271c4e309de1cb285fc8a709fd205e0538816a16b09fc6018247048a3a3a09dc01502764fca859c05b01c2037c0c988b4a11f13f427594b2a10315548ba506d8a324eba834d4c1056e547281ec325263d40d65ca8b97063a2e9266bc6d719ad40b645a84eb25d93ff63658cd7864a1d322ecc5d9214d2ee61a68f529763145426092429757113430d83f29753186c28c951e902b0bbc5df42c985922c123f0c30f24fa33e419d42c9972e1c540d187e1102a0b245ee4815972a1f84915831b031e056c53f81a72762505c0a1879522462ea4901881f10292ea69158bd6902b141494285310d2612bc92647e183460bbc5d487e110292ea65388bad174e1434a068bb3161f0c94a09481599ae29ca3f0d1d324122ed2164c6dd05923fd47fe42c997620b245d38b0914e6474c5da81d50a1a1b0c34d94e71772052c96242c9859229c4583850d256221cc40a92e71756143cbf6937317510b26a5c8a5529721a6c15a82c9161e143c0c6850d0fc20c3cbf68b0a9feb3fd48168bb197822c5ca488bb0a05b12e434d96f92cae208cba18ba69ffb2eb45ef966116213fee28a93e29feb2c545df8baf24122f9a220c4410c813fce34086850c663ea272cd7df1cb13f6e152972c9f9f13ec27580bd087603541f8803f02551e4e1e787929f3f48bc79445dd8df6177438e4f91869222d27c7c6c129c60cfa737c8331f223ff411f8e6e9f0b486492093549eef15cc75e87f50bf53d9ec258b41061e2d4a7b1c507104f209c8694f5fa1ca59d2792cf2530f522c612588b0859f3c2478982cf1e1d3d1630a83f69e5f145cb4d4f2989961b2c9854f1f8d16253a77cc50d26a53b461a78f429d9f016c207810f1d513b2e32595b09d7b15cc01883629d5b192c9bd4ea98132037a738c56f04464332736c08b042a08fc26c4e658d4a1a4272dc51907e9395608394d29c9b123437a4e4189820dd271acb2d18c230acaf18a9a9c4f08147288f31047e3c5a6f7c5151fcd37ae26084ac9a8314549954cc58a320fc260ec5072fa6065a608ccc51eb12dfe0c6850d2dda4a125a6c3531ea523de47b908490eb1c3c388922d29a91bde3c3848930d1172e01b915c88370954a8e432598222dfc27e81ad08ae2d34192841b0b961bdcbeb82ef16611bde2e584fd08ae0bbc43a45cb8dee172c96082ef185d304617481ac96ff06b460882ef09d25fb427e845716fe30741748b3e983b13a4bf684fd08ae1c24be64c11864a106c90481ad05d206b427497ed18552416b23928490eb523c5a0451d85d230b20dfc5d7213106b60d6851d099e1b2c3848305169a0c9420d818d037e1c3c38884f509d2149c43a893f05da0ae46498941174632444828565182262ecc1781711c4e24e4a254c118d96167c1be86f5191a1a4c25b96569273616c60841ad8a3a1c241828b4d064a106c0df81ad037e0c9420d851d183a133c2748537083a444c97686cb0e120c145a6818d0e1e1c4427a8527061a0bb4c0782b91a8224fc59c8941305e05e40b98939081637ac6478c910ffa350e3c393049a8313a49769209164d06b60d68c1d89d25fe497689db24121f7e1768a1a835b1c3c60e87951a821f7c3ec878f10d247bc6a181ad059a0ae48374d4385864a126a0c6f724fa06b627492ed099e0bb459c81ad2a624a7a60ec18d0a1a1bdc8ed87db240630748734c07980e37ba5d1c4b1182d21d620d870f059a0ae438483052469202e0b1880b05cd1e469b492d48a3b1bdc38481bf064a2d3420d879110ea1c3c27484ab098659e428e4875ad1a21d4a8b84b1096a345a43acd0d2582344228ec4e90dee1c2438781bf064a106c182879110ea147434992431746)))) (q (q (ReplayFast.packedGroup 6 0x4dc19a8ffd08d610f458e47c7a60a1bdc8a6475f8a961d7a2adc5550ab51d7ea9886408e0f0a345824705a1ee2db221ec4cf0d96149c0af9835039260cc97697fd087a139427584ad03760eac72c9236826f04dc383875f0f8e0bb43828c2c933f49449de47cb8f9624ae1768c2c8f8f12c450887c726860ca4616830d0a1624ac3f287e70fd61f648ed85bf2482506c20e8427029653e40cb847119a602841b083cf198924ae50887c71362249e1458b9e8f8f12c428585311042476c0a589af247633aa3afc707026e1d7c258850b0a6220ac3f687c726860c3419d47c9935e288a3e3c9af14291d7e285978c8e0f04dc2278335055e3d0c0a592f685a360ac163d135132507fe8de915e826f04dc16382d10962142c0ff9343061a3f4a382d5e3165d07fe17681fe85a32f6461684b10a1614c441587ed24fe30f2163cc6b026f04dc19a81ad0d9650ec3a641ff8962142c298881f224607fc0c490d5174630c20ffc9af166507f627b81ba82af0ad486b94370f8e122424390da826f0cd47fe8b1d1ffa0c340e2899f2d3e052c2858927125630ec5ce8c2b031a4c1c15a83390fca1f9c38287070fa21f648ed87c905a20bdc0cf90d7058e07f40ff808b0d4600bc3ae8157026d17762ee875ea4ab04941f9475f8fb20624285845f0dfa4fc40ef83590ebd0bf637e818d067a1f943f387d923b6480c17e92e32701490e0a586a106823be43f34d2f85922c5a668c3291ff933266978ce11a5e3324697842119a1156e2ad8640a473186c96d51d9831a0c3c9c086fd05f945e606a93b69e9f035491c4cf986220624c68819a98c74fdc06c802498b3318c206cc6510ea211c67c84c9081a3d3ca9a8a0d22f22cac0e48c691852584cb808c58a2f3211c43a8cf9081a54d45068f4f09922cac0e491d9187245e46334f4fb0f22834148978f1851103667c884710ea3d3ca9a8a0d0522490c2068b2a9e9f61e47a78a0ca48730e4b208c689e9f1324a98818918723d3c62c521583225422909c18906225caa035c0d100d545e6b5b87e7240614349584e318fb638c2423c875189100ee01d88470109451e8bc93c2a23f190c864502dadfe04c27fac0fd183539861a4902c9a9b03241bc842327d9352e21c90f5280a39824bac50d0d3625d243ad89519f121c643a960c8cc34afc43886609a9321a495f4cf998c2008c54c4339861e0ad467c83389a63503cb254d27864a46e267cccf905f532ae6d084ac97ff0714b774bd9838a267e9d384fd237126160e28f5280472ffc5ec8c39004649c41768984804730e4011899f17fd106e22982a3017e0714099817b0835220e38188829947141ca244bff987230a483580231891106e309845305464a1c0e28a030835220e0c68507242a25f4c338883033a1fb49214bd99872008c6248b2b0a0e5c625ebd21328912cf627484f907e12616632948f18cd106e20d8984933f0bb42838c6918ca447c624441b826604bca8a955b0cfd008e61c8ca308360ba40118b3d02be071c19381c12fe65f1c283961918ca319c42886fd133e2084102925e967b057c0e3832703820314bf997c7167a28345ec948f0a0e35242188533104220ac8ed878323de050c5eb828f01fe01b40378185099a34c25ecc5071956352c6a6961f17b12cf60af81c7064e0704bf997c70a0e0354bea8d2718ca14cc41092032d8e319a4cfd7d717fd106e61c82e905de3194428881f22464adc61440238046057c0e383ff864e115c4cf9255298213f436b86d105761d3caad951c80470ba48a38a0d05de149c19283ff1fea2cf4011849b0da20ae420d84a12cee05fc1a783531fbe385c10c903e883736147a9834d06860c24b3b841b1f050ffe1ff975ea28f0bbc1528f8d08a607441928f5306860c243a697d50c264a1c36a97fb0d09328e1748c39185252846344985a28e09da011c64927a21d2c30f80231946523c4c252cd903e20843ec91db1c63480c71852c58a320c0430d965aa56f4ec459552af89a614ca955c32527794aa63009814a3ab475460a529f8a0e5e346164faf88a63eba94ad1d318512dee0ec8f5296f3377c1199192967b2dec59e8d0116f14a2e21297a8a4eb2084bc34faf8c1e4a2c34292e107a23eba92dc0b7263949661f1827ca48b029c0cb48b9831e22e2835c30f20d649fc244848721b61f92921c0f90679484e14892949c630634718979e86471be41919212a46f13240e4815f030948ce38f83e3234d48b6a3e8273172148ae02197c09db307a40f18ed8a33720b42308b909e632e4442ece171f56088c84c47939d0a4274121900e891f4784397445588aa03541ae8447038a057c24781bb038213ec798885d23360d2422384fb1e622174a628637065a5c6c176879302f607a4bf1479383d213ec79884eb088e04c497c866b0c5a1e4c8d9946490bb01fca83812b2a124be222ac1c508aa0354223885d025e4886151830290bb115405f8302891f0354223841710ba13ec247519b81aa0094a6d96252989115606a81cb02be1152717d0671f8e087c7175199aeca606a7d1d19b1f45460e0c198389f1b3e341528453279a183c8a7860f05de460a818c2c52061460e28c85d52ff615fca634f8d854a0744a5d80bf08b25ddca0591830c1e0ba49e69199186e3e3290fcf6b058a3b4a90dd5b52b5204a28f9c9231215) (ReplayFast.packedGroup 6 0x24f4a93835b0e720cd40e282ed128e0cb446d4b8f8626141c381986724752e1e3f298a50fcd24f693481433049138634b8b8705da1384283893d137a322249ec50702be0714a8386f916fa24f449d8c1b061a26ea270c2ed066a0c140e28739066a1384c2f4b87838a0cd41828739059a0c5cc2f4b7d8df2141c18992cd30ce4d54718887a88ab13ac0c392fe87ab0f5422a4879862630e2413d25d19b520360038c608c47037431147c98b9a5c2a311c007066a057c0e28e570e2a1f2431198d32a0e0bb419a832d126e306a3e4c697003b1ab428c870900391a8e0a186932e791a7e22697788d2f008c63046238046351a007c313187d001e003800f187e0c4c0a5850b31a248ea310d7ef08a90f3618c8b30800f003c0038c7a801f003cc6c83cc8bbb2e049068b3e8b7b0c5c18c8b3e8a3f0a2c5d244e1862e0c4c642445f89ca13cc1fb418b81fa00920a2c5bd295e01da051c6ef0e5d003e0c5800f079a001c22f98650e2a051417680a2828b0bb40a2445f801e4bbc1e6418b800e31dc0c5892a879b001c1e6845f05da434c41091db0a16052c0c5923b1845117e61d94a103bd0f362858c711886052c41341df85da30aa0d2c6c721d50526a508c2c81470a4419a832f2c4605248259085046e099c1308269049e3a247da90a9014640620a4c29102965b8c3e440a3814644a4ad64145828a05240c69231260a41144eb4149944a578c4f341459462062c50c40c7863261b2007c00f18ea001c0078c77028a30f2007c1a5098e003c00380c72d5e310463e831331360cf4add87e52c062ccc0e49700818f031c0a482912f22077c1acc2ed1845077e14886f90a3e142c22f818d0626626c5fe972b067a188431186250d2e1a7c05187e50fb213840ef835907990526063800f1412051618986a2818f0694007800710f2051462180c716690516148833503920abc1828f38818f0634148850b08be148467c8311242605240a2833d101a5c0c05187e50fce031c90185dc92c723c41f983f506d24e1a47ac43726a1220625691bd304521e60078007142d1f2e3f396b68f93491458d41a585da0692227c31318750696003800f034a31d42278007001e06946378a150f92142c5eb47c9862e30c2227c007001e06940038c7c834b1f2c0d28c2d2c3a5e44440924121a6113a0d2c1a505225e444d78c2a834b069425894c30f9106960d28a1e8f9731dc4d78a490522490a3e3d1cd260d003e1768007001e395c0e98335065e588c1828f4a801f1f1c0078e5718820bb43e59331272e32ba3e5cb8116860bf6aed90d2801f1f1c0038e5705fa003c8d2892a801f0bb400742fd85da1f2c28580e706260bf414690951a5d1f2e3e591a5244e0bb464247cb969e434c40f92192c3a0bb459b47c7800e1f1c6aa8e5728622e3a3e3c0070f8e395c43c8d4f0f962e2243cc0e7000e5d345c190d3103e20843ec91db240658c48ec82ed16891f1e4d78ce68f0716042e946a38a161a848fa942688e7364c23941ad8afa49e20c5c14b304903fe8e98c32801f2df46168b89170e0c5c9414007800e13246c1800f01fe062c0c4930523b61f9c0d686a3255a08bcb6b46a3835a003c0c58325066a612c3e384038d2601520d6c18b001e31e4ba68c3e8317003c003818b25de2cc20c5c14b001e11ac0c5846b001e1adc19a8305000e0724a518f50831761045c5853516a503fea9a8007835a003c00394311661015628c801da4720c0c39840078296057c76c800f0a16007447a81ad0962434c43c881f104220ac34986a3100a476c2df87ed0f064c1491d819708e2061c26e818b0142029c1b0986112c63034a6c861b175233a41f98389052210c421a800701fe335402a840291eb23d400ec00f038a06b486988211056476c3f69305030e4e9c00e833a9db3003c63689af18f1395e0e296fc920324046394b6d970a08bcbc74901851a2e8247ac00f142523c630c956088eb5e3c598422fa53631ca0d6c00f18d9007600e8c3e826f10dc995401d861e30ba007c137099e1b2c293833508d606b47fe93bd061a18dc317863305da554472b85510ac63c5cb64909712021a4c37786bb001e09fc3358671003a4b5c1338475066d007619a8303045d003e2b1846b0aa21aec307856308d6154435d86931e2e079c0f1800f002e0cd42858685003a3b64a768085105a23c45b688f49db3071448d81849203079c00b86f51202199c33784e50e5a0c146628ed8803b079c0f1800f003a1e24af588329db30c2c76c4e57826e0cd40d693bd1ffa0bb431b80110c66133c36596c921b61bd4349922f1cae09fc33586711e61408e322955b20453cc618683371e62028423ac47506c20fca23ac7e70b7e142c0a584749e630cdc3f391db0296065a117c2a7045e54ac0e28f31021a07f48c14f31838a06147988961242a3e0272bc335060a554431b86330c5e06b429390d708ca59fc3098335060a425c117952b226a453487f83ed1cae548c0c2514d82fe06cc416918d245944d600881c523065ee409981b72319435e86b91531745435e117952b21ad436e1768011099e1b2c29385cd0dde4794975846717b20ada86bd19b21ab05fc7a94fd39f5640fc1098fde998b09d4915827897b300540ae93f2974709d4b47827896db052c0ab401986be006258ed2052df11f1e0c487c6826f)) (q (ReplayFast.packedGroup 6 0x2406799800e91070284948440b81ba003a1e6c01d000e319400784bd081647041e6801d25de1c7c28985372a620f5c63d813b897a118c28985230e121b5caf296ab09fe169409d87c7870e1e6e0098194879b003c97784bd1b0600740078901079a0cf43f28c73166259ac0c498190f3637d462e440b801e12f40bc8bf088035284656400f8802001c011840b001e00743e346af885a25f2007c01d187e0cd400788830d5e254419486d70a52130c2318911064a1f4c9cc86370d2e44bc92646af9106254400e800f1222141c0a1923b064a476c9cc88210c6e14cc357842718b925464a8801d18f62df463c4951803a30fc441927112a126ee307844b12466152488c335003a0bc400e800718ca058c0078883038a541c4dd89110dae0ca48c08c1a9377007461f8951803a141c4de8c7a928f4c944744883803a220a49ec4b71999249e29286d92edd248e1e991c106ce112c0a697f691d3057c0e292251c0d1f2600e800718c91d0636b926b0c6618bc3848f270c134cfc30444db96e60de45b5400f803a31cc3e4800f0802136c00e85070e820f3419e851b16611d0600e8900801f1f2420084db003a141c007822f1752284a007c335038a003c4808f43067a4f747a982a90fca1fac2438269243249047b287410c9a14ca468c6a900a91f2600e87c91a4e1004441c507187e5c642de47d382c61f4a3e4c401003a102c3e3d06b185d1abe00e8a1285ef089c17b45bd803a2cc226dc01d18f5102e00e8c3e880f00746174401803a31b21cdd2eb026f1b2c2e386a7026d0d666168a4d294228aa19bd4a119d5054ebdd923f2e7903fe18b87c6803b03fcc6c801c826f1b2c19296ac803b0bb407f8359003a04dc0a98c2d0c2e448c3f283150a1e5fe45088927066d054e8e98153073610041488407231e131c063814324d254c46524407b0a632da200c50f2ff2614c511439b92d630c20a9d1d302a6425461941538312143c3658ffd064a1d2c8d397f9061a281c14897032636054c88a840b184d04de5978b23026e614c59941379106143c263871507361a4c3e481372ff21aba09bc50d0a1e5adc69687e50fce1fa426f84db100a476c9018ef90ff6067438c8143014217cc38f91c106c204dc5b7439b8a1a1c542878523232e3de40a183612a6a1abc148840706ce248cb5b87e50fce1fa440291db24061fec22a819725d21374050871d0be604de1cd813716e90e6e217837926ce1004074864b07350d661768007252a00740038b2a81ff007407f893d06b20bb493481430b7a23444b58b87306225444a348d1a4d2050c4b5894711d260944684947aa4e1ab43d6835b09824b7c28b926d24d20cd430781790c12138c27c84fd2e8a0cbcb1189aa8b7b49a40a1896b0b7a32c4587894693573d5c78982c11e8d251ea93835b09821ab496f851724da26ac30791f30c1116f64b5926909820cd459f8b830b7a05e40bd97db065e51cc5a74359803a001c1ac493d85da007407f8007128e26ec49e926902862cec5c3c319034d2cee4b5926902862cec61693d523b61f9cb6f8bb29677141c9348143239124f659d893d16452cee4b58b34937725ac93481432e3e26ea587c189261126ee59f9825170525aea9392690d5a130423185270d964efc3a186f502e244348bf4947804638d22eec6cb25561774794489b8d2647ea357c9d713ce48344f245dd8b8e3c7207fc2ed0bba03fc35792272e491abe84a8c6e81ff177400e889b01fd171e26086af0b8e1bd22eec2ed003a226c2ee801d166a566459985070df226ea2eec5dd1705248e5b7920d1675226e1768883866a2c3a42dd4ff1df1209e0a7889a887b0adc90e435980460d620d3d3d5034e476c244927486b30bb45bb91d3194d007600e92ef003a001c0e4921118ce0bb421e835918d11a5ebef90e086b3483461441df8392484206ec1c929cd0076003801d01ba077c1ac82ed24d2050c49e8b8f18450d6601181df83be24f441340dd803a037400386971246141c4418359137a31021acc85b16fa0d62441ca1516fa282242dc317241a220c18b8507304a0cec0a187eb2382490442d8cce924700740ef920d101b528467247c98a1a481a203c317170e0cf200ec0dd000e0cd44068697003a251c49186ad09821f244b582ed080d25ae1768c8a8f931f24491c50717fa41aca93835b0d5a130419a896b181a4b7c491890b00a92ff68358a30928f0cd44a386968fc30c3ca1787e0928f0074638480d81ba20344a38bfd18fa130450b8c8905da32dc20386930a6a595c0a184b723823282203c507249a4d240a18ca1080e48ea644c947188531f64a38bfd20d6310a606d78d19d92ff6638894781ba251c1928bfd181a33449de8ffd0c6e281c611830d1862309c9669784981b3034176929e981b0bb45034bfd9ffa2ff41868335060a5bf40da8c0d1d6930e63389092981b141c19d87eb02fe490470b80f10a652ff68358a089753141c9694947928e077a512c6932499251e4a396cd1ffa0c3419b87e50fb231bc61d86fd24f927ee31b93bc928f0374507480d800e008c40647c985da2892311c44b0f91138604a8ffa89bb118c26e83cb13f613fa06ec0dd0c46001c34b84c109c21ab4934952702860d6c024893d128e141c5c7815f038a053491282ed1276236c012830d26d20cec98b8454928f) (q (ReplayFast.packedGroup 6 0xc9400393ad2591113e22a800700aa5a648e992c9195d0c461e68055066a039c0ec8455089e5bf4638818900aa001c19a80fd125230ec188833b12a25b0493087e918c21a4c24484910fc61d043738c6b0b624d2462a445580aa0f34596444f80aa0f3419a80e703b2001c2278455121e474c64289511852130c28b831103120154003833b2dca1f943f387e90d26448c8ed924b0352050c0cb94d9269203b461693a9193511560038055079a0cd407381d9089e2d3c59f87cd0a1e2dda227c44f08aa252ca488ce488ab2e0428f8b4e889f252c65743cd889e2134003890110461f8c25c94090d261b0441091db0a0e244c9c28c09061a21e41e684c30a2e11546f9924a901b2034657485ba94230ea426c84d089d0d7600880d506ba2522426c055131230ea331d5072e95113e2278d2708eb007419a82f0889f113c23a8901104216fc0038a1712260c3407e893711b6529223ac90110561fb423a444f8b7a198c22747e19e360b047a4469986da1742227c5bd1a4e01540038ce7089e355428692ca8cc701549388c708b7b015461585bd000e1b0c02a938518763184287c4c30a2e143a2dec0070d864e1402a8c6f187631842de927e8c2f015463845bd8fd21f8c3f38055000e1a6cb9f885b0976315225ac4530c1e19fa239c6252515110e15180bf2e5910362218484880f1084201c5b10cc505be25a869908e5037614680dc82771adc18290a081bb218cb5d40c7a5520fba02ac055003a031c4a88406818f001c02a801d01ba04ec063840d096a1a744bb85b10b6605bc20181c903a6545c4ec44038a2657744fc911717a905be00380c7003a015420684b50a16052c34e943705661f3c35b81eb066a0c14a32413b81ba001c02a86c1270a54d450640dd800e015400e80c7081a5adcb7992e6818f14440038055003a132420384b50d3a545c6c180c680ab01540b780dc818f4bb45a84055a1ee031c30b8709000e0cd406e98790312015409d84032dc904ee18692ad2c59015606e80c70c2e1c2425e800702760624b5b85bd0fca1fa489187e3066a54c402a86932d824e3c9ff8cc68c2f43dc003813b066a0374c3c8617148628c418896db254a1fa424894e28c2f275409dd0f7000e0cd406e9879018e1f8430b8709034612f42318d832a6228aca48813a8c2f031c38481a3097a118c6c195310c2e04ee09d8c2c8c2f001c36194910c2e056c6698f2d19951f8625e8d8318ed143e93f87e50fd21f443f187e081bb143c87b884d0b7a03723f0c007061e1f8486c814326fa4e3a466c8cd166904eeaf2813b2a665aaa426c4bd1b062852331c6250cc62134402921929c9037606e8b2893ab16f462b450f81ba143cbfc89d4919b2334b944a1581ba2cba509c3cf124e4e422dec42f0b79236e0e288da940f0854abe4a058ad23b2a4f2c34d1da1277628c8f44937b02fc5d54931848224c2219c02b086522c604488b08fa7092c3e949a98ca2438a4caca05000d128e25189a8932300a473848cb8d923992081c10311952626868800692fb00ac4ca49798ade26424a8d6dd000d244e9688006922321d456448278986209a480c851000d007636e801c91c718cc317863700221592454d3bf0c5e18ccbd1801123c11f766d48da68bff244c2ff47d3811222a2227c44f18e11f2e0f293288f9315bcaa9471b80da388a382c5951d59173e28688e28a3f0c3c3ee44dd9b8260fc0778db8818f031ca7344758a3e0d021e6d0d1188108be0758dc6818f3ccc063416f8632001cba9833b0b9e4a92063c0c718ea031c0e48b2f08ea30f2063d1a7089207240b7822f03a628541e691a7083a0624148800709ba0c64063833d254e173e0a187e90912465c3f1971289bb16f469e43cda34e10742de8704845f05bc8d3841d0392074c25e84dd0b9e54c487b822f0a1e12f429185bd079a34aa2e7d0f703a607240b7800709ba14348d3841d0d3616f469686f916dd16f6003850f097a5aca26ec50f09ba08bc50b44dd8a1a001c4f3869b1812472c25d886913ba4864b5f939513bd05be0b781c903a612f426e85bd031a173c18897032a62317a2e7c1c902de2cca2dec16f188113760038a2f13ca0c44b6d96c1254a1fa434984910fc63de493d8367148105be26e816e89bf16c425d839c89bb5d443f396b72ea21f9c0e481d32db627520b7c325000e1b74c60850f097a148c231882709ba05bc8e08367269211240a696932fee0f4c04a83f082df0cd418280070392143c25e852308c61b7426f85b121320db49f485cf232e05bca3644dfaeb62d2226ec1d303922824148850d000e1b5c34d83410fce3be40a191c10522143c25e852308c61b7419a919709561a4c34587d3061a0cf43f392030e36137c19e87e90fc62c349c785b1254e2d2223ad7510622633a19fd3a9067d102e89b8978800f001c3e444078992003e6c18c58800f102c2038007001e039c00e890116d9101e00e8007001e0a4423a43cd819214340c496b70fca1f9c1d08f5b23b61374696869308a9003e1e6801d1426262400743cd8b7a474c003c007080d08be2868189063247c437c8693232e050c8e24007803a001c632801d001e08bc4c48911079a31cc5098c79187e5d443e54911801e08bc25e81c92c7108be00e83cd18f2003c5988901122208bc61f83112ea2383a488d535001d) (ReplayFast.packedGroup 6 0x35fc8c9401d83da0b2a007c01d05d2003c1e6413b8d26050c23f401d8622003e00e800f029252740aa82ef02de07542649701247a54d40d5813b149e29147c78a408277075426485110a721074b80816d02760ba465241ab83aa48f4a9a850d0df217d495f832310e61e3c2e782e90df2288428f8a1c82df13246c19535142213246c1816d0a390556a4e960f03aa13242888539083a5c0491e94cd10ea05540b7814b03aa48f4a66850b05d21c1c0d586c10b7905be0a59427093a1c5c259886916d634a40af93aa82ab0754264923d1b0653340aa814b0a16509c0b784b31a6906ae64f94a1199d0556174833682930074007814902aa06ac9b2841d098e6364933843730a6001c0ef833f141a052c42d87de867f001c0b6813b05da323a0efc007147205b449541ab82aa077c9868c590312001c0d541df83be0c2e25e926683bf05540ef930d000e28e40038a3b0a260cfc24241df897a2fc405381971d0a33749194197846e0c0a0b6c18926fe1e5c3c384d329ad05560aa82ed10a90556a9a82370616001c68984c9316208dc185840b104e05547d580a71d0a0f94061909d012660720aac007147a21ec5134149803a003c003815502da05248f6936530ca072420e89db16ba029c285814b032e1e1c3c5878d100a204c3bf884f31b22d841448101089210dc5ac8b5b09660de4312847107264eea0a4c16d000e05245b28b5d0df2509c24e8487096621a45ac92190e76187cc6c8b610c4a1b4c5ad4149aa6a63640e484c70a225c0429c841d05da05220b6c00703be2c9a0a4c1c902be001c0b6844f2d4e052433086250fd25284647416d800e28f451a8a390df24eac6a44155801e00740b6815508ea001c0e481d316c6276c40b8b5c82db055411b800706165a3435b8f51000e07245b18b652c2a2d720aad4e70992001c0e481d316c6276c0538155000e276c98690f72a622d845ac8b5b0512101a0aac00716c62d9434d8b7f168d04ee0c480c902da1dec3be83a123b61344a6b401d801e31c400e82ef003a04ec43a949d0d6e527428782370612428209dd60f003900b65a6903e801f04ec1778bf30276003c0aa82e92cde21e4200966f121e00b4406487986022196b2e908490b706243cb937f0f0e4ba209dc311001f055409d949d001d1e5e19090ec801f2c6c00782ed003a216c0039535261a28ec51387970d82595443e87e324f643dc519485b800e313c42d84c910ca54c436080071976580c42b927b21ee33d2432c6c1000e1894432983710ae43dc93d8cb890b7001c9868cbf1a3a4b1c244967d21ee1f9eb9c8cfa8357529c627400f803a003cc328189000e06ac50d937f30a61e1c9828a0c8357131c0c480072b5e360c0a481ab30a61f9c63f8c912c06350a3f3c007294254c465d400f801e11d23cbcd1d30f228e223ac4c917e1003e264801d0f2e11d40078189000e529c982890119291e5e0e9800710f2528451344758992144c00395af1b0605240d584750f2e001c30d885b191a323c22487e690b7001ca5090f719711e5e217879688eb001c23a4797897616c4b3e8c7f27521e5a29ac007188904ee0aa813b0a6a0bbc0aa960f05d221d40c4885b294e1c1a480d37f0f0d216e0c4885a8a3f1b0428f453582aa04ec1778155027605540c4960f10ea052c28794a71aba14d467848638b621b7a09dc86305da007430b800712025a3409d4901800e539c43d8cc1000e1b0434d8bf9287a05e48e08cb8919b16dc482487bac065e9a43ccc9530f2286a431c01d10ab001c42a8c5090b71a84959930490ab06240039263184921366268625188d1fa64bd8cba867f107425e8449086e0cfa3f3c3cf30a90cfe519833f14691d7651194a1145d0cde19b8c2c8e0f32cca508cee8c2f001c628415582aa185c38382e9079910066a9840119c51c1e0aa861706211c06b5a970e8dcb528450d4617a93a001c9778b268b7b1a742d886e48ad7001c626451f897616c44ba450f8d421a746ae449d8d422152227c007089e330a23accc129423252227d4a1192d05560aa844f05d20c42227c2e9000e2c9c0038c5105da00742278455800e313a227c1c9005a0c3491492ec82ab05541e6cc2b10b631c2188c007189505560aa8e61166a0f3418882ef16810c467308b35079a51d40ea94a106222d521e6d475005a2d0ca50802d16a90c46a50850d06224ee443a887b0d425812188d211187d00b634d802c82ab001c0aa815996722d1ca508b6682ab0cb4003849d030e314c6129827186905260038149197d0156be18e16805b143494e401d800e314a00cd1372e41001e00384750032240441587ed12265b6c186831919ae310a003c01d079a1c1c00c89011042480c2df881f2432001c48992e7061a2c9407e8b2f1656585cb6388cd166500764ca801988aa006400e83190312001c3608055241e0cecb2295672dca134c38086ff0fca1f9c244815502b2050c34995ff2c7a476c9ef8595033a15ac016808908fe25444cb89990eb9007618c90950312001c02a89512ea65b946a281430d264a0200cc311089e16f422a86170a1e007400c851f12a2316228fc51700aa001c261833501ca05e49258693173a03746354019879a015400c851f00aa2544630451f866a24a43a0450f80aa283a248d033057e3e52227c617089e115402a8c6f0dae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135c7ef8fab005215d403a8da11b4a46742d08eb5041a573c074806900ce1e2c84986791f4e15fc2f6438b8aea427c1c5900f0a8e3f7c26bc053042a166426b82028a8f00a42ba919d1d6a467c3db87bb22761d84c00899321261c541f1908b06ca0d8c35083892f3a42821c5c07504a22a120d5c08b035602c203ad0d500e90c5e0858f5282371eb4845405981d654fa01ad09d21320f8c01a8059046e46fc9a740598ad240fc32c95831fbe086c2cb8579201e095c8df4035a116427484c903f1b3e368c84f80351fbe204c10d81dd0b2a176c1ab85690cb21c145028391071620fc421876122b620042a388390f8a24cc10186270d8a1bfc2dc8295062e01649f5936e806b046c01e909d00be02141c48035102708dc464934e806b15a45028843227605ec01a47e980b61fa2330c3bb129515e62ef944300090a5e32d80f32a7a0a5c8b1953a8ae33eac01b909d207e091c2ba85431fbe084c45d87a70ec2600c84f854504ea2e422a2c0930c89150e02f89008213009c04497b72d6202aa03ad03f021201d42a1823728be151474140718eca01c22a2c5e50b1245d22a1c0750212385c81f8543212603eca2f8e85004e02cc3b7876b0eca1ecc2bc8545213208941ca848b0cc2014c75a954f1fbd15160848075207e385c2a1945f1d0a009c84980fb01661dbc3ad876b0f6615e42b8900f2a6e15144098fdf00a6086410148138cce166c2f1954f22fe1e5e87c86408ae301d4084903f1c2e150ca2f8e85004e424c07d80b30ed61ecc2bc86670eea09649ba8eb5025a15c402880891fbe2c6c10c8a010cc2107c06545799d0a427c3cb909f207e385c84980fb04b25e2c75a812d27660ff44ff454387c20f948458e85005603d4059876f0ed61d6c89d87650f665e5484c85431fbe014c10c974f213e15e480795370a8a080a2a1c3e51d0a0f8484585a111de0e241b185432a6e263480740758212385c81f909d00ea3a14013824901ea02cc3b7876b0ee61dc441c87650f661d843e1947f201e204c84983f30cb654ec42d90990ad20894abd485b80965f02409c2490a82427c07a85792132196411282968af303d4013866d0b36147475a80510ae23f7c10c80708ae3166c2c1934521f2174a2a0d8030ae615c484590a100964a6203ad09d021240fc03a8237269e46fc84f9137211615cc70b95d3213208940d0d7e12f2a343c43c4075950a40fc70b8075212603ec05f89c280eb42740848e17207e0f8c845857300ea574c84c8659044a5f84497979480eb0f8c84585730212385c81f8257201e177c03a90990cb245b4bca4075821202fc81f8e170342427c1f1908b1386385c0158573207e03bc75a954f1fbe014c10c8541071201d41b14541929604220d0c3e3211615ccc01883f1086456c3d9913b2e9e5e547ef90990b42574c12b900f131e204a084ce17207e3eac014821f0212244c7428ddf034203d484580b307c2161c3b7876b0ee2424c3d1875b0f661f0c4bc954b213215042a185792142262448b909f12a6216c6d09375225a3ad4ab28fde922f03d448b498987c2424c1ad903f12263a1407a8ddf1f56087cb39861b122e427c2cd88f10d165f8c37791b2922740fc7d5821f00520f941f59093211615ec1c788c706c608dc8c987f90ed2233c48941099c2e40fc7d5821f0052427412388bb0f4a1dc408489b71d09042681f909d1f56091c70b8029043e22ec3d087bf0212424c32d956e821340fc84e8fab0aea091c70b8029043e22ec3d387613006427c3d287f70f3e1ecc1f1908b06c65e541c49099131226540848eb5131e46fc80741099f5640fc1238109081e2c6c22e4995a07e42747d58575048e00a410f88bb0f4e1d84c01909f0f4a1fdc1f1908b2f2a42642cd89890ece09d428e8eb501de56724c4c6490cda17e42ed909e82ef05dc77d497b8052565c4c8497582223d4a4a8c23703ed252e336878e886710cc84540018ade165c48f8835106e456c3d08203000243324a4c6ed126f05d4256492b9c2e422cbf0802b0ada233ca57957292275e2c75a490f85ca12b201ac363006a3bea480c0390236570243ec657212521ee2cb85bb1006001243cc64b2ae11e363c685f88cc3009c33096b1119d216ea9b900e90ab162413295ca902f09349ba4813a2be3ad2406c0f72a991fa608780848fbf0e341b14797a01e022caba478f8b3630820d0ce85004e40fc07a8fab1bbe087c2bd81a101651e362ef900e8f1702cc89f98008eff15a4c1d45398116022429c900e8efb4c54849477b82463d4a0e9c1d3292d1cee1fe8ae48e2f099442e47079cda3f7a363ce171f56217410a857d24f23f7a346c21721311676346859c841f1bb41074661811203a405446258466517c8c945ed85b251922dec21d213114e6aa38eb48a3f1b1cb22451d881e442a287c2151721142e285962715860c5c552450b956a2b4418e8aa689a32a4c259ca9106262a8a24ed7e1213112165498291138511d684f8471ab6e2a8a227c5ed2f65102ec388ae8880f086c1098219213201547d544019386032454b43cd863621921d0d5831fbd0cfeb2e8096866f17942f791ab04690c8e8db84fe86235d5c54942cb86220b2cc5b8d1e86232d845c4831316a10b2e18c831f197d077e2f7916e83574524aba416f848a3c420b6c2370559055610c8f7c8293) (ReplayFast.packedGroup 6 0x5dc7ef81351d0a00dc610875700ea01542c185a9201e090c04580270c4d00de1c5807500aa05dc7ef81351d0a19bc84e8fab0496085470b8037201e09ec2ef86d30ed61ecc41e8eb5021a0aaa01bc1771fbe0e2c7d582151c2e01d402a81351d0a00bc84e824b0b3619bc88586c51d6a43e402b80890ba602c42c0876f006e422a362d10b079e46ec086805b0a3a026415780db07ea0d4c9d0438b80ea01540bb8fdf026a3a142cd866f213a0e2c7d58583184216a480786c50eaf385c33083b707e51b16029802708d61dbc2b645a9849a17ac8ba456d8116090c058446b871244ec3b28ebd0916422c1d89092871701d402a81771fbe04d4742859b0cde4274125802f30561e943b886d3016602c4807808922163ad42078d4121260fcc07b95151c2d04d62cd866f213a250c7d581db201e177c120838b042a385c2b68eb500ae023441e87b708d600de01b81348adb0464337805b2c5625348c482af120239541db88b5079e13ac1f7438b92863eac0ed900f0482166c337838b1d6a61643cf889303de385c235d08b076e1e0a1c5c66f020e0d96157835786a62ee20edc5eb071505de02a859b00ea19bc6d08da52b72083403480671f4e152c41286410dae0f3caa483b91101051e2ca8e1707ca0fac849908b2fc219442b6892d2f2901560bb909900ea01540a388551c2e0994a2f91371d0a422cbf085390ada553440680e7212619dc155417780ea01540a382651641051e02a909f00ea3eac23585a921321b147ef81471d6a551c807823f1d0a0f941f587592126422c3fb8651071a20ec48f41479f5616a484c86c51fbe085c0ed8055213e01d402b956d0f561db43f987591d0a14e40178109015603b48498f5307c2422c1ab83650eae051c0bb47598ade0f941f59093211600dc3ef46c5a13e16a484c85951f5615bc235805500ea1d64807823f1d0a0f941f590932116194401b838d06c61fc43fb8801107626a42dd8eb50d8a21723acc055109601d22f6c17b1df5042684c8e1710ba03a408483952fc20f8484945a988d63eac2f68055213e01d433a85a91fbe1d64807823f1d0a0f941f5909321161e2c376c6ed1c2d1e2e2bd8037042a014c1c7979b2ac51d6603a80551f5617b423585a91fbe19d484f95471d6a015c3ac8e850a7200bc3c580ab0ede1dac3ad87752ada032c10a83fb07fa385c8498125077657141dc8353112d1e2e07480ed1c2e424c7a983532b891d6611980548b5315f433a909f1b4236948ce85a124f23ad41c4884b201e08fc0468e8507ca0fac849908b07fa00dc2bd83630fe21dd42d48e171eea56f40b18fa68b53014407880ca88d73eac23590990b52403c02a86ff0e77435470b46ff93221e943b887f70da65e5431445a99f5611ac84c856f0bda015484f80752a8e3ad42d48fdf042e55b43d587a103de5504314d08b07d63a122d4cfab213215bc6d08da50466452c7428013010e00bc058876f0f46433442e820d041215762d482e303062202235cfab0bda015484f80750cea11ac80785e1172218a47ef82151c2e1bb474285390ab91bb608c82aa8c5301542be80750cea427c8ce92791d6a0e248cf87b70f7244ec3b886d31d0a0fac84580370af60d8a235c07500aa3eac84f95471d6a18a4ad38fdf00ae135c7428539005e02c43b7876b0eea04d484583e121260ff407680ca826b44ec0ed835706ca1d642358135028e60a477d462980aa3eac2f680751c2e2e4410a884b1fbd17b602a909f00ea08dc13582531d0a403c29c85e10abb6114369405580ea427402a82370aba17b480782412c363eaa2f6c2372c3642747d5824b09ae3a122aec055046e427c84e855d0bda403c12195251d0917b670b909d00ea45147ef8b21213215a410e91370341157670b8fab0aba3f7c10a8a6e8abb427402a8fab0482403c1258e850aea08dc84f855d2132217432585ed1d6a06841f19093276619ec39d41a19c2e068484545ed9d0a024c118855322bd157602a8237213a0904807824b1d0a024c03a82310aba154c2a581e7213e36846d2919d2b9e3ad43f7820d02ce45440348fa70cf2424c1fe8a9680ab427c84e85db00ea015484c85950c96281441f88430f66200489d85ed0dda385c2bb900f233e55d43148eb501160fec02d8e551d0915dec53824d0b1a163c850908b0aee495c77d46ed8bda427c50288450ee2210c89d883f22b65e5484586ed103a3f7a376c075228a44dc80782631d0a022c01380b08bdb427c50288450ee2210c3d1883f0f6601d47d589911c2e17b4807919f1d6a1b4c3628e848da700bc8c246c580b63954369962a8bdb281442187a31f56264470b883f22b601d42f68fdf042e60acab68e851d6a094408145ed9f56264470b95a905b205ecbf1438b84a2509202ad09d0716015403a89431d0a009c362824d16410e2e84e909f00ea3eac1c58e170af23a1401785ed0d8b611c8074627a40202c22f6cfab00ea427c84e838b1c2e15e474295a71fbe17b475a845b212619e40f086ef02f642841628efa8bdb043402d8ea90da602149c5867903c20bbc15745799f5615d42ed8da11b4a135c80785791d6a467c3dd8761030660042fc90930c9224040f086ed23d515e62ba805b2c5624041c483b72126422c2a3d801006e1fd41b144d7823200e4887438b9f5615d484f838b1d0a)) (q (ReplayFast.packedGroup 6 0x6600f800700ae3a1484e81bf05460a945f7824b00323eaa0dfc649037e1b740d0801f000e015c7428fdf213a143c7d585fd045242642cb85690b7220dc40d87f30aee1dec4f745778ad2007c05385770f19143e32486dd003e001c12586c71722426415086790b9a2f2c4f79093085a2f120dfc1a1003e001c02b8e851fbe4274287857b06ca2d345e681bf1c2e15e4092887d213106fe01380e7003e001c5e781bf041e1d8c3b687f31d7a422c89b8237049a403c04580ac8af7143c0d0801f000e015c7428fdf213a3eac125982b17221e943b387b701ce0a7c5e781bf0af6083e029820e837f007c00383892e7206fa3dbc3650a1f068402b8e85213a143c7d587b7054600623dbd09d00ae3a140d0850f1f5643542fec6491d0a3f7c84e801f1c2e009c2fe90990ad21bec1508b91226e029cbf091de8df7007c0038b988bfb3a1433c85fd00960fca2fec01f000e19e42c1909303ee03dc15089ee8a1f192400f8007049660ac2ba8b910f4e0a843b08bcb179e55142fe86fb2581068684e8fdf00ae3a140d0873b042a08740138fab2132160c7a9850f01ce049c08890931d6a022422d909f0b52403c121920a8e6f0d4c15741a180ae3f7c0d087370e751dee150961a8e6f087484c86790f5a0fca2bdc77b1c2d15e62c181e10af6175cc539093213e0edc807864d0eaa422a287cb4d055d08a6324801f000e3f7c33c866f0b065734849909f314e08dc15085990bb6403c04582291416312c3dd84272b8506867ef81a11f55105e0ed8732855713a439b41db89d24e720bbc4eb2795015e02b817703b6094484e909f0556041c0908eb5212644cc1fe864d082e316a155c251055505de02b8177020e048408c909d1fbe403c75a90931c2e15e414f850f1f56250c89b90990ad2087432b97e11c9d143e120850e8af33f7c00f80070232385c3db8fab04c615e23dbc21517311eae5e6800714f91bb668a800715e505de02b909d201e0d5c0bb45799fbe250c89b909921163b1c37641779fbe007c050827f056208dc1318fab02ee068610a873a82ef001c5e68bcb13de141c21888f3183a6164019879f1175015e02b81db04a2007c7ef909f000e05dc0838121054a3ad4849913307fa105c623417783b6427c84e809304a250ac0618fab008a00e42ba908b1c2e08540d090990cf21e2c849405782ee15e4337909d00ae42622bccb4d003e42747ef900f1f56427c00382411732085410b8e170af242623c1cc4b0eff001c54d477180ce3e9a37fc5a70dfd1dbe08c80392c9d1da68a08a048eb3018c72a47578eae42241ca8e108eaf0e341c78e148dff083400986448da7082c1048549001207da363c5970ade16e4a6795408c4f301c3138217043a3782362ce9d04823a8a313cfa51c2a08547ee45ed88c637aa21fd62b087e5fc22e9c0f11d4d12162428a9c89435b9c54941ad894206b22bdc58322c90f16265857b0096132c1e2803d0af74a6496f456da6ae070a1fcc99d07f1128607d80f51cfd0ef62cd85830ba900de01b8e1301e6370a1d0c40114ad0e2e47a84992a6102ce021804b07ed02be057800301650d8e25084f50e95083e013807283df35aca3441ad9b7603e471240aba2aa5d3a03ac5a10de6083a02ac5752a86224a01bc0fb01de3ac2015c0fb22b9007e03a8055006e007c42a82650b12385c5909099005608740fb8fdf00125602015c07500aa00dc00f82651642426442a8e1728be3a1429c802700563f7c02981ad07c2424c07b839501565ac403941ad80ea015401b801f04ca215470b8b21213200ac0278fde803f015403a80370cd636846d28fab003e042470b95831fbe085c84c857d1eea45fc4ab83bd129104267d585e30cd601b410a885d0d8e3f7c2cd919d0f2d007e7d5803700aa01d400f8e17035a403c0848e85005e08fc369876f0f4643340f7856f211642641db917e821309ac08c866b055502c63909464803f3eac02a8075006e19ac03680b11fbe014c1c59093003e403c0848e85047e1b4c37f876f21321d942be859b09160ab61c485d28213014c014866b07d609ac845857b071e0d8c3fc876900e6039c7a983530559007e01b805500ea36846d281e704a6551c119914b22663ad4742801f013604242be859b2722254a1c5cfab006e0f841f2908b1d0a15ec0d6900f047e1b4ca43954a835b00dca968074816301b402a803700ea169c47283cf0162552410640b180ea00dc02a85a711ca19ac1f29253086a3a1475a81ad021100de39d803721320e2c7ef807500aa427402b8e85004e02c475a808901d20e8405540b180ea015484e80372132015c74280270162205c807856d07431dbc3ad881c871701d402a909d006e426402b8e850162553c8a28eb5201e0234074877f023502c601b909900aa3eac058885d042e0e82058c07500aa427401b909900ae3a14017824b30561e943b886d30162403c043864480af015c7d581778086098c0f9413587c6013e763908a805701b42d3954f041a44dc75a804f21165f84bca802b0ff21da403980e701e230e4155405783b6403c2ef824100ae385cac18fdf042e560c7ef859703b6403c12085df0ad245dc75a805b1caa103c84986570bf2210c3d188bb006617b202bc56913221e943d387f70ec25e542fc908b0cae0f8c8494037a13a015403a866f0b36) (q (ReplayFast.packedGroup 6 0x401a86ff169a01c2090c24b1d0901c600f80071732427c000909d1b4a368403886490c96193484c90930b42573c1dc84a3024101c6000909f213a36946d0807110ba56ac2ae95a880e336946d085a1233a569cae784a31d6a385c1728881000a1bcc33c91af0866424a01ad09d1b4a368400080350c9201c40f0903f0cb213fc84c41e180e200d4324909d1b4a368400084ff2132195c8498b4d262a0aba038c0350c92403c84e80011f560904038903f04ea196c32c90932132007c0038bef1722087c70b95bd05d60782090c2e5110101c65a6900f213a3eac12080350c92007c0038bef04f602fc1574035a01e007c003909d0002048481f934f00e2553c75a898f006a1ecc84c87bd052a089439d407182424274038903f269e007c003909f006a42642b4846b052a1efc40d980288d740fc6d28da10002089421fce1701e7017c0ba82e90306537201ac00108d600d46d28da109fd00d6090934f207e11ac807801f000e4274000850f04f210fcaa78eb5131e1ecc3de829901e603bc8498e170cda00d2287d03f213a177c89b908b0ae6143caa78eb52256263a287d1372116427433e95d30eaa3a1227fc583062f0c5cae7446ba13a403c0008fab0482048481f82751722101e10f8221080d04865a68071a01e007c003909d000201c4090903f269e2fbc13c846b2a9e3ad44c787b30f7a0a6407780f31c2e424c330803488d7007c0038121269e2fbc21f8bcd207e3d4c0bf8e17044a331484c443f998a19f2203d0992b4e385a090c01f000e000409085a704165544203412180e2403c000843f1d6a001400f8007213a0484742824317de0a8c14b873a887f007c00395b5126a101e16c88f7186904864a182630cf604841534071a13a403c2ef801f000e00047d5824117de09d403885a72b06082c70b805510ba554416c866f11ee32fa038c01f000e403c84e8fab04822fbc13a827b0aea177c00085f9213e4274120883f10861ecc3d1919f1d6a041c8ce82af213219ec21f89911c2d00de01b80711bfd0ef62d085830baa0bb4ade43178b4256940348770852f03a400c41efa532012cc2d81ee846362b44d442298012621a107c237046107de759823d1d4507768b5974e8343024c12b942a826b13fc04d864481f31d2cbbf929680e3174c81c40598e1252d2015c0292b92224a00cca0b000e270a002c56b1539000e4e780071471000600c909d1fbe40fc00180712132196410d8005000200f40158b91026a3a1413c80f900b23ad476787e9213e0e2438240f9a07e086c742909d0cb2424c07c953f13e60c5c75a4135a07e426410d8b910006427432c8005000215a401a82572126403c14b85df071221ea015c0191fbe000c0389099000a40fc84e8001007a08dc9a7824903ee501c7424001a07e086c84e8659003e001c7d58247172209f4000829507121f04b15875b13463ad2002d03f0436427432c801f000e165c70b802b03422e4409a909f000a3a1413c80f52a7e556c75a400584362e44029909d0cb223fc2b4859703ba010c12b9299201e1cbc85085df000a2f8c34a9880834340fc84e8237269e092403bce85280e502a015ce17213a15a481f8659003e001c7d581a1048e00a4015909280e300647ef8003207e427420380711c2e01dc5cf865b0c9e424c330909e80ef01c470b909d207e06fc2038b911f5609f403b909307c615c48454077837e0a5c1c483b7118e422a038c003003e40fc203909d037e001c0388077212604d484f878f07120ec4845922b1d0a03d410795391d7901de20381bf000e196c07d80ab053a427c3e0878f0eca0e2403b4071a13a40fc0df801f080e2e440038fab04ea01c444983890f3e1e943d0915b0fee1efcba7909f0b36459c2c0908b12fa424c28e8eb501de0a4a09ac64f015501c6029903f213a3eac13a802911261e7c3d2915b0ece5d3c03988cf213e03ec75a859b0a3a424a001d03f213a192400186dd00e24264342867d0b2e15a410d98570b723ad441a915b0f6608a409a8ecf006a403ca3f8e848453207470b4071a07e427400f80070b9a06fc2038b9100e2385c114866d077a5f0c13e43bda12640fc84e8297ac560a5c75a4071880e06fc32480ab213e19b484980fb053a1f043d1913b112625f408d8faa8007192481f909d00064264342867d0b2e086c0388135006a3a141248b9104f23b3c4d68eb4826b40fc10d909d003e001c7d58247172209d47678eb522aa268a038c6490006426481f821b1c2e014c84e801f000e04d474280f5004e092414e80710f8104d634281352131068670b909d0ad240fc7d5824713222e443d3827d100616ec1f197e0800740fc84e801f000e06840df80031c2e08a43369093052e3ad484e903f037e166c7d4908b2f862e447d5827d118e0e24b154229a13a40fc0df8b910c92007c0038681213e0eecc088eb50fd258ac01e827c800706fc5c8864900a602ac84f866d212603ec14e87c10f7a1e8c3b287b311263eac1de838908d601cc742800304ae56b480741bf846e09241238e852ba63eaa0d0c407207d030e11b80c280af13acc4c401980ae42747ef8e85034200640df82291f561bec14f9137262a0fca114c01f000e092c017982b17221e9414f8767179a2f2c1148e17021a049475a88b1212508a6073805300e610ac3be41bf86ca) (ReplayFast.packedGroup 6 0x3a2a084d6c1156d032e0018a6715b22b940658c2d0dae35340c78abe819712ec0649168811314442648537083a54c46c192ed312a5fe487b829b01960c441ca833b011204243f240cb8992360c36e80ca8807625418243178a224bb452b429b8536299c148831687f72bfc0038d20828f588c0a343f98a56003a1ddc00715210e5600389cb0522001c2058ab8862f29b4530840314bd0ac65ae800714c50a765138007138d0a6e4ed8007137d0a6692d83f2852b2f3c0728b0a852706245a3426b909a314a12fcdd31e7a088c78642539e76392c07a8dd684071c0c60c4147828e561464c41dd863e2c9a0a3d5af2b1e2ce2089c00709650426214934c8197001c57e8afb21a22afa044c00713a643444e3407586424a4a039c007154501c60038a9e80a30c6452b4029800e2a3a013c00714dd007e0038a94800301cc000804f12ea0aba000c073009e0aa470b801f2126009c84c839500e63ad40388051000208dc1328fab10ba2644ae38028804f11ac84f8e1700e6013c154800104d60224742401f9c2e01cc75a8071009e007c0038001004e032c158871713dd009e70b807300020f9474280271d6a01c40278075213e032c158823704a6403c8cf91492519032e98a8072811300042be8da51b42094c132900f062e1c1c7d5407580e6013c70b801f000e000414a82b113de0994084407180e20002039d03f009e385c00f800700e642641128b9880e700042be80731b42369418b40739c2e40fc7ef82190df6013e5a6804e80e303c40748074809f385c00f8007000240fc0388649009e087c1128fab2132517c33386731d0a427c849803500e63ad41dd900f1d0617843da953680e7517c324800700a202241fe80cb0eea1ef414c898d1d05013e038903f009e385c00080731d6a051c203954f233a1a0c08989e880e701c4324903f1c2e007c00380ef00e6427c14d87c10f7a1d943ba81dd21325e0c49541dd80a20004339909307fa00a4065838f011218a2039c0ef00a2192400f8007000219a4333909321320e540398028828f03d407d80759d0a0f9484940738ece1f0c14d4071a07e013c70b800100e2426411280732a9e101c84f865303a2051c4f94073a07e385c0389099044a007c0038eb501de01cc84f85950ca624ac14d87c10f7a20e4400807521260e541fe91a12ae501d61f0800080e7385c75a8071009e169c00085e3207e03bc0289099044a007c00386410c7e0fec039823307f23a1411b80890eee45ca039d03f003e001c000900f011a032c3ba87bd08660a4a038c04f1b4a368400085a10afa17441758074809f385c0008fdf00e20774152866b0cee19d484f9093213208741018eb52a8e403c02780731d09080e07889e883bb01c43248fdf1c2e007c0038001207e08640ee90990406427cba7915b0f7a0a6c0a3c0f5028e3a12101cfdf1c2e01c481f81dd2132165c10c864900a6007c00380010cd2424c07d91e31d6a10fc10141dd8432007c00380010cce19cc84f81dd2125013e10e80010a7239b426c8fab046e44dc0274071969a01c2039c00128be09ac12f8fab008a1e2c84540719fbe385c00f8007000240fc10c8073213e1664ba781dd0f62424c401829d2132194c05580710ace161cbf09572853b40fc10c8053003e001c000857d081e01c600083e500e20002039cfdf0946385c81f821900a6007c003800100e642642cb843f0882424c07d865d072a0a74aaa802888830864029801f000e0004207c20301ea0f9474242038f52080a039d03f0432014c00f80070002103c8bf9093071203ec22089250053000424580731d0a00a4a2f8faa8947385c81f8219003e001c0008eb501de128c84c857d08d6427cba781dd22b6424c3de829307ca01c68d480711bbd128e81f8e1701de086400f80070002268c3d7915b0ece1ef41498625046e385c7428ddf2f6e44dcbf0446b8002178c8bf859b0f2d077607d81dc888340fc000843f846e4dd4219d19328be3a0a207c5e3081e4e920eec65503b9101e49a8354877b1b5cba0411b8eae046a1ddc2592f150ee62f191ac85c70b8c48742958bc6166c220917e837f119c38781bf0e99078668e800715f5065687e8194837f149c3a38134835b079c1969102823742347098393210d03ae0b297ee80ef003415b407184b217948ba4035835a37fc73580f720710006000803500e20ee403b82e92b7101de0008071006a451481f909d213e193c0df8b9f000200d40389145207e01dc75a919d22be42642a482251c2e00f40fc4077a13a000401a8071228a40fc84f801f000e01dc12b8e8501d6046a03bd145207e007c0038903226e3ad4845807701d715cc327824901d6600c8b18298837f42748a2903f213e193c00f80070cfa1a048ce81bf03c23ad470b80ef05290ee637f9145207e007c003909d213e193c626909d228a40fc84f864f003e001c33e919d037e3ad45f782571d0a03ac14ac2990f7e206c2a041e187760ef2038cfab213a01c481f8247006a00040f08b9104fa0a5481f86ff213e193c5cf4295a13a40fc2ba82470dfe427c327801f000e0a520f0c1e11f5640fc6d28da1043e10fa0f0cfab213a40fc12386ff003e001c5f7827d213a40fc1238575003e001c84f864f03c22f3414ac67d0d0246741f185431d6a422c70b80ef0b950786203903e80e3)))) (q (q (ReplayFast.packedGroup 6 0x71c0af85f9064e070406a801107fe5f1cbf9896519d2335446d842510ea5dec8e3460d838e057c2fc83270382035400883ff2f8e0ba46168c871276320c46d842510ea052c9ad40b5838e057c19381c101a20a8422b84fd0e9e18dc008949b032606444d288e910e202d430643ff838e057c1ff85f88c43279401645fd91b621d22fcc2e9038e17f42fc86210972214441088230b7e1f8c97388750c4a3054a048c8a8c4b145c261869308fe48fc0a686290fc117e62fe82e90c4a17e425c8c09188118962fe862185de30fa2fec5d305d2071c7a983430602221c83445d38a0e0ba40c685d310a220848ed819b0286208c3f184b90b82523c43a94830986289437145d385d20bbc2e98c7a8bf3322c6808cf28ba75284617435d8382318c85940ab94a2528451040a59d9a0afc789407f85d20bbc03f852b0c420bbc2fc82e9185a18941ae80ab0ba65f542eb8349038e057c45a94c103821f2c27584fb01a2029441645d3838e0ba417785f9185a1894055815f045a2fb431a88b52982174c27584f70bf918d61a191252325174e0e388b50f96174c416462597ca52845de45f98bf202ac1a48301053e0d740e3815f116a53040e084eb09f6034405280bf290902960f187ad016a02922fcc2ef05d201fc29585f90c430d3402745f981560bbc17485f90692071c45a94c10f9613ac27b85d30bfa20b45d245fd82be14a42eb8a03099a17f22fcc349038e057c11680ab05de0ba429488b5298207043e584eb09ee031406a86430ba617e40be85fd105a40d45c8959f208e405c11c8fb08bfb175c404946d0d321b6ca8483a9026517e60e3815f140606142eb84c310ea4d7c4168b9a8ba713f427596348ac7192c82a40ab85de02ac310817b0306174c4a287ad090221d452385628ba70ba40af82ef0a5218840c19689015618940c182e9038e057c0fe85d306860d1c7e945d382be071c17488b52982070485984eb0bf217f42e98c632c9221d2310c2e90a560bbc05581c702be013c31086350c4907f629495b503fa59da31ac15f02fa071c1a1834d116a13ac27b94c10c52070429487cb105a175c404946d0d321b6c9378e588c53616c3d680472a2518964f689eb13ea5f5c4fb4621830a130c43a8a470d6e158e0a58f0681570bbc17480ab00ff0d2403f835d038e057c29488b50382306c27b80d50ab2158c36d91828157071c29582e9000e188414f82f52faa175c14f823702be071c9128343298207043e580d101aa190c312817d015640d441682ff03e25c6a055d0a70fba38849f790ab0ca602aa312c1c702be070406a864301a2530415b88b509fa13ec3e597d50bae0a7c1ae9225030a4f3c44292f9098616b435b86910c4a078c137971b03e2575a312c5d7105a40d47ac46218612013a2fec89d111e528444545d38962174a2fcc75d14a51756366933c8ba75f64a138a308937126c36891a28ba3118c6f745cb8972214434991d48b83052c7b145bb8c6a18c424745b9865205ac36b9181038201348ac45998c220a8c22980bf05563eba2cbc5cd2dd5165625c8c0887ab111c2ca84a902ca0f522cac0d5244a18822bdc5191e9e127c7f34579864e072cbcb4543851e00b2135c64904d5086610b86c6815708640554195812206520d5c23b03550d7e1af85428a83241c2a045398a72485a2bbc56910f115c6265869e856321d4158456b8e16232a2aec5c121b5150e41389228a83209c4dd4539920e352a29ac46917b114867e48f708a3b33c4645961f1785146e87d852c8a1f0f3c21d94c51fce064c0c88fcf00490bf65808aed05fa2aba14dc7090535128e18c84a28a1b08dc26c884109ff42d48778c0289b339bc7bf8e5c860f08dc183431390d23e1443941dd86260772125ce6904963e1a25dc4eb257912ce044878289471f9428d912324321354269960089275f2cb7c448b9dda4134237906088d70a0c5cc44418962566a21fc505163910ce044877e881f0a149ee440b8a1a1c4cb8844078c6e1a02102c2051ec9100e9d88c2e872b482464e43178d864e12188c00718490a6e3bc8784845f3a5475782bf1d3d04262a4947a8197063c8fc40c9845e36fa044c5112ff2625400c80c9000e62542649531188e0a6c06480890d9604240c480cb019243dcc4a8534811303240038089312a313a168c00714150a6e1fc80c882130a6c064d89515261444bfc89c3099254c454b80c9062e022426485110a6e1074084829105a21b2c3fe87e51362100a168d1f71581042618b80c9011213246c1989521ee078456c8abf0d96063c065c3251a990326c4a8a930a225fe44e18317099254c46c19895152e00148c78aa281131444c4a97f900320424201870901120b440c480070dba144426495311b064bb4c4a90f70a46032465d9491294e323c62c81630dae5aac23191150b4a19045ec83870f36179a064d0f70a2262542648537083a001c0c4870901920c446a680cb0dae3092188c0c90312001c65c87d5294e323467b81630dae59441bb911485a3022414dc0070a224bb4c4a8b2682130fe404440dd831e2ad2065c379097614840ad86c309264652044c089312a2a4a044c6dd0a221324a988d8325da6254bfc90f708061c54044832521be032c52b83030c3648e434980dd021216c4861829b090a417214dc24f04c2099c8108fc105a2) (ReplayFast.packedGroup 6 0x20848ed88230ff61f8c011813b085a523c91d81430c2e11fc34992731731008e00e8851104216fc9738022803b005c05a80650a0e001c18884c300d60b440a5898119fa325400e842d0a120ad41929875103e20845f787d923b648ec3098143028a49347979729251e0c3417b80f8829714a40af8065016a005c188806b05a2130c0a592ab0d9658242e386330c6e238c09b85350879052e283814b096e142441091db2476050c9348007249a1a4cb2b8c97294234920a5c00702963232035c311098602d40c680650a0e001c03582ed19fa10b4284987510422fbc8ed8613033a48ec28a80a102864a4423e8d0706c24c040378bce828b001c67e83fb096e1bf4512843e81af001c0328017141501ae00b8065000e0bb451d401d8a0e001c51d8cfd1a461abc64a4017816a019400380d7028a005c501806b0286020c0e294c92692110c47c85af0d262fbc370944f003901ae501814d010630040af81c52a0e130c912806a802f071405a83d5028a130c23180d700ca057c2948507000e054c00b855912da25c41c3950d095a208c35f87e311d623e20a9c0b5038a0f54008814501ae1b7403288db02a60ca41784153828a071405a83d50022236c186845302be489426180d7097206340328507000e0cb416b8947028605ec33180d1025602840cf878723b6486441093710a5e33fc20f8d0a828b07140af80b5083608b40328303000e2fbc01180d7031a051477180a10c1e4cd4a958960828b1b74b1b8ca881af057c0e29225016a019400380d7180213345018083028a541c0a6815312fe01ae46d806b05be07f20a9c0830c45051603280b501ae11540418a0308b230041c481c501ce192417685cd1e2e0f0c02487ad18360cb47cf83051c2e426442e814481af01940038c4f038a02d403280d707aa00440af9507098614a4176815301b2306c1cd80650659052ea508cfe81b3001c00b8559127e0e1ca5085ed0d96261a06bc0b500ca001c22080d701b2344464a97d929420fec691975f08360c0a06cc0b5099e07141ea801100ca057c29484530836008c181814b1df63c5c06c86cb255617e465540d99e2e0714202832d09d613ec0c88c1b2a125fd206bc065000e0bb462740b5816a019400240b58a0e02d425c800700ca1b7406c819b0b82316406b852f07ff20848ed93192381035e21891c1104e053406b435b884a25c4026419b816a03640af81c507fe00440418a03244a133425c86dd00ca14a42838007033614bc41085bf25ce31642319507029a45f4314419b9406050c0af81c507fe1b740328007084a25c45e3804d28ce316209dc00700ca311206cc065016a1b742eb80070c1a11ac28384b901b252fc297882306b6316426185172752019405a86dd0bae001c306846b0a0e12e406c94bf0a5e208c3f1882123b606345e296bb0276066a235c30521310d6e00380650a0e12e4a5f91010a5d036605a80d90dba019417840d980ca02d406c86dd000e175c306835b0286143c62c846b0986118c0e2975d0c4a598c2dc95e48c4b190c13590c488d70c0c235450f80ca141c00391010a5a519c5e2435b800e019430681c509721b740af85290a0e189462c8463098611fc28b8f2f0d2611f4370835b10c24904297852d1a0a25b450984fd0a1d189600380650c1a1b742eb814b1e05036636e8007060a189206bc891084a035c51a80d921f1035e20e8431084a21ac51a802501ae43e2314c91d00d511ae0038bef055211ac81d46258bae4264306d6d30fcd02d60328007189e02d4032860d0c4a5df418846258a0e001ca5f85331042476c188931924d10c460c683110296008a306c0650a560c1486a80008ad71b9451f43118a0e066c8fe8022816b019400380b5189d01ae012918700d502d618880b500ca001c4c28303123a001c03284cf0d9663140af93bf12d65ed4b0480e70a5218945018083247e18342b582372f5e3f6470685d524de014c302864120f6152c17f8f9d042a00aa312c06502be14a400385f9095a5ebc306c2b5184917e60af81c5244a16948ac81bb03224a8447495091de61e7409545798a5a10ac2da8866816b019400380b5130e25fca50893e816b01940038c4f02be071491280650a52001c26782ed06ba101427584f703220adc95088e90c5202d4a5082b517a638347ce821522fa3f6205ac2ed016910160e2840487ff0354927435d800e1e644a0431180ca2ffa05ac31100cb17e4032845709fa0c9c3a786370022526435f81c729360ba40af81c1276a0ffc0c9819109d65fcc1ae80b53092037c438805b030a18a4779974906da15e4bac8bc08af314acbe8804f083a0d3434240b588ae13f4193874f0c6e526435f97f30af20c24bea80b512aa5f444b4435daf8e30fa032c3ff0bf25fcc17485070c1a0d74312887500ca223c4af893b12d210c4a2c4065838e057c22b84eb2c925f1cbf98fe909860c9c0e08193032213dc294852b18c600948598065095a1afc36a86990c6a5f44a2b8ceb0b662f0231ac41d078e3322312c14b062e4d6c616843114310d7630683ff038e057c2fc832708ae06440c384eb2f8e5fcc2838cef12ca259c5168ce9194620848ed89af033621d40a184c32c920d740c2460d87fe071c0af85f9064e0704bf980d50022183431286c3062e21d446d895f12d2256421297d08c4b)) (q (ReplayFast.packedGroup 6 0x3054619435999ce322c25c83951829071e1748359038e0bd21acc387080e1b041ac800f2f12101461643598e060d642d9800f09724cc4602831d13ad101e2038409168a2e0c5c486c308091026a4885431859101e5248a4d28ba129a1c3c40708121b041c38b4f080a2d421c3c40b0b660e1c670440b88161b0437384b9001d102e42b886126fe49047fb440999da339c283851c880f28a45188a1928a22762202c4b90b664cdcb2542fd873201d418082e9293a10140c08179038e0bf428b8fcd08fa0ae43d697e285fb101c43a82fd14ca2ab49cb8af885fb101c17e949f23ad101e5618ac1157a2a94a288a5a880b01d41748399060222fa1ccd2c500eb01d41cc83532de9100e60b86f726090ffe0f181e70c2609d21ccc39900e90f5618e87d709124a4a1ccc08903aa0bd2188c35d151d01d61ab807485d7527ca45422dad8e1a6cbeb886f2d7a30b203ac07505d608b481e800e85d701d454d822d85d6031c5488aa1291e2a7a03ac075045a0d0c54d83111ffa003a188c34315362794007832525fa5a746378c3b185631b434d82b5120a086c7ec422dacba0d540bf804e80eb031c03a8343151e08b47fe835d182108b60638a8f1522067e66f8aa080eb0bbc1a4819f018e2a3c1ae807517b6071c3e5419f818e0c441aa8325030205fc0bc81c72d3a1d3c3a681550c3e18dc35f86d10f5a59341168481033d0d76548831d15450c461cc831106ba2792188c0c7062227921cdca6515ee2ab455e94b915e90e661cc835d00590e660638311005909c627d84eb07e209c41f7425f9012158210fc25f043e373c1128f1486bb283c1478c6a86230e6454e415586ba0c44bf3815487330a3c4e14397897250241cad81710c10e1ea288c2c8417082cae796770a921b34726435fa096388407a8e8886bb0c446f482131bed0c4670297e71f290bde1f092588577082c1048555002a0aea03aca5715462a8454f8a8f097201d2168cbdd004629fa116c9d114d21024573421f84be088410f8dd883fb38bc2c18810833f475c43a419b884a10c44e54153985a52845c440c782a6310406b8515033e0c9417781530336031c0fe931f187e214434d92c11a02207c4108ef91f72320c0a1849b27a107f60a980c701ae0ba426181fd10a21a6c680882110463be461687e30ff6050c21891c110c632020fec2ef02a630fa0cfc1531882054c177819b018e035c28a81fd033e06242838cf110a24b04205881f10423ee460791db19b2184c441819c83fb054c177819f19e233b4428869b10461f8cb5d8bc2833f0bbc0a992c3187d054e0cd815305de174c192931f18f25244618415382a6066c99780d710b2130c0a584b9096e0e5481e8d3a82a7066c06b84c1265e21640a58153091212dc3ca93f5061a3ff462b419b80462c940118b3301ae130c0118859029612e425b82ef16d5054e8ed920323de1a8c94241458b6e2eda063c1451882031c0a981450336282425c978710461f8c410920323b6062406b84c30dba145428381d108a60a94174869b2e7e4b0c9ea819d0e32322c0a180a10be611f47f98fda8337031c25c81532f0e208c3f1814503365cfc1748a18833712e4bc388230ff61f8c41091db01ae130c36e969105d25cfc9ea8c2d1902050c215886282a7051406b80c70972008c28389d916aa23540268b4902a62d4422982a50d360ba459b85950d862d5cbe894b7083e17cc2038b4a82a7008c06b88d5009a2d2426185070a5a16c4215882110461f8c3fd86df02861a6c77c414581ae031c36e84c309721454283818d028a4cc4bc3814b103e208489191db2762066c0e8815308a60a941748cb7247606740a18f53014211f41848fdb0c263fca0cdc2e91445054e25c9787103e448c9d888230ff61f8c41091db01ae130c0a586dd0a0e5a441748c2d193e16c4215923b02861b7a0a2c0231666035c26180c70972052a063c0d7004605140a982ef018e28b44b28b5308a60744174804d1eba321c666841f02b612dc66a9363018a5a0a063c14505de031c63c80d710b20c9498f8395096e5e1c40f91230805054e1778c3f01ae008c0a98a4f136a2e2c6ab804d05d234e465984b70856056c18d88de82a7035c261815310b2052c25b82e90729054e37e80d70a2a008c2838b8511c2278c0e8804d16d612dc296842b103e2084411880524061fec94296310e3a1a4c58f85f31e1602fc14f83612e2a2dcc26d8399072e01b432586bd0251051606b82ef098605145288d5d137233c40268d3b096e052eb2b889b092505161778c3f05de008c99894a105d22d0209dc367269215c422686a712c5031e17780c681f3005429d40d9a942275a06bc87505de035cbb68c3e81af170443a40c780462cc205ac5d107064c9a035c15f038a1e42011c00700ca005c61a401d8546165a00bc507002e007418883ff10a1007600b8065000e0c4400e897f127e52844c3896b10b2260a00ec311002e02d42a080230622005c05a806502be14a400e8463099a175403596090bb901ae1ae844b0a2a0d9c9a4835f0d4e031a011c311002e02d42a08311002e0194176801d90b20fea00bc017016a0634032815f0a52141c003801d112225b42e0842d0a1225ccc3a882110462fbc8ed87fb0a2a184c0ce80a1252203644b8897f25ca23e200ec00700ca035c283801d10a2) (q (ReplayFast.packedGroup 6 0x1c9c33e83551f2a41947e8905d20c6085c32587aa86ab058c23184c30db2080425685a503aa0ba4a3687270cfa46f428b814505a21eacbee90c30c9e431219fc5590aae0714912866285a320b40bf8f828403145c0a281d50b260b3438a833f0e4e0b441aa859b1b66365c6c58d8d1b6a15d432785db048e084c2fb854f04010d566d98d971b1636346d78569048e281c6b0817f1b0d0b462d385a10cfa365c1688d8a867f11fc193c1791b0d009e0138b9883ab058c261846305d207548de82df2b1a36720eacda505da0ba41938e510db2209c0b184c30a2e118cb68946d095a0ddc2d2838503aa1a4c19f8355183e1e245c8882d00da05ec042847d096a0d845468a8915165c3c88c84de86ab0cfc19382ed08c6130c0b196d128da1b6425685a51ca2145c884867d08c22e4c5c88fc120ba084c7f6433f904e0c9c23184c302c651b436c84ad070a07542ac85570a2e1c8419f83eb012a4aec23e433f904e0c9c17482ed08c6130c0b1946d0db212b41c281d50e42394428b84630c1e6134a3e9851245a1e245468de515150756728851708fe3c2c0a6817b105a2e440ea83eb108248b20eac5590aae307c92d81d4864f186c2a995fb062f145c0a2430180461e0a17ec2fd20a24164326905a85fb0bf432b865120bd0bf62b1905285eb3ef432a865b21810bae329865d21710b466da8daf04425682164c71b1c490a86168838714e62a0c8688a74853f13bc28b8732845b3c6cbff82391e69077e6ed82251ec1073e45181cf186d075e121900083ab307c8da8460839f024c9c44121a13a04847d541498292143209dc0bf0a2a04ea0e3c5151e15067ebdd92770571054e27a84ef28da242a0a2c4c30f5a53dc94c8f0a819327140118a1e818f3aac055c0c901de03d4719407f83be08d203bc657207500b60a68140802f31c418e8c2a8023005c00881d701120a7c17a4011802201dc007802c8023005c03b802d00223e34073807f05de02ac18080c7177e0e6420f40c785d2141c25c80c7028a2c64a508b06828b524420340c7880a2f0ca118b08815700b400b807700223e34073807f06020ba4bea81d10bae02ac0638145196a4cc45a04145879a52845c640c799e22d4c6669593190d02ae055836f185a52440a940ab89720514055973b19da58845a840ab9916102c59b4077a58a0042016c2e9151e00b400b801106020a7c8b8835d15222a8c45c8a56805b00b454d406580ee2fda016c01700223e34bf993411522025c18682ef2faa2a3c54f84b91bba295c990815b26ba215a008c02d0022031c0074011805a031c00b801117be019419397c7177640f416888fd11f62eb43e685fc80cb0b24166841a802340f401680c700ca005c65780ab00222e02055c0c719ca32bc17797d51aa234cc8a3948c80cb40f401680c7002e0194be397d5033e004600b83270396057c0e080d500225f1c05582b518da24a4c4685fc8157072c0af81c101aa00444ad8ce311b60c5c43a4065805a031c00b829f00ca02acbea819f990a32b464d869b119901961928ffd277a0d0cadc8064815700b40638017053e30ec636819f0a4e1b0ca1a887508c6130c055419f86362cb2055d6772f8a0d0c032402d85de00b2032d03f009e3f7c109821b1f565f0c84c402d9522005c17497d500ca00b45568aaf05d62ac2016c2e9062200b454f80ab15ee0f5457c40ab89725f5c581976315b90196174802d002e0744548806502be115c19392250382064406a80111536067c55788af15624a84221822c80cb0ba401680172faa2a441cd8065155e2ac4554869b0a0a5cda032ca9105d20e6c0168a9f002e5f5436197d715ba29acaf088ea802f019405583f9002e071c81e8b94838f0194a4e80ab00ca0fe41778065039e02ac0e3818d0112005c0ea960f17720d5443a830d0f9a2f9c20190f2838f02ac032852b002e2f040078017015601940e78b0903122054b0793e510e902ae00b8a6e80cb005c032841b00ea0c0486a804e80eb031c03a406581560c041ca833f038e0c0415083ff002e0c0406b85172d2e18443978bfb00ca1a4c166835905fa0e621accbbf072e0d621cac1c70156005c53d83010c221cbc3498a7305de29fc25c86c30dc6215c3e89219291a4ccc52a97f315050cfe19f800e838f005c05581c706020e54204841a883f0bbc1748bae88370ba45d64409880a008c1748407960e4cc44329653176510161748ba6872b005c05581c7072a205420282ef17b91016180802305de0e661e68b14872b02ac00b8395258a003a1cacb9700460bf6bc49491258a2c620e3c9c105d229cc53d8a7d14e20bbc53f84b91a622954bf98a83063a3a5c38198a30d261a7453b934910e902ae00b8075018e2e7203ac2e9005b0bbc53f8a73150229ecbeb8a70802f0bbc00b827f00ea0c04016401780ea527417482fd00ea0e640e3830101560ffc1ca86110e5e5eec202800f20de4cc400b94bc880b48d465a4395860202ac308872f19e2259c67180d70a2e1ac4a54890b229e10740328b5301ae0ba4643815b0642237c2a0893c81570ba41ca80ab005a0a3c61694a11ab10e566788c8719d228b467184310046141cbb98b52870f008c00741c780ea0c041cc82fd293a071c17483010c221cbc3498387072e003a1c3c00f0602184439786930a0e12e429888230fc6) (ReplayFast.packedGroup 6 0x24721a1c67704050cfe44f888c864f079c0f1967328fa018213ac27508c20182167c33f064e004403081e303ca07a41a188ed03da0d3c167434386860c9a19fc2e912290c9e193801100c2079c0f1834723250c9e48c81e703d223da18fc54929e50c6627494ca861f03f40f3882e8607542c0f9804305350826104921b0da6018c23083e502610bee0088d7e85d744c4b3c868f0e690b36c1381871f210b2e5578ac126662c02164c3511c4d0a7e19289fa8537222413cc27900c109ee7c48f9305863b5a103c3e53161080e13d896100c108065928c43063230d20f0c3152ee902d625c830f24fe0ad43f287eb0fb2490405a853083ab1c24c5041a989464bd20a0d7e51e350186542800717de0bbc5428061150a2c6c003941d17dd038e18f820326e102d626a84d305f501860118bf2805b09fc17582f480071b5c0b1934100c20bb48c08329005a02d400188c5116e22ccb5188a0816b001c48e40619c86009438493410a2e118c26195e50dae149c8dc926b0282179c31c80610a6a1f1a030c7090a2e1b5c9358e4308c600949a081410a4e179c0c386390e9a0c348dc80611526295c05a804d080102d68e881a880c31c2428b86d724d6390c23184c32bca00949a080b50282178c39686930a4e18e43a6830d23720bb407181d502c61a6444081e1000e312c28b8145000e130c0d3814308fa01841d192fb0d660d6c1648b9883c3001c5af8b5b16c62c2c283842509725da2071c7090a2e02243998fcd01c6500493541d59c86009405a93410009050626180e311a2159205ac709268249c414d8f270c5e1822001d3411c8602d400188b70e822b3205ac7092682009472186d702c602d4938829b028221dc3a688bd05ae5d9a05ac7092682145c37688c101121ccc7e690dc800722ac0ea82ed2682209c23184c32bca390c00182d706522a74bb3829a80071c24b948afb14fa2afc25c800314ce063cb7293df0d264d246ee400391b6000cb6c87eb016a490457284272f5507569a08e430dae058c18691812e5200120a0d52129b1027e28b86b106da0dc42c8402d91f2001c452402585d2009428b847b005a009439384630986058c6d296d0805b118c2618163004a5b4427781d50b26145c38a873309c636cc1c482cd060608dc133824f04c235a46c88d8b0bbe15d47bb8dab08f235dc16c82d71b1a36a450395691ac2085c1db8dae804b07542aa814105d2009401682bd01f2406c0ec930d055d00b60b184630986050401289270aaa0af416b8696804b0ba40a081d50986118c0b189270db215642ab882703c2202c173852909da13c410380e1005a0a9c012820104ce093c04f42018282075417481630db2078415382af0c22118c2618927053e202a0f0c2e90282075415382e9028207540b186d90ab2155c2a9854903c2099c134824f055e080419884c308c6058c28b814505d20b7c294946d0db212b42d28141104e0e1404281d5055e192433d82cb0a52130c28b846302f206cc23f847d0e465c22165cf1b1e6a3da4bac8f651ca61784aa24201aa4246620f0c2e90282075436c85590aae209c0b184c30a2e118c15796972b4612b41c281e1264e0cc20f0c16308c6130c36c81d505d2050415795a3095a0e143088517028a15642ab802d0e661cbcc0981db05f25f8a0a0c2e9098607540f092690402145c0a086d902c60c9c30782ca864f1cccc5d836f0555080608e811925f507860a0851702c615642ab88270986118c0a6832704020782193c6d92bca1694935420184020754165c61b055108060a0814d0c1e155c2ac8f27104e058c261851708c60786399862d09de01ac8de833121e1050617482ed03aa050491085d68283058c0ea86d90986118c0a085a5095a0c9c23f872706b9050636c81630986118c10081e1095a16b41cc84f105b205020f0c20108fe1c9c41384c30a2e0d5436c926b05da05140b185590aae07542318927070a16ac1b7867b07360094181826702ee050419f8123021a06ec16b81e105963f1486282171fe10b2e13582cb022642a2165c64b0c9a42da0f0c1e1059603942ec433f8cf616ac1c28163067e379c16488c305ae19341659632873702dc1e98e5a8403145c2ac855708c6209c0a68399094a0e1401282010e461c9c23c84e0840305340b181d50db2209c261820087330d5436c8517028a058c2ac855703aa209c2618463317612b42d68207004a0e6439682690c1e0aa21ccc4f109da1c9c1cb81250ede043433d98ab013d0e5e6c58daf044635821aac6d906aa1c9c0b185590aae075441384c308c60d742568385072e053423c802524b63fea1cbc16308c6130c36c81d50ab2155c93583550e4e0d742568385104e0dbc33d87ab10da071408e8e5b02ee0f4c012814105ae55ac85390a321550e56585800714a90dbe092812725f10d762768d87024e047472d435582c6075436c8827098611fc0a68327040315642ab851708c612b41c2802524b60804134830284030f4c3968e5b09fa045404f824f06050756261846302c6249c36c85590aae209c28b81d505d2051410096d128da46f425685a5070a0d5423f8f0b02f205340bd8025105a0d7492d902d02520f8404c827706050d76bc188970f560d66bde9065218a197485e435582c6118c26186d9040212b42d291bd28da145c0a282e903aa))))) (q (q (q (ReplayFast.packedGroup 6 0x35c1748c2d002215c42c88d5b00ea29342e791db10424704a788d368b230624283801126fe46943c394d700ea292a2b8c00504ba0ba4616832101ae145c93485712c4212bca97836708f915c6002825d01ae49a41748c2d1ab2172c23f4321800a09741748c2d028615c40d3831b064233b22b8c00504ba0ba46168023046f2e24a508b50839f08dc0e741f5846e07d22b6c23722f50ffe11b83fe80c35c1c030413b82760182138c27100c11596a42806088d711ac03042f785ee018200ec01d00c10046008806088af115c0304563846e34fa0cac2370329016602c80608ac308dca92443d887a01822acc23722e9155e66280608a9f2e8c0304543a472018229dd4b500c114d611b91e68a6308dc884452f846e439a290c2372855147611b95d4820708dc081450faeba0182284c9bd00c113fe11b924889e318ec03044e19236018226fc2372295136e11b88c8899308dc92b44c1846e2c82253c2372f1512969438060894708dc3a9449b846e44ca249d69700c1123e11b8908891708dc4204489846e4ff2241c2372b99120611b95d288f7568c0304407846e3db2200c23726e90f3611b93d8873f08dca8541a5834a01821cdc60700c109be137806084cb0994030426984d20182130c26100c109b6136806084af095c030425b84b60182131c26300c1099e133806081830304030425984b2018212ac25500c10936126806084a30944030424f849e018205cc0b900c107ce11b81f2854f08dc15342a9846e0aa2151c2a300c10e66309806084fb09f4030427784ee01821a4c61900c107c60f8806084e709cc0304309846e187217dc237061102ee05d8060857b41b403042a58c36018205fc0bf00c109760078a9c839f04649784041957a0ad45564017869e0d34020807505d20d3400b834f0022018415281cf1af635e4787825d114642fc1cf425d869e35e46bd801100c2065412e88951d8a3c6439387232cea30da152c01100c2439415b90fd073d073e1a6834f054a3cdc16082bf1e823b2439381ce854b0044030834d002e0d3c12297e5069e004403081cf0e4a1cac12e839f1aca358cc26425d869e073c392801100c2065445682331afa46320e7c011039e0182114c9c5056a271a0fad1372a165494203404180220184a8595252baa3c9200bc34d002207d444a834f05f65494bf982cf00c2022417482290692530420f8041002e1c9cc0683eb04b9005e00b8e4684530b3c1a78011001208a41a48ff484bb100443a41f5869a0044030825d226e542c0fa81f324ae54acaea8e670a9a003443a82bd0732122c1e6839b1d1a0b0c11d8e3c84bb0d3c152801100c2097445142a5869e0a92188c9f10046270200bc3110046005c61d404180824e249ec80912569038e0c780e282a717ac0a440fd81fa054a09dc0fd027511be07e894680d703f4035446b81fa604a230c0fd0b75115e07e8598835b03f40d6445581fa15b2221c0fd133d110607e8662887f03f4474413781fa04da21ec0fd11e1107e07e925a883703f4247441381fa4992205c0fd10e1041607e8104880b03f49ab440381fa4baa181c0fd30410a0e07e89a482cf03f40b3424b81fa4e42120c0fd29bd08b607e9102844b03f4485420981fa4a820fec0fd23c1074e07e9296838f03f488241a581fa18120a4c0fd0ac901ee95c95010482092a03ac07b14de01d40e382e9029201ec06b80230a0e074c0d284b903fa2c4c616942317c907f603d814900ea071c06b802303a6069417496690972008c4288621103e2084411921923b61f8c37186e70d26194c23f814327aa4ba49bb8b18834b141c01182ef083e2f8458a8be9034a188432a977280eb071c295807b00e9071ea9a81c683a74d045ca896b160a2e84a488b9683a30c3411641c7973a01ee17781c700f6052417480011c2e36846d284c903a659dc2eb85bd1fbd071e03d81d100220184b0d97b080f70d3403d40f38232495203dc01100c203cc18181ed0292071c301872b0e4a542c0e882e905de08247ca8d891f82362c10d82251ebe3df46f4807b09b1071e0088061080613fc0e8814905d20bbc0798403080a00441048061226e54ac79f961b03ea071c2a493c503fa52041418e051fa2087482e4405802214642029137080f076cb1a44058022228c030440381e60744008806122c235fc61b430381e600441844209859e2c842eb8083009a555cadf815481e703cc00895d503a20044bd8806081e70044030830305d20744104407b81fa0b3c03d80f308d2496a181c01100c20c0c0a482ef28fa09d420191b10bae0df41f583e52bdd100e008830300c214844ae8f20853303f414c4209ab520822200c40508050a9600884008293101c1528011029257541814149854a00440a48060881300448068060880f00447c68308880b0044030822709b2603443a889904723f1c7db846f1dbd100e8148ee708de40721a8c35100220d740304401873e0182191c9fd06450ffe07e8d3f0c3a157c2f1899e87330ffc71e839908de38da1ffc23d0486104a1eacdbf049238121e6d02f1cee08ec801439b9c723b92164c01100c20b2441943999ff2398a1b8c6cb0d9e0cb21b7c61100c10db6bd0848286bb3cd478d823f1ca50b9e0b182e686b73c6c7a482c11ed50d564d9964a859f0b3c00388aa868f423c03042cf859e) (ReplayFast.packedGroup 6 0x44182832b2686051c0bf817b128a0bb4bdd80a51e8d05360f0814d000e2ed4c488bc8866b014c01543298246045c13b43218642195432d90c8864342ec32790bc862b00447c1802684333ed410c90a6860f133c37a42fd82f605fc0b242f58f3e550210ccfe304323a2216dc01106090b560be917c858320b401342bb870e12820eec2012b1207740148b3484f709ec0c3c1871dd20b047774187857e40c20b4c18702d10ace180848484f33f0478182c5218d09beacb90cc84d30b6c34588a7129e06f2104c20904de09a40088279004e05fc0a0817f1f060b64ad44279841209bc134801104f2055415982d905750ace09d8d770e4e16148be86f109861ada13cc011004d087e7ca8ef1058a419a104c011004e05e40bd826f04d25ba20fac21f004d078652a802914e9072e29296f08373366c6c582c11b6d06ae2488ef08353051cb624193827605e41ad413b867e3e7409d907c830f061c7d982c31f31061e16282bf20e905a677a8edb05823bf20b2d21f1e35056e7dd8f01057e41e209dc2c51ded041e044813b0052041c218842513bd05360448b1100522f2a09dc13b1a0610a451b413b8862109451a4107827610a4083413b81122dc40148d02821f27f46bc8d73057e3602083c08913c200a451b40f39ef63b541618f6e805303cc01483bb066a0c140018107000e2a7cb7b8a98820f0bb401440f3800e2a8c0d4843280d703d471d402980d600a2039c715060901ae079806b035201ca079c06b02b6001c044851f15f103160a6818a80d7001c044806b018a2bd4a488abc818b03cc035c433062a056c19d87eb24821f943e8926109aa061c29980c5059e511c257831502b6121c16a82b300d60c940038089153a512421281070ba2072a083c325020e001c16785d10276272a062c31502b60cec3f287d1288e121c16a82b3096e12bc3f5924124c213542999223239e043c8919755018a001c1678aef15aa07843498403153a109487c8ae0821f001c044896b157a488c55d4107862a001c19a8433020e043c183896b24462a62087c4330352041c18a8007066a0c1ca239223096e2bc4bbe8ade820f10cc079d6d500e102ce0038ada80d704dc2014061997a001c55e405780c20e7c0308057032e101c154934e80c301841308265021e14ac02b87ad01e60002030c0bf00ea018428c8709020e0a9403587490a864a644a287ad001202cc28488d309e605940e2812882cb0ca429481b9095a1bc4178406b80c2015c08382a500ea1c2428c80bf0a521eb41fb84f309f64c8c36a874c80c301840f18305017e09e42f582350326002c00d806a80c3015c08780230c3e17cc0e2806102ca1eac5408a7314ee141437e851a82cb2a745498aa10a0a0a342bc8a94821f3d343c14107879e10eca6280750a321c242bd8193064101d61c3805701ae01d430f917908e102be2c4856c80eb2a8c083805700ea02bc0f1816502be043a0b2cf4d060a06440c982090001043e06b81f50a0a0bd4407881f0a5a07149b481bb244a031406a8643035605940b48ad5217a043c2204165889a01340b290bc85eb1be490c873f061a070c06280d508e62a5a0facf4d153506ae9af8ad31406050ca6841079e9a02bc03a8591154102be7a6805701ae0bd428c8715020e0bf4152850f03ea09843d680bf0a520fdc27984fb06f202bc80090250cb2193c81092f3204d02be00380e7015e1dac3d9808b035656b4857437989f613cc7398e8f0cb2193c74592f31d2106ae07380af00621dcc3b0831320c606ac88f43138ae6462a17ec075032e015c29a803d000107d615280bf0a761eb40ed4107820e01d43c141078a3207d403a802315a2015c06b8519054a02fc2878ac7156a10943d6850907ee2b141e58379020e4e8ca938ace85eb015c28e850f04aa035c321838708e90a661f983f10b120f441844283899e10fa0e5c16915c6108456b4169885610945694165884a2b82083c0d7020e2ad45658ad1158e140c43f4131880a06ea083c9110046343205ec38500b900b617e802d0cb20bd205bc55307a2092a02bc0570949017620985ec80af015c30785951c8a114c02b860f020e01742cb851921ea0fbc1e8852f29b225442a485830c8e12d202ec5190c1e114c72283f30632599c8b0873480af114c02e8e45016e02f47c0945f00ad02f602e81071c8a114cb908855038a04aa05bce4508a6078c0b48165073e0a6202ec10708a6078c05b81cb01d604bc098805d017902de7a68301016d02f622981070b2e06ec722859300ad02de550845303c6041c18382830b2e02f42688407154602dc202841f039a0c4c54d40b7816e064cb52441f825e06eca2f8e4500ad0c4e28283132ec217cc9a7405d80ba107a141c453020e0a0c2cbc043007a04b2141c59312a2160c33f40bd88a6165c2cc86810b2e16640f180bd050602dc317820f060e4d3a2ccc0bd0b25165e2cb848b0b29165e2298107025e072c183812d007a164c14d45959c8a5c822c8c00700463462083c107094b1eb425241078b2200342c984531c8a25441f98583020e1a122c9c58912a20e622c8c0cd01a2114c0f1818b083e012c252839f07e515c60118c4a864314a4a5681e30316107c02583f084bb39e471f82c31d2508de77890330586419a06bca9d000a097401182e9185a08dc190800504ba)) (q (ReplayFast.packedGroup 6 0x2244d080650486082413084e301b203fc0ac8169028d0566856907705863bfa07fc4cf028605e40b889211de64d1ca6e814701fe5f140ac8a74846f08b400b82370d6a0dc41834237845a268417680650486098400b8237065a08b4176806b002e133c04486cb277e1bd4129878e848745841cf84c90485094e1958a03056508b600b819703260bb415c868f0a8501ae00b82ed059e266c0cb832d00d5072e044800700460fbc68d806124623432035c08905da005c167899b039605a410480d9268e05e403541698a16001c01183ef1a360c7403040d989d62362035c2ed059e266c00b833d053a072c035816905721a3c970406b82be0b3c8b0806504c2094c992806b02fe00f48e180d9045901ae035832f08ae03d428e44579c3e0b0c704432f9d0e0b0c73a406b9b9601ac775425382f205ec12941cb859e266c00b833d053a0bb404481d9028e0cbc0e58f5713563d1c8b082610586094c0bd8ecc867b0b3c22b427b8d521ac40a4407784f6196c03b427ba11a196481c42219d02402c81d421b807a123a0c3cb1700522f42079c27b030e03cc10d84fa842756ac8af8128830f061c11082130a050ce641482348637086c01340cba7620c6c3ca91230fb6207c95780ca834f001c1488bd7067a135426987e50fd64864920964b090e1cf45618339156503fe003802914b629b452c80ff03c105660078387028e069c0ac41f3800e434c41587ed2e1a07cc53f451da0920b0c8154513800e29ec532828b038a273205ac007011209745558aeb016a2aea232c465159d140e7708fd705863faa27dcfbf1dba0b0c7cd44c7842e24c2222c11926750a4e00b82fa837f118ca10418d9896008c54940dd81ba063414940dd81ba29720a7d26b02a617bc0df40c5829e031214ec445000e0a7215dd87305751196044891108ca2b4215bcacf056e344204ac095098e09da274c007011215c2232d5df15951016018857322850fee0a683fa85cf001c27442b7800e0224203846516c5097657680071a2107ce53990d11505011e85a8047080a3a14c41825c808f092411d909d204a620c86581f3008e5e64173425d83e61324bcc825c8487090c15b44e9811231640c49431294e345a26ed0211c5243147f68e6d1f81131e04d911c88cf1ac4354802502911196a188d16888b03244e9418f8046001c5b18c95031e235a0abc089088629c453a8a7314f2140c0ab43218642418c832864d20ad075609484dd053a00a40ea44439796001c53d44418a760a940ed443fa1ee302c21b91a72791019e0348067311e59da204d0111bf60e4c809428d851a0a3c50543d988120f6217dc2fb05b509063448241004a1ae220fc1d30e9510262048fe1042a386a204c22308810f661ec8fac87ff087478443d99ee608746f1436383b2107c5e5430b9f823df410e8de881c72f3c5e98b0b01c62ed2121c25d0486432c173d07b05863c1215bd0051dce0b0c814429d819228fa139c2e705e1075606489e68397133cbed82b705725eec07c86c9261d063e0c78f6716c60c6c64a418f9ece33020b9cd090616063c28881d5011205cc22281d5011205cc13a827d01264ef4388823482e74aac26386cb04e614dc889829d02e6072a14ec29d03aa081c684855b127109ce0ea829d011212341b181d501121112103c08909d1075613981d5098e081a139c4c72a6107561ff84c70a2214dc20480890a4e075413983d9064a04d49de41d58a220a74044843f03aa1a9c49c443f898e0a7420486cb2a1e0b3c684808900b25dc41cd85550c82110a1ffc409053a0224231846707fe0164a3843ff86c60a7416784650b4e239c272911307fe05fc1604409898e0224103848b23510ffe68486cb098e0044a0a84092a1e0ffa204c29d011213ec204430b861610fa222c2cd094910fe22283251a12619414e843f277913a6289965a887f156c18f86ba859b17ac2f18274853b43dc4b78d09098e0c949de91e90ebe459a0c7c18f09d21cdc889418fa3124b6206cc05b0315032614e851f01121ce40c780d901920b3492e843e831f0a7428f851d031e4cc4c1389c481b303644df429d8a3e147450c89c7053a008c17789d928a228b228fc2e9003114760448739001e273228dc5eb0cf9123627a84e50b1a1232284c7ad0a11143e54e828d15251236399848c8a1314242b0850909e613941cf83f68a1313cc272850907ee08246d0450984da36820cac1952319066e284819b08522b8a284c19b139914163628eb286870d0c23944fbb1060042061c0e70185137e26f800b2f2512d633c867304f912be1118d88816f152c05b43a181ce0e82028c05115250f162e283c4894b2a1c13a42c98592080a04fc615013d0906167824082a7079c0a941d58a2e0752248c83304ed12160f4868b029106b600881ac88eb0b3c2ae41bf8da206fa238c47101ad11ce8d4827284fb307c13e4441842e37c2059c0b319f90ac652e8b6312ee0ac2028c00700a22a8a21fc56b139105be79c816f1c9110ce15283f2883f008c53a4407959e008c68b44059cd208f474744039ca63d941248f4282a7166c0a943ef9926008c55343cb894e04b21bcd801287e20fa1adc7090a850cfe2bf9110829b1c5416d40a585da133c3498011060a1ab4377832b2686051c05281fb029a58cc13097c483f707ec3ee40a585da) (q (ReplayFast.packedGroup 6 0x11c050809509b20d440508047012a136401882a680e700c402380a1012a01cc26c8f9700f501ce018804701420254008820904ee01cc33782ae80e700c4039805b019200fc1db8084819302540508209008e09dc0648679041202841f940c9812a0284104804704ee004401882ae80e702540508209008e09dc0088031055e192433c80732b4e038c0649027203e116c7e540e3812a3a9474f8ebb1d86022c2ba8378819302540508209008e09dc0088031055e19e432480c901da05fc7ae40c98116004406480e31f7642f4017919f14161ee4003959081c7177c0718fc50aea5c743e940e3a33e0ff4c56862a80e7082404a902521923b0485d919f07fa03b43dd80c9103218aa018c073041200c4023809506523d92039c073008e028404a84d900f60d3433a82a880e701cc02380a1012a038c26c823f02463c6a079c01705e1038e0398031008e028404a820904ee13847e190c3021a42ec2b78ec101c64324ac18fef042e616417a40e38462467a056c20904ed01ce018804701420254812820909b2048c1ae4031808e028404a85f3092201ec0868125054600c40398f871d4a407c2ba88b10fa61dcc3b09801204e560c7e58217204216041db916680e7177c0458047012a02842f9849100f6043416480ad0ed61dcc3d9876101c601cc4c940e39d3e467c41e8fc52b063df2056c047012a02842f9807b0652039c056802f1e3500c60238095014217cc248810d00f60ca407380e3006203cc94680ad01163a92079c095014217cc03d82c91e6a1dcc3b080730625038e0238095014217cc03d901d1f6e3ae42ef802f251a1dac3d9919f107a42c4ac18fe48153419c82784050d4202a2023c03d014260b402382db01c660b4050803d008e08240fc856702fe3d942ef808b0e2a51042fd40e3812a05fc79a4047891e0254023906303ae39ca04dc209012a1f3c77181eb014209da04ac09b012a005c121825504b6093c008808901c603cc0aa82f102c60b64172810f233a07540ec818102f204b46bb81fb02760ea419f410f8136090c127825501e6055400b801105e20b7c071809503ba58ca079c17f002e090c00882f10136095412780f305b23e0a079c17b02fe090c14940e3812a005c12182fb04aa08241278011059e057c07182f102fe05ec0c19023056603cc16b846f057606aa079c15f0a5207049a394c100b613dc06c830f01020cfa071c09b002e090c12a824f0022055417882d905be0b94071818102f207ec10c40e382be025481181c1233a0aca04dc095002e090c00882270136038c00381e08137090c0088089002e0a8404ac0170486004404a8d2705e1025604d80950a920afc2a6814f04860bec15c87090a4e005c12a824f0022062441682f102fe05ec36b92890bde253c0798729021e04d204dc0950a920bec15c87090c8a004c1de8210812b0ae432280132b02090c0088017012a0bc417d82b90c8a17bc38485270136449c6938188812b025412182fb057219142f787090a4e026c89390e90036053c12a824f04a603ca04ac24305f60ae432287090a4e005c12a8209049e1ca40df80948313005c1218011072a07840148189179e529c5e4414f84860bec3848543057217ac17d82cf0e5215fc0e9814e857f0ae42f582fb04860824167827b0e850ae617d87092d560ad600b824300220bc2159c2430412093c33e822d01ad0a4e12a8140851b10742128d411a0d08b611690c52186193c82e40a9806220c489e80a884df00bc1374253ac525fa43a642438526065a11bce0d057e3732116d7dd20c6192c32c9064843305ac294888083f736646c482bf1ae907d626e8e8a835305cc0074199854a1cba0c2c5550a9a089415e4159855209920a3c51b053504162f28308814b011c81f406b868a005c17882d7055209840c940658546066413b4017802e019417697ba80cb005c0a3894530b6029417682ef0d26133c04482fb00ca1ab40af818502b204141b184430f5601ac18880072f1a0d542368a78820b056400b814730b6133c4a282ef05da1bac052806502be061429482fb0d4a1ca42c698b522c20b3c0d48ffd277e04140d98509213506a604480d7053a05a414680c7036a412a0acc01705de0bb4052814705f60194c5a82cf011222a41c3832d02d212848254157842a0cd20a3c01705de0bb40a3815702b2192416781a9065a22a417d41a9802e1bbc17682ef099e022436e81a9134e3ff40b441a983f608620acc1a902f20294177808903b20abc0ac41cb8656269cb6140ff861637b407f82bf042e3c0a0d4c0a505de0abc0a08157028e082413b80170dde0bb4177817b10920b020abc147002e1bbc177826702ae06a40bd81f4835305040abc14704ce029400b82ed05de0b3c044817903b20bec35681571152056615981aa82af02240ec81cb094206aa0a3c2ef032d03fe6f682bf1dc2088c6e440a585f6005c17784cf059e0294c2d846f00c9029600b82ef05da029419686ad0dde1a4c04480ff028605ec032806b02d258ca07fc4cf05de0bb405282cf08de06a2052c0170d5a1bbc17682ef0d26133c1678089277e4d0caa8830d065611bc0a1985b02f601ac416827f09d212cc5488e0b056a0fbc555890d28d501ae04484430046055a032c017032e029200bc2fb00d608dc9a180d7045a1eb4a93801705da) (ReplayFast.packedGroup 6 0x36c19882f304023cac7898f551d32177c046822a8147000c05140cb80062de2064c00316f20e62062c003009d02ee001909e816b000c81f40b380061a347d540ad80060bda055c38905f102a62bf8484814b000c84e409b80062dea04ac0032105022e00190928113000c8c9407b800607dc753407580064a8a039c0031ba90196001934e80af000c397405380063d4a026c2ef054d011e001981e8063000c70b402b80060482014c0030f25009600180a4802f05f40bd844b078d000e0188025048600ac0a18003038a00a49e780170022011c196832500ae1d2a023c029004a000c6938074802f0984136815f038a005c104801105f606f4a6080d9225e07bc1398555042500a6012824300520a8c0234029802e00a4029802b0286000c12182090022009401881c502be280c03280730bae03cc17d84d1009a09a4b6182df01fe29d453f8a832c8229ca039c02b0286009400181c5035609a410f40658006090c008807a80a70094121827f008f02fc023402b802e00a400182430022009401882b51a4e00ac13f81c500a609b409480d500ca01ae2878a6e80cb09fc1048ed30d6a0bfc89c867c80a700940018243038a09fc01882cf008e02ec7fa82df02aa29ba015c025000614a412182090022039c0188095005640946c78dfd1dce400416a82611f96055c7c3402b804a000c15a80290486039c018802b04ce098415180531b9a280c71f8edf0bae022c4bd8f0280a7009400182fb048608240b582a3009a1ca413082670a52039c018817d00a638ac6d88e8f1f86022c4bd90c328da1a6412f405382fa00941218209000605ac17d82a3009a099c0e292251a4e00c402981c1037604ac17084f705be090c01282a301ae098413380030a52039c0188095300e12b4c4e81f50c9615a47618de71d223f14046826e80a7090c01282a301ae000c16780d101aa045406284710c86097c85e8657218901360e280d900d606f2015c025000600a429482430412004407380311de2418c6ca82d50bbe00ac13687ad30b639cc04580a8805738147e8805302aa00ac7ca40298486004404483010007005c0018a570486004400180291525000e121801101121e0c0018851104216fc973804d000e090c0088c49062e0bea001c243009a09841368007041200441678089056e2d8c68b83fb19824cc469180030e863254065841d051a17fc68e404d800e090c10480110112013415b8b631a2e0fec66093311a46000c3a1818f2f76050c0e5404d848608240128095009a0a8c0398490809b01942d78977004a0b3c62c804d0bad01ce12180bf004901961218011060a00c4039839704860044079800701ba019404d84630986000c8be81dd06620f6204dc007048600440128b5d0562026c2d982a316c1019600382430022037403980f30412009404a80e502f202ac03282e68157090c012800308fe003c349850709725e1c410882323b61f8c0ce96bb0142035c151804680e7090c00880f3000e00940448443052a2144bb6814d097205e44118bc9030e11fc3f180030d2650245e94039824e0812012c073069e065c039808903b202b41c38017004a2b2c57a96a1157900961828073011207640568387002e0094203846515a212e4360817908fe1a4c37184d116d10096039808903b202b41c3829d002e00940f98abb15e2434412e402581560c1410480ad053a01cc00b95950072025416784630986145c01280b504fe09841a087eb248253c404f82250e5a119cbbf80b70bd205dc1fb841d06ce5eac05940b5812a051424840ab860a01cc04481d9015a0e1c14e8017007200c40b480e3244602d4064827f015606d41af40e3811205a41c38407156a0fbc568950309aa609a064c2cf0676069c3f287eb01ae48649208541059653c48488ade815b01cc044807b03b101ce04a8f350072394c039801104761882039c2fb0072394c0188ddb032e01cc14b8e9a80e71c540188ddb0072394c03982611e8603d400c407384123d940188ddb012a3cd401c8e531e3601cc7b4899310861e8cc15954f2eb101ce7368f23233a3d84111864b1c0500e60188095007202b4039819705f6099c10487151e6a376c78d96e91eca0b1c44940ad832e09b2039c03901120764039807b9a4e03ca039c17900720a7403d807304ce02240ec8031015a06d478f81ab045e03bc11b8de8815b01ec01c808903b2565400b80ad08d24c940c880c90d6e1c8cc45869681931a2c00b85152f4a57d439183db202902b601c807b011207641c3912f09a25b0a03dc039060a01cc1338039011207640d18543064a0a741c38179002e022423f821f08ca0a2c28981f314f101ce0cb8039869e004404a820528be0d3403940318062458401c8011069a0d3c0394039806200e40bd916100f6045c0a0407b806200e408c811722c2005c17882d9062a01ce04a8f351e3608e47a14039806205fc039916102f600e413481408073005c1788175030600c40bf9161007205ec78d81411b0a361c16c82dd23d63c8c256808507120eb41bd83ab1ec2557c7ae8e9b020e1f22039c17f02f600c48b08164806300c40bf8e52808f025426c80ac806305ec064809500f60824023801100e600c404481d91e6a3d847b28f1b0282005c17882d9098e3c8a064c17b019205fc13480470281032602382fc80f7)))) (q (q (ReplayFast.packedGroup 6 0x1420fdc01104d507d600884d083db00448be41dd80225a320ecc01103b106b600882a683570044681416d80222b320a3c011066105060088c4a82530044593411380220cca083c01118a503e6a22841481c3036408382390161026e41680268103304c11183fe80fb391401381ed0231010623c86ba8077132c720401d83ca59dc0b38880802f00446234015803a0dbc1678015099e015c3558041048e00ec07c80a305da005c3d683c52e6208940fe8147049e19c42f840178022009c1b7805702da5eec07083c922fa005c0fd403b86de0b3c02b8041128a043c01d887703ba0bb403e80811d5205fc0d6809a80770dbc02b8945007503e6008801f099e0dbc02b86ab008205b405182ed002a03e43d681f903ea00348be91910022001c25080270c92044c1968211043e093c114840900de38746de87551c3103e61b782ed021e21241b782ed01460104013801501c30044089832d07b100761b780570d560b3c0b6801c802b0dbc02b86ab059e05b400a801d803a0a8c0d5818730b607e44a28009001a0a0caec812900ae07d437580a3305e234c33e40158022009c0208a0b04a647b443b92ef081a007c19895b301c20054037817f1b8900ee1b780570d5a03e401d836f00ae0bb40bf91910281094e0c6809a803b0dbc00e40838106007a127c011054e0932125c3c3003d09260d3802513161432123c4e709f20482038c071046d090e32190bc847f0f3c9eb801e84774c4401342378022313a118c42f2cd908be00883bb186901ae008806a8033004400c401f803e004462241ab888e0a8c1b781ab0d01009e008802680c319cc030422b81c603641c78138831b00440c640ed81da0b14046413780de00c204dc011013503d605a80f5013d01860a28031071e022a020c29f099e1b2c02084750de9010600886ef012e010405a82cf099e266c176852704160c6c048404180220b3c26786cb06061bd409b82ed064a09fc0b997bb045601840c68007008257443a2422b8022504a113c0111849088600882a8843f382483890731d8e3f5210cc01118a1047608e8052842f003c8ab93b2842700443c14211a08638041c990408413004454940c580220caa002c0110009022606580208023014c1a980c5002214340298353018a004401082330111081e251823303a90226062801106ae0222101c48b0001008605a802102310316c4a80c4830b029404b864b0175031600898890189000e00181848237000c08d42018006105a03bc00300ed07de0018342828f000c0a341f5800612320f9c003044107be001862683d7000c22041e980060b320b7c00302dd078600184b483bb000c29c4037800600da0ebc003068d075600192d683a3000c29841cf800612720e5c0030925070600182ea837b000c193419f8006067a0ddc0030ac906ae0018460806b000c01a4059800601620d3c0032351068e0018556833b000c2a7419b800621720ccc0030835065e00184f0832b000c14d419180063e8a0c7c0031f15062600197e2830f000c13e417d800614120b6c00308f505ae001940482d3000c73d4157800612920aac00308e505460018e80829f000c398414d800639f20a2c0032115050e00190068273000c81b413580061cd2090c0030e6504660018faa822b000c7d0410f8006080a083c0031bc103fe001827481e7000c83f40ed80063bea075c00321190396001903a81c7000c81c40dd800636ea06dc0031e7103660018dfe817b000c80440b1800637e204fc0031d09025e00190988123000c7ef408d80064282030c00320dd013e0018eb4804709240524021848e0292007c3cf2cbd00060018021001e607c99d91930c1e0474a4a80008043000c0118021001e607c307816c8067000c23983e504e9008600180210066183c06b8615312a0b3c007933b23260f941ee808b00c2013c6d28da10002073c081819b01224ecc20a85a504950186001800f23264cec019860f312a008428c838705d236946d08001033e02c40ca40338006607c00740218042025c011800f06960742011c089001d0086007808900065d7c007816d0006003c010975f0003000c22280008043000cbaf800f2a6a05b200ac1132b15003e00182a50e5e016400a8203017e09d4008800f087e008447b81e901b1008601080610046026a007c0030a320a94399800f201e000c38a872f04ea080c77d80a51f56264c019883f10861ecc3d1957f11763ad4bf187592f763f7c17680b328520902011c02309a100860019084802b000c15280211a120052010c003054a080c13a802101b6000c16785388043000c010841d00b20044198832d0f06008c5498a9115465eb41768a9e8043000c1528059040602fc008808b06621e0c00c8023084e2a5a007c003054a080c007802100060b3c23580c102a21ab405e82bc8043000c00882a50406003c06081510986027c046802105e2090490b408d8006023206dc011017e0aba05ec70d09de0544261809f02c202f4112408d854a00561018011002900860018198802b02fc1578274801f000c1528203002a003c21f872e801f000c00a8d09054a081c2958643001e11c484f4015800601640018139002a0a9410180b9017e1c54046802101be05e40754021800600441528203017e09d401080d98a720aba068c00300010236001801103b2) (ReplayFast.packedGroup 6 0x133c24b84950a32075c0cf80b7225e006c0a0858d027d050612081d481b316d42db80d9000904fe11a800081fb084402b8d09000a0384291851904220b3c0a084bd30a61ac40e0912f0e3e04fc09e83d7224e01c407e81598b62025a0a0c0e10282162c101800d225d050610881412d1e08020a0c5230a3201e41e8870d064501e634583390001001e0b0814100f2001c0b9805902b1050603c852b028206a4038414b82e251b20a0c07902da011c117817d02961ba40a0417d82da01e468480050b62011c117869b120905b602c816187f201e20acc1dd03f1053e1e7932b06920fc401f8202829706847bc414183421c7a09ac649035904a627384f90269041e0b0826480f3001c0a0818d0252053c42384c3045e4cc4083807900b2011a03cc22f029612e425b807103422ec43748078829f001c0c6814121a620842df881f0252053c083937f044e0bb49738236829f12c400380592c160862090c1d900a5015609080551d81048613b825080ab097c761894300aa491c00b405582fa176c12f8649084604846e38d6f1d3e35c40ac8055042a053c0b68ea105c6573a090c12102b33a7c0ac8eb884bf001420e842f04be10a400b427d885a023a13bc4d7004109662c4810504b108b6116867d000909d62cd82ac84d709ac27c81d484e70ab42cf859b26a105662ba854681ff03fc1f58154822b04548f5801e805300a40ac91dc829305240024261825a0982073c3cf01cd017e02f808484df3424002426d8422015a0a8d1eb095a02140a8426b80ca02fc11c426987320012133c58b0405099608a84ac84c303d40ef425f843e106208cc119034211f2073c21f082902160738084840f039c10340df81ce037a0ecc0e703b106b607383648267039c0d6401982660062095c12b003104be09780188323064400c40838106006205fc0bf00310976229801884ab114400c42538876006208fc11f0031049e09380188223044400c412382460062092c125003107360e6801881a7034c00c40d581aa0062066c0cd0031045e08b8018838b071400c40cf819e0062085c10b003104360868018807300e400c4249847a0a62040c06d010109160328248848309049ed42018a32080205bc55f016d000e0328002820b019408241eb80ca07aa11ec065086502be03280ae8473084472d423380ca13fa115c0650611075e03281d683ab08440ea41cb80ca072a10ec0650ac5084603282a4810b0e24042420787121172101c38906e907ee1c485d6803f0f1c00f41df877e007a0e8c3c1003d06be21a801e83570ec400f41a58766007a0d0c367003d06761b5801e8323113400f416d876a007a0a8c3a7003d053e1d2801e829b0e8c00f41498b9a007a0a2c5c3003d050e1b4801e8273172400f412d8b8a007a090c3b7003d04761d7801e823312fc00f411586fe007a07ac37d003d03be265801e81db0b3c0a440bb806a190c05d406780ce0832072c06506b50166032805881c3112400f40dd9d125bec75b40d780ca08940d2813480ef01dc052402d8cfe00b2062c12d003100d601a80d680cb02c406e8519018a074403240c5818a0376010821b040503160588519018a065206dc14d022a091409c40cb835e032a06cc01100e102c60588220819706c40d981c6818b128c09040bd8a32053a053c421002d008e0a680230271028e072802302a101863428004809b008409281ac808f0844550401581da0462008c047009a028c33e80a7002200542a2819c808f004400a802b84a2098c0004011809a029c023802b31120042023c52f040e011a026c36f017a01841b78039009902f61b7945f019602c601c81ac814f183c02b40618112137c0d3404f899a007a016c02d0009010e062875080730a8c0298123004100a60ef80da804300840d68029023a008200bca97000e005a014c043002200ac03e80390041004603e80210052004401cc6770cea046a008c02900220082014c021044201f4014811b004219c405280390062087412a8145012e02ec6e88576805300a405280390042160c0d685a9008619e404f80910176022c22d8253009d010e1108020807300848a281ad008600e403e84890235010e010807d0442122433b811a806b11c400381fa804300d401083eb00c2010c068408f8356001c571404380c2023c01080350162010c08d857d017a04141f680a7222e007a05ec0b1004200d41198000816300d4a2f8020814f08ac0708191017a0e3c11c811480c3023c010803500c2007c22c80d8811f008401a8019008600dc0478521019501ee87b801e808700841f28034804300d40108043014e06841e680a50162029c00c807b01de02d2053c0a7006a01f406cc0dd011102c606c823d01610376240811a814f114c05340bd82860e3c05e4035804a069c01a83cb01ba029c01a40dd81ba00d412e812d08021a0a06ec035094e04b433980a788a2034201ac01901ea00d406c80dd07aa0a1414480a7014a05b412ec3e10ce6073a12dc44b003d073e22581cf003d087604b8031043a024212ac07d039d094e0888052849f061c88d81548453038c072838d0271018603081ce82370f0c08d422384ca0fca10fc37b003d07e635b808c83cb131400f406383ca0024009806308a9056601e95ab0a9207e208dc11b003d004600881588423004430b40518022)) (q (ReplayFast.packedGroup 6 0x237405785e301ce0554067820e81af02541f98e45030d02960028065008e17d4052857d020a13040aa40d381c6032e1438160812b02fc04a8020817b02d404b865d011502e6342821b011102a6027808303a1027627284f307e1026637998b0812b045c02940878f5a043a03cc42100f1021601280af0a1901fe04a80db071a05a203bc0ef04c101461c180d30829011602d80848077051400240378d060142017d0ab20961954852402d8b0e1604016402b806a627a004c027001206ac0d287ad03de1eb4004811d034a05340d5800b872e002c6d684af1abd002e171967680131eb40298009023e049c1f081868013014c03b87ad03b214a405b802f0012080c2c08081004e05ac03881ef099e0bb410540098f5a0f7c1f080450016002405b807700a607640af852901a24a440f0808101be01c405484cf005500be1b9802e80570784013802b015900be1f0803b016e014c03b87ad07c60f7c08781e708c607642948099006e032c03f808701a219c433c8027013a01bc017403783b214a4009807f0c8a13f40d9874f006e037204cc46303b214a404c81b100fd02de0bf805281035a040134073810201ca056c027041a07ba055c12501a100ee3d680ac805f36fc6f48e2b1c5a00bc01d40a99ace357c0748d6e813b3a2c75f80e91c5101de03b826e811b026402d80de80ef095432487ad035a02b203ad7c301a101ae01c80d080bb5c4410940598516058202bc0a9017d01461ac800480970b742ce4007800e01aa024c0070741010600380508077001c3b44037800e07d200fc5870455007673980f71c09006e2c181e08023079425e8202801b0034002801b07e6000c3d680270022007401b803b04f216d407a80ef003e06b409181648077000400d83f30f5a043c2aa85530a921aec28a809d07e900de00d83f30aaa1524000804100360fcc02497bf0022152401d801d0f5a05c40bd80270aaa0bb486781b9005746f40f7401d8022006c1f98549025a0074024803b04065efc28a83f509da052a00ec01100360fcc3d686ef002900460008010803700340028001003601d4023401b801a001400d801d0b3601da00ec00d0642001200dc0bf001a06b2008c04727ce01c434d808c801b34247ff914f0072003400e8144801b453c2aa85490002003400d9665005600442aa8549000214541b6402b803605ec08d401b801a453c2a48045003600ac101804f01ea05ec00f402ba29e00e46848fff0342007602b808a8037009c02283e900723ffc68485550aa6152400082cf0036068402b806f017238940ba8085070a0174255401b8f5a15542a480118d760052006c67b07e61eb4000800d0aaa15240c48041032500361f987ad021e15544148644800704f41f9400184220034000824704710006006800100060844015914e8007003428c8211059e004400180bd01ae1c3415583190b1e00ac0ab401180023424006851904220b3c00e8011047a08e4995858b01560f44242827b04ce012c0c3815b00ae00e2008c007003a000468480110a32072c006821100ca02fc015801b005a01642a581e90c6206fc02b80b9016e03640fa80f3128a06dc01b40d983b23d7205cc0070a5255e41d08d6c80b30844006802b003600b403280c1003a146400081cb059e09ec13390f50c8d006e167857f0035015e211827c803b0004167801d0272006a00ec001001a015c0158039047a08e43d6819d028613cc27683d107a603b434382cf004e013c00e8115031605740a881ee80af000400694ea8003003410880b9025200b4136805701ca000402c91ba80af084400680b9025200b42d2800500ae01c406c80a917d6146408481a1023211dc0ef40e58422003405c8129005a0b3c09f85190006039441280d6827f0b3c2c6801a825302e406c805700e200140068519042200ac11c932b07a204a409f81090c82063a09fc23d04620682054c007015102e606c8057042201940d681a32cf604fc05c8234827f0034108823d027b1eb40c3402b80ca00aa06cc00d04d501e6215808e80af067c006821100ca0b3c93481d500ae1c3415583190d565a3c0fe80b9018200ec209818900f2080c0a0400d80ca05641368693004e03640068257027903f60d68186801b00340cc81a9004e01c4002828f04da1a4c0ac841d04220194b5d885f109e47fc30f813f086e06bc0be81fb01f904fe0ea870b09ea09b40ac821100ca04fc23c81db04a202d20d4c00d033f09b40ac85190d5a43a40eb81d509ea13bc03f4199801a09b40328191017e02ac0f5400d801a062206ccd0904b6097421c801101b201c4370870110c2201c047417d8a32084410380ab282105b60c8816784b606b20acc21102b2015a0b0c00704110566000968f027b1eb40f540a98522082200dc22503a9003628c821104da006c0e0912f001a04640549299000102a6136912f027a075438689fd0a32067c00d825b035e1a2c10882cf015204fc3678199028303d4c5d413f83aa13bc02c8211048e075c28c80650d7204242bf816b13ba441c07ec251045902a600d804e80f30b3c09e81672321006e00d826d01fa14641088065059e075427a870d03825eec897813d027e080423e80bf01520044890807881530014103892703fa02a40ac8070827f0754136912f001a5eec38682cf0b16119c101401b84da) (q (ReplayFast.packedGroup 6 0x7e06480048037192406840198816001200bc6790009004e3378004801f19ec002400d8cea0012004c003001e096c003800d0692009c037801b087200242a4915f002607c402280308027043c04681ee801f001c002800d0692152c2a48003004e03f42c1858d012e16d42d981af00e203bc37a86cb0c7a0612004c007001a0d24007818700260064003800d0692003c0c3800908be000c684825b0036076429480270a92005c03884cf00ce024200cc007001a0d2400484bb0006006421c8e9b256a012200cc00d000e003c1a48187002706b4001400f801e009c001801304b601bc0bf80308027000c0d6800302fe031a007c00d004e160c0018029001e10e40d6400f801a154400381f100120d2425d80270b0600a412696a50262000c0248e9a801b014c007800d02fe0342007c00d0006001c004825b0732076c22f8013001e07dc0ca81e30ce219e4bbf801700e2104c1838945039d003e0ec8529004e003c33c824d002e01c426782ed2cee024200bc67902fe0202009c18d03b1003e14580b4801b000c6848005004e0a3c070806f001a06b4702400d8a2205fc1694007809a0084044803d03c6000c008808909060034036841d000e07640af800f034e028406181030026071c18681010f020582008c28502c1003e044821b00060224241800d09b6091421c808d00fa126c0ec815f0976008c1fb81c30a020c340448483001a028c001825b0722084c2078160800f001c01984db02dd001e001800f000e10e4c3e808d3009003e00180c30126003a006c065008e000c68480e1086e001414485f5002205cc03885b1001a0f9482c4011800a0a24015400f87ca0812003c40304b261f2001c007000609740028191004e16d404b400d83e6096405140078b5e000c12e825504a6064420e80070422011c00b821329d2208c3fd8bf500da0342003c00304ba0954055800304ba001c05f825500ea061a003c5af00060974002819104aa10740328047019617d43328853248253a4109400380d6000c01c8005000e003421584210022023a006c003007200140068211008e003c2d785f304fe01ac3328853248253a41098011801e000c0358099007207ea007c007000600e4002806b014e000c01c806b000a009c2da80ea801b01ac0018039000e003400280270b6a021a006c09507e61604001803900d600341564007800e000c01c806b012a003c1f9858104e5003e0038003007201ac2be8272800f003c08d8095079e003c1f88003021a4ecc30f80390a02001c002827f002201aa007c003007200140358095001e00fc3d680270b6a00646a0826702f609e200cc06b000600e4002800f004e16d41e7810d276610541bb861f00da0d84003827f0be6197c42987ff073a12dc109400f801e1eb41e780510032009cac0807280330254095852526a21264254849f004e07fc0394011804e15e4109400f8006044400783cf00a21eb40564007879e000c288853f022203e2001c09500320094003802d0a2214f400180110c860ee472f82170f5a042c04d4011800e025401680030b0e007cc5891a7071600dc008951500ed00b60038019004a01ac017802d00f100be0128019000e02540de806b010a190c840957700061eb410b8411087a0f9c1dc8e5f0136168c0a7818308c624da003c019012a009403583f3005e397c003402f804a006401a8043000a01fc020802e806b010c00c8095004a144400f83f100820f3c32180352155010e04a809d167a0fcc02d81550086148c28883368087025402d83f300860d2404e8019004a01ac0418113014a01e601b807926a20e0415640a582c6190c0cb83b91cbe249c0c1809a8107009400c809500fe190c0cb80d5001d01fe012801900d601e406a93b280f3001401a80792179016e012805b00ea029202dc019003e051a021c09507e6009403f806a8033009404a8019008604bc3d6824e80870714021401f839a14fa00cc09500d60fcc00c8155003e010c0dd80b88033025400283f3008601ac12c805b003202ec08580d50a7e020c05440bb8086025405cc1c5025d016e04a80bd07e6096402181bd017200f402d80ba817b13ac124827081775a9422a405b80b6042c06694c1031502e601080a8800f001c1144043804a010a03fc1a7003f179412c8233003e01fa012c095016602240d380250172129c06240b9890602e2059c3990005010e0358095000a091402180070475010e04a8003037a0d241cd81d300d607ec13a82ed008502a604a800306920e6c0de806b02aa1eb459e841f04ea029605e8004810f029c85b408380f2034a03bd5d9018901ae03580870f5a03fc04a8077089e020c062407781520254052806b000601dc1a4839b037a107a054c0a500ee08fc04a806b00060e6405d408780ee08fc052809500d6000c1cc800506920e6c0de8b3d00f6107c01a80b30485006606281b5003101de052809500d6000c1cc807701ce087c05487ad037501de04a8087000a01ac0038027019e1eb41f988dd00ee4c4c03840cf812a021c0358155268a0b42059c213084a005a048c0b3012101ae035812300a501ae03d806a815f1eb41114087863e156c2cd815311ba021c1f940a5814a00e411040a5812a029403e83f30192029404a807d07e618043058559034d029604a8005014a0d6404a80d7043a) (ReplayFast.packedGroup 4 0x4c0058007001a002400d8005001e02bc13481770002000c0298027002a4e2c02f8010802b07bcadc958105be018a009c01b0045002e003800d0012006c002800f015e0004027802700a60044ac1958100d2002a008c007001a002400d8005015e00040bf81ee801f002400d8269000e0004007400d800e00040068009002209a40304011801a001c008802520ad00460048056801b00241318001004e02dc0cd400981620004003807d001202dc125400980fa000400382290022000a000c0b70b5e000400a80710062006c00680090d261b84430924104de017402340098006009c037804f0036008401d826f002e14a400a8007011603dc07880fb00a6027c0bc82cf016a004c004813304a208fcc058055027606d472a80190096041a006c027000e000c134800d003e0a0482b84810039005600d80270006052409b817b0dde5f0c00a401b80a600a40e4817f003500a6003800303b20604c584025800610c4217807b0425008e13780178242000a004c0070006250c09980ae800f000c013800700b202d2003c009000e098c01380c10006008c0b6805f004a005c0484025826a000a011c009000e098c0018167004e01bc09a80171abe35840f7808100e2133c0f6400581660012010c1390009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35337 : (runProg 6 (evenMask 217) (s35337,get4 s35337 0) p35337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h30 h64 h76 h78 h84 h87 h90 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35337 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R (R Z7577 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R Z958 u23 23),Z4808,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2017,Z5449,Z2017,Z2017⟩,⟨(R u102 Z2763 102),Z6821,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u76 Z182 76),Z3885,(R Z7771 u30 30),(R u76 Z182 76)⟩,⟨Z1213,(R (R Z5086 u78 78) u84 84),Z1213,Z1213⟩,⟨Z2205,(R Z5654 u93 93),Z2205,Z2205⟩,⟨(R Z2890 u128 128),(R Z7004 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4312 u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1560,(R Z5191 u78 78),Z1560,Z1560⟩,⟨Z2329,Z5768,Z2329,Z2329⟩,⟨(R u45 Z3119 45),(R (R Z7282 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4580,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R u107 Z1827 107),Z5305,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R Z6250 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3397,(R Z7414 u30 30),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R (R Z7626 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1002,Z4846,Z1002,Z1002⟩,⟨Z2055,Z5507,Z2055,Z2055⟩,⟨Z2789,(R (R Z6862 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z247,(R Z4122 u78 78),(R (R (R Z7796 u30 30) u64 64) u128 128),Z247⟩,⟨Z1242,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1242,Z1242⟩,⟨(R u107 Z2233 107),Z5679,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u26 Z2965 26),(R (R Z7094 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z395,(R (R Z4388 u23 23) u87 87),Z395,Z395⟩,⟨Z1591,Z5221,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5786,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3189,(R Z7315 u16 16),Z3189,Z3189⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4688,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1863,(R (R (R Z5337 u23 23) u84 84) u87 87),Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3489,(R Z7454 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,Z7660,(R u65 Z66 65)⟩,⟨Z1102,Z4874,Z1102,Z1102⟩,⟨Z2082,(R (R (R Z5540 u23 23) u87 87) u93 93),Z2082,Z2082⟩,⟨(R Z2836 u87 87),(R Z6917 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4174 u78 78),Z7843,(R u102 Z292 102)⟩,⟨(R u26 Z1316 26),(R (R Z5145 u78 78) u93 93),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2271 107),(R Z5714 u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3005 43),(R (R Z7169 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z455,Z4476,Z455,Z455⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5255,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),Z5841,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3236 u64 64),(R Z7341 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z775,(R (R Z4752 u78 78) u84 84),Z775,Z775⟩,⟨Z1885,(R (R Z5371 u84 84) u93 93),Z1885,Z1885⟩,⟨Z2659,(R Z6732 u16 16),Z2659,Z2659⟩,⟨Z3547,(R (R Z7482 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,Z7683,(R u65 Z118 65)⟩,⟨Z1132,(R Z5066 u78 78),Z1132,Z1132⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5572 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2864 u64 64),(R Z6962 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z350 u87 87),Z4242,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 Z1393 92),(R Z5172 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2312 45),(R Z5743 u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7210,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4540 u93 93),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1731,Z5273,Z1731,Z1731⟩,⟨(R u113 Z2518 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3328,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4779,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1981 102),(R Z5412 u84 84),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u49 Z2694 49),(R Z6784 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3596,Z7541,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R Z7599 u30 30),(R u65 Z19 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R Z4815 u23 23) u87 87) u93 93),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2022,(R Z5455 u93 93),Z2022,Z2022⟩,⟨Z2771,Z6831,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3996 u23 23) u87 87),(R Z7777 u30 30),(R u1 Z195 1)⟩,⟨Z1217,(R Z5093 u78 78),Z1217,Z1217⟩,⟨(R u43 Z2214 43),(R Z5661 u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z383,(R Z4326 u93 93),Z383,Z383⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R Z5197 u84 84) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u45 Z2335 45),Z5772,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3134 109),(R Z7293 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 Z622 45),Z4588,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1837,Z5309,Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3452,Z7423,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R (R Z7632 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z1065 u23 23),(R Z4854 u93 93),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2059,(R (R Z5526 u23 23) u87 87),Z2059,Z2059⟩,⟨(R Z2810 u23 23),(R (R Z6877 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z268,(R Z4132 u78 78),(R (R Z7814 u64 64) u128 128),Z268⟩,⟨(R (R Z1249 u84 84) u87 87),(R Z5129 u78 78),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u107 Z2239 107),Z5695,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2978,Z7113,Z2978,Z2978⟩⟩,⟨⟨Z400,(R (R Z4402 u23 23) u87 87),Z400,Z400⟩,⟨Z1617,(R (R Z5226 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5799,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3203,(R (R Z7323 u16 16) u30 30),Z3203,Z3203⟩⟩,⟨⟨(R Z748 u16 16),Z4704,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1869,(R Z5353 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2616 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3498,(R Z7459 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,Z7665,(R u65 Z70 65)⟩,⟨Z1111,Z4897,Z1111,Z1111⟩,⟨(R u102 Z2086 102),(R (R Z5545 u23 23) u87 87),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2840,(R (R Z6923 u16 16) u30 30),Z2840,Z2840⟩⟩,⟨⟨Z309,(R Z4184 u78 78),(R (R Z7850 u64 64) u128 128),Z309⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R Z5151 u78 78),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z5720 u93 93),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u107 Z3028 107),(R Z7176 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z477,Z4496,Z477,Z477⟩,⟨(R u92 Z1657 92),(R Z5259 u93 93),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2506 113),Z5857,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3255,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u76 Z810 76),(R Z4758 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1889,(R Z5376 u84 84),Z1889,Z1889⟩,⟨Z2666,Z6750,Z2666,Z2666⟩,⟨Z3564,(R Z7492 u30 30),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R Z7697 u30 30),(R u65 Z130 65)⟩,⟨Z1136,(R Z5070 u78 78),Z1136,Z1136⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5576 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,(R (R Z6970 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z354,Z4250,Z354,Z354⟩,⟨(R u92 (R u76 Z1445 76) 92),(R Z5177 u78 78),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u109 Z2316 109),(R Z5747 u93 93),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7227,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4546 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u102 Z1769 102),Z5281,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2523 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4785 u23 23) u84 84) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1987 102),(R Z5416 u84 84),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2719 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3616,Z7558,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z7605,(R u65 Z23 65)⟩,⟨(R Z988 u87 87),(R (R Z4822 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2041,Z5476,Z2041,Z2041⟩,⟨Z2775,(R Z6849 u30 30),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z225 65),Z4010,(R Z7784 u30 30),(R u65 Z225 65)⟩,⟨Z1221,(R (R (R (R Z5104 u23 23) u78 78) u87 87) u93 93),Z1221,Z1221⟩,⟨(R u43 Z2224 43),Z5666,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,(R (R Z7035 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z387,Z4352,Z387,Z387⟩,⟨Z1575,(R Z5203 u84 84),Z1575,Z1575⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5776,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u109 Z3145 109),(R (R Z7298 u16 16) u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4612,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1851,(R (R (R Z5313 u23 23) u84 84) u87 87),Z1851,Z1851⟩,⟨Z2574,(R (R Z6448 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3458,Z7430,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,Z7641,(R u1 Z42 1)⟩,⟨(R Z1091 u87 87),(R Z4858 u93 93),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2069,(R (R Z5530 u23 23) u87 87),Z2069,Z2069⟩,⟨Z2816,(R Z6885 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z272 u38 38),(R Z4144 u78 78),(R (R Z7831 u64 64) u128 128),(R Z272 u38 38)⟩,⟨(R Z1253 u84 84),(R Z5136 u78 78),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u43 Z2243 43),Z5701,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2989,(R Z7139 u30 30),Z2989,Z2989⟩⟩,⟨⟨Z404,(R (R Z4412 u23 23) u87 87),Z404,Z404⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5232 u23 23) u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5804,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3207 u128 128),(R Z7328 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z752,Z4716,Z752,Z752⟩,⟨Z1875,(R Z5361 u84 84),Z1875,Z1875⟩,⟨Z2645,(R (R Z6698 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3506,Z7465,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,Z7673,(R u1 Z89 1)⟩,⟨Z1124,Z4902,Z1124,Z1124⟩,⟨(R u102 Z2090 102),(R (R Z5549 u23 23) u87 87),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2846,(R Z6928 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z331,Z4206,Z331,Z331⟩,⟨(R Z1381 u28 28),(R Z5156 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2299 45),(R Z5733 u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3037 107),(R Z7185 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4510,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1665,(R Z5264 u93 93),Z1665,Z1665⟩,⟨(R u113 Z2510 113),Z5866,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3262 u128 128),(R (R Z7368 u16 16) u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u76 Z820 76),(R Z4765 u78 78),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5380 u84 84),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R Z2676 u84 84),(R Z6766 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3572,(R (R Z7511 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3877,Z7705,(R Z162 u12 12)⟩,⟨Z1140,(R (R Z5076 u78 78) u84 84),Z1140,Z1140⟩,⟨Z2177,(R (R Z5580 u23 23) u87 87),Z2177,Z2177⟩,⟨Z2876,Z6980,Z2876,Z2876⟩⟩,⟨⟨Z360,(R Z4266 u84 84),Z360,Z360⟩,⟨(R u92 (R (R Z1461 u84 84) u90 90) 92),(R Z5182 u78 78),(R u92 (R (R Z1461 u84 84) u90 90) 92),(R u92 (R (R Z1461 u84 84) u90 90) 92)⟩,⟨(R u109 Z2321 109),(R Z5751 u93 93),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u92 Z3094 92),(R (R Z7237 u64 64) u128 128),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4562,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u102 Z1774 102),Z5293,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2527 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3378,(R Z7402 u30 30),Z3378,Z3378⟩⟩,⟨⟨Z928,(R Z4794 u84 84),Z928,Z928⟩,⟨(R u102 Z1991 102),(R (R Z5422 u23 23) u87 87),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2731,Z6798,Z2731,Z2731⟩,⟨Z3632,(R (R Z7565 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R (R Z7611 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z995,(R Z4838 u93 93),Z995,Z995⟩,⟨Z2047,Z5491,Z2047,Z2047⟩,⟨(R u102 Z2779 102),Z6856,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z232 65),Z4040,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R Z1225 u23 23),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u107 Z2228 107),Z5671,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2958,(R Z7060 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z391,(R (R (R Z4378 u23 23) u87 87) u93 93),Z391,Z391⟩,⟨Z1582,(R Z5207 u84 84),Z1582,Z1582⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5781,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7305 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4675,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1859,(R (R (R Z5330 u23 23) u84 84) u87 87),Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3464,Z7436,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R Z7654 u30 30),(R u65 Z62 65)⟩,⟨Z1096,Z4864,Z1096,Z1096⟩,⟨(R u102 Z2078 102),(R (R (R Z5536 u23 23) u87 87) u93 93),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2827,Z6905,Z2827,Z2827⟩⟩,⟨⟨(R u102 Z283 102),(R Z4166 u78 78),Z7837,(R u102 Z283 102)⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5141 u78 78) u93 93),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2248 43),(R Z5708 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2996 u90 90),(R (R Z7157 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4420 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5248,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨Z2483,Z5814,Z2483,Z2483⟩,⟨Z3211,(R (R Z7334 u16 16) u30 30),Z3211,Z3211⟩⟩,⟨⟨Z767,Z4726,Z767,Z767⟩,⟨Z1880,(R (R Z5367 u84 84) u93 93),Z1880,Z1880⟩,⟨Z2650,(R Z6715 u16 16),Z2650,Z2650⟩,⟨Z3524,Z7474,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3859,Z7678,(R u1 Z102 1)⟩,⟨Z1128,(R Z5061 u78 78),Z1128,Z1128⟩,⟨Z2094,(R (R Z5566 u23 23) u87 87),Z2094,Z2094⟩,⟨Z2853,(R Z6937 u30 30),Z2853,Z2853⟩⟩,⟨⟨Z344,Z4220,Z344,Z344⟩,⟨(R u92 Z1388 92),(R Z5161 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2308 45),(R Z5737 u93 93),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3045 107),(R Z7193 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4526 u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5268,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2514 113),Z5870,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3321,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R Z827 u78 78),(R Z4773 u93 93),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u102 Z1972 102),(R Z5406 u84 84),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2680 u84 84),(R Z6774 u16 16),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3589,(R (R Z7521 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3881,(R (R Z7722 u64 64) u128 128),(R Z167 u12 12)⟩,⟨Z1145,(R (R Z5082 u78 78) u84 84),Z1145,Z1145⟩,⟨Z2201,(R (R Z5584 u23 23) u87 87),Z2201,Z2201⟩,⟨Z2885,(R (R Z6991 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z369,(R Z4274 u84 84),Z369,Z369⟩,⟨(R Z1488 u30 30),(R Z5186 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2325 109),Z5756,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3108 45),(R Z7263 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4572,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u43 Z1789 43),Z5300,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),(R Z6234 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3390,Z7408,Z3390,Z3390⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z4798 u84 84),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u102 Z1995 102),(R (R Z5429 u23 23) u87 87),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R Z2757 u38 38),(R Z6809 u30 30),(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3641,Z7571,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,Z7584,(R u1 Z4 1)⟩,⟨(R Z959 u23 23),Z4810,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2018,Z5450,Z2018,Z2018⟩,⟨(R u102 Z2768 102),Z6824,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u76 Z185 76),Z3886,(R Z7772 u30 30),(R u76 Z185 76)⟩,⟨Z1214,(R (R Z5087 u78 78) u84 84),Z1214,Z1214⟩,⟨Z2206,(R Z5656 u93 93),Z2206,Z2206⟩,⟨(R Z2891 u128 128),(R Z7005 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z380,(R (R Z4316 u23 23) u87 87),Z380,Z380⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R Z5192 u78 78),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u45 Z2330 45),Z5769,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3121 45),(R (R Z7286 u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4582,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R u107 Z1828 107),Z5306,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R (R Z6258 u16 16) u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3399,Z7415,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,Z7628,(R u65 Z32 65)⟩,⟨Z1005,Z4847,Z1005,Z1005⟩,⟨Z2056,(R (R (R Z5521 u23 23) u87 87) u93 93),Z2056,Z2056⟩,⟨Z2792,Z6869,Z2792,Z2792⟩⟩,⟨⟨Z249,(R Z4124 u78 78),Z7804,Z249⟩,⟨Z1243,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1243,Z1243⟩,⟨(R u107 Z2234 107),Z5690,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u26 Z2966 26),(R Z7098 u30 30),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z396,(R (R Z4396 u23 23) u87 87),Z396,Z396⟩,⟨Z1604,(R (R Z5223 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5787,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3191,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨Z1864,(R (R (R Z5338 u23 23) u84 84) u87 87),Z1864,Z1864⟩,⟨(R u113 Z2612 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3491,(R Z7455 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,Z7662,(R u65 Z67 65)⟩,⟨Z1105,Z4875,Z1105,Z1105⟩,⟨Z2083,(R (R (R Z5541 u23 23) u87 87) u93 93),Z2083,Z2083⟩,⟨(R Z2837 u87 87),(R Z6918 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4176 u78 78),(R (R Z7845 u64 64) u128 128),(R Z294 u78 78)⟩,⟨(R u26 Z1317 26),(R (R Z5147 u78 78) u93 93),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z5715 u93 93),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u43 Z3009 43),(R (R Z7171 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z459,Z4480,Z459,Z459⟩,⟨(R u92 Z1652 92),Z5256,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2491 49),Z5850,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3237,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z776,(R (R (R Z4754 u23 23) u78 78) u87 87),Z776,Z776⟩,⟨Z1886,(R (R Z5372 u84 84) u93 93),Z1886,Z1886⟩,⟨Z2660,(R Z6739 u30 30),Z2660,Z2660⟩,⟨Z3550,(R (R Z7485 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R (R Z7684 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1133,(R Z5067 u78 78),Z1133,Z1133⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5573 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2865 u64 64),Z6964,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z351 u87 87),Z4244,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u92 Z1394 92),(R Z5173 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2313 109),(R Z5744 u93 93),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7215,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4541 u93 93),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R Z1754 u38 38),Z5274,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2519 113),(R Z6038 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,(R Z7393 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4781,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1982 102),(R Z5413 u84 84),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2708 113),Z6785,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3613,(R (R Z7545 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R Z7600 u30 30),(R u65 Z20 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z4816 u23 23) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2028,(R Z5459 u93 93),Z2028,Z2028⟩,⟨(R u102 Z2772 102),Z6834,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u1 Z200 1),Z4002,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1218,(R Z5098 u78 78),Z1218,Z1218⟩,⟨(R u43 Z2221 43),(R Z5662 u93 93),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2928 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z384,(R Z4328 u93 93),Z384,Z384⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5198 u84 84),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u45 Z2336 45),Z5773,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3137 109),(R Z7294 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z625 45),Z4600,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1840,Z5310,Z1840,Z1840⟩,⟨(R u113 Z2556 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3454,(R Z7425 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,Z7635,(R u1 Z39 1)⟩,⟨Z1067,(R Z4855 u93 93),Z1067,Z1067⟩,⟨Z2066,(R (R Z5527 u23 23) u87 87),Z2066,Z2066⟩,⟨(R Z2811 u23 23),(R (R Z6880 u64 64) u128 128),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7816 u64 64) u128 128),(R Z269 u38 38)⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z5132 u78 78),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u107 Z2240 107),Z5696,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2983,(R (R Z7117 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z401,(R (R Z4403 u23 23) u87 87),Z401,Z401⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5229 u23 23) u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨Z2435,Z5801,Z2435,Z2435⟩,⟨Z3204,(R Z7324 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R Z749 u16 16),Z4706,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1870,(R Z5357 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3500,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R (R Z7666 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1114,Z4899,Z1114,Z1114⟩,⟨(R u102 Z2087 102),(R (R Z5546 u23 23) u87 87),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2841,(R Z6924 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z323 u23 23),(R Z4188 u78 78),(R (R Z7851 u64 64) u128 128),(R Z323 u23 23)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R Z5152 u78 78),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u107 Z2276 107),(R Z5721 u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3031 107),(R (R Z7179 u16 16) u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u26 Z478 26),Z4500,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1659,(R Z5261 u93 93),Z1659,Z1659⟩,⟨(R u113 Z2507 113),Z5858,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3258 u128 128),(R (R Z7362 u16 16) u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z811,(R Z4761 u78 78),Z811,Z811⟩,⟨Z1890,(R Z5377 u84 84),Z1890,Z1890⟩,⟨Z2668,Z6756,Z2668,Z2668⟩,⟨Z3566,(R (R Z7500 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z139,Z3874,(R Z7700 u30 30),Z139⟩,⟨Z1137,(R Z5071 u78 78),Z1137,Z1137⟩,⟨Z2155,(R (R Z5577 u23 23) u87 87),Z2155,Z2155⟩,⟨Z2870,(R Z6973 u30 30),Z2870,Z2870⟩⟩,⟨⟨Z356,Z4252,Z356,Z356⟩,⟨(R u92 Z1446 92),(R Z5178 u78 78),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u109 Z2317 109),(R Z5748 u93 93),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u92 Z3082 92),Z7230,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4550 u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u102 Z1770 102),Z5282,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2524 49),(R Z6108 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z883,(R Z4787 u84 84),Z883,Z883⟩,⟨(R u102 Z1988 102),(R (R Z5419 u23 23) u87 87),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2720 113),Z6794,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3618,Z7559,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,Z7607,(R u65 Z24 65)⟩,⟨Z990,(R (R Z4823 u23 23) u87 87),Z990,Z990⟩,⟨Z2043,Z5477,Z2043,Z2043⟩,⟨(R u102 Z2776 102),(R Z6850 u30 30),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u65 Z226 65),Z4012,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R Z1222 u23 23),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2225 43),Z5667,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,(R (R Z7036 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z388,Z4360,Z388,Z388⟩,⟨Z1576,(R Z5204 u84 84),Z1576,Z1576⟩,⟨(R u109 Z2358 109),Z5777,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3153 u93 93),(R Z7299 u16 16),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u109 Z659 109),Z4616,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1853,(R Z5324 u84 84),Z1853,Z1853⟩,⟨Z2575,(R Z6458 u30 30),Z2575,Z2575⟩,⟨Z3460,Z7432,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R (R Z7642 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R Z1093 u93 93),Z4859,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z2072 u38 38),(R (R Z5531 u23 23) u87 87),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2818,(R (R Z6900 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4146 u78 78) u93 93),Z7833,(R Z273 u38 38)⟩,⟨Z1254,(R Z5137 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2244 43),Z5705,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2993,(R Z7141 u30 30),Z2993,Z2993⟩⟩,⟨⟨Z405,(R (R Z4414 u23 23) u87 87),Z405,Z405⟩,⟨(R Z1623 u87 87),(R (R Z5233 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5809,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3208 u128 128),(R Z7330 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z753,Z4720,Z753,Z753⟩,⟨Z1876,(R Z5362 u84 84),Z1876,Z1876⟩,⟨Z2646,(R (R Z6700 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3517,Z7466,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,Z7674,(R u1 Z91 1)⟩,⟨Z1125,Z4903,Z1125,Z1125⟩,⟨(R u102 Z2091 102),(R (R Z5550 u23 23) u87 87),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2847,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z333,Z4208,Z333,Z333⟩,⟨(R Z1382 u28 28),(R Z5158 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2300 45),(R Z5734 u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3041 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z512,Z4512,Z512,Z512⟩,⟨(R u92 Z1668 92),(R Z5265 u93 93),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2511 113),Z5867,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3263,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u76 Z821 76),(R Z4767 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5381 u84 84),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R Z2677 u84 84),(R Z6767 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3574,(R Z7513 u30 30),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z164,Z3878,Z7707,Z164⟩,⟨Z1142,(R (R (R Z5077 u78 78) u84 84) u93 93),Z1142,Z1142⟩,⟨Z2178,(R (R Z5581 u23 23) u87 87),Z2178,Z2178⟩,⟨Z2878,(R (R Z6981 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z363,(R Z4268 u84 84),Z363,Z363⟩,⟨Z1477,(R Z5183 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2322 109),(R Z5752 u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u92 Z3098 92),(R Z7239 u30 30),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4566,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨(R u102 Z1775 102),Z5295,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2528 49),(R Z6170 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3380,Z7403,Z3380,Z3380⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z4795 u84 84),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u102 Z1992 102),(R (R Z5426 u23 23) u87 87),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2734,Z6801,Z2734,Z2734⟩,⟨Z3633,(R (R Z7566 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,Z7614,(R u65 Z28 65)⟩,⟨Z996,Z4839,Z996,Z996⟩,⟨Z2048,Z5500,Z2048,Z2048⟩,⟨(R u102 Z2780 102),Z6858,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u65 Z237 65),Z4044,(R Z7791 u30 30),(R u65 Z237 65)⟩,⟨(R Z1226 u23 23),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2229 107),Z5675,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u26 Z2959 26),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z392,(R (R (R Z4380 u23 23) u87 87) u93 93),Z392,Z392⟩,⟨Z1584,(R (R Z5208 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5782,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4676,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1860,(R (R (R Z5333 u23 23) u84 84) u87 87),Z1860,Z1860⟩,⟨(R u113 Z2602 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3465,Z7439,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R Z7655 u30 30),(R u65 Z63 65)⟩,⟨Z1098,Z4865,Z1098,Z1098⟩,⟨(R u102 Z2079 102),(R (R (R Z5537 u23 23) u87 87) u93 93),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2830,Z6909,Z2830,Z2830⟩⟩,⟨⟨Z285,(R Z4168 u78 78),(R (R Z7839 u64 64) u128 128),Z285⟩,⟨(R Z1304 u90 90),(R (R Z5142 u78 78) u93 93),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2250 43),(R Z5710 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2997 u90 90),(R (R Z7162 u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4470 u93 93),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5249,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2484 u128 128),Z5815,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3232 u64 64),(R Z7335 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z772,Z4728,Z772,Z772⟩,⟨Z1882,(R (R Z5368 u84 84) u93 93),Z1882,Z1882⟩,⟨Z2651,(R Z6722 u30 30),Z2651,Z2651⟩,⟨Z3525,(R (R Z7478 u64 64) u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,Z7679,(R u65 Z115 65)⟩,⟨Z1129,(R (R Z5062 u78 78) u93 93),Z1129,Z1129⟩,⟨Z2095,(R (R Z5568 u23 23) u87 87),Z2095,Z2095⟩,⟨Z2856,Z6942,Z2856,Z2856⟩⟩,⟨⟨(R Z347 u87 87),Z4232,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u92 Z1389 92),(R Z5162 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2309 45),(R Z5738 u93 93),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3047,Z7194,Z3047,Z3047⟩⟩,⟨⟨(R u43 Z531 43),(R Z4534 u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5270,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),Z5871,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3322,(R Z7383 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4774,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1976 102),(R Z5408 u84 84),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2682 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3591,(R Z7531 u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3882,(R (R Z7729 u64 64) u128 128),(R u76 Z172 76)⟩,⟨Z1146,(R (R Z5083 u78 78) u84 84),Z1146,Z1146⟩,⟨Z2202,(R (R Z5585 u23 23) u87 87),Z2202,Z2202⟩,⟨(R Z2887 u128 128),(R Z7001 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z372,(R Z4294 u84 84),Z372,Z372⟩,⟨(R Z1489 u30 30),(R Z5187 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2326 109),Z5757,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3113 45),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4574,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u107 Z1815 107),Z5301,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R Z6236 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3392,Z7409,Z3392,Z3392⟩⟩,⟨⟨Z936,(R (R Z4799 u23 23) u87 87),Z936,Z936⟩,⟨Z1996,(R (R Z5430 u23 23) u87 87),Z1996,Z1996⟩,⟨(R Z2759 u38 38),Z6810,(R Z2759 u38 38),(R Z2759 u38 38)⟩,⟨Z3654,Z7573,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R (R Z7587 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z960,Z4812,Z960,Z960⟩,⟨Z2020,Z5451,Z2020,Z2020⟩,⟨Z2769,(R (R Z6828 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z190 u84 84),(R Z3980 u78 78),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z190 u84 84)⟩,⟨Z1215,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1215,Z1215⟩,⟨(R u43 Z2212 43),(R Z5658 u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2892 u128 128),(R (R (R Z7008 u30 30) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z381,Z4322,Z381,Z381⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z5194 u23 23) u84 84) u87 87),(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u45 Z2332 45),Z5770,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3124 45),(R (R Z7289 u64 64) u128 128),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u76 Z613 76),Z4584,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u107 Z1830 107),Z5307,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3401,Z7419,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R (R Z7629 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1008,Z4848,Z1008,Z1008⟩,⟨Z2057,(R (R Z5522 u23 23) u87 87),Z2057,Z2057⟩,⟨Z2795,(R (R Z6873 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z258,(R (R Z4126 u78 78) u84 84),(R (R Z7807 u64 64) u128 128),Z258⟩,⟨Z1247,(R (R Z5127 u78 78) u93 93),Z1247,Z1247⟩,⟨(R u107 Z2235 107),Z5691,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2973,(R (R Z7106 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z398,(R (R Z4400 u23 23) u87 87),Z398,Z398⟩,⟨Z1605,(R (R (R Z5224 u23 23) u87 87) u93 93),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5788,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3193,(R Z7320 u16 16),Z3193,Z3193⟩⟩,⟨⟨(R Z746 u16 16),Z4696,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1866,(R (R (R Z5339 u23 23) u84 84) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2613 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3495,(R Z7456 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,Z7663,(R u65 Z68 65)⟩,⟨Z1107,Z4887,Z1107,Z1107⟩,⟨Z2084,(R (R Z5542 u23 23) u87 87),Z2084,Z2084⟩,⟨(R Z2838 u87 87),(R Z6919 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z300,(R Z4178 u78 78),(R (R Z7847 u64 64) u128 128),Z300⟩,⟨(R u26 Z1327 26),(R Z5148 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2273 107),(R Z5716 u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3015 43),(R Z7173 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z466,Z4492,Z466,Z466⟩,⟨Z1653,Z5257,Z1653,Z1653⟩,⟨(R u49 Z2495 49),Z5855,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3248,(R (R Z7344 u16 16) u30 30),Z3248,Z3248⟩⟩,⟨⟨(R u76 Z808 76),(R Z4756 u78 78),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1887,(R Z5373 u84 84),Z1887,Z1887⟩,⟨Z2662,Z6740,Z2662,Z2662⟩,⟨Z3551,(R (R Z7487 u64 64) u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R (R Z7686 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1134,(R Z5068 u78 78),Z1134,Z1134⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5574 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2866 u64 64),Z6967,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z352 u87 87),Z4246,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u92 Z1395 92),(R Z5174 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2314 109),(R Z5745 u93 93),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3076 u28 28),Z7223,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4542 u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1756 u38 38),Z5275,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2521 113),(R Z6040 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3353,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4782,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1985 102),(R Z5414 u84 84),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2714 113),Z6788,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3614,(R (R Z7551 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z7601 u30 30),(R u65 Z21 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z4820 u23 23) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2029,(R Z5461 u93 93),Z2029,Z2029⟩,⟨Z2773,(R (R Z6838 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z206 1),Z4004,(R Z7782 u30 30),(R u1 Z206 1)⟩,⟨Z1219,(R Z5099 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2222 43),Z5663,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),Z7032,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z385,Z4346,Z385,Z385⟩,⟨Z1572,(R Z5199 u84 84),Z1572,Z1572⟩,⟨(R u45 Z2339 45),Z5774,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3139 109),(R Z7295 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z628 45),Z4604,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1849,Z5311,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3455,Z7426,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,Z7638,(R u1 Z40 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4856 u93 93),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2067,(R (R Z5528 u23 23) u87 87),Z2067,Z2067⟩,⟨(R Z2812 u23 23),(R (R Z6882 u64 64) u128 128),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7817 u64 64) u128 128),(R Z270 u38 38)⟩,⟨(R Z1251 u87 87),(R Z5133 u78 78),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2241 107),Z5699,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2984,(R Z7119 u30 30),Z2984,Z2984⟩⟩,⟨⟨Z402,(R (R Z4404 u23 23) u87 87),Z402,Z402⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5230 u23 23) u87 87),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R Z2456 u64 64),Z5802,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3205 u128 128),(R Z7325 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z750,Z4708,Z750,Z750⟩,⟨Z1873,(R Z5358 u84 84),Z1873,Z1873⟩,⟨Z2626,(R (R Z6686 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3501,Z7463,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3826,Z7669,Z87⟩,⟨Z1122,Z4900,Z1122,Z1122⟩,⟨(R u102 Z2088 102),(R (R Z5547 u23 23) u87 87),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2843,(R Z6925 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z328,(R (R Z4198 u23 23) u87 87),Z328,Z328⟩,⟨Z1360,(R Z5153 u78 78),Z1360,Z1360⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z5722 u93 93),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u107 Z3033 107),(R Z7180 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z489 76),Z4504,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u92 Z1662 92),(R Z5262 u93 93),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2508 113),Z5860,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3260 u128 128),(R (R Z7363 u16 16) u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z812,(R Z4763 u78 78),Z812,Z812⟩,⟨(R Z1913 u38 38),(R Z5378 u84 84),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2671,(R (R Z6763 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3569,(R Z7503 u30 30),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7703 u30 30),Z141⟩,⟨Z1138,(R Z5072 u78 78),Z1138,Z1138⟩,⟨Z2168,(R (R Z5578 u23 23) u87 87),Z2168,Z2168⟩,⟨Z2872,Z6975,Z2872,Z2872⟩⟩,⟨⟨Z357,(R (R (R Z4258 u23 23) u84 84) u87 87),Z357,Z357⟩,⟨(R u92 (R u76 Z1449 76) 92),(R Z5180 u78 78),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u109 Z2319 109),(R Z5749 u93 93),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u92 Z3087 92),Z7234,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u107 Z558 107),Z4554,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1771,Z5283,Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z6148,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3373,Z7399,Z3373,Z3373⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4788 u84 84) u93 93),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u102 Z1989 102),(R (R (R Z5420 u23 23) u87 87) u93 93),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2725 113),Z6795,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3619,(R (R Z7560 u64 64) u128 128),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,Z7608,(R u65 Z25 65)⟩,⟨Z992,(R (R Z4824 u23 23) u87 87),Z992,Z992⟩,⟨Z2044,Z5478,Z2044,Z2044⟩,⟨(R u102 Z2777 102),(R Z6851 u30 30),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u65 Z227 65),Z4016,(R Z7787 u30 30),(R u65 Z227 65)⟩,⟨(R Z1223 u23 23),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2226 107),Z5669,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2947,(R (R Z7052 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z389,(R (R Z4374 u23 23) u87 87),Z389,Z389⟩,⟨Z1578,(R Z5205 u84 84),Z1578,Z1578⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5779,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3158,(R Z7302 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4620,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1856,(R (R (R Z5328 u23 23) u84 84) u87 87),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R (R Z6490 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3462,(R (R Z7433 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R Z7652 u30 30),(R u1 Z44 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4861,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u102 Z2076 102),(R (R (R Z5532 u23 23) u87 87) u93 93),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2819,(R Z6901 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z276,(R (R Z4148 u78 78) u93 93),Z7834,Z276⟩,⟨(R u26 Z1255 26),(R (R Z5138 u78 78) u93 93),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2245 43),Z5706,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2994 u90 90),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z406,(R (R Z4416 u23 23) u87 87),Z406,Z406⟩,⟨Z1625,(R (R Z5234 u23 23) u87 87),Z1625,Z1625⟩,⟨(R (R Z2460 u16 16) u64 64),Z5811,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3209,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z758,Z4722,Z758,Z758⟩,⟨Z1877,(R (R Z5363 u84 84) u93 93),Z1877,Z1877⟩,⟨Z2647,(R (R Z6708 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3519,(R (R Z7467 u64 64) u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,Z7675,(R u1 Z92 1)⟩,⟨Z1126,(R (R Z5057 u78 78) u84 84),Z1126,Z1126⟩,⟨Z2092,(R (R Z5554 u23 23) u87 87),Z2092,Z2092⟩,⟨Z2850,Z6933,Z2850,Z2850⟩⟩,⟨⟨Z335,(R Z4210 u93 93),Z335,Z335⟩,⟨(R Z1383 u28 28),(R Z5159 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2301 45),(R Z5735 u93 93),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3042 107),Z7188,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4518 u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1675 u128 128),(R Z5266 u93 93),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2512 113),Z5868,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,(R Z7373 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z4770 u23 23) u87 87),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u109 Z1931 109),(R Z5389 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2678 u84 84),(R (R Z6770 u16 16) u30 30),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3578,Z7514,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3879,Z7710,(R Z165 u12 12)⟩,⟨Z1143,(R (R Z5078 u78 78) u84 84),Z1143,Z1143⟩,⟨Z2180,(R (R Z5582 u23 23) u87 87),Z2180,Z2180⟩,⟨Z2879,Z6984,Z2879,Z2879⟩⟩,⟨⟨Z365,(R (R Z4270 u84 84) u93 93),Z365,Z365⟩,⟨Z1484,(R Z5184 u78 78),Z1484,Z1484⟩,⟨(R u109 Z2323 109),Z5754,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u128 128),Z7240,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4568,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1781,Z5297,Z1781,Z1781⟩,⟨(R u49 Z2529 49),(R (R Z6230 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3382,Z7405,Z3382,Z3382⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z4796 u84 84),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u102 Z1993 102),(R (R Z5427 u23 23) u87 87),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2749,Z6803,Z2749,Z2749⟩,⟨Z3635,(R Z7569 u30 30),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z7617 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z999,Z4840,Z999,Z999⟩,⟨Z2049,Z5502,Z2049,Z2049⟩,⟨Z2782,Z6859,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z239 65),Z4046,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1227,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1227,Z1227⟩,⟨(R u107 Z2230 107),Z5677,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u26 Z2962 26),(R Z7073 u30 30),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z393,(R (R Z4382 u23 23) u87 87),Z393,Z393⟩,⟨Z1585,(R Z5211 u93 93),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5783,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7307 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4680,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1861,(R (R (R Z5335 u23 23) u84 84) u87 87),Z1861,Z1861⟩,⟨(R u113 Z2603 113),(R Z6572 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3467,(R (R Z7443 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R Z7656 u30 30),(R u65 Z64 65)⟩,⟨Z1099,Z4866,Z1099,Z1099⟩,⟨Z2080,(R (R (R Z5538 u23 23) u87 87) u93 93),Z2080,Z2080⟩,⟨Z2834,Z6913,Z2834,Z2834⟩⟩,⟨⟨(R u102 Z286 102),(R Z4170 u78 78),(R (R Z7841 u64 64) u128 128),(R u102 Z286 102)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5143 u78 78) u93 93),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2269 107),(R Z5712 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2998 u90 90),Z7165,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4472 u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5252,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2485 u128 128),Z5816,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3234 u64 64),(R Z7338 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z773,Z4732,Z773,Z773⟩,⟨Z1883,(R (R Z5369 u84 84) u93 93),Z1883,Z1883⟩,⟨Z2653,Z6723,Z2653,Z2653⟩,⟨Z3545,Z7480,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R (R Z7681 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1130,(R Z5063 u78 78),Z1130,Z1130⟩,⟨Z2100,(R (R Z5569 u23 23) u87 87),Z2100,Z2100⟩,⟨Z2859,(R (R Z6945 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z348,Z4236,Z348,Z348⟩,⟨(R u92 Z1390 92),(R Z5163 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2310 45),(R Z5740 u93 93),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3052,Z7197,Z3052,Z3052⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4536 u93 93),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5271,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),Z5872,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4775,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1979 102),(R Z5409 u84 84),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u49 Z2687 49),Z6779,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3593,(R Z7534 u30 30),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3883,(R (R Z7732 u64 64) u128 128),(R u76 Z176 76)⟩,⟨Z1147,(R (R Z5084 u78 78) u84 84),Z1147,Z1147⟩,⟨Z2203,(R (R Z5586 u23 23) u87 87),Z2203,Z2203⟩,⟨(R Z2888 u128 128),(R Z7002 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4296 u84 84),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1490 u30 30),(R Z5189 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2327 109),Z5758,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3115 45),Z7270,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4576,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u107 Z1818 107),Z5303,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R Z6244 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3393,(R (R Z7410 u64 64) u128 128),Z3393,Z3393⟩⟩,⟨⟨Z944,(R Z4802 u93 93),Z944,Z944⟩,⟨Z2006,(R Z5443 u93 93),Z2006,Z2006⟩,⟨(R Z2760 u38 38),(R (R Z6817 u64 64) u128 128),(R Z2760 u38 38),(R Z2760 u38 38)⟩,⟨Z3656,Z7574,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R Z7598 u30 30),(R u1 Z18 1)⟩,⟨Z982,(R (R Z4814 u23 23) u87 87),Z982,Z982⟩,⟨Z2021,Z5453,Z2021,Z2021⟩,⟨(R u102 Z2770 102),(R Z6830 u30 30),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z194,Z3984,(R Z7776 u30 30),Z194⟩,⟨Z1216,(R Z5090 u78 78),Z1216,Z1216⟩,⟨(R u43 Z2213 43),(R Z5660 u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),Z7014,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z382,Z4324,Z382,Z382⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5196 u84 84),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 Z2333 45),Z5771,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3125 45),(R (R Z7292 u64 64) u128 128),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z618,Z4586,Z618,Z618⟩,⟨Z1833,Z5308,Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3451,(R (R Z7422 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R (R Z7631 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1042,(R Z4849 u93 93),Z1042,Z1042⟩,⟨Z2058,(R (R Z5525 u23 23) u87 87),Z2058,Z2058⟩,⟨(R Z2809 u23 23),Z6875,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z261,(R (R Z4128 u78 78) u84 84),(R (R Z7811 u64 64) u128 128),Z261⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5128 u78 78),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u107 Z2238 107),Z5693,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2975,(R Z7109 u30 30),Z2975,Z2975⟩⟩,⟨⟨Z399,(R (R Z4401 u23 23) u87 87),Z399,Z399⟩,⟨Z1608,(R (R Z5225 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5796,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3202,(R Z7321 u16 16),Z3202,Z3202⟩⟩,⟨⟨(R Z747 u16 16),Z4700,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1867,(R (R Z5352 u84 84) u93 93),Z1867,Z1867⟩,⟨(R u113 Z2614 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3496,(R Z7457 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,Z7664,(R u65 Z69 65)⟩,⟨Z1108,Z4891,Z1108,Z1108⟩,⟨Z2085,(R (R Z5544 u23 23) u87 87),Z2085,Z2085⟩,⟨(R Z2839 u87 87),(R Z6920 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z305,(R Z4180 u78 78),(R (R Z7848 u64 64) u128 128),Z305⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),(R Z5150 u78 78),(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨(R u107 Z2274 107),(R Z5718 u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3018 43),(R Z7175 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u26 Z469 26),Z4494,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u92 Z1656 92),(R Z5258 u93 93),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2505 49),Z5856,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3252,(R Z7345 u16 16),Z3252,Z3252⟩⟩,⟨⟨(R u76 Z809 76),(R (R Z4757 u78 78) u93 93),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1888,(R Z5375 u84 84),Z1888,Z1888⟩,⟨Z2665,(R (R Z6747 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3563,(R (R Z7488 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R (R Z7687 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1135,(R Z5069 u78 78),Z1135,Z1135⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5575 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,Z6969,Z2867,Z2867⟩⟩,⟨⟨Z353,Z4248,Z353,Z353⟩,⟨Z1412,(R Z5175 u78 78),Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z5746 u93 93),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7226 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4544 u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u102 Z1768 102),Z5276,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2522,(R (R Z6098 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3357,(R Z7395 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4783,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1986 102),(R Z5415 u84 84),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2718 113),Z6790,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3615,Z7552,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z986 u84 84),(R (R Z4821 u23 23) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2032,(R Z5463 u93 93),Z2032,Z2032⟩,⟨(R u102 Z2774 102),(R Z6848 u30 30),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4006 u93 93),(R Z7783 u30 30),(R u65 Z221 65)⟩,⟨Z1220,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1220,Z1220⟩,⟨(R u43 Z2223 43),Z5665,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z386,Z4350,Z386,Z386⟩,⟨Z1573,(R Z5202 u84 84),Z1573,Z1573⟩,⟨(R u109 Z2356 109),Z5775,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3143 109),(R Z7296 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z634 45),Z4608,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1850,Z5312,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3456,Z7429,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,Z7639,(R u1 Z41 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4857 u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2068,(R (R Z5529 u23 23) u87 87),Z2068,Z2068⟩,⟨Z2815,(R (R Z6883 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z271 u38 38),(R Z4142 u78 78),(R (R Z7829 u64 64) u128 128),(R Z271 u38 38)⟩,⟨(R (R Z1252 u84 84) u87 87),(R Z5135 u78 78),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2242,Z5700,Z2242,Z2242⟩,⟨Z2986,(R (R Z7127 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z403,(R (R Z4408 u23 23) u87 87),Z403,Z403⟩,⟨(R Z1621 u93 93),(R (R Z5231 u23 23) u87 87),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2457 u16 16),Z5803,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3206 u128 128),(R Z7327 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z751,Z4712,Z751,Z751⟩,⟨Z1874,(R Z5360 u84 84),Z1874,Z1874⟩,⟨Z2628,(R (R Z6688 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3505,Z7464,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R (R Z7672 u64 64) u128 128),Z88⟩,⟨Z1123,Z4901,Z1123,Z1123⟩,⟨(R u102 Z2089 102),(R (R Z5548 u23 23) u87 87),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2844,(R Z6927 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z330,(R (R Z4200 u23 23) u87 87),Z330,Z330⟩,⟨Z1371,(R Z5154 u78 78),Z1371,Z1371⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z5723 u93 93),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u107 Z3035 107),(R Z7184 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u76 Z500 76),Z4508,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u92 Z1663 92),(R Z5263 u93 93),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2509 113),Z5865,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3261 u128 128),(R (R Z7365 u16 16) u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z813,(R Z4764 u78 78),Z813,Z813⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5379 u84 84),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2675,(R Z6764 u16 16),Z2675,Z2675⟩,⟨Z3570,Z7507,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z160,Z3876,(R (R (R Z7704 u30 30) u64 64) u128 128),Z160⟩,⟨Z1139,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z1139,Z1139⟩,⟨Z2175,(R (R Z5579 u23 23) u87 87),Z2175,Z2175⟩,⟨Z2873,Z6978,Z2873,Z2873⟩⟩,⟨⟨Z359,(R (R (R Z4260 u23 23) u84 84) u87 87),Z359,Z359⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z5181 u78 78),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u109 Z2320 109),(R Z5750 u93 93),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u92 Z3093 92),Z7236,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u76 Z592 76),Z4556,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1772,Z5284,Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R (R Z6166 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3375,Z7400,Z3375,Z3375⟩⟩,⟨⟨Z906,(R Z4789 u84 84),Z906,Z906⟩,⟨(R u102 Z1990 102),(R (R Z5421 u23 23) u87 87),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2726 113),(R Z6797 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3620,(R (R Z7563 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,Z7609,(R u65 Z26 65)⟩,⟨Z993,(R (R Z4825 u23 23) u87 87),Z993,Z993⟩,⟨Z2046,Z5480,Z2046,Z2046⟩,⟨Z2778,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z231 65),Z4032,(R Z7788 u30 30),(R u65 Z231 65)⟩,⟨(R Z1224 u23 23),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2227 107),Z5670,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2952,(R Z7056 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z390,(R (R Z4376 u23 23) u87 87),Z390,Z390⟩,⟨Z1579,(R Z5206 u84 84),Z1579,Z1579⟩,⟨(R u109 Z2361 109),Z5780,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3179 u64 64),(R Z7303 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4673,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1858,(R (R (R (R Z5329 u23 23) u84 84) u87 87) u93 93),Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R (R Z6492 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3463,(R Z7435 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R Z7653 u30 30),(R u1 Z45 1)⟩,⟨Z1095,Z4863,Z1095,Z1095⟩,⟨(R u102 Z2077 102),(R (R (R Z5533 u23 23) u87 87) u93 93),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2821,Z6904,Z2821,Z2821⟩⟩,⟨⟨(R u102 Z277 102),(R Z4150 u78 78),(R (R Z7836 u64 64) u128 128),(R u102 Z277 102)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5139 u78 78) u93 93),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2247 43),Z5707,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2995 u90 90),(R (R Z7151 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z429,(R (R Z4418 u23 23) u87 87),Z429,Z429⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5247 u93 93),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R Z2482 u128 128),Z5813,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3210 u128 128),(R Z7332 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z764,Z4724,Z764,Z764⟩,⟨Z1879,(R (R Z5364 u84 84) u93 93),Z1879,Z1879⟩,⟨Z2648,(R (R Z6712 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3521,(R (R Z7473 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R (R Z7677 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1127,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1127,Z1127⟩,⟨Z2093,(R (R Z5558 u23 23) u87 87),Z2093,Z2093⟩,⟨Z2852,Z6934,Z2852,Z2852⟩⟩,⟨⟨Z341,Z4216,Z341,Z341⟩,⟨(R u92 Z1387 92),(R Z5160 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2306 45),(R Z5736 u93 93),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3044 107),Z7190,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4520 u93 93),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5267 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),Z5869,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3319,(R Z7375 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z823,Z4772,Z823,Z823⟩,⟨(R u102 Z1970 102),(R Z5405 u84 84),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2679 u84 84),(R Z6771 u16 16),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3579,Z7517,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3880,(R (R Z7711 u64 64) u128 128),(R Z166 u12 12)⟩,⟨Z1144,(R (R Z5079 u78 78) u84 84),Z1144,Z1144⟩,⟨Z2197,(R (R Z5583 u23 23) u87 87),Z2197,Z2197⟩,⟨Z2882,Z6988,Z2882,Z2882⟩⟩,⟨⟨Z366,(R (R Z4272 u84 84) u93 93),Z366,Z366⟩,⟨(R Z1487 u30 30),(R Z5185 u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2324 109),Z5755,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,(R (R Z7247 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z602 76),Z4570,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1784,Z5298,Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3388,Z7406,Z3388,Z3388⟩⟩,⟨⟨(R Z932 u84 84),(R Z4797 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u102 Z1994 102),(R (R Z5428 u23 23) u87 87),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2756,(R (R Z6805 u64 64) u128 128),Z2756,Z2756⟩,⟨Z3639,Z7570,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z7622 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1001,Z4844,Z1001,Z1001⟩,⟨Z2054,Z5503,Z2054,Z2054⟩,⟨Z2787,Z6861,Z2787,Z2787⟩⟩,⟨⟨Z244,Z4048,(R (R (R Z7795 u30 30) u64 64) u128 128),Z244⟩,⟨Z1241,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1241,Z1241⟩,⟨(R u107 Z2232 107),Z5678,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2963,(R (R Z7081 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z394,(R (R Z4384 u23 23) u87 87),Z394,Z394⟩,⟨Z1588,Z5219,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5785,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7311 u16 16) u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z696 u30 30),Z4684,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1862,(R (R (R Z5336 u23 23) u84 84) u87 87),Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3488,(R Z7453 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1101,Z4867,Z1101,Z1101⟩,⟨Z2081,(R (R (R Z5539 u23 23) u87 87) u93 93),Z2081,Z2081⟩,⟨(R Z2835 u87 87),(R (R Z6916 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4172 u78 78),(R (R Z7842 u64 64) u128 128),(R u102 Z289 102)⟩,⟨(R u26 Z1315 26),(R (R Z5144 u78 78) u93 93),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2270 107),(R Z5713 u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2999,(R (R Z7166 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z449 65),Z4474,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5253,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R Z2486 u128 128),Z5839,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3235 u64 64),(R Z7339 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z774,(R Z4751 u78 78),Z774,Z774⟩,⟨Z1884,(R (R Z5370 u84 84) u93 93),Z1884,Z1884⟩,⟨Z2654,(R (R Z6730 u64 64) u128 128),Z2654,Z2654⟩,⟨Z3546,Z7481,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,Z7682,(R u65 Z117 65)⟩,⟨Z1131,(R Z5064 u78 78),Z1131,Z1131⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5570 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2862 u64 64),Z6959,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z349 u87 87),Z4240,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 Z1391 92),(R Z5164 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2311 45),(R Z5741 u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3073 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4538 u93 93),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5272,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3327,(R Z7390 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4777,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1980 102),(R Z5410 u84 84),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u49 Z2688 49),Z6781,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3595,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3884,(R Z7770 u30 30),(R u76 Z178 76)⟩,⟨Z1201,(R (R Z5085 u78 78) u84 84),Z1201,Z1201⟩,⟨Z2204,(R Z5653 u93 93),Z2204,Z2204⟩,⟨Z2889,(R Z7003 u30 30),Z2889,Z2889⟩⟩,⟨⟨(R Z378 u16 16),(R Z4299 u84 84),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1492,(R Z5190 u78 78),Z1492,Z1492⟩,⟨(R u109 Z2328 109),Z5760,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3117 45),(R (R Z7271 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4578,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u107 Z1819 107),Z5304,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z6248 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3395,Z7411,Z3395,Z3395⟩⟩,⟨⟨Z945,Z4806,Z945,Z945⟩,⟨Z2012,Z5448,Z2012,Z2012⟩,⟨Z2762,(R Z6820 u30 30),Z2762,Z2762⟩,⟨Z3658,Z7576,Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35337 ok35337)
