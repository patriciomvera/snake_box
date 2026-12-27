import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s28963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 6936777503711955402790) (lf 57349)) (node (lf 90068884532267570048622626) (lf 10201022488) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729796874309) (lf 1004399483054063624) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1044939574134423564) (lf 15906709733) (lf 15906709733))) (node (node (lf 900799099506311300) (lf 900827138058944536) (lf 7231952435987167510576) (lf 900799099506311300)) (node (lf 62125695688745) (lf 116558836432926) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858267791) (lf 950357389721616432) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823949) (lf 6789149498030877360148) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10134659219) (lf 918841539252813888) (lf 8707908139066776682552) (lf 10134659219)) (node (lf 105015777091751) (lf 116553870164014) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 7010501413119470108680) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 107763548586026) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 9664004112) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 1144046255204073530) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056415) (lf 13153894412) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 8707610890496253411364) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3408225) (lf 8781695105466144456742) (lf 1335443)) (node (lf 59927477723179) (lf 8855364980474223640600) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107668906181) (lf 116012436029452) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 97866064740366) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797105876965343236) (lf 918841536971112478) (lf 8707800048277673082928) (lf 9887797105876965343236)) (node (lf 131954281685164) (lf 12214255656) (lf 131954281685164) (lf 131954281685164)) (node (lf 53331750412361) (lf 1098994319501459506) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 6936777493816350752788) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 13423108168) (lf 8707908142365311565886) (lf 1237015)) (node (lf 3825655849) (lf 1008918473160097838) (lf 3825655849) (lf 3825655849)) (node (lf 974919) (lf 6789194527430081380360) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 101167015591986) (lf 16577880247) (lf 16577880247))) (node (node (lf 352291) (lf 7527136352371890192400) (lf 352291) (lf 352291)) (node (lf 35738356228145) (lf 8265096213702441074752) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832804045) (lf 1062939679260966924) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 7010555471708161441828) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3342701) (lf 8781451913285289263146) (lf 11074183301)) (node (lf 130303739125925) (lf 819741997224280094) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 14966833214) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960348811304) (lf 7674638246268285353998) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 113810124972175) (lf 13087637548) (lf 7010609522600271380530) (lf 113810124972175)) (node (lf 3825623061) (lf 927853678659469352) (lf 3825623061) (lf 3825623061)) (node (lf 114912858317001) (lf 1062977069569114216) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856716849) (lf 9002947938064399990804) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330428896601853558792) (lf 1080987068958376032) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064487979) (lf 1144014369366425654) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798002143725928598) (lf 8560145008904202862600) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833403) (lf 107764756545596) (lf 8523833403) (lf 8523833403))) (node (node (lf 88859811084653856798556166) (lf 113259361976336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 869299194305118384) (lf 113263120072776) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585320401457315920) (lf 1044928579017981964) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195179) (lf 7674674287159932289060) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3539327) (lf 7674728333653995716650) (lf 1122313)) (node (lf 61026184060967) (lf 7527136360068471586846) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 1004417077119418404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 101165002326036) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175837705) (lf 1597486) (lf 8707709980683172020280) (lf 26939175837705)) (node (lf 7852236821) (lf 105564659515436) (lf 7852236821) (lf 7852236821)) (node (lf 132506252353681) (lf 90169080578056) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194289) (lf 134151425392676) (lf 16175194289) (lf 16175194289))) (node (node (lf 972878684850651272) (lf 83572547584016) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35738356244511) (lf 12885426234) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564270233) (lf 738671705165299724) (lf 14564270233) (lf 14564270233)) (node (lf 2089185) (lf 127557308317776) (lf 2089185) (lf 2089185))) (node (node (lf 57727112241161) (lf 86871619387416) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 131955220676686) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1044932977064558604) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 9002947946860493013028) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 7231952430489609371686) (lf 1106053)) (node (lf 1053936882281627786) (lf 8265006119719660945432) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 1098994316682887176) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 936856480001851404) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 1080971123154092056) (lf 8781478938181588418608) (lf 1138699)) (node (lf 35737416605713) (lf 139648580960286) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405532717199) (lf 1004406082808283184) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994218402152652) (lf 7010528441314304147476) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7748434236364146507923) (lf 12885426211) (lf 9003074058645175894072) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 918839882200645678) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 6789149491433807593480) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852679253) (lf 130853293113386) (lf 7852679253) (lf 7852679253))) (node (node (lf 10551960982613777367054) (lf 79168729890832) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117047) (lf 8265042170506912530496) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728667) (lf 15972810764) (lf 1728667) (lf 1728667)) (node (lf 3293455) (lf 6789167521225479897124) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3514795) (lf 6789194546121779052586) (lf 872488965)) (node (lf 59926672416805) (lf 123155503644696) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 950356287928270862) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 114358739402766) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121270329483268) (lf 13087522846) (lf 8781695110963702595632) (lf 9887797121270329483268)) (node (lf 1466419) (lf 123151745237032) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 1062965522885083192) (lf 53331750412305) (lf 53331750412305)) (node (lf 9372026984762366017742) (lf 6936804515414115024916) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893331) (lf 1008918479804039244) (lf 9003083069142965534782) (lf 10268893331)) (node (lf 31339772715033) (lf 13825065006) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777875) (lf 8560081958509419560968) (lf 1777875) (lf 1777875)) (node (lf 2023669) (lf 114361155321906) (lf 2023669) (lf 2023669))) (node (node (lf 1466531) (lf 105562780467216) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 9371954901322555981888) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778319) (lf 828753594659684364) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 8707655926492527198244) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 7231952432688632627242) (lf 2617319431)) (node (lf 130304812916909) (lf 10603577374) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551710789) (lf 15839420524) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145189) (lf 7674674275065304383502) (lf 16175145189) (lf 16175145189))) (node (node (lf 7600770206283894702214) (lf 13086703662) (lf 8707718984583891894322) (lf 7600770206283894702214)) (node (lf 7852236851) (lf 1008919572671741992) (lf 7852236851) (lf 7852236851)) (node (lf 123709085573321) (lf 1071986467847127148) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 9003074038853966594068) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330573028832560971784) (lf 16107462768) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94905178124558541550665754) (lf 112162400469046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 8707908112678497615880) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 130854501072956) (lf 2089087) (lf 2089087))) (node (node (lf 126456052375714) (lf 123154966773776) (lf 126456052375714) (lf 126456052375714)) (node (lf 1630403) (lf 131954818023496) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 828759092217905164) (lf 876645) (lf 876645)) (node (lf 3178801) (lf 9002839860469435924516) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926082057) (lf 900827137522073616) (lf 9003074050948594499626) (lf 40134926082057)) (node (lf 25841409253391) (lf 105563719991326) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 1062972118612672548) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15772246187) (lf 127553281785876) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605750796) (lf 1008913531129298998) (lf 8560145035292481929272) (lf 10035389090457605750796)) (node (lf 1499191) (lf 8855364991469339918380) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966672) (lf 97865662087176) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057856689) (lf 101166210285606) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269907) (lf 711647909854298128) (lf 1269907) (lf 1269907)) (node (lf 69823350956087) (lf 1080973869248479290) (lf 69823350956087) (lf 69823350956087)) (node (lf 761883) (lf 855765297221763084) (lf 761883) (lf 761883)) (node (lf 1974465) (lf 129757942218856) (lf 1974465) (lf 1974465))) (node (node (lf 31338833158153) (lf 864774695634141208) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 131955623329876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 846777889042399244) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 6567806593440074252326) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 8781478932684030279718) (lf 1597573)) (node (lf 26941055131685) (lf 7600959361861928157208) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 122606955347980) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 1044949469739221004) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403045515) (lf 1144021517937393688) (lf 8560136023695180660784) (lf 10403045515)) (node (lf 62126769446953) (lf 105557411610664) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125297806) (lf 1044957720908464176) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994217999302828) (lf 6789194534027151147028) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10268876947) (lf 1144019869408149568) (lf 7674728343549600366652) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 12885426222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 8781397851398063046664) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 103365904662576) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 9664053264) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650863194294) (lf 8265060184905422045248) (lf 139650863194294) (lf 139650863194294)) (node (lf 9224371956932425629850) (lf 792723697592205324) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522833) (lf 7674611236765148987428) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 8560081977201117233194) (lf 2483134469)) (node (lf 33538124849165) (lf 819741997224230942) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262138234951729288) (lf 1004407180440879124) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 6789140487533087719438) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789811215) (lf 13086605352) (lf 9003083061446384140336) (lf 43432789811215)) (node (lf 7718002739) (lf 927847081589604392) (lf 7718002739) (lf 7718002739)) (node (lf 44535388905489) (lf 1044957721847988286) (lf 44535388905489) (lf 44535388905489)) (node (lf 1144046262788341966) (lf 8707691946493453205524) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10671546515) (lf 1144026468625399884) (lf 8781713142954398154832) (lf 10671546515)) (node (lf 35737953443865) (lf 15033172014) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728711) (lf 7674674271766769500168) (lf 1728711) (lf 1728711)) (node (lf 2007257) (lf 104465953177656) (lf 2007257) (lf 2007257))) (node (node (lf 94569074278532) (lf 109960827043856) (lf 94569074278532) (lf 94569074278532)) (node (lf 106115691421881) (lf 7600977402648716738632) (lf 106115691421881) (lf 106115691421881)) (node (lf 1827023) (lf 1098969576328445964) (lf 1827023) (lf 1827023)) (node (lf 3326245) (lf 6936777502612443775012) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 9002839863767970807850) (lf 11208302727)) (node (lf 1062952877965025450) (lf 100066161770526) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 59928551661581) (lf 950356289404665892) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461640) (lf 7674701296663068655630) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 927828394254614662) (lf 109964249595950) (lf 9002947954557074407474) (lf 927828394254614662)) (node (lf 4094107685) (lf 14227767336) (lf 4094107685) (lf 4094107685)) (node (lf 132505178595473) (lf 855758700151930888) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107241) (lf 97867541135396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094446217) (lf 17047249022) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026797) (lf 131953610063926) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272277) (lf 9529573388) (lf 15101272277) (lf 15101272277)) (node (lf 14093884494345342271550) (lf 127556100358206) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 31338833174565) (lf 139647641436176) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 116561923440716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 936845484885409804) (lf 1925349) (lf 1925349)) (node (lf 3375413) (lf 9002857874867945439268) (lf 3375413) (lf 3375413)))) (node (node (node (lf 110510650499207) (lf 10939924496) (lf 7231925414389403238448) (lf 110510650499207)) (node (lf 61026049810447) (lf 8265042151815214858270) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 1099000915631702052) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148749317144620) (lf 6567779561946705330196) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114908697059465) (lf 1144021519950659638) (lf 7674728341350577111096) (lf 114908697059465)) (node (lf 93694038668630720082395158) (lf 131952938975276) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942163) (lf 107761266884616) (lf 942163) (lf 942163)) (node (lf 16175145169) (lf 127554489745446) (lf 16175145169) (lf 16175145169))) (node (node (lf 12684845205) (lf 9371657637358869921808) (lf 12684845205) (lf 12684845205)) (node (lf 34638576148527) (lf 1080977167783411770) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007643) (lf 11006148620) (lf 1007643) (lf 1007643)) (node (lf 3252619) (lf 134156257230956) (lf 3252619) (lf 3252619))) (node (node (lf 57728186064937) (lf 94568200896536) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893181639) (lf 139654083887216) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 1044936275599491084) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 6567833615037838524454) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 8560172046994641551398) (lf 1597575)) (node (lf 33538124898341) (lf 7600977376260437671960) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147913) (lf 116011093688332) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 1099008059235991564) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 878301993499017246) (lf 8781505959779352690736) (lf 13624500363)) (node (lf 106114751766673) (lf 139646432821288) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535523156041) (lf 950363986925699122) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856700463) (lf 8707655917696434176020) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295441557) (lf 927851487487967304) (lf 7674728344649111994430) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 1008916274136809518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729159) (lf 7010528434717234380808) (lf 729159) (lf 729159)) (node (lf 2089207) (lf 127555160834096) (lf 2089207) (lf 2089207))) (node (node (lf 999903581552427150) (lf 9371765723749927010320) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139650796011678) (lf 8265069192104676802624) (lf 139650796011678) (lf 139650796011678)) (node (lf 6241820749) (lf 855774093314916364) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 9002776810074652622884) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 6936777505910978658346) (lf 4630814725)) (node (lf 97318390292645) (lf 1080950779504033822) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 14161412144) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960349040712) (lf 7674611224670521081870) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87420906365067) (lf 123156241842216) (lf 7674674294856513683506) (lf 87420906365067)) (node (lf 1089971177395601554) (lf 1144019866924613672) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192777) (lf 1099000917376532542) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 9002857866071852417044) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159239) (lf 1080980471888609364) (lf 12282159239) (lf 12282159239)) (node (lf 12953526425) (lf 17046683694) (lf 12953526425) (lf 12953526425)) (node (lf 1826967) (lf 7674692286165279014920) (lf 1826967) (lf 1826967)) (node (lf 1908921) (lf 129754720993336) (lf 1908921) (lf 1908921))) (node (node (lf 1026915284114751620) (lf 112159850332176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575601) (lf 112163608428616) (lf 12953575601) (lf 12953575601)) (node (lf 12986944728738600517712) (lf 846770192460890124) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 8781451909986754379812) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 8707709972986590625834) (lf 13355835527)) (node (lf 34637904994347) (lf 954849988058759198) (lf 34637904994347) (lf 34637904994347)) (node (lf 121510062301381) (lf 950360687451242532) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 90169885884436) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898509) (lf 123156241842222) (lf 8781713126461723738162) (lf 44531361898509)) (node (lf 7852204069) (lf 17046683688) (lf 7852204069) (lf 7852204069)) (node (lf 132505178579089) (lf 6936615357632695353352) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194345) (lf 107763145932836) (lf 16175194345) (lf 16175194345))) (node (node (lf 972861642219094152) (lf 7379382255796850196496) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12886450348) (lf 927847081589604410) (lf 12886450348) (lf 12886450348)) (node (lf 15101272265) (lf 846754799297871884) (lf 15101272265) (lf 15101272265)) (node (lf 17114718399) (lf 114362363281476) (lf 17114718399) (lf 17114718399))) (node (node (lf 26940786663433) (lf 7379409281792660979736) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713432342661) (lf 139651667968076) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 828760191729549324) (lf 1925351) (lf 1925351)) (node (lf 3408183) (lf 8781532974780047196196) (lf 3408183) (lf 3408183)))) (node (node (node (lf 110511187370117) (lf 878296495538143256) (lf 8781451916583824146480) (lf 110511187370117)) (node (lf 26941189365777) (lf 112160789856286) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644899552838074382) (lf 1044957720237375526) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429734148748914294828) (lf 7674584206371291693076) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 114358941237384) (lf 1597498) (lf 8560226100085774745656) (lf 114358941237384)) (node (lf 105015777091763) (lf 900819985864507438) (lf 105015777091763) (lf 105015777091763)) (node (lf 1990867) (lf 134149546344456) (lf 1990867) (lf 1990867)) (node (lf 8892402629997261095088) (lf 97867943788586) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 120958896783508) (lf 900799095143464976) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216705583) (lf 1080987063388209210) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810635) (lf 11945787404) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 7010510435711887654948) (lf 3211529) (lf 3211529))) (node (node (lf 1400875) (lf 8264961083723387158552) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 950349690455752712) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 936852081955274764) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 8560081975002093977638) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3375433) (lf 8560090982201348735014) (lf 90117)) (node (lf 90068884478223274941366282) (lf 7527136356769936703512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 1004403881100640264) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 1062953972912341004) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803497552822404) (lf 918841536568459288) (lf 7674674293757002055728) (lf 900803497552822404)) (node (lf 35737416622097) (lf 123155906297886) (lf 35737416622097) (lf 35737416622097)) (node (lf 131405666967695) (lf 950360688256548912) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 7010510426915794632724) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013707411) (lf 954870336271843392) (lf 8781695115361749106744) (lf 12013707411)) (node (lf 105015777091735) (lf 123151745237038) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762089264516544363790356) (lf 8560027915313891016712) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315699) (lf 114360618450986) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960965571011592206) (lf 7527046280379342618640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216607263) (lf 17046683706) (lf 69823216607263) (lf 69823216607263)) (node (lf 1826971) (lf 13959299084) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 8781397866791225835556) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3440993) (lf 9003056034351061729318) (lf 1597587)) (node (lf 59926403964941) (lf 113259898847256) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502109321) (lf 127557509644300) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 101164599672846) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017446539126980612) (lf 1008913529518686238) (lf 8781587024572645507120) (lf 81000834017446539126980612)) (node (lf 131953275011216) (lf 1144014369366392872) (lf 131953275011216) (lf 131953275011216)) (node (lf 62127843434569) (lf 1099000916571226162) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735759) (lf 7674647256766074994708) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080579607) (lf 13423370312) (lf 8781695118660283990078) (lf 2080579607)) (node (lf 3825655833) (lf 13690830894) (lf 3825655833) (lf 3825655833)) (node (lf 581655) (lf 6936768480020026228744) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 103366038880306) (lf 17114783975) (lf 17114783975))) (node (node (lf 1351843) (lf 7600923328666862616592) (lf 1351843) (lf 1351843)) (node (lf 35738222010417) (lf 116561118134336) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810645) (lf 1071946878649925644) (lf 1810645) (lf 1810645)) (node (lf 3473695) (lf 7231916400593078714404) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 9002812842170206535722) (lf 13221666949)) (node (lf 130304812884139) (lf 86865311285278) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772246155) (lf 14161576004) (lf 15772246155) (lf 15772246155)) (node (lf 13282160193960214593576) (lf 8781442890692871716878) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 113810124955787) (lf 100066497314862) (lf 8560136024794692288562) (lf 113810124955787)) (node (lf 7852204083) (lf 1008918473160097832) (lf 7852204083) (lf 7852204083)) (node (lf 123709085573325) (lf 1071984268823871592) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722695761) (lf 8707908119275567382548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573011789929414664) (lf 15033720928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 105565330604086) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 8707718961494147710984) (lf 1777753) (lf 1777753)) (node (lf 17114816755) (lf 114361826410556) (lf 17114816755) (lf 17114816755))) (node (node (lf 88859811120682653817520134) (lf 9371873810140984098832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 116561655005256) (lf 565315) (lf 565315)) (node (lf 15101272273) (lf 1062942977795899404) (lf 15101272273) (lf 15101272273)) (node (lf 3244331) (lf 8560118002699601379364) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 107212047761424) (lf 8560172049193664806954) (lf 22541666230281)) (node (lf 61027123601455) (lf 7600923336363444011038) (lf 61027123601455) (lf 61027123601455)) (node (lf 990906280989769924) (lf 1044951123033391140) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040943819) (lf 103364025614356) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 139651063988270) (lf 9002857885863061717048) (lf 44531361882121)) (node (lf 7852040213) (lf 7527172396562072010796) (lf 7852040213) (lf 7852040213)) (node (lf 8855446076609906966728) (lf 91268592222216) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507191877809) (lf 93469628776486) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 711647908646338576) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 1144019866924613690) (lf 69823350956091) (lf 69823350956091)) (node (lf 1777817) (lf 792714901499052044) (lf 1777817) (lf 1777817)) (node (lf 2089153) (lf 129756331606096) (lf 2089153) (lf 2089153))) (node (node (lf 31339370061861) (lf 83565971046424) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172896167502018) (lf 139651802185806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 1062947375842476044) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 8781695104366632828964) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 7674674288259443916838) (lf 1138821)) (node (lf 1053936882281627786) (lf 8855301930079440338968) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877768) (lf 1728524) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 1044942872669356044) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 10939990040) (lf 9002839867066505691184) (lf 1006739467)) (node (lf 62126769446957) (lf 11543085096) (lf 62126769446957) (lf 62126769446957)) (node (lf 131405532684431) (lf 950363986791481392) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218402152620) (lf 8707628896098669903892) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 12886237248) (lf 9003083065844430651448) (lf 1220629)) (node (lf 105015642841255) (lf 927847081589604398) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704738771093) (lf 7010510420318724866056) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662549) (lf 134151828045866) (lf 16443662549) (lf 16443662549))) (node (node (lf 86441664369572064459407374) (lf 864770297587679248) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117023) (lf 8855337980866691924032) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056395) (lf 16375513100) (lf 2056395) (lf 2056395)) (node (lf 3375377) (lf 6936741473815424745508) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 6936768498711723900970) (lf 2483101701)) (node (lf 33538393350157) (lf 131951596797976) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 1004407180038225934) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 127552879132686) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 1144003926154002462) (lf 9003056039848619868208) (lf 1171471)) (node (lf 3959873587) (lf 475176) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434513) (lf 1062972119954849848) (lf 62127843434513) (lf 62127843434513)) (node (lf 1144046262788374758) (lf 7010591491709087449108) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671562903) (lf 1080976073842098252) (lf 8707908152260916215888) (lf 10671562903)) (node (lf 4362543145) (lf 1080980466318344238) (lf 4362543145) (lf 4362543145)) (node (lf 1777863) (lf 8781442887394336833544) (lf 1777863) (lf 1777863)) (node (lf 2023657) (lf 127555295051826) (lf 2023657) (lf 2023657))) (node (node (lf 1351717) (lf 7527172381168909221904) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 131954281152576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1040479) (lf 882796790993436684) (lf 1040479) (lf 1040479)) (node (lf 3195173) (lf 8781442902787499622436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 7674674290458467172394) (lf 2617368583)) (node (lf 130304812884133) (lf 1144001175226794014) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 15973638254) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 8707691943194918322190) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927820697673220230) (lf 105564055535662) (lf 8560172053591711318066) (lf 927820697673220230)) (node (lf 3422855189) (lf 13825065000) (lf 3422855189) (lf 3422855189)) (node (lf 132505178595529) (lf 9126903816) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510795824) (lf 91270471270436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84122774184073) (lf 16107724912) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550600218) (lf 113261912113206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288969) (lf 8781695088973470040072) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529118) (lf 134153036005436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 126455045701766) (lf 9371954874934276915216) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663171) (lf 139651399532616) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 846773490995822604) (lf 876647) (lf 876647)) (node (lf 3211569) (lf 7010609514903689986084) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605864921497911300) (lf 918841536031588368) (lf 9003083058147849257002) (lf 79791760605864921497911300)) (node (lf 61026049810471) (lf 9371810767442782191646) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472298815684) (lf 1071972720797663268) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9224444023324234301610) (lf 129752305074196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605750792) (lf 12215148598) (lf 8707718987882426777656) (lf 10035389090457605750792)) (node (lf 34638441930803) (lf 113261241024556) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609906933904) (lf 101164197019656) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175177937) (lf 104464745218086) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269899) (lf 7084261372214724771856) (lf 1269899) (lf 1269899)) (node (lf 35738356146207) (lf 13422362682) (lf 35738356146207) (lf 35738356146207)) (node (lf 778267) (lf 882786895388639244) (lf 778267) (lf 778267)) (node (lf 1843393) (lf 130857453863016) (lf 1843393) (lf 1843393))) (node (node (lf 57728185999397) (lf 918817891967893528) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 139652204838996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 855785088431357964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 6789167522324991524902) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 9002839861568947552294) (lf 1138823)) (node (lf 33538393350187) (lf 8265042148516679974936) (lf 33538393350187) (lf 33538393350187)) (node (lf 110514274869385) (lf 116010288283660) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 1098992666072973324) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 878296495940796446) (lf 8707709976285125509168) (lf 11476787339)) (node (lf 62125695639569) (lf 123151745138728) (lf 62125695639569) (lf 62125695639569)) (node (lf 8781650092566125265038) (lf 1062965522348212272) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 7010555462912068419604) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 1144021520621748288) (lf 8560172059089269456956) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 1144019866924613678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 6494019600652427411464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986896951) (lf 104465416306736) (lf 7986896951) (lf 7986896951))) (node (node (lf 999886538786652302) (lf 1143993478645399568) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1144019871287656606) (lf 8855355995265201438784) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810525) (lf 801730896981164044) (lf 1810525) (lf 1810525)) (node (lf 3358995) (lf 8560054952304818077732) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 8707655929791062081578) (lf 4630618117)) (node (lf 59927477723173) (lf 864777994169024542) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769480) (lf 14161313828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 6789149494732342476814) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 107214597963816) (lf 6936804531906789441586) (lf 43433863553039)) (node (lf 63225610002451) (lf 1008911876090232872) (lf 63225610002451) (lf 63225610002451)) (node (lf 62128917192781) (lf 1071972722542493758) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144045712696983758) (lf 8781478922788425629716) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12282159251) (lf 13825761358) (lf 8781713156148537688168) (lf 12282159251)) (node (lf 106115288719513) (lf 1144037459110920238) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023635) (lf 8560117987306438590472) (lf 2023635) (lf 2023635)) (node (lf 2007225) (lf 107764488110136) (lf 2007225) (lf 2007225))) (node (node (lf 125355869642914) (lf 7600977371862391160848) (lf 125355869642914) (lf 125355869642914)) (node (lf 106115691421873) (lf 7822338331533634011208) (lf 106115691421873) (lf 106115691421873)) (node (lf 2089183) (lf 792726996127137804) (lf 2089183) (lf 2089183)) (node (lf 3162407) (lf 7674647265562168016932) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 7231970447087142141994) (lf 13355786375)) (node (lf 1062952877763674276) (lf 9371765731446508404766) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724082885) (lf 1004399484933111844) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 8781505941087655018510) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 112163272884270) (lf 8707908135768241799218) (lf 1187857)) (node (lf 4094107669) (lf 1080987063388209192) (lf 4094107669) (lf 4094107669)) (node (lf 123709085556937) (lf 936823494652559368) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194349) (lf 101166076067876) (lf 16175194349) (lf 16175194349))) (node (node (lf 119307280490633) (lf 684626311284719632) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094124077) (lf 139650191573046) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 765690004797243404) (lf 14564368585) (lf 14564368585)) (node (lf 115457101795695841518534718) (lf 129755123646526) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 22542605918217) (lf 711652306692849688) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 8855446073854818779212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 1044931877552914444) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 7674701308757696561188) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110511187370119) (lf 13087408144) (lf 7674647272159237783600) (lf 110511187370119)) (node (lf 61026049777679) (lf 8855337962174994251806) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 1004399485067329574) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016382146554406048989228) (lf 6789140490831622602772) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114910844559503) (lf 105564055535674) (lf 8560172056890246201400) (lf 114910844559503)) (node (lf 93696104730989123407855654) (lf 9372026947921477763116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679955) (lf 114358336749576) (lf 679955) (lf 679955)) (node (lf 16175145137) (lf 129753513033766) (lf 16175145137) (lf 16175145137))) (node (node (lf 14832607381) (lf 79167924535312) (lf 14832607381) (lf 14832607381)) (node (lf 34638576148511) (lf 13825065018) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608356753915930) (lf 11140382732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293443) (lf 6272640672762163413028) (lf 3293443) (lf 3293443))) (node (node (lf 57727649128457) (lf 864774695634190360) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503794375) (lf 116007603634184) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 1062950674377408524) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 6789194543922755797030) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 8781532975879558823974) (lf 1204363)) (node (lf 24741897609229) (lf 8265060162915189489688) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 122608163454988) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 6789068429939049660430) (lf 7047274535) (lf 7047274535))) (node (node (lf 909820593553129611) (lf 864780749256523806) (lf 9002866888664269963312) (lf 909820593553129611)) (node (lf 132503030833297) (lf 100059450884136) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412365) (lf 1004407182454145074) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438094895) (lf 8781442893991406600212) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108257235077) (lf 954873085252239432) (lf 8560172060188781084734) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 1080973869248479278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 7674611221371986198536) (lf 974937) (lf 974937)) (node (lf 2023655) (lf 129754184122416) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140077751713934) (lf 900799095143612432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 8855365002464456196160) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 882795691481792524) (lf 15101305045) (lf 15101305045)) (node (lf 3522841) (lf 6567833613938326896676) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 7674647268860702900266) (lf 10000343173)) (node (lf 103915728511147) (lf 10603528222) (lf 103915728511147) (lf 103915728511147)) (node (lf 15772262603) (lf 14161477688) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040680) (lf 8781415869095107444750) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 113809185431691) (lf 1335336) (lf 8560118010396182773810) (lf 113809185431691)) (node (lf 133052920774802) (lf 918844280247222312) (lf 133052920774802) (lf 133052920774802)) (node (lf 53331750363153) (lf 950373883738456132) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946225) (lf 7231979442191768993812) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6715326495144419672198) (lf 14228414548) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532897432) (lf 864791188308705334) (lf 105565532897432) (lf 105565532897432)) (node (lf 2023623) (lf 8560136001704948105224) (lf 2023623) (lf 2023623)) (node (lf 1777849) (lf 130854232637496) (lf 1777849) (lf 1777849))) (node (node (lf 1368103) (lf 9371864802941729341456) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 9371864833728054919240) (lf 12953559225) (lf 12953559225)) (node (lf 12986944728738600517712) (lf 855777391849848844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 9002812838871671652388) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 8560145027595900534826) (lf 11208417415)) (node (lf 26941189349391) (lf 1080950779504181278) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 1004403882979688484) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 93468420816916) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854089) (lf 123158389325870) (lf 9003074055346641010738) (lf 26939175854089)) (node (lf 7852204053) (lf 11543101484) (lf 7852204053) (lf 7852204053)) (node (lf 132506252353737) (lf 7010402333927667777544) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 114360215797796) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972878684850667668) (lf 7526956208386795044880) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 954868679756480570) (lf 1564735) (lf 1564735)) (node (lf 1843417) (lf 855761998686830604) (lf 1843417) (lf 1843417)) (node (lf 140204578824383) (lf 127556503011396) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727649128487) (lf 7526983234382605828120) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 116562057658446) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 846774590507466764) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 9002893903664964468772) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110511187435657) (lf 107212584632344) (lf 9002812845468741419056) (lf 110511187435657)) (node (lf 62125695688749) (lf 8265069173412979130398) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967755) (lf 1004399485335765034) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873101) (lf 8707601874500905631764) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114361021636750) (lf 139648916504634) (lf 8707800052675719594040) (lf 114361021636750)) (node (lf 101717107957927) (lf 927841584031383598) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 6125057697579801018376) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 101166478721066) (lf 16577896691) (lf 16577896691))) (node (node (lf 14765490330) (lf 918813493921382416) (lf 14765490330) (lf 14765490330)) (node (lf 69823216705567) (lf 15033172026) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056413) (lf 12348489740) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 7231871364596804927524) (lf 3293449) (lf 3293449))) (node (node (lf 32438747504683) (lf 100065759117336) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503777927) (lf 1004392885984198664) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 1044938474622779404) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 8781442903887011250214) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3408201) (lf 8781451911086266007590) (lf 90119)) (node (lf 94569476931722) (lf 7600923333064909127704) (lf 94569476931722) (lf 94569476931722)) (node (lf 57729259970569) (lf 1044951121154342920) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1071961172301299724) (lf 15638241477) (lf 15638241477))) (node (node (lf 900803498022609030) (lf 954870333587488792) (lf 8560118009296671146032) (lf 900803498022609030)) (node (lf 62126769446959) (lf 131951999451166) (lf 62126769446959) (lf 62126769446959)) (node (lf 131405532717255) (lf 1004403883784994864) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057627309) (lf 6567806583544469602324) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013723795) (lf 1008913531800387648) (lf 9003056044246666379320) (lf 12013723795)) (node (lf 135802505339063) (lf 475182) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 8781388844198808289288) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 127554758180906) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399830) (lf 94567664025616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 96114251527134608856891438) (lf 7527172407557188288576) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1728715) (lf 15570108428) (lf 1728715) (lf 1728715)) (node (lf 3293453) (lf 6494019616045590200356) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 9003083055948826001446) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 116558433779736) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595131529) (lf 129756532932620) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 103363622961166) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121270329483274) (lf 1080971123556745246) (lf 9002947953457562779696) (lf 9887797121270329483274)) (node (lf 1080969475564863632) (lf 105557411708968) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 44535523123217) (lf 1004407182856798264) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773485263) (lf 8707664924895688933396) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691192343) (lf 1144024269602144328) (lf 9003056047545201262654) (lf 3691192343)) (node (lf 35737953558569) (lf 1008919572671741998) (lf 35737953558569) (lf 35737953558569)) (node (lf 974871) (lf 7010555456314998652936) (lf 974871) (lf 974871)) (node (lf 17114783927) (lf 104465550524466) (lf 17114783927) (lf 17114783927))) (node (node (lf 1368227) (lf 8265006115321614434320) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 8855446067257749012544) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810637) (lf 1098968476816801804) (lf 1810637) (lf 1810637)) (node (lf 3490079) (lf 7674638258362913259556) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 6936804527508742930474) (lf 13221798021)) (node (lf 103915728511141) (lf 864777994169073694) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634004080183119200394) (lf 14161674320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 6789203537927871021070) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124955783) (lf 107214597963822) (lf 8707709977384637136946) (lf 113810124955783)) (node (lf 4094058533) (lf 1080976068271767592) (lf 4094058533) (lf 4094058533)) (node (lf 132505178595533) (lf 1099005866588143720) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695729) (lf 8781695095570539806740) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028832560988180) (lf 15033983072) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94902964506261946789871642) (lf 9371810780636921724982) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288981) (lf 8781505937789120135176) (lf 6510288981) (lf 6510288981)) (node (lf 17114816747) (lf 127555966140476) (lf 17114816747) (lf 17114816747))) (node (node (lf 127005875298439) (lf 116557896908816) (lf 127005875298439) (lf 127005875298439)) (node (lf 581699) (lf 8855446071655795523656) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 1098971775351734284) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326251) (lf 8707691955289546227748) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852274697) (lf 878301992559493136) (lf 8560226092389193351210) (lf 40133852274697)) (node (lf 61026184060943) (lf 8265006123018195828766) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062963875027697860) (lf 1044957720103157796) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943787) (lf 107762072190996) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398541) (lf 100066497347638) (lf 7231979461982978293816) (lf 44533509398541)) (node (lf 11363464596172407341076) (lf 109962706092076) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 8265082710607389065360) (lf 93467615510536) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175177961) (lf 96768163708966) (lf 16175177961) (lf 16175177961))) (node (node (lf 3959676955) (lf 711647909048991760) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211759) (lf 927851479636181050) (lf 35738356211759) (lf 35738356211759)) (node (lf 761931) (lf 801722100888010764) (lf 761931) (lf 761931)) (node (lf 17114734785) (lf 130855843250256) (lf 17114734785) (lf 17114734785))) (node (node (lf 26940786647049) (lf 819738698689347608) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 123159530176596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 1071954575231434764) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 9003074047650059616292) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 8560118003799113007142) (lf 1204357)) (node (lf 128654337392778) (lf 105563317338136) (lf 128654337392778) (lf 128654337392778)) (node (lf 99135754527527676485861384) (lf 116009482878988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 1071964470836232204) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885787659) (lf 13087473688) (lf 7231970450385677025328) (lf 2885787659)) (node (lf 62125695672337) (lf 100059182383144) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125297862) (lf 1004407182319927344) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218401956012) (lf 9002776801278559600660) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46730922074131) (lf 12885450816) (lf 8707718990081450033212) (lf 46730922074131)) (node (lf 105015642841239) (lf 1008911876090232878) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470204565) (lf 8560036922513145774088) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 97868346441776) (lf 16443547861) (lf 16443547861))) (node (node (lf 87421577519247) (lf 1008885487811018768) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551833759) (lf 109964048269376) (lf 140200551833759) (lf 140200551833759)) (node (lf 1663131) (lf 747687700647411724) (lf 1663131) (lf 1663131)) (node (lf 3440913) (lf 7010528450110397169700) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 7010555475006696325162) (lf 4630585349)) (node (lf 59927477755949) (lf 139648178307096) (lf 59927477755949) (lf 59927477755949)) (node (lf 7969930299079227113608) (lf 950349691261059092) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 129751902421006) (lf 16577781927) (lf 16577781927))) (node (node (lf 43431850270731) (lf 1144021518340046878) (lf 8781713125362212110384) (lf 43431850270731)) (node (lf 3691405331) (lf 139646432919592) (lf 3691405331) (lf 3691405331)) (node (lf 53331750395977) (lf 1098994319904112696) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796814) (lf 7231952420594004721684) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268893319) (lf 13691543628) (lf 8781695128555888640080) (lf 10268893319)) (node (lf 4362543129) (lf 14227767342) (lf 4362543129) (lf 4362543129)) (node (lf 2023641) (lf 9002803816279254106120) (lf 2023641) (lf 2023641)) (node (lf 2023609) (lf 134152364916786) (lf 2023609) (lf 2023609))) (node (node (lf 3020234789) (lf 8265042144118633463824) (lf 3020234789) (lf 3020234789)) (node (lf 1441187619047669808) (lf 9372026958916594040896) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 1044926379994693644) (lf 778271) (lf 778271)) (node (lf 3227941) (lf 9002803831672416895012) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 8560118005998136262698) (lf 9597689991)) (node (lf 846773498580123812) (lf 819741997492781086) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388872717) (lf 1004393987374891044) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 8781478919489890746382) (lf 15638241481) (lf 15638241481))) (node (node (lf 927828394321764490) (lf 107215269134382) (lf 8560226096787239862322) (lf 927828394321764490)) (node (lf 7852154917) (lf 1008922871206674472) (lf 7852154917) (lf 7852154917)) (node (lf 114912858284177) (lf 828737101985054728) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312605488242360368) (lf 93469494558756) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 101715094462613) (lf 1144046259834699888) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 116560447045686) (lf 1548349) (lf 1548349)) (node (lf 6510288921) (lf 9003056017858387312648) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902398014) (lf 107764890763326) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1035927981061849222) (lf 131951059927056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 8265069198701746569292) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 855780690384781324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 7674692301558441803812) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605869319544422404) (lf 1008913528579162128) (lf 6789203556619568693296) (lf 79791760605869319544422404)) (node (lf 34637770743823) (lf 7527172388865490616350) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 1071979317867429924) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 134150351650836) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605734408) (lf 13087719478) (lf 8781505964177399201848) (lf 10035389090457605734408)) (node (lf 31339772796967) (lf 116559775957036) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609772716176) (lf 103363220307976) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177905) (lf 107763280150566) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671579283) (lf 8264852992934283558928) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956079) (lf 13690830906) (lf 69823350956079) (lf 69823350956079)) (node (lf 1007691) (lf 1062930883167813644) (lf 1007691) (lf 1007691)) (node (lf 139654084690112) (lf 134155988795496) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 57727112224777) (lf 927825091356852248) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 131956428636256) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 882806686598234124) (lf 7315726437) (lf 7315726437)) (node (lf 3440961) (lf 8560054953404329705510) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 8560145025396877279270) (lf 1204359)) (node (lf 26941055131661) (lf 8855337958876459368472) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 122607358050316) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 1071984262045827084) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 107212987285534) (lf 8560145030894435418160) (lf 13624270987)) (node (lf 62126769446929) (lf 131948911902760) (lf 62126769446929) (lf 62126769446929)) (node (lf 8781650092016033906830) (lf 950360688390766642) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 7674638249566820237332) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408787) (lf 918844286085726280) (lf 8560226102284798001212) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 918844280247222318) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 6789167505832317108232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 107763951239216) (lf 8523800631) (lf 8523800631))) (node (node (lf 999903581552459926) (lf 819734300911386640) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139650863194270) (lf 112163071557696) (lf 139650863194270) (lf 139650863194270)) (node (lf 6510321749) (lf 828752495148040204) (lf 6510321749) (lf 6510321749)) (node (lf 3375385) (lf 8707628904894762926116) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 9002803834970951778346) (lf 2483200005)) (node (lf 59926403915789) (lf 900806791724859422) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 14161330214) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129454227497) (lf 8781397854696597929998) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 43433863667727) (lf 112163272884264) (lf 7010591508201761865778) (lf 43433863667727)) (node (lf 100067571941522) (lf 1080969471201902632) (lf 100067571941522) (lf 100067571941522)) (node (lf 53331750395921) (lf 1071979319612260414) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974385) (lf 9002839851673342902292) (lf 1974385) (lf 1974385))) (node (node (lf 10671546503) (lf 13826023502) (lf 9003083092232709718120) (lf 10671546503)) (node (lf 12953526455) (lf 16107044910) (lf 12953526455) (lf 12953526455)) (node (lf 1728663) (lf 8707691939896383438856) (lf 1728663) (lf 1728663)) (node (lf 16443449529) (lf 114361557975096) (lf 16443449529) (lf 16443449529))) (node (node (lf 1026915284114751620) (lf 8265060158517142978576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575613) (lf 8265060189303468556360) (lf 12953575613) (lf 12953575613)) (node (lf 1826975) (lf 801734195516096524) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 8560090981101837107236) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 7674692304856976687146) (lf 10134610055)) (node (lf 1062952877965025444) (lf 864777994169171998) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306155323595) (lf 950357388916310052) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742763) (lf 7674728318260832927758) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 113260637044782) (lf 8781695112063214223410) (lf 9346855575561)) (node (lf 7852236857) (lf 15033172008) (lf 7852236857) (lf 7852236857)) (node (lf 114912724066449) (lf 78074452492296) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107217) (lf 103365099356196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119309428007061) (lf 684626312090026000) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575917) (lf 900825483422728250) (lf 4362575917) (lf 4362575917)) (node (lf 1777877) (lf 792711602964119564) (lf 1777877) (lf 1777877)) (node (lf 17114816751) (lf 130854635290686) (lf 17114816751) (lf 17114816751))) (node (node (lf 57727112241189) (lf 711652307900809240) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 123158993305676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1062946276330831884) (lf 1876163) (lf 1876163)) (node (lf 3506485) (lf 8560145024297365651492) (lf 3506485) (lf 3506485)))) (node (node (node (lf 84122371432581) (lf 878288798956634136) (lf 8560090987698906873904) (lf 84122371432581)) (node (lf 91277957943850287122137102) (lf 109961766567966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 1004403883113906214) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148749316948012) (lf 6936714443421567451156) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 114910844559497) (lf 131954482479162) (lf 8707746009480191049784) (lf 114910844559497)) (node (lf 93696104730989123407855638) (lf 139649520484396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 127552476479496) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 130853024677926) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12617728148) (lf 79168729841680) (lf 12617728148) (lf 12617728148)) (node (lf 69823216705591) (lf 14227767354) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827037) (lf 11408850956) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 6494001601647080685604) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999369) (lf 10200924184) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 950340894362599432) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 1098979471933243404) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 7010555472807673069606) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 8560226090190170095654) (lf 1335435)) (node (lf 59926403964965) (lf 8855355973274968883224) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 122608297689100) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 91268994875406) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 878307491057238046) (lf 7674728336952530599984) (lf 42334217707533)) (node (lf 132504104607889) (lf 864791188308672552) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843434573) (lf 1044951123972915250) (lf 62127843434573) (lf 62127843434573)) (node (lf 110621361578709332567834670) (lf 9002803822876323872788) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14295408773) (lf 1008916280780783688) (lf 9002893917958615629886) (lf 14295408773)) (node (lf 1515577) (lf 13422362670) (lf 1515577) (lf 1515577)) (node (lf 729111) (lf 8781415865796572561416) (lf 729111) (lf 729111)) (node (lf 2023607) (lf 130853695766576) (lf 2023607) (lf 2023607))) (node (node (lf 303139) (lf 9664151568) (lf 303139) (lf 303139)) (node (lf 35738356260921) (lf 113262583201856) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101305037) (lf 936838887815544844) (lf 15101305037) (lf 15101305037)) (node (lf 3359007) (lf 6789194542823244169252) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 8560090984400371990570) (lf 11074084997)) (node (lf 130304007577771) (lf 1144001175226744862) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 14966784056) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 6936768483318561112078) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87420906365063) (lf 1597480) (lf 8707691962986127622194) (lf 87420906365063)) (node (lf 4094107699) (lf 1008916274136809512) (lf 4094107699) (lf 4094107699)) (node (lf 62127843385361) (lf 1062965523690389572) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 8707718968091217477652) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 14228676692) (lf 1253401) (lf 1253401)) (node (lf 34638710399027) (lf 900819985864540214) (lf 34638710399027) (lf 34638710399027)) (node (lf 1630359) (lf 7231979435594699227144) (lf 1630359) (lf 1630359)) (node (lf 15638143161) (lf 134152767569976) (lf 15638143161) (lf 15638143161))) (node (node (lf 30239724216359) (lf 8265069165716397735952) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559217) (lf 8265069196502723313736) (lf 12953559217) (lf 12953559217)) (node (lf 1585320401457348696) (lf 882798990016725004) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424553) (lf 6936804524210208047140) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 8707718980185845383210) (lf 13356032135)) (node (lf 61026184060971) (lf 10603675678) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306960662733) (lf 950362886474530852) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 96766955749396) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 131954482479150) (lf 7010609525898806263864) (lf 44531361898505)) (node (lf 4093943829) (lf 100067101294636) (lf 4093943829) (lf 4093943829)) (node (lf 123709085524113) (lf 7674485120582419595272) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074417) (lf 127554355527716) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969822186296669536392) (lf 8264825971336519286800) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244535) (lf 1008911876090232890) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272217) (lf 936826793187459084) (lf 15101272217) (lf 15101272217)) (node (lf 9408965512754617893054) (lf 130855037943876) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31338833174537) (lf 7822131139562495524888) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 8855446074954330406990) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 855781789896425484) (lf 1892547) (lf 1892547)) (node (lf 3506487) (lf 8560226089090658467876) (lf 3506487) (lf 3506487)))) (node (node (node (lf 684626317392527492) (lf 878301993096364056) (lf 6936804530807277813808) (lf 684626317392527492)) (node (lf 35737416622121) (lf 8855364983772758523934) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858300559) (lf 1004406082405629994) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873069) (lf 8781388850795878055956) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114361021636744) (lf 900827140743299136) (lf 8781587028970692018232) (lf 114361021636744)) (node (lf 101717107957911) (lf 12214255662) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 6493992579054663139336) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 103365502009386) (lf 16846332147) (lf 16846332147))) (node (node (lf 120958896783508) (lf 1008885487810969616) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638307647519) (lf 1144037459110920250) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810587) (lf 12616957964) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 7674593222366639472676) (lf 3326217) (lf 3326217))) (node (node (lf 25841543503883) (lf 864774695634288664) (lf 25841543503883) (lf 25841543503883)) (node (lf 8486430125394151096454) (lf 1004393985495842824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 1062952873400696844) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 9002803832771928522790) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 6936804525309719674918) (lf 77978150488493595035746308)) (node (lf 128654404575394) (lf 7822284261949826400280) (lf 128654404575394) (lf 128654404575394)) (node (lf 57729796874249) (lf 1044957718224109576) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1098982770468175884) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803498022609028) (lf 1008913529116033048) (lf 8707691961886615994416) (lf 900803498022609028)) (node (lf 62125695688721) (lf 9372026940224896368670) (lf 62125695688721) (lf 62125695688721)) (node (lf 113813078204559) (lf 950362887279837232) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 6789167512429386874900) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013756563) (lf 1080971125838446656) (lf 8781713129760258621496) (lf 12013756563)) (node (lf 101717107859607) (lf 139646432919598) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 6494001586253917896712) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 129753781469226) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399822) (lf 819734300642885648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691372703) (lf 7600959383852160712768) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056403) (lf 15838576652) (lf 2056403) (lf 2056403)) (node (lf 3326221) (lf 6567806592340562624548) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3490145) (lf 6567833617236861780010) (lf 1089541)) (node (lf 26941055082509) (lf 8855446045267516456984) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668971721) (lf 14966439950) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 107761669537806) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797121270128132100) (lf 10940039198) (lf 8707908134668730171440) (lf 9887797121270128132100)) (node (lf 131954281685136) (lf 109955995090984) (lf 131954281685136) (lf 131954281685136)) (node (lf 62128917192783) (lf 1044957721445335096) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773452495) (lf 9002812830075578630164) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691241495) (lf 927853686511222860) (lf 9003074061943710777406) (lf 3691241495)) (node (lf 35737953558553) (lf 1080977167783411758) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 7674638242969750470664) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577781943) (lf 107764085456946) (lf 16577781943) (lf 16577781943))) (node (node (lf 1400995) (lf 8855301925681393827856) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 123158187999296) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794719) (lf 801731996492808204) (lf 794719) (lf 794719)) (node (lf 3522847) (lf 8560081973902582349860) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3457393) (lf 7010591503803715354666) (lf 1105927)) (node (lf 130304007577765) (lf 1008893184392413214) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 15570985064) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 8781451897892126474254) (lf 15638257865) (lf 15638257865))) (node (node (lf 711647915559436422) (lf 10939220014) (lf 9002857882564526833714) (lf 711647915559436422)) (node (lf 4094058517) (lf 13690830888) (lf 4094058517) (lf 4094058517)) (node (lf 114912858316945) (lf 1099005867393450088) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722499121) (lf 8781713109969049321492) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573028832560988168) (lf 1144037463741677664) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94905178124558541550665770) (lf 109963377180726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385289) (lf 8560226073697495678984) (lf 5973385289) (lf 5973385289)) (node (lf 139654823035114) (lf 129754989428796) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 100066766635142) (lf 8855446040869469945872) (lf 100066766635142) (lf 100066766635142)) (node (lf 1614019) (lf 123158724870216) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 801737494051029004) (lf 843877) (lf 843877)) (node (lf 3457327) (lf 8781478931584518651940) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40134926016521) (lf 878307490117713936) (lf 9003056036550084984874) (lf 40134926016521)) (node (lf 34637770743847) (lf 8855301933377975222302) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062970472298815690) (lf 1062965521542905892) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846250155) (lf 114359142055956) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 878307492667850806) (lf 7674701319752812838968) (lf 44533509398537)) (node (lf 11363716799950966112276) (lf 112161729380396) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8855378520966094717072) (lf 96766150443016) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 97867675353126) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302683) (lf 6715326490739862650896) (lf 1302683) (lf 1302683)) (node (lf 35738356211743) (lf 1008916274136809530) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007709) (lf 828743699054886924) (lf 1007709) (lf 1007709)) (node (lf 1974497) (lf 134154378182736) (lf 1974497) (lf 1974497))) (node (node (lf 57727649128485) (lf 83566776352792) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412634141899923931268) (lf 9371954912317672259668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 1098976173398310924) (lf 1990851) (lf 1990851)) (node (lf 3162431) (lf 9003083054849314373668) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 8707691956389057855526) (lf 1335429)) (node (lf 1417261) (lf 9371810764144247308312) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 122606552645644) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 1098986069003108364) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885804043) (lf 1144003925751349272) (lf 7674692308155511570480) (lf 2885804043)) (node (lf 35737416572945) (lf 3892690984) (lf 35737416572945) (lf 35737416572945)) (node (lf 8191291231262545068174) (lf 1044951123838697520) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1067481769849749676) (lf 6567833605142233874452) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704458261) (lf 13087801408) (lf 9002866895261339729980) (lf 5704458261)) (node (lf 135802505322675) (lf 1080969471201902638) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406084) (lf 8707610875103090622472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706416615636) (lf 101166881374256) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 105014032031887) (lf 1080943082922688528) (lf 105014032031887) (lf 105014032031887)) (node (lf 105565935550622) (lf 7600977398250670227520) (lf 105565935550622) (lf 105565935550622)) (node (lf 2056347) (lf 765702099425329164) (lf 2056347) (lf 2056347)) (node (lf 3457297) (lf 7231889378995314442276) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 7674638261661448142890) (lf 1409392645)) (node (lf 59926672416781) (lf 86864505929758) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560226109437932765320) (lf 950363984912433172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 130851414065166) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 10939121704) (lf 9003074054247129382960) (lf 25840603766799)) (node (lf 7717969971) (lf 900825483422728232) (lf 7717969971) (lf 7717969971)) (node (lf 62127843418185) (lf 1099000916973879352) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374734) (lf 7674674278363839266836) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12282175639) (lf 13691805772) (lf 9003056057440805912656) (lf 12282175639)) (node (lf 3825541145) (lf 1080987063388209198) (lf 3825541145) (lf 3825541145)) (node (lf 1777815) (lf 8560090965708674318344) (lf 1777815) (lf 1777815)) (node (lf 2007273) (lf 103366441533496) (lf 2007273) (lf 2007273))) (node (node (lf 88255274378863047984037892) (lf 8855337954478412857360) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187618913452080) (lf 139650862661696) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843423) (lf 1071947978161569804) (lf 1843423) (lf 1843423)) (node (lf 3309861) (lf 6789203550022498926628) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 8707691958588081111082) (lf 10134560903)) (node (lf 1062946280693907620) (lf 7084369466302363254814) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928820162573) (lf 1004396186398179364) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145161) (lf 7674692289463813898254) (lf 16175145161) (lf 16175145161))) (node (node (lf 927828394321764486) (lf 109962102112302) (lf 8781587025672157134898) (lf 927828394321764486)) (node (lf 7852154901) (lf 1080980466318344232) (lf 7852154901) (lf 7852154901)) (node (lf 123709085573265) (lf 846751500762972168) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312604388730732592) (lf 96768029491236) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 101715094462601) (lf 17046986878) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575931) (lf 123157516910646) (lf 4362575931) (lf 4362575931)) (node (lf 5973286937) (lf 8781713103371979554824) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544365527102) (lf 114361960628286) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 26940786663461) (lf 9372026932528314974224) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 8855365009061525962828) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 882802288551657484) (lf 1892581) (lf 1892581)) (node (lf 3326257) (lf 8707709969688055742500) (lf 3326257) (lf 3326257)))) (node (node (node (lf 84122371432583) (lf 1080971122617221136) (lf 7010564485504485965872) (lf 84122371432583)) (node (lf 61027123585067) (lf 7600959365160463040542) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028331806791) (lf 1098994318561935396) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722466349) (lf 6493992585651732906004) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 97316511015049) (lf 1144014371850010678) (lf 9002866893062316474424) (lf 97316511015049)) (node (lf 34638307680295) (lf 123156845821996) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 104462731952136) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 114360350015526) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671579275) (lf 86871082516496) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 1008919572671742010) (lf 69823350956063) (lf 69823350956063)) (node (lf 614427) (lf 1098959680723648524) (lf 614427) (lf 614427)) (node (lf 3162371) (lf 130857722298476) (lf 3162371) (lf 3162371))) (node (node (lf 31339370061833) (lf 10200875032) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217785703672605851654) (lf 139653010145376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 936849882931986444) (lf 7852597349) (lf 7852597349)) (node (lf 3473729) (lf 9002776811174164250662) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 8781505954281794551846) (lf 1335431)) (node (lf 59926672416811) (lf 109961363914776) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 122607894986764) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 1099005860212703244) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 819744752982736926) (lf 8707718983484380266544) (lf 11476885643)) (node (lf 91882494582086001678942224) (lf 376872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1712209) (lf 1004403883919212594) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 8560081965106489327636) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268876933) (lf 918844288233209928) (lf 9002947960054632546364) (lf 10268876933)) (node (lf 9076626847213796245654) (lf 927851479636181038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 6936741458422261956616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023667) (lf 114361021104176) (lf 2023667) (lf 2023667))) (node (node (lf 999903581552459918) (lf 100065222246416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1144019871287656606) (lf 9371864829330008408128) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6510321741) (lf 846766893925957644) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 8781415881189735350308) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 6789203553321033809962) (lf 4630683653)) (node (lf 59927477723149) (lf 1008893184392364062) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302231115) (lf 14161362986) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 6789167509130851991566) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81604190059559036492267526) (lf 113260637044776) (lf 7231952437086679138354) (lf 81604190059559036492267526)) (node (lf 133053122240674) (lf 12885426216) (lf 133053122240674) (lf 133053122240674)) (node (lf 62127843418129) (lf 1098994320306765886) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946281) (lf 7010609506107596963860) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282224791) (lf 1008922877850550356) (lf 12282224791) (lf 12282224791)) (node (lf 12416639129) (lf 1144046255204073518) (lf 12416639129) (lf 12416639129)) (node (lf 1827015) (lf 7231970428395444469768) (lf 1827015) (lf 1827015)) (node (lf 1908953) (lf 127555697705016) (lf 1908953) (lf 1908953))) (node (node (lf 125355399856260) (lf 8855355968876922372112) (lf 125355399856260) (lf 125355399856260)) (node (lf 106115691389105) (lf 8855355999663247949896) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 828755793682972684) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 8707664933691781955620) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 8560136020396645777450) (lf 11208351879)) (node (lf 26941189349415) (lf 900806791725006878) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871749) (lf 1004400584444756004) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 8560226076996030562318) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854093) (lf 113262784528430) (lf 9003056040948131495986) (lf 26939175854093)) (node (lf 3825508373) (lf 16107044904) (lf 3825508373) (lf 3825508373)) (node (lf 123709085556881) (lf 6789041405042750504968) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107185) (lf 104464611000356) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 828746454143238280) (lf 7084234350616960499728) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 918839882200645690) (lf 12953559213) (lf 12953559213)) (node (lf 14564368537) (lf 801718802353078284) (lf 14564368537) (lf 14564368537)) (node (lf 17114816703) (lf 134153170223166) (lf 17114816703) (lf 17114816703))) (node (node (lf 31339370061863) (lf 7084261376612771282968) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 131955086458956) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 1098975073886666764) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 8781505953182282924068) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110510650499205) (lf 107212584583192) (lf 8707664940288851722288) (lf 110510650499205)) (node (lf 1450033) (lf 8265060166213724373022) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 1044951123167608870) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429720636300764741676) (lf 7231862348601457147924) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96766755192968) (lf 1335354) (lf 9002893914660080746552) (lf 96766755192968)) (node (lf 93696104730989123407757334) (lf 864791188308672558) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728707) (lf 129751499767816) (lf 1728707) (lf 1728707)) (node (lf 16174948529) (lf 96768432144426) (lf 16174948529) (lf 16174948529))) (node (node (lf 14765211796) (lf 864770297587630096) (lf 14765211796) (lf 14765211796)) (node (lf 34638576082975) (lf 1144030862041055290) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810643) (lf 11811553292) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 6789149506826970382372) (lf 3547567) (lf 3547567))) (node (node (lf 89464347826477860678582280) (lf 7084369463003828371480) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15503843527) (lf 14161084424) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 882808885621522444) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 7674638259462424887334) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 8781587019075087368230) (lf 1597579)) (node (lf 33538124898317) (lf 112160387203096) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455598217) (lf 116011630624780) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 96766553096206) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652990688889487364) (lf 900827138461597726) (lf 8560226095687728234544) (lf 9887652990688889487364)) (node (lf 105564995944592) (lf 1008906378532012072) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535523155985) (lf 1044957721042681906) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192090831) (lf 6789203541226405904404) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954846693886673028) (lf 1080973874818842696) (lf 8560226103384309628990) (lf 954846693886673028)) (node (lf 4362543159) (lf 927853678659469358) (lf 4362543159) (lf 4362543159)) (node (lf 778263) (lf 6567833598545164107784) (lf 778263) (lf 778263)) (node (lf 17114783987) (lf 134152230699056) (lf 17114783987) (lf 17114783987))) (node (node (lf 319523) (lf 7379562399781945344016) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 9371873836529263165504) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843421) (lf 1044925280483049484) (lf 1843421) (lf 1843421)) (node (lf 3408159) (lf 6936768495413189017636) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3309933) (lf 8707664936990316838954) (lf 13221568645)) (node (lf 103915460059301) (lf 94568603549726) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772278987) (lf 14161526846) (lf 15772278987) (lf 15772278987)) (node (lf 13282128667113555558440) (lf 7010555459613533536270) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113809185431687) (lf 11544059948) (lf 9002839868166017318962) (lf 113809185431687)) (node (lf 3825623077) (lf 13422362664) (lf 3825623077) (lf 3825623077)) (node (lf 62128917192721) (lf 1062965524495695952) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 8781505944386189901844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759285257) (lf 1144030866671910996) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399019) (lf 12214288438) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023575) (lf 7674701293364533772296) (lf 2023575) (lf 2023575)) (node (lf 1108019664322756792) (lf 104466221613116) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 88859811120685952419553314) (lf 8855364976076177129488) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953526449) (lf 8855365006862502707272) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 936842186350477324) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162411) (lf 7010591500505180471332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 9002866885365735079978) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 1144001175226892318) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 1004407181514620964) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 97866467393556) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398543) (lf 1335342) (lf 7674692312553558081592) (lf 44533509398543)) (node (lf 7852236837) (lf 11543199788) (lf 7852236837) (lf 7852236837)) (node (lf 132505178546321) (lf 6789068426640514777096) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194321) (lf 129753378816036) (lf 16175194321) (lf 16175194321))) (node (node (lf 972878684850667656) (lf 8855121781696298680336) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356244527) (lf 1080969471201902650) (lf 35738356244527) (lf 35738356244527)) (node (lf 1777865) (lf 9932275724) (lf 1777865) (lf 1777865)) (node (lf 2089201) (lf 134153572876356) (lf 2089201) (lf 2089201))) (node (node (lf 57728185999399) (lf 8264852997332330070040) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377247941) (lf 123159127523406) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 936846584397053964) (lf 1892515) (lf 1892515)) (node (lf 3522871) (lf 8781587017975575740452) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7379382255801213173892) (lf 878307490654584856) (lf 7010591507102250238000) (lf 7379382255801213173892)) (node (lf 26941189333009) (lf 113260301500446) (lf 26941189333009) (lf 26941189333009)) (node (lf 131405666967751) (lf 1004407181917274154) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307900154029) (lf 9002749779680795328532) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 82814444134824463330082835) (lf 918839888039215168) (lf 9002947957855609290808) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 105557411708974) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 6789140484234552836104) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 104465013653546) (lf 16443662515) (lf 16443662515))) (node (node (lf 14765490324) (lf 1080943082922639376) (lf 14765490324) (lf 14765490324)) (node (lf 69823216672815) (lf 16107044922) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827019) (lf 12751192076) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 8560036937906308562980) (lf 3178765) (lf 3178765))) (node (node (lf 90067113590792198824411146) (lf 900803493190123544) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 950356287525617672) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 936853181466918924) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 6789203551122010554406) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p28963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c4912528b858a3b4a3f9c7f50fe548ae3f58795075205141a6922aa5132174407c849101d4a1e0328146a50b043c0a1523f82ce48fa2dcc54b097216e28b0c0c122c14a0e25d806519e54a0627d84f5023d49fe01d806f22d205ea93ec06519cd492e2688492904f01940a1479d8fd61fc442b88290f3a209c9258184a447488c091882b030a1e9e3fa87a6a4f73cbc7a582d91da949e62ce84d70b8949de17a87db909a1f6a93ac14524e7208c938c84d0f3149be38d87170bd549b62cf925aa4af1d0492b9151244948069008184a4d71fac3f8885710521e7441381850ad216f290fc369243e48b28fed1fd10a949a6351848ca4cf04941b99262a4cb16cc1c59146a48349043ce52638a9a169c0b2924d030949863a287430bd5497e27c87430e0949763d292330755144e27a85a10a25496e27a8512a4b31694263843908c5495e0939216a4ab1fc49018186a4a7180434543a39e620e8c789450f89ea143a928c829104d493e08182b4a49b455c0a240878246485a042c0850012021a925c51d0b79492614283aca48f0aac86052458ac6056a921c32305e9482e2d5920aa483215c40f523f8b6a0e1c09b8194a41716f440f88570f3a2154905523d80ea45a2903c563240d45ee09a917aa47705bc05c819290270cb4409520f8a9213bc90747df8fea1f7a91cd149246f0ea491ac827246720a43f8481389de1524091810f028a1e543cb885710a61e7440981850ad21412918c81f245f215c42a522d8b561c541b4874ca457042c0bc5229903e4522913c14705a6050a912c5ab0e2a0e043a652238a9a16f2910c74d243f215442b921d8fd60ea290dc1170222009290cc137228d48462a484ef0b2a484290bc5ad06c205940c25211821e484290ac40d1026214c402521389de1514908c5050c864522907c505028a483640988530f2d482e0c285250e994826095815aa40f04bc0ad5205863e0ea2901c8290f4948061d491ff8f3a47f642b87eaa3f704bc39283148b3716bc2cd41af807206ba8fcc5530b4614428fbc5a107ae14428efc1a523ee0c242a0862f23bd47de0d281c9238f1c6c8e34d2b8bc2179469551f58bca176402881caa3e7025c2c851f18abe15028f7c65f040d47b60d48103057647ae2f0868aa3d3158c38c873ea32306a48c851e78cae09c40478202a3cb18948db51e380aa15028f0c08f04d2080a8efc05d0395477608f91db8b4605ea8ecc0930411475e3df87a88ffb20743fe51d58f661ea28e9c6210bd547461db82a68ce31adc338483b8d6e20ea8e7c3f50049473604680a689ff0f0c27f83d28ce3194c33851cb8aa615028e4c4110ca1471e3178540a2db010c8b647c38cb21a2a3c0c8510f011dc63e1877123091dbe3b78006a38b183434551c38c321afc31d513b878617ec27f83d48f37068c89d445f88be115c2c84777828e1ddc3cd51c18b16119a41dc6530c3220ea0dbc1a3036d20ee33885cd1076213c41641b78c0e06da8dfc60d237b068c0db43eb878e0faa8ddc05d0a8146e630f8650a31319540d0808d08a246228dbc057039546d60e381c900261764106518d8c2206ce0d181b2a31346241014841834646323bac77510811ece42787b28f6f068c0228613036d19de2fa84510ced1dc63b887b6a3671a248d8c65b0cba16428d7c1730b2146b63d9884f0f9146ae2f58025038a17ac012872702720c628d4c08d042a07fa3e0c7b508d721443e041b5834646a40da85cf0ba211aa8d4c0090016072c2ec8208a34f197c10451a58dda1a2a0dcc1a30371468e3df877e8d23068c34851a1878e011430983e6a33f0f1c022861307d146760d1860703651efe42787be88d7072c009820888cb11ac2bc8464a33719dc8ccc0a7232f20fc3c2c81d0f0946562a991938b46144a425c7830ff7212c3fd41b1834606c28b5c1a3008a45aa41ec83d0f5b212c3d6420b8cd2026410551918206463e37f82baa31b184437f82bb001a06e28c5c6650411462633991878f7e213c41d4691856a0adc00685d30371166e2cd85510b891a3634685d10d2146160d0804b04d20702067c8570f3903360668013019d460e0d48d2b82d20aea68ec0490c36070268cc1a922d2009408181769a27344c68c8d2504de34aa68cc25d04b23512689cd131a3a098c68c51818126197c106517f8c5619643594809909220228bec5af0ab213742e2517b817a45728bcc6f7054d45de2d784f50aa215028bac1db039e340a8b9c0150012047c0bb515d82ce064a210c5b122b9104621084110a8145c633286aca2df45bc36486c7220145be84286c3210d10d60b78024885f10d4295842ea2db0f1c286860f07d545ae30981b88cc3198c3308590a2d305a40b58024a2cf15840af46439042190642988128b8f190c2e38640a2cb05bc04d51638882125228fc5250a3e1d328b0c5b107e210e4260848ea2bf16bc264915d87e2124a8adc703057545666838d2103be34a2358c66504191abe35885d90d5d455e3ce88570f29455619b856302bd454e3a691518f4a20a442f41618e4e17aa0abc1610a5e055a8a7c31f06ba0aac17a514d85560d3c173514b86ce45128a4c5a70a8a16542de514782ce06528a2c1270309450e2d384bf0a9a17028a0c5970b4e12d489fc54d0b7144f62f285d1227701040dc513982060ae289bc19d035d) (ReplayFast.packedGroup 6 0x4cf630f86aca42b0f3c2cc92150a054cee1bd92c2a63f4c7c42e5339824602c40a187a1a4e21e8299bc0c522b94cd62cf817aa66704dc8ae5331808605da997c1370e4a0e3418a532d8a46051a995c5530e1a0f6c28752f782ca4bda994c04d00fd4c9e40787a2a41f043c90753258d2e1d3a906d20d02814c8e2b6874aa44b15c42d54d11819e48bc9128d10a64317ac21f869f09194c7e4078474a63b00ec03f48518126462a3d0c7a1101a2142942c54925094c6e330848908894c661f8848ea62f04941918146a62b157c29e853f08561cfc30783eaa62710f423147938c761e4c41a517d8b3e45f268ec1391a39190e2ad92788a03190c2805157a2ae060a949c5a525254c4632088210b794c3e23b92890e9d4c362818641104216ea985c16702ed4c262cf9292a60f04c401253058a9a1702981c52f22b94c0630783e6a5ff10e424652fd8d3211da97dc55b25f3167c2e252f78e820dcc8a952f58ade11ca979c5f3226d04260988108900319843564007800e2002978c14724e2208c2e052db819e4b5640f85c0a59b10dc23852cb80860f9a935c69706fe1d4222ac4550b21492e34a8470a42718141f151ef8e3a1cfa8f0c3f1085546d619492d4a35300ec01f8510a31304e48bac0530a810f7e1ef850e8a2b042c28a514d8a7610aa68ec1330049215e2aa872f084a143a429c563259921462d492da8227155c089484f8b4e49aa3cec5a70f39204e2ca92128b5b16b4409484d84464622424c31f2299210e17092ca9053132c41448398b62492a0d7c5ff035d20c60d391b48ce317b4338482f834e47ba416c19f23c120760ec91749037078468e474d834246a20c3c5ad030d17062d385c08383067c0e041bf833e06fa101c1a1040507fe0d081fe8403068410043d187860f421e9c3c307a50f561e183d488e716a4239450589de1412280c4ef0a0116fe2d385be8b5716ac3a6418b8b5a062a0c1c5ad030506262d681888e9f16ac3a7474b8b561d2a3a9c5ab0ea511e62d4847888ef16a423b44718b5211c223ac5a908e91e4e42887928ff321443fc47ab90a21eaa3c7c8490f1d1ef642687bc8ae7214c2b947d390a61f4a07fc85701fd1f8642b87e08fd31fa442148198fd220e23ffc7e90ffd0fbe40e83ee8f1320743c4477b903a1dea2e6c84f0b991dbe427876e8fcf213c3f345cd905a1732400c8310b991e4e41785cc8ae7206c2b945279032149a1f7c80107dd03fe3c980fea54b1d040b292a48387067c0e145b98b4e16e2977c127030b16b40c252ed8a9a16ee2d385baa5d7006c15d52e982ce4b9e09581948ea316ac3a8514b8b5a452a93cc5af24f14ade2b092b6a40f0cdc903524f8352493a8fcc4f523f144ee01b913aa3cf06848f351d9834e47628dbc1a5236d45ee2da917aa2bb16d48ae5181834e46028c7c1a9231d458e2d89162a2b706a48ad46b1834e1ac21f1c3c707c50fa61e383e88e0b13e4382410989f604220e6c1a5039908160d382048b8b16bc2e241cb834a072a0e4c1a50391071e0d281c68a2f13d428b451189ea144228ac4f50a2911161e5844487cb0f1c1f243e7878e0f9a247c5b1091d0ff61e483fc841b069c1064207834e081a104c1a7041112462d88490891b16c424644938b62124a24ac5b109291d762d9875c857706a415d42b983520ae215ac1a905690ade0d482b6a27306a489c5155825e45520ccc5b50331064e2da8192832b16d40ca41978b6a065a963c559258d497e38f925ea3cb06948f2420b834e082a0dac23903694b96012921b02520562971c03f08c54b862af864f0e7d066e2da819aa5bf0d6c8a3c5b5228d4b762d28176a5b7060c2b78472a5b30fc42668432a5af005408f52d5824a44fe2a685a7028e49cc89f52d38872119a3bbc7771055498e0919262a43316cc1c69218a5a3168c08e8176a59f16c41f88540a59b056c0ab853f00c21cfc319840ca5970b6c1718fbc8f3f1f8c3cf411382b6057c0899290a47716d491d52c988321502963c5af0b3a134c2e252c5817202f401245bd8b4e16f2961c5ad02460612960d271028d4afe8fe83aca57b47f41d352bb8fd60eaa403c84d100d48ce93981408f331e6442687ed07511e963d2923307494ae628d9220a56f04ac03d815890ab215c2d588550e994a763a085ab06ea1c543a6520ba41649a628e851b22a5200e40588028a0713bc28152238b5a4a723b9c3ed0815001e003881d0ee5469e2d69222a317069c8c5514582460512688c5ad07024512414c3f124d1205641488148feb03b43c8c7f50f2134166a58d0503aa3442405c857101505260d391a68283052428e8140a56b0514959d2710fd947de27a91f6a56320ac3f983ae908f212442352af84fa4ab61b683aca5571fac1d651599ff207d48ac42f7837a0bda954c85d0f8f21243e352018b5a4802953c361024647fe1d491ff242d49562d68283015e49541d552a586f6454e2d59152a44316ac91052a38a7a14ec18a52a188721642189c4170a810c46188853f0625454e8a98184a53f0464097855702b54a760c2929ba3fe0eb294cc48301994a5e8fe83aaa52b01ec8b35293a2d205da948c07500de0092947c165251d465627a9194a51f0bd41a487d90fc7214c3f147d790ae1f5a40bc857102e149a391c71f0e4617aa946d2350759464e27a9192a44b)) (q (ReplayFast.packedGroup 6 0x7a46a042f39faa07d468042639faa0b64892425984b244a412e905e84b30964131906a85e30bcc29282f0a8fb079c0f68d20a8f7157c2b180828277052c09d40a180660f4442580a0a8f3197c11e91d8907b17e48d6883d0ce551de046846aa35b00c489b446b8cae097414b846b0405097e025861b04be0a5c8d681c0a8eb023412b82029d3f51d474f82dd1f5d51d616382c51ce551ce2ae9278a8e31a6c3a7546f8aba056aa36d46d1d5e3f0416590b8977f2efc5db84a1179d51b6a368ea305ae3ecaa36c2bf058239e2a35d46b05ae0b047db546b9f8a0b2c85e4bb189662ec2a34c49d09462ed25d8c4a709722ec25dfc49b095a2efaa33c6590d115196027814b1dcd1a8635083f70919518e0619164a8c31094302803f07d1517e2a584a10b7551762a585c0907717b441d53258e824c92a2dc5190a4616ec9208184a8b304dc1c38198a8af129c34a94550e96146c29085bb26a611c2a2ac85d10be203c92884710a3216ea99fc69524961c5499f54538aae01d408d8158a8a30464a27c5a302ed51362a584b910a93e7e6e58f9f046a424aa25d0fb21061b1487c4f6b9ede3c743628f6aa89304642885447841a0932a22d4451f863dfc0ee8d02a88b51140e881e91a19511669981d3201950d642388249a0f099c4634cfd99fa079c0ed81f319f533f667e81ed03aa341a67ed43519f93cae67a8ef103a63b72773c03b0105376e7688ee703aa3caa10cd445043240e41188db48433086410d8ddaa88b3e1c7d8821f1b2550f6a22943d1b7208746cb543d844650f2a22cdfd1f9e086c82c4d6b9ad6087c1188f949ad7370c10c8da0806b00d401c80311ad5510e25c84ad125551066ba82191ae150fe7e68df9044e423aa1ec2351f1550ee117905ca87308546ec54379b4a3f941178faca86b07847ba54339e620afc76b54318c1a1e6aa17c3211f5d50b6a16942f1f760b6c738542f85b20b5c753542da17e3a7c1718fae92bf18340d9495b92b612d425f8a1c92b7257c259895aa85711d4a14c5650b75509e2cb84b30b75509606280c30049508e41b863ca84301040228510a83f1744356541d8b46143a9cdd39b0b79506e34b9098a83315b4238541787e2120c2195415888200928fbc55323ed504e32e8444a823096c1328f08a81f097c77a417f8b4604740bf540d82ce05ea962d3ef2589502e8b491daa58b4b1421ad3ef0332065c09a8434a813168c985417582ea15f40bf540789aa03f2a02c54d0b79500e2e982b6a803030407d53ff90321ec29fec4a710a94fee3a08854a7f3162c23053f78a5e14f42185391a7224bba9fac3f9017e123a9edd3f527b60b2c1638ed4a7eb397c79182dd1da14fce92092ec8f3f1e7c1a453118b2a4c429f8c4df01f904260b68108a7df04c48a353ed82ce05e29f5c227046a3a629f4c9fb055628029f3c48309d14f9621b84748fbb1f749a55307826a4c1a9f1c0650281492e257843707da492a9f0c16927bf11142c853dd82d20ad23eed2030fb94e8e9d1818aa7b7398c1628e58a6730fb499c53d9a5ae4f243e5c0d1099e031a282c7450eb90b9e28287cb05cd4f5e6eb821b20694f563d68782a7a709348c08254a7a34f449ea93d3205608c46d953d58422089c1128db8a7a7086410d8dcaa7a34f447cf8d91043e3e129e8d3d11b1e08ac7c553d1842a084c6cb53cf8422089c6e2413b820204ea96bc00925ad4f3602093cb8c2206e29e4c00b0036047a931c37b24c54936091924d25854f1e02183eaa673019499c52318ace16f2213c751246216ea20ac427082a1502311c6230c4215029e2c5950a094f0e2579214a783130423153b7834208440d74815902a4eda9dac595097e215642a85ba902b205416493b4a77f49d48a053bd824a05129dbcf4b276e3cb29ddc103023d140e1e78502a773019467c53b7858a3b829dac2df1da1205679182cd1da91f7e2d2817a8fab1f7c43047cb902a1f52235c46b0f9533566a88cd501c2387a9d9c3f1099610ca9d8c4bf0b7d4ebe1b3812723f3213c1d443dd87ba04748fc51878ce6461c10153ada6962b7a42ac855103d4eae2af864f08554ea6005807ea74f1a5c3a853a5812600928e2c65f23894e8e9938476a743043c9cfc32302894e768a4939b9a22207a9ccc3cb0b214e5e415879101d54e561c19388a72716542dd46a38d4612329c8d24122914e3e8a88750a71b0a1c05780eaa64b0de4992538b86fa4e260578188a70f45241b98165103e033c977538582ca4e0e1bb8186a41705941bd874124154e0632c85eaa6ff212c1e8533b82ca4cea8dac06323691a9e3ff87b08d4b1a9c35285eaa6fb05bc0618192a6f71ccc0ab534f87fa150297bc12725ed060e9a78182a6f310f42345377a4a216f29bac12f02bd4dce1f8848ca6e304b40ac536f80f6055a9b6c4d908cd4dae38b8704a6d314fc0ad53678b1a119a9b2c0b1030d4d8e1f692cca6c316542a284ad079e4c329afc0bf00494c469888504a6bb0fa43058466a6b720cc31d5359825648ec8bd921aa6af184c1f5535582564572777cf611dde075476d5353901e20929a8c12b02bd4d3e2918472a69b193c219534b86e6059497753498186031490d53478e2e0ada972c12d25c94d1634a847708ea148c2b78182a6870fc42745341871a065299fc80f10ba1d42404c8090f45) (ReplayFast.packedGroup 6 0x55368d08516935f12b44d754b78aae52daaa5c35303f60d2aaa4c5972809551e1bd93faaa8b49cca0254b38ae2061a5a0c36706c22d02529d4b314a6297aaa1c69927c95506004800b018d4a6e057836b25360622886c34f254d43261b792010ae24882664c2bb0635330608a811d0049324e6498cc10d7e3322862c16b02f54176862905d21920d0488650c5a18a416419e903ea18b0d0c19f90c4aa7f0f2427b8540a7c3006c27d93e0aa7b51242ab9301296d4b9629792e4aa770fe427153698a5a4da2a9cc57b0b1e05daa9bc16b0882026aa9acd6d1ac208a46b155338352069418b45338a6613e4a98c2bb062d50ee10a943a94a70d84529552f886610b430283ea937b12dc259849d137954b642c87e3069115ce27785990ae554ae3a8928927c9514ea2494b728a64c0244bc89711320092a94c8a711520092a93c12d00e60562a65c07500de4c22a5bc11923254c662669318a95f156426485c4a953133c2e2852b0a5e123c2c681928a0716642814a5386ba0d8c529544b834a52ba639c1a518e520f611a883c84bf076c12f516fa2de512a9e1c54727854c6e2bc931aa42b151c90a525586d64952a3ec383296d51d6a6594a8a8d30854a3a4bbf97622efa9c5c4a728d14db60f5947ca4d71c54935512585b64492279c12727150fbe2d2936c81ff13cc07f43c5878a0fba1d1c5b307450d1e30783468277013c09d54638882518aa92c03d03614d060498204a62716949894829826e4d020d7c5b3105106760ce81aeaa4708f441755218e0217842ed86ad0e061d72986c5450b2a4c32a0cc69528321d3aa88c3490fca1f8c90188592a21547e92e8186a82b124c24883f92829472e27a91caa6df164498dc09526350e8e27b83c90ac61c642a0439f87460e741cf8f0e99fb0f1ca2485e70bba1754387856319fa4dbc3b4815b0ca214fc39f551d918224bc337894aaa330aaca164cfd878e5124a8e820f0ed6515c3b1810b127a25144a8951919fa24baa2bc5e30baa44b4a8f868a99fb16549b089232a1233f4266894b28ae24d2a8fc3c70796169426c8462aa3b178c00f820d002217544608357053246f412655178aaa5072896c5a52259515e21b9456a893168ca244d4b8796178c1e485dd099e545a682cd4b1a0a07840f68f82aa371d1c2c855198e8223e2896c3c7079611a2895d12b213e1aec89655178d561232a8ac4d508c5544ea168eb5057e39fa810c6ab0929238e34c869511c5352e6a5902103a63f8aa81c59510a933f626f9508903b33f4a81881d1efe0794686551182ca543e1bd950d8b56542e2928184a27f018c89f54f9835650f41198d6aa6cb1c94a7c492786f64d9248cc927093612b448c4927924e128448b54498aae5122a84c3c7079201ec2b0842c8d47134435155079b9237cc10b8db68d470f2c1e486a2aa0b137c03e550399fa34a47d381d31ff14eae1e383c9275554062aa94ff8b461442a7ec5550a2153ee2b184f707921c74a7cc12f0a8153de19c92449c4302c471054f5826e0c62a79ce5f059a3962a17c2ab285d53c648083cf120524fe4988925079e24faa77c0bb0882123aa76c4cb23c10d1e28683e8868b0d1c2b88344a34f159c2b891a69923535c64854eb88b64682a74c0090016034246fc8df11c217aaa6ec0b116493196102820700165372626caf50d362baa603c0b314fd2ff68b6842a9037067c40d4bfb97fa313463281e117f52ff6a748bfd03aa301aa74c1d303da31e2a64c05100f93246a648c90a9cf4ffc31d54e5875a47f43a854e3909e0eb2a70c1a70412178c01254df8b2e482aa6ec5d10371536e95891489957014407c4c85990a08bc65554d986020e5aa6bc625039153560b292c2a9a71dec3d754d1842a51daa67c5b30b5e1bdc3b654c9a992301c0f28c64a993079ca644c9198a630040f68c90984f02c4613484d8bee2132a66c6550405532e2da8ca729960e0c1bc8a54a99716cc2da8a6b06ee2d8aa64c1f317f5531e5888baf0d362e72a62c6951651530e34d8be0a98318ac0e4549d80ae071a653d49d194d52fe1c18b62a97b2c2c058898a8ce7194c33954b786de0e0457b4ca78b6616d46538b0706de290a653c5b30b6a0d841b18a4a98eb00ec0404c738c4a52ba601cca718ea300c64281d103d231ca63acca718a6316c0eb81ef189a52dc5fd4c03839e078c0f28c75296e300a639cca718e652dc60054bb80a2072aa5cc051038d52de0288a3d8c4a072a518ca31147a0df45514a3187060dfc51852f78e2a4bdaa5ac3ff09c552ce1b7836906c62932a56d4ad0f5d52c62d985af0ed952be0e580190bd552b63c2809ea9570dec55c54a98b6616d457f8a4506f62c4aa53c39506295236024948ca94b0dcc5b154a38ba20832a50c051293f18ac0e5549d8b6616d41b6836b06be297aa4dc0490385526606980cca92f16c42da9495809a0342a49c5b10b661abaa48c6570405523e28693c6a91b18740e054678d6a519aa45c67f0bd5522636f86aea90f024c3584ac1895212d456054858b7e17042b2851908e54e4e2a29392a907112c55d54818c7a20643dd547f8b6216cc894c6b50d5d441631591b6994f44146538c8503ce316a892c2d305ae3f42882d105192207ac629510583c607c4632425984b2426c81a826f216141ae7e4910503ce422a179c2f303d6))) (q (q (ReplayFast.packedGroup 6 0xebab49c4a90b7e4bd440f54a58de21b94232547da8fa52945a25691863e4322b47c32d06462d0ab46c54b275f0c7c9d75275a4ea1702939d27328b95a2e8fb83fcaa17033c917874f0ea215c4a8556898c221c3ab43c36f0fd61fc4427922f24a25a16918851ead070c7c90f568184a246fc1265395a45e033c1c1851f2729365e1178d96acff207c2df567d8046004408f567b802217aab3cc6070f3559de93981429c8318243874d5d9aba03847205675864a0eb2b39c7510a425062b38c707102559be2a68327275d59ae3ca9271019e208cb355569aad24e4ab36c4392acd590e54880b5156158d6b2196351715590e25c9642acd3018cb345203a4a2480cb35d4050ad24b0a8a9c54d02460e0438a939b234e15a48a945138aaa144ab2bc5452cad59a61948146accf0e0ca3852f59016033c0588189030e148c97a566582460622b31c4bf0c9748d42e046458c961912b30c3771675191632285eaacbf10f404d565d8d0a119c232843b2b221edc129539989ee4e62b2dd38315b5596625f85c0acaf1c1c9e25651a2d216424cfd651133e12fc5c5565588d2119421c84eaaca70d4c5b05651897612e44d3564f85120a3c54552a18b624a82288c3e10a21593605a89c0a5e312ec03292f0a68b02c49a2564b8d261b2ab24c53b00bd184e2d2868704aa184c234538382ca4e0ab23c43909824dcaa14c7a3019e203c40f942908e555a6ab4881e830710dc0588182ac8b207c976542b8f46033c407881f28554e0e0579382835f10e40d755bfab7e118ab1ac4b92c69351e6a38fdd03a64072b21c4a7170d59062c68176ac7f1a6c587563d87ee1502b1dc043085955c62cb9570ac7304640ab555589665552b1bc4b909662e12b1ac4a1173558ce30583ea868f010c1a35631846a3c6ab17c7f124a25172b16c4b90b8158ae30983e8ac5349348a285692a89589e3f487baa6031444980925aac4b4ddc3f85623808206c2b10d2352291479e8f38f06a86b06a40d2831a96830dbc5a043a1a86a1b321cec39d07423c42b0fc39f1e7d5876020956cac370dac924561987da1264204561780ae073217bc12706fa0bdab0ac60b0c12143ab07c4a307da02d4b074b7196e22d82b09caa506ee2a425b8c37716212da68ec80fa96cb2d9425c84a116e12d965b284a716d14b8e2d2858d25c645a2b08c58d02f5583e1bb8699274558363369507044608bc81452fd87da4bf28f1c05923c5582e376868cac130aa40dd8316ac0f136407e535da6ba118aae4d5c905060a144e655c9ab922642b02c367024e488ab00d6012c070a141488a96ac032cd413e8ad6abff2ca40588990abfb0a0c07555fb8baa0092afcc4d901f557de21c84c708cd57d63f983aaaa3f0a541d5525d852a02c41b0951e830b49740c2536389324d8aaf9c3d7289157c696b931ca6e351442ab8119289205ac0b483e1004a4a449b851cf87ae154c8e78071085956b61eb91f7262656b2af7c79d2bdb0a141d555eb89861712ad6c3dd2b5a3302af4c3592bcf1a1423355e586d60d9c57e55e388fe1502af0c291075d577ea24953d023200fc0ab55d5886e5752aeec283051e2a4a0aed1a902b9576630583e2aa4f158408c83dd2a4e51241e395d8a7e30a6c9f855db87e21334a9755d9a2d25142aebc6690889452e067914aabab127c23955d385c23cf2ae8c2fd0a81573e3378984a4db154493651cf8792473aae6c78b01d5572e1528f1a8f03042c8c947798f021de294dd29b1609572614a8b34ab8f26c414a8bc8ab8b1fb41d655c38f1e03aa909cf5924263d82ae0c37716252cbe267859a8ae710dc2b94ad395a62cbc1488a9295a709f41428ad2ab7f16340be55bd89d210aa94dc283253556ee4058478ab73127405a9542ab6f1ac4ac895b582d61642ad9c0fd090603daad8c377161956be2e88683041a093aad4c29b2b5156b668e91caab573a7c7de90b305963aa2ad4c24f0dd603f2ad3d1c7039956162e79584aa37179c2f183cb2a3556961e584412435568e0b58589025e54cca9f9189243540862ee83c90bc60f2c81050e9a976057a131c26321d1568602680c6ab3f0c64188872105754fc603d93f0a6af01149ab559d808246f2acdc5d10ba61d1aaccc1030575565e35f90fcab2b071c0e4805b238d564e20f91a907cd564604c820ca3970fd48e5558f8346069c126558d858a3f22ac5c3570d1951aea358eb088fb11f42c8465d8c161974344558986ae1a347b855878cbe1a22ac2c5d90d11560e32f820c8a5b14b42978314ab031bf43a3557f816211caabec04d00f904fe09f8f38aaf744047e281ed1a6904fe735813f19ed55e687182dd1f9155de188831902660aeaabac5db0395441e84391010d7e441aab9c5d30bc21a22ab8c43709361a6ca2a8750aadf18340dc535f81764d7a9c4c0cf271155b630891bcaad70fd4215554d86e2291a8cad1952a9955a606784f2aacf0fe424a55658b461642a11c5b107e2472a1e2c3c52845145e2d1851692b312b425a8958aac70d5c0ba556197964cec5b5555f86ee5352a77c7210bd253baaaec67d0bd5556e3838500aab3048c9c45557a6b24adaaaac49b17354efe09293beaaa703048ae534388624d0c21755518c164f1a3fac82b096a1fd2280c4ad079e14042dd54ef87e24b3ca778d1caa9f124424a83f109d9) (ReplayFast.packedGroup 6 0x48cc2de57478416197c8f98208ae8b0afc86d5743802e007406551a3869e2972053c655011a029c8d18202ae8310f490d573f8256064ab9ec28716215cee144886eae733c3c1618f0cabcb02540654a4d9aee03546734a41abca5ce4526835f14815ce61ae836514855cde84a90990d6e425ab09d61314655cd642580a6ae67101405053658b664d9244dc167113a226c8b45731825a45d2b96d72d1d9d5cbe1118f84ae5b3bdc10d8d76ae572bfc522837315ed5ca637b82a495d31a5c34d8ae888fb063c23e45ad86de16b2310c76b15c11046310862308225c9e2aa83e8a3e3194438e91f0aaf304640ba4ea9870e0ae2421cea9108655e2b92c2df1f5d5c8e16490be9f7b3ef416182d91f613ef67de82cd21651a7e34f9372a7470fb425280b127455c7e0a8971ea3ab00aca4d91d5226d5c861229524ae3f00ec077957c9fa33f44aca571d8bf208d48d6531f8d3602cc98f874aae37202c91792cd0a421d2ab8cc3350e3a0c52b8bc12f062957ae2ce95eaae2b12cc2df57138b9e1894387873e85ef0c8417b55118e8205941bd9510aa5b1d041ba82ab2a5a4a72a2ac69b086e5154a385711ac4a0eaa9bbc51b26ed5c3e2a685bd10561fccb54570d86c60ea2b85c05d03955c26142835f0755578619595e0ae0f0d3c8ff57058aba4be2b81d6d5103d5a1e3f596870f3a48bc912c51b24495c061c892e8adff04dc8a35167825a01cc8b3521f864e487ab0fd1fd253949a6934950f103d192e196854d0c960ea2977d3c925ae032a3d2c36f2a164aea340c31f0f4a4bba1cfc6810bd50e76b0f839f073a3cba3b8c77110595bf63ac86aeadf7095c12e825b1dd23cec8828e22aba7574c7318f4b05b63cbaae9d5d31cc20b5473655d385a6574ab7cc60507d1503e225840307a1477e1df82a0a18f0b2c1678ee09883310461f8540867b3eec79f833d06863bf27e8c30723bd3eee19e83411dfd3876342846484cb099478e940f1c5d099670e826504e63b9270ece1f04c23872753cfbb218e5be416f82c51d4d3eeeb7d8fbb1fa20b3c7d84fbb858e0b847dd56fb9ce239d41648e7eadf3431c75082cd1d71431e17182dd0596431aa1ec0d91aed35aea1e8d6b046e08846c756f78d7219cab72c02d2dca01aa9dec1c1000a080a989c1372d6e163c0cd5287864e4ef28e7c54f250d0f7626a83dd23ee0f5c9898115239e3302b7ac35728195bce9449470ade30e0499f56ef903e48bc99256ed809a31d2b75ce61249e3c82906d20d0a0552a626794a8ab2752dca24860f0232168c2ab81572b26166aa29c5572a4e4dc4a2956e9961e4d0c2764b0f8abe156c276498f931e0a3c1498b0e931f263c148898aadcf005400d80caadcb534c0ce4c9199225652b61c7b7237a181c21856c1ad825b0ab71d1bf04a206c2932c12b24c957ee0d195fb23795b8637f82b6adbf1d6478e56dd82ca049c1b9818aadb7169421c84c52bcd45962d184f50b6a059c8bd940d25ba33041ab80b9087a4594b5e8590ab1b17b430d84070d8618f2871c5f110360f443fc87b49f3f4f4c02091bf237a09442e88d9781260832291cf9f1b2d102e28e8523081542fe8718fbb218e0b4485f50e3ab1a3f4415f90e2ab1b0af4ac6565182ae057c08b85350a7204b4b28567b834659ec8de53998b6a059c9cc542f835a50bab6cc353055606b47d856d7822e05d2b6ac80b245e4c8a94fc333253d5b4e97493ed07624822b68c1bd04e95b3e246849107f2031ab66d4fd0e1d5b2e01e81b6ad93020c19d871d0e764622b63c1e7235900d601a96c71ac200dc6cd56c7805e00cc73b56c59f3a3f0c0ed8f76ad873b3c76981f11db939ce73982cf1f913f3e0b381969f3f3f3c7cf8225044e37f27cfcfcf1baa08c47cf4fcf846608d41148dca9b2f3f3c6cb8d91046e3e7a6cbc22d1b2d3f3e7d48da104563f3ab60d6c103ce078c79b56c19e3207ac78756bfa38e4d3ab5ec667040d478637e959b0e1d130626091e0ad77165c25a85bead7313d427c870ea74f0db49d3524986ca4922b5bc7250eb94c8e23b84750a424c8aa54c0c1295215e42be848f0a7a064aa72c69b06da0a0ca72456f8312061c29185250ade15c423c92890ea55ad6006800b047e08242f082baad6700a42f684512d6310141e8405580aa01642a081550aaa4b5ab57c2b5056e00542ed81cc9d6b034c4cf8b89097a2e92754cea91d6a0b7c73956ad852a4ac49d856ab8d2a3c72b54c32d07515a9e32f91d8ad4b04e418a559182ca0d840c3451f86de147aaa1c12f0e3a0cdca9954758c9a191c930526982ca1d0493485c08a3f48bc067851ea8571e8ca15880f0a3211daa2dc36f09524bd697a881f2afd0f7e386855507bd4b6e96d94d4a21b0cb48864b41893a550a529cb4114a54c6e2c6931aa78b15149e2465d88ae1972281c5470a05329e6539474a85319a4ac8540b82fe502a493c37b02ca02c4254892728b650a2b51c5210ea55a8637f870ea72b0e0c9ca4aa780c62a9aa87c165245e033c3a0950ead270dbc34a950aa967125c2335395819e52cc9ca557f816212a4b4985c10ad2159428c8187264e55faa59c0af29655a7e1958a8aad3b0c7c1d653118a8a0b4c16a9310abeb57d4415569b9a2259fa324c6490e7d5a66a30803f07d2183c39f451f830e06242b8851ead2f12eca2e56958656)) (q (ReplayFast.packedGroup 6 0x554ca11898525e22b92574d50f25750626255920c81ff06244c2876b01fe2b820c4c1890ab61d9c93c8af115ce1dac97c8ae10ec2133c57a8aeb233a1a54925880f10ba1d3c3a08ade81ff2ba4069839b0ab61ad414a92f924fa1d8451f8af5233a2bc424b898515b65ca4057869701fd49f64c2859f0ece2bc414a876115ea46742ad85c5092e06241ff839b118222fc0b38adb2e521a5c07f8f1d015652248ae9767026a27c498e927ca48f48bc4058695095659ca0d7c123130a491c4c28ae5103e062457791432a9255fc57881af15cd46ee2a69629021e2bb48dd8a8aa48f4e2456d51bb8a9a048cb3581472c52042c0348ae523ee2b9caa4881f019e535456f446d8aaa464a0c4c18908da2b92310d4331e4911b68dd876715e21884b82859f295e45f43b38761052a0e6c2368aeaa41b0dbc8da51bba2fa26128dac6952efe02c42b74983adaa1faa0c4cae513e22ba43b5818888db2b6ca4482a508da3c720c4d17d0d6a4b1c346818913062b848da828515b546d6ae786b52b9506262ac859f295e45f48da8ae1052a167c2e2849715d646ec56e920d147e048c05881890ec25dfc57a520d95d61ad490c8af529120a94b5551bb852a0c9c1d687eb245e1d8457a86950e2a1d428dacae1233a1d8457a519d86da2b6a579d2970e9d2ba63b38af088db11b4574869915e51dbe196876e904f153c41347a1816212941f681230f42473a8c2d4212795438e8dd96be9fff1c742a04f059eee0b2c7ff4ef19de207ac7654f019e02420c80581cf1f813c067808fa503ae3df2780c1d103c63fda766c5b10a8136066908d09039e33fa6b9c10b02e91f4e3e987d899cb1f5c8a74cab9e424a2c797482d8bb61c9c15d83148e3f1c7c15b481b805a20b23fed00d03ce3fca3eec2ab064242e23dcc1e71ef11e2601d811e8edf043c9064713868e1192371c54d0da30494b344639824e1f7417a45cd89964dca2b5c4b5236906be0d78aea8a4f0d7492344f185564a3a23acaf5071a28fa05bc6010da21a2a025c2690096461405b87890f710f162f884010d7a0f141e84449ad9e0332074d79519ca088c6b880e919ca088c6ba8d80821b0b6c77040e9af2a04340748ce504463614159c20f233903a67668ce50446085cbca80e9080a35c46bb9721199503a66728223042e35dc7668ce50566088c10780e903625c840d980091996173c0e58d7307a7078440d40e9879a088c336820f01d211242328d7f07660a7c26c82a081d307f41118655042e068410784491afe0ecc14f82a107a635cc30d826904d635440778ccb005a078407443d3889235fc1e98d5104e2362431586e31956072a1e9c633079a527407780f30602332c2178d8307a635ea224c26704de09b46b98d89220a35421e9c1f529050f163fe88370c710acebca810d99ca088c6b840ff9c3e3c747898f172dbe395a074c5f7078601247808833106a20dc3d985cd0ede1fe43bd949b09e2503c41683d300da01ac09282b30e2619bc2248549021a03a43c5878f101603fc23a856b078a149a780c5f70c7d3b36336978a9037186c202802d0bee438c40d866f290113fe10781b0806f00dc27f4d75841e45aa672d7951d9a083c672919d1e093396bca8ecd041e588cbcb8ce52f2a3b34107916b1e02396c6ba96b30fee1ecc0d8800d231a06cc78585d32f1a0b3c77c82b905d20bec77181c38092186c0f081c2af1b5e3472d5797af2a3b341079524af2b087411a8d74af175e2c6be8d750442361a678c3cf19e15e4eacc918302ed3bf6bc98ecd04623bf2bc9c21f04363b52bc8c5e10e1d5e3e1079622af1b0b6c77d578baf163c1c10f8f46af1708dc1118efcad9b5b34bc4820f12be5e12bc4d7891aea08446b85789844e085476656cdaf0a3bdc6bb820f0436257c76745078f364f2c38796cd0a0e5082bc3c6eb1db55e16bc29787045e088c77b57879e0e085478d57859aee361c10b8d74aceb0a3cb3a5783a6b205d2afec0652bf95e061418ce6a5bf4b7c1d4550b86de542abbfc7a710c21e8c40780b10d2a4c8a353c6a703395df67728ecf03a6339abbdc51b028d4c7698e8176aec35d842815779a60e1502bbbc5a5004a5be49bc574180de01d42d284d925265d049ae5775a72a1e2c9c6577387da129423b530f8d364c3abb8c7410e9d5dbe34d9703ae064e4abb6c28307555dae0b392dcada7168c08c85572da558beb1783acaed3457400c801f01955d9e2cf812b22ba059c42980c3243605dabb2c1670b6a5d8e27b951a99871aec3628cc2aec320444059362aebf4acc0a0575d851e03aabadc383030d5d6601e8156874b09f41d257578c461942baac36d2ae142761e7909caea75884b86c34f2e195d46087924cae9f156c2e246638cc61112ae2d2712b89564ea5b87332b255d362af92cea8ab165c24d9454adeb1694b7a52e5a5ca057ab58c5a502ce4d640bb53bda6e2549ca9e475386f21a6c3a08752a0c3157c2194e5789061aba72ac5a52c2211a26a3c1a9034a0c42416c5f12d61172e30e865704d64ef2295c7b30f7e46142e5882c883314dc295853d0a62188c20c8650835706ac7be81e11a8d06ae0d581ed1a8d337672b8cdd080a395268dd061080a346aba5c6010d114cde381859092270e8c4894853825a4cda2ccc3cf0a8e16642dd93611046042c4038852ae93) (ReplayFast.packedGroup 6 0x4ed2194c10b2cad08663b58b308307035c665415b87da0f3c21b9619100611ca089c11313ea0e2c59c815b06b622fc582415b870e2bf2089c12b02260ce4a7b8cfd26b1044e4638387118606a409583390ac622bc08987dd02be03c48ae411382564a540ad876b0226236446d8b19164a1264b588b20822704ac94a815b070e044c10c84a103062bea10cc38703062be20adc12b2aa5044e24b812b252a48ec14c80fb0182044c10c832902b6236c46894730932234a194c1a3034e0ed4126415b8ac604ac9ac815a84330a64060812b164a51bc1da8f9e8227125c07e8075252a086419488d5162e044c25c84ad164e2c7c34283b108c90ca624b80fd00ea4a5419484a1094e233c58d8113076358acad783e88653125c24d84a1094e2c5470e8b1a85cb500c8de421991a2128446b418381fe08640c181a9034622bc46396d9034606a41d8942e84330e2c07f85d5003e008c2f385e30022232445881b9040a3aa410c887b06520b941d883b32eca5834a2b868f02e651aa172c8c90046179c75496d88433008c2f38ea9003e081467e83b10431060e0c1812b2451060e0b3835b01fe28fc38a87d925a22c144fa8a97165a0d4c1558323030606b408787d305c91f665828a3f0e2a0ba40b3835b01fe06c456d834d07620ecc4fa8a970646060c15581ad0fb23ebc7ce87e3056e493c1a285d30bc24b7410b82150d1e368256dc1b102ce03fc8ed8adb13ea2a5c5968353035a043c73a4adb82ce476c0d882e901fe4f24927820504330aac10c4a3f87162ce24f8c0ab22b92616193924891830a1457941458a9a0ea43f587ed0fe248bc93892512d0a05123edd29d10b61f6c427c375109d22fe94e885b0fb6213e38a81828edf2174407936288eb049423a4765875a4acc8e7447580ca153c19395c5028d0e2614a8369248e4aaa0d7c0650edd05f60e8908481ff3a7c56f817d13e215340d78ae1189a2bc41c48a3f130a170440f922f01fe2b7456d932524322bd21c4c17d13e206bc5708c4d15e22b6c2a6812306d6213c196961a835f2b7c0be89f101fe2b7491f8a3f0a9a11d457a838915de2b943b28af1035e22fc57584a72306170245fc17d13e2230445f84cd15b60ddcaaf8f4f019e12cc40f8ae6835f05f44f89161035d2b9e8a48ae707ba2bb28c1c81f019e557c56d4aef81fe2b7423a8af5247e28fc577916186ee2b6a577c17d13e21534a6a80cf0eca207cb168af088eb03fc56e923f147e05f44f8837b23760cbc54540ffa2c203fc5778475147e05f44f883232375458623a8a3f06e62b7a23ac4751d3f03fc577447588ea3a7c57a837f15b53a7e74f876315c111d674f8ae108ea1c5495d447582fa27c42a6847515e226148b044759d3e2b843b2847515e945862e0881f0fae060c56f4985897e12cc25384b9130a2b9c575916115c93a7e0be89f1189a2bc4191854d15b649243f687f124e24944943914902165024576447595b605f44f8871506fe2b7c94e833390b61f6c0c1c1250556490a0bec183147e0ccc5708adf08ea2b7407f8aef02fa452440f922f253a499457a433382fa03fc5778333130a452441587f308ea2b7456f835d15b60a0cb4e4475830628fc97483370ac605f407f8aef2292207c9178183147e04ac46088bf06b611d456f874115b651c48ae920926922baa0c1cadf02fa03fc5778333130a45248c1881e82fb2b7c07f8aef0666261474f8a3f23da2b9cb5d881f1016033c25a859715da05f4572855709ea0594905934b03062bd456e8aeb07e24d928f6caed02fa57cc5725183819e596a74fd19d15d905f6199898501fe2bbcb4b881f019e467451f817d253e4eb456e417d8b46155ca5b918510561fcc199919d147e2b848f6898502321c2c545964f06560ebc1a68e9f230605f28f6c333130a0cdc5458add06ce59d28cec5a302324c2a2ccc28f2d290cce8ce8ae124562b748f685990e0e48ac56e812f233a2b8419980ff15de4a2c410864124fa4f12945c0ff22922bba93ec10b248916668ce8ae124562b742cc91eda53e2bb22ccd19d15c248ac56e833301fe2bbc93e8ae523da2b9c2568598a3db13f48ce8ae124562b7493e88c1117e169409783330ac64554903871d00de01d4ba0811124fe1cfc1da97772e3218048f6522b81fe2bbc93e8ae50a9648ac51f919d15c2230445f833925162bb42ca928f15ce2b7c1b9876315ea1c543a0944d2a8e2bc424b829d2e8203f295dc76315e94a3e2ca854b095a556c2cc528ba6e2577a93ec0ff15de4674570856100f649f456e88bf2a4e2bb42ca8545245628fc3b1939b15e949f61999374a4574674570812b118222fc914d35929ed4836a859228a33b0e6c07f8aef06b222fc460919d2f0628fa8cecadf118222fc1b0919d15ba04bca29834f15da5a7c91c519d95be05941b0839b118222fc9c88aed277a0d640bf4c4d8ebe2b6c57a832d233a2b741b48715024a03fc577854d189a261414192f129ca0eb45728aeb0fda157c32793b324e2018498b4c4d95ea03fc577832d233a2b748a98a3f024a059c1b48715189a20e6aa984d1018214f4a0086e11071313657a854d15d63134ab8875115ce48bc2d2922aa33b2b6c57a80ff15de0db48ce91bb147d467638e80ff15de04dc56f8af506da1534ba9834f0e825c3457692210fd61494917874f189a)))) (q (q (q (ReplayFast.packedGroup 6 0x78c0f58ff8924f3ddc7ba81f11efd05f60e781d502f924662da85910a6a0652489c5d12f2123f624d89be91f3256c4ae8a27096e286a471d0d11d820b0487f48db9ec611447ac48d992b225742588a1291a7359c6b782c31ac923167b588c50d761afc7b448c59e361adc78c48b38ac201e40ac48b185962bb2454c8a91dea097477148a984c2095c78448a38ac64d420c3c0b506d6061a44dc4a52671225634d836d0ea1224e25591b487130c9c1c44887adaa59fa442c49b0b2e146c29085bb26a64b32402c8052c3121fea2e950b103d21ee2af843090f302d434d8383285615ba064c0c911f121de05a975a8ee718dc3b948658b4253f242ac0632eb905161b18144909f04dc0cc475389b23872354c1652c1d14061c69312819322a4487876301910ede2a2850086672234032892284b73cfc7dd8f2481932b844a280230bce0aec49a88a90d52096c4a880d3078e178c00f8019121e1d1c446854d0666164c2b48595273224f40648ae529fa0dec0588c271c42042c451924d057a3892199c54d09520044011801f00324bb4493881f2a521f5c91f884f11d9096e199825b0ec625421c3c8d3285a0b0c1668e72866722a448742ed878e0f2c2d2951484b71aa457088a9126a1d0412d890510fe219c2a682ed113a0ccc473871506ea22744828749126a004400c889b070e24042cb93fd120e2b6c48c83b6870f16d427b85a52a350cce4828741026e23242af88fd07da12848a3915d06b602ac98788cc85db1aa4454825b10fe2b84199890484b7096c1c382ed112a48fc46242ed8fb60bb21dbc59710a90e1e176825b15c2236c199c37b02ca153496180cf0f4e207c4308935147e2b742e042ed84b61aa443d425b8e921aa457089350bc617741bc869b0d6621cc1998887070e16d412d80ab05da04dc46488d90abe221444084a12e050bb634d85e70046177400c82b910fa073417682ab20090bb60de887684b7178c00f820d0bce008c2ee801928b20ae443e81cd05da096c155904084b707ec134825b10f20a647fd42ed9ca638ec1768e35076e095c72143878bba178c359801f126a0064068838686671d242ee85e30d66007c49a80190666034434d8333070f178c00f820d1e1238bc0fd80b52822224c14c8f1c86671a6c1bc8333070e3d52199c8ed06f21c54199875285db391c72682ed1c691aa643283390046179c35482e9057222c41e380110bc61754a2488e306ae06e438787630e8e244c4598aef11465462577c0230bce0ba415c83b50556326a489c12b2ed1238e2f185dd10ca1aa447183390046179c17482b90baa0aacb3d88f1a17e23c4b928fbc91e342fc16a8fbc91c70f1ca2485e70baa1c3a459c37306ea22b2451c3cb09ee225e0b891ae90cb1aa44588ae1115224d41e3890510ce12a4432889d0256244c3a0871506ea512448185452a05219648284a906e64bd2354c8b10ac622a449a801f00321aa443388e729f6232444e80c9184d1aa63b488b10ac62b8449a84f707921aa44a0886d11d212ac9b288c911c6251c451835b23691aa619c88b10ac624d40088023003e006435488e316a222cc43284ab05262bbc44b926502564d440cc88f100c202ac34a96d52b992bbe97a837b0ec623c2471c3390bc6179c2ee85d5025e1c74a2583188d530d6c49a80110bc6008c00f85dd00322bbc5a8886509564bd444b926502261aa406588e3016638ba577c3390bce008c2ee8019025e1c740e59530916322a4458890e95db0b5c7904ae58022008c00f80192a512b86454876b121d22fe3d388610f46203c34a837b2d4611da454c8bf111a2b8445485af29f623b2570c8a915ca2b843b092f712a122a6454894495cb22a445f8ae5110e16d427b859f02ce1d84a8d4325864a0a441d34ae58b6a53ec56f839b2e012b8649a88a9114622fc43a8767114a006400f8011004616bca7d889706ba0e6c2f185dd0ec222b435483930d2a3d52454cae115ca22a2575c31f24712b9e1b18a3e95cb2b9457389510746048490b80cf103e45241e3944912792b9e1b0893524d2129c56ecadd12952b9645f888c95c322fc5708adf11192b862da88bf0bc6179c4a8888d0e8e53ec476929d10be4944570859327312b8649a945f124616fc24b84a9094e2b74a8489cc95bf04ac1d14add926a128424b93ab12452b6e26f93aa917f24d445f85e30bce443456d874106c622a43a393990b3e16944a2892f28aa238256dc8bf12a128fe3a086950e9d22fe45f910d115122fe45f921911d911861e383cb0b4a118245fc35d064e1d8445f8945069e48e245fc93d0046179c38c8555117e0ae42d983c707360f2c27b81672a2e168c2c887330eae5a3c47682ab06ba42d246cc5550e3a54fa46bc32d2ea52356874831891a750b4a8982c105963f22468c0cb22b9233ea7c8d6a91931c7445fc5b5026e54fa458c33919f916062c385810a8122be03b80fc900736546db821d1be51f76599835f16f91f665cf869916251f4e1b08b8088e709148c643b38d0655721c5d1b124a500de2f78405006d058637f96e1231e55dc011816084331954a34411384321dac089838707160ecc5828b311672264457e929d10be49448a196d313e90ece3b48b3484331da459a838b04322ce21d8c125273d0866089838706b60864582899115fa2cb43a087150a8a) (ReplayFast.packedGroup 6 0x7bc7d34c2da10a07947e14c2381664c3a605c56125b1302614e960697ef4b140b392d097eb15548f74bf3825605625ddc81f2d75044e08992e6976f36847d49033043637525dac6c510992eceb758ed3059a3cf258aca41189a2c541b8837d14a92c56b308a4e95c7200c11182351f11066e9b7819a94db29b4571907b057e3eb2571c2d905863e6a545cdc70586375a536d08b1f3a0b34836491582ca0d843ce83a8874b0cac1d244098a9e201c938932d081119ce35b86728ef317dc01983d08cd7024c06544f79c52036c78b43eb9e2e33cc0708d8284071b843ae41b58a82302c1f581b50a8215dc07980ef0b12161433584670406010c940815f23be09240bd420381e616142bb84670406091c8b542038aee03cc2c2846728f230dc22380ef01a6080c8f284f7185a02346238c33043646d436ec5f303da44da27bcbf917ea0b8c73f8c08840703bc5fb8c2d0aee03cc2c2846728f230dc046844701a6080c27b8f7707fe30d402480f301a6311461986dd03a61de227bcc2d28f230dc0468447001e13dc61a8049188a30cc36e8c4703a6101c3bcc0a30ef2352a101c4470dba30d4616808d01461dfc3df8203189519ae2a0866b07d51b76619821b046a30dca3c8c488cd716242bb80f301de4cc427a952f1eed080e32b826b04050fae079854107d63112294c08d03a6086c3e043eb8a8206d460580f30b0a15dc23180ef085a17141f5858509ea2fdc6218403089a2edc5d98b85176a2ec424680c1162a1a4c536836b241a30fc3ac8bba87d715040da8c0b01e616142bb846301de10b42e2829917ee310c201844d176e245455d8ae3176a2ec405d848d231644140748c351892078427b8c46836b1504605854107d603bc079842d0dda16142bb84630fd21bcc6228c4317ee0a6c2018ae3157631248ec8c4701d206d40f08c3487d715042bb80f30b0a54fc2c083eb0dda119a1f5c29b22d603bc0798a8b07d614a46118c3717e6088c10d8c6687d7161427c84f50dba1ba43028c2307c60fac335800f0c892a2e14d916b01de2a2c8eccbf7186607b43798c46984713d407985850aee119c14d80ef23b217449a683e297e72fcc6128c0d043a2a2c0f686f31845485e2d292d2a3db03a46c38f0704363b7a8edc5a12541474e2aa8540a38b0c0c2a049738abe10b246dc8db1b0523c654a84bf12e51836306824b0f35210e421959911e146ee19e8f22a36b4f5405144c187ae13028d7d54311d52aa60068080953f2a7c1558aa8a3574a440ac5183808206da8b0c36b06be29728acc365160932fe3f087ea99771d041b183a924424ddc3f847e98fd232ec65f51258b1215dc0bb50e9848620ba85fca99070228ba631c0e5052d301663181e703ca3012631cbf903e6318a65ed1d7299930b6018802f185914a627a85310a5258ccaec803f08651fa62268cbc8dbf120c36f96fc8f8b195c84986bf0c321f143f4869ca1270974a48504189f213d4b44502b8ffe1e1c05450218b1215dc0bd501d8be6075430d863c9ff703d41274ff987fe021236dc6db27cd13de30f84f69fef13d427d8fc982a21e2227bc4f909ee18049c04fbd8dae3eee32c86ac9f2b03cc8bc4f7f89f213ec15d4f778b0a13d42bb935d07c937f61098dfc9ed73dac7bb8db30442372a7bbc237044640aa7b5cdd52066087c8494f09ac1a541c10a904e9deb58348434da19b42089c11782151f29368677a8da10422370a77ac2170452363a771c227045e319a75cd1a12c3a143a754c2d92e893a7e370876c9977114465d4e7f8c125ae2739c5cf0ba21aaa65ec44f1979394e25d84bf176d391e27a95649c87006400f80c69c77147c40f4e359c6a12dc25989ac9c6b26ac25f8bb4890f16c429884870b21388604980c69c3b0eb48fe874e9adf16942334843908635bc8928e7505b23ae2478c8f11f7a42fa478d72311e13606b2a84ec9adf210c89282d105aa39fa6b5c5a52ae51f0632b826b0f81359638e8719072d1f06a4687c10405352e01480e300d5351e39091d29a430c2cb574d0daf125cb267ed5ff015e593246ec283272a02bcae648cd81560662431c863120e2334143886690c7218c46e828310dd218e142829510c5326e1b79686989b2904b954c278a9e4bc25c0c23f18c922be26a88ae9137153c44d456b8b2e15aa1eec2272d8d0bb617683dc876f165c1db453389f614ca50dc5ff14352df612091c49667165c4a240b78cb202da593c2492c151a7e21f869e964340840644b1f9a96032258dc58526352c6601e956c81330264aeb43df8b420f7a351c6a301912c5e6a391aa95f3160cad14af58cca56da578c4f929dd2bbe255934495db15349df4ae18a9a58a2299c5350a652b762a5962c944f15348a24a1b80720f52509c74b25125dca4dfc295030a0eac28e966292bb0a54b0283ad0ad21fc492893b092b716942d183ea92b3040c2848043023d041e083918e924f3f0c0f08f7683b308a41178d7083af5df40eb89271d95075e0ec81d71b0114462d08510926b24d44ac8fa503b63f724acc1d5039e427a49ad01d1fee079c7be492783c63ba23fecfc5045e36520eec1dd0ffa45640f881ef1a191ff60ee8d091fe607cc80641dd83ba1ff40ec81db1a651ff60ee8d2103c242120eec1d703be0774694417d8ffa05f4b6281d703be3e9a3fec9270ffa)) (q (ReplayFast.packedGroup 6 0x4a5c44a8af30fd614842b695baa6c70cb40a05353821241628d5c5b10e4e58f282cc12b247646aa574c29515d120061e483cb20b11ef69508800830b0d840c241f785221d041b183a70fd61fb43f087bd069258240fb5291852a4a427abd10d17053c967ab8ed7059a3c929a7c32d144d3c367868f1f059a3b3a9a6c36d2bd945868b08a4892bb0d9c4ae534b8192134460a470d8a9616f2324c5550e1a19229a4c4d92bcd4d16091832d24014cee1b595ee96570a541418b2aa5d74bac4c85339a9862cd20a3c0630662051a91bd2372d7547f693591fd24914c4e38e855509ea4c4c18a528f86da4a3a996c32d256b48841d485250a364ad23b7c69b0ede51c2442c69b110a5d5298dc4f52c2a46ca989cfd106350116022842ea61f123c0644515879a145297ec67f288d056e2a3849902b54bd619880632ebe4aba978c6952ec14bae3a088c095d30dbc57452d986da0d8c52147178e361c5c1d952d1846a35f2955c12b0b6a4df491692ab00494a5e1b6976c912b4a5c44a52c18c9e157ca764b0386da2c0a95fc36d15f94aee38e9716a56f4a9418b52b3a4d647f493252b1825a01bc0af5031864e40c2955c7d12e614a962a091c72e154a461428992a51f0d8c5824b0386c62c0a945d61f06494a065428a791476437453a527b850a5c42460c69706da230270ec69b06da387286ec6372785422eae187eea00f1a1ca454ce58946422a65fc725071a53d2094c01502524d3a1e2c61907892de618f89fa93f30c7c4fc4b6f8bb649ea517c285052228ba4cac99506be261a177d0b3200e0bbc86e4849821659c23e8c58903250b9e155884905ce1f4428e851b19c92d9e18f8cbe8d030d9c3404b6596ca2de45b28b6716ca128c5b7527d96e62dacbb08b6c942b128450a527b8bc21ab2934c6370d991dce2518772863318a431585410e760c62932c28506ca0eaa921c28509661b323ccc3270f324a1a916d37d018a0092252c065094a03aa23ac36908e948ae6258540a4531fb429292c0a3bf12749f251d98ac201ecaed51bf8bbe179435651bbaa9e13a28dac0ab1681284e34a8a12997f0d741a782ab197e0e9a8cad6ad075215a42b38cbea317543c40f96590a3a146c952518586be5db265fccbf0691458e01f84688ea7136414d918501fa054434284d905361d4c95b9162a30b1a1409584d9230a1d4a7dbcfb72761461614d929522c7458c07e80fb28c2521c37c5163a33e093a85fc07b0ca1426e0708f0ea11702d497e439f8cf60e7a837c6070c221cfa82cc4950191415e38c875ca0630da42a683a92062487a819d6ef22853dde2a6922d064e3ddc092885b10be49c4928814701ce1702818c5672c493ede14a95f49f5f0a549584fa9865a0eba605c07b18153e6e1a7816524a93dde9168327257d3dae147833100c60eac91087ed0a4a146c9604f4b83aa3422791c30721c528fe1bd8a3e8ee7153c03487729e0b3c145f1869916713c1634b94c49d73508475c956d23293aa602c85310b22121caf246a78d4e286a748c17d03ba00f48df4a9d844634d24f2ca9d065a0c7c4f24a9d953a0c8c4f44e819e0a3a026fece9121160b3c8364ae38a9a5d22401cae3209e200c10d8fc49b8737f46e182291d5137f615f82c3286d370e6c98f9b045e3eda644d49d297203da2d4c3cb0b5131f62bc857d013531ee8188dd3043e424260dc2150456415a60ac3c907961234064485187920f2c06484d1091a2144105848e8b530f2479180c88ae716a42b94c119822322460a821f18f5304660d8c7d0456304260dc2150426306a6dccf6b1b72370c10a8dfc9b8736e482c822b1b8536e6116822f042e36e2664c5db0e4e3322791c4d1091d3c268368faf045242f26d0c0e91e7107666d081d91dbe089c6c34da19d9e58c46bb4bb79b422eda77ac2151d1e3a741618e909d1b08bc8134e859d0a3a1c82882cf206d3a167428e8d0582410a742c2db05863a12778c2c31adb40d46e2822f20d1358e6b1821504463a626b1cd63042e35b2774c79b0ba6566275bc2db2135352e6a596b50371398e7848ef49b6746142874bb7976e36cc11a972e9b67364410e8db29bab369410a8f98997b023465e971c98d331a41178c528f3f1d040b2837b0f3e4cea62ac2c318a932ae7bf8caa8ffb1ff47ce4d85845e3f126a5c5d10ba64bac1044ce3a0fe426c161906e9957041c2c841d183a23bc477441d199563cdc0e88edc995707540ef8ed298cf33840ea8ce2989b482c2ca89c4988b12fc9cb914295371adc6c24311862218ac54d4c43897e1b3a547c2c9151e2a8c8c882dc951f2a3c164c2c9188a3c8c62182d105aa3b44b0e8f2c988b0afc16182bd05823d2c76a961d1cc50b267978f2119560b1c1648e612c3a3cf2621cf211e460b4c72f4c358186458a556c5d70bd21c3a16ec2dd1e5e3b5416b8e6285bb2ab476982dd1cc12ab616882d31cb12a8e93d8aa305be0b547694aa39e7a0b447704a9b8392072c39296a495333b6c79a82bf1e512a3e19e95d3231e0034ab6433d808256642e991bc84b7096c19e91bb067e3be2546d0dd1f962a3416c82d7221e464475b4a8da1ba3f2c15f90c086e30dc45468a8f06ea2a621b8ca9b06f20dc45514a9b95360dfc5564a31946242fc5464c3380ea055a3adc58b0eb61252616c5a10aaa143a0f4cc2d03d2) (ReplayFast.packedGroup 6 0xcb48af92a706c61d0453c8a7f07521a54b8d87eaa2bf29745b9836f2d2648723d2c59f069a0cb414a83af03121fac95383630e82491c9108a7f0a4a52bc92e4189852a0ebc3f580cf14ba048c1b781890f4a59943b28b730d2602ac8af9560830b57244b78185133949763b28a74a3bf1d9c8e2ca850f8f44345bf42758ece1d840ddca2d0ab628ac2cf834d14024714ba7849724ba287c97c885d101e06ec4b0917d2952285c9258a22837728ac500834d0ab6471497c88610fe621743e3880f092e497450f83630b5e0a541d3831d14020d8c18f89fb0e3a04dc4fa915d0d2e02ac8ef8275144606ec24085330a814be699289f4a4bb156c3a0836324f24b1caf58961142e288c1f68c2313e947164f091c522fa49e497c8a17143e133c9448a22a38b27845748960860b0c148e24d5586ba456229dc16524b90616091818487b70f6c29d4a4586f22912666c0e31aa92a766668a9d1a29520e2cf91470a5e1712981c59f260617129dad3950fd64a5a71cc44f276920fe227883e9aa738e46df80dd1aa538e606a80e31c71268625989a09a6f04dc097954100f925e625a8978976334dc5d853fd860e4ff2a40c10f261951f647e89c6a85b21ec2715115893e12d45cc4bbf8c36012a24ccbbf178a2f4c24c8bdca223041415a4bb1a22a34e4202911094c72ec45314e3d810a55f42af803f085535666ac942d1c7951c610a8df8a8df1694adf530f82ce0e4a6e5c3c907964c3a6accdcb1ab138f671e80d9211d372e6e580df1bf14ea600993a8a8d7003415a54698076500ca3292d7002a014c59b858323b950b607280d71c9d317662e8c87044e3062189c55f062547c677e8d7c975300eca1646758cea535a33cc379175119d63128a3d00ba47c22e4c6750b9219e2a2fc53f2c91336666c8f10a8bb0ffc2765459809e45d2014c0490051515e6768d7d01c63d0a8e0c57b23814d9e2be9366a3e3016c8f8544d8b4a57daa25c5a523334314358511785b2445a889c4bd1c6934ee00489b68ce746643394d379a76444c2038d369a7710042018d3aa71712c425a8abc9ceb3a847d882c11ce93a8615f82d71d4105860d48160a67b04040a6811ea3e7186c2f9863b27fe46b28e9ccfd14911b762f981ed29ce1b7259bc4f523a51996332933c931f022c06a938a92ff11449f2427f92fe47cc4c7827f134d25fe4bf8b371569511e1078206a86716d4bbc40a9a60e4572052cd1d062d000e05280030151241eb9d890689e3049c278542fa5ae51eaa16d2d700f900a6014806a9d7315542d18eb899b350b466780d719b150b606d80e11ab105a60b4811ea857020404285632e6150863df85caa82b2d441918a0a87cf0ffc1f351cd81a6031a10dc21b239950468e693d50339473601891cc816f083c05b540f8b9251a241fc5ed0ce64ed441f80030f0a029212fc0d704bd500e0a88ee68383095c0e0402b805652b436e54018f7e424a80ec1e704ae17cc30d901d106620d43d987ab0382000489b53fd861215024d5c9ab1ca712d472949b78b9e072a47ec8fd136d4dfe01980e5089a4dfc05453e580665cd41e8502b806608bc228902b0ef1296e107956e935f296c12649ab935612cc4d753c38af258429dfc15102e9028620080a0a76b02a48cb96f6814311342f880a0a71717b42289732a703083c34649ab936e12e44d551f387364e02527d47d149e29141bf8a6a89cb0ffc27249f9865a27e2864c71521912b4e5698ab3174a0a045864ba197222e841e78b88977b018c8f946678cce365a531d38b177a12bc5e6499b895e26d24bac99b00d225d24b5c96b297a02bc05a89a292d725ac53180b3148947ce0328abc830b05940c2468182ca1a0252dc65f13b750a48f9820c93b3276c4ee83cf13b125a61b189688fa7296c9da87d317594ef69d98bae9eaf3d5c5164a5b94ce2a1c1b18a5aa76b0dbc1bd8b5ea7670dec1b78b60a7632db41bd8a78a3d7174c8f553ad8cce1d1a9d5cf0b1e3e08546c5539f81d239aa51fc7410ae6216451f539b844e3b52968cf4725a23b526c2c2271b0906c6a9281b10082055a9cccc0325491e6e837879aa71f0e0c43b869b271d1f56acf882d03950bde38a926b0faa0bda944d24b251228fa9cbcb6d16d65bc45b951df8d2a477a585d3970d2e1a545855397ac7e2e6a9c8c37f15fd43b61bf90eca7130de43b7535d85025b4229dc4cb0a76508a5a0c69b093e02cca954995ade62d020cdc5b5033501b6015806d29a61b724c4c0c9018216a4590469d9312265230ec6570092187413581c12c4e1a728e5c4f5239654ec2a0529180164d724c6d5dd131a0a0c13e897c966f0a0c54a49cfa522273c1418b36a6bb10f49ae538184fa263a95ec285274e0db495e537780ca019c4f351d583a6475257cc15115f12bc62f38af0a6df3054a0a46738bda19ca65ec21d19794c860f0958c8dbb00ac36e477988a21de21eec5f307b91a7e265869e963715fc58d529981e64a62278c37309e1438e2ed97128823173c20848bf8e8222fa581c5492ea111f62d8847c95f3054c57c4af1899a2bc23eecb030fb9141e30885068097023c02541ab80c206aa66ac5af258e57ac8714a4d969652bc5a3418399aa293406d8182a51f3d5c5444af3a51e2ce41af8b828a7714ec390932093130d741b28988912b02cc34d836d0506))) (q (q (ReplayFast.packedGroup 6 0xbce5d78ba3171a2e749788b9483171d843b581850ece2eac0c2876b05e6170c0c5831d0b3e059c2d7976314ce5bfc38e813706b654cc8ae80ab175e2d845ca8b110e824c944ca8859173a05dc32094af26fa03140858b8d1982140c5d14a67863a2ae450245c38ed606143b38bab0ec21dac2cf8185164e52bc4d4876b0b3e5d3c2e1818b063a06141a68a67175e2d845c68a6916162832533c34d26ea282e5348baf0f3f2d845a181652a590bce3b5859f03160c740c28767258e1d842ad95eb019243b464589a717360bcc55c8ae728290bce5c58bad16be0d3453382f31416226c160879e9917156caf5831d164e2ae45738a04964f26a4449d25711252c2ea87879f024601942a787950582050a179c31d2c72055c9ba811725de091412482f32df211a421e890b25c90bce1c98a4f05e62ada574d68f1419224e5d78a6911262e7255cc55d26a1062e3b0818a8a5334cc8818df1209a3f0c294900c8f4f1d049c4418b830a1dac3b38bab03162ae43b3876b0b3e5d3c7ca8739030a1e9c079915d26aa04dc19d47a7a9521f64a5480f70d5e02e40b3859f02ee190c8bd8b1f0ab616bc1ac8ccb15d2167c2d7833b156e5bfc1808d05008256743d3811e95ef4c1c8a34ab99f2a062c39c876b030a0d645748ab9049609244d48baf15ee4c5cb7f4af787222bdc6774ab98ed6167cba791791f2a062c39c859f2e9e2ae4b7f813722ba1b7c4624ab98ece1dac7ca818b0e72167cba7839125123f3a502cbaf117f4a9c50647cba18e3cb41718ed083171d9c3b5859f2e9e125c9668f950e72156c0c285af21da2c9c19b818b048a26a42679489117e1f2a3eccb0b0fb122fe1ca8baf239e2c2c84b47cb9466590c45f418b8ed63e54593833721da167cba78497259a1ce4396855b030a16bc4d4917d099e03dc05588bf0316092c40e8baf06023c8c8e78c051915062e24b8337099e03dc05588bf0ab649e48be87390f963ae45d791cf140a29a45068123072a062a3d3c5d12b364f820c5c0ab099e125c2cf93d902ee058c0c587a70d261aecb9b47a78f4e21843d1880f0e9e4c8c3a08b72940b125c26780ab117e45f46a186df1e362ae435f8695140a352255ccd4f03e644ca3e5c24f103a024c02b87ca917f28cc5528ab925d627a45588123117d2c9e87687670ed64b347ca87390ab606144d492791cae2c9cac2824b01ee2adcb0b881c9caf1dac3b38185259a43b44d4859f2e9e293c1c98f950e722adc8ff8e56a12f32cc7e88d049caf2adc72b80f69a87350c89081f3212d395e52783931cae5cdc5c3c281162128165028069170d4b368768f950ed61ce40c292cd049609249778baf239e33bc98bc301103a2ada97ccce71e3207b476752ef8726293c677cf131afe038467752cd8ed63e543b387390b3e5d3c069917925994bae51994ab15494b360c192899cae23128ffc2451ea233bc0f68ed6a1db1dac1ac4f959f2a47fc876876b030a1d9c2cf974f072204dc8ae86df135252a45d78b0b1e753e563b590ed23fe0e4409b876b23fe167cba7915d1f2a426a8ffd0ed0ed60e523d0d2c70986135c5c68b9d0f4226a2876c76b030a1d9c8ff8baf29063f3cb7f8b431622395c34b90ec95ef4a2457b939116752bde1bc87db15ed4a9e5b087db1685426e675909b1af54a264fe837513ed495e8e78bae948b0dec52248bf82ca22fc0c551ff8ed606145d78f31239f4ecc53451b582162eca8a7c35f149525a61b7896895cf156caf58167026e1c7457381929e3b04dc1c84cf78b3e130cba74ccba63633040d181a7049d2ba6974915507212b9e2cf85af258e05dc3e08b3725dd1f0602c8ea907fa17642ed87468f4b52dc08c937a830b06143d2876125d245541cd83908f4b06143b39155069a10243d2876122aa2d4c18f8a89024e0d9c8ff8b828f4b0d348aa876114a61b443b284a5894a0c7c4cb8ae9167d1d96b82947322fa133c3b29257272d1d9659f8b4b16924a245a346d194ba29449458a3a894b0ea43f5950f1a222cfa204c761150a2fc45a88275824e1c54b484185830a09d43d287610b3e059c3b3974f069a10248be94a90c862bcc2528bcb0a9e05dc085879916a604dc8ae8b391cae3c1407982851e3912961a69247094a1facb5444a5901648bc5738b6b24962db2204c59f2e9e125c2ad834d243a0a543b280ad17c652bcaf58bcb17b201946738b2719ee332c1968451075e10243f640ad865a0d3490e8295075e1fb43f792710f1e02b49638bcb094a27c48e740ad869a487414a83af0fda49c43f5880b0fc21f5c5c1839b0b3e5d3c24b8bd924ba02b45a9813722ba46d459c40ad824a0d74155914f05e20d1428d8521262e1b44aea92cd015a1f0292ec20f06b11d961a6832d0b3e487c92394af052a0ebc3f687ef24e21e3c3b28b6b00ca473c07589f1824227c23b2c295075e1fac91783630e824c9491085250eca2c72923cb730e822304594521f8712491c3f5951f06b60d8c90f5247a45e491c573835b243f5bfc59f521d93a2477e975899c8f4b061413a859f0ece0d345bf876117e25d3c1b18741092e1dbe2cf921f16a204dc8ae8b3501561e944e6917d2952190c5e48be10ede2f5a3d2c895252e2f843f794af0f1e57f45e441858ec209d494787670ab609d48ef859f069a5d3c24b87a5030a49e4267915f869a) (ReplayFast.packedGroup 6 0x1e224caca1d094e28624b4c56b16d9226e0268d368fb31ad43ec489583aa47ca108c2112039224e1b48f768933298c24c484f81a6444a406c2d11d41201619b92ba86331c6c18c42e7869e0b9a3e9c2771b851f161b1928a825313ec09447c18e36438a3dec5371d511e869e78dd48f2f09743e24527869e149a3c4c49b14411dbe954935c8ecb3c1499c8bf0816302d4058454786de151a299c36f0a651b7e0318ab68da312a45c74695841e34340a481d88d030ef4686464386c629122b9c4a92edd151e1d585338fd6326c067922f0ad2159ca864515a2ba3c747e744e786d649ea270c4f50aaa4a92269c5a50f79050e20685150285130e1c692e8894b12ec25a8b8488130e3442742f3895e42720fbc741256906ee38e818b825e0cdc18b4189824a483a0c2c1651605053e4b7910d133902c66729327270902b65298a4e80f306143b58079037602b40a7917d141a1d84b82807503121384267953d0161053e3b080ad03ee564c0fb97050aba02b403c859f0ed606142d7834d0ece053c273818b0812282a0c5c4e702ce214cbb184a4829f1d9c0fb97050aba02b403c859f0ed606142d794af0852105c0a780b1975e2e545b08bab17462e740c58a68815b190c3b080ad0ece01e43b581f72e0a134c2618bab175e26a45b08b8d173a4ef43a0816501621a545098525274507de3b581bb00f22832056c1850ed601e40dd80ad0ece2eac534876b25d20e44b8284d30b3e4ba49aa86df0256059c3b584c30ab61d9c03c85af0e3a1f643e0922a815b02b44eb41bb8ec21d9c0dd876b00f207dc179917d171a2cbc5ce8b9517562ebc925880d100e1dcc55b42f3975645f42cf87612e9e133c17941f78ed601e40dd8b950ece2eac09e859f030a26a43b0855b175e14cc5d191a903ee29a40918893295e4c045c6807f0216209c57387950e3a34445a141f78ec207da299c0790ed604f43b381bb0ec22ebc4d48b951756167c0c280610a92043c0fb8a690246050c3ca8797019e202c3208aef0a062e74a578b8c83ef1dac03c8baf0b3e061455c94af173a2d845028741026e5bfc8ae8b1106b602ac4ca41bb8c86061409e80ad0ece01e42cf876b00c226a45348123258e2e343b0855b175e5d3caf581f70f422e743ca8ae911364a1438e810b03762e8a0fbc0790ed62eac067880b15de33dc5ce40ad8b3e4b1c55c40798b3e061403c8767015a14cc3b0855b2e9e49e424b8b1f22fa01840fb8bcb129e28b45ec94cb0216046456c8beb0c6e485229dc1670f124572299c0790a661d849474533815a45f403c859f030a0d340b38a3f06b61d84ba78bcb01e2153c0bb915d021604dc3cc8b5283ef1d845f840ad8ec202b20ddd1a923ee2b9c03f40ad8ece01e44e7807913a21dac0dd81f7015a157403c859f030a16bc1a6853308122a245c1868116a514ce1a68a89170614ec5f141f783ee06140569355009a059cb8287670b3e1dac2d797630a66129697484a52a860e42299c5af2e0a15742148417029f4d54026812b25d20e4419b814e894b04ac273930b26fa486a0fbc0ad030a4b1c9aa804d0b3e31d498541bb8ece01e45f840ad8ece01e4056928f037502b63b380790b3e061455c94af17e206ec0568be280f301e429981850ece12941a6917d28e601d4a9e9705099e1d2458f80610a8e15cc3b2871d025e481c19b810b0da21dbc0b287d3178607dc56847d383162f0486e8aca8edf2dcc5ba869524f91b465dc8b6d158e05940fbc32b0c6e07da2b9d17d28e601d4a9e80611502229c940810b2995151e5bf8a8517ae2f845e48be90e8205942a383cf0ae62012299c0790ece1d242cf974f099e125c29984a50376457c8e245338c8601e2252c0790b3e06143b587492e9e28fc0788f1d22b90626b8280f126a901e63b58767054e06142d7859f031215743b787670ed61d2403c84090726294cae48f1288131c740979543240e0cdc36895a502e2529c7bf84a480f31d9c3b781892e0a15740c285af069a1f4c27380730852105c03c8151029610240a7c71d0e7e1504b5c89b70a6501e60c49705030a1d9c3e984e7083e512420b842900e601e4064876b0e921dbc2ae85af240e294c1c9814f26d21cfc5569308829f053c39687330a8232dc7bf8c2f059e32623e9c76b0e921d9c3b78189030a0d341ca87d302a2052c08884090aba1c7495d959f1efe33523e9c76f03121d9c1a6920708111b4602885332e6112962c887032b3110263a48a5308121294368476f83124d5405587490b3e4ba4bb2835b2e0a125c0c28061069a1d9c3b787d323bd1dbe9aa812b16fe25243a0968316a2481c01d8111245a1dba3e9c29521160eaa3b7c9cd17c2225459a41898ed61d243b3876f030a01841a681bb0fa606244b4899d164e25ba0c4c74914ce0cb40c44a678e820d8c53347d38fa62a145bf8b2782ca4d123b7c59f030a2ae42ac85c5092e1d243b394af069a06ec3a4876f248e487c90e476f96fe1d041b1876e94cf0cb45334b0b86de4b62573c04f00a645da3c4c17702621e2255cc1671572006498e4ab982ce4c749d48009002e01340544a67a5720ea49149220947f3f3c07894828f4f00ec9dd45c3a9c22eda0c5c165147d06160c5917d0ed6167c0c285c30ec25d3c2678baf171a2e745ca8b610f4e2c42179cba3021e0bca2e1c6430315)) (q (ReplayFast.packedGroup 6 0x2ac14988bc90cb21cc4a282a50a9259644128847097e0f1c62186cb0c661a4c60a88012dd202ac4e742a5928a21cc2e1854d2cb2208c9388aed16aa21944818295054921962e18867078e2194085890f06664d8a576c92f10e61534b2c882324e22c3c2e183c7121e24f4a80832d0216289c5768ae5119223b25aac0c9078e0f2c2d293c090d3043c4344b0f90e6170c487894b0abe248c2aa855f052a0a944338011003201fc03284bd16aa2c3c6794b55a25a19b44a284bd00ca0a5406483cb0792452462288250156211cb258494854b03241e583c9123624dc03284bd2286311441280ab108e12546e5869309da1b2c336912c84374f5410d428b8bc6175434585c301fe0a2c152912d2a3a3c6a2e1c5d50b8506e609d80ff002217540dc8bb6960f059cbb148678baa2c1c2e1c13b002206e409d80ff0022178c011801f0baa00643b4868b10ce0ef42e14b07819216c4a7d88ed160e0044011801f003254a44878b550ec20c7c4a2887312ba1d7c4a54b5592a20f1ca248b07019216c4a7d8b550ece2ae25aac9450022008c00f80192a5223b49ce893c960f0f1ca2480c90b6253ec0958167228e23841ad8873120e2514487828311da0c7c1d696211279241e03c933490cf178c00f820904a50a366dc825101fd0a2e483828d0516219a57fcf271e660b0c7af486f8ad616fa435c5dd0032073447085e3003e083458a902d1fea09a471f427b91c2218c09d80ff04f209ec437486990d62714436936110d1233e5ad8b55079e2d5a129c253119e03fa521cb9b14862c1c1b78afe97372e6c1b594be9737297c1b68a54965f0d848a7434986ba0aac1d487eb0fe21f8492883490b79286e3fd8a1a9657208c938812527412b861b78ae0960714cc1b783a886470c8c5764ae1865a2b82532d3110759293e196810f27c5284618f970693e31d041a796828b771fac3f887e124a216ec1a4c5690ace0d222b7d66722a215ba4e3c4a90a9a5b5496a456589520db444385670aca308c290931e935f45eca0549ad8fd61fc4405925129091b2613b86c90d8126ae20984230a811c0659589c48d8f1ef40488059018d1af65ae95b114c91ae635e909f214e1ae485446bd8d8e1b0c35e90ac8d8f1c0485046c1a2561b0436391328d931afc3649130835706ac679499b8bb246ac2224233933608cc1188d86933735c411b8ede9333293c73049938876119a424c2cd1da50b7616e88491545261e6bb8d7d044a35c208dc557023525fe8b58db282bb3bf4a2091f08237046c0ae4281850249a24b8d06f23792356577817c90b74bf412a482d8192133460a480d878e496406442d3905a26ac4d6899b138d0af6ad5880d05a60af473840af815e5372427c5f712fd18e631c885a905b394c41645258a4a489a416c84f178a12c45e945038e3a158c0979207022220b446a437f86fe2d021abcd730a0504ee09d8357151d25a604680a091f30f241e3842a8c7318e44b2837f130d216e4cc897106fa264a0eec1dd163205f23b7c37f0d2e1dba371ca152ead18e61c089868c27048c8ab8a268ad7165c2ca8bd08627043c571413b8ed204ea14ccb7b169e2fbc3ed8a2882770cd419c813b13de2a8455587db0ec62b6209dc76b06720cd409d8b7b14522d3c3ed876317dd04ee09d82992dea1dac19c8335063a18e4189856b132e2d243098b2e8ad70c7419a83390ed604ecb7a82990c720c4c3ed87630ad50c4e4fd8a1f11f24fa42cb8763145a1c5494e8375062518e659f8a0112d2267214cc33906ae0a64ab1940d2b1e168cb3e93c90c7200ec7cf80a88c73558c14c83571421184e4f88b0286274fec42d851d24ed04ee3b58339066a0c743099563021604ec1898639169e2cfc5a9926314a118e631c86e324ce2e6a371c7db151118e652e8b7b22a62e0a189c9fb1402278451683730c7104eeab1829906720d5c81083350b661c645088f9f027651a418980fa8c271dac19c83350c262d445428bed16fe28ac4e683732cd61b8a309c76b06720cd418e8763135e2eb41df8612975b2eb45a48b4f167e2d4ca6f8a50975b2eb45418b7b25ee2fba5d6c1250ad61ddc8a9896e935f28a450089e112c2462c516461386ae1f7c2c7858d0b0605d42d290210c2656744d7825497371f6c5f747778a9a018c3bb91429717365c07b42e5a8d60b92278c74109e12e161b9954c89e31c5427846398e2a0aac31c4831aae60ada138c1bd1fea20c4a60949d205a42641388e3e8afb16342be846295cf4be45738ce103e63b725afc45b04a92cbe5a88293132d15ae5a98bd90ad62742581c59716052c9eaa28a2696434e545dd4b03896a44fa4c3c9870706259a577d4b919212b9e97c81e703ca33d255cce4316412ab62a681232cee5012554ced105823b4a533c01515510e861d085bc94c7587458c8156949f0b6472c47c18f82072a522c5dd0bc61aac60a476f8ede49aa443c0b3110d28fe27180fc825304a482c49a1897e2682510c4a91735287639c881c942b1cac9644a138b7212e431b83a08fa300f4afd47018d6e428a0b6c5b5293a1f44aca4129825616d40b6810903260adc06085db0e0204a2508cf9f01ed282ea148590940b0cbc0318cde8527018c1498c44939f018462249b789ea476a443c4a90d36221a4cac995094e28524caca21097228423c4c9950966) (q (ReplayFast.packedGroup 6 0x2a341668733221d0bae4a18079001e06a41ad82eb122223ec293836111de5bfc45542eb801e0bac479837911950bae1b68363118d087610e8942857b1ccc753421d80f20072010c1a303520af473a401d834e068cac783c8801f17942eb813b08c2003c1de813b01fe069c0d18bb6801f04ec07f81a70352109c1e385e50346175c1e5800f06fe0e847d8821d234a4172007c011035217a42f281a30042003c00e81a50bae0e8c1df8a8d162e239417582ee88c31da4345442787720f2e0d381a302760f269e880fe878f0d4c47b43a3834e06a40d290c12072341c80043a186fe04ec07f835303460d0c1df8a8c86ff04ec07f8353034e068c0d490391f160afc1df904486fb04b439487332e62057a199c59f00f24fb2179c71506fd0ae63f692710fd648bc06792c3244a4512145c5cf283d04260558854817b004405e92c5004a0be408442518af64fe20dcc011034e4e92089c17d16321cfa064c0110ac64ac40ab923d02ed022e0088079120e05d408b916880ff4a7442c87e306ea04ec07f8353055601fc1a2816303f6044a03fc3532a59008eb4b80652465007e1de828a8033059c483401180220bcc0dc80c900fe20340458bd11272246c2a58332802301fc406892f078e51242ea807f101a022c2f186890022094447040118022168c1d1919904a500460088023003e0064afd425185e60e84045837d084d0326128807f01920f1c1e583c9099a4c640778972837306e44a284fd05720e8c349807f04a209dc406808b0b2a118448b892b142622d2230c54501160ccc4a542b984a201fc40680c900220f2c15c433387420e8c349825104ee509c2598825108e1b344708333124618dc45e43a384a201fc60a80f310010ae62af931901de576a128c3a104a2022c47082b90746109e444808b065a06e44a0854d00fe20344958b33069a16f441587f307520d7c47a43a385722384128807f101a0bcc497837d850a06e41a68b3306fa16e441587f31f5206e4599837d0b7220ac3f9854b069a4d342739265112221d490c887c86fb12cc0dc8b330b7e0a141a6882b104a1fcc42383331f522202199c07f0192157c266882d11f21a4c319924285e706e44a242b991c201fc40681b9011603241e380112892476415c8941123a24a449b828506660bca15cc07f101a032400883c7289247642f380230b6253ec15c808b06fa24ac48f893928860f3c9868f27059e0eda1bec07f101a032400883c728924764470828506663c5c25984b9122d0cce470828506662b7c06485b129f6170c1be848310d6170c1c7437d86662b7c06485b129f6170c1c785d50bce0f1ca2483330e1e0e8c56f8719004603242d894fb05721d745209539029a338a199c07f101a032400883c7289247642d894fb11c209442e1808b0bc6177452286ab1312125c1cb83330ad60df44a6893f050a3c521bec36d06fa0a14a0d437d914a5a6c5a84333869a06e40458941128e4acc47442a586d22baa128c25100fe022c40685e30baa1a22128c2a504a2178c00f820c854b178c00f82091b7203fa145c13b03b203fa0dcc08b00fe1d8458f408b8ece217c145874f011601fc47085a901561a8c4c4880d0372241444e890107062ccc25693f32cc906e603f880d0bc6175409d829d10a21a3c0dc428b81160a2c3b4890485171d3c04580c900fe2384351898909a216c41e3880d111a53eca248769072e239c48094f1095a44641be889c811701fc9a586930d46262456d83c70116247444f8925054a483444094491235022e1cd80c900fe2384351898915b616c41e3808b0516224445694fb101a51241b58397127e3d32145c08b00fe2514199934b0d261a8c4c4880d05150cce04580c900fe23841b689450a964d2c34986a3131216c459984ad10fe109c43a871529f62262145c3c711062284a24920d17a1022e045894500fe1a8c4c480110046007c00c82a52a51022e03f88e10b5202ac3518989128e22b4406836b2cca24c40678b33095a591203fc0c90022006443385c301160a2c365807f0666218c432891d120a019443484c508c2305447086d72f0121a6199886512522194431828b0666170c04586cb123a219c008801900fe241403284b110d21bdcbc088e090d3305437088e10506349a432c7670115218e199808b0ece21b2199c3330116217e3af89508667022c0648333098a3054369846086670ccc14583c710be15545728873125e2324a8088ed02160c8a42fc5b701161b2c145885f10d2271242fc3a1051615342b585bd104649c404586cb10be245c5278bd090bf24f414588670022006404586cb00fe0f1c42f806519e1217e045874f92461b2e06483c725810e862e1890e86670a2c2e1890f054b15341b79203234e217c3a78693182a200424b80ab1c761702149c5450b2a0d3cb88408b81160a2e433888c8117022c3b0808b0b3e03242d88b07157109ee2008d4081db043c9b1408b929621cc43382a50a92251425f9659104a211c076866d04f6022c3658b550d2620040558333188903b62e1912d10c6022e4398945054a1524b2c882b0f22165425f828b041e21941498693074217b448180ed01d602ac0458dcb09da0ffc4e793e52901273e2289480920721cc4a284bf054a15242ca82930d260e843198b0f078e0184032934312450a4e43989451002) (ReplayFast.packedGroup 6 0x15dc2d285411196239644481289197474413f88cb285613b4169803d214a3a541718fa491970fc420b96e7057a429474a82b5059e41ca464c8cb0736232454348e1801e217a46fc82b2e221fcc53248cb950a0e6c3a488c980321db224fc49f1682148461148c7913a1cfa116cd77045a361a461c95513ce019c4ff48bd821a463c3a745df8bbe3e1c7cc82c31f1122ee3d99420916b1d045bd48b19812136414e95f9009a21c496e81b105da3b9a440c00f110100460088bf6915b00444d748ab80224d4a453c011284904a6008812887b700441ed40a580220292452c011286502a600880a891430044955471780221c5a44fc011200d0e7e008839e913b004493748998022351a1d9c0110765224600892e4911f00449af488d80225ac2445c011260d2226008955691070044b28464580221912440c01122c921fe008945290fb0044a3a4875802256b2439c01126e121c600892e290db0044660486b80223472434c0112815219e00892c4886b004421a486580224d62352c0110d49218e008927e90bf004490d472380221c8a428c01124c1212e0088d189083004458b4613802245a22f5c0110bd50096008802486f3059430943578c820d5a0d8c339002204ec4258119022e003c1bc885122d21f7c420868d0362094c10385d10bc21c3c4214841853a2102428c56325610de61de885102760de407f882f1a19214642583bd0232044409d80ff2c462edc10385d10bc20aec38783a2909700440ab806f1866003c94981750ed20822420c3c1027606c44204227844e50da420c3b5027603fc9e885230cbe1bac5b445398a7244448da83868a732a8c29c882d80f21db229cc0110a5e14fc551873f0c0214e429a800f22220e1c0b9817123661f4c095812d243610f444b8757104b2c54792480d8eba11eca9048019002445c7e6480185a20b547f047d393ca0c84195832f13ed1e861ff86508e8b190cae08a6a82c300442d1961509ea0bac00780792a0219743b694b10e9e5b848c78cab02661d143ab9261238e05823a9d63517122e642518ba48e53471c18b410d8e521d4c16b810c8ea73cf41718ed28e9f1d3c4588aa88e9f397c73082bf1cb11ca64cc8e6c8daf1824b5046cd81ca5342340c99f1d6a26922f1c5e318b232b41668c948bc7178c62a8c6e8bc70afc16c8ca085d743a409d80ff05d61a02283c5630e7d0bae09d91eb04121694bc990e9077a03fc306850727563a1417585e28d9707240be46ab9b461afc6cf46a390960f52308c6111bea0b346ec4611857e0b646f345e980222bda2f3d0371f120b2c74342eb85b60b3c17545e39dea234a2efc5df20a20afc82145df85b20b3481b45dd87760cea1acc0ff06b24f422eac13b1a1a03fa2e1c2332a460572119c23325a116ee7a182371b0516a67318519042e088c54543c9859e3cf2104c3c90276319409d80ff01d2082228cce8d1b6913162e18e62841304ec1e4916b2b1603fc1de83bb0a3218449e693cb1082002c2d482091cc616ec16084c48b531784a80870e88ef11dc2d490bd059e442228cc3bb2b163ce428c958b2b120b6c73545a988ee0b6c16090da8a330ef41e4958b027603fc77485190b52170e2dd82c3215e386410a90688b7741dc6f18215207d16a61e485278276319228cc3bb2b163ce2262cd631d1511de7648ea505863ac2230c413166d08d69f595348453321460b4227845208d485782270451109e16c82e31d610f2e44b8c69181d0f26ac5801e878f04ec8f680fe877f31447718c0c845338641148dd6874729b43e98f091b0a37d41668d94874337746f582bf1b310de630697592add0baea1c906c857b0bac15e8379093e12a45e94379a8fa0bae4de82eb094e12ac4da42eb937a26cc25f8bcc857b2f7447e84b5179d08763d093d71f5907de01d963a83534cc42324021802245ec91d8cc0801f003c48588f700420d3410e85e90bca177c00b81a911161534886832d0692229c47585b502ce0bac09b8af30e8e253c91c8741256a32ec910893b0216165c3888e47125a2cdc21c968a835300840078359069a0e8410e813d03ee229c1d181a90216046449d82bd125a4d8449093f110e248dc18f91ae857b4d543a996db2e8506a6a0481a883ef0d841bc41a980420d3410e85e90346175c0d4870f12760efc1c340218bd2068c2eb81a9004223dc0fb88a7221a0af444541f791ee0084085834f078e23ac8d7871d05d604dc4459435129e0cb41ad81f6878f0d3c0d181a503520c7c15590011f6242cc39c90c303aa22ea15ec1190e1e2052010c1a303520af401043bf863a48e21d0c8f7043a17a42f285df0bae0e844a488df069e0d7c1df888b0a9a0cb43258349094e12fc475893310e204dcaa943bfa35e4d54055812b050a0d7c1a7831f05560e9c8ca87eb10e21f5c3f0880b2aa60bc41a2893304d6129c23b85190b750e8e1ad835d06be0d8c1d192e9111d0e8e17588c28743229c886836111160de61bc91ae86ff3ebcb2c4379824e28420c4c595063e062210ec21d12850bae39281a503520e3409b831a8043068c0d48020843b1d8410e82ea80430084ad542eb801e242a10ec9430032229c4a782eb128601e410e827706f20cb40d181a9075a0ae40858ea70e6656aa1bcc94305d6006403c800f034606a4445954311ee0d3c1c990c11f96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c37145a7821e2f922d0c51b0b1b01e45a7453f9402140c29f836b160914fe1a6854d02460cb48fc451b8b1a14fc18f812706ce0ba41a6966f275e48e490083a90a36058c3f587d705ea4fa4a288b748b1b0c7c09383672e0d14fe18f812706ce5c1c281c07916f513c6a5b85a302321ccc06444ef8c1e5a64b5c89aa89c70a6c07e446f866e140a221c54d25b510ee08e84f510da02a402c88a482df502408e92190aaa1c642d181670b6a003c8bd8011004221b429e819124ba10ec237816f01364c6c221833b09de04742d1800f00f213c407c84e30a7e1cbc20e95168a7f155439f850d086113c62aa80f501064cac42b842b22da231a277c971049d11be00780110b4613d40b385b507dd10ee2d184f50b6a30d4a9b875b15e90fbe3ab8a0a87c317b430d81e10c790e7e44f846882df05bc05442e79ada42bc1118dd6853b1ae436486c50d8109d644e8b3682df05bcb2f421d80f22e9a05cc0b918f90266007801102ce51442d1814922f620e42da8177004221b4297819105ce026410e800f0022168c0b38177004206448bd945105ce137c14e409989be003c43685a30132110c13a829d85363b9c07b427591fa497413a829d176d0b9e00780110b46059c0bb8021032204dc29f853d0a5e45eca28814901f603e414e8ee70676193c5fe92e084eb5854341421d9c8e237404d414982ce45ec00784d90b4a4b740a4888110da10f4af4414982ce4b74007888d09b220e42da93c9043a03f401d8867023e222c27d814908ca0fbca30843b0df21d6435985cf0c4e26ac1f4414982ce4b74007888d09b2087407e803b27921a1452d81491a19087614e925d053506c610e834d073e16941f082e702ee06c43b484d9001e1344085827508de204c540446f88de204c512446fa4222e8c5708bea84eb003c17684d904ea27845348a7f14ea0cb425083819e6a0ae63998f6684eb0bb408582750572288c50b84a110f227d215cc2b9173a2e342508879162109d65168baf17c62f2c9a784a124e506c61cf85a5043a0b9c0bb810b07c2003c1a681b10ed20e0413a82ed09de5a3c5938a2708de15a43ca8baf22962d4a277ca0d13f65a3450b446fa2a60ae45a1438193c229a4544903114a10b9e2d284d90b1a05acaf4829d18125254afc41b18b4a136400781b110e60b9c08581770b1a57a2173c34d04ea29a45288a81063e16541738a5c84eb169c13a8baf173a2d0c5d187150702049c2778545278a2044320922f102e20843a8846f272509d64098b4d04ea2faa1f0c39f09b2003c03c834d17de2a0c1f081b1174e2b5419584d1169e13c45bd44d190e616940979155066e481c94a806f2522217a1f0c079145201e45418bef073e0f845f287690b5a2e9a1f0c07917de003c1a682b911622e9a15cc12306de0cb490083a902c60ae4085944e843b087441c839f94f22f6403c8bd5069a0e7c5ca813b0362287c5b693b1234e480c0b287e52a962c8a1cfc53306de0ea41958ac6843b0f8426884390b4a57a426884390d42003ca26839f09f2232c92c8d7527ea16942d8829d0ec603f410e887123c216421f0c4390b4223e427a84d127ea16c4007944d24b219ec1f08d750c2649743b18591053a560410e490f8aaa4c6a485c1670fbd24165f48a2b120704649034901865e2ad242dc5630a0e47bc9a3420f841e352a3e1c20f0f8503fe42d80fe91fb083c4bf48fba7a603fa47cd34901fd23de5af80fe827704ec07f47178e2e03fa44fc89f01fd23d6107967891e7083c77448ef841e5d1a476c20f24a523ae7fd80fe8293083c0a4438b841e0e2a1d9c3b301fd23a610796a691cf083c8c648e5841e5ca246ec20f2d79232eb6d80fe91073e7c07f4863acba03fa417d5a901fd1e6e10794308ec7083c4174691841e3192347c20f12bd1a3610793408417083c105468b841e1a4233fc67f01fd1a1e107913c8497092c07f4247848e03fa124c24901fd091612280fe8487090c07f4241848203fa11fc23f01fd08e611c80fe847b08f407f423b847603fa0d9c20f03650a7e107829e8543083c1504205841e081233ec67d01fd0a6e14d80fe8d0b1a1407f4683841e1a3a12ac25501fd093e12780fe878f1a1c07f43c18d0603fa126c24d01fd0ee6107868a87330e645f683b9175628ac3e3801915090ee61048bec87331dac5f6433990ca2392151c28314ca5db2103c20717550826103800f11922eac1048b5122aa481c03c859f10c60184b8284970ec22fc44e688dd166908263b08209069e2dfa104c31f024e43245f84207840e53dc096833902ae05d4007820905d616940bb858d22c6184a103c399067204ec2b182a304120bac2d282072c460f1a103c00f0232045cb5e82070416220c2e8846908ce107c1f442a3867206c409d82a307810e6619c8763027603fc4648181076a0ee41cc85630e3a455457c87df0d1a1e6c29148c9950a059c974935506b204ec1da83b926821f7c346828c86b32eac135c8c9150a0e6c3b087190ac616cc0b3921925d204ac9aa87590eae003c4658117022221941359351054e09fc61c80558a8201543de81b902e65b8cb40835884d70e6c2b188cb022e003c9aa811110ca2d4418f812b02a201340dc816d054e09fc040908919063fcc8148a1504d6044c54a48cb801e4d5409592e902ce48240bb81590e66) (ReplayFast.packedGroup 6 0x9fe22390831f3a372422d80032102286c3c1421b8312168c09d882d0b66092c0b3890f043604640b7813b105a16cc0c485a309ea059c1258249121e003c10d85550e3210ec21e8e4724321d5c8a385390e5e143446a82430232111c23d8ae904fe12264d4973d175511ee09d882d0b6606242d184f502ce092c124890f001e086c2aa8719087610f472392190eae451c29c872f0a1a23541218119088e11ec1968b7888f7572413fcf9d20523724a089080843715540b0851283af059c90c92dd1061066e2b192088313066c36b8189049604320e6cf7f071e0adca9087432541066e125874f0313090c1258249027606240cd8f7f0bc5066e09d82490496090c0c4817302e220b438c85b3001e46c40cd855f0e7e1804ba5864710fa19d430485eb09a64a8422a92d727924dac927884b105200ec45794e903060ea413281d711e221e20cdc13b0492092c121818902e605c441687190b66240c29785630e6e4b5c9e4890504365614aec86c9112e504c13f8759091211ec296819b01f60734af887e484ff29b496b80790eba0d6c13f932f15fe11f4365832d14d22eac4678ba12c6e110a365ca0d030e276223ecf3d10923c8213fc17300f20e3c0e6915d2aa63b9c3e9847d05a609fcacb85288d9314bc08587570a5a451c36587d30d91086e124824b0276090c0c4882d12061cdc482852f04361d5c29691471049086e2238249049604ec1218189105a240c39b8563120a14bc0b98171021616cc3a4807925421154488932f228e1d6410d8753176601e4196899513f1086e3cb8881043524462518a98920b05cc0b885b32b32493c381957310524a8422a952109460c2c49a8724920720b40b881730e321cfc30089032b32176c3284903905a16cc8d887190e7e5d2c300800f24be17ac31286230a724cbcabb8757254211542518f010e491826300882d0b66003c0888609087a225c3ab885122b647ec29c86228c13045c42f9731112106260b98171105a1c642d9800f0e0e39fc304872f0e621b5c72086fd2366176c22f92a1112e1154223843d0312240c1be885e92074b5c1fe85410202047c01d80fd0396032c0be81831301062638c800f085614f41fa885f120623543e98acb0436241425381891755241603c8a9f15a641b20c4c07917da2d4456781891455240e2d992b68ceb19d427c8c7291f32cac97648dd80665cd489d48b18e6630b2446c5b12bc5086e7e090831bde412c10d90f891030afc8398ddf2076433410dc21b07b921fe87e82bf219d21e67b38f3505b23b6a22ac45d08a921d69ea800290e70b8c733487190e239e47f082db1f8121c64388ec105b23aba438c2d705c643fa40bc4df07f9204601d95051dcd1d36573872484031d3410086571b451a0634087979b3a3e447d28fdd1fbe02343cb48059c260b346ef47e5903a1c923adc595164d1d46180833a8e4b28ec0c38ab68dc701e454146c98a3a15ac51d8187164e27a2360d063291e419a18dc7250635155e49a80f1103907ce0f981e885970b2c7f08fb3059e39e2165c55721a20b2c76046b99db61a0679482cd1ecd183e78b8d8301ae38a22d0cfa5214a0b64841415b95862af4566815b1591155e16682e31d4514462ab85110d01155e2ab89a5096e2fb22abc4b50966269a288c5570a22591c4d08b928a23144451089a68aaf2fb45c896470a21147603c8a37030e2aca28dc07917bd14462888b9909562692288c4bf094e268a268c187150911be03c84d10a060fdc24e846e8a0755542538b8e89a32fb4aaa8b92894701e43a9818709462fb453984a114f9128e03c84d108de128c53844d18972129c537446f80f229ec0c38b9887ef01e453b818717210ea603c896d030e26921cdd04d2202088c6f841b19c3638c41658e44830f16841a6850306c2061c91c832b0b2a1514b8881b10ebe580c56b4187830e0cac281910d0a362b441cd890313e90e6e281832b221a05941a6925513de0cac28d800f025e21fc4c041878a06443428d85a102ca0d84007834d122a48041d48597024214743f587f1019e49442e08497030e28942b58b2d24aa13444e241878736140c92e85a12b22443428d81b10e4a16cc0b2800f069a11bc92a818707ee287c51188751196285c56e8a2a87ef13d42d9887f296e0464a24855726ca33f44dc85110c1e10e41fb83f910a2184c723446f93ea2c8c43f95f313225a5c58e41b1836211bc28d41b18d72140c0c0839b072a146c2d0834d241614cc58195110b2a165c88682c3055224140d886c1230a20144fa46c1900a258235cc39b00f21ad43b6446f83020e6c1ca846f1ead146e28185a10a361ae45a8910d02ca0d841a689bf001e2bf44cb89fb267616542788b4c8d731d7c2d085030a3606041a68afd16a6482c5819511276a165c16181b1132d1a8616d939e8c7b21b498045a18c7a01e451486a10b411ace372882c8d4311bc8aa8337025e1c742b1818107360e542d986a1062e014451e92b7039647bc2e796b88d4311bc0c0839b072a1d7c2d99155066e04bc38e867b8b5a044490345ad9efe158c8c785ad057518f688685028c4f4434514453f80f22722281c51b167e14fc2818725025e16cc2b1875f066e2aac313832b062e30ec952450397060d342818b0306562aaa313cf7f066e158c0979155240e4644acc85ad8a0e)) (q (ReplayFast.packedGroup 6 0x100430c887e88233c9c15f8f3287ab475c84943158dd61b4c80f8daf0822406a0f4c405080234c20e0cee728ca45d2000c5f3106620d43d987ab033a46b489b81e91b5636f4000861b038109fe73f8e4127921bf4a09889683d306748d68dce83cb008c0e68e7f03c618cc125824903ca1ccc0be41e583ce04ec0f287351fa22bbc1808ca7191907963198c0326da0f5413a41e3839a008c1258249027609fc1d4843b03ca39fc18a8c0307aa09d40f48d3303c634a213ac68522da0f0433e800f007652ec2ed862f1c8251ec13a94650dd610aa18ac3150e6a3f420f2c45508f60b3485d8c9f193a41d47e881e508be34ba23dccc5215641ac66381e51fa2353422fc03b00a251ea21dc3a9004610ec22f82cd08f61bac897447b875210ec22f82cd1c2e0924855824320ce008c35a80e529a21b4c89a445f88760ea401182430492435c6f09075207a17f4018808d226e1ea43df90930da6435222ac2bf05b2435a21dc3a9039a008c3428243049245b43998455057e37848659075207a10ec046819d0daa1ea4a0090d488ab42148798df1209a067404684110f5243e43df86d52126440a21dd0cd1bc2432c208907487ab003c02d8385238e4a9437d83b2870b0054004850b0ac6047a18ac5b50b6653646538cb0852f497c382858122ba0e5439e831484ff008c372824904fe41d416682bf21561ccc842427f870a073401186850486092c124800f027609fc63b8c79200636b47f682cd057e00c4072808d204640348b690190bfe113420880a3103a1e0c0a887fb06760f4438b873523120ffca01427f870a073401183c10d0a1ad412181cf07aa0394208843b04ae0a5c3e687c90f5a1efc13f443ba07a0b34360441181ca113443a819c87ab073c0e680230d0a090c6f08dc1059a385c8b68e0b276e1ea445d86d31c290e161c283a98dca008a1c2c0230dd63d8218cc40106310de62f991370f62206431d85c70c3610046d543198be24dfa176c17d15de04dc9cc41cd84960734399874e84e3037427b40e79aba039c666421b85da258a0ebc5750a81073612580c680ab290c3a2864306be061c52540238496008c02a821b00aa008c1258249027620b439d87332326075ca9c827127ba0adc6b581cc84e320b42d9872d0e761ce47bf831d066e0bf417c96b70a82196418c86ad111a5d3424580fb010a09c4573851c84e309c419cca81030e2e8a138d149103e20ac06787f304e229a45068b112abe2d82138c34d09a2580c1d741cd856e0734ab941d7827601540eb882c84d752b41ee421b8e66031a0b0c2fb2d5d031e3e594f31cd9015606381610046092c124813b105a1ce439d837902a20ce402a89a90306527450e8ab680ab1ce439d815106720534399924f030e09ac02a8271043501560a88079131a015458a838f19de0ea202ac117022205440a685b30e5a1cec927817100f24d54974816d0eae287402a8a9f190109c60c3831d069a15141bf827102da28744c042718d3a259c1c78963145e09c44b24339801e322419c87e486f3031c011813b0675086e3808f0c818f05840b880230496092409d821b105a1ce4414833725ae4f245d48ae7018e28ec0c182ed830e25da13fd40f2359086e0b081710046092c124813b04363f24416873910521d3210dc16100460cdc96b871d02e2092c124813b09f6040410d882d0e721cec2d988291fa215043f284172805086e08084fb066e4f2496b871d01fa03eca01974d292a48644164189826e00820b0c17302e2008c09d81610aaa585427a800f105a1ccc2d988512a2e117c487416180461ce42ed95990e36561408c81710046090c125824900f204ec0b0865d08b614341eb882d0e9216cc72387550eae062410d853d25fe18c418386810ea62d94792835d0d3a0d7c5a884ab15f5086e98985dc8313047408c84f52d9203f20b0d5851162008a078d5c90911008e121824b0492003c09d882d0b66062427a85a30aaa585410d8161021605c408c811d022a03c448791b104fe1cbc8c7870b0a1a5b0444f8023136e391c22a843d153221b4ab584a280471c642d987570c422c5439492a31082597c44d851d10f6584c0c389d312c628d4196802284ff20b42d985a309ea1554b0a8719001e545c39f845f0eae1d0c42884110c4a55dc29c41618aaa05848c940f181a6086c0c485a30aaa585427a813b105a1c642d98243049609240078171023a045448782ed087609fc23d845508b61d5442895170e5e0e140788379030e28bc5738a38870b597c07b886d00a2014c3184379827606242d1882d0b6605c4487800f049213d423d845b2a2e1cbc08a845522b61554b0a88510eae1d5426380d305da086c08e843b04fe111c085824b00f202ac0788ad3070a2b9c51989e906f22a921c2c13b0312545c397821b0aaa13d427e882d0e3216cc3a4824304961f4c17487290242134c1c281e314662ac45488aa50d522aba1c2ced90d5600cc00187830efe1fec3f383d50be23ed47ea8f931fc60d0c137838489a72404515447b85da03f407d804d1dcd10ee00784970946223c07d427f8312168c09d882d0b6605c448784fd0496092413f843b08b60d1c2d0443b8312168c09d882d0b6605c44878447022a13f412582492a2e1cbc8c7843b1f463e9c6c885f100661a8c001443b857e41d483881eb0d4d) (ReplayFast.packedGroup 6 0x421c83b82c11d3100be017803905823a6c35b8e968073421435b9088805f41e435b90748047008c35d86c51d8a435416091028047441c01182c11d861afc7634023a1a61afc86c400182b60624011867d0002020c37f800f00721d7c3a383b30dae155473f83a90d0a090c12582490276168cb70918f00aa005400d8133133646ac65580d1185631fc6188c1d18be32c4646808f01ae00bc135418980024644041416d9d6e3a4a0adc039029a0002041c0390002008c1e0867d001e1b4c04187230eba15ec38197928107000401c8083029b451c070c1372221020e09d803907520004125824900aa020cb5782fb0e4a098c07081f103d63e82070cfbf03ce41fa041c13b00aa008c36986eb00720ea435a824304960924041905b212a447c80a8fd51c02448c0e786cc810704ec02a802300721ad41258249010637347d088951fe9020e09d80550072092c39281db0f7100e6011875f0071015e1ff8082807300047bf802302760ea4342867d049609240078391072a0be4187830d061616d40b3817d00721b5c37f918f2b021cc472383b30036266a01cc07900461bac1d480010d0a092c8f7885b25c2155455f803900c20214aa9917b22ba2b2c77380ab10e212840ad4039804601e41d4800110b62afc37586850486092c417803900ae042c5e88acd095a21c202bcabf00f200e4085810f10e223644f5403980f22b5401c89c526c225ea01cd28313dd000601180010da6015a000c13b0492092c1218023000200e40a680e1031207341e0867d02da07cc0c5803b00a252e413a819da8f647ba0c5cd0303e233fa0b6c00f0c4a31cc51e94d7236e13e402e805b11320a5c1c2939880af038400081cd00461a14121824b02da363c2ef8f9722da3e3c01986eb0dca3e4402b8f9282db092c000818b1b46073401186851f7203847e382c31fce45b40a686b504861bac3728fdf02da3f8a0c5c1a101c2053400081cd00461a1435a824b04ba195c0c58d951b261b941618d9f1b4a18648b68d9b078617c43c9863b056220cc3df82008317053400080230d6a092c366978683131ad42d985b1181e300c627917f18da1b343758c6081c300e4000824b027603840c485b50b6653646538c5e81c3053401c8001039a008c35a82430496003c27c8c371fee2fe460683b301c218ac3128c6b180a53420c4c155007105b618c80e51f1e51dc7ec414d807200040e680230d0a092c1248c5118a6364437586e50da63e947d38fab029a055639d8fd0829b29b48b68fa30066015e22683c48073008c372824b00023b7401c8023001e1c5c0c58001039a0f0434286b50486092c124816d02e204dc0c9831703121bac369873300ae05342e383ff2596067430d8154833b36347bd83191ef9062609b83170b6a18cc007881d1fee00ec026957d2806034c0c488390aae26ac13f8f0d03b63dcc6c689691ef505b601180010ebe092c09d839500aa3b5a044c8510eb900e609d824904960734319819d0002008c121816d00721cec35a86eb0da602220b6c13b0492092c0e6816d033b05f440e8151067505b600080230d6a090c125824902761bac369873301131d7c1c8837101120e847d080e51fa502261c883711fae0e847d094d11f1900e6011800f0c6607341e0867d049204ec463875f0dd600e4044833a82ab18ec2f785f11fb500e63198038829b20643e7814d1f063e5c7ef8da304ae318a0a6c14d1efa3dcc3668d8c829b20643e788330f7e1ecc2e582611b1e318c7c840579f5a3e147ba8fab0bde186c45d935a80730734125824902760cec0a8881d007205c41c892e68073086c1cb8a3119dd0006000837903c6008c121819d0da622a2000c3150422000419b81c680030c540e6821102aa053401c800103ca078c0118249001e015c02e818302da0c240e285810e0a0eca0b6c0230d6a092409d81c902da1d7c30b83970c72086c36e81e71a49084601c81e503c618cc0e6802307821a14108805d25ae545c2aa92cb0dd610ca108c02302760c543a8803903ca078c35a82430492527c0e586170dba344c0ce8d2d059a347a0cec1e7152d00e60008315039a00ec0a894c9062a07340a8803b0002078c01186b504860de40f3819d059a00e41ea861b112a37946da865704221dc41ff93291aad0f568028fe907aa369a0cec1e306f207340f2802307821a1435a82430da606747f78db1204a0f5604683d507b906760f385f3080206748d68e0f1b8a4b2c1ff82108803186ca73437983ca078c2f98243049200e420082cd206a375c85883791ff910062f98ff120f2371c813837983aa22ec3d491ac8113054407e40398da6008a000c00103ca092c1248f0c8003073420081e303ce034c18a81e500461a1435a824304960924007813b0dd61b4c417880501f63fdc02684110e760004aa8809910da0e5402a80891b7611ac702400182a2079c2f995172792525c7e8800106f2470c01c8e0c88231d7c011440183c6079c06981e50be6090c01891ad0f5e1e1404f808d1df20b3478543158496079412185df049229b4308808d03c617cc0f391ad0f521efc84981cd004617cc0f391ad0f62206431983c10d0a1ad400787170e7e141c97088950c761554965861725ae072c18a41e583c6073401186850d6a45b40f286eb0da61ccc20885f3033a1ec440c85c70c76))) (q (q (ReplayFast.packedGroup 6 0x33220d9c86b063505f61df83ca825b005427d81012b4d044e1ad96b7162900166db90491f123454202802b03da0014b72408b80ba016c7ff959480e71adc1bc404983660122017c02f0b3e1d9cb82876100f2003c1048019025a01bc11189a90116002402891792e7a01cc38e872b1aca2adc748817d237a39cc58a973680e71d842cf8767001e0824096822300f201bc4d4808b2e7a5c148bc805100e6014c00c81e1005e15742d794590b0a30a44b584951ce646e40898ab68117003c045412d801e00bc0964223801e0064017859f0ece1d8403c806f072a0a9c1ce41e18b3e01e486295a0805f07843b083370b3e1d9c104802f2c060c74b828497044609d41408b53037a0d9419287eb0fae0bc4155825c85034acc34b836d257a0e9c29087eb0fde202c917884728320a0452642758ece0cdc3b08209005e088c0f08b3915fa1f145824223805e0d3c12e8223160909763b08b82844700bc1a781e1066e1d9c1048b3f0ede0bdc0559355066907863b083370ece08240178aa115b22a5c959834f155500be55b825d0ec21d9c1048739066e5c142ae82231352133c00c86af0fb20e5c056802f224635140f0901684bb01e49df4223ae0a034c8bc87390b3e01e45738385237a43142e8820d056104b62ae815f025a022a110c4351ba107f61c1827483eb5b5c1b741df822e481a0e9c07f13a1072e9c581cb095a25f2022c03d0089072e55e89791575070e1aa9652836706cc80a81d31a8106ce0f6825c833f07b40ea8d0e809301247ea406b83c23b2a024cf7903c2340201bc595062500b603c807f139500a60ef81f519f5001e401839b1cc600dc0038a9d2e4200a46db82211bd100a611182372089001e01b82ad1006001c01482231fd606cc2e791b7131e38da014cda9036634ec27f4007806e0ab401683c30bda200c0cf861b00920f4c0e581c305d200a46db865503fa1a2c0038dd8805300dc156804903c210140168e6304461de401487ff26421df4825806b055f034c0ae88e4855b398c40182ad044608dc824847b20890ab673188031bda36dc23d822107b5072e3dd88190f6a1fe4202881b0cde0f8201bce631006413c6f9821f21c25c8454e803708e64422003c2ad055e001a01bc21f21c211ec87a87072f1e06cc27f8eb108ee173c00480370d161fdc17487b30386072c8074029880a20d441b87f90ef6206c04e802888fb1adc30e418597462d840c28a6888f30d84b83437586ea230a21dc34f16d50ed61a78a00846310ec62e822b046231421bdc80f08f10dd64ba9377154d0cd68d18a5483f71624a2c8612835b04bc18a953c80ff0d340d6899d00fe0594a96899680ff06b44cb896f133a0aac1ba834d253a21643f18345066a07ec3ed81ad12a61d2403f9700866b06b43a4813b2e0204ec4ce87db13e2255a0d6c99d066a061c4b78741066a0d8c1bd89c50a7e235c0d6853f001e49744b080010ac60cdc8aa935508fa482402680ab132227040b9885f28aa1a6c04a89b929665c0a1bdd409021604642448960866b26a40d6c53f133a48fc4b78c4d066a48fc4b7837b02764a7c2d1855512c223f44c0832f035a0ed47df4489869a4cb223ec13710a6481c9be885e889713d42c2857708d22f4437b87e9183e30942258c2088f735d4122446b811a213a22fcc3708be30641098c1288bf087c10a8c8688ab11543b1813a887710ec62e445582761a3c0ae85d4869337041a48dfa889b1794341443b982608946064435a11e08c47d244119b1635c41668d78811f023c23e43d5a0aa51c484743c58ed20baa1ded1470a7a059c2d2843925fe1d5448c40af815e291c0598a7a82bb04ec1ea83bd078a0572200d3ef114e10d21e2c3c50801102e8b3885e8803102c09d84012701102e09d83d5077a08ca200c3d5077a04ec376823287b743841118de883d3101c0f490f087ab0ef41ea838514b604ea1eac13b0a4e0ef4bc543c5877a04ec1e0c7df040b05ac10243b3892e0af421082d28753516403e43a1953636221c2c04102e90de61bc8fc503aa403a10dc5350a6213ec10d437983be07ac7c086b71f050dc60ba87df0076184a1b7c5a505190d261098dd286670574477823286331a6c4e34317864e4a3218ac69f09ea154ca1191ab0e420f6c32294ec861f165cb8a4309aebe0eb215fc12306de0eb491187eb0fda15c491792712ef616aa0d4c5a50351032600780c885635b8c03a42978e064eb2107c20f047d09365db824e80eb4f44126406f80ea01bc146c61302f504a64448865241204ac8a388ab05f204a20a1c40b028509fe0a8946884eb02d434d856e84e30d8c3a0832d021e0d3c95a42558a460952125c24b049909ae00781672e7e4f24054426382160cca12ec1d51a15095e9e8824b8dda094a121c0d30486474a124c28d0f364f42121ccfd180d086e02f802484231a1423242019b163d9c0728f1e83e701340dc41e58c1e07946a880e51c3d079606f943c83c71084533936e81cf09c407341cf839e261c115939a839f261c78882311d9d0736a809688834330045ff859083170d3c1a441898e3a141a0adc171026e064ca148667112d035e06b82d9057e328a06bcc710586315a047c0d7011e3b8406bc2d9057e3cb2047c2c31da1020e65782cd18b500e67a18d8304623b6a017ccb3196a3f42011c023005e) (ReplayFast.packedGroup 6 0x3dc204fc167015231f40bd4083869a481200dc7390296035c0728105027e028c00d80790e5e1cdc395809f070e178c041815f01e21db4378864f038203f20afc01b0e721cbc04f80830bc6035c00080e5020a093c1c3872b0e6e052c2ec864703822e2a078d25f01060e1c007885101e217aa04fc0d7014601e408280e52d9603f4378876d047e1cbc39c814b01a6000400d87b7036e460c004847705d609747428a3d013e1f4c12c932f0e49027e32a808d059e00cc04f877f0f0e1efc3ba82190cee404a0a5c73901ca006c0af8737029605cc0db872f070d052e072815f001e035c082813f0002028c95881290c2605dc42f817d2d96052c10480fb0de21c9485f872f18060f0a0bec00f01ae03940af861302ee217c082800101ee06dc104415f822e30ca072c72f01c9056e45380a881cb1ce40724157a32e000a078c0010bc6093c334889681cb006c047918301ca035c00d8397070d0396051807901ca03c43b6872b25c103c600d80a3020a023c3af81b7008203c414040e58036023c8c180e501ae006c047800100f21d7c236919f02ae057c276415780f2055c1b740e58036028c082808f00f21db437881b703a60104140825d01ca0dba082c0d7003609143978104827f180c303801b020b1ce404740d7a4ba028e00d813b0776057406b80a301ae05741dd813b0036239c47a837881471cbc1d1401b8e5e006c09d83bb02ba035c051820f04163dfc11381052b321c0c44b817d05b208a2082c1cb0ffa0b6c1568e6e8147006c06b815d2f0a04ea01ad23724722f4200dc01b0b661cbc39b872b0e721d7c92e80011efe028c01a861f0eb21d540828103249e56640b88173112e174c2f081930ca2056c09f853d04022dbc40681f715e108063af82a68327455409785ac820b497405187390e5e04120a6ca09030e277a082c245021900d639c801b029a04149278034820b32fc8f28500806b053439c819b0e5e006c92e810501460914000875f056e0ad42e9800d006a0a9a0afc5a51b01055e23282d2806b034c8ae930b01e6256c3e98871006a109c11a414d8036055c00d81050ebe1ce439587370b66053433d815e829b49747bf87370e56006c2d981050a82188c05180010ebe1cbc0a681032b3205c40b9915b0ba6178420c813f827e1944a8b841527920e720a6c2450e72043209fc6052391028e92e8f7f00361d7c39c872b0e6e16cc397813f020a188c2a0814d0326028c000824f021a3dfc2d9810302e205cc8ad8a0a814704147bf85b3001e181cb65820f10a20e6c18580a301ee060c1328965030e262a051c633040203f4363954102e6256c051420180b2105424083fc814711b400080790d8e03342d2974d0145064e0a6801b027e055e15b8703071e0e6a0a6d25d003604fc082800102ce20a40c982b70bc2365c126801b02ce20a417240a38902028a082c10522220c348ad96b6827f1ce492e801b0eaa04fc0a6872f021905367bf80010b660f4c44b413f867a497400087b7027e1694b208468827f1ce4b65801b0ebe4974000872f08da1edc10780790c6604fc0a684ed01470b4c9098d831ece3cd41f5803301450536ad98a3e827f1ce4b65801b24ba00043ac87b702ae0534107807907fe0b940db8009001a080439282170db6034c12c8297027e3c3c799902b1af50a5e5068261830e278212cc32f0656283210bc00101ee060c1df832f12c108064b9853d0fa9006e03c82010035056e42b87a680371ce400d86b30e5e056c0b6c33d0499056e0ad8055072a006c359807908da085c3b686b50db2193c0b6824d036e467c0048a3d04b2098416d83131bd6023482342619d7e3a0c6b48ebd1d763a24130884c84b3096488e912720be2134703416d82da41fa10bce63042e0b9c16d8e92842f50ec70182171b75006e0ad872f0e6e1cac39c829708da006c2f082b705760e5400a87c12aed0a5e14b820f1efe0f2ca14889680371ce4107820d003622f2213c427221237d488585f91c71109e2fe82e3084e3acc71c8d66846b00d421a82351b2a3f1c7e285f51c7110d66d28fe71fca3f6c2fb8e38846b00d416d8d611cee39ec73e85fb1c71072e171823482b710d40e5872f0e723dfc107815b056e0ad42f0801b0419056e2da815b021910d603c82018de61db20e5c6b3049a1ce439587370e5e16d403c96cb1efe03843b686230a821bc432787b7036e0cf4a52800903360ff4aa981d3213608041f582db03962f645ca8ac7143e4bd459141cb80f2236450281ca87c334ac10643db80aa0e5479243d3a85209321e5c39500aa317c65282d919710f0e2ed86232b32178a051c2db1abe396c7358e65011a195422880a30f0e1dd433b43bf9df635ec79c846b1e650e7623289730a6e0fc49ef430d861a44421cdc75d2d6e1c7a1c1c03307050e5e0008477047e3a1432a825d011a1edc0db8027059e0e0e2fb845123350b3e87b8ead059e42da1bcc47704ba08bc175c2811bf9097612e88d281af0eec37282ea8107035c0418c9686df0c7447182db05863a8a19ac5a508d10c4e75590eb21de43946f5845111b90bde2ca854511f22832156d535045e39ea140c28105b60b0483d42819d3a0b0c74742759cc6131454582171de2146212ec25d1bce0b046fa425d85b60b3c6ec4223863e536a104c0930499078639386310a7a)) (q (ReplayFast.packedGroup 6 0x64409a81370a5e01e43b68047001e006c02280c110ce00443a4804700361d5492e86672a720004020803b049e03cc3e981c70bba43f487c90fb209606ac805847d19e50116010819100f2011c007801b008a162c92e800100da020c27584ed08025dac021833481070644098800f00f2020c9fb814b080213a4a9c83d7023d052e0219538810700042c5800f00f2107c19a84e9080200eca9c406d804214f4023801b1c7a01e43b680450eaa162c010853d091a4974000813122b604b409a8137008e006c83080831ec63d847b286b7145601b45f640839352032c0008047001654e48e0811f01062a6412283ea81071ccca8b91a10d71011609680210322063409b853d0a6a14bc03c876d0e3216d4023800f00361d7492e80e1008a16d424184eb27ce1694bb58591012a114c2f4803b10f50116022888b080202541458b6f1c8e020a022c0790eda1c643ae9487000206a458d8897008a0b2c399946c808b011c00d8045007a33cc3e985dd06ea42e48738343209504b60108191026e14f429780790eda1c64023801b025a052c3ae815724ba05420abc497003601e41de82d31c7a505a0a8c001092e06340078079057a16940d48467012a222a0a5c49700f21db42c5875524ba123400091c1057904b624b800f00f2030443380112a7249740fb80430002094424c4011801e004438c875d16de0a2c041c70f06761cfa010c0790eda1c642da8047001e006c0b3925d00020084041815702e64b5c9e4914710521d6410e8151092e14440a592d30352119c2328753004a1614a1489ab0abe501c0968245156e1f4c2ee85292af61b0c5d5415182a208720abc021010601e43b68047228e0e343ac821d2ed6052c0a8cba305ee2d0a0a5c5112aa6140c5d5402180f21db40b387190b6a003c2d18b370042451c3ab87bc8043168c010930a810701e43b68047069a020c514832d25be01e45148be50a92043c3f69271250e48642c6408380f21db492e800102ce011c1a6914710520d6c041832d0a9a5c3c325806d24720dfc2b584a7138a51345ed4083945627d451289fb050a088a036c32d16fe04145a840478296061c00d8079010613f4023806d06b2055c54185450b2a05649038a3b02a24e4c2dc84a714ea302c53f4151830e29441a6815082b3061c03c8a83069a25bc0af837e82af042c0c38079069a2a0c0ab8a7502b259c40784159830e01e45418545069a294418f837f12de302c53f84a714764e4c0a8c82b0fe605420abca830b2a16e4410882b0c821fcc9e2870701e2294451d815194820c92036c187010613f4023801b0ebe0544085818700f201b4078870710262a0a0a8d20700d9032641587f3252e2922036c1871512061c03c834d15060a94528404780364ba4023875f0192055c03640c98ebe4ba4903839080db003c2b1812926aa05f4b769154808f003c2b1812925d2006c03c876d06b21d6492e8001008e01b4153829c80db04ac27584ed10a64df442f976a808f04ac03c876d24ba000497487590eae130c38c800f0ac604a49aa85b500360a9ca4e829d019247a402381592ed622cc20b84e90a8213ec450404787fe0004007812926aa04ac0b385b5027a05cc088811702a21ef445396c30a8220741048c930196330c0238c5117fe01b464740c9801e158c09482a724ba00049aa873314c6066c104840a8107158c0c3800f003601e4041876d06b216cc38c80c902ce4ba40959355025246743ab875924ba00040c9873303364d440b98111022e062420584ef0f7a22849bc95bc831301e4399819b24ba00040078563025246744e28189092e12f43898e34832747a48e888c4831301e43b6812b24ba00049748757233a003c2b1812926aa059c38c85b30e66066c0b983471b021ef4b2a854117a21fa461040c9830e020c1ac8079069a2a0454194b70232168ca248733019225bc0af837f2d5a152c2cb8a7507ae29e20afc187065628ea041c1870ebe057c5408a89296e04642d18733019225bc041920714a1020e0c3807915060d3418f8369010648dc3f88a7924a257ccb4b8a7482bf1d7c2b1800f003604a40af817da5d21d7c1c8415fa33a4d5409581670b6a158c07883370e3a4554903891323c213bc92e81731b2e00043de85410896410412741578ac60e440788337240e46448b387c10375052e0af8baf02ae052c534834d240e1e7a0afc079174e006c3af820702be05f425384b9173a302c5c6417d82ae057c9038b43156e0c8400784f11746052c5348079174e0d349c9881f019e1f5c3f08b6106e60aacb6e834505e209a4588415f8ebe081c03c8ba7135212fc0a585b302ae29a42b1800f240e2d0c0af8ba309ea52dca2487a506fa00fc309944e82bf55a45884157829629a403c8ba70036042c08c8ba310261c1c0788b43270e2d820a5c563001e04a48ce89a91746052c90384c302ae2eba0a5d2e91686052c1c84157a6aa02ac03c8ba7001e044408b88a7162215cc5ce414ba33a2e8c974835b001e158c094812b00f22e9c00d875f0e321d645888b610a220aac9c9881f10421f5c320814b0e7e0ca4922414b863a0bc40de8ab6827f0cb40a241058a9a062a07ec1570b9103c619b8188800f001c26240e58fba2c3433c8b5c800f16a40038275058608bc17340d781a2121c76640a99e420f2473040a38d42) (ReplayFast.packedGroup 6 0x4b5c2c3949f2d6d02ce2d982fd020656647bf915b2a4215042c884850735012e2d9831d000201e4063925b05f20bf47bf95392f2615041cd9521289a4b3c23f802b009612bc2598bc6814313445d5408380424974122823b000a011c00d82a70dc21bdc2ee87330ebe0f6c17c808281333da46c38edf112a3bca041c001007a01547a9402b9ece21cc76d4021804200aa03fc25900ef2adc0c3832d13a501ce88294a101f1017692e82450476001400d82a700b31b843af803d872a01546bf8eff1ea23b5c7a78f55089e02340188672805700ac002803d0ebe0e5201ec02b005a4974122800100360a9c01e80f51e723cec79b8ed319d6186435b86dc807b0a9c069925d0002006c02c8f388057497401582450079012e1a68bd107ee536cb1b8b92807b1d3c086810702ed00ae01e82a724ba091411d8001003600ac07980f51af63cc479b8efb1da6388c675826d03da32f479c402b807a0a9c06980790eda4974122823b000a011c00d804b005601666bd8f371e6a1b0c22780fc805700047e2904f21f637cc0468001195243ac88087190b6602840158b1521ea34d4188804312b251648c8819c8097000479c8d7b1e763cdc41f8f34807b497411d800100361ad437086f71af63cec7988f371e723bec79a86530bda113c046826f230d00d60b987a728061184287402d80f21d6474f400d836a14c402c8591012a035a002c00d008e001419d40118a9a49d2002c00d000a011c00d81370ebe1cb439d8073005a00d4008809900fd004692e8001026e01e40e981491072451c14d851506b6093c055803d092e004410e851b00ba2fbc03c8b31069a1a6c4c183a480230d34025864b0021012e1a68a0d01662c445d7976f173900f609b923b053645ec41c8149000216d400784e30df200f43e88663017a13ec44b4035805a011c002800d0ebe1cb409b831d01a6012c03f80770106451cbb5835b0069020e96b93c911a101fe0b385b50b462cdc3de915c80ef01e40728a2900ba0874031828f0612020c0878be68097006c0238005001a1ccc3af872d0e7601cc92e831d00f2012c03b80e51452017410e8063051e169c184404b826e16d4007846d023a012c59b4077800a49744658047001a04dc0b3831d006a0d6c0ca4035869a00d45068ba30dbe00da016c0050ebe059c2bd959b005a56740bb402d801a011c396873b026e1604002875f2b36006c399807324ba000418e800f266601dc8a3824f06b60be413b829b0dee5c7c8e080e1023a012c35c812d00fe270c016849b137504b620880e319d233841668cf881c3042c1a681d3278e10bc09680e10d7104b603c821d14522ef418440e1896a1294a6d8bd080ef15ec9854073826e01cc333915c80e704dc8ae942924ba08fc11d8001026e059c2da94871b2e1be42ec91b72dfe0d6c03985770a82016424088170cd501ce24b8e47069a05dc8b98811103a27bc02e864b156d017603c8ad4802328b450089f5143e288c3a09454801b006c0238005002201e4010807700ba003409b8167069a06541ad8a29141a48e4512400da4ba155404c91ef0e160034385871d0b6a04dc2aa812d22b9003638e86490b6a04dc59b85a30aaa13d40b3800f235617ac21f8591275a012c00680e080bb01dc09b871d0b6a01cc59b801b0aaa47bc385805d000a0264007915d025a030c4369408825b13d4b7380e185764ada041c079116a020a05cd1151721020e03c834d1ed62a4c70e8ac880bb005402e953080e700440398079043a2f9403c8bef04e22dea039d25d000201dc09b80210022001400d834d010605248a3835b00e602ce2b5970f1745020e92e8001002201dc09b802102ce006c1a6819506b601cc0418ba280e73cdc79c9149242248e440f8709121a2ebc484922f107601ca041d70f2472159c4e28beb1ed62b4203bc01100ee2ebc02388bf00ef00840088005008e006c03b8a2d16a601e45f78105170501de03b807905320d34818808300fe052441c8b491696221457e4083869a40c40418b4d11ae2cfa041c34d2062155495f864b246e12a425d8b49169613045a3407793f627c45004073aee22d82036c0b30631012e2d1813711960c54a3183f90c7900a619589ee804751140f580288043011c12c89ef065a2ada008c75f000b011c00d8079069a1db438c8749002201b403b840922f64574297816f1f9e0d6c3ac80210bba1f0492e800122ba038429a852f01a6060439f804b00e6008c07b87d30476020c0028528804714ec0b9946d01ea008a025d25d04b2012c039c245163203da025c00105da08ec02590f911d65112025c073202207547e340058172010c002804b1b5240248078e33131e3422025c61b00963934725847d19ad02e62f381b1177e3a02041d15d001e222c13580b9261501de24b806d002201e43b680470036020c204915d0a7a05bc7e7875901f21774249849900ee4c52041c4970b4a05bc29d80f880db01e43b6801124ba059c38c804700364574414852f0fa61774153873f22ba04d40b388291f9e071c04187590a6a00042da801b00f204b403683ef02ee5874126412da01639246f790f9210645bc12f40839f9e1d648ae85350002059c2da800f00f2125c1d985a503520fbcb2f888a80db15e42d291ba808b38ac71786b71c5900865158bed0c962eaa008c12d0042)))) (q (q (q (ReplayFast.packedGroup 6 0x41ab41b78002170a0dac00110010076000801c8367000445641b180024f0a0d4c001108503fe00080fe833f000416e419d800223ea0cdc00111ed06560008d588327000413f41918002512a0c6c001233106260009456830f000466c418580020bba0bec001154505ee00082c882f30004547417780020ac20bac00104b505ce000902082e3000472a416f8002220a0b6c00104a905a600087de82bf00049ed415d800221a20acc00123b9055e0008df682ab00048294151800242320a6c0011e81052e0008e4e829300047a441418002094a09dc0011da904ce0008f3e826300040bd412d800205e208ec001212104360008df88207000466740fd800235f2074c0011a7103960008f1081c3000467640d78002437a063c0011e5d02f60008d228167000468b40a980023892053c00120f9028e1a98b7a813b450404e87f48143346c832409b887a56d204cc0011e8501d60008074810b000440a40838dc25bf203fc32723f901e6000817480ef0ffc1a3407380023d1a02ec00112150166000943f00020884112822b1b3901560008f44809725bc4ce92f7132d01260008232808f0004bc5402b807600aa011c023288a011c7a58cfe808f07b4493403d812e0f8201ac11f1f92010c43d40338ed600ba018c17502d205ea016c65f077100ae2aa942e804300846799119080a447a010c0211a7a101c88d4021880609ea00fd02f043e374200dc349183631ea008c04d1c410026000813b02ba1154003c0071e8e3c6c1158d86800f001c11b822c800f3c441178d7c800b16942314001800a00041dd815d0276006c00488e70c1a23cc3439447000d002600083bb078a007a002c00107760f1400083bb02ba04ec0ec88e7000a083c07480a31b41001605480051cda0b04796400585860b6c72f4003841a1ac42824001800a1c9400080110006006c0ee80010022000c00d96c10f6e5874ab681cd001255d2000d25d0022000c0028047003600ac03f80010e4a00b401040018b4613d40008003049e50a40868171011e30f499b97928057000411f87b70056145c03f87b7047e00040198020805b00b40c3827d149100b6534833900622832015c7b7008205b401580330fa601dc01691ef03de07c496b947b19e900ce79b8f391af63bec79996fb176900b65fa87d280575ce478f4011a4ba00ac03c80110eda16cc023831d00060014016802109ea05547724021869a00cc0108035030e283201aca6929b62772019c079069a0ce40188a6929b62a0a018c10f030e1d6c10e402d800a00b40088005014100ae008800500560284016c72505222e1a015c01100f21db42d98001008e1cec39685dd0e66000c002801b1e323c6c30d85ed005a00ac78980a10eb22312016cf1f18720ba47868ecf05fa47541718ce71cba516401a402b80023c6c5c087b71aee3bdc78a82670066114405340118006001400d875f002201541ca8f511dd63c4c0ed87248023011c39d872d0bba00143a883070022055429b8ca71881004602a8c3e801b15d42bb8fd08007000c2ba85770022055492e8047000a0914000801b001a3da476f8f3903d601da006d25d001a0a6c37b805c801b0a9c001857b00f21db492e80110e3215dc2ba824502aa003424b80730eba34840b9874e801b000c023800504ee164c0068a2b004216fc41587f3141a0d340c395e113a5008603c814c801b003410e81870dc500362c9834d0b7e20ac3f98fa9156e0cbc2d1800d03090046008800524ba091411d8001003601e47b48f071b0e3b7c779808d0be600c40ea861b25e61ea43d887b30f7e14ac45d88191c5a3dbc94c802d1ec63d4c13380990c7e06fc0ff84b917090046001925d048a08ec0008005002205cc010829b11d60284392801b1dde074436187331dba39a41718f6c8043004402380210109009e79a8edb05ae399a010c005008e01e400185a502e6497400885770aea091411d801b00421ccc2ee872d0e76031c17e85412e9a105c015805905790046001802702e60042013d25d048a001400d8733004307443924011800615ec92e824504760014023801b0022043406385dd0e5a0be415386e10dee080c01e4011a4ba0a6c1228001000a006c0508725001a01240168094801b00345b88a68801b061c8b0400380f24974041829b0eda16cc010873b0e5a011c2ee8733063a09140008277000a006c050804b02e2004401687570ea20be4181800d0006225c6248c470d6e312a001c29b048a000413b85850a82000c01386b901ea1c9404acf2b1a0a1adc0cf8ede804f042c24b80d701f210840e040038002011414d944d0006125c25180f908261192001c2450822034c22380030efe1efc11d80010d7203d43928f2b1a0a1adc8f340118036011c002827724ba08ec122802101060a6c03c876d0e661774396873b0142012c0b8810b0b66034c18e8001001e02cc208925f1e4a02f4090853502720c1c099809b0eaa198444b801110da06cc7e480270086185435284450e4a111c6ed8f2b000618d431b87830ff60f4476c82cd1ebd004603c843d0882025406b80110d7a061c5414011802209844f989fd06ee275a06bc079069a125c23780f9030e0ebc03087ed24e205043c489de8137003c0f0875d10a2162c30a8043023e0094995809b01e602ec25186b8817b16cc18d93131fa2) (ReplayFast.packedGroup 6 0x6c05e8151080a02ca05bc103023a135426f93808123040c373876303fe07dc08e9381016e23b422e84d7098e196c8d882750e561cdc82b80f70122063c8f180d082071d8c03a8d7502061d8c03a879b0411040e0a686e5270102ce0818215016505460ab821502a905360008763039d04760258007030e23a4b6640e18eaa09d202ac0e100aa10140a640bd817a054408e416f8ebe2e0a07dd61d0f6e453439f402b805605e201ac0fb03ca012a015c1d503ba01e401d8177045205cc38e802b032605bc0eb8071006a06e404981012e9a52520ebc3a90b06092201ac1dd02e601e401d801d01f601c420b842902ba00d40eb803082df05dc03c921902de0b62052c221059a0292047ce41011d075607b817700f205be346816e8307415c13a417782ee075403a40f781ee060c0254151880a0542000c42f000200ba178c4df005d0bbe007861285db101401742eba4825522158c16d2b0e01d2154c24708c9053e27d88a4828b1ccc23640a782ce168c098404b9322029c4e8899d0e820ac402589cd05522302025c7671392051402589c5229220ac3f98981014e2744158832b255e26420a2c2b1029e059c158832d0ece272405389d1133a0aa465d81450b2e042c96e89b880972584053919d009625ba053c2b1014e265c18f82eb12c21d7c4e689910ec2272492487f124a245241878add138a26e4af9802e85d7029c4cb82b113220bb441587f3130a0baa176c761139215348a485bd138a165c4dc82ed23ee00bc56e82ea85db1d844e4854d0562029c4cb899106ca042c154879885d71d7c4e6427da51a4c12053d21905621d844b789c913220dac4c0827d014e2584173c1230a9a0cc4a7140a793220ac44c0827d0ebe0cdc15382a90656029a167c3f1005d0aa61a7899c809727444b082b103022674025834f066e1c74097951105520b3a172c559005d0b1e092881f10461f5c93882f5058e0ec2082c327020907a60f490f885c716cc9b3857d0cfe1c8c096854083170c7c0c542dd8b6e0e62004c00905ed044e004811285b7002452142d980121452056c00901590b5e004925685a7002458a42cf8012529a166c0091ac90b2e00494ce859300248bc429f80120a7a153c009054d0b0e0048b44858300245cb42bd80122e3a15dc00914c10ade0048b90856b002447f42b1801226a2156c009173d0aae0048b58854b00245ad42a18012281a14ec00917390a660048baa852f00245ca42938012280a148c00914190a360048a0e850300244f4427f80122cea13dc00916ad09d6004876c84df00245d7426d80120e52134c0091621099e0048b0884cb00245484263801227ca130c00914a9097e0048a6884bb0024535425b80120e4a12cc0091625095e0048b6284ab00245b0420b841612420f1c081009a078a035cf2b03da01aa0dfc049037d07869b38168839f35d403a412d8abe5c9a024c0491aea04c42c485830b1e0782083c12d020e057a0e1c009038501262d281cf00921bb49c0404980f25e3c02441cf800e1a3c0e7425180f600ba127c759062109262ba813083fb10bc01740b583fa15c405a81fd10ee4e3c2b687a30a420dea122c43902534dcc017c12917921d7c01741b390a6030c42f807882532dac017812904a104ee18b930482530914094824f06ba26c409d834f1f6d04ee12286b50252571c12785690ace2d9a094c13b14ea003c02e8245049e06cc094832704922f1c2b5854d0b7a20ac3f99249163904a60948a1684a70d3c7d4413b82762d1c0048181048a0d9c09d838f087604ca128c761178d093e09d8b4684970dacaac42498ec200ba09dc13b005f00bc5e5413f86c2110a09dc13b243229d4122910d16d504ee1268a16805f00241228b6b06c61d0409d802f142e092421d910d256a098c53a413b801204ec3a4876c827704ec13b82450ece2f1c12585a30876151c5b58a7502ce46740968a17021604fa125cb6b048a1d9c5e3813b04ee0d8c1498bc282770024122843b0e92092c09d8251049e2f0c2d18133261e04c2128c24506d20d8c59e413b849609143b38bc70876094418e8b0302762f0c127835b06c65bfc52b413b8aaa1ccca0e87b70275094612582450876031c1968a16849f09143b38bc708761654122970f142d092e122843b0496093619b8178849709143a4824b25d2294c099424b80120e42124c32d048b00245c6423f822e01e20f3c59506da15148a4828311bd01be03791548293049c2a6832729c504ee09d80e502da03f437286d300aa05242f981e707ba4ffc8e1423b80122ada05cc009017212d4368423580122e9a0dfc5a5037d08ce0048ba2846300245a1422f80120a82116c0090fa504a62b181288453002419d42278012531a112c5d70899088e0048b31005e27d201ac10100690886004838e843b15ec2c781308433042c03c4217a2e20502107c4952859082e0498448800300045d84209800251ba003c001000d00c60008030813f000404f417f800205fa00dc0010035080e0008230840300041ea41ff8002117a0fbc001182107d6000957883e3000414641ef80020dc20f0c001066500e60008038839f00040e741dd80024efa0edc0010491076600083c083ab00041c2406f800201ba0e9c00104ad0736000824a839700040fa41c1800243120dfc00110c506f600085ba8377)) (q (ReplayFast.packedGroup 6 0x9fa031c15500dd00de126803700c62aaa01bcaab04aa0a3c12681070662049415f8b7b020a00dc38e8a5d16ea16d40848121026e2cdc25482cf16e504965bd812502de01ba092c24d0a9a095419884bf06fe1ddc09081232345041e1268255051e0cc40a483ad0fda49c40768147021600642ad87610b3e049414d810724d9052600c8250828f093412a8331051e00643b080bd061104961268b77057e2962090c54d051e0cc4982827d104620ac1ad92710f22051c42a812111990426147833109765a5c613827d105604841ad879102120662082cb3f015b09540568767020902b60568a5d04aa04143b0806f049a023c14a8b8325f60e2423a80c116e502b6056810504a902b60c0806f05d209342cf8761015a0494093821725f607940a4825705564cfc13d4125849a049412a429b8f6e53fcb0e941c853310e4069421785ca085a126ca01049a00cc5bd424d8456093450040f18a960edc1e78707081a18cc0784081a8b21504040817284d707dc015422b8b6e08ac12a425b80de05540cb42518ec202f2099c13300dd09262db822b820a2cfa099c75f0179049e2cf855b03ba1712003c1c3000d0416099808f14ba049c5bd8a01020a454c0b741278266023c52e8133001e01345bd8367024e0c7c5ba854529c6082e13b802a8267082c099919d04562972099c13304164ba41ad8b7b16ea452441587f32cea2aaa099c133234608ae093831f2535082e5bd8a01020a082c0b74133845604cc8ce8a0116f604143af8b7b20622e0a099c22b001e04cc0268b7b04922decb378a008493275408290310ebe297a099cb7b0266297211fc75f00dd04ce1b381330ebe01bc7db8569137d04ce174825b026508ae18f8b7516f6456491c4197831e0b3c0cb4125864e049494d4225859e124a0a4c327044a0d9c0a482190b3e08ac9268163120d08ae2a1854f042f05442e2414996f6041610b8105044a58040a44225811e297210bc06f097e0a546aa813a842b13d40244213815e0b3c017406f85ba01bc13a420b86d21c5418f854d2062224c163923080df01bc0c088c9041601ba107c85311c1082e51582dd17da082c03c921900ba042c5a8832317ad082e047806f80de0a62069c2cf091d01be5bf8a8500de3e6c59a408181a60202104c0d309c9081e069945c839f034c0e7407d81a601f2100c0d309d1032e06980ca83f7034c7fc41f781a60a9a07cc0d3053d012e07c804a82f305e4025417782ee012a0f9c2f1009501c6038804a83e3094402541e989b2012a0f2c4d70095078e263804a83bb133c02540f381e6012a07ac0f5009502fe05f804a817702ec02540ef81de012a047c08f0095011e023804a83af16940f841d58b0607ea0e9ccdd03f905261b3814880d70184035409b8b4a026a0e6c1d3039902061ff8080839f0ffc27541b787fe0f8a0d1c3ff07d1067e1ff83e4805f10cc0174197885600ba0c9c42d005d063e265802e831310740174187883e00ba0bec3d9005d05e626a802e82ef13340174173882600ba0abc40f005d0556327802e82a719340174143884a00ba07fc41b005d03ee211802e80e301c401740dd87ea00ba066c3f3005d02be2af802e8153153c0a14087801e224203dc69501fd01be0668b51150a012c4a4807b0b4a01bc057407b950a02a43b08bed00962f5c03d8a2b2a92207c067808716fd03360548761150a0d9c5f680dd145658040a440af8f8e28aa054c2dd04e90136278804a8023011c025801105920622008c0470dee1b8402680110399013637b81b10dc21bcc03c803b008e068c07d804d009602bc06680a881f717340f1404d80f200ec10e81b10b6a059c7238ba904d607740a9804d01f60202008c079007608740d880110b6a059c7238ba904d604440f940118096082c00880af0151054601784dd0095053626d802e816b1a6c05a414b9f76085a06ec20701ba0c740bc40dd81ba0cdc5bf834f018d03764648b51024e11e45bf407b801e13c403d871901ba0cdc5a88be9024e0d9c2a2960129c5037611f800f09e2158c5f48971033d01ee00784f106560c7c5a8807922aa042c03d8ac5159e4d8401740d981ba334406c8cda81bb03740718d5a823b39446ff80d51a7d044e17f95d0803f080400f822b042636fa081c351000d03a67048cd31c2210bc17640c1899200ba04fc1130179023e047875f0205023e081921902ce04c42d18079120e017404f80c1011e068c9ab8865005603cc0778229230610bc017849919e608b40f4408f8206027c90c81670262168c03c808f034e21941148d970bc2244c0d4408f8206486402e81670262168c03c814101d255cc43291390452023a04fc02b045e00ac03c811d0346010411c809e823b052c0b3890722ba0474015853d0a5e5cfc03c81b122f60174397916d029a03e42158ee6829b03d4107414b82ce040c90c973f045205f208ec10302ce1d640cb410d847200aa081c02b008e059c483827481ef1584017404785361bb4023829b0d2203da010c02103f902f605e82d681ef06dc14d40e98bae179400e822505361a2205ecb0b165e0b6a05bc87b005d02ce0d88462809315548f1886c800f001c11780490166000437b80068167001c379822f000d0246074814b01ba0354086401b886200ba003c0070ec601d408180b729d602dc01787630122) (ReplayFast.packedGroup 6 0x12e39c872f0351005e0f085a5002e02ca023c05f15a1005e22b80170056011c03c822f00b5005e01580470b4a015c0b481b126ce118c32c860b02fa04b400b804b053201c48df81ee802f16240239493002e0bba02bc5a5010e10e496984630cb2182c0b4805700f1021e042802b008e0a2c0b4807926ce196402b40858b4a02ca03bd1a304bd01ae37280252949017e5968be5150208cc512828505cd016e0058d6f0c16023c022803d0b4a1edc0e081690b12160c02b824500b6012c06880af002f005c04c405b848a0874047806f028603ec0b9807103de060c1108305034a074445c8039094e22da02bc5830b12010c03b81a3296e142400786130132012c44e8056808b002c2d280a0807b169433f89928063002c01c40238e460222005c0230006167c0e087b72b0601d40058003029a07dc0a840238016000c0a6815100de03040c487b70032008c12194990089008e2cf818d0281000e0118002804b1edc0b6402380461edc37b816c801308d411980090461000e1358002804700940058023031e07dc00140258016008c0c7845b0c161edc15840238006116c10086ef00550036795806b18cd000e005817903e606240ab818701fe01e4021916d000600348f78079038e0724009801500b618b4043811f02b2160c8e5400d801a04c42c4858327fa5652001c7b70016061c0c48079008605e40ab80ff004a008c5fd80030c1655444ad8031023207040078229022621ac18293128007002c0c387b7031200945fd8023005603cc03c8043011e07cc037817702ae03fc0a082750e32000c4ad828b012900963db800b030e062401580f302f201e48b68043011e07cc0ab80ff004a050413a82cb0e321cfc00185770b464cf42a04003834e070410d8003060a0882012c00b030e00ac07980790086023c0bc81570c1608f4aa8895b023204540e0800f004a017c09c911105a62a8411682290442032c0c2403189ea4f1c892400b8f6e01e40218093028200c40e0820d0ba2002a018c4590b46067a005c7b7010a002c03c8043012605040fc81a7043a011c07a8277011e00c41f3895b034605a40c881d7038213d428481630b06083401e85d90f42027c003806f0306022c052831d012a08ec1a783a70fd61fc43f092510696159c2dc8ad48127182c049400b8f6e066c0b680750c16197c1f3800b0419021604281350f6e1bac0b64085828e04d437780850f6e04740a04085826a1bbc0a387b7028202142d18124828f04d43db86f7033504d601881cf040e116c22c82750f6e05040d385b100f2010c09281a3038205740c880212cd904962e881c1041900c6018860b08b602161f3817f036d00c6018807700f100c62cf8033010a00c208ec19f036e002ca514031806201e2042c7b7023a05040b4803d010904762a89193008613d43db83e702821d842e8859f0b5e566c4ed410d831e01ba065c0cb208d0406023806e8197001c1a0833f2169012637b806e8083043400c80cb228e04d4080853d1f9e06e43468667290e0104024819d0dee060a086c0cb228e023c0079463111601040e681f700e9032e8a3813502024ba40b3808f1f9e032c005815881230a1c14a826880a333cc0488051067e354a056c155031e084a024d4290159008600784f50e320122000c021000104260a78024820b1ad40fb40dd8b8a00e425e82e4806b125c0fb803481b312f411284bf09562c9400384ab097a089425f829d06be01445ef93030ec209b2050c03300f2166c018c0430061014606c811c804307f401084bd00a20282017c0cd005d02a61da8290803718a400d4099913a478a049c45b07cd023625884bb056d00e601c8edb01320b7c168838080a30cfc003403980723c0c04c8051043e360a028c02b00723c0c1238f630caa360c04683830f6e3d6201cc0990072014476d809305be0ae2049c03900a23b6c06e809880a31ad408681bd16fa3d8a01cc06f012600d4023803901f208e201ccd83012638a40378035008e03546798039047a3d8c0378d831db6026437986e11ec23d9432982df1ece02a441e8eef03d60b1402881c71e6a0bec79440a9888e236c8b68078812701bc6c1809904163c5ca3c8f63046e08e476d86e11eca1bcc7b080932e3a1ec43ba867081273d8476d80931dde07b40548cf281bb0b4479a40bd8b3e0b942e240ada90e123202bd45900ad02a68fa820c80d305d40034037859e05dc0c94007955600dc047824d005601e4085806900c203d497d8b7b000e2b8c556833104c1001e015803700d203d497d8b7b000e16545ba4069806e2aac0158047011e093405680a90b3e01a2056caab065e0932054cb7b00f2042c0038037011e093405482610eb60a92054cb7b006e023c52e824d15560cc403c810b005609dc00382e7164e0dac2ca8b00800f02b42d18aab006e023c126802b008e001c5bd80698ec2049c10b826d0d5e02f403487651a89001e2aa84f50b4604c42c18037015a001c555802b001e0574045810501e6517c24b804700de07040bf81b100f209342db822b10d64c1459b91cb104603741fd880724e201a431b8109015104162d181310b0600dc05681c100f2003c27a92fb00962dec024871d045502b600785550b4600dc05691a9005604c407a81d525f61c740828b7a82131c2c286839e820f167c10b41058492))) (q (q (ReplayFast.packedGroup 6 0x4014800d004e4d54055804f233a0184050802f004602e403880788053000401393550156013c8ce800d00c201ac0178023096a2f44012c1e71645008e000802f10de20ac3c8820b01d500360158001009e009c2da802f04ee003425d8049006a08a409b871d00520a4c140802500ce0a8467984e10116008c03b4029805227d201ac001009e003401784bb0142009c2b18bf300e200d2024c027114600bc006827700920a44014c04f005e12ec035836d005258ba024c9e304c6019c1958cea801b009c05780ad001a4d44020c9f5144601ac027802f0aca0a42006c0ad00d6013c017800d00820a044f1856513d90106000802f009e02b40068041063a009c9aa919d25d202ac2b5835b159609dc035804f005e221c4d683ad04c901060008ac0801b018c013804126aa4554a4e800d00c60122020c0ad00c600bc027822900ea0104024c7b7009207f2020c02700ee0584180804102bd01de02481aa80eb000425a84a9143101c6095937d041d01ae035823f04dd01ae027802f00d608fc01d96bb10561fcc01392e906b646745f582a3167101ae0038001005e013c50f89f52d7620ac3f980a92309013e02780a11451014e01782cf015e02b400f803f00e9013e11f80a117de009c00780a125d20d6c9aa802f009e00741118b4f240e001c0ef81110e82229c24f8bde809f028400e8027001e02849aa802f04460bcc0d98bde80870004591403b80022f62013c04300a60004013823f007600bc0278a7915120324b5d4027847e00ec027835515122924000802f009e00ec53c96bb10561fcc25a828303ce0db41d68a81063a009a01dc04f00be00ea01ecb21165900ee11f804f03ea00f45f5914910561fcc01d8ad8807b000402781f5005e516c2998b030a8e4a5c18f8b2d2292207c411851f100e037c06d8b2316522bf4078803c80bb12d401c405381422a0c021804f00a6017402fc34f000d0176050804f005e4ed45984053847e02845f7404f809e01460508234809f013c13440278142512408c80030f6e009a027c02f04be013c01696bb1642207c06784f3047e0b0a027c00104be003c097804f0b46014411f83370582046c05a80b10579014612f802f2d76207c0679383000d013e11f802f009e2c84137404f800200bc5e89149047e207c9ca82c0807b158c086803c809700042cb8296808702845148043000200bc25a8a1e808700e4024802a807b04bc16785b100c6007c109871d066e47bc59b84ee807716640174035841200e2017c101005500b60008296804b4d8408782908047155414d401f815e096a00ec00117a9005e02f8234800b0a4412f82eb2abd000601180a50096005c000802d097a00d412280708003005c0828023009600941e3801d00d6020c0008079007607bc0b4804f00a6162417140018002001403c400180d6008c00f804b002e1edc08e80570001001600f804b000a02bc109802f00dd001601e801700960144021805d000a10e4a4c40438096010a028c017097a012c03b80438086068c3059217016500f600b84bd001e0f7c27a806b28fe008c0258017007a227407080570136001c10a86b100a101de00f804b002e074c07480d519e501d608491cc80d71674025974e80af1d640414023804603e400b404586aa0392016c04b0071007e39c8057003e041400b401f80ae007c00b85a50096037200fc08700ae0114025801f00ae00b4022804b002e12fc0518194805b015c03a8087008a00b40ff806a80eb16bc2d9808280d7021c02b8601008a02542d2804b002e024c0b38077048a12f400f40458096011403a87b7010901162d2804b2852118c022806b2852021c02b8017009609042d2807b2302025c07380910342349c07080d880d7012c2d2942908c6021c1208057002e050c25e80d680af015c03540878096009202bc04b010e015c0a094291add029602580cb0149015e025801701f2015a08ec04b0f6e0904232402d8c0200b206bc04b023e047406b411f8096047c7e082df0e5e43fa08fc04b023b1cbc0da41158d6a1992037c6b50295007e35a801e80d701ac03740e18d6a0382089c6b5040d040e35a94b4815b02b403740ff8d6a080207dc6b5030500d635a80348023004403740d1832e01ba065c1bf00dd00b635a802c81671ad414540b1835a01ba052c21100dd02863b3806e813f1ad49c040998d6a2dba04ac6b50f85024e35a838a81171bd403740898de201ba043c6e900dd020e35a827480ef526400b4071802e0174a4c404b802e09ac025800b0d0a05c2025c017055e008e03c81d903b5005e00b817903d2078c0378023009601a607a802a8097001c047810304d2097c058829c804700ac00b81e503d2003c13a801701ea002c0b8867f078e0874047804b03c605e40f2849700d23ef4011809f0442455403b4069802e002c0b883c70cfe1c8c07a816902d61694ac1821d011e012c0f281e302f2125c2ed979300d2027c03881cb00ef016402a4069810601a2038c3fb0eba18c40e2822080bf189c541405ba9aa20243b94059800e01dc054834f088608d2025c059009600ac00b800b048e05c2025c01700b2002c0f4817902e218043d085db0095016600b81e903ca0164159807504ea16cc2d2820504060e2c0b64059802e07a411740578f6e0aa200fc05916fa007a012c02508c9) (ReplayFast.packedGroup 6 0x1b4516400d802600fc006401b80c20094009803f0036018c3b08a890076008443087f3009a00d2010c053000d006e009854f0f161e343c780cf245e49c43f780970ec22a2403385250101004e00981070042006c03d8051004652641218e2e80470064009401b8ec2004e0108013011e01e410e802301ee07c402b8117003602548aa822080370084046805500ba46f40a0806f0136006a015cf531afe01f47a6402380f2008401e8039043a00dc04a802b010a008c025804480570084020802b011a002c07a87392b3a02dc066806e8097021403c9599049d0116114913902f500de003835b0056008401e808f04ee005c02c8045246a00da020c04b010e017a01ec03d00822f7a002c13f0009025e125800481230afc002400983760022041c083000902269da800481030204002406b80d60012033c067000901fe9b0800880fb11440044077879e002203ac437001101ce2cb8008809f013c002407186c20012025c04b001101060208008807f00fc004403d807a0022026c32d0009010e1b58004804b0094002403b86da001201bc3ab000900d61d68004804300ac008809302ed0046014803b0022041c02185b1006e02ec03c8023015e054c0108034808700a4109803b8056004407780378362034a014c029001100561a78004801f02fcab340058056024c0038015011e00140198761024e041c12e828d055a048c0388258800b023c11a8005046a002403c810b001e01342b1803d011e08cc9c9803b261a207c1e6880b006e010a02fc1c300e501160448008800b00240028006806f06c40bb803701a603bc01540438012097c134805f053900ee004821926c1004e0098008805b002404c8029807e00e200ac015005a00cc1484015802a006411a8015011e001c03e8268802b005412f829d016a09a200ac25f0e9200a400a8022806b015401b4029805200b63a480228003002401f8001007100a6091859f2e9e077403c810b104e1e54a878006803b077401c4015818202f2009c035002900260168009011e004c01d8043003a00cc0144043a21a001a01dc0450026048c2a6832d0086024401d404580120114009800700860d842ca81650f3a0d3c0354045808a00a402bc00f009900ee1b594e2801b01a401c400980760034027800900ae00a409d83650085015e01d800d00ea01148ce8057002501d601d8545007600340c5800680af0c7c03b403b803a1d8401d800d006600a403f8042802b025c01c400d802a00340148007006600741a780570026130c011405782ca0d8403a4015802a00742a680090b8220ac3f9804f04a6001a00ac015000d000e02b800280b7016c001409b822a000a037c06f0005011e02380028003000408980028133000c0008102812f000c00080fe812b03ec0014093820a000a03fc07f00050246b018002811b02cc001408b8742000a044c30f0005021e000809f0005021604c80028107139c0014081a69a000a03ed033000501ee782800280ef25740014075937e000a038c6a9000501b6bba800280d75c240014067a74e000a031d38d0005017eadc800280bb000c000946680ab00049e34053a64a000a028d1290005013e14a8002809719bc00140498d6e000a022c00117a1010624e8002807f12bc001403d8966000a01ac4b7000500be31b80028053000450f40278d32000a012c2850005008e0418002803f1b3c0014015800600043b08bd90e822c8c1a788c08027000453c4011801200e2006c001169100260018001096e12fc25e8497017a2f52001c013005e000c0048011047e097c1378b2104d1001600282688007003400480030e0e484400880a704650026008805080070044050823500120034017813d03f60004006802f00260024008801f00ca0284046804b19e6000c0448023002a0152011c00d005e4ee40044015802a003200fc00d005e0194008809d04f209a200ac2d505c22b8a009c0110059002611f8013004600242bf858500020044006802f052e09a4590806d015e018c38e825f053a034409b80ad007e0202004c001005e0034008813d01420a5c11884b5015e0c8c3c080088027004c0118741000d004e00f8011009604340098497001a15342de881f002a008e008826e803f0004006854d005e004402585bd103e48bc00f82b50582099c009939501a604a415d80c3018a1a4c3a5871100a5007e02e802e802b089cb8d829c80270004017801105820af444382668023017c0088013001a0cb40a280c6802300bc008828901f20112008c00d065a042c01780a1002a001c015834f04ee03f400881330612038c13e4015814e004e0178015047e004c012801f17d600f4540401f800200540178025002608fc006854d0ad616f440f80cf004e092c59c801f0a3e008c1214027802a00bc0128013047e00345448a49003e01b40118a7e804b0004009800d002a1534017856b0b7a207c0678a7904962c8a009c001047e004c01d8bd1002a00940174013800208fc00680150a9a15ac2de882b0fe6009c5f58b2d065a004a013c00d002a00bc25a8121047e2b640f38a9680470004006854d0ad616f44119271015a0184076401f801a06bc0174015847e02845f780a1001a2f941388006802700bc14192ac801b0034017802303f6009c0078029003e00fc03e8013002a056a014c0410047)) (q (ReplayFast.packedGroup 3 0x1dc03e808b0e5e545c0234017804a3c547ae80f30092389c7ad8273147a3bb200ac01100160024336801b008600ac110806922a9004601480128017004c01f80308013009400680210022002c00a8013007e005c5f28009108a007c0178ad4802f512400b8006802b004c039801b0a96020c00a8006804300b4009401b801a004c54180730e1a20ac3f98007002a01aa006c00d0036010c3b08013007e007403d805104da3d5200dc013007e003400e8a7f00ea0fb40138471101e1d8442e80211511003600680250026006c032809319cd006e01989e10ec228b40548088801b00cc009803f00c2003400d89e10ec2) (q (ReplayFast.packedGroup 2 0x400e8007011e00cc00189f51652292454b807100b500060018b310002023c0048003002600fc5248005000d00260018b31001207d4001801300f2042c03f8b2c801327d4001c0030032023c000c0010025000e009800d0002010400d8043001a004c004866d0362002c0088099002a00ac001800f002e) (ReplayFast.packedGroup 1 0x2000c0028019149100160098005000200cc00189f500ca013c3b08b39009a0242002c013007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28963 : (runProg 6 (evenMask 217) (s28963,get4 s28963 0) p28963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h26 h62 h64 h70 h78 h80 h84 h87 h90 h93 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,Z7513,(R u1 Z3 1)⟩,⟨Z1064,(R (R (R Z5010 u62 62) u93 93) u126 126),Z1064,Z1064⟩,⟨Z1849,Z5984,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z7011 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4088,Z7645,(R Z190 u84 84)⟩,⟨Z1208,(R (R Z5301 u62 62) u126 126),Z1208,Z1208⟩,⟨Z2029,Z6450,Z2029,Z2029⟩,⟨Z2772,Z7205,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z434 65),Z4560,Z7759,(R u65 Z434 65)⟩,⟨Z1391,(R (R Z5536 u87 87) u93 93),Z1391,Z1391⟩,⟨Z2176,Z6785,Z2176,Z2176⟩,⟨(R u113 Z2934 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,(R (R (R Z4797 u62 62) u84 84) u126 126),Z724,Z724⟩,⟨Z1591,(R Z5749 u93 93),Z1591,Z1591⟩,⟨(R u109 Z2320 109),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,Z7407,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,Z7558,(R u65 Z31 65)⟩,⟨Z1104,Z5038,Z1104,Z1104⟩,⟨Z1877,(R Z6078 u70 70),Z1877,Z1877⟩,⟨(R u113 Z2603 113),(R (R Z7057 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z269 u14 14),Z4224,Z7674,(R Z269 u14 14)⟩,⟨(R (R Z1249 u84 84) u87 87),(R (R (R Z5361 u62 62) u84 84) u126 126),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2054,Z6526,Z2054,Z2054⟩,⟨Z2819,Z7239,Z2819,Z2819⟩⟩,⟨⟨Z512,(R (R Z4614 u62 62) u126 126),Z7808,Z512⟩,⟨(R u26 Z1415 26),(R Z5561 u87 87),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2222 43),Z6819,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),(R (R Z7343 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4860,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,Z5774,Z1630,Z1630⟩,⟨(R u109 Z2360 109),(R Z6942 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3463,Z7426,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,Z7585,(R u65 Z69 65)⟩,⟨Z1128,(R Z5223 u87 87),Z1128,Z1128⟩,⟨(R u109 Z1931 109),(R (R Z6264 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2653 u60 60),Z7112,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z335,(R (R Z4364 u62 62) u126 126),Z7697,Z335⟩,⟨(R u26 Z1310 26),(R Z5390 u84 84),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2076,Z6674,Z2076,Z2076⟩,⟨Z2850,Z7281,Z2850,Z2850⟩⟩,⟨⟨(R Z586 u16 16),Z4696,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1471,(R Z5662 u93 93),Z1471,Z1471⟩,⟨(R u107 Z2241 107),Z6858,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3121 45),(R (R Z7363 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z959,(R (R Z4887 u62 62) u126 126),Z959,Z959⟩,⟨(R Z1672 u80 80),(R (R Z5800 u62 62) u126 126),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6966 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3519,Z7447,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3886,Z7612,Z141⟩,⟨Z1155,Z5269,Z1155,Z1155⟩,⟨Z1990,Z6328,Z1990,Z1990⟩,⟨(R u113 Z2718 113),(R (R Z7178 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z365,(R (R (R Z4416 u62 62) u87 87) u126 126),Z7737,Z365⟩,⟨(R u26 Z1326 26),(R (R Z5471 u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2095,(R (R Z6764 u16 16) u80 80),Z2095,Z2095⟩,⟨(R u128 Z2875 128),(R (R Z7305 u16 16) u80 80),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4749 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1575,(R (R (R Z5715 u62 62) u93 93) u126 126),Z1575,Z1575⟩,⟨(R u107 Z2277 107),(R Z6902 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7383 u16 16) u80 80),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z999,(R (R Z4935 u62 62) u126 126),Z999,Z999⟩,⟨Z1775,(R (R Z5848 u62 62) u126 126),Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R Z6987 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,Z7477,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,Z7524,(R u65 Z19 65)⟩,⟨(R Z1091 u87 87),Z5016,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,Z6022,Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R Z7016 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z4108,Z7649,Z194⟩,⟨Z1215,(R (R Z5312 u62 62) u126 126),Z1215,Z1215⟩,⟨Z2038,Z6460,Z2038,Z2038⟩,⟨(R Z2781 u126 126),Z7219,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z455,(R (R Z4581 u62 62) u126 126),Z7764,Z455⟩,⟨Z1395,(R Z5543 u87 87),Z1395,Z1395⟩,⟨Z2196,Z6796,Z2196,Z2196⟩,⟨(R u26 Z2956 26),(R (R Z7329 u16 16) u80 80),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4815 u87 87) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1605,Z5756,Z1605,Z1605⟩,⟨(R u109 Z2324 109),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3388,Z7413,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7568,(R u1 Z36 1)⟩,⟨Z1108,(R (R Z5049 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1882,Z6122,Z1882,Z1882⟩,⟨(R u113 Z2613 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4248 u62 62) u126 126),Z7679,(R Z273 u14 14)⟩,⟨Z1254,(R (R Z5368 u84 84) u93 93),Z1254,Z1254⟩,⟨Z2058,Z6554,Z2058,Z2058⟩,⟨Z2834,Z7248,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z542 107),Z4632,Z7815,(R u107 Z542 107)⟩,⟨Z1421,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1421,Z1421⟩,⟨(R u107 Z2226 107),Z6824,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7347 u16 16) u80 80),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4866 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5782,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6949 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3488,Z7430,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,Z7590,(R u1 Z91 1)⟩,⟨Z1136,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1136,Z1136⟩,⟨Z1949,(R (R Z6278 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u124 Z2665 124),Z7131,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z348,(R (R Z4380 u87 87) u93 93),Z7708,Z348⟩,⟨(R u26 Z1314 26),(R Z5398 u84 84),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2080,Z6690,Z2080,Z2080⟩,⟨Z2859,Z7288,Z2859,Z2859⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4714 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1489,(R (R Z5685 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u43 Z2246 43),Z6874,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3211,(R (R Z7367 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z4896 u62 62) u126 126),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5812 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6972 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3545,Z7451,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z161,Z4016,Z7628,Z161⟩,⟨Z1160,(R (R Z5275 u62 62) u126 126),Z1160,Z1160⟩,⟨(R Z1994 u70 70),Z6336,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2726 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4496,Z7743,(R Z377 u16 16)⟩,⟨Z1360,Z5490,Z1360,Z1360⟩,⟨Z2099,(R (R Z6768 u16 16) u80 80),Z2099,Z2099⟩,⟨Z2879,(R (R Z7310 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4773 u93 93),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1579,(R Z5721 u93 93),Z1579,Z1579⟩,⟨(R u45 Z2301 45),(R Z6909 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R (R Z7388 u16 16) u80 80),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨Z1003,(R Z4942 u84 84),Z1003,Z1003⟩,⟨Z1781,(R (R Z5858 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R Z6992 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,Z7490,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,Z7528,(R u65 Z23 65)⟩,⟨Z1096,Z5022,Z1096,Z1096⟩,⟨Z1866,(R Z6052 u70 70),Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R Z7022 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4120,Z7655,(R u65 Z231 65)⟩,⟨Z1219,(R (R Z5330 u84 84) u87 87),Z1219,Z1219⟩,⟨Z2046,Z6476,Z2046,Z2046⟩,⟨(R Z2786 u126 126),Z7228,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z486 78),Z4586,Z7776,(R u78 Z486 78)⟩,⟨Z1407,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1407,Z1407⟩,⟨Z2203,Z6803,Z2203,Z2203⟩,⟨Z2999,(R (R Z7334 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z767,(R (R (R Z4824 u62 62) u87 87) u126 126),Z767,Z767⟩,⟨(R (R Z1620 u87 87) u93 93),Z5763,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2328 109),(R Z6934 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3399,Z7417,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,Z7573,(R u1 Z41 1)⟩,⟨Z1112,(R Z5196 u84 84),Z1112,Z1112⟩,⟨Z1887,Z6204,Z1887,Z1887⟩,⟨Z2626,Z7072,Z2626,Z2626⟩⟩,⟨⟨Z309,(R (R Z4260 u84 84) u87 87),Z7685,Z309⟩,⟨(R u26 Z1261 26),(R Z5375 u84 84),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2062,Z6612,Z2062,Z2062⟩,⟨(R Z2838 u87 87),Z7253,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4648,Z7837,(R u107 Z551 107)⟩,⟨Z1430,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1430,Z1430⟩,⟨(R u107 Z2232 107),Z6842,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7354 u16 16) u80 80),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R Z4874 u62 62) u126 126),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1652,Z5789,Z1652,Z1652⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6957 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3496,Z7435,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,Z7595,(R u65 Z117 65)⟩,⟨(R Z1145 u70 70),(R (R Z5256 u62 62) u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1962,Z6302,Z1962,Z1962⟩,⟨(R Z2677 u84 84),Z7146,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4388 u87 87),Z7721,(R Z352 u87 87)⟩,⟨(R u26 Z1318 26),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2085,(R Z6723 u70 70),Z2085,Z2085⟩,⟨Z2867,(R (R Z7296 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z605,(R (R Z4732 u62 62) u126 126),Z605,Z605⟩,⟨Z1521,(R (R Z5703 u62 62) u126 126),Z1521,Z1521⟩,⟨(R u107 Z2269 107),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3236 u64 64),(R (R Z7372 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z991,(R (R Z4903 u62 62) u126 126),Z991,Z991⟩,⟨Z1754,(R (R Z5826 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z6976 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3563,Z7459,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4042 u62 62) u126 126),Z7636,Z174⟩,⟨Z1164,Z5280,Z1164,Z1164⟩,⟨Z2017,Z6344,Z2017,Z2017⟩,⟨(R Z2756 u62 62),Z7191,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z386,Z4512,Z7748,Z386⟩,⟨Z1381,(R (R Z5504 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6772 u16 16) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z2883 128),(R (R Z7315 u16 16) u80 80),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u78 Z703 78),Z4783,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1583,(R Z5734 u93 93),Z1583,Z1583⟩,⟨(R u45 Z2311 45),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3322,(R (R Z7393 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z1007,(R (R Z4964 u62 62) u126 126),Z1007,Z1007⟩,⟨(R u107 Z1815 107),(R (R Z5871 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),(R Z6996 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,Z7501,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,Z7547,(R u65 Z27 65)⟩,⟨Z1100,Z5029,Z1100,Z1100⟩,⟨Z1873,(R Z6066 u70 70),Z1873,Z1873⟩,⟨(R u49 Z2576 49),(R Z7032 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4208,Z7664,(R u65 Z239 65)⟩,⟨Z1241,(R (R Z5339 u84 84) u87 87),Z1241,Z1241⟩,⟨Z2050,Z6502,Z2050,Z2050⟩,⟨Z2797,Z7234,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z498 78),Z4596,Z7797,(R u78 Z498 78)⟩,⟨Z1411,(R Z5554 u87 87),Z1411,Z1411⟩,⟨(R u43 Z2212 43),Z6810,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7338 u16 16) u80 80),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z775 u80 80),Z4848,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5769,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 Z2334 45),(R Z6938 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3434,Z7421,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,Z7579,(R u1 Z45 1)⟩,⟨Z1122,(R Z5204 u84 84),Z1122,Z1122⟩,⟨(R u109 Z1918 109),(R (R Z6246 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2649 u60 60),Z7101,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z328,(R Z4294 u84 84),Z7691,Z328⟩,⟨(R Z1304 u90 90),(R Z5381 u84 84),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2066,Z6624,Z2066,Z2066⟩,⟨Z2843,Z7263,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z558 107),Z4680,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u124 Z1458 124),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2237 107),Z6850,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7358 u16 16) u80 80),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4881 u62 62) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u128 Z1660 128),(R (R Z5794 u62 62) u126 126),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R Z2456 u64 64),(R Z6962 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3505,Z7441,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,Z7601,(R u65 Z127 65)⟩,⟨Z1150,(R Z5262 u93 93),Z1150,Z1150⟩,⟨Z1980,Z6310,Z1980,Z1980⟩,⟨(R u113 Z2708 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z357,(R Z4402 u87 87),Z7727,Z357⟩,⟨(R u26 Z1322 26),(R (R (R Z5417 u62 62) u84 84) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2091,Z6739,Z2091,Z2091⟩,⟨(R u128 Z2871 128),(R (R Z7300 u16 16) u80 80),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z613 u80 80),Z4742,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z5710 u93 93),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u107 Z2273 107),(R Z6892 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 Z3246 128),(R (R Z7377 u16 16) u80 80),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z995,Z4928,Z995,Z995⟩,⟨Z1770,(R (R Z5837 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R Z6982 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3574,Z7471,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z182,Z4064,Z7640,Z182⟩,⟨Z1204,(R (R Z5290 u62 62) u126 126),Z1204,Z1204⟩,⟨Z2022,Z6384,Z2022,Z2022⟩,⟨(R Z2760 u62 62),Z7196,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (R Z4548 u62 62) u93 93) u126 126),Z7754,(R (R Z401 u70 70) u80 80)⟩,⟨Z1387,(R Z5523 u87 87),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6777 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2889,(R (R Z7321 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4790 u84 84),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1587,(R Z5743 u93 93),Z1587,Z1587⟩,⟨(R u109 Z2315 109),(R (R (R Z6921 u16 16) u70 70) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,Z7403,Z3352,Z3352⟩⟩,⟨⟨Z1042,Z4997,Z1042,Z1042⟩,⟨(R u107 Z1828 107),Z5970,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R Z7003 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,Z7507,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3652,Z7517,(R u1 Z4 1)⟩,⟨Z1065,Z5013,Z1065,Z1065⟩,⟨Z1850,Z5992,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z7012 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4092,Z7646,(R Z191 u84 84)⟩,⟨Z1209,(R (R Z5305 u62 62) u126 126),Z1209,Z1209⟩,⟨Z2032,Z6454,Z2032,Z2032⟩,⟨Z2773,Z7207,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z440 65),Z4568,Z7760,(R u65 Z440 65)⟩,⟨Z1392,(R (R Z5537 u87 87) u93 93),Z1392,Z1392⟩,⟨Z2177,Z6788,Z2177,Z2177⟩,⟨(R u113 Z2937 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4805,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1592,(R (R (R Z5752 u62 62) u93 93) u126 126),Z1592,Z1592⟩,⟨(R u109 Z2321 109),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,Z7408,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,Z7559,(R u65 Z32 65)⟩,⟨Z1105,(R (R Z5040 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1878,(R Z6082 u70 70),Z1878,Z1878⟩,⟨(R u113 Z2604 113),(R (R Z7058 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z270,Z4236,Z7675,Z270⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z5362 u84 84),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2055,Z6528,Z2055,Z2055⟩,⟨Z2821,Z7242,Z2821,Z2821⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4616 u62 62) u126 126),Z7809,(R u43 Z519 43)⟩,⟨(R u26 Z1416 26),(R (R (R Z5564 u62 62) u87 87) u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2223 43),Z6820,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),(R (R Z7344 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4861,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1636,(R (R Z5777 u62 62) u126 126),Z1636,Z1636⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6943 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3464,Z7427,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,Z7586,(R u65 Z70 65)⟩,⟨Z1130,(R (R Z5224 u87 87) u93 93),Z1130,Z1130⟩,⟨(R u109 Z1936 109),(R (R Z6266 u16 16) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2654 u60 60),Z7115,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z341,(R Z4374 u87 87),Z7700,Z341⟩,⟨(R u26 Z1311 26),(R Z5392 u84 84),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2077,Z6678,Z2077,Z2077⟩,⟨Z2852,Z7283,Z2852,Z2852⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4702 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1477,(R (R Z5670 u62 62) u126 126),Z1477,Z1477⟩,⟨Z2242,Z6859,Z2242,Z2242⟩,⟨(R u109 Z3143 109),(R (R Z7364 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z960,Z4888,Z960,Z960⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5805 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 Z2478 128),(R Z6967 u70 70),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3521,Z7448,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,(R Z3996 u87 87),Z7613,Z158⟩,⟨Z1157,Z5270,Z1157,Z1157⟩,⟨(R Z1991 u70 70),Z6330,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2719 113),(R (R Z7179 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,(R Z4420 u87 87),Z7739,Z366⟩,⟨(R u26 Z1327 26),Z5473,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2096,(R (R Z6765 u16 16) u80 80),Z2096,Z2096⟩,⟨Z2876,(R (R Z7307 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z618,(R Z4768 u84 84),Z618,Z618⟩,⟨Z1576,(R Z5716 u93 93),Z1576,Z1576⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6905 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z7384 u16 16) u80 80),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z1000,(R (R Z4938 u84 84) u87 87),Z1000,Z1000⟩,⟨Z1778,(R (R Z5852 u62 62) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R Z6988 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3591,Z7480,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7525,(R u65 Z20 65)⟩,⟨(R Z1093 u93 93),Z5017,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1862,(R (R (R Z6038 u16 16) u70 70) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R Z7017 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4114 u62 62) u126 126),Z7650,(R u1 Z195 1)⟩,⟨Z1216,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1216,Z1216⟩,⟨Z2041,Z6462,Z2041,Z2041⟩,⟨(R Z2782 u126 126),Z7223,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z459,(R (R Z4582 u62 62) u126 126),Z7766,Z459⟩,⟨Z1397,(R Z5544 u87 87),Z1397,Z1397⟩,⟨Z2197,Z6798,Z2197,Z2197⟩,⟨(R u124 Z2975 124),(R (R Z7330 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z750,(R Z4816 u87 87),Z750,Z750⟩,⟨Z1608,Z5757,Z1608,Z1608⟩,⟨(R u109 Z2325 109),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3392,Z7414,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,Z7569,(R u1 Z38 1)⟩,⟨Z1109,(R (R Z5052 u62 62) u126 126),Z1109,Z1109⟩,⟨Z1884,Z6140,Z1884,Z1884⟩,⟨(R u113 Z2614 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z4250,Z7680,Z300⟩,⟨(R u26 Z1255 26),(R (R (R (R Z5371 u62 62) u84 84) u93 93) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2059,Z6556,Z2059,Z2059⟩,⟨(R Z2835 u87 87),Z7249,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z545 107),Z4636,Z7833,(R u107 Z545 107)⟩,⟨(R u26 Z1424 26),(R Z5573 u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2228 107),Z6826,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7348 u16 16) u80 80),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z883,Z4868,Z883,Z883⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5784 u62 62) u126 126),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6952 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3489,Z7431,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,Z7591,(R u1 Z100 1)⟩,⟨Z1139,(R Z5234 u87 87),Z1139,Z1139⟩,⟨Z1955,(R (R Z6282 u16 16) u80 80),Z1955,Z1955⟩,⟨Z2666,Z7133,Z2666,Z2666⟩⟩,⟨⟨(R Z349 u87 87),(R Z4382 u87 87),Z7713,(R Z349 u87 87)⟩,⟨(R u26 Z1315 26),(R (R (R Z5401 u62 62) u84 84) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2081,(R (R (R Z6715 u16 16) u70 70) u80 80),Z2081,Z2081⟩,⟨(R Z2864 u64 64),(R (R Z7293 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z593,(R (R Z4716 u62 62) u126 126),Z593,Z593⟩,⟨Z1490,(R (R Z5691 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u43 Z2247 43),Z6875,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3232 u64 64),(R (R Z7368 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4897,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5816 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6973 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3546,Z7453,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z164,Z4020,Z7630,Z164⟩,⟨Z1161,Z5276,Z1161,Z1161⟩,⟨(R Z1995 u70 70),Z6338,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2731,(R (R Z7184 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4506 u62 62) u126 126),Z7744,(R Z378 u16 16)⟩,⟨Z1361,(R (R Z5492 u62 62) u126 126),Z1361,Z1361⟩,⟨Z2100,(R (R Z6769 u16 16) u80 80),Z2100,Z2100⟩,⟨(R u128 Z2880 128),(R (R Z7312 u16 16) u80 80),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4774,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1580,(R (R (R Z5723 u62 62) u93 93) u126 126),Z1580,Z1580⟩,⟨(R u45 Z2305 45),(R Z6910 u70 70),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7389 u16 16) u80 80),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z1004,(R Z4944 u84 84),Z1004,Z1004⟩,⟨Z1782,(R (R Z5862 u62 62) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2521 113),(R Z6993 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,Z7491,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7529,(R u65 Z24 65)⟩,⟨Z1097,Z5024,Z1097,Z1097⟩,⟨Z1867,(R Z6054 u70 70),Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R Z7025 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4196,Z7656,(R u65 Z232 65)⟩,⟨Z1220,(R (R Z5335 u84 84) u87 87),Z1220,Z1220⟩,⟨Z2047,Z6478,Z2047,Z2047⟩,⟨Z2787,Z7230,Z2787,Z2787⟩⟩,⟨⟨Z489,Z4588,Z7777,Z489⟩,⟨Z1408,(R Z5550 u87 87),Z1408,Z1408⟩,⟨Z2204,Z6806,Z2204,Z2204⟩,⟨(R u43 Z3015 43),(R (R Z7335 u16 16) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4825 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1621 u93 93),Z5764,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2329,(R Z6935 u70 70),Z2329,Z2329⟩,⟨Z3401,Z7418,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,Z7574,(R u1 Z42 1)⟩,⟨Z1113,(R Z5198 u84 84),Z1113,Z1113⟩,⟨Z1888,(R (R Z6234 u16 16) u80 80),Z1888,Z1888⟩,⟨Z2628,Z7085,Z2628,Z2628⟩⟩,⟨⟨Z310,(R Z4268 u84 84),Z7688,Z310⟩,⟨Z1270,(R Z5377 u84 84),Z1270,Z1270⟩,⟨Z2063,Z6618,Z2063,Z2063⟩,⟨(R Z2839 u87 87),Z7254,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4666 u62 62) u126 126),Z7843,(R u107 Z554 107)⟩,⟨Z1445,(R Z5580 u87 87),Z1445,Z1445⟩,⟨(R u107 Z2233 107),Z6843,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7355 u16 16) u80 80),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z4876,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1653,Z5790,Z1653,Z1653⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6959 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3498,Z7438,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,Z7598,(R u65 Z118 65)⟩,⟨(R Z1146 u70 70),Z5257,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1970,Z6304,Z1970,Z1970⟩,⟨(R u49 Z2682 49),Z7149,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,(R Z4392 u87 87),Z7723,Z353⟩,⟨(R u26 Z1319 26),(R Z5408 u84 84),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2086,(R Z6725 u70 70),Z2086,Z2086⟩,⟨(R u128 Z2868 128),(R (R Z7297 u16 16) u80 80),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z606,(R Z4737 u87 87),Z606,Z606⟩,⟨(R u26 Z1524 26),(R (R Z5707 u62 62) u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2270 107),(R Z6888 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3237,(R (R Z7373 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨Z992,(R Z4921 u84 84),Z992,Z992⟩,⟨Z1755,Z5828,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R Z6977 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,Z7462,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4044 u62 62) u126 126),Z7637,Z176⟩,⟨Z1167,Z5281,Z1167,Z1167⟩,⟨Z2018,Z6356,Z2018,Z2018⟩,⟨Z2757,Z7192,Z2757,Z2757⟩⟩,⟨⟨Z389,(R Z4514 u93 93),Z7749,Z389⟩,⟨Z1382,Z5505,Z1382,Z1382⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6773 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u128 Z2884 128),(R (R Z7316 u16 16) u80 80),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4785 u84 84) u87 87),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1584,(R (R (R Z5736 u62 62) u93 93) u126 126),Z1584,Z1584⟩,⟨(R u45 Z2312 45),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3325,Z7398,Z3325,Z3325⟩⟩,⟨⟨Z1008,(R Z4969 u87 87),Z1008,Z1008⟩,⟨(R u107 Z1818 107),(R Z5954 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R Z6997 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,Z7502,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,Z7549,(R u65 Z28 65)⟩,⟨Z1101,Z5031,Z1101,Z1101⟩,⟨Z1874,(R Z6068 u70 70),Z1874,Z1874⟩,⟨(R u49 Z2579 49),Z7043,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z244 u70 70),Z4214,Z7665,(R Z244 u70 70)⟩,⟨Z1243,(R (R Z5352 u84 84) u93 93),Z1243,Z1243⟩,⟨Z2051,Z6504,Z2051,Z2051⟩,⟨Z2807,Z7235,Z2807,Z2807⟩⟩,⟨⟨Z500,Z4600,Z7798,Z500⟩,⟨Z1412,(R Z5555 u87 87),Z1412,Z1412⟩,⟨(R u43 Z2213 43),Z6812,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7339 u16 16) u80 80),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z776,(R Z4850 u93 93),Z776,Z776⟩,⟨Z1625,Z5770,Z1625,Z1625⟩,⟨(R u109 Z2356 109),(R Z6939 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3439,Z7423,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,Z7582,(R u65 Z63 65)⟩,⟨Z1123,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1123,Z1123⟩,⟨(R u109 Z1924 109),(R (R Z6254 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2650 u60 60),Z7104,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z330,(R (R (R Z4306 u62 62) u84 84) u126 126),Z7692,Z330⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5382 u84 84),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2067,Z6630,Z2067,Z2067⟩,⟨Z2844,Z7265,Z2844,Z2844⟩⟩,⟨⟨Z559,(R (R Z4686 u62 62) u126 126),Z559,Z559⟩,⟨(R (R Z1460 u84 84) u90 90),(R Z5653 u93 93),(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,⟨(R u107 Z2238 107),Z6851,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7359 u16 16) u80 80),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z936,Z4882,Z936,Z936⟩,⟨(R u128 Z1664 128),Z5795,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R Z2457 u16 16),(R Z6963 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3506,Z7442,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,Z7607,(R u65 Z128 65)⟩,⟨Z1151,(R Z5264 u93 93),Z1151,Z1151⟩,⟨Z1981,Z6312,Z1981,Z1981⟩,⟨(R u113 Z2712 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z359,(R Z4404 u87 87),Z7728,Z359⟩,⟨(R u26 Z1323 26),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2092,Z6740,Z2092,Z2092⟩,⟨Z2872,(R (R Z7301 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R Z614 u80 80),Z4743,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1572,(R Z5711 u93 93),Z1572,Z1572⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6893 u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3252,(R (R Z7378 u16 16) u80 80),Z3252,Z3252⟩⟩,⟨⟨Z996,Z4929,Z996,Z996⟩,⟨Z1771,(R (R Z5841 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2512 113),(R Z6983 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3575,Z7472,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z185,(R Z4068 u87 87),Z7641,Z185⟩,⟨Z1205,Z5293,Z1205,Z1205⟩,⟨Z2025,Z6404,Z2025,Z2025⟩,⟨Z2763,Z7198,Z2763,Z2763⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4550 u93 93),Z7755,(R (R Z403 u70 70) u80 80)⟩,⟨Z1388,(R Z5525 u87 87),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6779,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4791 u84 84),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1588,(R (R (R Z5745 u62 62) u93 93) u126 126),Z1588,Z1588⟩,⟨(R u109 Z2316 109),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,Z7404,Z3357,Z3357⟩⟩,⟨⟨Z1044,(R (R Z5000 u62 62) u126 126),Z1044,Z1044⟩,⟨(R u107 Z1830 107),Z5972,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R Z7004 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,Z7509,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3653,Z7519,(R u1 Z8 1)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5014,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1853,Z6010,Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z7013 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4100,Z7647,(R Z192 u84 84)⟩,⟨Z1210,(R (R Z5308 u62 62) u126 126),Z1210,Z1210⟩,⟨Z2034,Z6456,Z2034,Z2034⟩,⟨Z2776,Z7216,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z446 65),Z4572,Z7761,(R u65 Z446 65)⟩,⟨Z1393,(R (R (R (R Z5540 u62 62) u87 87) u93 93) u126 126),Z1393,Z1393⟩,⟨Z2178,Z6790,Z2178,Z2178⟩,⟨Z2942,(R (R Z7327 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4811 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1594,Z5753,Z1594,Z1594⟩,⟨(R u109 Z2322 109),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3378,Z7411,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,Z7564,(R u65 Z34 65)⟩,⟨Z1106,(R (R Z5045 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1879,(R Z6086 u70 70),Z1879,Z1879⟩,⟨(R u113 Z2605 113),(R (R Z7059 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4240,Z7676,(R Z271 u14 14)⟩,⟨(R Z1251 u87 87),(R (R Z5363 u84 84) u93 93),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2056,Z6540,Z2056,Z2056⟩,⟨Z2827,Z7244,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z522 43),Z4620,Z7810,(R u43 Z522 43)⟩,⟨Z1418,(R Z5567 u87 87),Z1418,Z1418⟩,⟨(R u43 Z2224 43),Z6821,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3044 107),(R (R Z7345 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4863,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1646 u16 16),Z5779,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6944 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3465,Z7428,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,Z7588,(R u65 Z71 65)⟩,⟨Z1132,(R Z5225 u87 87),Z1132,Z1132⟩,⟨Z1939,(R (R Z6270 u16 16) u80 80),Z1939,Z1939⟩,⟨Z2660,Z7118,Z2660,Z2660⟩⟩,⟨⟨Z344,(R Z4376 u87 87),Z7701,Z344⟩,⟨(R u26 Z1312 26),(R Z5393 u84 84),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2078,Z6682,Z2078,Z2078⟩,⟨Z2853,Z7284,Z2853,Z2853⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4704 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1487,Z5671,Z1487,Z1487⟩,⟨(R u43 Z2243 43),Z6860,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3145 109),(R (R Z7365 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z982,(R (R Z4892 u62 62) u126 126),Z982,Z982⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5807,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2483 u80 80),(R Z6969 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3525,Z7449,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z159,Z4004,Z7618,Z159⟩,⟨Z1158,Z5272,Z1158,Z1158⟩,⟨(R Z1992 u70 70),Z6332,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2720 113),(R (R Z7181 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z369,(R Z4470 u93 93),Z7741,Z369⟩,⟨(R u26 Z1328 26),(R (R Z5479 u62 62) u126 126),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2097,(R (R Z6766 u16 16) u80 80),Z2097,Z2097⟩,⟨(R u128 Z2877 128),(R (R Z7308 u16 16) u80 80),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4770 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1577,(R Z5718 u93 93),Z1577,Z1577⟩,⟨(R u45 Z2299 45),(R Z6906 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3299 128),(R (R Z7385 u16 16) u80 80),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z1001,(R Z4940 u84 84),Z1001,Z1001⟩,⟨Z1779,(R (R Z5855 u62 62) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R Z6989 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,Z7484,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,Z7526,(R u65 Z21 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5019 u62 62) u126 126),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1863,(R Z6042 u70 70),Z1863,Z1863⟩,⟨(R u113 Z2555 113),(R Z7019 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4116 u62 62) u126 126),Z7653,(R u1 Z200 1)⟩,⟨Z1217,(R (R Z5328 u84 84) u87 87),Z1217,Z1217⟩,⟨Z2043,Z6464,Z2043,Z2043⟩,⟨(R Z2784 u126 126),Z7225,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z463,(R (R Z4583 u62 62) u126 126),Z7772,Z463⟩,⟨Z1398,(R Z5546 u87 87),Z1398,Z1398⟩,⟨Z2201,Z6801,Z2201,Z2201⟩,⟨(R u124 Z2986 124),(R (R Z7332 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z761,(R Z4821 u87 87),Z761,Z761⟩,⟨Z1617,(R (R Z5759 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u109 Z2326 109),(R Z6932 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3394,Z7415,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,Z7570,(R u1 Z39 1)⟩,⟨Z1110,(R (R Z5056 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1885,Z6174,Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z304,Z4252,Z7682,Z304⟩,⟨(R u26 Z1257 26),(R (R Z5372 u84 84) u93 93),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2060,Z6562,Z2060,Z2060⟩,⟨(R Z2836 u87 87),Z7250,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4642 u62 62) u126 126),Z7834,(R u107 Z547 107)⟩,⟨(R u26 Z1425 26),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2229 107),Z6827,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R (R Z7351 u16 16) u80 80),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u26 Z894 26),Z4871,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5785,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6954 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3491,Z7432,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,Z7592,(R u65 Z115 65)⟩,⟨(R Z1142 u70 70),(R Z5247 u93 93),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1956,Z6296,Z1956,Z1956⟩,⟨(R u124 Z2668 124),Z7134,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4384 u87 87),Z7718,(R Z350 u87 87)⟩,⟨(R u26 Z1316 26),(R Z5403 u84 84),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2082,(R Z6721 u70 70),Z2082,Z2082⟩,⟨(R Z2865 u64 64),(R (R Z7294 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z594,Z4720,Z594,Z594⟩,⟨Z1519,(R (R Z5696 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u43 Z2249 43),Z6876,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3234 u64 64),(R (R Z7370 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4899 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1731,Z5818,Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R Z6974 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3547,Z7455,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z165,Z4032,Z7633,Z165⟩,⟨Z1162,Z5277,Z1162,Z1162⟩,⟨Z1996,Z6340,Z1996,Z1996⟩,⟨Z2734,(R (R Z7186 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4508 u62 62) u126 126),Z7745,(R Z379 u16 16)⟩,⟨Z1362,(R (R Z5497 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2101,(R (R Z6770 u16 16) u80 80),Z2101,Z2101⟩,⟨(R u128 Z2881 128),(R (R Z7313 u16 16) u80 80),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4779,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1581,(R (R (R Z5730 u62 62) u93 93) u126 126),Z1581,Z1581⟩,⟨(R u45 Z2309 45),(R Z6913 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R Z3314 u126 126) 128),(R (R Z7390 u16 16) u80 80),(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩,⟨⟨Z1005,(R Z4945 u84 84),Z1005,Z1005⟩,⟨(R u43 Z1789 43),(R (R Z5864 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),(R Z6994 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3616,Z7496,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,Z7541,(R u65 Z25 65)⟩,⟨Z1098,Z5025,Z1098,Z1098⟩,⟨Z1869,(R Z6056 u70 70),Z1869,Z1869⟩,⟨Z2574,(R Z7028 u70 70),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),(R Z4200 u87 87),Z7662,(R u65 Z233 65)⟩,⟨Z1221,(R (R Z5336 u84 84) u87 87),Z1221,Z1221⟩,⟨Z2048,Z6494,Z2048,Z2048⟩,⟨Z2795,Z7232,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z492 78),Z4590,Z7782,(R u78 Z492 78)⟩,⟨Z1409,(R Z5551 u87 87),Z1409,Z1409⟩,⟨Z2205,Z6808,Z2205,Z2205⟩,⟨(R u43 Z3018 43),(R (R Z7336 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4838 u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5766 u62 62) u126 126),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u45 Z2330 45),(R Z6936 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3432,Z7419,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,Z7576,(R u1 Z43 1)⟩,⟨Z1114,(R Z5199 u84 84),Z1114,Z1114⟩,⟨Z1889,(R (R Z6238 u16 16) u80 80),Z1889,Z1889⟩,⟨Z2641,Z7092,Z2641,Z2641⟩⟩,⟨⟨Z320,(R Z4284 u84 84),Z7689,Z320⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5378 u84 84),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2064,Z6620,Z2064,Z2064⟩,⟨Z2840,Z7255,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4668 u62 62) u126 126),Z7846,(R u107 Z556 107)⟩,⟨(R u124 Z1446 124),(R (R (R Z5582 u62 62) u87 87) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2234 107),Z6844,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3094 124),(R (R Z7356 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4878,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u128 Z1655 128),Z5791,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6960 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3500,Z7439,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,Z7599,(R u65 Z125 65)⟩,⟨(R Z1147 u70 70),(R Z5258 u93 93),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1972,Z6306,Z1972,Z1972⟩,⟨(R u49 Z2688 49),Z7152,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z354,(R Z4394 u87 87),Z7724,Z354⟩,⟨(R u26 Z1320 26),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2088,(R (R Z6732 u16 16) u80 80),Z2088,Z2088⟩,⟨Z2869,(R (R Z7298 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z607,(R Z4740 u93 93),Z607,Z607⟩,⟨(R u26 Z1530 26),(R Z5708 u93 93),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6889 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u128 Z3239 128),(R (R Z7374 u16 16) u80 80),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z993,(R Z4926 u93 93),Z993,Z993⟩,⟨Z1756,(R (R Z5830 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R Z6978 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3569,Z7463,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z178,Z4056,Z7638,Z178⟩,⟨Z1173,(R (R Z5283 u62 62) u126 126),Z1173,Z1173⟩,⟨Z2020,Z6364,Z2020,Z2020⟩,⟨(R Z2758 u62 62),Z7193,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z398,(R Z4540 u93 93),Z7750,Z398⟩,⟨Z1383,(R (R Z5508 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6774 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,(R (R Z7317 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z4788 u84 84) u93 93),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1585,(R (R (R Z5741 u62 62) u93 93) u126 126),Z1585,Z1585⟩,⟨(R u109 Z2313 109),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,Z7399,Z3328,Z3328⟩⟩,⟨⟨Z1009,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1009,Z1009⟩,⟨(R u107 Z1819 107),Z5962,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),(R Z6999 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,Z7504,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,Z7552,(R u65 Z29 65)⟩,⟨Z1102,Z5032,Z1102,Z1102⟩,⟨Z1875,(R Z6072 u70 70),Z1875,Z1875⟩,⟨(R u49 Z2588 49),(R (R Z7054 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z263,Z4216,Z7667,Z263⟩,⟨Z1247,(R Z5353 u84 84),Z1247,Z1247⟩,⟨Z2052,Z6514,Z2052,Z2052⟩,⟨Z2809,Z7236,Z2809,Z2809⟩⟩,⟨⟨(R u78 Z503 78),Z4604,Z7801,(R u78 Z503 78)⟩,⟨Z1413,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1413,Z1413⟩,⟨(R u43 Z2214 43),Z6815,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7340 u16 16) u80 80),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4857 u62 62) u93 93) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1626,(R (R Z5772 u62 62) u126 126),Z1626,Z1626⟩,⟨(R u109 Z2357 109),(R Z6940 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3460,Z7424,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,Z7583,(R u65 Z64 65)⟩,⟨Z1125,(R Z5207 u84 84),Z1125,Z1125⟩,⟨(R u109 Z1925 109),(R (R Z6256 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,Z7109,Z2651,Z2651⟩⟩,⟨⟨Z331,(R (R (R Z4308 u62 62) u84 84) u126 126),Z7693,Z331⟩,⟨(R u26 Z1308 26),(R Z5385 u84 84),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2068,Z6638,Z2068,Z2068⟩,⟨Z2846,Z7268,Z2846,Z2846⟩⟩,⟨⟨Z565,(R (R Z4688 u62 62) u126 126),Z565,Z565⟩,⟨Z1467,(R Z5654 u93 93),Z1467,Z1467⟩,⟨(R u107 Z2239 107),Z6856,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3098 124),(R (R Z7360 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z941,Z4884,Z941,Z941⟩,⟨(R u128 Z1666 128),Z5797,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6964 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3510,Z7444,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,Z7608,(R u65 Z130 65)⟩,⟨Z1152,(R (R (R Z5266 u62 62) u93 93) u126 126),Z1152,Z1152⟩,⟨Z1983,Z6314,Z1983,Z1983⟩,⟨(R u113 Z2713 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z360,(R Z4408 u87 87),Z7733,Z360⟩,⟨(R u26 Z1324 26),(R (R Z5452 u62 62) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2093,Z6742,Z2093,Z2093⟩,⟨Z2873,(R (R Z7302 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z615,Z4746,Z615,Z615⟩,⟨Z1573,(R Z5712 u93 93),Z1573,Z1573⟩,⟨(R u107 Z2275 107),(R Z6895 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3263,(R (R Z7380 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z997,Z4931,Z997,Z997⟩,⟨Z1772,Z5843,Z1772,Z1772⟩,⟨(R u113 Z2513 113),(R Z6984 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3578,Z7474,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4076,Z7643,(R Z188 u84 84)⟩,⟨Z1206,Z5294,Z1206,Z1206⟩,⟨Z2026,Z6416,Z2026,Z2026⟩,⟨Z2764,Z7199,Z2764,Z2764⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4556,Z7756,(R (R Z405 u70 70) u80 80)⟩,⟨Z1389,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1389,Z1389⟩,⟨Z2155,Z6781,Z2155,Z2155⟩,⟨(R u113 Z2924 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4794 u84 84),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1589,(R Z5746 u93 93),Z1589,Z1589⟩,⟨(R u109 Z2317 109),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,Z7405,Z3359,Z3359⟩⟩,⟨⟨Z1045,(R Z5002 u93 93),Z1045,Z1045⟩,⟨Z1833,Z5976,Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R Z7005 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,Z7510,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,Z7522,(R u1 Z18 1)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5015,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z7014 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4104,Z7648,(R Z193 u84 84)⟩,⟨Z1211,Z5309,Z1211,Z1211⟩,⟨Z2035,Z6458,Z2035,Z2035⟩,⟨Z2779,Z7217,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z449 65),Z4576,Z7763,(R u65 Z449 65)⟩,⟨Z1394,(R (R Z5541 u87 87) u93 93),Z1394,Z1394⟩,⟨Z2195,Z6794,Z2195,Z2195⟩,⟨Z2946,(R (R Z7328 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z748 u16 16),(R Z4814 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1604,Z5754,Z1604,Z1604⟩,⟨(R u109 Z2323 109),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3380,Z7412,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z7567,Z35⟩,⟨Z1107,Z5047,Z1107,Z1107⟩,⟨Z1880,(R (R Z6108 u16 16) u80 80),Z1880,Z1880⟩,⟨(R u113 Z2612 113),(R (R Z7061 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4246 u62 62) u126 126),Z7678,(R Z272 u14 14)⟩,⟨(R (R Z1252 u84 84) u87 87),(R (R Z5364 u84 84) u93 93),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2057,Z6552,Z2057,Z2057⟩,⟨Z2830,Z7246,Z2830,Z2830⟩⟩,⟨⟨(R u43 Z531 43),Z4624,Z7813,(R u43 Z531 43)⟩,⟨Z1419,(R Z5568 u87 87),Z1419,Z1419⟩,⟨(R u43 Z2225 43),Z6823,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3045 107),(R (R Z7346 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4864,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1647 u64 64),(R (R Z5781 u62 62) u126 126),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6948 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3467,Z7429,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z7589,Z88⟩,⟨Z1134,(R Z5230 u87 87),Z1134,Z1134⟩,⟨Z1943,(R (R Z6274 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u124 Z2662 124),Z7125,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4378 u87 87) u93 93),Z7703,(R Z347 u87 87)⟩,⟨(R u26 Z1313 26),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2079,Z6684,Z2079,Z2079⟩,⟨Z2856,Z7287,Z2856,Z2856⟩⟩,⟨⟨(R Z590 u16 16),Z4708,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1488,(R (R Z5678 u62 62) u126 126),Z1488,Z1488⟩,⟨(R u43 Z2244 43),Z6869,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R Z7366 u16 16) u80 80),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4894,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5809 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),(R Z6971 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3540,Z7450,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z160,Z4012,Z7625,Z160⟩,⟨Z1159,Z5273,Z1159,Z1159⟩,⟨(R Z1993 u70 70),Z6334,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2725 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z372,Z4476,Z7742,Z372⟩,⟨(R u26 Z1330 26),(R (R Z5486 u62 62) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2098,(R (R Z6767 u16 16) u80 80),Z2098,Z2098⟩,⟨Z2878,(R (R Z7309 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4772,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1578,(R Z5720 u93 93),Z1578,Z1578⟩,⟨(R u45 Z2300 45),(R Z6907 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R (R Z7386 u16 16) u80 80),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨Z1002,(R (R Z4941 u84 84) u93 93),Z1002,Z1002⟩,⟨Z1780,Z5856,Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R Z6990 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3606,Z7486,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7527,(R u65 Z22 65)⟩,⟨Z1095,Z5020,Z1095,Z1095⟩,⟨Z1864,(R Z6044 u70 70),Z1864,Z1864⟩,⟨(R u113 Z2556 113),(R Z7020 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4118,Z7654,(R u1 Z206 1)⟩,⟨Z1218,(R (R (R Z5329 u84 84) u87 87) u93 93),Z1218,Z1218⟩,⟨Z2044,Z6474,Z2044,Z2044⟩,⟨(R Z2785 u126 126),Z7227,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4584 u62 62) u126 126),Z7774,(R u26 Z475 26)⟩,⟨Z1399,(R Z5547 u87 87),Z1399,Z1399⟩,⟨Z2202,Z6802,Z2202,Z2202⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7333 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z764,(R Z4822 u87 87),Z764,Z764⟩,⟨(R (R Z1619 u87 87) u93 93),Z5761,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2327 109),(R Z6933 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3395,Z7416,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,Z7572,(R u1 Z40 1)⟩,⟨Z1111,(R (R Z5194 u84 84) u87 87),Z1111,Z1111⟩,⟨Z1886,Z6202,Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,(R (R Z4258 u84 84) u87 87),Z7683,Z308⟩,⟨(R u26 Z1258 26),(R Z5373 u84 84),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2061,Z6564,Z2061,Z2061⟩,⟨(R Z2837 u87 87),Z7251,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4644 u62 62) u126 126),Z7835,(R u107 Z548 107)⟩,⟨(R u26 Z1427 26),(R Z5577 u87 87),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2230 107),Z6834,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7353 u16 16) u80 80),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z906,Z4872,Z906,Z906⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5788 u62 62) u126 126),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6956 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3495,Z7434,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,Z7593,(R u65 Z116 65)⟩,⟨(R Z1144 u70 70),Z5248,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1959,Z6300,Z1959,Z1959⟩,⟨(R u124 Z2671 124),Z7139,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4386 u87 87),Z7720,(R Z351 u87 87)⟩,⟨(R u26 Z1317 26),(R Z5404 u84 84),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2084,(R Z6722 u70 70),Z2084,Z2084⟩,⟨(R Z2866 u64 64),(R (R Z7295 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4730 u62 62) u126 126),Z599,Z599⟩,⟨(R u26 Z1520 26),(R (R Z5700 u62 62) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2251 43),Z6878,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3235 u64 64),(R (R Z7371 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z990,Z4900,Z990,Z990⟩,⟨Z1742,Z5819,Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R Z6975 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3551,Z7457,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z172,Z4036,Z7635,Z172⟩,⟨Z1163,Z5278,Z1163,Z1163⟩,⟨Z2002,Z6342,Z2002,Z2002⟩,⟨Z2750,Z7190,Z2750,Z2750⟩⟩,⟨⟨Z385,Z4510,Z7746,Z385⟩,⟨Z1371,(R (R Z5501 u62 62) u126 126),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6771 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,(R (R Z7314 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4782 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,(R Z5733 u93 93),Z1582,Z1582⟩,⟨(R u45 Z2310 45),(R Z6915 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3317,(R (R Z7392 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z1006,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1006,Z1006⟩,⟨Z1807,(R (R Z5868 u62 62) u126 126),Z1807,Z1807⟩,⟨(R u49 Z2524 49),(R Z6995 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3617,Z7499,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,Z7543,(R u65 Z26 65)⟩,⟨Z1099,(R (R Z5027 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1870,(R Z6064 u70 70),Z1870,Z1870⟩,⟨Z2575,(R Z7029 u70 70),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z237 65),Z4206,Z7663,(R u65 Z237 65)⟩,⟨Z1224,(R (R (R (R Z5338 u62 62) u84 84) u87 87) u126 126),Z1224,Z1224⟩,⟨Z2049,Z6496,Z2049,Z2049⟩,⟨Z2796,Z7233,Z2796,Z2796⟩⟩,⟨⟨(R u78 Z496 78),Z4592,Z7785,(R u78 Z496 78)⟩,⟨Z1410,(R Z5552 u87 87),Z1410,Z1410⟩,⟨Z2206,Z6809,Z2206,Z2206⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7337 u16 16) u80 80),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4847 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1623 u87 87),Z5767,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2331 45),(R Z6937 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,Z7420,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7578,(R u1 Z44 1)⟩,⟨Z1115,(R Z5203 u84 84),Z1115,Z1115⟩,⟨(R u45 Z1892 45),(R (R Z6242 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,Z7097,Z2647,Z2647⟩⟩,⟨⟨Z321,(R Z4286 u84 84),Z7690,Z321⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R (R Z5380 u62 62) u84 84) u126 126),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2065,Z6622,Z2065,Z2065⟩,⟨Z2841,Z7257,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z557 107),Z4676,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 Z1449 124),(R Z5583 u87 87),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2235 107),Z6849,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7357 u16 16) u80 80),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4879,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1656,Z5792,Z1656,Z1656⟩,⟨Z2435,(R Z6961 u70 70),Z2435,Z2435⟩,⟨Z3501,Z7440,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,Z7600,(R u65 Z126 65)⟩,⟨Z1149,(R Z5259 u93 93),Z1149,Z1149⟩,⟨Z1975,Z6308,Z1975,Z1975⟩,⟨(R u49 Z2694 49),Z7158,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z356,(R Z4396 u87 87),Z7725,Z356⟩,⟨(R u26 Z1321 26),(R (R (R Z5413 u62 62) u84 84) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2090,Z6738,Z2090,Z2090⟩,⟨Z2870,(R (R Z7299 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R Z612 u80 80),Z4741,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u78 Z1559 78),(R Z5709 u93 93),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2272 107),(R Z6890 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3241 128),(R (R Z7375 u16 16) u80 80),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z994,Z4927,Z994,Z994⟩,⟨Z1768,(R (R Z5833 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2510 113),(R Z6980 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3572,Z7465,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z180,(R Z4060 u84 84),Z7639,Z180⟩,⟨Z1201,Z5287,Z1201,Z1201⟩,⟨Z2021,Z6382,Z2021,Z2021⟩,⟨(R Z2759 u62 62),Z7195,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R (R Z4546 u62 62) u93 93) u126 126),Z7752,(R (R Z400 u70 70) u80 80)⟩,⟨Z1385,(R Z5522 u87 87),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6775 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2886 128),(R (R Z7320 u16 16) u80 80),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4789 u84 84),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1586,(R Z5742 u93 93),Z1586,Z1586⟩,⟨(R u109 Z2314 109),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,Z7401,Z3339,Z3339⟩⟩,⟨⟨Z1014,Z4992,Z1014,Z1014⟩,⟨(R u107 Z1827 107),(R (R Z5966 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),(R Z7002 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,Z7506,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,Z7554,(R u65 Z30 65)⟩,⟨Z1103,(R (R Z5034 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1876,(R Z6074 u70 70),Z1876,Z1876⟩,⟨(R u113 Z2602 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4220,Z7673,(R Z268 u14 14)⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5358 u84 84),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2053,Z6516,Z2053,Z2053⟩,⟨Z2816,Z7238,Z2816,Z2816⟩⟩,⟨⟨(R Z509 u90 90),Z4608,Z7803,(R Z509 u90 90)⟩,⟨(R u26 Z1414 26),(R Z5559 u87 87),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2221 43),Z6818,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3037 107),(R (R Z7341 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4859,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,Z5773,Z1627,Z1627⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6941 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3462,Z7425,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,Z7584,(R u65 Z65 65)⟩,⟨Z1126,(R (R Z5220 u62 62) u126 126),Z1126,Z1126⟩,⟨(R u109 Z1930 109),(R (R Z6262 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2652 u60 60),Z7110,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z333,(R (R Z4362 u62 62) u126 126),Z7695,Z333⟩,⟨(R u26 Z1309 26),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2069,Z6658,Z2069,Z2069⟩,⟨Z2847,Z7269,Z2847,Z2847⟩⟩,⟨⟨Z579,Z4692,Z579,Z579⟩,⟨Z1468,(R (R (R Z5661 u62 62) u93 93) u126 126),Z1468,Z1468⟩,⟨(R u107 Z2240 107),Z6857,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3102 124),(R (R Z7362 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z958,Z4885,Z958,Z958⟩,⟨(R u128 Z1669 128),Z5798,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6965 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3517,Z7445,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3885,Z7610,Z139⟩,⟨Z1154,(R Z5267 u93 93),Z1154,Z1154⟩,⟨Z1986,Z6320,Z1986,Z1986⟩,⟨(R u113 Z2714 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z363,(R (R (R Z4414 u62 62) u87 87) u126 126),Z7735,Z363⟩,⟨(R u26 Z1325 26),(R (R (R Z5462 u62 62) u93 93) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2094,Z6754,Z2094,Z2094⟩,⟨(R u128 Z2874 128),(R (R Z7303 u16 16) u80 80),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z616 u80 80),Z4747,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1574,(R Z5713 u93 93),Z1574,Z1574⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R Z7381 u16 16) u80 80),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z998,Z4932,Z998,Z998⟩,⟨Z1774,(R (R Z5845 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2514 113),(R Z6986 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3579,Z7476,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z189,Z4084,Z7644,Z189⟩,⟨Z1207,(R (R Z5296 u62 62) u126 126),Z1207,Z1207⟩,⟨Z2028,Z6420,Z2028,Z2028⟩,⟨Z2770,Z7200,Z2770,Z2770⟩⟩,⟨⟨Z429,Z4558,Z7757,Z429⟩,⟨Z1390,(R (R Z5532 u87 87) u93 93),Z1390,Z1390⟩,⟨Z2175,Z6783,Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4795 u84 84),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1590,(R (R (R Z5748 u62 62) u93 93) u126 126),Z1590,Z1590⟩,⟨(R u109 Z2319 109),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,Z7406,Z3372,Z3372⟩⟩,⟨⟨Z1063,(R Z5003 u93 93),Z1063,Z1063⟩,⟨Z1837,Z5982,Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z7010 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,Z7512,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28963 ok28963)
