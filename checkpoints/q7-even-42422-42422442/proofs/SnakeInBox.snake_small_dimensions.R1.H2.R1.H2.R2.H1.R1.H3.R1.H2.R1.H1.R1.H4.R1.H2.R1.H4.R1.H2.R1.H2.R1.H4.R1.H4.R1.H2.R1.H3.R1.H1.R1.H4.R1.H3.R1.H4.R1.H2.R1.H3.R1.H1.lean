import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s25587 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 10847144912192639614982) (lf 950352990869733412) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 9003056046445689634876) (lf 1646665) (lf 1646665)) (lf 9076870068535266164902)) (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819243179) (lf 1153029265873731592) (lf 12819243179) (lf 12819243179)) (lf 8707854109071898083468) (lf 1648379043718709350)) (node (node (lf 12013756563) (lf 1080958478770372632) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675520901268) (lf 846766900637040676) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 2023623) (lf 139104664461525)) (node (node (lf 10671579275) (lf 16912842876) (lf 10671579275) (lf 10671579275)) (node (lf 4228309023) (lf 1153018272770555942) (lf 4228309023) (lf 4228309023)) (lf 141302345375905) (lf 3547567))) (node (node (node (lf 1335431) (lf 3539279) (lf 1335431) (lf 1335431)) (node (lf 15637815463) (lf 140751649767472) (lf 15637815463) (lf 15637815463)) (node (lf 128107668906181) (lf 1153055658179723332) (lf 128107668906181) (lf 128107668906181)) (lf 1925227)) (node (node (lf 10403045515) (lf 864777994168983582) (lf 10403045515) (lf 10403045515)) (node (lf 16040583335) (lf 1071944681640542220) (lf 16040583335) (lf 16040583335)) (lf 114912858317001) (lf 62129856946281)) (node (node (lf 14295441557) (lf 112160387203096) (lf 14295441557) (lf 14295441557)) (node (lf 105015642841239) (lf 855780696961564720) (lf 105015642841239) (lf 105015642841239)) (lf 14564270233) (lf 16980599027)) (node (node (lf 990895282853200012) (lf 112163071557696) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1441187619047702584) (lf 1153029268155433002) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1876131) (lf 3293461))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 1044931881714614408) (lf 1152998479547695112) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 15772262603) (lf 68727060930667)) (node (node (lf 918828891447050372) (lf 1597612) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174817457) (lf 792721504877281294) (lf 16174817457) (lf 16174817457)) (lf 942163) (lf 141303419347177)) (node (node (lf 10671546503) (lf 7527136360068471586846) (lf 10671546503) (lf 10671546503)) (node (lf 12953526455) (lf 114361827065916) (lf 12953526455) (lf 12953526455)) (lf 1663131) (lf 9335178535360133824700)) (node (node (lf 10805829785) (lf 8265069198701746569292) (lf 10805829785) (lf 10805829785)) (node (lf 1597507) (lf 1071971072335527984) (lf 1597507) (lf 1597507)) (lf 7852630117) (lf 3326245))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 936838891573641224) (lf 130303739125901) (lf 130303739125901)) (lf 130305886871749) (lf 132507057823917)) (node (node (lf 927828394254614662) (lf 13825065027) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12685041813) (lf 936856484162600974) (lf 12685041813) (lf 12685041813)) (lf 9003002018649834406036) (lf 16577896691)) (node (node (lf 101715094446217) (lf 9298167906335885885470) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532353863706) (lf 1071986464424575084) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 1810645) (lf 17248952545)) (node (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 140751448506424) (lf 117111478853765) (lf 117111478853765)) (lf 9003074085041038983332) (lf 3227955)))) (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (node (lf 12282290311) (lf 950360687853895722) (lf 12282290311) (lf 12282290311)) (node (lf 12101532535098123534404) (lf 1153051259596275772) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 1621357445551800420)) (node (node (lf 13490135177) (lf 3416479) (lf 13490135177) (lf 13490135177)) (node (lf 11879637135) (lf 1098992667415445512) (lf 11879637135) (lf 11879637135)) (lf 12322920488879339945998) (lf 16175194347)) (node (node (lf 46730922074117) (lf 8264961083723387158552) (lf 46730922074117) (lf 46730922074117)) (node (lf 1499191) (lf 792724804620124198) (lf 1499191) (lf 1499191)) (lf 1777753) (lf 1135041812513980628)) (node (node (lf 12684845197) (lf 105565330604086) (lf 12684845197) (lf 12684845197)) (node (lf 12953575583) (lf 1153029267886997542) (lf 12953575583) (lf 12953575583)) (lf 1153045214430625952) (lf 3178765))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 12416589989) (lf 1062965523153518652) (lf 12416589989) (lf 12416589989)) (node (lf 8560262142083443769540) (lf 1071986467645800556) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449960491)) (node (node (lf 7453250302387237781643) (lf 10940039198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731369638) (lf 1153014972490792972) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 132505178595529) (lf 1657386792662171752)) (node (node (lf 14295408773) (lf 123155503644696) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 1062946279820984368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 761883) (lf 2072701)) (node (node (lf 10551960965571011592206) (lf 9298086860234290741312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744801) (lf 936846590839504944) (lf 141300197744801) (lf 141300197744801)) (lf 1892515) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 936830095480487944) (lf 1400875) (lf 1400875)) (lf 8634004080183119200394) (lf 68727060930637)) (node (node (lf 5301723143) (lf 12214362166) (lf 5301723143) (lf 5301723143)) (node (lf 16174817457) (lf 114359947870222) (lf 16174817457) (lf 16174817457)) (lf 1990867) (lf 141303419347121)) (node (node (lf 1253401) (lf 105563719991326) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 114361961283646) (lf 1515673) (lf 1515673)) (lf 6510321749) (lf 17249034431)) (node (node (lf 12953329817) (lf 123158993305676) (lf 12953329817) (lf 12953329817)) (node (lf 1630403) (lf 1153051258790969392) (lf 1630403) (lf 1630403)) (lf 7852564517) (lf 3309863))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 1153014972222357512) (lf 103915728511117) (lf 103915728511117)) (lf 114912724033677) (lf 139104127590573)) (node (node (lf 3288440841) (lf 15033983072) (lf 3288440841) (lf 3288440841)) (node (lf 16443138197) (lf 846764700808478740) (lf 16443138197) (lf 16443138197)) (lf 680007) (lf 16846315699)) (node (node (lf 7969714099905612644488) (lf 954868685662224448) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953559213) (lf 1153014974101405732) (lf 12953559213) (lf 12953559213)) (lf 794719) (lf 141304224555201)) (node (node (lf 1315106069256880132) (lf 114358336872456) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7822338331541218279556) (lf 9002866895261339729980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449927751) (lf 3309881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 116012436766762) (lf 15503515783) (lf 15503515783)) (node (lf 12101532535098123517960) (lf 1062963874020294718) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1621357445551784008)) (node (node (lf 2885787659) (lf 1597475) (lf 2885787659) (lf 2885787659)) (node (lf 16040468623) (lf 1153055654153191432) (lf 16040468623) (lf 16040468623)) (lf 114912858267791) (lf 16175194319)) (node (node (lf 1243039678253408260) (lf 7822284261949826400280) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 31339772698647) (lf 792727003643379754) (lf 31339772698647) (lf 31339772698647)) (lf 6510288969) (lf 2023655)) (node (node (lf 12684894349) (lf 112162400469046) (lf 12684894349) (lf 12684894349)) (node (lf 1564855) (lf 8707664936990316838954) (lf 1564855) (lf 1564855)) (lf 942183) (lf 3162383))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 15637880997) (lf 116012436930622) (lf 15637880997) (lf 15637880997)) (node (lf 8560262142083443769480) (lf 1153051262549065832) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726091)) (node (node (lf 1207006482449645572) (lf 116559776604244) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1450033) (lf 936852085981806604) (lf 1450033) (lf 1450033)) (lf 132506252353741) (lf 132507192107241)) (node (node (lf 2080563219) (lf 900814494077878302) (lf 2080563219) (lf 2080563219)) (node (lf 1515577) (lf 846774597218435122) (lf 1515577) (lf 1515577)) (lf 1810643) (lf 14020088513050138345532)) (node (node (lf 86441664369572064459407374) (lf 131954281152576) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197695665) (lf 8707709976285125509168) (lf 141300197695665) (lf 141300197695665)) (lf 1990851) (lf 3473695))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 1053936882281627786) (lf 801728703729385480) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 59929625468997) (lf 13429788191944845590604)) (node (node (lf 9961593097067773902854) (lf 1080973874818842696) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16308953267) (lf 936845489046159374) (lf 16308953267) (lf 16308953267)) (lf 102762974726248130400632900) (lf 141303419117745)) (node (node (lf 10330573028832560988180) (lf 112160789856286) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094058539) (lf 127557308776552) (lf 4094058539) (lf 4094058539)) (lf 8389369941) (lf 140754267586798)) (node (node (lf 303139) (lf 123159127523406) (lf 303139) (lf 303139)) (node (lf 55531042086981) (lf 1153024870645727282) (lf 55531042086981) (lf 55531042086981)) (lf 15638241477) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3178869) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884109) (lf 1153019370268934152) (lf 130304812884109) (lf 130304812884109)) (lf 121509793800333) (lf 9298240007368016167084)) (node (node (lf 149536802717704) (lf 16913031292) (lf 149536802717704) (lf 149536802717704)) (node (lf 12416491669) (lf 1153018271562596372) (lf 12416491669) (lf 12416491669)) (lf 103367511432038938879508502) (lf 68727329300565)) (node (node (lf 7969822190145161560200) (lf 1008918478260535372) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548461) (lf 8707709969688055742500) (lf 1548461) (lf 1548461)) (lf 1585320401457348696) (lf 3187075)) (node (node (lf 1876133) (lf 140751649488910) (lf 1876133) (lf 1876133)) (node (lf 1630279) (lf 8707746011679214305340) (lf 1630279) (lf 1630279)) (lf 16040927463) (lf 3195197)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 11208532105) (lf 1098994318964588586) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614601) (lf 1153052359242137662) (lf 114912455614601) (lf 114912455614601)) (lf 16175145189)) (node (node (lf 9597722763) (lf 1135014318682636312) (lf 9597722763) (lf 9597722763)) (node (lf 12819193999) (lf 738678309214519308) (lf 12819193999) (lf 12819193999)) (lf 936862535504150670) (lf 1958119)) (node (node (lf 10268876933) (lf 109961363914776) (lf 10268876933) (lf 10268876933)) (node (lf 93696104703966975552176150) (lf 114360619106346) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14564368585) (lf 1024123)) (node (node (lf 14832607373) (lf 131953610063926) (lf 14832607373) (lf 14832607373)) (node (lf 35738356260921) (lf 936853187506716714) (lf 35738356260921) (lf 35738356260921)) (lf 1892581) (lf 3522833))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 15637815433) (lf 17181573203) (lf 15637815433) (lf 15637815433)) (lf 7181279307) (lf 16040943787)) (node (node (lf 11610988677) (lf 131952938975299) (lf 11610988677) (lf 11610988677)) (node (lf 12953460909) (lf 1153029266142167052) (lf 12953460909) (lf 12953460909)) (lf 1080987069898670284) (lf 132507192074449)) (node (node (lf 10268893319) (lf 7600878300367170224158) (lf 10268893319) (lf 10268893319)) (node (lf 171528109367320) (lf 1062950677867495480) (lf 171528109367320) (lf 171528109367320)) (lf 1728715) (lf 141304224653501)) (node (node (lf 855771900802187414) (lf 116561655005256) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9445602264933595545776) (lf 936856486444302384) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7315726437) (lf 3195173))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 114359947821064) (lf 95119232770189) (lf 95119232770189)) (lf 12249124496039062568972) (lf 139104127639757)) (node (node (lf 10671480967) (lf 13691543628) (lf 10671480967) (lf 10671480967)) (node (lf 12416606373) (lf 8707709957593427836942) (lf 12416606373) (lf 12416606373)) (lf 119311307415701) (lf 9445818463007429755056)) (node (node (lf 88520954929289) (lf 116558836432926) (lf 88520954929289) (lf 88520954929289)) (node (lf 8254890027) (lf 17181573280) (lf 8254890027) (lf 8254890027)) (lf 16980386013) (lf 137455464202430)) (node (node (lf 1351843) (lf 131955623329876) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 1153051258925187122) (lf 117111747322053) (lf 117111747322053)) (lf 15906676901) (lf 3211569))) (node (node (node (lf 1677795335) (lf 3309941) (lf 1677795335) (lf 1677795335)) (node (lf 8707709976289488486540) (lf 1153024867827154952) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 8117504253868195217548) (lf 9298240007367613317292)) (node (node (lf 3422724115) (lf 86871619387416) (lf 3422724115) (lf 3422724115)) (node (lf 16443220133) (lf 1153024868632461332) (lf 16443220133) (lf 16443220133)) (lf 1777815) (lf 1675407238955302996)) (node (node (lf 1302683) (lf 14228488276) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 936856485638996004) (lf 1564735) (lf 1564735)) (lf 193520556818520) (lf 3285391)) (node (node (lf 1324087979878400006) (lf 116009886548010) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 15503794375) (lf 1062963873886076988) (lf 15503794375) (lf 15503794375)) (lf 16577847527) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 1499303) (lf 950352991003951142) (lf 1499303) (lf 1499303)) (node (lf 57729259987013) (lf 1153049060572987452) (lf 57729259987013) (lf 57729259987013)) (lf 1908841)) (node (node (lf 13490004103) (lf 3219847) (lf 13490004103) (lf 13490004103)) (node (lf 11879669903) (lf 1044949471886901256) (lf 11879669903) (lf 11879669903)) (lf 1695823) (lf 13503521126143666995278)) (node (node (lf 7748434236364146507923) (lf 11543969816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476094877844) (lf 114360216453156) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 1630359) (lf 16980549861)) (node (node (lf 10805797013) (lf 7527136373262611120182) (lf 10805797013) (lf 10805797013)) (node (lf 12953575607) (lf 8707709970787567370278) (lf 12953575607) (lf 12953575607)) (lf 1153045214430691536) (lf 3383707))) (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 12416508041) (lf 1044951123972915250) (lf 12416508041) (lf 12416508041)) (node (lf 119310502109321) (lf 1062977069367787624) (lf 119310502109321) (lf 119310502109321)) (lf 7449976939)) (node (node (lf 11476787339) (lf 864780749256523806) (lf 11476787339) (lf 11476787339)) (node (lf 16040386703) (lf 140748226920460) (lf 16040386703) (lf 16040386703)) (lf 123709085573325) (lf 62129856946225)) (node (node (lf 1220741) (lf 9298077831044803428376) (lf 1220741) (lf 1220741)) (node (lf 135802505322675) (lf 882802294725836848) (lf 135802505322675) (lf 135802505322675)) (lf 1008925627771322520) (lf 16980599019)) (node (node (lf 990895282450497676) (lf 9298077853035035983936) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1441187619047702576) (lf 140751448391722) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1925351) (lf 3375385))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279761125512) (lf 720654014831771656) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 13758980235) (lf 62129722712141)) (node (node (lf 1171471) (lf 878307492667850806) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 801728704132038670) (lf 12953460909) (lf 12953460909)) (lf 679955) (lf 132507057856721)) (node (node (lf 12282224791) (lf 7600923336363444011038) (lf 12282224791) (lf 12282224791)) (node (lf 12416639129) (lf 1062952876890751036) (lf 12416639129) (lf 12416639129)) (lf 2056347) (lf 9445872510601273245884)) (node (node (lf 12953329823) (lf 113263388508236) (lf 12953329823) (lf 12953329823)) (node (lf 565315) (lf 1098992670099800112) (lf 565315) (lf 565315)) (lf 7315693637) (lf 3162407))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (node (lf 103915728511141) (lf 1153011673687425032) (lf 103915728511141) (lf 103915728511141)) (lf 112713566560397) (lf 139104396091565)) (node (node (lf 1006739465) (lf 13826023502) (lf 1006739465) (lf 1006739465)) (node (lf 16443220147) (lf 140751448162318) (lf 16443220147) (lf 16443220147)) (lf 9003002017000365523092) (lf 16846332147)) (node (node (lf 101715631349897) (lf 131951999451166) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548349) (lf 140753327358060) (lf 1548349) (lf 1548349)) (lf 16980353229) (lf 17248952513)) (node (node (lf 160531180961796) (lf 950352988990685192) (lf 160531180961796) (lf 160531180961796)) (node (lf 125907571875973) (lf 1153051259327840312) (lf 125907571875973) (lf 125907571875973)) (lf 1892455) (lf 3359031)))) (node (node (node (node (lf 548871) (lf 3260741) (lf 548871) (lf 548871)) (node (lf 15503646887) (lf 950362886877184042) (lf 15503646887) (lf 15503646887)) (node (lf 12101460469257547055112) (lf 1153052359107919932) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 13282160193960349040712)) (node (node (lf 900803497552822404) (lf 3506557) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040468647) (lf 140751448113160) (lf 16040468647) (lf 16040468647)) (lf 12322920488879339913230) (lf 16175194343)) (node (node (lf 1243006692703223812) (lf 100065759117336) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638441930803) (lf 114360350670886) (lf 34638441930803) (lf 34638441930803)) (lf 6510288981) (lf 2023543)) (node (node (lf 10805747853) (lf 9298023804341949300790) (lf 10805747853) (lf 10805747853)) (node (lf 1581247) (lf 140751448358950) (lf 1581247) (lf 1581247)) (lf 843877) (lf 3244301))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 140750105501756) (lf 11879620745) (lf 11879620745)) (node (lf 7969930299079227113608) (lf 140753327751276) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7181262891)) (node (node (lf 1155085) (lf 13087522846) (lf 1155085) (lf 1155085)) (node (lf 1071953479747289230) (lf 936845488911941644) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 132506252353743) (lf 1657386792662171696)) (node (node (lf 1237015) (lf 9298167903037351002136) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1071953479075741744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1007691) (lf 68727329366077)) (node (node (lf 10551960982613777399830) (lf 116561118134336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197728441) (lf 1153019372953288752) (lf 141300197728441) (lf 141300197728441)) (lf 1990891) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 1342130965958639626) (lf 738678308946083848) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1679437) (lf 68726792429645)) (node (node (lf 5301854223) (lf 13087719478) (lf 5301854223) (lf 5301854223)) (node (lf 1466419) (lf 1071944681774759950) (lf 1466419) (lf 1466419)) (lf 1728659) (lf 132507057660081)) (node (node (lf 31337759285257) (lf 9298023791147809767454) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228358195) (lf 1044939577892864062) (lf 4228358195) (lf 4228358195)) (lf 6510321741) (lf 17248936127)) (node (node (lf 15100813465) (lf 131955086458956) (lf 15100813465) (lf 15100813465)) (node (lf 1663171) (lf 1153052358302613552) (lf 1663171) (lf 1663171)) (lf 6778560549) (lf 3326247))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 130304812916909) (lf 936845488643506184) (lf 130304812916909) (lf 130304812916909)) (lf 121510062301325) (lf 130307497500845)) (node (node (lf 149534520999944) (lf 16107462768) (lf 149534520999944) (lf 149534520999944)) (node (lf 12685090981) (lf 114359947919380) (lf 12685090981) (lf 12685090981)) (lf 679959) (lf 9224480056519836713138)) (node (node (lf 7969822190145161576596) (lf 12886310976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581245) (lf 936845490522554404) (lf 1581245) (lf 1581245)) (lf 778319) (lf 141303419248833)) (node (node (lf 1315106069256880132) (lf 950352989259120652) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412634141899923931268) (lf 1153025970828460092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927719) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 127005875298439) (lf 1044951123436044330) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614661) (lf 140751448555582) (lf 114912455614661) (lf 114912455614661)) (lf 16175145191)) (node (node (lf 2885804043) (lf 819744752580083736) (lf 2885804043) (lf 2885804043)) (node (lf 12819194023) (lf 720654015100207116) (lf 12819194023) (lf 12819194023)) (lf 131405666967695) (lf 1958123)) (node (node (lf 10268876947) (lf 8265006119719660945432) (lf 10268876947) (lf 10268876947)) (node (lf 65424767508519) (lf 801734202898137130) (lf 65424767508519) (lf 65424767508519)) (lf 6510288921) (lf 2023607)) (node (node (lf 14832377997) (lf 113261912113206) (lf 14832377997) (lf 14832377997)) (node (lf 12819292319) (lf 1153019372550635562) (lf 12819292319) (lf 12819292319)) (lf 942187) (lf 3375377))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 15637717129) (lf 1044951124778221630) (lf 15637717129) (lf 15637717129)) (node (lf 8560262142083443753096) (lf 1153052362060709992) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726059)) (node (node (lf 11610988683) (lf 116561320181844) (lf 11610988683) (lf 11610988683)) (node (lf 7583834161) (lf 8707709956493916209164) (lf 7583834161) (lf 7583834161)) (lf 132506252353737) (lf 141303419363565)) (node (node (lf 3691241495) (lf 1080958479173025822) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558553) (lf 855781796473192498) (lf 35737953558553) (lf 35737953558553)) (lf 1810635) (lf 141304224768237)) (node (node (lf 88521357582479) (lf 138551351017536) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197695649) (lf 1153024870511509552) (lf 141300197695649) (lf 141300197695649)) (lf 1990819) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 846764700003172360) (lf 97318390292645) (lf 97318390292645)) (lf 51132458639373) (lf 13429788193594314358860)) (node (node (lf 10671480971) (lf 13423108168) (lf 10671480971) (lf 10671480971)) (node (lf 16308920467) (lf 1153018271159943182) (lf 16308920467) (lf 16308920467)) (lf 102762089264516544363790356) (lf 9445818464107210014896)) (node (node (lf 10330573028832560988168) (lf 9298077834343338311710) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094058523) (lf 129756332032108) (lf 4094058523) (lf 4094058523)) (lf 8389369933) (lf 140754267586750)) (node (node (lf 319523) (lf 131955220676686) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 8707718984583891894322) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241445) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3195253) (lf 13355835527) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 936849886690082824) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 130305886822541) (lf 8855504637150434525356)) (node (node (lf 149536802701320) (lf 774706007527112728) (lf 149536802701320) (lf 149536802701320)) (node (lf 16443187365) (lf 7010609506107596963860) (lf 16443187365) (lf 16443187365)) (lf 1777875) (lf 1675407238955417700)) (node (node (lf 1269787) (lf 13691617356) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 1153024869706203172) (lf 16980091053) (lf 16980091053)) (lf 1585320401457348696) (lf 3219847)) (node (node (lf 11611185285) (lf 950352989795991572) (lf 11611185285) (lf 11611185285)) (node (lf 5302198343) (lf 8781532987974186729532) (lf 5302198343) (lf 5302198343)) (lf 16577798375) (lf 3244349)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 15637733541) (lf 140751649718314) (lf 15637733541) (lf 15637733541)) (node (lf 119311039013061) (lf 1062963874422947908) (lf 119311039013061) (lf 119311039013061)) (lf 15638241481)) (node (node (lf 10403029131) (lf 94568940027934) (lf 10403029131) (lf 10403029131)) (node (lf 16040583339) (lf 747685508469276684) (lf 16040583339) (lf 16040583339)) (lf 1071971074416656526) (lf 16040911055)) (node (node (lf 1253525) (lf 9298059816646293913624) (lf 1253525) (lf 1253525)) (node (lf 93696104730989123407757334) (lf 140748898172970) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14564368537) (lf 1007731)) (node (node (lf 846764701211852940) (lf 138550679928886) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 35738356260913) (lf 8707718980185845383210) (lf 35738356260913) (lf 35738356260913)) (lf 1925349) (lf 3178773))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 15637880969) (lf 17181573215) (lf 15637880969) (lf 15637880969)) (lf 5167996939) (lf 16846250155)) (node (node (lf 13758472325) (lf 1409059) (lf 13758472325) (lf 13758472325)) (node (lf 16174686381) (lf 140751448145932) (lf 16174686381) (lf 16174686381)) (lf 1080987069898670280) (lf 141303419363537)) (node (node (lf 12282175639) (lf 7822239229252087496734) (lf 12282175639) (lf 12282175639)) (node (lf 12953526455) (lf 140749837697080) (lf 12953526455) (lf 12953526455)) (lf 2056403) (lf 9445872513900345131196)) (node (node (lf 855771900802187406) (lf 123158724870216) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9445602264933595545760) (lf 1153029268558086192) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7852597349) (lf 3227941))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 1062937482117349384) (lf 130303739125925) (lf 130303739125925)) (lf 12249124504285601153036) (lf 139104127639725)) (node (node (lf 113810124955783) (lf 13691805772) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416606357) (lf 1153024868229808142) (lf 12416606357) (lf 12416606357)) (lf 134704470204565) (lf 1990771)) (node (node (lf 88520954912905) (lf 9298113863140357341214) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228276267) (lf 1062977066146562152) (lf 4228276267) (lf 4228276267)) (lf 1843421) (lf 17249050865)) (node (node (lf 1368227) (lf 138552693194836) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 8707709980683172020280) (lf 125907840344261) (lf 125907840344261)) (lf 16443547845) (lf 3244337))) (node (node (node (lf 4899151881) (lf 3342709) (lf 4899151881) (lf 4899151881)) (node (lf 8707709974640019669132) (lf 936853185225015304) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8707800064226900869260) (lf 1957999)) (node (node (lf 10134659219) (lf 9297870665461944008728) (lf 10134659219) (lf 10134659219)) (node (lf 16443023509) (lf 936853186030321684) (lf 16443023509) (lf 16443023509)) (lf 1728711) (lf 139104664576213)) (node (node (lf 1269907) (lf 1080987067414872160) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 1153029267752779812) (lf 4362592311) (lf 4362592311)) (lf 141302345441489) (lf 3293443)) (node (node (lf 1324114369164140578) (lf 116010289201200) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 13490512007) (lf 1071971073140834364) (lf 13490512007) (lf 13490512007)) (lf 16040911015) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 1368199) (lf 950356289807319082) (lf 1368199) (lf 1368199)) (node (lf 57730333745221) (lf 8781713131959281877052) (lf 57730333745221) (lf 57730333745221)) (lf 62129454243913)) (node (node (lf 10268778629) (lf 3375485) (lf 10268778629) (lf 10268778629)) (node (lf 16040468651) (lf 1062963870396416008) (lf 16040468651) (lf 16040468651)) (lf 12322920488879339946054) (lf 1648379043718709326)) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 1220629) (lf 1220629)) (node (lf 1098981675118133396) (lf 1062939682751217700) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 2023575) (lf 16980549845)) (node (node (lf 10805797005) (lf 7600923349557583544374) (lf 10805797005) (lf 10805797005)) (node (lf 106115691372703) (lf 1153024869840420902) (lf 106115691372703) (lf 106115691372703)) (lf 1013430876934635680) (lf 3178761))) (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 15637880999) (lf 116012436914236) (lf 15637880999) (lf 15637880999)) (node (lf 128106595131529) (lf 1071984268622545000) (lf 128106595131529) (lf 128106595131529)) (lf 7315742795)) (node (node (lf 13624270987) (lf 864777994370547742) (lf 13624270987) (lf 13624270987)) (node (lf 16040583311) (lf 1153011673955860492) (lf 16040583311) (lf 16040583311)) (lf 132505178595533) (lf 62129856913457)) (node (node (lf 14295408773) (lf 113259898847256) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 114361021759536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 761931) (lf 2056435)) (node (node (lf 990895282853150860) (lf 7822347334334842257472) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1441187619047669808) (lf 1153049059365027882) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1990887) (lf 3408153))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 1044936280432230536) (lf 936826796945555464) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 15772278987) (lf 68726792478797)) (node (node (lf 2080497675) (lf 12214255651) (lf 2080497675) (lf 2080497675)) (node (lf 16174686381) (lf 846764700405825550) (lf 16174686381) (lf 16174686381)) (lf 1745107) (lf 132507057856689)) (node (node (lf 12282159239) (lf 7822284265248361283614) (lf 12282159239) (lf 12282159239)) (node (lf 1581241) (lf 1071960076145508412) (lf 1581241) (lf 1581241)) (lf 1126020867216195738) (lf 17249034487)) (node (node (lf 15100813471) (lf 116561923440716) (lf 15100813471) (lf 15100813471)) (node (lf 614467) (lf 140751448440880) (lf 614467) (lf 614467)) (lf 7315693605) (lf 3211559))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 97318390243469) (lf 936839991085285384) (lf 97318390243469) (lf 97318390243469)) (lf 130305886871693) (lf 132507057627309)) (node (node (lf 3288457229) (lf 14228676692) (lf 3288457229) (lf 3288457229)) (node (lf 12013838485) (lf 1153049057485979662) (lf 12013838485) (lf 12013838485)) (lf 729159) (lf 16443662515)) (node (node (lf 119307817394313) (lf 138549069316126) (lf 119307817394313) (lf 119307817394313)) (node (lf 8389140541) (lf 140753461575790) (lf 8389140541) (lf 8389140541)) (lf 1810637) (lf 17248821441)) (node (node (lf 160535408844834) (lf 114358336774152) (lf 160535408844834) (lf 160535408844834)) (node (lf 125908377247941) (lf 7231979464182001549372) (lf 125908377247941) (lf 125908377247941)) (lf 7449944167) (lf 3178809)))) (node (node (node (node (lf 155659) (lf 3293509) (lf 155659) (lf 155659)) (node (lf 12282290311) (lf 950363986388828202) (lf 12282290311) (lf 12282290311)) (node (lf 12101532526851584983048) (lf 1153055657642852412) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 1621353597059760200)) (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 12819243151) (lf 1153049057083326472) (lf 12819243151) (lf 12819243151)) (lf 131405666967755) (lf 16175194319)) (node (node (lf 10182981044251920580612) (lf 9297978751853001097240) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 1062940782262845478) (lf 31339772796967) (lf 31339772796967)) (lf 5973385289) (lf 2023667)) (node (node (lf 12684894357) (lf 109963377180726) (lf 12684894357) (lf 12684894357)) (node (lf 12953575583) (lf 936845490925207594) (lf 12953575583) (lf 12953575583)) (lf 876645) (lf 3293453))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815461) (lf 140751649865788) (lf 15637815461) (lf 15637815461)) (node (lf 8560226109437932765320) (lf 140753461969006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040960235)) (node (node (lf 5167489035) (lf 1134996726899245086) (lf 5167489035) (lf 5167489035)) (node (lf 1071961176731369614) (lf 1153018271025725452) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 123709085556937) (lf 1657386792662138928)) (node (node (lf 2080579607) (lf 131951596797976) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651826838) (lf 1098975076840013872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 614427) (lf 14020088513050675347548)) (node (node (lf 10551960982613777399822) (lf 9298113881832055013440) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197728417) (lf 1153022671488221232) (lf 141300197728417) (lf 141300197728417)) (lf 1925315) (lf 3408159))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 747685508200841224) (lf 11611234443) (lf 11611234443)) (lf 59928551710789) (lf 13429788193594314408036)) (node (node (lf 43432789794827) (lf 12886237248) (lf 43432789794827) (lf 43432789794827)) (node (lf 11289920813158002606098) (lf 140748226936846) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1744981) (lf 141303419314385)) (node (node (lf 10330428896601853558792) (lf 109961766567966) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228358187) (lf 114362363936836) (lf 4228358187) (lf 4228358187)) (lf 8389402717) (lf 16846348479)) (node (node (lf 15101075617) (lf 138552156323916) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 1153055656837546032) (lf 1613893) (lf 1613893)) (lf 15906709733) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 1153018270757289992) (lf 130304007577741) (lf 130304007577741)) (lf 130306155323533) (lf 139104127393965)) (node (node (lf 1225005487863463944) (lf 16107724912) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 12685090965) (lf 140748226986004) (lf 12685090965) (lf 12685090965)) (lf 974919) (lf 2007157)) (node (node (lf 7969822186296669536392) (lf 918844286689706056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559213) (lf 1153018272636338212) (lf 12953559213) (lf 12953559213)) (lf 778271) (lf 1157563658807279808)) (node (node (lf 1417381) (lf 140751649472524) (lf 1417381) (lf 1417381)) (node (lf 8412670170696942895236) (lf 936856487249608764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986798631) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3539273) (lf 1138821) (lf 1138821)) (node (lf 11879637157) (lf 1062965521945559082) (lf 11879637157) (lf 11879637157)) (node (lf 128106595147973) (lf 1153049060707205182) (lf 128106595147973) (lf 128106595147973)) (lf 15638257865)) (node (node (lf 2885902347) (lf 10939990040) (lf 2885902347) (lf 2885902347)) (node (lf 11476983951) (lf 936826797213990924) (lf 11476983951) (lf 11476983951)) (lf 131405532717199) (lf 16040943823)) (node (node (lf 1220755) (lf 105563317338136) (lf 1220755) (lf 1220755)) (node (lf 34638307680295) (lf 846770199171924010) (lf 34638307680295) (lf 34638307680295)) (lf 5973286937) (lf 16577781943)) (node (node (lf 12684796045) (lf 116560447045686) (lf 12684796045) (lf 12684796045)) (node (lf 1564831) (lf 8707709972986590625834) (lf 1564831) (lf 1564831)) (lf 876611) (lf 3457297))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 12416589961) (lf 1062957271447396420) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 1153055660595642472) (lf 1663051) (lf 1663051)) (lf 16846282987)) (node (node (lf 13758472331) (lf 123156846370912) (lf 13758472331) (lf 13758472331)) (node (lf 167133284139057) (lf 1153024868095590412) (lf 167133284139057) (lf 167133284139057)) (lf 1008921229322191048) (lf 132507192107217)) (node (node (lf 10268893331) (lf 11544018974) (lf 10268893331) (lf 10268893331)) (node (lf 171528109367350) (lf 114361155977266) (lf 171528109367350) (lf 171528109367350)) (lf 2056413) (lf 139105067245805)) (node (node (lf 105014166282383) (lf 112163608428616) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197630113) (lf 936853187909369904) (lf 141300197630113) (lf 141300197630113)) (lf 1597603) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3195245) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 855771899257929736) (lf 97318390292621) (lf 97318390292621)) (lf 59928551661581) (lf 139104396091627)) (node (node (lf 113810124955787) (lf 13423370312) (lf 113810124955787) (lf 113810124955787)) (node (lf 1089971177395601554) (lf 1153019370671587342) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 102762974726248130400632852) (lf 8892402629997261095088)) (node (node (lf 10330573028832560971784) (lf 113260301500446) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8254890035) (lf 130855843659886) (lf 8254890035) (lf 8254890035)) (lf 15101305045) (lf 140754267521214)) (node (node (lf 352291) (lf 138552290541646) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 1153025970157371442) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443613413) (lf 3326251))) (node (node (node (lf 7305658333200028598407) (lf 3228021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709976289488486564) (lf 936852085713371144) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 130306960629901) (lf 9298240007368015970476)) (node (node (lf 1204243) (lf 7084261376612771282968) (lf 1204243) (lf 1204243)) (node (lf 16443187349) (lf 8560136008302017871892) (lf 16443187349) (lf 16443187349)) (lf 1777863) (lf 1675403390463279188)) (node (node (lf 253979) (lf 13825835086) (lf 253979) (lf 253979)) (node (lf 2072765) (lf 936853187104063524) (lf 2072765) (lf 2072765)) (lf 1585320401457348696) (lf 3227907)) (node (node (lf 15369347237) (lf 116009483894820) (lf 15369347237) (lf 15369347237)) (node (lf 6912811079) (lf 1153029269363392572) (lf 6912811079) (lf 6912811079)) (lf 15638257863) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 1138823) (lf 1138823)) (node (lf 12416589991) (lf 114361021128752) (lf 12416589991) (lf 12416589991)) (node (lf 128107132035269) (lf 140751448604740) (lf 128107132035269) (lf 128107132035269)) (lf 16175145161)) (node (node (lf 11476770955) (lf 107213927727134) (lf 11476770955) (lf 11476770955)) (node (lf 16040419471) (lf 792721504743063564) (lf 16040419471) (lf 16040419471)) (lf 1071971074416623758) (lf 1958095)) (node (node (lf 14295441557) (lf 8265060162915189489688) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091763) (lf 801737501433020464) (lf 105015777091763) (lf 105015777091763)) (lf 15101272265) (lf 1007723)) (node (node (lf 990879889287708812) (lf 109964048269376) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 35738356228145) (lf 1153025969620500522) (lf 35738356228145) (lf 35738356228145)) (lf 1990885) (lf 3195157))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 828759099600830600) (lf 720652915320127496) (lf 828759099600830600) (lf 828759099600830600)) (lf 99740291179273090748661770) (lf 15772246187)) (node (node (lf 112711552835717) (lf 1409187) (lf 112711552835717) (lf 112711552835717)) (node (lf 1581233) (lf 1153049057351761932) (lf 1581233) (lf 1581233)) (lf 1080987069898653896) (lf 141303419363505)) (node (node (lf 10671546515) (lf 100066161770526) (lf 10671546515) (lf 10671546515)) (node (lf 1515703) (lf 855787294031331388) (lf 1515703) (lf 1515703)) (lf 1728667) (lf 9445872513900345000124)) (node (node (lf 855771900802154638) (lf 131954818023496) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9445602264933595480224) (lf 1044949474571255856) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7047258181) (lf 3260709))) (node (node (node (lf 1006706695) (lf 3162479) (lf 1006706695) (lf 1006706695)) (node (lf 103915460059277) (lf 1071944681372106760) (lf 103915460059277) (lf 103915460059277)) (lf 12249124504285601103884) (lf 130307900154029)) (node (node (lf 13892706439) (lf 13825064995) (lf 13892706439) (lf 13892706439)) (node (lf 16443187379) (lf 936853185627668494) (lf 16443187379) (lf 16443187379)) (lf 9003002018649834406084) (lf 7852679219)) (node (node (lf 101715631349909) (lf 8855446048566051340318) (lf 101715631349909) (lf 101715631349909)) (node (lf 11585104751533025017882) (lf 1071984265401319528) (lf 11585104751533025017882) (lf 11585104751533025017882)) (lf 14832804045) (lf 17249050849)) (node (node (lf 1400995) (lf 131956428636256) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 1153024871048380472) (lf 112713432342661) (lf 112713432342661)) (lf 16443547813) (lf 3162419))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488437388) (lf 1153025967338799112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8707854109071898132620) (lf 62129856929871)) (node (node (lf 12013707411) (lf 954857689203769368) (lf 12013707411) (lf 12013707411)) (node (lf 846777896962130068) (lf 936856484565254164) (lf 846777896962130068) (lf 846777896962130068)) (lf 2023635) (lf 16980549875)) (node (node (lf 1269899) (lf 15033794656) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 140751448342564) (lf 4362592287) (lf 4362592287)) (lf 123709622460577) (lf 3318163)) (node (node (lf 1324114368157466630) (lf 116011631378500) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15503843527) (lf 140751448539196) (lf 15503843527) (lf 15503843527)) (lf 16577781927) (lf 3473729))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 1892519) (lf 950357389318963242) (lf 1892519) (lf 1892519)) (node (lf 57729259970569) (lf 9003074060844199149628) (lf 57729259970569) (lf 57729259970569)) (lf 62129454227529)) (node (node (lf 110511187370117) (lf 3391869) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819243175) (lf 1071971069651173384) (lf 12819243175) (lf 12819243175)) (lf 12322848423038629232654) (lf 1648379043718676558)) (node (node (lf 46730922074131) (lf 7527091320773662916632) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098981675520786580) (lf 140748495519780) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 1108004269683425430) (lf 16443547861)) (node (node (lf 10403094669) (lf 7822284278442500816950) (lf 10403094669) (lf 10403094669)) (node (lf 12953575607) (lf 936853187238281254) (lf 12953575607) (lf 12953575607)) (lf 1153045214430691488) (lf 3293449))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 15637733513) (lf 1044951124644003900) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035209) (lf 140753059315816) (lf 128107132035209) (lf 128107132035209)) (lf 7315742763)) (node (node (lf 13624500363) (lf 878307491057238046) (lf 13624500363) (lf 13624500363)) (node (lf 855780697633505422) (lf 1153012773467504652) (lf 855780697633505422) (lf 855780697633505422)) (lf 123709085573321) (lf 62129722695729)) (node (node (lf 1745045) (lf 116558433779736) (lf 1745045) (lf 1745045)) (node (lf 9076653869361651925158) (lf 1044931881311469616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1007709) (lf 2056427)) (node (node (lf 1302559) (lf 113262583201856) (lf 1302559) (lf 1302559)) (node (lf 1441187618913452080) (lf 1153052357899960362) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1892547) (lf 3424537))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 1044936280432214152) (lf 1152999579059339272) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 13893197963) (lf 62129722662989)) (node (node (lf 2080497671) (lf 12215148598) (lf 2080497671) (lf 2080497671)) (node (lf 132504104607917) (lf 855771899660582926) (lf 132504104607917) (lf 132504104607917)) (lf 1728707) (lf 141303419347153)) (node (node (lf 6715326495144419672198) (lf 8265006123018195828766) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526425) (lf 140750106132540) (lf 12953526425) (lf 12953526425)) (lf 1810525) (lf 17249034479)) (node (node (lf 123708011454623) (lf 8855446073854818779212) (lf 123708011454623) (lf 123708011454623)) (node (lf 1614019) (lf 1153049059767681072) (lf 1614019) (lf 1614019)) (lf 7852564549) (lf 3227943))) (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577765) (lf 936842190108573704) (lf 130304007577765) (lf 130304007577765)) (lf 130306155323589) (lf 139104127590605)) (node (node (lf 3288457225) (lf 15033720928) (lf 3288457225) (lf 3288457225)) (node (lf 16443138213) (lf 792721505279934484) (lf 16443138213) (lf 16443138213)) (lf 729111) (lf 16577880243)) (node (node (lf 6789122479188201341064) (lf 12215222326) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 173731159212093) (lf 140753864228980) (lf 173731159212093) (lf 173731159212093)) (lf 2072797) (lf 141304224686305)) (node (node (lf 1315106069256880132) (lf 116012436488200) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412670172896167502018) (lf 8707718990081450033212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047274535) (lf 3211577)))) (node (node (node (node (lf 548875) (lf 3342661) (lf 548875) (lf 548875)) (node (lf 15503646887) (lf 950367284923760682) (lf 15503646887) (lf 15503646887)) (node (lf 12101532535098123534344) (lf 1044949475510779966) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1621357445551800392)) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 16040583345) (lf 1153051256106614792) (lf 16040583345) (lf 16040583345)) (lf 131405666967751) (lf 1974511)) (node (node (lf 1243039678052057092) (lf 7527136356769936703512) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638441930791) (lf 140748629737510) (lf 34638441930791) (lf 34638441930791)) (lf 5973385241) (lf 16577880247)) (node (node (lf 14832378005) (lf 8265060179407863906358) (lf 14832378005) (lf 14832378005)) (node (lf 12819292319) (lf 1153018273038991402) (lf 12819292319) (lf 12819292319)) (lf 876647) (lf 3326221))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 12416491657) (lf 140750105600060) (lf 12416491657) (lf 12416491657)) (node (lf 8560262138234951729288) (lf 140753864622196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846266603)) (node (node (lf 5167489029) (lf 1135014319085289502) (lf 5167489029) (lf 5167489029)) (node (lf 1071961176731336846) (lf 1153019370537369612) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 132505178579145) (lf 1657386792527921200)) (node (node (lf 3691192343) (lf 138548666662936) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 140749300826160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 104576584825608356753915930) (lf 14020088513050675216444)) (node (node (lf 10551960982613777367054) (lf 123158187999296) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115288670369) (lf 936852088397725744) (lf 106115288670369) (lf 106115288670369)) (lf 1925283) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 792721504474628104) (lf 15772000427) (lf 15772000427)) (lf 42336231399437) (lf 13429734148749317144652)) (node (node (lf 43432789794823) (lf 13087801408) (lf 43432789794823) (lf 43432789794823)) (node (lf 12282388627) (lf 1153011674090078222) (lf 12282388627) (lf 12282388627)) (lf 64327135043605) (lf 132506789224625)) (node (node (lf 10330573011789929414664) (lf 9298059819944828796958) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228358171) (lf 140750643003460) (lf 4228358171) (lf 4228358171)) (lf 6241820749) (lf 16846282943)) (node (node (lf 1008911880453079192) (lf 116562057658446) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 46734412161093) (lf 8707709977384637136946) (lf 46734412161093) (lf 46734412161093)) (lf 16443580645) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3359091) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 936846588155150344) (lf 130303739076749) (lf 130303739076749)) (lf 130306960629957) (lf 9298240007368016167116)) (node (node (lf 149536802717708) (lf 16912769148) (lf 149536802717708) (lf 149536802717708)) (node (lf 16443220153) (lf 936845489448812564) (lf 16443220153) (lf 16443220153)) (lf 581655) (lf 68727329415253)) (node (node (lf 7969822190145161576584) (lf 13423181896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980123837) (lf 7010609514903689986084) (lf 16980123837) (lf 16980123837)) (lf 1843297) (lf 3162371)) (node (node (lf 1351813) (lf 950352989393338382) (lf 1351813) (lf 1351813)) (node (lf 8412670172895966150788) (lf 8560172059089269456956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6912794663) (lf 3178813)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 1071972721200316458) (lf 12416508069) (lf 12416508069)) (node (lf 110514274869385) (lf 1153051259730493502) (lf 110514274869385) (lf 110514274869385)) (lf 132506789388489)) (node (node (lf 5033517067) (lf 13087473688) (lf 5033517067) (lf 5033517067)) (node (lf 16040419495) (lf 1152999579327774732) (lf 16040419495) (lf 16040419495)) (lf 1071971074416656582) (lf 16040911055)) (node (node (lf 14295408787) (lf 9298023787849274884120) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 855777398426681386) (lf 34638307581975) (lf 34638307581975)) (lf 15101272277) (lf 2056315)) (node (node (lf 14832279693) (lf 123157516910646) (lf 14832279693) (lf 14832279693)) (node (lf 1581121) (lf 1153024870108856362) (lf 1581121) (lf 1581121)) (lf 106994141370981130044981282) (lf 3490065))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 15637881009) (lf 129756533751916) (lf 15637881009) (lf 15637881009)) (node (lf 5302231115) (lf 1153052362329145452) (lf 5302231115) (lf 5302231115)) (lf 16040943819)) (node (node (lf 112711552835723) (lf 123158389948512) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450157) (lf 1153025967607234572) (lf 1450157) (lf 1450157)) (lf 1080978823360118984) (lf 132507192107185)) (node (node (lf 10671562903) (lf 7084369466302363254814) (lf 10671562903) (lf 10671562903)) (node (lf 171527639580696) (lf 114361558630456) (lf 171527639580696) (lf 171527639580696)) (lf 1810587) (lf 141304224719085)) (node (node (lf 720663361889681550) (lf 113263120072776) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7121298999747529801888) (lf 1153025970023153712) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8929278100447367282850) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 882793497022201864) (lf 130304007577771) (lf 130304007577771)) (lf 12249124504285601153092) (lf 132507057873069)) (node (node (lf 13892706443) (lf 1135017070347386952) (lf 13892706443) (lf 13892706443)) (node (lf 12685090995) (lf 936852086116024334) (lf 12685090995) (lf 12685090995)) (lf 134704738771141) (lf 9445818464106941382832)) (node (node (lf 88520954929301) (lf 8265096195010743402526) (lf 88520954929301) (lf 88520954929301)) (node (lf 4093992987) (lf 134154378543220) (lf 4093992987) (lf 4093992987)) (lf 15101305037) (lf 140753999085758)) (node (node (lf 417827) (lf 123159530176596) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 140751448457266) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676933) (lf 3178801))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 8707709954294892953608) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8707854109071898132676) (lf 9298226494919463764140)) (node (node (lf 1543675923) (lf 7379409281792660979736) (lf 1543675923) (lf 1543675923)) (node (lf 12684927125) (lf 8707709960891962720276) (lf 12684927125) (lf 12684927125)) (lf 2023641) (lf 13724936101522781798484)) (node (node (lf 221195) (lf 1008922876307046484) (lf 221195) (lf 221195)) (node (lf 16980091053) (lf 1153025969217847332) (lf 16980091053) (lf 16980091053)) (lf 193520556818524) (lf 3252619)) (node (node (lf 1368103) (lf 116009618112550) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 1044949475376562236) (lf 13893181639) (lf 13893181639)) (lf 15638257831) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 11879637129) (lf 116012436815920) (lf 11879637129) (lf 11879637129)) (node (lf 114912455598217) (lf 1153051260133146692) (lf 114912455598217) (lf 114912455598217)) (lf 1080992019110461640)) (node (node (lf 13624254603) (lf 819744752982736926) (lf 13624254603) (lf 13624254603)) (node (lf 12819161231) (lf 114359947853836) (lf 12819161231) (lf 12819161231)) (lf 1071970524325265550) (lf 1974385)) (node (node (lf 10268876933) (lf 8855355973274968883224) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957927) (lf 846773497706807344) (lf 101717107957927) (lf 101717107957927)) (lf 15101272217) (lf 2072827)) (node (node (lf 990895282853200020) (lf 8265060184905422045248) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 35738222010417) (lf 936856486041649194) (lf 35738222010417) (lf 35738222010417)) (lf 1876163) (lf 3277077))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 1044936280432230564) (lf 936825697433911304) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 13893214411) (lf 1941613)) (node (node (lf 13758734477) (lf 1409091) (lf 13758734477) (lf 13758734477)) (node (lf 1974449) (lf 738678309348737038) (lf 1974449) (lf 1974449)) (lf 696403) (lf 132507191877809)) (node (node (lf 12282159251) (lf 9297978755151535980574) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 882808891795603516) (lf 12416639129) (lf 12416639129)) (lf 2056395) (lf 9445872513899808129212)) (node (node (lf 855771350710796430) (lf 138551887888456) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9445602263833815416992) (lf 1062963873080770608) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7047258149) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884139) (lf 140748226887688) (lf 130304812884139) (lf 130304812884139)) (lf 114912724082829) (lf 139104396091621)) (node (node (lf 13892837519) (lf 13825761358) (lf 13892837519) (lf 13892837519)) (node (lf 12685041829) (lf 1153025967741452302) (lf 12685041829) (lf 12685041829)) (lf 8117540287063797563540) (lf 111830139851395719213236274)) (node (node (lf 119307817394325) (lf 123155906297886) (lf 119307817394325) (lf 119307817394325)) (node (lf 11585104751533024952346) (lf 140753058922600) (lf 11585104751533024952346) (lf 11585104751533024952346)) (lf 16980353237) (lf 17249050817)) (node (node (lf 1466531) (lf 138553498501216) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 1062963873617641528) (lf 125908377215173) (lf 125908377215173)) (lf 15369543845) (lf 3195187))) (node (node (node (lf 10268778631) (lf 3449251) (lf 10268778631) (lf 10268778631)) (node (lf 11879669927) (lf 936856483759947784) (lf 11879669927) (lf 11879669927)) (lf 8707854107422429315212) (lf 62129856897103)) (node (node (lf 12013723795) (lf 1008900884732313624) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675520901284) (lf 792723705108496420) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 1728663) (lf 16443662549)) (node (node (lf 10671579283) (lf 16107536496) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211743) (lf 936845490656772134) (lf 35738356211743) (lf 35738356211743)) (lf 141302345441441) (lf 3350935)) (node (node (lf 10847144912192639614982) (lf 130856044986478) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893165191) (lf 8707908141265799938108) (lf 13893165191) (lf 13893165191)) (lf 15503777959) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p25587 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a940f682eb05e60b6453a8a8914de16ec36e8cc70c662a1436a872b1172328a663c2eb14ea0b64537834b14f607b42028a6b03b2094414c809d18f9331643e87f29987074c0fd81fd062a018453d8299148932ae2f58caa9983027465fc633197b07641284cbb83a60c3c0fd81f90bd60184543829d148932e6394867115161a7c35986c1150e31fc5414cb7852629920ccc09d0332062464082510c76151265ac4cd099e29fc659c3c7196311cc1f74caf85f22a22230c46f08c215123eec7710fba0b323d4c8810fb91e060a987810f5132b616c8a6e99570a6c54348798dee043c65288789927324c5334ca98fc221f43e84ca38c461794326859710a62204421473b869629ea191c73b0a6a1d0a190ca3f0122176453a8a89080a29ac082803906020d9c058834d0e5203942258a7b1516296452283210d8219ba190ca3f149200e40ec89e70b5a0c8426684cf07de29fa190c5ad0b5606d41d4810f022203d40a482d5039e0c84191855b0afe3254650c0730a0d32761e383ee9017202c64dc86110ed32461508a7a99170a6463d49e991061f624f2c35114e921d63b887cd049521ce54382a51489216e3bf885a90ab22043e147e7889602c23e3c7770f8d1e86337879d8c5e18c42a242138b6e00b410985b7005a1c543c1c145065910ce3e288830f9d10162028c9d080a10cc3bec34d06b629bc3bcc2df14e910ce13f8a66880b101454487790efa29ec2028a89069610ca3bec40515120be453a828114ce0b9c649477985f229d22e0c7dd11021f92219c2e714dd10165328433080a08b45414573993e1e22202cc91193629bc6458a73061e29ec16f8a7503a6179c20287290e562a1454585d90d9219c4310863314ce0a34522809318f21f143b987cf049510162f385bb193629bc16f85c114921e743068401100a1be443887710f86322c53985bb0b8229242f3879d0c1a100440286f910f21df43d088770ef2202c43a87770fe6182418983110fce151c2028a7e8a8f0f1c02b85df07d510162e08a490802201437689e913ca279c1e68405080613c44138783106a151c64889788a8f138c2a3855f0aaa15cc4ef47e78b82292422587e714fe0f0c02083d68fcf322c539830f14f6170452488550fce2a1242ac6a115161d2c5434805899a133c53f87f1878e015c2ef83ec8f3b322c2dd8c9b14de1704524884910961dc43b987c30f3a1fc442a88730df21bcc26684cf0b2629fc1e380570bbe0fbc22582df0fce194454247e794ea11cc51f8367007229cc2f381d30666042c00481fc886729940e985c1149208b454185bb0bce10cc26684cf14fe0f1c02b85df07da10043068ca1109110ce532822d1506179c6458a730b761bb42e08a4913ce201453f83c700ae177c21986090c1a1a7c20083ed07d61574270851719460cd43f3877310e61be43948a8b14b20ed43b64ca38d3e299454185e70b76074c1cb8a8b0eda1ca465186f88867074c424884b0ee21dcc3e1879d086600046544805845a2a0c2f385bb03a617045248041100a1a7c304884910961dc43b987c30f3a10cc654c009021d20162e08a49008208b454185e71922074c65083c30b762014424887107ae182437c844b0c921ca433a8a84994f074c0fd4ca58efa1e82651c87119431dc43e181fa993f22043e64c9b991629cc18681d30dba170452480f9059a1f7c3b987c5045a2a0c2f381fa8b8332442e08a850bb208b417b82e505f62a0c53a8a6f151216ec64d872915161b24338863306a2299a64ec28714f5326e36e81d71916326c53945c1991629cc17b82e505f629d45378a890e56075c36e85c1193708541168a6515060c3437988710ee21f0c3ee843309030024166447b890214cc23d4c9598c2068a648cc9114fe177c1338a8504c629d41328a3f04a6299c0f98c9506a229bc1738a890b822a243958a490072024431389e71936194405888590f1b20cc3c64c9b878e112c1f583ef1933146464bc56109c132561728c929923099451f825314ce02441338a8504c629d42e184551922324e1a88a6e992300f41e182e505ce292454484cf01620f5c647c78b101321f44044c8d812202c2645c2d905d629bc53a83510696299c1408a7a9913215c643c87d0f7532162e28c83807e07aa640c63d014e094263fc5e50c1131f651f8c7b81ca291233cc5550a2e1612138c2710ceb19d42cd867898f3075403081fc98ef1e4c63ac88f0f5531ce4b180cb13a52f865f08bfd0732304a638c05f0bce07f2637c3c300860f5c54484cf149131b637285cf0e1131ae2bf857d0ea214fc24b4c69898a145c2834c6782f206da632cc4f037e06060c0802c8867179c0ff442d886613d42164c63878e136c2ed83ee8c6b18dc31a854498c305ec0be802c98bf20dc308c8891045183e308858b0c1d31760c080a898b7222441b4c59888e127a3a6c5070e9a1512090c349024205b262bc3f7087e128424c4c5587ee129c24c4c53895a155c2c141718f56223c3d1416782e213e40b34c518bca18a43414c4f827a05fc0df46678b9e187a32cc6590cce16da626c65b0cd216da625c089085d310e1bf8c42989315a428585490ae9311e0bc81b8988b152c2bb4c43826606aa620ca87150a1a8c5354c3f8ad2144c2bc4c3d8a9630ee2b485718a2615c204dc09b013e151261cc1d103cd) (q (ReplayFast.packedGroup 6 0x2a2c0058a85042e29840e885c9007e07ac3dd887d10ae1af42f387bd10c221dc3c587b711021f0c37b8653147e1de4058844b056e19ca3bcc21714c207443bc4653899e1df2005c21714c207442e4803f03d61eec43e88570bce1ef443088770f72220c42589e70e561bdc26684cf14fe194c0058a3f00a20fbc22584710ca2026c3138a670fe70954128400b842e29840e8803f03d61eec43e85e70f161edc44088430f861fcc00580070b2e190c05847f38bce085c53081d103f9194e30586530802112c1f3477f8d421dfa35ec21714c2172434f86bd0d921fca426ca3f191a299a3f9ca87150a1cac3bf47ef8786133c1ea44db81261fca12fc25f044a213453387ef09b61edc44087cd0fe6024c522829f0fc121365418a6b04be0a5c1498a8714f61a9416b8a7509b60e6c402c7b913d20ad23f9c21714c207441258629069a3244543425f84be22043db84da8fdf0b5c53a4195807e00ec5248195147d136e10b8a610fba0b74544402f8baa085c530802f008600fc01d8a7f149228fc1e384db19611f760e885c903c9097e53281df0f860b6c16b82dd149229d4544825f14ce0d3453d878995161d2c54385eb0c5232b23beca7f00a232d212fc21714c2074453a803f03c61eec43e88570b92097c31c863319561e2212fc21714c207445358a75007e078c3dd887d0fe61e2c3dc88830fb21f7451f80e5148a028c128877d04fa0a7453d8a87073617ac15a81fd0d4a001c54185cd04bd1f7610b8a6103a229ac01f81e30f7621f43f988570b9202741288261150a1cac3c4829b14f60e6c1b34789950a2a1c620877f8c4619323becc8b14d51de600381fc84bf085c530803f053209441308a7b04be28fc53a839b06ce02c415a872908961dce34f866e8ee300ec1904621869a29d2202c7b7042e298401d821714c20c860e881e2861700ec16fc1d10b7e07aa118c05518c5085e11888b914ce0c843148a870b1e085c539862114ea0b7c537840506163242310c8b914ce18843f0474f8efe21ea310c2311172299c190862905422a1a240c6a705690c86118821b15060c842f28a8709023242190c32114ea0b7c3108a6e880b22e453381d505ee0be45248a8901f21b743ee84048c4308c410d8a831172299c0ea82f705f2292454486dd0b7610143b887cd1086092c0078596880b08c410d8a830b762124438860d0dea100440243218462086c541821714e61014535839f06420b9c54485bb090229ec3108a870d4a0ad430487db0d6321f44264621854208c2240c8b90efa299a190c8b9192508c611882d914de08c445c8a6706a20bac53a42319172299453381d514e618841188a6f061a07ec3e287730fbe279445c8a6703aa0bdc52480f9059a1b7465742319172299c118877d14f508c62028a7314d61de431088b914ca299c16f8a7505ce2a241188a850c4e1cac2408cac8463101412285d3046218b435881ed0ce21d3c339856305be1d2c39e423183da188420282450ba629cc11888b914ca299c53589e7150e18a442f82df195a1dc43c4879b0fae1fbc15a8c7b188207bc17282e714922a241908cb5018225a42b2847309c532b60ea87c30f9a07f4439c0070495217e2028a6b0ef30e7c3bc4777873e0ad234ac6950b6d188653285eb150e22e4533877d15161d2c53d44818ee21fbc1b34231890208c46564481890208c453781ed004a22e42028a6514ce075453982450ba60b7c1738a75151218843e687710fde21243bb858b0bd62a1c42f8a4500c207e4184840514d60e7c0ec83670e560b5454285ab1971217e45c8a67054a1f861a68a7a8eef10145358a73046229bc00a824505be29d41cf88b90c421f343b887d7056a1fbc3cd878905ca2924173848114ca299c0ea81fb18f20c3c5228a7b01320a941908c408c43120404688b914ca299c0ea824b0efa163c3148a7b18f221ca240c23114de07b404680151172101453381d514d61f0c3e287710ee61e243cd87ef109221c43e7824b0b1a164c3108627150a176416c82e505be0b9c5398245149229d4544839f19720c8465a86f68463023445c8a6514ce075411887c50ee61f3c3ef824b06a2164c53a82f705d6292453980f9061a0b32118c08d090222e42028a6514ce075453581fb18f20c3418a8a4514e629ec11882a515062a1c352862904961f3c3b9885f0d01120645c8a6514ce07542c785910bce092c54187cf0fa208c43b9877714e61f143f0830d090207e265bc7d10f8e31e2655c72b150931ee6638a588edf1dbc00848b9880a29ac45c8a7318f60e7c1ce8a7514f60bdc17c82df14922a2453780f90dba075c65b8a65061a0b343ef87730f8a32ac0fd4cb7917229cc2028a6b18f60e741498a7a98f731ec53d8cb7080a29ac66581d318f629ec45c8a73080a29ac14d8299148a328c3e187710fae0ad465f8c4098f722e45398cc90ee21f0c63d8cbb14c931ee10d8a83197a07b42028a6b052a31ec6608a850d4e25fa63dca3f080a31ec5354cbd880a29ac6658cc90ee21f0c65e88b914e610143198639150e1b5410d8a6503a60c3c2f581fa999333242028a6b199702740518c7c99931f5c2028a6b197e32f431c8c41056932f60f68cbc997f07b465f4cc787522a2a651ccbb00c229ec65581fc917322e431c8cc69173085c53281d304622a0c2028a6b150e) (ReplayFast.packedGroup 6 0x17fe3d985ff074521de26284e090eb04cc17048738a9a15a441a857689bb131426e485f8ace0dd439e484d907e20f2411c11d09c120360b881508fe704b417047e7872a1f8634787568fbf0e543a947cf987e20d444787ab05c11f0e17087ab111e1fdc3e147cd89ce15d23e1c36507451eee34986990b6d1e96376877c8f131a3c3a8477f906e2224443877d8e320d94397468b8ace1cfa344c6890d1616da3bcc88f10690e161c2814303711cee0e5855b033d1ce662483a10c4320f42ffc83f0ffd17f608d819e89b704740cf4465911e1fdc1d044058232044c016431587ee10c2171c889110d0b862b6837d02ea06aa138c4bf0a161354135cc5f1891097e41188890f49097609b816a8487316c44342178e321cba100c0cb01e107ee3d5888f0fed07ae09d87130651079e02181e683c715741ec84de833317fc2fe850680171c4c3a94005849e16da001c1e314f6000c537835b14ce002c14a8005033231f453541e98b9a19ca0ccc1e314f6000c537835b14ce07741a58a7504ba279c0cc400b83c629ec0018a6f06b6299c10b8a6103a2299418a81e9148a0a7454385eb001607ea0f4c21714c229940018a6f03c629ec18a81d100c2002c0fc402f83ba027412e8250800b078c53d800314de085c53081d1005e2a242e486dd06b6299c141827f050a29145328a8700c20c542f582010f861f1444088830f6e1f7c166800503d100be0f588830f7200ba0f5c7c503d629cc177824283d7078c53d800314de11940f5424394ea000c53781e30e7507ae1ad8a6683c7085c53081d103c6299414982a1053e299c5438a4508e21f4443e87bb005d078e0f1824314cd078e0018a6f05362a1c2f58cc3001707ac3e14003842e29840e8800b14e600bc3db88810f86000c53281e314f6097c53382991946291212fc1e314f6000c5328243805e1edc440878883c7000c532802f0f6e22043e687c3001629cc10b8a6103a20c3c65d81fb03f2299c2c78872820301340164003800629ec01787b711021f3410b8a6103a20a4c150829f0c42299a001c02f0f6e22043e6821714c2040453581d1000628fc0728a4505460a545438a670c520b82001c10114d6002c539839d005e1edc3dc87bf1102220c41987cd0fb2203415a81e314ce090c52282a30005090e01787b711021f3452c84db032229d20f1c10103be0a5c620800f8c660274130825080071a7c535821714c207445438c410c520d34352824b14ea2a0c5458003001e02442fb85cd0e7228fc30f82710802112c2398a7f0b960f4a080c1010502299c10b8a61050e0a341358a64832b33143dd410194f6002c539810114ea00bc3db88810f860d340f14101842e298453d825f150616fc0058243032a1edc44087cd02022a1410b8a6103a209fc1448a67148a189c31d42e18122092a080c21714c229ec12f8a830b7e06543dd887d0f16002c121810104fe299c1708a3f0076024454586c90e721f9c33a42e1842e298453d825f150616fc0ca87bf1066203408082e305c22a2c4f386c90e7219d420281890c5e0c720cac21714c207440ca425f801629cc1108a65061e1df453a8779042e29840e881fb03f217ac030825e8efb002c539802f0f6e22043e1834d1976299a3bcc7c311021edc10b8a6103a20b8c1708a891492172464141eb91021edc0174195832a07a20f1c46514cd0406080800b14e6085c53081d103c607ac53341e3842e29843bc81e314c91de653a82870fc118865438a4508e318a431d402f842e29840e8802e820311c40808a6683c7078c146826b948a09a603081d104d207f42c5858f03ca118c31d426983a21f0c3e2888111061edc3e781e50b1a18ea0f1ca7b02021882017c1e50fba078c2e28a89005e2a12080c21714c207441358269150a040451f46bd80de141a329c4f509ee31aa31dc093049511d63cf88610f7911c60058a73042e29840e881eb84ae09545428a3f0b8a00ec0f587b711021f0c232c27f0502299465d8a7a88c7327c3db4405842e298454485c90ce219d42eb844b18de29fa1f7c83310190c7e42a87b6863b119423a854484bf2a1c1488a448203189c04888750809005e23185448017085c53082dd1512172416d8a49007e0b5c53a825f03be07440f587b711021f0c0058653002e0b54184831d063e29ec532834d14ce02743f9863905062a1c52285eb00c2080200bc21714c207442e4803f03d61ef4430879f03be03d4080810f0056005c01289e7099a133c53f83ef0d7a299a1f7c2550fe632042cd863b07de11c42a246bd899e29fc10b8a6103a2172401f81eb0f7621f442b86bd0ba2175c5418a850e561dfc1a68a87051e29ea35ec4cf14fe13340158017042e29842e483ef196a112c542872b0c4e1942329ca3f05b62924005821714c2074416e8a890b9200fc0f587bd10c21e7c12f81df046e087419e8a8314ca0b5400b802b01ea043c2678a7f099a179c10b8a6103a2172401f81eb0f7621f43c587b91106212c3db88810f861de4058844b07d21004306400b842e29840e882dd1512172416d8a49007e07ac3dd887d0f16215c16b8a7504be077c2ce85ab0b621b6c3748237043a2a0c5328a8b0d7a002c54286530e5219bc338844b04ae09b4426465383be097c16d8a4905ae29d416e8a890b3a16ac2d886db0dd208dc541821d14ca))) (q (ReplayFast.packedGroup 6 0xfb26b2c3f30909358e0df8d6181a603640164d5f8aca3576630819e9a870dd46a14d5b840a01d2636c2fd18da0c1a6acc81f1075355e27784869aab0e046a9c17519c9338609c8ce08a5b122c24484ef0a5a06a26a8c62d0ce5353e035823e9a9b21246a5c82f0d013526280849e9a331c7c3ad8d189a8f1d7439e4d458d3a127a6a1c71f0e81350602883ea90071344401872c9a2b27a468a4d3f8ab6068269ec505037134ee259855b0a3a1612677c14319dd34e61f980cb1a2a204c2074d3785ea0bbc0cf4d3589de054a699c3750e3e1cf2105c20b0e2a1802698c04b011534be38983930eb11f7e38f87de9a5b019c0454843825a032c4214d2b903e1ec226ac6ed09a934a624987589a4f146409381e29a4b0cf444441ef83de022a691c04b008a11ea690c70f05a21baa68fc09b0181347628b84e09a371d7438f8d198e260e443a948478a2e211a68bc04701150b3e2d28708827f04fc1674d158f5e20744214d1382ea333a688cc810ea1343e02280c1003a022a24ac635092a1122686c51909c1342e38f85449a130dd43a04d07816a00b2682c7130a0d340e1f9848690571824415884a9a03012c1f44cff8baa19c2422c145108933f664e85d70bb61d0262fcc4918be134267dc83518ea06a267cc5430eb1324e2ad8c9299ef04f40164cf5870206aa679c077029d0b3e167810299e3176c1f54cef872606e2676c55b0b0933ae21b848699d314b42434cd7827a040a642c4e30a8e0c1a622c355102d25a638f8754905b1dec416488f8ba20faa444c20306591e0e10487829107080c12248818ede1e6a43fc15313d220e4166487d835221be63a8835059921ae38f8750890b10dc24248638c06091a430c203064907c60f881ef19392176023804b09bd21460368506908f15542c14845827e00b2421c56b19ad20fe2b48c44906715a44b447cd8ad21f32138c54904e1206e254881a83cf172c0f3463b83a618ea2bcc1d11909048628d8120835b15b40d641f983a607e2166c5690af1075e0eb82cc83fb074c0fe424b83aa092a1e9c3c307a50f561e183d487af0f0c1eb41e583a20792243c56b090d134625f84d08aef15a42bb41b18ada06c20d4c56d035106be2b681ae891715ac24544858ad61212244c56b091120a641f88288f2f20fc3cb401190fa0042415c8831055201e44188068f73220c3dc479590d61e52278c87f09e11dd644487749033222440c46df911e1b7a40bc88f102d1fae44787ea8feb1fd443148318fea2142407c7f5101d10f6419843c8f0f20cc3c3479f90c21e7a2cbc8810b2d1dbe440876e905f220442e479191021e4236fc86f0dbd165e4218596905b211c2cb482b908a165a297c82f0a5d20a6418852e902f20ac2974775905a14ba278c82909e110f640b843c80231dd40084ce78bce07fe0e981fe99cb04cc0d5c56d0355338e0bc81c1026e06e2621c56d188532660e58c9890f7070c43d447183aa11c21f3c3c707cd0fb61e383ec8dd7132437541038996040a271c4c509c5137e26284de88930f2c22443e9878e0fa21f5c3c707d509460ee825085ab077c16a4cd38a3a334a1c2c1c3070932ae1c38caa801f07740074c538a3a314a670c02d080a04d40b44cdf809611e266ec01501c1336e0bc8393028606fa66cc3cf0815335e0d4852d090d335621b84568ae3144c2b4857102a51e9e2898cd5189105362b4814d0ae31e9c43f88390ae133563c088408e871d0c32a873e89c31584262812709c1195632a8c808e87197c381874299a7155c25685849007200c44545758ad215d2668c557094611da667c56d025a06aa666c7230e4216da665c5430e81204e43f881299931e9c43f87fb074132fe2ac8cbe8f131d6c38f878899731c7c1ca8cb8998f0e443ac48238a36208a005c39300153316055845a99870e540dc44d3897e134a64bc56d192d33063168c8094c30fcc207477b802220cc3bd48258ada2982411c7051045135625f810509a9206e1fb88b8900720fc412479990061e620aac88f103505360aa84e7029932fe3b38c6a997b27a43fd41e3898a078a65dc84110020e9a65cc75b196b1a3c3aa486990d621a2411c4c50abe208a0f5c33f03d507ee1be812d074207ec17049e585c61fe2094c12913c932c62af8740995f150423f4cad8d1e1db2193c0bb03450c961928505064d32ae3898c418ebe3102270c70509c1328e1b283a09933147c532c13b067e299264bc1ab03f60e92649cc61033932462628c988fdb22243f64c8b897e0f3c26847e3911e1f8a26dc56109b5320e3498c80904f223c41384f099031c3438885b688cb0dfc232887498fb18841d24c7b898a325a637c4c5023a146c2704c6b89661eae28e858288cb1eac1b284649003200c4004c638236316e2b38375033d207e435881e98831c7c3a94a8980f6054a543c7050abe1cf2541c34702cd29fe21f849694f71d74539c5590b0d0e160bc838494df026c0164a6782860e3c6234a65823605aa41ec5570962160a3fbc07b029d1f363fb87ff111e20fc3d5883d0f9a06aa530c571025a21040d587b590061ed2524c5430e7928fe0a8883913d321fc3d349e78ab621da4f2c117005925a63fb87ff111e20fc3d5883d035614a42ba48b98d1a125a443c38d0372150c3a9487b871a311a3bcc7790f551ece39387250b6d) (q (ReplayFast.packedGroup 6 0x16fc0f2443d89821b7a1e2c3c5087937f62ab8dfc83cf07440f34e298a2e39aa443c1cb1c51071e0e388869d2f17fc0d64447893a126c1ff84469d2b05e40e0819e9d271d8c1dc4e9198ea15b438c82e102ea13ac40b44958a8a029424a425d83820972747c30705fa1b943844e8d878e3a2e2b08e89824e137a743c3651b8538061c58e009d0b159c0d04e83868e0eda740c2e30e592a1e2b08a8699a30f1c1e58cd08aab145c2aa84dc9cff0f1c5434e7d8a1a2392612c11b0335308e6118bbd0d463092625c521078e0f2430e8c4a9ceb131c1e487131ce92a1e28d8a869cf71c7c1e584c70ace05e42a24e798a9610dc6db8c4891730f2c1e488b89cef158426f4e758276141a739c27307e122fe45f81aa9ce3095c3394e6f83da0b0c1234e6d9c2e19bc31787509cd7155426f4e298ab638a2734c86f035d32ce02885d7196531c60e98c709ccf074c01a85bf18e20c7c61c4e65843e0cb223ac4750215398e7308c388e9f1d3c3e04e618f0e1efa72fc5a7042200b272ec06b00ce0aaa45dc24d1175396e127827488c711c42318c38995332a40eb4e598c4e092a6d1c6291b45395e311864e9cab07b41394e53863e38fa728c207047d31161a98c449c9f017c71d4e4d861e329a725c0930495392602f81fe9c8f11b46e34e458c52092a6e9c5bf0d4a17946e981e49c871a94720c5e50c1538fe0308e3a9c7b01840fe4e3b8bd607f271cc69f1c2d38de32e85b69c6b0cf445b4e33880212d2718c0610bce07f2717c8310f9538b603380e09c57118c1254e298a3e161a713c035187138962e28e211912193a711c5e50b7e374c710c03b1871387e20f85469c3b162c2c7864e9c3702441254e198392066a70bc62d0cdd385621285d100960fb2709c5111bc9384628882cc9c1f159405f81a29c1b012c2e8842507d52d8631985d904b619ca5aecb6116561a9c5ae4a87823a137a3afc71f06de1d7c5434e0b90d220ea704c4010c3d0c8e2eb85db0645381e07e82d48d171c7c3454e01857a3802702c02100463202700c75f06de3802701c2c307712e761a88b9c9c030d141dc4dff8f3221026fec4a30b0537ee2aa85170b0d37e6214823b085537660e18dd89bef14942ba4df589ee1f9a6f9c7550eae1c443d940db8a9615d206ac0db01aa00b26f8c0e7159937be14a82409bdb12d436cc6d909261b4a6f5c1db03b209026f4c05300ae137a6f3cc810b6e1a643a84db79b6e20da6f2c54d0ae9378e0738ada9bc3081c3004447888e00b20f1c51903c5377e31884489bbb040c01643bd8ec60e341de4ddb809a014426f4dd982f206820c0c13d037a06ec0a08180834b32043ab419b833614dc0d24dd78f66320e3a98c830ea936562548d949bab2f140748aba9ba7182c41887c096232c7458f83511621374627c8503085d373e45f8ce49b9b16fc61c8cd7863e07f20bfc17f19ad04f609e8c469b9705e40cf4dc98f0e213a6e3c4930971371621b84888cc7198c39f4db18a7e1d5269ec12f1b6133de0a08cf6910f1d9469e858709ee13e44434d3d8a6e14d41c68d3d071a1d4a6d5c5571b55370e32487190e6137061e78b4e891705ec22485448363122c0d848299052222a6dfcc870f15051e07d8146901b04b44068cce9b7b015464e45f38bea17cc2834db99b7212626ddc9270a26275a6dcc2a5092d36de40c845a9b6b128423c436783aa079a0cac19506cd36ce51f8c3c82a304bc0a84db1825a24f26d7c4ab0b1136b6161827c9b5712c42c44da98a3a161a549ca93148603a45604da7864a0b9411e4cc1998210a26d2c85b0c9d368e64f824a82e305c46aa4da185c61eb26cfc0150115220e15e88829b3b028c0164d9b8b8e20b26ccc0df093d365e14b87589b2b1a4436b4d538e261f82245cd2b091533060258c9c98830f2c2a245dd8bba1c2247fc8410f3203c245fc77918910fc64b581cd07e225f245ec38b0d3a1d5a458c505037d0fc61f888ff1162240a45dc20d005922c64b588b1061225e442188bb117e25bc61f812d00f620d441c87a718ea27a40a78109020e05d40d48335818a031c3bd87e9066922c64b58c3f106a31d4421896702ea0e0466743f187e222c44b548b7840608fa45ac14f00ee08f2459c6150c3616da458c8b1116e22d462048b1917a22cc4588c40917b312441a8c75117a210a620c38b188122f665588c1117a259c62083791aa531066ca836f0e3e1d7c2b3873f0baa310466087549b2b1d7c38f856706de1cf26c9c5d50c5a16da1f8c97913020fc44814d918d3a0aba6c7c83518ea355267ac133189220d463a817519e90fc61f8897c9b1b00546c5c565016a32521f8c96b108604b4624883502aa31d42b48551097e0fc438c81750352205c06180cb086a35144ba4d8981d606a405581730345210e0e1893487e30fc41fb884312e9361e06580ea92ef032c0d448ff91fe23f4289897691ff143c28588fe9b0b30e434bc80f0f811a5634b86949b07175c1f54d7b8ea21d4c33d83791af6122a60fc3cf183d360628f8a7a9a07032c6814d7f802603826bec719102d35ee41087b5035935e61a4816a9aaf355c0d44d77909a15d26bac34902cd35ce6a081a29ae30fdc24b4d6f80fe04e40b4452b8a56116a32fc88b109a15da32ac65f0ca935b621b88169ad713dc28281689ad301441f44d678bb6) (ReplayFast.packedGroup 6 0x102a7d5c5d70baa13727d4c8210f6a06a27d3c38110493e9608d836b1c31337e2b2854119be31827d1c54103411af603986bc9f431bfc69048258a9a20927cfc33d1f15341e033802c9927341c6494f9d825a04cc486411f810a047c0b34f9b88d235a2437c86f1aa93e66165835c9e9b3d340d643e58e0e0f94271477f8efe37927cbc0bf06e2066a480c37112013e5640083a29f270acc1d14f918b9630e277ac3911de93e3e04d84488bff0acc1d241ab8bfe06aa7c6c7bb198d3e2e101871307220cb27c4c3d9150d3e1e27d85448e5f0d9438c89e50e5d3e1615980cb1d2d3e0e11d8b509f0314a42ba4f7f8aca02fc0d04f7d8cca02fc23e4f7b8fea1f027bcc68f198d3dde34e8cc69eeb04b40d44f738d221b4a7b8cea503353c361a48f0c9e6f3cdc6404f6f86ea3c327b6caad14da038c5694ec3819610dc7614f6b84b23bda7b4c5d707cd198e1bb86629ecf154c3be4f658e061bf42db4f63886e3c4a7b0cc9712d53d7e10182409ebb14742538582998b09d4139863f19893b0e76181ae9e9f1c4c1c88f4e9eb718f42244f5985660e9a063c0c70edd13ae06584370aa615b40ba837d0e3206b47a487ad09d61dd2346c55b0d193d5e1e68e889a0710dc68149e78a2e279a7aac51d07ee129c2154eaf9d5e014421545278156149a660c1ed12d50c5625383f70a3a330418a4cc78e26331a7a9c71307221f827a8c0b310893d3e3b087e09e9b31dc0774f4b820a33ca76fc2b71dbd2e6e15b8b9a8d1b1d8434684ab1b5e194c2c14eb984060afc75c4f498ada10dc0658ec5035213a47a3c7750f593d1638983910ead3d0e2e6861e9e8310dc7534f3f8e8234846264b9b84062e6a79ec1271e6d3cb629a8f2c8f130c1c2ea8e8e8e871c7c3ad87430f113cee2a081a29e731c0c37e87ba9e6f1c1c63d4f358e0219a43a046638e3e1d6c3314f3387de0f52798c17d0a893cbe21b8155102e13a42424f2d8a86068a795c539093d3c662cc8f189e53167c2d3861e8b5316842d481db03b2187c11f4f178a06316a77fc49f0d7612623b4c293047d14be1a28f1686df0af41b744f189e214ba1b7c1cd06de1da41df4d7382f60b5238ac56109c6324477f8d728e1f1c543878c4c9e4f15841b5812719093c9606e80749e4707343b28dfa90bb107c42e83ea9e43061c2a242518c660942333c1d903ba09ca22ec2471166199a22cc4590a4a1172333c247047a17dc333436182ea1c641b040a5814a1122447c41d111d36b60f68dac876f0af41db4f1f8086172c6c283d49e3b18cc3374f1b8b9a187c78cc5a30cdd37c652f8df1165d3c5e16183be9e2b08141204f138196121a788c59b0b561c22787c2670ce93c360f683069deb04fc3898ef49e17095477b4f098bb63c1e0288c9c9dfb3bf47784977825a25da765c56105e63b2a782c7130ead3c0e13686749e0336843964eff8baa175c2714efd8b3a16ac3374efb870e3be615c83b6911315b4444481b8ec6206a77bc09d01813bd63c1802c9de71584765cc911d953bc62ea870890371a3440d4eef87162faa776c3ff093d3bae38f873e9dd315842a24ee781ba00b26cac56109c5344636986910969206e40d8d950a7e111430b8d109dcb09d40604ee38c060d02749c2c7070e3a4a735c6570b6d353e73581ed1a9e022a09fc17b027d22ee15788bb05593b8630e8edf83da38d26a9c3870ec6354a1ddc33107160eea76ec13710f53b261ba8ec89ac70e4c6b14db3825e36ca738c179188e06ec04c8e709af7032c6bd4edb9b1e30f276cc37112d52a0e0e4811b15053b5e2eb8dbc9ccb0f3c60e4c5f9cca0eda0b4c11b02d1136e1e78c5e82d3146c75584db02d2318276ac69d0eb214fc769c49b093e0fdc25e4ecf8a8a18d47674ed1879a138a767c69d08913b361018da6990b21dc28c8c849b23080c15e8d909d97151c2714d7983b20bf2441c51b1af10d061a088829b1304b4082814b1b113b262b381270e0a32126aeceb706e2357275acd691d6a0fa2763c36503f527964f283a2862b147425383149d8b10dc06581a91d8734ac2434ec197be2f226f3c9e5074d325e1b8855b0eba1c7c39f885f0cb619a437e8de6965b2f34596858117852f8e0ba837d192d2f7e5948581177d2ce65ef8b388a572f8c5a145278a4e14aa75fcb1f176616045d74be3981216045fc4bdf97c616045ef4e898ab6145c7444ebd88aa2ee275dc6130c321eca75cc68f07220aba74fc11b1d3d3ade05c83711d6b048c0cd4bcf82fa02cc0d04b9b867a07b411e4b9197222e6c5e9835117cd2e465e78b9506962e425e7c35b069a2f3a245c0250996122a759c28b050e1d62758ca870a3633c46bc4ce189f233820b5c4f309fe05aa5f4c1df03b60caa579caf317ca133c5f44eaf886210ac756c5d119393aae08d8a870ac2146c6bc85db07d621746ed816705de066a752c17d02f6046c1a48167008a3a92754c17b03be0b542d88c609d4f12fc2a78774911305d46be434387221c4c09d834311113a960c480c103da3a8e18382fd0dca0b52750c0d718b105a609c808102d13a7e0448d749af3047463d4c5b823635e23efca7309ee1f7a080c37518b6045408081a09d3b049c0cf4e9b8a3a129c2c24e998ab6145c09388769ce3050407d802c9b87154c6e14e6f8c6639c2735c3451cdd397e0ed8e5e8dbf)))) (q (q (ReplayFast.packedGroup 6 0x2de05b80bd005939c606d88bf106932de65b863a9017171c4054e4b8c4e392a43cc5c5007e39c42bc480b899e1fbc40586f88dbb1b7407c8878962b2c5c59e834b06b62c52743c5d11e0d2c5e1a58351162d39c63df84cf1e65394e7298c389c9300fc6ff4e25965e2b340728aa29bff171461c87b7193e189c31d4dd98d46395a6dbc6e10dce0c126d7c6dd03ad369e2e4803f1871273e18689ce8fab1f2c3ea8d9183fa001c1254d8b866614a20a8c33302a12a2628a8a889b130db405f8dd89adb050c06f8d4982f206fa6a3c44b099a0f3c75a8a569a4f1d9c6d74d23824602e40d14d1982ea06aa67cc0f9021532ee53c840717e932d63dc81e6888b111424f4c378d4a1a9c61b4ca388aa3892639c4370c9236dc2bb4c57907e31066ff80ee939f21543d48e490b22075a470cbc50d4a309a252c565087e12947be48df831639c2403c5bd18e20f4c40387c491bb139c277840e91031c7c2ac8d46821b220408648bf8ad6152c6b6487d8e261d623efc1c51a7506be41a81ae8eab156c0e685868ea7071462345dd806216e422a852d880e0f4a294c37b19450f6e1598cbb0aed0c062ee8300835b05d41be81ac876b03747ed43b38f663e320d7c1af035a139c7c043ad8a9a15da15ec0cb18ea055467483790a5a1d5a0f5c2bd075a07ac62489cf1f1238444db41eb857a0ecc2b7883518ea35544c98d1903d50ece15e83ad13aa15342bb883518ea35541a18992875b0ca415e81c906fa0e041a18988865333a441a8528857b15bc0d381cf1c02078c492856f034e073c49782bd065214fc3928727075a225c44a856f07161f843ab87bb07b6240a1d6c175112e225427b87131902242c0998381117e3cf4493432983c624bc2b781a7039e15341c587530e263f841c0890a857b15340f18925019605d444b88950ade069c0e783b5075a0ea41d985771fc220d41c08c75121606a4389812b12063f94194832d0e8e08346c582bc83c715bc0d38149039e38040f146998eba1f7a268c38b19690d0628584d0866b0cf46d341ef8aa63a1a0f1c513025a05d40f781e318ae030c43e41e383de078c19a8c75106a30ec6938fd8866b05d4096856f1aaa344c0d48d2306f2032c47188df13261c4c3a987570a7e1c9439386990b6e0f6c4ba41e383de05d4289812d034e15bc0e7839707520ed43b183ad187e20d441c883b18ea27a44348d550352030c0658c7311c6237c46e88e1132625d415e867b0682053c08281e3066a273a1a0c07701ce3b8c35642bd998e0abc29f87250e4e083c7c585b683df144c09681a70ade073c67c81ef057a1ebc63a89e9106a30ec2a68fd911de26fc03d814f020a0e2c34e87550eae1c9c62042bd887e05d40968d1303520de40618d4883df05d4289812d0682355468981a91a460de406180cb136e21fc19882bd03dd0d0663a8835068226dc70989d4868331d441a8513068230ec2a689be9a4705d46aa81a901963d4c4c94cf982ea04b40d3856f039e0ea41d983b50ec63cfc41a8c751aaa06a406180cb03de0eb41d48f3f107227a46c8843f0a26263403d869d029e127c08289670a0233e470741ef8ade12ec4db899300f61c4c0018783040607bc04582af0be23d0c6914d498d3a34ae6a48756916f1b5c23386d2903f14441a0c0cb103d07be1c182bd116e0d043c181ee866b144c096883913d215943d3814f1b12041c0848334818f0314063452981963f8416685290a4a13940d68d2b1e2512260658fa909113f960658fe10aee0de441a875918ea0554296c67b0a593e567ca8840903f0fcc40f4fe38cca11fa7f0c57719d220d27efc69b093d28fe51f82cc9fbb0f2c1e3847e952b2a540748ad0999f21346f247a38f4627a463a8839199d3f6e21f8eec9fb315342a489da996b1d8c65a4ccf987614a46674d89825a21043cc883913d220d463a8d8902a533a60aa8c75019606bc0d684ef19d13f5e2898de49e7f0b342bb85130a9a24ba6e8c0891ba13ce631082cc9e6f1c7c6638f390d323cfa77ac4cb05a933f60288cfc9ba314846e8816c988313dc7468f368d2704e40b643db8aca02fc335847d08fe0f6c25d46598cda09ea0f5c33f0e2604ec5f483750e3e15941c88cc70d261a7462081eb0d3215040c282d10cb20f1c73a84790a4212ea32cc5b70e061962620c33f0e2604ec5f4811b0aca068c05a80bb1dea131c62045dd8bba0bf26bcc1df1af13f5621f849a9fa70dc43828cca9fa31c642a68de504861cc2268c54909a13f3e26584c905a93e1e21f8d449dcf10fc7c3849e90ff01ec43f40d781ae3b9a7e5c5651f95332e2b2866d1996383a7e6c67b0d553f2e2a0818508fd3f2628080749f8f201c425413f822a04fa793c3871b210cee19d8f269b1336240a74f8b8aca02fc335827d0bbe11fa66fccdf034539ce1988f8a9b1707241cb80e1052a005401480b51b160b940938e729bef07d413e481f8f6231d440f88351bee121a7e2c69d1e09355e21b80cb1aad3cee79d84789f8714fc6634eb387223acc196411f8692047a537c4ff027229ba7e0c381130d3efe2eb8c9c9f7b00d47ddc5c518713ee62e281e49f6f1f341d14fb58fea1f2a242c3f31c2220d40aa84849aef35dc3ff46599a4219643a04fb38f7230e27d8cb590e962d22459c2d111653ebe1bb8bce99631c146584fad87e6) (q (ReplayFast.packedGroup 6 0x7b43db81e5056e2db258bc36506e2300a457c8ed078e0f2c47488d511e2384c38c83650a9a20dc17181ef0e62236c31f855d097611da414c7190ad610dc414473b86662a220d8c8d5035e233c012801b0046022c0d881c514ce0e5444b807b14aa0dec46541b1804a238c46b8e7d112e22ac3f987b10f2a04b40ba837d00f6032c0d88d3901e21a9447641af91c600a401181af11aa22640708025112e235c73e801b0046009404583c7115619f403d812d019612c439d8d3891331d8444c468591b623c427588aa8cfb0fcc46d867f115506be46a88e9162e238c22588cf096a144406d883502aa359433d8839102620dc171854b086e0fcc599867d0e320d94398863f118206bc16286d50c063ccc342807b112d19f600d80231e2622bc799808b0cfa000a599ce7b035d2c5e46d88bf917e230251ac1271b2906be47488ab11aa0df40d749778a323a3246bc5171d1922fe2b283c7079602fc7f148999bea3df233fc175025a3b1226dc50b09b519f644c807b11ad130e59e8b17166513060ba8976819f0db470140cd8c9231d42a687190ad605d40d480cd019e22fc7978c730982130c51a867d0cfe00f46cd4e038716380a6d6c553191304b47a44b3986fe2ce21b4c3691b59298639b866e8d0f14ec28346858a222982326c6230b8a19346448e268b1f1a142c786869c3719847354d818ab2160a6b4c5bb080e1fba693c6271c3532f62b281a09677039456d476781ca28f20cecd691fde0672050c9810d3202821c4c4f907121d4a0e5c3331205028605081cd126a02843b3898103962cec4b3890312d632f44bf8cbf12dd32f6099833302e22a2259dc96b05662cec4b34c5f997a2a2259dc13312060dbe1998be2814326046c089810ece240c3aa807b0eba297c050896712fe0dbc59d8345046a317c4b5436f86620ccc1b7896a8ecf346c4c040a18eaa10042ac87671a4e36ac03d8a5f057e343c712806701423a92733cd1512e91c8637e87209a7716045da4b3982ea373a12ec561023a220c28d81c102f234dc12e4b0d8e263aca582cff51c9d29ee1c3830386d60c0a414c8291b85279609b89e48eab00944b789031a7614743aa8a7b1302334c2ad8e9b12e625ac159869f0cea1924760896b160a299c4ba84eb12692c164b58b0516720ccc4b34b05846e08a410e823516b62c145868e6714b50c7e18f8c709feb0c7c7134d3b9a7625fa3aac96f0a3a1d943aa47f78a2a1fda782c3931e09345606583f3025a34545444ce98042009c0708fe0903f109c25e41af8196207c67481ae8a5b00dc2964ff3870e0cb27f8c11b06d635e2406c17510193fbe02a83e89fdb04bc54446b78c5a1adc339488f88d2223a78bc14b006601f2717c5e50c163c5c4244d1f8bce182c7178c78802f014400b8d1e83ab0754049805d0edd3fae41786828fdf01043f749cf81f2273a7f4c85510e13e0620f8ee701153dc62678b4e992301441f58c91193907a636281e88e8f179c3a34d838096360a6e4c60d1b9201f278bc85518e13bce0938ef28e471004045409b8cea19cc2b3872301351b7626780410db9318e0bc8c629dcf3ac41f44eab8d2e079a752cd17011601140ce4e9f99ee141a6d8c11d0a3605b2331c5670cc534860e0813701be319a390c7211a4134ae6d88d2a9b230da477c4d898aae128c23c4d6f8abe151268cc1310b8133b6620857699c31a747c04c9980f603ca631c1c118c5324e1ba888098b7049c63d46378c6e1122570c175104929be2b28d8882df33840b74a658aca3e8c23f432583be076c192452d8b7a14b2522c5eb0c52364231dc855193e31e42c7863a93cb0704633474783fa38bc304473b948a101c57045a98b9a19ba28fc5651dcd115e1ca80df0eb214fc2a1849f0a0606fa204cd61053204f2181c1c914c900960e5855b004a00bc64c811b1e660c0c22b840906c6066c752819e88af147c0e58c5a8813072c799811b0ab604e420488a91156357449a44098256009401782b106010c0e08d8c9903960ac428f8c5b023e35d41a48d6f025604d41158ea306c60c0445488ab19250c061be8d1883130df44f2416b88ae1a84204402f8396326408d802f06e23e5c7b8873a805f00bc4434025910e1d8428f81cb0ab6046c012819d03360dc41a48e9f023e35bc2d488c118c1009608d851f039635bc012402f8eca25aa012c51f0396221c676855b0ec2009408d8c9914f60d2474f8c5b023e35d40b585a9026a3aac0168a870b3e16c42d683cb0e120b54180802f0606062410c85450e921d1c15440259d3e026405a8029004e009400a84b71e2e31643a38a6f18b535d608d8d74953b2a740718a4e8c6b1d1c04d86350a89323e64780b09fcf3e3c2a240a1814205e40704fe59c5615e2755c469083e3aac1f44cff9e2233fa7f0c1db03ba0aaa7eac13514dd3b3e3a38ece8c6b18d4246844898bf0acc5974a6582760d1c5328a8309ee317a7d4c0431b0b36141e941b187e6032c0d845c1866e17046d74f9f806616ec20384cf07aa3f1c3064ccf8b8a3882445cccf11153e363b58daa91bf048c46f42438486036a7c0c4a31fa93df62ad81c50b0d3d0e0968d189aef15342898d771b153cfe6aa8c7510e53cce1ca8ce299db147c6764d6d871e35b2783c5110d5e21b442682cc9dc7050c7cf4699838a1a62458c8b10eb1) (ReplayFast.packedGroup 6 0x28140eb83ab05de28621d5ca050756075c240c37513010eae0eb85c9000228240f287b70f7a1ea43cf82ed13e600fc1d582d7140d0eae50482ed13e6286c1d5896b06c603e46d78cf903f635dc49a897d038a27e20ebca0b000228241a2896b0736283450d81d70e96285a0ebc1d7142616fc0f287c110622d720ebca0b1436000450481d7140608ec1a289e312d600d41cd8a0d0e96285c72787c50f720c820ebc001044a2822000c00114062f4c599848103ae1ee43ec85fa87530ea450d45fb940a322c2fd89ee9917039c11389e28bf70a7c2fb81db0a76132426384fd0bf617342db862d0eb117ee5028a0b073e0ad450a86a316b512065998a0517a6282c1cf8a130b7e07943dc87d90bf6120450a45fb991617ec4fc4c8b898a010c01d8a0f196627aa2fdccbf13c62ccc5028a130b7e07943e0883110b617ec6458b3d883e28422fdc001140632fc4f1806b166628145e98a0b142616fc0f287bf0f1a0e7c0ed833103c2131c26284cb141e17ec4f5827307e2286c042815b1ba200b4653808d016117ee0008a0303b62ca40c589f30bf61004508846d167a286a2fdcb33140a16fc0f287bf07de000450181db0992131c6e987ef142e28642fd8d92997f2ccc19881e100ee091a599cbd31416000450182870992132c599820305a92cce5998a0c97a727e40c88cbf13c627ac5e9800114060a2407189ee997f2f4c000821f14051b263648a1a97a727e40c88bd2983f10042038a0f1f3628425e9ca050002280c4f58bd3044e307a653c44b08aa284450a85810d8e12f2645c04b098a34041f6844b0bae28543538c739c3a1822625ca0513d6307e07489e297a7284c50289eb0b7e00ec19087c11062000450180e513de0a8c50b8b5d8d4a31fa5adc2a3142d2cf629c84fb0b0212d477f84bc800300041868a0709920c2477a400183ae1edc42a8001194e07e42f58061142e0a944f745918e5626022c5c0e301d227bc1468a0483af075c26285908003131400087c50f72162c2c8c5cb0b8a283c50a8cb30ee227aa2c5c0010f8a1ee40ebcc39007e00ec4f989eb0013062c4fc4001941a0c3c26280090f521edc0008ce703fe284c2c58c39008600d45078e1513c50006262800100be30e416f89e30b96284c70a8a0e801328341878ca7141a0c3c2c88b3d140e075c00481f8967b13f419884ff03ee0cb47e74b338696281a594c045098e132c04c8d06964f273c3c24b17898a3ba2541c50d191529be60e8c2b08aa2aea521c0350642398403e44338c52393c219824a92ef156c6d44195832a30e2405c6bf1b8d201e020880a806f00dc403487f8a2a21fa22bc04308ad1b762e386dc91c7343476444db8a96136a3b5c0290ed519f62e5867c868f0d1c7f847ef8b8e1fba053c0a71eb5230645c802a9177334401548b19fc222ea457c2c31a9d084e192821291230dcc79b41018ace0402412c33d1d991f7e2898db28ed7009c6c6474d824e3f4a387c37719951a160938eca8cfb010c1eb4641847e058c1204605856606ac1d184e71e7115560ba854d06ca3eda107cc4d0e1e083c1964485829601f223bc5650ac2327222bc5cb1b090f6e5ae83db0d461a945ad43db96521a8459343c1807e394a1dec69d08ad0ede1ca869d01be34ac22b874511610e9e0f68c6c871b309c61586a118590e2627b886a86a738a417a8554826f02fc33840cd81ca2f12017c8410f3203aa015c1371c0204dc015802f074e22aa017c02b005e23a4478813711c605d40668897104a0e041db40cd878e2a1c4728c4910823e945418799015601dc6c3402b805e23a447887191122238c1e383c10b5a167c476838911b619bc0158175019a225c54388e5035f12fc2858e70819b19242a68719187604b441a8837019a3a02015c8ed11e21c6401788e911c60e2446d84370c92167c2d6866f0b6204dc2b5802b11560e140d7838d10f60b5444b84f90a263a3406d88e5106e0b8c7538dc3069e0d4c5e9438991c600bc47488f1026e0e244558a6f11810e262a68577106a31d46aa88cb14f6130444b402f826e0e5c0178137039a238c00d80290046225c1c483bd19a623540e388ab0116038403d80cb14850ef609b88d711ca07342ad88f10b5a167c46d866f0eca23b432483c71b52307c46a4389826e07342ad88e30ed60e246358f8d0cfa23521dbcd5311950e9e160836b03860ef21c4c1370ed60e247be41b1871a0d141b583b6835f3b7409bc8cf036223a40d78137112e25dc4728c49106a31d43f988ab108220042a48e7b11e20d946bb88cb028639cc1d383db11da0ac477088c0826f25dc4728521026e312c476413791d20f2c26383c9189220dc1718e7511962ce44558e7b02f204dc67188f10e9a07bc2b288da836306c40128896836306c43ae88cf035e06c465f88ed05661ca428e88e30052008c7be88ab01c2032c56982b7014106c646781af11c625dc47288f10aa206c4442888d18ea20043f988ab038a299c6c588ca8363156c47883650e320f1c1e587310c7e06c434284ad08ed06c60e287df19a623b46e188da835f233c0d881af1666238a0b5cc491072204c41b88190a9214441f98437079e05ac24241af836206bc79488cf07821db445788ed11d2224446a8fd911e22394709871906ca20dc171877d0e621bc4377864111822c5c30286a70b2e))) (q (q (ReplayFast.packedGroup 6 0x1eec0d2439f8bce32da1cbcb1516610ce65f5833917a10d6e0ed81dd05510ce61ad8b968487090c6e1432b9f5619ba186c1751f4d0be67d586d30ba2173c26e42f786f62faa178c39117d50bbe2dc86231a9a1822176c2a317090bae1bd872e84ef0c1c39b878884c7107c680421d8d46188c22a864e83ff1ad470b40338f6e0c82004c5c91871000600489f9031a27cc0198a0f0002280426282f91432133c0f68978806700045008033098a0bba019c0090002280401982eb1411075e1f78859109e387430540419f8e182a019c9e300022804004833105ee27cc0a584f309fe05b40f68902801300cc00481fe8067282c0198365008200046608a00806701045058033140a000450081d713e608740008a0105b2281c29d82f3143214c43a0898103fe00041318a00843b27cc0ff8001140213146598a0f043a0b641798a070dba286210ec001140201045058033140a13f427f8a09073e08741738a0705da0864501832b061a09dc4c542ed93e608740208a0b00662814504839f09fe13cc4f1816d0296245c13bc737143508765058033140a28241cf81ff098a32cc507804113e613fc2798a1904ee133c2e38911067205b2020c9f3000228040ff84c509fe13cc1a2821d05ce2864020827705e2283c26785c705da09bc19c816d11f90ce60ff8001140207645948233043227bc5098a031c623fa437c42ed93e60004500821d05ce010429d853105d90bc60008a0103fe13140f88469142109de5048001140213140a589e304ee283c177cb3d0fe109de50c8001140214ec298827705db1d040f6898084ef000450081ff0296278c508814904de11b46878401100d010650c834514120e5c0ff8a0b00022804262872b142a09bc020814907e227e2020c1ff14161cac50a84c51966283c2678041022232943f48338843b282c503834b0439098e26286dd141e02fc0f841ff84c607fc0008a010a7a14c40f683450432068c5018a090002280427e84ff05ca281c195830d12cd098e0198c4a843b27e41d48a0c83ff00cc5028a0b000228041d582f103af28241cf8cc080670004500803304c6282c13289eb04ee278c0eb82e5140e0d2c2c58a0c83af000450081d7006709dc4f180011402087417d89f300660854114822d14062824509805f0bce0bb45078407090a1e1442a81ff061a0b9c50342ed80be000450082fb13e600cc26287f108020b9c2428b27140d087613b8001140214ec26284fb0a6213cc50c82ed042a08a41168a031412284c2dd82ef03e21fc421882f708ce0872177ca130bce278c02f80011402283c203860d109221540ff830d05ca281a176c00114020bb41148a0885db09dc4f189f30066000450084c5029608541168a031426017c2f385bb1f3e283c3f884011b9109de000822b1401087650587410b2228520ebc53d0a62099413181a280030004504821d046a09dc4f9800114120bb40eb81e1001209ca16bc5e700c2335c19042778002282410e827713de00fc1d78a1306421edc42a8e310446280a13bc2d7143200fc1d78a130b7e08740eb80011412078427d84f304ee27e40b18641140a0c843e0883105de01145948d2d03b610046fc8a031c862ccc1d88a170d3e1ea46e346418002282411a821c84ef0004504821d05ae286401f84c50096359c2008235075e284c2df8a0506421f0413b88311406390c5ad42ef85de09ca2fdc04b1f7d0b5e01f83af142616fc61c821d0002282416b8a0f0bf6280c11a8277875e284c2f3821d00961edc42a81d703c2131471e89ef04ee2cf41f642778b42175c59482768bf70874000822314110ec62df85e70c150b5e0eb803f075e284c2df8c390f7e0fbc3de879f0f6e215410e80011412078426787ef080208d41118a030bce38f44f783b11a5a011408780f9140e0b5c13943b18002282410e8223046a0ebc0f0864113f10ebe10e80010476282210ec21d0d9228140008237141108763648a050762278c50983af0802087450889eb01c6162c4f7853b09fa286c3688d2909750ebe50989e3006a0c843e088310b7e1b2450281d70a7613f41d78a170bca182c3508a1504da27ac2c58758875f278c01a83210f7e1e1c3648a0507620004504853d09fe17ec4f7805d00fa27e40a483af039e0a3c0df45fb8d9228144f1803506421edc42a85fa8d9328444f186c901ce27ba364c9e305622d743648a1317a61ae420083b1092612ea5e9c9e305622d743648bd314252d764f18b5d01d227aa5aec9e301ce27bc1d88b5d14262ccc60f8c8b8d72371a60fca1313c62f4e01a83210f6e21540008a09142e393c1128a0296bb00d419080e713de1f0441887b710aa16fc7218a17054631c450146c983ae078410e86c904ed2cce225846908ae283a3d4c58114350ec650883b114351b262628401080e283c2338f688bf70a441448a171c9e280a1d8c58113f10c7e3e287b905bd08762628c1e83af000450481d7043a280c11b8a130bf6278c1d885c9006a0c7c61c45fb83ae000411a8a08806f101c01b43b18762075c3648a190762131450d873719fd0ec650a8a1903ae00045048a1b076225ac17782f5141627cc01f85790f7a1e7c2fd8365014117ee1588a0914360ec44b58a1905de0bd416e8a0713e603e4505810f06960e943ff884d189225f21d5c53d0a62068a0ebc0011412) (ReplayFast.packedGroup 6 0x5840cd45dd85222b6a020cab51246010460485478d962ff2020c69f035615bc5fe86cf0d7e302c0208483096901063118c030bca29e40208bf50a8e2dcc7de8feb0f6d01062f285b9080e01042ee42fb83363c3c17d856714923a12453c091011e229a491c1ab0ade12f45fe48bd8bae3502453ca0715b5223622a8bfd083e2fd2442c289181610cc5c24881853a2b6a43dc14b02210bb61768c0a8fcf2be40c58b468f8712ac07045ef94f2030407383bd81322b6a104c30900b6051410483ff170a01d411c822b18062dcc67387c50f721b7a032c5ef00ca07f21dbc045034506ae0d587c3076e3d4c0d583b70fce0e542828beb10f60ef44d743b783560edc3e1c1c5168d0ede50b81ab03f705e41db41ab83561f0c0fd8f4f110119fe097833318be0e820fdc8810d1a00ac347855b18d6221c442867f057e33a43a18175111a07ec53983330e3226446d68992911b249449084eb125d19fe48a89a1133a19fc4d34885929222144468bdd066624f2446c3310ab631ac4a485c7110a0e843fd89e91a7a2a244a64885910e23e2440c97b12be3d4c4d789971aaa1eb44e488e711d20b8c4be888113be046c5ae8f0c9103159c3a1467f87e619fa3e1cb5b0356257c6a989e3132d1d3e4a8874f12b1188611c8a78835706ac31087c312f62204442888d114e07ec1998b14914f04b41598300911b06ac31087c312f6233c4668f60910b25ec44089151a362214159892c910b242c0ba86129103258c44285590e3e1cfc44085d50e520acc5d9888d10d61c4438688a911563134050488d856e3542442c729114e228c64b80a090530a2c5c24621910e18840d5897d0ace1c7c39f873d0baa26bc4ee88e711d228140d282b3127d1f0e70081ab8f8618840d547c3835620a4443888512ba1f0c4a348298356221c41489dd135e22344ef4829933e271c1be82b302ea2fac309892283572d1c41481ab039a257a414c1ab10522d1a442c67512e23022414c1cd13be277451581751392154c6e18829110a31d46aa89d1117a265a50bc4b917f9248e1c8898e923f07bc6d087f28357303c0d5896312a225943248c090cea1f0e15982b7176506ae0d5837d17d624b40fd8333124506ae3e1888d06fa2fac0ba82b303560e447ce488d86fa07bc50b888c8f871f0c48f81fb06fa0ccc5f58923872226623e1c37d0f86248c1598f428f872fac0ba87c30566184c1c88906981f25244bd89a11362156c60789b306f228ac60f8c4107023f144c44c41896e2ff260fcf5d0aa605d441489a6981f26cc5f58dc3110a31d46898d55072224125f4c0e914f12f4e4a0864912952d763768f6696b707345a34b4b82ea3d1a4b8c971130125ee0e78b468ae715cc722497192f619244b84b3d8c922542599c1ed058a0902344cebb0c321a243ac437386e61cdc72d8f64966318a402f85eb03fa3ed43404b298e3e3dda521c05f14852c9e60a8c0f0b022d2a58acd1b133115561be85548d0717ac34144478fd2111a589c3711a4513ce2dc84f2953b1c4c7f94a0f8792283a1c4c75d0711223e01a82de89bb115426e476b803a1daa390c051111d1176390845c813702cc04d4a938802351a457c345115d10260ee84088ecf2a4c54e80e70ecd2c361c78202948f03945234af1872a069256fcbb701ca2b7a541cd1906b9283e2cf85b1141d193e42c864e94e724bc199899a94c31ecc3ac4a1b87920f2c48841a5834a320a50cc391198e0c943dd4a1790023e4a509ca131b8928562628fab0f41284e6ac85769423145416842a783b6077415344d589aa0bfa507c689079636640154a0d977216045dd44d589aa0bf2505c4a314fd282615b8e54940f0a0c5cb472183b6076411e420f86e61c8438f871317d20e446638b0d0f76083c6fb49f98cd638da3a7c3cf12990ef61bd8996873b2fac1ce8bdc837b0e540de813d00561d3a0dec395077a037c28281bc8eaf1d5c4fc8758940b21ac32d8c8094070e54157493f851e2eca3ddc69d00561eea3f8c37b127d184e1bf813303550b461998cc902a1080e10182bb067a3b7c43086130c320b442db824f0fe128066638f0513f31c7c3b6481595ce2bc42c08aee8f031e0440a47799aaa1de441f427784ee09d24f9cb6304da2a8a4f7c6a716a127ae76984b8917b1c4c45e49e387023bba42fc85f0aed245e29a853f08f1244624f802a91ff1974127827891fb11a413e462183922d1a2ffc2cd0c4217fa0dcc55b038a16220dbc1b9036e0acc1468b2e8a5f1d94297485f85663e523e1c12d05661f0a427c27d04e63eac78e467d9d5619f2403c4f509ee18023f8c68905511fa61e483cb092e00aa2a7c54f15051a26348802b0d1115ae2b58f408f9b13146b7474f9ac2060222cc3cf08b11be63a786f88f53375454547858562039c54a42cf8b320b3a1c4c38914e51bae47f8c3e8dbb310461f46d18e4a1b843ac44c385fa3a8c0cf801f1d510e5e2618b15072e0d3458946c98ab6162232fc6c714c119062a6865f03dd00be0178c488c1330f40968cfa8b8f0df41bd893c8397072c4b34495892a06fa2ddc17506fa1f341d045918286358a2c5cf65199a217a205c515102627a469a840a89e71a8472b44dd8b8600f41e94485964a29640748a9e8867024421942d385a61baa1d7c02b1bad0ea66dd850b0a1e24a20d2c7250e4e)) (q (ReplayFast.packedGroup 6 0x32ec7218cb51095015e5b98bb30e422fd42e5856f0d8612f4200863f0156389c78f84570f6e15246248855193e20dc073881915b6116c201843b181639147278063172d010601881ab0082015c1158b73181215bc5fe80451e162e5c2e2862702b2300c0ea8401083e2fd412881e718161f04418810c83ab056460184bd0d7e302c2f280451e162e5c10f82c5170a030465b83bc82b31b3c40f4057806201040d580570ade2ff45d980451812387c5fa85c31ed62e5c0ac8401084e07546018adb0d4e392c68f87d1193e2e1435887d71c860ad41178c0b05420e720acc4bd096a08cc7b9405798122ecc5b980410356015c5fe8401083e109c5fa8c0303ce1a9c3e088310c1d015e5fe8c0916e615bc25e84b509063dcc34f8e0d0d722fd460581e70c461edc4178683044e2e12020c0310082015c604822d180609940278f0b01822e5c04c862715b608541cf8b8480af00c402081ab0ade015c5fe8bb314f205642008de303ab302460185b917661a9c0278099018209645cb862703aa2e141518c0b0da6390c2f284b91092120c7f541d58bce182c41887d482b32ecc53c8de31bda12f202bcc0917fa2ecc53c8de30ade29e40278099191603046058259172e015c3518b3081ef04fc016405784362e12020ca79181200c40d58b730b8a01045d98fbd0f8220c402b840101ce2b6c07b8c030d4e390c1d882ec81ef2ff47de840101ce2b6c3db8c9f0ade28ac517872117ea115c78f854b089a312441a8c8b18161a8c32680f7172e391404a8d7c81ef3ef40738adb0f6e21547278063852a2e1202bca79035600c4020856f17fa015c68884bc80af06ac5b98c091f7a2ff43db882f0ade12f425a869f0d72151a020cc0916e6171453c856f17fa3ef402087b70f821c84028882f1062300c7858b9700ae10040868c0b10162b6c31d882880af2ff42b784bd096a1a7c35f848318a2302a020cbf507862ff42e28a79006a15bc0f387b70f7e1f043c38831008212f42008f1f00ae013457c80f718060434605880b050a2b6c0318b96821b1a8472040f7844208dc5c28bdd00be3c5a02bcbf517fa15bc53c85c503ce1f044188041097a10040558f0b00ae2e5a031c05d03aa01f408387e680af3c7c62488410f32079c3db8c9f0562015c5c282891c962b6a02bc63b01dd010634f86cf0d7e300c60584071c8100c6020806317ea056455a8a7907a6018c5fa805703e22ad453c80311de60854114810c80af2ad453c805707a62dcc55a80f714f1015e0318bf50082015c0acc41f17f9015e6048ab514f2015c1e9410d824e05645c28bdd05ce2be43cd89cf17a1015e0318bf5156a010408685df00ae11dc0f881d914f20f1c20081ab0ade2ff420e8c030b72082456d880b18161a847178b8500e2049c64a420981c62ad20acc4cd0d0a049c5ee887b15f1043653c83d316e629e420081ab0ade2ff420e8c0301c62b6c4058c0b0d42388a031c04100c610040ac830b156a2ecc0868c0917fa109c60185bd035615bc1048b970122039456d8403181639143e886b11c85082621384190bb201240ec863316c2096c33b84a90d6a159c686802b0112020c117858b18c22f7410581a103960fc2086c401111a170c26e83ef0412039442c8bfd01222b6c0868b9686170564115806285f7302c4408b9682b3018c55a8041080206ac2b78b730b96056460482fb17662ff42138c0306161f0441880e508c7390c56d8c0b08071ad46e342fb956a010403181591812229c5b981ab0ade2ff43658419097208745cb8251181618a471581e68593118c56d425190160a2c56d8b850c761edc0f3421d84ae0a147508250841300f41044159807a100444684dd07de203c42c878f016202440478b9715b62ff4086c427053a300c2798c0a80c72ad40318be91765018e53c8ab5007a06ac2b78a2d00c6043413385d90d6e2ff43658f0f0ce60bec2b3862f0c621e7439e84b903060bcc1738ed315f20a245ee8bd1170a052c4e7879b19f1043653c8ab5007a01042008c0908aa1374407878f01c602c456d8091140d018e53c8ab5008210045b98063181203de5fe88a7035615bc07b8c03111e1edc64f80e315b6202c1418c0b1c8a2e5a07bc6cb035615bc2e68e6f172e038c25c8adb09262212031cb7308aa115a020cab500822ecc164806317ea34040258eb101ca34b456d4063859201045d98ab5043a248c36c869f17fa1b0c35a8c03181616f4031878b0d6231fc6014063809206ac2b780e515b634b425a8219090612445c28149007a16f40d58a2d145628bc5a3815b02ca056457c85070e161d1c056883f106a018c7218849105e163a031c1d30786144420183cf104e018c07b810c8e8f02c400387468db3248c34f821d156a06ac2b783f50f6e20bc5fe86b5096a151e60584830b1d0fd65b985cb007a30e210ecab5059201045fe8923043a2ecc0d5856f096a2cec11986d8843b248c55a8041059201dc0d5827d181211545d9896d0a221a7c5fe85c30ade12d40728e1109062b6c41c84930db2204c60586030c460874207885307ea3faa1e9c0e917650b260208bb317d22ad2020c9230a8e0102104cc8f07a50106491869f008206ac2b78c0917fa1afc25a8c0b0c4608ac5b9893f17ea012c7738d2d1a620b141648235041225ac0e58bdc927f328c55a416182c6) (ReplayFast.packedGroup 6 0x33dc63340f799ee06fa06dc1931f1e00c202fc05f1589030637482d48163282c27a8dfc80cb03840328ca0813713f401840978d0a07c2032c06f01c1018e64f8a4480bf039c5294057841a03da020c401096d00f61e48910806f10041f54031832606142a24007808200c402f80310896001c01e8057045629e41168c03051600dc5c2405796e6010400380310896018c53c8065172e015c55a803b009e1e2c6438c390b7e08e46014095809e36fc0f3406397fa2dcc02080310896119c2368bf5156a172c0328b97009e36fc7134041800e00f4604804100c6300a01bc03717e9018e1458b850bce0a145cb8627196e1772020c007007a01040318b8480cb001c142803c80c730241168b73050a2e5c1488adb0c761edc7de8620808300f41458006807b001c018844b007a01041158a7900ca300c04a8b85006e018a04ac007042a0102032c007045a01065b9803d0062112c0328c030b7e01045cb8057156a02360278dbf1c4101965b9803d000e00c40208b97181608e41108a79170a10cc7278ab50f8a11cc3dc81e717e90106003803d16e600c4225800f156a229c01d80b10f160104031cbf500bf119c5fe4041990e3e4201ecc09000e0104601803d00be08ac53c405f807a302c018844b09e6214c42a805f18e22e1202fc215000d00f66058031089613cc4298c9f10aa001c01e8b9708e22b6c1448a451709013e01d8c8c807b00c422584f310ae321c5b9888f14f21ac442988550d42077401e8b850762333c7dd8e3f03ce100455a803f15b62fd404e8af900ce0f1c2028d308083001c1168007181218845b985c51816001c0278b97008200d42e282890591013e2e2803d00832c145c2403d84fe001e5fe804f000e176402081d9006211b455a846717ea00f4225805f181608cc6018063172e0244058878b0f8e08645c28e3115b6124c01582a50349018e02f8c0b009e00c42368ab5012e2eca02fc04f000e0104018846d156a119c5fa803d1766112c02f8b9704b608bc04a82991675017e04885730161001e027803108da2ad42338bf5000e1e2c64383f4800f001c605804f006211b455a846717ea00f45d9844b01ca02c456d809100bd001e027803108da2ad42338bf5007a2ecc22583f50f6e1efc42a878d01ca02c456d800701222e5c14a8e3b1709017e14e8b96809f30240318c030b722ecc353804f008200c4225808d156a01946058219170a179c02f8b97012f0a7459d4065981200c40318bb318061a9c22586230bca0192046cc091806112c04685b917661a9c2258219170a179c02f8b97045e096414d8094811b30246018bb31816179431186a700cb13cc6a5885280c7013c119804080bf189c6d287d4809f2ff46048b73009e2ad401d8bb30b8a00c42258fbb0f6e1f0464f885b1a4e03946ec82fa809f30245d98b730b8a0104018844b08d22fd4021804f18061a9c7dd87c110b620c4639404f96e6010c6048bb30b8a28ac5178603044e2e147dd84570cfa1edc3e0850d10aa327c42d8dd91816013c5cb8e5900ca08ec003806317b9013e03b8a2b145e0a7456d80611c7a01940fc85ed081e2044413831705362faa020c04114f22ecc5fe803108da013a020ca791766013c5fe8c09008229e45d98031089611a45fa85c300be300c3538cbb03ae14b202fcbb31812017c60581d90ba617c4046409597660e741dc896a811b117c234846b145a039c5a38adb092600ac7e587b30a89018e31385c30f6e1efc3e08855193e0fbc42d81f91cb20f5c32883130622025404b85510e3213c202fc46917ea170c2258dd910a6215c42a88091c9e14b45c2821b1805010653c8bb300620104027805788da2ff2020ca7917660104027c0e915690106018844b176630245b985c514f200d47dd87c110b6376460580411bc62dcc53c80351f761edc42a82a3170a08f402f834503f225ac15282f6808302fc018c1ab00620104027805700c608ac5b9406397fa015c136804f008a030404c8adb013e3c2c5cb856f145a1b2c0ac80db1e0612e460183231da62fd41458043170a179c18f8c7880af013c02b826f0466300c10c8b850bb201142b78a2d1ed603045cb809901362b6c34f8e310f961fd45fe82331806176470f810d17ea302c2de8c511a3e120c7194057809e2ff45b98bb3008a18fc055856f03aa3bdc0608b97011a015c60586b51aa212f433a83230802018a0eac56f0c7e02ac1308b9700ae302c35a8dc7097a2b6c200841f0126018e5fa83671e3e115c3db85491892327c41b824b103218ac22d405780ae300c2df80630802107c7218bf510961ee41b3406380ae300c35284b51b06120c5fa8c511ef60d9a02bc6c3103d013e516805700c6013c2ec8bfd01b709b4365809b0181018e5fe8a7916e6015c13682b10c7e15bc36584bd09723c0c20083f7043a159c5cb81d5180616fc031867b10161adc56d832317ea10bc284828b170a347c01b86ab1c16036a031ca791e06159c0ea8c0304da018c2ea8323181a1cf45fa853f1da60264060804d15f2369c34b8d6880c73c0c2b3826d145a018c33941d584da28b40f480638f3a06145a3405780c6015a086c6b51aa1018e027826f0bde2eca02bcbfd14f22ecc5b980350ade015c60185bf00c6100461c85bf0f8220c4073846280c72dcc2df8bb3097a1ad460588bd17ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1454208840f089a13a4311423d84ee144c11e899b10de259211ec2771a7a144c0678127068a100c2b08de5106a31d41a388cb127a182c0f181751a26130424081a906f2264c15c823d0e0e030c34e8ed51da60ab431e8c80868f144c6f2883705c61534093836d068a380c186876312c61c640f6830709221bb40bd872d1c1e2cf213bc1690b82242a124c1271c1e05ec0f68490819f0d1c0e189df13ae15440b48929132e04bc1d4836d068a257c15c80cf0c160e046aa87ad0f5e1fb430889e903da0fc4165836306c2062c1248276868f0d1c0e1c1c30c150d1e0b483a91fb215d441a8c75068e266c6aa8964868f05a41d4836d068a0d1c47c860b071614b44b1438b868a3f642ba883913d207b441b861112b20fc469e82e310320db41b180bf0316254432483a686c70e2c0f682c3068a0da41eb81050a6e22d21a3c16907523f642ba883518ea0db41a28347077e265425f860b03c614b44c88c7502ea13044448609132610d40618362877f05a41d48fd90aea20d463a830d068d0e9e0f68345060e0f5c37683690a4e1cb21a3cd55121505a60e485dd1f4a0d1c05f83a70ac239fc0b443a78572046c0e4836d068a15741d383be8c4715b45a58d12874f07b413b83a70ed1188607d85068c1f183c28183ff18c9183e62c849f0a8203da12fc25f0fed182e1a2838b1b2117be1a28ef88bdb2eac1a88b8e8bbf152c2a489c48bbb0db405c81191c31170649788f91e7e24a22dcc1270335162e5ce8bd48b132edc53e80e9156d15ce23388fc8abb0dd4741400584fa09e40fa80048a8f1a1c3ac45379c0e0b94374870d1b2e09ca296c7631c0514ae34e8924807b167c01e427786ea09da286c047060d13ce06b83f489e3304c1a68ba289cf1a845e042ff83be16840ec85b30e120bfa26ec1ed060913562058325161913460828ed0896f081c14b8a60896b0414183420b8eb6082a258c04b1f010bbe2f282ee89230dd4751426390ba098a240c37519090b06058852a847b0b0411e422b899608aa235c3751e19118e1ba8a0888770dd4658441986ea36da182c37506090c1e1ba830685ff0dd417f42fd86ea0bf2205c5b5141d100e1ba8d78874f0dd41d343f5943622c20b4c37502d10fc61ba84d485df1a8417743e586ea33f21ebc3750f110c4e1898c6c87a70c4c74743bd8a96284a1dcc0b11d7d0ec606f802b1ac10dd61ba8312873b102c41c4371987a27321afc37d02ea1c642a6850b1892373c10b8835106e1bbc63a87eb05c60b840d6835f06ba1cc40988ca91c950dae29b8cae86cf153442f43638d3a3b4a189c31301620dc44be431f86ba139c09885c1042d0c4e189831f06e226042a68f33126a05d41a189671672310c4bc87ad11060b8c3d2431f86260dc448189810a2635dc6f28967106a31d43f98ee31269085e2a6888b042d021604280588617081c12042fb897e15443ba423d8d1e0e2c1ad87630d1e13441c587e1034a14d411e42a38aba0f920cec69d1e8902c618f836706d60dc44b580a10546221c05882fb1bf625dc3aa897912fe240c03d83cf033a0c2a17dc36305460dc41b5896b110e071417d897e84372ab410d8bc885f70bec481436786e20dac2ad82a3110e0c7c058868d18d60d9c6fd8755014225ac4ba890312f213ac03d83cf033a24d21b3c68d06e20dac1b383b1073a25aa1d8c371038a24d21b3c37109010c7e058837112e50c0638c831e85f314543c08fac85db291c52042c99502290422a8a8e843711545dd41b795da3dc45b3419d8ab607140bc8367033a295a066c51500f63362058c2a3110e0dac76c80b1019a0d8c0db82c911f106de15181919efa07140bc84f9198502c60668901054606dc058821b09620644492421b86e223ca0dbc1b9096224b20c8c0cb0aae0a8c629858904362b8c0c88dd505120a0c1488b8b17462cc461640cd9db206dc18080cc836f03341518f7d09f205e40e281b681630a8c05840cd819a0bb215fc0e515c5033615182f9096236ac0c88c53107a13dc151836306e203344b5421b81962a2c571821b1c59033634688c1019a0b14158868f0dae1d446748eba819b24c403d8abb1516086c7168ae3057e033217cc1c507620a8c1b882f914bd02c634e80b084c315441304201898231dc10043b18ab607146698366873f1fb41c88f9910c10e76275897480d301a40368c6886cf05e41b380231d490d9e0bc8ea50436004c010806702190bde17b895086471a747e18496863f05d46444317819624da189c36b1db10a8e1b582a31db10c2e49a891f12e50bde4aa874f19a90a8e17b830b062600941514313838a0c02185c37106160c46012890286170c2c0bc8cef05ee00941b883630eaa072c7ac87fb13d23fb44b3430b85ee0c061b8836305f70acc162893485f301ec3aa42f78ec20bb61b8897e85930acc0ba837d1d2e3e140618ce112490b160968300854b1acc3f442a386e2240a130c553138909460598c610316377211ec4f705f1056634e802b03ba0562115c56702f6151210acab1042a2eba114c5651e7508760ee82991be5086e00e8d9e842b039456b420d8aca337a0ebc56703ae066a105c65510d5082605a84051abd07a63348a0483af068c0bc81ce83ab14147e4405f80be2c7a0dfc401097906ae0348850807b16c41e587bb0079056614d81a4821b) (q (ReplayFast.packedGroup 6 0x2a2c53c84a30e5619bc5474137805602fc01488870036008c2ad8f5d0116167c2d381530c3e06a42d8803d0e120f1c61a8a911842101c46882b3002e0adc5e64029817e00ac014813709560a9209bc0290b3e00f42d681370cdd00a605f88bb02a6078c0148f2883c702fc45d859f00560c5446a80bf1176054c01e88db11e206a405f80b1078e0d94476864917e20f3c4724137817e00f42d6859f117604dc0f141a9819e233a014c59f007a16b433780bf016200ac1e3801b079600a47aa84a718aa0c543f48291053a09e41198ee482a706a405fc0cf119e02fc474833b02a620d463a802b0d22286c061840b035a22aa19dc8ed068e033c01e876d0b3e02fc2d6866f0676236c32482b317910d1e15b8016867700f447842f183820cb205fc8bf0b5a167c01e80bf0ce218fc1b088ed11d200f406785b10b3e1c2447288cf11aa0d1c44b811b08d502fe05f8016835300ac25588b8832305e40c8417382f20714178403d8e3e131c1e585670a8a05cc73d833b1c0223a4455802b0b6a1a7401e8cc701860da441a8c75035206b409988c286d3312447243638cc6005a19dc71f00560f2c2d684c70b6a167c058868d0ab21d7439f833b0ce61a7401e838912d200c414c8462867700ac2d885b50792167c3dd8a0a817f02fc19d436180560f1c1e58565017e36d21a3c07b056600ac1e583c918921bac41d80c310d23f3424f43458e6600c219dc5651fb90cd61ba8278819f033c00b432d86ea3092178c0b11a7d09ee1bb801684f309e400b41e380560f1c1e58d8883af02fc00b41538bbe15da050c27b002f0dd40508f33002d028649a8153002e02844b381751aaa0e0463a8dcf106a25e441f8e1112e63e244b741538686005e481801702a625ac0508513195626046f2883518ea075c09684c102ea06a40618f2712e9075e1c2893482a702840a981b1825a1f3a0a9c9351dc6005e0d8896b12ce0dec0d88967002e25ac19980a10a26054c44d889d1aee26042b387430bfe24ca0a9c333025e028428987a31066054c1d280e71cd1005e0bc80a10a26075c3ff8017109a0bc20ebc1b112d6259c05081e319720ccc1bd83a5056625fa00bc71f0ace06c44b589670142144c0a4856f0ff61ffc4f4884d02a23124082897903ae131400b870509c50c9602681bc862307c4784830683c735dc4c041b18622078c0d889348623259c188897901420c343af8980862333d405041e39086259c05081e301423b6c4b942f19bca26020e5c56106ea3a720e3c3750b7106461ba8e84814325f40e3896b03221d840e580250142240c49a897f039b0acc16241cb804a156c05080b102f207145338755033e04144b3836506f62844481419192fa064449a81cd038e25ac4be802501420bc40e58ec685e3071c4b5897d014202c41b2837d05e10736188897c838f25f4012890312fa1d940e680b1077625f40e6876512ee3c8c4bc8755038e02c449a832512e63ad46e043258d921d542518e6686070dd40cd42c586ca0b12180c39f0f590bde2a683650b750bb603d839d1c210926158824918450b0e05f86588573157c79a42a391c230b213bcbbd09ce2efa124c6a51851084e220847c83d714cc7d141c99bd2376c13e40cf9c020d140e480cf06da073477d41c983d6033c1c28965039207ac0678385068a0e0c19288ab04050726067838503d6257c4b181c911f230fc41b82e31032144c2a688ab11520d141c38719042625443248dc30e5a1bb419d8959097e0ae4176895509720bdc738834f06ae30445cc863304ed084e06781eb03920a8c161838506da0d1405f82b911fe0e1c455827683930db41a281c883d707ac10989de80af0c9405c80b30492015c196424981723d42109c0cf07060ae40f588e911ce084c096856d0e3205d417689d109821eb43d789e9049236b44e442498e320db41c182b911d2052415189d707520bec21a8f8b060204140a780771049084e0f580cf06da0d140e4892883d7084c0f580cf06da1c4c1c38249187e20d463a8303139a05d4260860913aa030c76a421383d6033c53d892e83d70d140678387064a0db4124854d03d630ec41a883718ea0b8c09f8303068e1584093833b0dda1bfc38382b914320cd438b85430e4e3cb43968b13016619244768212868f033c2a681eb187620d463a8345070e0c941b6824905720d1c47682ed0982274a1a3c0cf070e0d1419281eb0a9a30ec41a8c75107227a418182b9066a20dc17188190a2604b43248b9b1e960e9a19ac8db05da13044e1430386da078c2f74301868a0e1c192836d07a61dac0f98057108a2a720f5c345019e0e1c192836d0606225c0ba83ad106a31d40aa82b91df60bb40f589251aae2482176c13f0d3a21f429a8543162613ca0e4c1c91df50a8e05f836d068a0a8a161c36d019e09241c38713017e0d141b4878303da19ac1eb81231a2e22bc30f82c30bee0cd213bc32504ed0a8e09382a31e5a3e8450c42c7896a1fda13bc1ed10c222cc71a4249868a3a4a11ec5530601033e06781cd06da14ba008c109020e00420e1cf6d02d30bb407380e9152d033e0e18169019e15841b68345047a23a44cb89df1252257c473838102ea355438c87ad0f5e0b8c409812704922724240855319121bb437f870713a21cb434a863f0c922774163876310361b4c4dd860300f6) (ReplayFast.packedGroup 6 0x20c4721840109791c2e1ba86fb15b22dc45c180611c761f143dc837503ce2fc4234841f097b0b0425e46e98802107c2df8e4317e2212c0218fb2843f0dd43858a770df609545ca8ad908e21f443e3821f06ea1ba456c470b80ee0dd456c86fb16e229dc5fc8255172a11c43e88c870e03223c5ff872103ce2fc237dc37515b22acc37d80e314ed1bee1ba827d04720dd4050827d04fe0dd45b88bff0b7e2acc01d8e5317051ba671f8b8285b30b645ed44fd86ea1b3460443b786ea0eda1a0c4fd06811ade18283070dd21ada220c37508810e9e28d8ddb074d1bae2038ba482b30da40ac462b8dd630cc61886a3178d117e22f862a8dd730dc5e486a10d4e2f2a372c5a10b5e19bc34b46d996fe2e042c08b08833f00f4094819e8d9f1bec38082b68d972fdc3538bae848b081472e82448d93144c51f434189f613241a045ff853a17fa361c3690eb105660ac87508d7f0a6414e87568d7312e45ac46278c4e2f1235bc33d05a91ac608d84028d2f07640ee80be864f15840098125033d06862b2832681af035c776802c817702ec0d081190335067e0cd819f1bb60cba34ac75d1dd51a2e0e78a5e888f035c223431d83261e7418e80da8d130b541824687806a394a342c3690ea116ce0ef85b281e703cc3ca883b107d171e2e3894907022622341c28501410c5e18b89848c7318e431680be8ce319c40b9467f86ca17ba336c3750d15059e19f80990cda059c033802c8cfb14f40d5832e8cef287c3538a368ceb02cc01643ab86ea0eaa06ec3ff01ba126232ec4ff09f6132c32e4673833632f4023832e8343159405d81a08ce30e2c01441a1865e06820c6c18d04e519b6022804d02cd19ae36786c304f919a60538ddf017d199e1bd867e876f019c1db4665866631f221dc37d0fe10b0e1ba843a84f709ec16146638d6a391a31bc1db0c6d015e0ee80568cc3077c37282b68cb70cbc2a244c386ea130a128c0b904a119561cd8bc4875b0f1c15d8004821b0eb408640bd817a1952058c0b103da196a2d9c5b30e120c1232ec0750059196e0eb84f3057609f232ccb251592039c52c4657817219560f9827c8ca31824001464d8d2e1fba1dbcd17076e022a31ec123022a00b2011c1150246008a2e9c5d90ba518de04c80710059015e2f880568c57123431b462798561a8c616462386c21d6230fc1e700c61eda307cb25153e039456443bd81860ef2305c035064118263c28a9501c62aaa13bc3750341092613b82490d4e308a2ffc29b01ed174e2e986d48683180415b40a9849a02a2135c26b0681068e1ba81a28b4f0dd451240b582f202d465e443b824e1c142d38715087517de1ba8b428bdf0dd45a345dd822a0ec22dac17908bb0dd42da400786ea001a00bc45d002d0ae615c80168393072400b401b8036005a05bc0b7002d15ce2b9801689bb137400b44d589aa005a128c251002d0dce1b980168b832ccc00b446388c6005a107c20f002d0f2e1e580168b7727cc00b41e983d2005a101c203002d16e647f80168b6f2c4c00b45b59efe005a2d8cf6f002d0f1e1e380168b5b331400b44a5894a005a2d3c74d002d0e7e1cf80168b3f1c3c00b45919f2e005a2aecedf002d0fd61fa80168a6f3adc00b4385870a005a1c1c383002d14be7078016862b0c5400b452d8cba005a293c65b002d09be137801684cf099c00b41f383e6005a12cc259002d0996132801684db09b400b40bd817a005a05cc0b9002d096e12d801684a7094c00b425784ae005a12ac255002d093e1278016849b093400b40b38166005a0f6c1ed002d142632b801685770aec00b44f38cca005a13ec27d002d13a6335801689cf19a400b44c78cc2005a0fac1f5002d09ce1398016896f19b400b44b5909e005a002c005002d12ae1d8810c85870b0c00b448186ea067a104c0250ed902ee05d820888fb3ccc4b1446b88d6005a22ec5671f5d11062b3874080c72154031414b832e3c8203ec14b1cc601f202bc639056d006e00d8056800b006c00240d78036035a207c01b0c1d02de00d80b681ab006c06a43b380360eca205c01b096d094600d8250843b006c10e420b8036082a104c01b0411083600d820c8813006c6f9440580363a7a086c01b021903de00d80f686e7006c1b943f180361a221e9c01b15e1083e00d820e8797006c4fc41e9803607a2101c01b04050f2600d8590834b006c0d243c78036386a0b7c01b02dd0efe00d8f648777006c67b43ad803610221d3c01b1fa90e7e00d8890873b006c22e438b8036237a1c3c01b1d75040600d8100870b006c64b4383803635720c0c01b03010dde00d8ccc86db006c2024129803604a21b4c01b19010d8600d87b28677006c64a432f80363182192c01b18c90c5600d8c4c856f006c2db402d803600b2152c999131619244c140b5816a02ec13ac01b19ee311a0f1c17f076106a638981db03be0e4c0a1832e831b1b2c0504153831a062c09bc667002d02fe13a8016807b2f3c00b402b838a05cc19280298ab602c40e28dca8047006c0ee8d9c8037008c478801b078e3a3446b850911d2153451a86ed019e1dfc467402380360f1c3828a34803700f4011801b11e1008e014802b017e156c7ae88d48037008c03d801a804700a405f8887112d006e09b802b017e00a4443801b0046156c7ae808b02a602c401e85ad0b3e))) (q (q (ReplayFast.packedGroup 6 0x243a3c4c0cf12291e1e06789128f0b033c4824783819e2522380c0cf126d1b7606789448ccb033c4a545fd819e23d22ecc0cf131116ce06789b08aab033c4d742d38dfe0ada081c2d305ea1984081419f8ac2067a292c1ed067a0c1a216c42d016112962d081d90b65022604480b0890f0a5413941a59926022c3ae85d503490dbe69d8b20848f35c405841d383da091a09dc33504e604662ec866e81630dbc08c813b016222644dd81d31aee3b8c4c641d383a624621b7c13b016232e44df40b1816225320e9c0b11e66253209dc13b137902c609d89bd06c602c40e989be816304641be80b113760ca44db84a5136a0d0c41f8d8f1319074e08c837d016226ec570891881631a344db80b10232074c4df84eb1369074e34681a703a6022a13ac27501720c0a1b3c1a3015602cc05c86dd039b030c07b413b839a04ec4dd81730052071402688d3037904ee08c82b302750c7e3af866882770c7c08c813b06f626fc3c18366863f04640e6813b06f6318c48c82cd8cca30fa0e6c94d039a0b344dd802512310b361668119056615544df42cd8276073448c882319ea26e209dc13b1319047e2fe8d75023e0b320e6c119056604ec4c6812f06dd06461998c3f108220041bd83a4827704ec771894c8277046409d8191004a073448c419182760c2408c89bb06fa05d41b2871905ee2b844398c750fd60c7c170413b823226fc68d89bb1dc604ec0d8894c827726fc68d8ee302760d0c0c842cd80fe0cba0c8c8f712361c7c0658190841f31d40d641919eee26da09dc9bb0276208442082cd0aee13942928487136e2ca44df413b82320acc77187b50f3203bc0558191027606b44a7413b82760cfc1074191823206b447b411383221c0408989e48f0704641b289be8f030d94173477f86ca001a23ac0e908e90466067899c8227026408c811309551dee0eb84b70ed707b41a3827c8ed3159c1cf4167827e07044f282f10236059a33ac0b90ce9195632a8c128b6f033c3b68006879304fc0bc85b70791002e067800b195a34ba220c71f08811d963ae8d808e7704bc39d4763808a012413e475f81661d6e126827281ef05e407b4757847e1d5614b80be8e9f08fc14b827281a702cc069824d18b90d7e1b2835e876b0ed431e474d83ae32423a3c12d15111d0e0ec81dd04f51d062a081a286eb14d42a1827684530dd411446cb86ea1b2a0c6c37503191b961ba86e4833f0dd40cf432786ea0c9a0d0c37503411a5e1ba86968c730dd431c473f86ea3baa339c3750ce519ae1ba866a8caf0dd432b40bd86ea02f20b0c37502c117f61ba85fc8cd30dd433443ad86ea0eb2297c3750a5d02d61ba80b4807b0dd401e473d86ea2c4209bc375026d0ae61ba82b883d70dd40f541c986ea0722002c375000915ce1ba8572842b0dd410a405f86ea017a106c37504191c9e1ba8af28b730dd42dc44b586ea12d219cc37506710e5e1ba83968e2f0dd465e45ad86ea16b238ac37514c91c3e1ba8a9284fb0dd413e470d86ea3cb2385c3750e291c061ba8e9484e70dd413946fb86ea2f8219dc37506751bd61ba8a268dd30dd45f246df86ea2fd234ac375167d1a0e1ba8bee8c770dd45f6463586ea2fca30cc37517f517de1ba8b448b2b0dd45b740a186ea02822c9c375160102fe1ba80be8b1b0dd457444fd86ea2fda25ec375180112c61ba8bae88eb0dd4558446d86ea29d21dbc37515e90cde1ba8b1e85cf0dd45fe42e586ea2f7216fc37517650b661ba8bb316762ad2160c4431e6109e61ba8b4083030dd4139846d017d02ee1ba80ba827b04f40ed86370301087e0ef830483370dd40cd8fcb0a5d082e44c87c283a71a3c10582bb19d1027630c83870d85026e04d875881170dd4045408f93aa032c4b2408b8ab21a5201cc3750116301401c8bb1011e2b640728ab30e162d0c6048a29013a06140c98634813b0dd401c8bb1011e2b6407281d71565023e1ba808b180a0a741ba808b180a0b043858c090d76371c01c81d704f100e61ba808b180a0b7c1ba821f156602745c1808b180a038c53b83b704a60a3c1ba8be704662ffc2f38b95011e01840e9863b196e07f43f288710b1a16542c987c917220b941738af7180e00e43bd82d9061e1bd40838336876f0dd4045868318090b7e1488ad884731f143dc860a843f0dd40458c05050a2e5404e8b8304ca2dc4148826915b102761ba808b05163012045c1ed06ea022c385821f017e09f42fb809d14ee019c14c8be704722e0c2f58bb116e206140c981d709622fc42e581e70f6e1f0442a88311c9a2f6c0b183b70802109c7218bfe813b0dd411c809d170508e61ba808b043e0a5405f409d86ea087c13e870b013a2dc210fc37516e2087c53b870b01160a241418b8301420276727809d0f89087e1ba821f04722ffa10fc37516e216fc04581e50f6e0dd414482831706018c5ca4033806a018c019409d8f720272045c37515b2087c0458a7706ea039c5d8409d86ea1c02045c3750df62dc4385808b00b601ac5c18e3b0f8a1ee40f38bf10e421b7c5ff408b86ea1c2c25e86fb008a087c5d88b7109fa2ffc16f809d01150b7e1ba86e8813b0dd434b804516e202fc04e802d01ea05241b68af7007e0b7c01f84748e170dd45fc44bd86ea2fe41ba86fb043e2ec45b8870b044e01ac5ff85bf03ae12c45f881e70f82) (ReplayFast.packedGroup 6 0xc8a30ec7ab07ca16122a8c5511005186e02583e888170da42054367823a0d9a30bc33f0d6104d609a880a8bff14bc18185ed82f2073a26ec69102a10eb62ed83ec86c70fec283431b86c6054218cc68f06120c6c18c8379019e0b2c26e817f0da219d41d645b383ae00da24ec1c10b69102615d815087430fe421443678ac2068a180c3f709390b0e1dd802d07f6356a0c8c2b3032106f60bc856706cd0546180839502a21c4c18081431a4905462d9830119c624b44cc81bd13ba144c0bc837b08120ac40f683a10ace1c7c161880f0bbe15d441c89e902a204140d1830102f206f40fd84d3097228c47f343a18b660c04671899908120ac40de892d13ba0dec199812f02f207ec61f86c910820414400852f074212e43b68654881306f449685b306f60ccc204459181623ab421541bd860207140148173009a06f418081df03ba0e541cb45238886034a180c3010b650c461fb849886030c042c889e08603258c1be83010a460c443bf4523860227744b18ae112590c062d985910602278218ec1850639147628e8786897707742ff438f8bda0b7a080c33d071d005e00b810085831594160446980a211a2193c019064d087e0ec821e8803100425d44318802148a1f3c40107cd0fb620083ec87d310041f440b1886202c2214c429016110ae21580b087c30f8405844a1894202c2254c4a90161107620e80b0883f107c05843d987b202c21eec3dd0161108621080b0882f105c0584415882a02c2209c4130161185630e80b08b57185405843df87be02c21f1c3e30161168e30b80b08a33186c0584425884a02c2213c4270161106e20d80b08847108c0584081810202c2043c0870161135628c80b087f70fec05843f987f202c203ec03f00f9001634b8004871f0e3c26a416f8d6205ba205c1db08150c060128963060226642d184648603258c1be8025125a258c0ba83650e323b1c3f98331060116462c885b28b3f0ff47ef45918b221d74188892d12c606c44ee45918b22159c69945918dfa1c0c47585670f76158e0f4873e8a43148454544b38d3e1db2256c4fb1e550f161e2864e88fb12cc058440383da09f21f5c563096e350a1f2c4ad01610c463b6882313ba046c188859f0a5e164425b86ed1f960f3413589d8862327742d9876d08fa23ac4e5883f106a31d43b48875133105860b08b2a82c71b2c01c416194ba03a45504097812e046c04b8567062205840b184810a86208c1f24311812e012c77380810ace100c19d882306210ae615d86d50bfe02fa04bc097009616ac1f58cf11a020ae40938d31003e1ada2d5c5670b56012c6868c9d0e06350a2d5c5fb1a1a360a2d1c999125a0ccc2d9409783e2025c471459b88ce3efa290cc27080e3072234c46919390e2634e87650ca60e22253c4a70161134e127800084bf097c269451d86ca24aa204c92d0fea27721d9caff1496039c55f41b794e22eac0748aae833707d413e419383ae066a039c521016101161ff8f24800302fc31786310c7216ac2d7859b04e6149c05c80011cba011433a80f50996052c0188545162e11dc0398b4f160e2bb402181e70f7a1e7c0878709036d01ce13985af0c72000402280bf0c5e397433a84cb0c62149c2d185ab078e15142ad876c80671db45ac400180e602fc318862f04e600cc0c3818b017218e40a58b1709960004659863713fa27fc4fa861f13ed01ce01982730b5e02fc31786310c720aac0a584cb040a19d2019c2730b5e168c2d580bf07960f1c318863900e6156c0c9803313d61962019c5a30b5e16ac05f83c700e609cc2cd81930796149c1d980331ad6082473643b38b5e09cc0c980b9037900ce039855b0b4616bc2d580bf078e149c31c859b00660a7c3b68408806709cc03980bf0326156c2d185af0b560f1c29386390eda1a2c5838b1b16ca00cc587407384e616ac05f8527076618bc3188073030a00c458b8fcf1de20c12039c27301721d7c2d785a30b5602fc1e583c70a4e0ecc3188639090205ec6b9832f00e61db435c407384e616bc2d185ab017e0f2c1e385270b3620a40398f15060a3c6c384851d103e1c8471448298c7208141554045808a397419746b98172035c35c43b38b56168c2cd85af0765209e5a98b550d462c92205c2930815117e31e833a813f027c22f464d8c9a369a217c42f0161196e2b3865a895f12bc05844759eba02c2236c46d08ea12c2412c27d0baa20222f3c11502460ec2267c29904e512f62f38dcc888311043b643b7876e1a0c26784bc903f334c33c8eae8a6b14d42a18480903702fc33487330a89169e0008a31069a169a408cd0d0161203e0eb84b704f9202e09c8674901309f478e82728fff0d947e84083810602c23fbc04506051fd663e8c3e87ef0fdc058401b8e260e447bc801b0e191eae28e80b087931eac058400b801614d41e441138ace070408945c7853a0a4413940cf819e171a345c0cf0d151afe06786be862f033c18b4209819e0822152c0cf05491fc60678bd28fdf033c50047e9819e3f023f3c0cf11491f9606788a08fc3033c45147d7819e23320e7c0cf039d1f5606789408fa3033c4d047cf819e260a3e5c0cf134d1f2606789a48f8f033c4a147c3819e26123d9c0cf130d1e9606789aa8edb033c3b647a3819e26a23cec0cf13591e6e06789b28f1f033c4d1478b819e)) (q (ReplayFast.packedGroup 6 0x82c0f685db09ae0b0401b81c904c619ac0c686c71bde070a1c5c2bb04150c9e02681ce864b082c0f682bb0ae5082e0dd81ed037e0d1c2b941bb8376175c1608467006e0f9c28b83270096005400981ed064a082c1a38d1d10110c962c0814085b32af457280e315190b0602885b283770d1c0dd42a380a2075c1f441bb83da15cc13e8051006e0fa42ed8e98832f1c141d6418f806e01444044157916e045e151815080c70fec041820500c5007e00f8117067505061a381c2827b1a4c19d40fb89520542069c40d09ca1042060c4b70ed902d623e8150814f011c33e40a582ae073a013c0df004d01360fd8027868e008c05a80a509fe05e4053818b009a0e2c0cb813d05521a3c2d780270892342c37240a78046014e0f68272804702940a0802303ba0e2c05a80a7014a050c07d84ff02f206ec0c785450182014c1a3832505b1014e1a381dd071619c405a80a7014a141428184ff09f2014c023824d0809014e32884b90d8e09f402980d3080902d60528141028603ec27f80b503be18f406082c0864b0c941a58362816b02d405281410672148c31e436395be2ada192cad51756039455741d398260d2c5eb40b58a4605e405a81bb03a6054c05281410c79074e0bc80b50376071405285050a0613fc27c852302460aec20287430ed902d605281b3016a07741cb4115896213f43528618814b311c6a48123022a0c9408a812306c6311c0c58d49014a074c6a4828307621d4c05087330ed9029608a812306c6311c0c7818b0ea6352421480a5086607640ee80a08867179c6a440a5814a0ec60ec83b0814b0a0c06f83b10eda1d0c25c817904f6149c2d380a50a8910a608a8123188e074c6a4439b8a4210b21b1c1231a92177419cc1df03ba0ce41b1834d06962e4a1b1c1df03ba162c19c41b78b120d2c0db43258576074e0a983b082bf1eac28b83ec8273057c0ad836d03aa04e2043c34903a50206043808083a702240e9431386260f5c3ab83db062b09242c0809c8587160450f40058b321674274800485131eac1fb859084f31a340a84253808e1c8a11cc3bb189e0c9404182c28103020401640b7816e1d6a054c4cb0a7214f4054802c844f14cc29f8d0883fb0a6c05f41f980e602240b6413982720d8a0b0c7e919ca1eca074c3f90161016e0f6805a813b18ac369815080b71d9c13982950ece09cc14e816101d22c2457f809d00b503a63b38273053a058402d80e915322a6c04ec2391c9d016e0f6827303f229343b3829d02c217ac51e8a4b0ee21edc42a81fd00b602720fcc76703da121a04ec76700460c0a049c4b90065024627c85030851018e058842d048213540f8403380662d6201ac79701dd00ce04e8b1904f20d3401a8b25169200cc1478b54806707b45818033169a02740f387b71632018c1438b0a806b00d40a8809116a21a945aa809d163209e41a68fb0812302440f6809d056209cc05f8035160600cc5a685cb008609e40eb80930e520652049c5cd0eda3c647048584812300d41598150806b07b45818033169a027458c869f057602fc0f387b7105e00d45a88b590d662d5431485e50d0100d60f6809d057602fc3608b58806707b404e8033006a013e05f847304e500d601981d7006a1f4c3c68033089607b4581809d1632013c54f40358066027458c8279006a11cc54f8091049618a41a681f916a900d60498b52806700cc04e81ed1606383452c8035044e02fc5a985c518721edc64f8093813a2c6413c8e5901260d34564828d1691089e01985d103da027411386c504e6014401b8614844f00cc7068a59013a2c64113826d153e038c5648289161610cc1488b54844f00cc7068a590ba202740f68b0304f209cc305805119661ef401b84cd0cf2326c2d58b590eda1ca439b8b570d16172437b81df0db60c52019c09d03da2c0c5a885bf00662c9405f82731966175c2398051006e374c0f28b5916aa1ef43598e171936025c6f58226806707b404e8b1904f2094c0508a9f00660d345a481c70bf62964071828d1591089e5ac84d5099a07b45818b510b7e1ca429387370c722d5c1fc86f70db60ada019c25303da02740508b510576089c13d846f0c3a00ca187c3fb035602c2129c2bb04da2d4c0a88b510d422d5404e8b1904f20a3c1a68b48844f07b458185bf04f2089c028826d16a6075c01b83e90bb613345ab872b0df21f72113c09d03da2c0c58c80a1153e175c71087bd0f3e089c225808c844f07b4581803b006e0f9c02a804b099a2bac52c807b022107e61478b48813b0274129822702a20aec3078485053a07e2129c347013a2c0c54f8279164a183c24284cf0b8e0a545a4877116aa2c2c1cd87b70f7217ac42a87d91c9a0ad459b86a51f05089e04e825304b62c942428b53046627ba0fcc25b0466092204ec227001e09640fc81dd09a60a7414c8827049202740a84227850607e612a8ac9164a196412c800f16062d4c7dc87b70f7221543ec82271616018471f8e3103f22d545a8823b166e0c3c14d8b48844f09e41118227166e27bc3bb46b78c2a05422c2c55b0f561612345cb1906a22cd2124c2490daa054232acac3163a039c52846538a661d022a8c6ed0aa1073605580b901660734676464f9e9e05421e4c55b0ec211f41e446398852025c05846378ac2049c0d1461f87ca0f22191c3f7094e) (ReplayFast.packedGroup 6 0x15040ab80e1092e17d41694157898a03a61b486bc81b313d4210809f09b2018c181409f87ce0fb453f8d7e80c7145c28d81ce804f075402782a9049a0abc1ad8001002607b4269802701b205e429782750366018c07484210582027c1f340e98002004c403801480c714bc000801303da018c64e83e700a2012c13e81a30756159c337815701d200520abc00108da07b413e85f3082a1b041e385070dce06da031c4c50ac231ec0d1800f0cea09440fe8248809f0e540ea804f03da000400984d300c607fc02881d71939018e0f682a703ba0004009804b1c2a0fb464e83410846018a03fc3690356117a031c2490096004c0ab83690cfa1d24230404f83aa000400981ed09a61d7c2b0804f00fe018c0eb82c11c1a025c26a841704920cac00782ab1cba03843468db9039e15040e5406380fe013c025856103da1d7c000801309a604dc00f802d031a383401b8062831b04dc0008013031a01a61b48068831b07b413e84f3009600041ec81cf031a2d6203fc04f0096158408e8207026e01fc19d42078002004c1608088809f075402741ff800207b413e81ff04e5013e2b08001002607b42698241040e02fc139804f0582135430a84e10655081e2b081ed098a000400984d303ba0a6432881d705820c042d582b70066062c0c28c910dc63f9a0ffc00f053219420fec0ff0be619820eac1ed00020754028804b03b709cc14a865083ab076c000801303da11dc0ea8273052a07f419d806b0ca107f60f6875f03b6081431e41d5800207540c5803283ab000400981d7193a07b40ed84d31922081c1694055852a08e200ac3690c45004e2eb85d10491000602a841d00e211f40a880010026160400a834707b500561a381ed0002005402a841d083e09020ddc28f03f9005614587548027000402a807108fa054420e841f03da0d1c31581ff017d00060dd859b002a01c4000817300aa129c00980e107ca3b5c1818581083e07b40c38257038506ee038805507ca175c23e841b0376093c270866e837707b40008187868e09ca000c05500e20f940dd855b0bae129c23e841b03da32cc007826d0166082c6fd800103aa197c0c38c7a8377175c2628cb30375084664881a2841732cc0c58185063a31ec39a8a14828b051468241d5898a206c50a41c7823a15846d881350279067e0e385ed0c6d066638b852f0236073a0a3cacf14c6038c55241298c5a1112067c5bb14be038c566409f82f218da038c055083a107c0f68071013e37bc0f6809f00e2093412781dd00aa1074209841f08363d7c78a8241052e0a4c09485d70bb60f8c13e802d01ee033c2a3813501fe051c18240cf80e207741268055083e07b404f841d1e2a093c120812907c600b426585d7052603dc14b809d04fa176c7af85730e8a110425480db019e029209ccacb14ba039c595412983ba102a052cb2114aa039c563409f813e01c402a841305760a0c14280a507c60f740948262814b01c41428283050209fc12a82bb049a077402a8413083e197407b8139097202942a1832f03aa1d62052c7170a5e02940e7807506d904e624f81c90a6607ac0d18139039d027e038824d03ba015420e8413083e07b41f083d90416066425c809f04aa0a041418325093e07240f58367039d027e02a841f083a07b4120805507b2066425c81ed0836107c20e8071049e0f7c1f0820b098a077420982950526127c20785330a7e150404f81cf04ee37c4240800f0eda08c4113419980aa0f641f083df00e21074209841f083607b415d84a9049a082c0ee85610332007c78a802c8333066412781dd033e0adc10883690c0108462b0824d049e122c72f419f8dfe316a0ccc2bb001e02740cf87490331067e12781dd052a0a7c15b87110c01066615d84c5049a093c0ee80f7055e0ab415b82110332067c09a81ce855b077414fc5a506c1082e14281ff852e0902038c055083a107c0f6820b00e20a7c25c848d0d360d1c78a8deb017e09cc15385d703fe014426283770cb50a7e15d829e854f02fc6598272853f1ad405f4071868e01c2094c5410a6636f423481a2813f0d9c44183a70332141c37082b680e301c47f082ab03da09cc05f8cb30bae134c02a841d083e106c3af8f15040e04a415b86ff18f501c60f68273017e32cc2eb809f0416015420e841f083601c414f824080e309cc04c80bf09a60aa41ad8071025231ec32f8bb7182a30646e98b76813f07b4105805508360de4153809f068e134c05f8273055a0aa41ad875f0bae32cc038812918f6197c003409f854e07b402a841f068e082c05f82730cc632cc0ff809f000e017c2628344854f0de40f6820b00aa106c1c5834709a602fc13985d70d6a198c65981ff013e12e4153855f0b3e0ddc36787cd030e21da1c5c34d06f20d1c1c5432585760c94207438b83da082c02a841d0836134c05f8273055a0aa41ad875f0bae32cc028807108ee04a443b865f171e2da45d38dd3174907fe2eb81fe864b0a0c06f820b0971098e24f84b88417075c23380a0837713146de83aa831b1db40cb83ea80ab082c192838b00aa07b415183e7098e09f202ac1bb064a38cc105818d1106015405982c10b4207ec02886910392220c0e781ca839315040bd80d680ab0e2c0dd83251c66082c0f6827d0bae1b1c01b804b00aa070c18180df039d06362b0838b064a)))) (q (q (ReplayFast.packedGroup 6 0x11ec12b84e9031a245c0ee811700a61eac04883a106d200841e580b702061d3a03fc09703ae00142ab81b90452011c069847b09d2063412681dd022e023c3d5807e811f014c002815101a6075c23d8257022a025c2ab8479087e06e409b8229008e09340ee877b01761c8c10282af06f2076c1598365011e2b420edc005026e075c11481b9008e1c8c02980d308f6095c102823f066204143c48515101a1e0a0dcc0d303ae014c00281b900de11ec12b81db048106e60eb80050b8e0a14328418789921eea069c1d7030d025e09b81d7000a08342b280d3039e06e40f5847903da0a3c2e38e25050a025a069c20d03ae001415b81ed00de171c15d828501a50aee0eb8462851f01bc0f681d7051e0a6c13942b7841a15940eb8053000a0e6c114847902b607aa106c1510ef612ca0dcc06f026e075c00281cf0aca07ac23c4137841a01bc09b81d70b6a12740b9874b037108360eb8005072a0134114413783da075c2da8137093a05cc2918179037217fc1068047056e12ec1478272856f014c0028347003d08360eb8053000a070c147806f073506e60eb83270bfd0686148806e8177019c070817901761c8c02381a0817707044f28067017502de05b802c826f05e42da82bb0a5d014e1a3815100a60adc09b80050aca160c27a861f037200940eb84030b9a0a7c2f88a7f00461ea209bc2b700a600140eb81370f52019c339820d0576056c0e742bf8576073a15bc053000a075c069cabb178a001415f405383ae014c06980050aca075c160847900260a7432840d3800a15940eb82c108f20f3415b863f02a2180c03b842501a6204c43386a90cf6004a160c1510ef60adc2e681d7026e001408b83690a72110c21f81eb0ca60b04169857f09650b4e010863c8583075c3bd80050ca20aec259857f00c9054620481d702a10aee0da804c85730a1403742b783ae100a002c1d70009055e02184bc82a3055c0a8404f8d3e013a0c7c69f031d0ab634f8dc6837f1a7c0df40418d3e0102154c69f09710a9618c815081271a7c049429f8d3e3822140c2b902a109fe2d1815084f70f240a842778d3e209200dc01b02a109d634f880884d31a7c220413b8d3e04ea133c69f0b6d046634f811884c71a7c37242518d3e1afa127c66b02a108c62e98150844f22640a8421d8b820542101c20302a1084e34f82a4820304040a8420b87e20542104c69f1429081e34f87ee83ff1a7c25a41fd8d3e1e820fac69f0b5107867a9815083ab3ae40a841b79ef205420d9ceff02a1066634f8efc83271a7c1ce4181870e05420b4c50902a105663b08150828f1b340a841418d8e0542067c6bb02a103063598150817b1a3c0a840a7898e0542046c3d3072a0ce2024c34703da0c4a010c02106d206aa00ec02100321c8a002c01d000a00041a381370b7201242c0857b08ba1c5418184e906d2029a024c01d07ca009400283470b7204dc251817300460304712857d017a0cd40c084e90092023205ec01d07ca00940028347094605cc0118e250afa030409b80cf04fa02f411981f501d2027414d85f9075d033e00e83e5004a00141a384a302e6008c06085b9026e13a4067854302b1033e01283e508ba14bc2be8047011b0da4074402380ce3374391400583da008c0a085c7068e118c002821c804700740b984a30aca00042c0857b08ba1c5401e853d09d214b401180e11c0a0192011c01d0b020d1c3b3401d83da02342ff8147003a12bc06780230eda2c1a0a3c095039d033e04681e10046051c0e780ce828f023404a85fe804702342ff801d0942000425b827b06d606641ca8022819f007425780010896115c3b68b4e812b0e54026408d80022a1c08d808d032500760db8401003a1594000843f08fe13a425b8a87012a14b41b4811b0e1a051c7c38493019d051e24780cf84121d4204ac11b0949023625b81ed06920f5a00ec1b7080202540e781790a5e01340da808d008e1c8c00e8fda818327b44f880e51441007600e84bb08c5025604681b7080210fc18180470e460ffc0338d44811b159400081b7080210fc23f863f011a025406080cf0ecd03060db80950aca023401e83030802124c06083390769030614681ed099d02560db85650002100421f80c108fd02360db8401039e05e4297804d036a02343a4874b0a3d02360e781790a5e01340da8565000206dc200843f08fe12dc31f81510896001c0b481c304ce095c0a3808d0c063c1c0d98a4114d2025454041b380f61472046c44b05b206cc303808d1572101c52041b78576055a0d9cba10dd629a20c6c5310a7211e20abc4f3080501a6010804b00d20fb208bc56503ae14b410940e983561c8a06cc1cf0065027e5be8b8b15c609a45d1409789e2001a037c3470025013e04b8808803f1b5c08b401383aa013c1548001003e09241ad8013049a0abc00781ed0482012c033847708bd007e0f684d30002004c027835b003e0b042d58014803f009c0ea804f05520934157835b0002004c0f684d301b2027c037856107c2007c0ab802c80df000420a801301b207b413e80e91dae29fc070806f06d2151a074c001002603641d58653092e03a4070409f83da09f401381d5009e0aa412682af0002004c0c683e7013e13cc2fa8e08831b000400981d5009e0abc154824d004e03640f6835b09a615840938c7b0346) (q (ReplayFast.packedGroup 6 0x2d62048141080501ae00d814900d60864111850d0e45029e00d800b00f6009c289831b012215d44208799036e075400ac01b0292008c06180eb01560dd415f870c8017009c00a85d9081202f4053839506b60c6c00540a7802a006c2898027063602442ba883518ea052401181cf006603ec05381e10e0213043e140a78036052401181cf006603ec00a8027014e030c0ea8316814f006c00a8513004e0c6c0488575106a31d405381751ee9029e00d81490046073c0198147004e15743804087804e006c33284c10f45005600d8513004e0c6c0488575106a31d405e8087016a0e54026806f0d6e033405381ed0bc20052053c0a702820f4a066c0bd00de10240668249002a05a4137870d0d85005605e840909a61b0c1b480150e4a082c1fc8de0819b029c13f82310bc102d600d8513004e0c6c0488575106a31d46aa80270f05021e05e8409004e0d6c6aa83950fc1009e18d8027010e02d404b80050046006c0a4819f016602e40e788ad039615040bd8033016e032e0008e3309aa3a2a05ac00506ca10240138561099a006c0a48023024e067c0f680b9012e073c29a858d0b2600fc19081b7017a1edc3de84c3002617dc417879f1d1628d42c7810f09aa0b7424180f91c662cd204bc00502f210240f684d30046006c0a4819f016602e40938561098a02f40fd839500263f9c1ad80f71d1628d40c081e309ea13dc3838de10cc1021e013801b025a021c17087ad0fda006c1b287191d8e0df40ba835d06620b2c0f6812705f9021e002801b00461fcc63a883506e2277a013c005012e040404380271335025e04b80270036144c2ef8575106a31d43f98964812f009c01189de810f001400d812f0666009c0a4802313be0ea44ed89cd11de177c2ba87df10fe1e9c41a810500ee1f8c0aa86b7081202f40f6821d00de3c5418581f706f610b415282cd01f613b40738ceb13a9009e002801b0292008c13080870752025c01180bd0812006c19983650e3214a41bd84650cce0b443fc895f03da009c17183950dd21df439888790b29025e0438d770035021e00280870036052401183a9132e23144638991119226547eb8835081207b463a83650ffe085c3f9863f0c96191437686ef127a195c13e80bf0ebe134c0bc810d0976062c03780cd060e1adc19885e1076e1ce441583790bc60052043c33d05fe0e44101405583da10243af86b700aa087203fc00500461c8c71980e900ce12b200dc01b00fe1e2200dc07f00360c6c497401b810e023c41f883705c6021c2a6801b072a02f4026806f06ca1df43768097146a242c493837b0e4d025e05e840900360e541ad87290017008c005408f800a2482043c023125201fe799801b80fe006c00280b500462724065809700460d9427589d109ba023c54389d7010e03361e786350dbe18ec0a0814700720bbc34140cb8046257a05bc4dd01ad02d6011831b13bd006e03f80b7063602d404b811b017620fc41a8c7510ea006c4cd40bb8636014a05bc00500fe02d404b80bb06fa0d7c19480b7138902ee03f8097016a20fc41b82e3106a1fac63a854d02ea0df417b82e110ea0d9438c8a830ef902de543808f1385006e19f801a816b0c6c4b2800512a2025c41f883705c6152c08d877d01531bb42354097804615543c180050fa220fc41a8c751aaa0d0c2ec4091800a15342a5878e811f1374037407f8636008c0e7808f00fe14742f7407f800a023c0f0807f0bfa1e2c3bc878480ff023c03f831b0046073c2f78365012223ea047c07f0046073c0a38929011e23e4048c00506fa0ca449280fb0a22384441a8c7510ea06b40618001012215341b287ff1d221a54226892081230c6c0ea890c811f001401189290bfa1e2c41f883518ea35542ae878480ff0364011c02500fe008c3c4831b02b20b9c1b2892e8047023c04880cb00fe0094113827904f6056403d8a8b00462b8a048c00500fe089c04887d5063605643c089528123089c3c1800500fe089c18d827b02b201ec42382e71516186c732836512b5023e03f82790f960564173831b06ca275203fc02504f2023c492808f044e09e44aa8091011e09e418d89d51d8e0ccc03f408f800a089c0478951011e009411388f90c9e023c113893d016a01ec048808f0e760ccc09789e905f21fec1e683cf1d120c6c113852912b5023e05a83f30122032c0478f6310421ed40d6408f800a024405a8025012e023c3278906812f001404880b51a2a0ccc3278990812300143e882790f9602d40488d03044e1e0a048c02510421ed404884c10f11024640e8813016a0fcc01282270bfa145403d80cd1f5a3d5c36e408788121adc043408f800a0fcc1bf81331d86248203fc64f132501a6002805107d200dc2ed89e680a700144e6404b814e066a010c15d067e1a22002c097004a07b40028097022e075c06981dd03720084037804b0b8e0a1420184e902be0da433e852f00d2105c02980b701521882029c02100d2025c0dc804b000a075c069806f050a100c274815f03ba045c1b48053030e0c3a034c097000a00840dc804b03ae034c0378285080613a408b80690e4500860dc80d3000a025c08b855703ae014c23d818d045211e42748257008e07ac03f85c70536085404787230e9e00842bf82db03a5023e03f800503ae025c2ab84790a8206e4114804701a6) (ReplayFast.packedGroup 6 0x1edc64f847117960a841a68bb68077003c12b815517020184556803b0979055607280c3001e096c12b81c3155a2f2c01d85e502aa064c394819504462eb20cac5bf001e095c0ca839905260d8a0aac5bf165a00243e088310c190396000825701ca05540cc82971701066601d82d682ab0004072800f04ae2ab2072c00f01ca2ae40f387b710aa38c414b8aa68227032c58e8ba90b022eaa07fc4a70331029e1fb81b6810f159c33685630c7e01fe33d805480a71a641bd80cb03f60e540db83471769009e00d802706f6152c06582cd0ace318c44a839502f201340e681a2804f0dec00d883f1082200441a8c7501960b341d28331061221d447c811b104607b42d8895905fa124437684db01fe07e200dc01b004e014c03f8191011e024459c8823012d01fe0c880870226023a013c09b004e024434c8052804f006c01280270266032c5f140278666023a00dc01b00a6009c03883431a36029a038c071004a01fa013c02700a60d0c2b7814f8e3e050e08b81cf00663ddc0db41178e3e159c0a18179029e336c1c98155053a072c2d3404982ea0df408b400b8092002a027c38d001500160058005009d07560028210831f002c002818e83970014156800a837f189c00541bd800a3a1a01bc005006d06e600281bf001501060058005008106de0058005055106460c8800a8127002c0028092836b001430d41b3800a0f9a0d4c0050c71058e0b1800a833f0a7c005419b800a16420ccc0050511064e005800504ed0636002831e830f002c0028274830309a4005413b800a04ec005417784ce002a08cc00b000a04620b5c00b000a098a0b4c67700150586128800a82bf002c002821282bb00141304159800a1fc400540db800a036a0aac0050929054600580050411053e103800a829b002c00281fe828f190400541418486002a09bc00b000a07f208bc605001504560b5800a821f3e140054109800a3b5a083c00503e1040e00281f5001504060028ece81f7001438540f9800a066400540eb8326002a073c0050915035e0f7800a81a7002c0028e38819f370c00540cd800a36f2065c2b300150326323800a8183190c00540bd8d4e002a05dc6a3001502de324800a816b00143b9800a814f001448e409b800a272204bc005138902460028950810f001446c407f800a241a03cc0050fa101c6002898e80db00144e040558d56002a025c4b3001500be356800a803b1abc005401b800a006c002801d1322002c00282a9000a27240d88d6d12a10076002800b02920acc019801d039e009c1c981a9009a27240de89cc804f00144c84023809a06f200ec005003726440028d1b13990056005872909660672008c653048e171c188400b8022006c0a48023002a073c00586ed003a015428981cb02f615042a68de5106e0b8c38c872d0c7e14dc2b0803d0066012c2048697016d00460028055002a009c03687d5003600740a48023039e002c37686dd04e2041418180ab09b600cc07d87c71cf2191421b826b07a2042408384bf0fce1f942898de5106a055441b854d0ad21c6410b8c451d4e05dc008802f1b8a33ac03c85e909da10f44164011800a006c00e851300161bb402a8027002a01b436e87d509b6052401181cf006603ec3e384371bca20dc2b487191d4e05dc1388105060602ac73c8109020e1f9c3f280c900221dbc20487db0f6e0ad42bc81ed15fd01b600e801b0a2601546f2883518ea05240118015039e009c570817509821c641bc8f750a6e030c062806d02c21f2409f84dd08120fd2036c00b0dda007402a854d0036144c6f2883705c61cb42b4826b05f6170c312844d0789015600d8149004600540e7801d00161bb401380bb107e015441a803318ea0c6c3ce84db01f6021a035c4d51ced0156005870500e10056002801d00161bb40358c49106e01b418d807103da136c35b84cd04e2041425288410f320b8c2a4817908121d7c38c872d0c7e195c13e80bf0502043425d80fb0cd20e5402a8239013601dc00a4071804e1e6a036c005004e1f42035c027012e1e92025c0050046032a00ec02700461552005c0270046155418d802700360244005807b003a1584025814d09a20bb2025c01d03da0cc40938306803b07b400e831b0016029c00d807b004e144c0488575107227a4409804b06620c1c082814f11ba1024431404b800a006c03d80270ae20bb409787cf079e1eca00ec1ed00e2006c0a48023001601b401981cf00d60074025807f017202cc1ca80f680ff102413e80c11405012e038801b0292008c013800b00da00cc0e7831b0812007403d8513012215d442087990186005403381b501d61c8c0558763009605a406086c280e3009c0368409178a07b46178b7d0b9220140f2406d800a0c6c00580a700361024035807b0046009c048807100da07b4127823f066215c4176812f0f9e0f3c51a87b280db0014011800b1c661374005801b029202e4391806d00fe08cc05e407f8016006c035831b00f6009c28980910aea20e44f4881300fe180c11d88dd058d01fe00d8513004e02442ba88410f3202ac07580c30812027400782aa80db0014011800b1c660c6c038801b02921024035801d00f6009c04880cf028e05043b1872300da019c0d984450a6602d405e823f0bc20cc41b4814d00fe04142718430817b102411782590489))) (q (q (ReplayFast.packedGroup 6 0xb843d687b11d4e1e541ea8c990221023e00580cb011e0df45da408f8016005400f80cb001e2aac22784530c662dac02181d10b960f0c50e84b10ada05d426781e715a21edc3de80c7193604c417087ad0eea0d5438d871d1752165c2f186f31786175433040418016032c1a38bb916d6010c0e883c30066010413e8bbf0d2e02e40c58aef0af21edc1be8175176a3d340dd80c701ea111a046c0150182062c12a8afd1fca2e7a00fc00b06ca002c00f80cb068e0ee2038c06d0372019200fc01f002901ae0b7818b02d9017e41f8014809300542a581cc8083005475e8bbe80371d7423a400b80d6002c0208b29003501060058d1b002a00943c4806b0092129c005819d0b0201ec3898f770a7615ec020870f0f4a150c2ad879b016e054452d4049801601ac191806b00920e243cd4049802a00943c4807b0ab600cc00587130e5202dc02487a5098a145c02f8183024a05440748a8480bf145c2ad8f3d09be07b41a3818e8093005405b808d004a1e2428a812d00160f3c04985250e321542005c0150092023c00586ed011a17643eb8d550f5a18442a787a50a2e01c2024c00b0bb20234024805f0aa9012600a86ed011a01ac3d584a70eca1e6c02485531aaa1c64780400b8bb202443cd801b0016025c082808d004a1e24099806b1aaa1ebc4f48e9902461e9407f850f19e5025e00a806b011a154c2b689e70f4a12fc0ba8d550e321eb43ba84350d3a028a005c0910036023401287890f3617640998e990f4a024c0b8808d0e8e0cc40054093802a0f3c01287890a2a154c082825e8123324c047c08d0aaa017c2ec408d80d607ec3c140719d163cf474c86ff0f7601ba035c071011e0234012806a811f01c404a8028811b01c43eb838480f3005421b8175091213bc6bd40718aaa06dc019801b002a01c41ca804d0f9620fc41b8819038205e421b854b0ace068c05580b90166116c3c487d7004603dc05d83bc80e3024c0e7801b0e3e159c0388075868e046c1a481ed09a6039c2484071802a007c3cd80930686045c0e7406d8372029a032c0730112015a02fc7790029015e0588001085d012600a80b70f35006e00a801f0f35005603c8015003500ee039819a802b00ec00a8049038a0242024c07906ca1ca40bb401580f20d941be817500ae052401280cb0092043c309806d002a01c202bc08f00f2032c162403b8076015c01981fb036d015e01d8057006500ee03c803b01960b14048405780f2000402b809700760d940ae81730052013405580cb06f21cbc34a833707461bc413287fd0b261e5464c8fa880af145c33c80011d1500ee047803b004a026a01dc56f00f21ca4025867e803f1ca400f80570076012c1b282e4807700ec02f89290aa6015c065803b00ca265c08d846b0dda0baa032c057019600ec473816712be035c1b2818880bf015c065803b0666265c1628ee312bd015e2aa803b828e00ec394804b107e20d463a8d550bb21c4c15e8074807700ec0a3878280771ca40258553016e05e441f883705c61c6406780d70e5a1bb401d87a503f61f2c0db81af069e0e54609401f8e52015c38c804b00be1554624850b106e05040328789003e1e0c0ba830d0ad6176403ac19d0f95019619f85d91e6621bc3c1405f86621ca400980570aaa1e9462d8a350ac231bc26a83cd05da1e2201dc127007603ec615401f867a012c05b81ed068e134c0fd808d072a06dc2ce8c2b03a613c408182d5003e0a74627405781960cc41b28de701ad01060d580e904a61fda01cc5d701a601ba009c039046e00e42e782f505e6004c02580410dfe015c269810280af02fc01d8057037d010600982f303260b7417a816b0072173c78880f9059e1c240cf823b044a0d2426484190dc6195c059805f039e036c0bf83bb07ee0354020405f809637c40b080be80270bcc0c982dd05ea00e42e7855b0052004c78880f9059e1c2405f819f0476089426484190dc6195c05987ab01fe036c032805f0b0e0ecc32a834b014a0a6c012813900d6032c5ef86d91582293c2e2868680d71e243c187cb00f208f43cd40138ab60bcc0c980390b9e1bfc1a987210cf2061409b80bf00ae004a01cc03905e60d1c0c9403985ea00e41798349068e01ac2ea84d3016901ae05980b9009602fc04e806b030a12ec0e7406b80960262020c0750ce900ee0dc800100d500e601c85d501f202d43178631098a00c40aa403982ae08d40b580b3017200a401c8185065e020c01980410d3a072201cc2f3067a08d416e855b1a6e00e40b182490376074c080816901c100e62c0809d037600e434e8040807302fc04e829d0076032c01c80bd02b2057c1c08b26807300e45ec834b182d055e179855b02ae06141a38241026e02fc14b8314826f175407c84c5026d055e179855b02aa12941c183471e2905561a980010cf1038637a8a23069628ca051c4a7048d02665b18b2f017a2d7a033c5d5016900d65b684a70f5600d40518f7d01c20a5414e806717022f2c5368e4f0f8a1ee44478bc7083a079c5dd4035818602fc139863f0156026400e803510d902663d584a704e6055400080991442180c21785011efa01920aac09900ce3df4070403b95a600ec5c08061084e2f1c5b6841f02ae2eea01dcad316da107c5dd8043084e2f1c2de82df02aa0a5c01d809c82ab2db416f8b8f1872) (ReplayFast.packedGroup 6 0xd1c01d8087023601d40f6846b000a0dcc0dc85ab00e1001e00088e70ed2265a001c001004a1d74045889509ce149c0f48369000219ec38f80790a5500060078025001a003c2ad800700f6004c008800103da000c0da83470a2e05340c5806880230d1c00c80130076003c003801100c6283200cc013001e156c28b8e290316060c0a8876a8027003c019800100263a2400840138066000401d800700c60d1c591400f800e06e401d8347001d001e00980210076156c00381c500520d1c01e804702d612ac08680fd0e79001e00c800700360074009807700760802009c3470025007601080250019004e0f680210f5605ac269875f0056015c081827d017e02e400981c50219004e01681ed09a600843d5802b00ae040c05f827d0172004c003818d0ebe05ac01d809b17be0dbc00e829905360a4c3a4865d0db200c40a58ae715fe2cac1e08ac0805b00843d5802b002600ec0168145058627ea015c3fb09f6004c0f68007031a134c0b580210076156c015802d01360dbc3a5874900de1514073832f0cea01640c1805a805b07b43af816b027e18f433a802d030e0f8c02c401383da00843d5855b0b0600042c3803b14da2eec5b680350b96070c569818b00ba2054326807d165a004c5d64021809600bc0108053000e06dc0f680390ac20f7c03781bb05722d6403f80a1030a062c00981d4807306dc01c82b9014206f4145804e807306dc15c80a1037a013c148809e805f00e4010c007036e014c0f68b7d05ce28ec51c82b1183a008431f826d04ae2aec5d18065009a01441ac8357102e079c43287b71b460152010c007036e014c0f68b7d183a010c1738a3b14720ac4615809300ce018401082551746079c3db8855193e13c41ac8357102e1e4c432802f00ee0a1c0768dff171500be158842d0c060a1c0178a451715014e003803b036e003e0258bc4800f003c003400b8226002a013c0530015007e00f80270015026e00f843b0015005607980148133064400540978362002a049ca6f0029024608a8014811f16b400a408d835a002a044cbe300150216170800a80ff1bec005406788aa0052032c0ad0029018e1e7801480c3113400a4051889e0052026c453002901062a58014807f0ccc005403b8196002a01bc37d001500862288014803b032400a401b803e2752008c01f13b5003600f892e80130e940054007868e002c00a800d01be001400081a70022001c06583f709062ab410d8bc715a602b405781290276019c08c8bcd16da002407287b7093e1e4432980d1009a01841498b80801b002c00a801f000a0fdc25380070022003400d80010196012c4ef883f108220ec3cc886901e2030c00e81cf00e6015c0ad86531a89007600a81eb169e127c22a807e803701dc0718057009613dc03981cf06ea2b340e58750801b00140088007094e0fdc006807700ae012c03981cf1545003600a800b003e001406584a7001900460038005094e0fdc055834703f6012c00a800b003e032c59781cf00e6015c03b800d81e6277a003c1fb000a129c213841d001a001c00f800b002a180c065804b13be152c2bb883b10d2007431f845504360b245a78221045a073c5c48b7b0292290a003c00b000a129c00680cb001e001c5568aa3039e046c329801105060a34554834d156d00461fb8d44801f0014253804a801b0d1c0b5800d000a129c1fb869d093e111429f851900961a12006c00b002a007c05580050196129c06180ef18ae1e4c1078960800b007c00281fb12ca07ec006800f01b2156c00d400f801a0fdc039800f011210aa007c00b003e00540068073004a0fdc0658005001e00440558051037a00ec0d480771a4203cc4b04011801e00341fb8065020e00342e880cd0021003e006811d03da0044005801f002a02ac00683e11106097403980250196001400788ad12c2004c0798077038d003e408800d801e00dc01080b9001a0a8c0cb8882801b002c00a800f02362a1c0028037004207b463180250292032c019804112ae0f3c57e8bb916f209b401f8c1b0af21ef43cf810b001a0232020c015001e2a1c01080ab004a152c2bb8837103201041e784db08b23074376863f03010106007803718c600144ac4021806e003c196811b1046194c386822b0082018c0d9859d0bb600841834063808200dc2b3800f0236194c06e811b06920214358833a8083003c08d8653006e159c0ec81f301ba0cea01bc00f000a01040078005006e070401940378016005400f80ab004a032c456896101e601dc09a80370242256a020c01f05e2259201bc015003e00944b0811b0152136a007c1fb001e001400cc01f12c9003e0fd838901b100160f68041001e00140938108800b010400785d7000a09b4329806309360c4424c862d01a600dc0d984f507fa00643678c7a80c700140d08040801f002c019800f0142062c002804100de068414581bb06fa2e1c6088b9915ba2dd47248afa801f001415c8040800b002c02080330196069c002837d176a06ec03740058016032c2eb8063001e00145358609053a01ba031c00b0bae032c15382730ac2018c0c581850e9a054439b8bc48083002c00a8033019615b41a384b117722dac1e185cb03a2010c020808f171a09cc055818b15de079c3db87bd0f7e327c3cf83ef06fa05d41ac8f4d018a031c12581310872)) (q (ReplayFast.packedGroup 4 0x40ef81dd043e1a5c39b838e800b00ec00281df03ba054c39e40058002000c00282e919250016001803b0772001c005835100060004002875d0ac60a6c5c740078002000c00383390349001e001875d0001001600185590001000e00280010e3e050c00380010006007c0048097127900261ca80030002026401d88c70045001e0038001000a053a003c9970006000401f812f0076009c044895e800b0524001c005000623e40008699000205e42b38007012a068a003c001000e007c771803b000a224c1ca8048800f00047718005004e2422002c0030002318c002802512bd00160008567000e0e7c00080071e66009400f882312760d2400481b901220012004c00100e6046c2b3800d034605f40bd8081092207cc09e400780023ccc30b801f113d001600289388007001c001800100be00dc42088010ace00ec00483310d620e7c02f883518ea021409580010236159c1a381ed069211ac26984910d621bf41df84cb023e03ac72881650be5003601d80ab017202cc09a801500ee01aa001c003034e073c00080070006017c41a8c75010a04ac04680c3007600dc38f801f006606e403681b7106e2064020869d1eee127c44981ed086a15041a3808f002e2c8414980830089001e00189290002001c18485670e3e239c6aa87b110d2) (ReplayFast.packedGroup 0 0x3470006000401d8005070a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25587 : (runProg 6 (evenMask 217) (s25587,get4 s25587 0) p25587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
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
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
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
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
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
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h40 h60 h64 h78 h84 h87 h90 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25587 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z962 u23 23),Z6298,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1837,Z7789,Z1837,Z1837⟩,Z2626⟩,⟨⟨Z176,Z3866,Z176,Z176⟩,⟨(R u87 Z1176 87),(R Z6868 u64 64),(R u87 Z1176 87),(R u87 Z1176 87)⟩,Z1995,(R (R Z2809 u23 23) u63 63)⟩,⟨⟨(R u65 Z449 65),(R Z4962 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1356 90),(R Z7298 u16 16),(R u90 Z1356 90),(R u90 Z1356 90)⟩,(R u107 Z2238 107),Z2989⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5506 u22 22) u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1584 29),(R Z7511 u64 64),(R u29 Z1584 29),(R u29 Z1584 29)⟩,Z2481,Z3339⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3688,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1022 84),(R Z6490 u64 64),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1877,(R Z7832 u64 64),Z1877,Z1877⟩,Z2681⟩,⟨⟨(R u65 Z231 65),Z4213,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1192 87),(R Z6929 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,Z2076,Z2841⟩,⟨⟨(R u90 Z501 90),(R (R Z5033 u60 60) u124 124),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1398,(R Z7335 u16 16),Z1398,Z1398⟩,(R u107 Z2277 107),(R u109 Z3137 109)⟩,⟨⟨(R u78 Z721 78),(R (R Z5765 u60 60) u124 124),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7617 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2510 113),Z3418⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1038 84),(R Z6730 u64 64),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u109 Z1924 109),Z2736⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4360 u22 22) u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u87 Z1236 87),(R Z7056 u16 16),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u45 (R u43 Z2114 43) 45),Z2877⟩,⟨⟨(R u107 Z556 107),Z5269,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u84 Z1444 84),(R (R Z7364 u16 16) u40 40),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2326 109),Z3209⟩,⟨⟨(R u78 Z804 78),Z5818,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1678,(R Z7675 u40 40),Z1678,Z1678⟩,(R u49 Z2527 49),Z3496⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,(R Z6787 u40 40),Z1131,Z1131⟩,Z1975,Z2773⟩,⟨⟨(R Z348 u72 72),(R (R Z4663 u60 60) u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1339 90),(R Z7152 u40 40),(R u90 Z1339 90),(R u90 Z1339 90)⟩,Z2204,(R u113 Z2921 113)⟩,⟨⟨Z605,Z5305,Z605,Z605⟩,⟨(R u29 Z1492 29),(R Z7392 u16 16),(R u29 Z1492 29),(R u29 Z1492 29)⟩,(R u109 (R u78 Z2362 78) 109),(R u127 Z3298 127)⟩,⟨⟨Z883,(R (R Z5869 u60 60) u124 124),Z883,Z883⟩,⟨Z1772,(R (R Z7758 u40 40) u64 64),Z1772,Z1772⟩,Z2574,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z970 84),Z6410,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1858 u40 40),(R Z7793 u64 64),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨(R u84 Z187 84),Z3875,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 Z1180 87),(R Z6872 u40 40),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R Z2020 u40 40),(R u127 Z2815 127)⟩,⟨⟨Z474,Z4997,Z474,Z474⟩,⟨Z1360,(R Z7308 u16 16),Z1360,Z1360⟩,Z2242,(R Z2993 u124 124)⟩,⟨⟨(R u78 Z705 78),(R (R Z5669 u60 60) u124 124),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u87 Z1606 87),(R Z7551 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R Z2485 u111 111),Z3372⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1026 84),Z6586,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1884,(R Z7837 u40 40),Z1884,Z1884⟩,(R u49 Z2694 49)⟩,⟨⟨Z244,(R (R Z4242 u60 60) u124 124),Z244,Z244⟩,⟨(R u87 Z1196 87),(R Z6970 u64 64),(R u87 Z1196 87),(R u87 Z1196 87)⟩,Z2081,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u90 Z505 90),(R (R Z5048 u60 60) u124 124),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1409,(R Z7339 u16 16),Z1409,Z1409⟩,(R u45 Z2301 45),Z3158⟩,⟨⟨(R Z746 u16 16),Z5772,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1661,(R Z7637 u40 40),Z1661,Z1661⟩,(R u113 Z2514 113),Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,(R Z6758 u40 40),Z1042,Z1042⟩,Z1939,Z2748⟩,⟨⟨(R u8 Z307 8),(R (R Z4503 u60 60) u124 124),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u84 Z1245 84),(R (R Z7062 u16 16) u40 40),(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R u109 (R u107 Z2140 107) 109),Z2881⟩,⟨⟨Z565,(R (R Z5274 u60 60) u124 124),Z565,Z565⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R Z7371 u16 16) u40 40),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,(R u45 Z2330 45),(R u127 Z3241 127)⟩,⟨⟨(R u78 Z815 78),(R (R Z5829 u60 60) u124 124),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7684 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2531 49),Z3505⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,(R Z6817 u64 64),Z1135,Z1135⟩,Z1982,Z2778⟩,⟨⟨(R u8 Z365 8),(R (R Z4700 u60 60) u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1343 90),(R Z7179 u16 16),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u43 Z2216 43),(R u113 Z2937 113)⟩,⟨⟨Z613,(R Z5467 u22 22),Z613,Z613⟩,⟨(R u90 Z1556 90),(R Z7422 u64 64),(R u90 Z1556 90),(R u90 Z1556 90)⟩,(R u45 (R u43 Z2383 43) 45),Z3306⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z6007 u40 40),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1779,Z7774,Z1779,Z1779⟩,(R u49 Z2587 49),Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z981 87),(R Z6426 u40 40),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1863 u40 40),(R Z7804 u40 40),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R (R Z2654 u20 20) u60 60)⟩,⟨⟨(R u1 Z200 1),(R (R Z3962 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1184 87),(R Z6883 u64 64),(R u87 Z1184 87),(R u87 Z1184 87)⟩,Z2029,(R u87 Z2823 87)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5015,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1368,(R Z7320 u16 16),Z1368,Z1368⟩,(R u43 Z2247 43),(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u78 Z711 78),(R (R Z5684 u60 60) u124 124),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u127 (R u87 Z1616 87) 127),Z7584,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,(R u49 Z2496 49),Z3382⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1030 84),(R Z6606 u40 40),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1888,(R Z7845 u64 64),Z1888,Z1888⟩,(R u113 Z2713 113)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4346 u22 22),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1201,(R Z7003 u40 40),Z1201,Z1201⟩,Z2089,Z2867⟩,⟨⟨(R u43 Z525 43),(R Z5213 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1413,(R Z7344 u16 16),Z1413,Z1413⟩,(R u109 Z2314 109),(R Z3182 u64 64)⟩,⟨⟨Z750,(R (R Z5783 u60 60) u124 124),Z750,Z750⟩,⟨Z1669,Z7656,Z1669,Z1669⟩,(R u113 Z2518 113),Z3464⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1093 u93 93),(R Z6768 u16 16),(R Z1093 u93 93),(R Z1093 u93 93)⟩,Z1960,(R Z2759 u22 22)⟩,⟨⟨(R Z326 u23 23),Z4608,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u90 Z1284 90),(R Z7112 u40 40),(R u90 Z1284 90),(R u90 Z1284 90)⟩,Z2176,Z2886⟩,⟨⟨(R Z588 u16 16),(R (R Z5289 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1471 29),(R (R Z7383 u16 16) u40 40),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2335 45),(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5844 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1748,(R Z7704 u64 64),Z1748,Z1748⟩,(R u113 Z2551 113),Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,(R Z6838 u64 64),Z1141,Z1141⟩,Z1987,Z2782⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z4724 u60 60) u124 124),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u90 Z1347 90),(R Z7237 u64 64),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u43 Z2225 43),Z2963⟩,⟨⟨Z617,(R Z5483 u22 22),Z617,Z617⟩,⟨(R u90 (R u78 Z1562 78) 90),Z7457,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,(R (R Z2456 u40 40) u64 64),Z3318⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z6166 u64 64),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1784,Z7778,Z1784,Z1784⟩,(R u113 Z2602 113),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1018 84),Z6442,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1870,(R Z7816 u64 64),Z1870,Z1870⟩,(R u84 Z2667 84)⟩,⟨⟨(R u65 Z221 65),Z4116,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1188 87),(R Z6917 u16 16),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R Z2044 u111 111),(R u127 (R u87 Z2831 87) 127)⟩,⟨⟨(R u78 Z496 78),(R (R Z5026 u60 60) u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1384,(R (R Z7326 u16 16) u40 40),Z1384,Z1384⟩,(R u107 Z2270 107),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u78 Z717 78),(R (R Z5702 u60 60) u124 124),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1626,(R Z7606 u40 40),Z1626,Z1626⟩,(R u113 Z2506 113),Z3399⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1034 84),(R (R Z6669 u40 40) u64 64),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u45 Z1898 45),(R u113 Z2720 113)⟩,⟨⟨(R u78 Z290 78),(R Z4355 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1229 87),(R Z7021 u64 64),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R Z2099 u72 72),Z2872⟩,⟨⟨(R u107 Z547 107),Z5251,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1439 u20 20) u26 26) u60 60),(R Z7358 u16 16),(R (R (R Z1439 u20 20) u26 26) u60 60),(R (R (R Z1439 u20 20) u26 26) u60 60)⟩,(R u109 Z2322 109),Z3199⟩,⟨⟨(R Z773 u111 111),(R (R Z5804 u60 60) u124 124),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1673,(R Z7667 u40 40),Z1673,Z1673⟩,(R u49 Z2523 49),Z3489⟩⟩,⟨⟨⟨Z87,Z3816,Z87,Z87⟩,⟨Z1127,(R (R Z6773 u16 16) u40 40),Z1127,Z1127⟩,(R Z1966 u40 40),Z2768⟩,⟨⟨(R u87 Z343 87),(R (R Z4638 u60 60) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1335 90),Z7141,(R u90 Z1335 90),(R u90 Z1335 90)⟩,Z2196,Z2892⟩,⟨⟨Z596,(R (R Z5300 u60 60) u124 124),Z596,Z596⟩,⟨(R u29 Z1475 29),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2358 109),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5857 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,(R Z7729 u64 64),Z1768,Z1768⟩,(R u113 Z2555 113),Z3546⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3848,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1145,(R Z6855 u64 64),Z1145,Z1145⟩,Z1991,Z2786⟩,⟨⟨(R u1 Z414 1),(R (R Z4934 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1351 90),(R Z7264 u64 64),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u107 Z2230 107),(R (R Z2972 u26 26) u60 60)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z5496 u22 22) u60 60) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1572,(R Z7468 u40 40),Z1572,Z1572⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3324⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z6242 u16 16),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u107 Z1818 107),(R Z7783 u40 40),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2612 113),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u84 Z967 84) 87),Z6350,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1840,(R Z7790 u64 64),Z1840,Z1840⟩,Z2628⟩,⟨⟨(R u84 Z177 84),Z3868,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1177 87),(R Z6869 u40 40),(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z1996,(R Z2810 u23 23)⟩,⟨⟨Z455,(R (R (R Z4963 u22 22) u60 60) u124 124),Z455,Z455⟩,⟨(R u90 Z1357 90),(R (R Z7301 u16 16) u40 40),(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u107 Z2239 107),(R u90 Z2990 90)⟩,⟨⟨(R u78 Z698 78),Z5664,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u87 Z1603 87),Z7535,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R Z2482 u111 111),Z3341⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1023 84),Z6514,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1878,(R Z7833 u40 40),Z1878,Z1878⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z232 65),Z4214,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1193 87),(R (R Z6931 u16 16) u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2077,Z2844⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5034,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1399,(R Z7336 u16 16),Z1399,Z1399⟩,(R Z2294 u124 124),(R u109 Z3139 109)⟩,⟨⟨(R u78 Z722 78),Z5766,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7622 u40 40) u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2511 113),Z3432⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1039 84),(R Z6732 u16 16),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u109 Z1925 109),Z2737⟩,⟨⟨Z300,Z4476,Z300,Z300⟩,⟨(R u84 Z1238 84),(R Z7057 u16 16),(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u45 (R u43 Z2115 43) 45),Z2878⟩,⟨⟨(R u107 Z557 107),Z5270,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u84 Z1447 84),(R Z7366 u16 16),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2327 109),Z3210⟩,⟨⟨(R u78 Z806 78),(R (R Z5820 u60 60) u124 124),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7676 u40 40),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2528 49),Z3498⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1132,(R Z6792 u64 64),Z1132,Z1132⟩,Z1976,Z2775⟩,⟨⟨(R u8 Z354 8),(R (R Z4664 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1340 90),(R (R Z7162 u40 40) u64 64),(R u90 Z1340 90),(R u90 Z1340 90)⟩,Z2206,(R u113 Z2924 113)⟩,⟨⟨Z608,(R (R Z5307 u60 60) u124 124),Z608,Z608⟩,⟨Z1519,(R (R Z7394 u16 16) u64 64),Z1519,Z1519⟩,(R u109 Z2363 109),(R u127 Z3299 127)⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z5978,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1773,(R Z7765 u64 64),Z1773,Z1773⟩,Z2575,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3637,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z971 84),Z6414,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1859 u40 40),(R Z7795 u64 64),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R Z2651 u20 20)⟩,⟨⟨(R Z189 u72 72),Z3878,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1181 87),(R (R Z6873 u40 40) u64 64),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R Z2021 u40 40),(R u127 Z2818 127)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4999 u60 60) u124 124),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1361,(R (R Z7314 u16 16) u40 40),Z1361,Z1361⟩,(R u43 Z2243 43),Z2999⟩,⟨⟨(R u78 Z708 78),Z5670,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R (R Z7556 u40 40) u64 64),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,(R u49 Z2490 49),Z3375⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1027 84),(R Z6597 u64 64),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1885,(R (R Z7839 u40 40) u64 64),Z1885,Z1885⟩,(R u49 Z2700 49)⟩,⟨⟨Z247,(R (R Z4244 u60 60) u124 124),Z247,Z247⟩,⟨(R u87 Z1197 87),(R Z6976 u40 40),(R u87 Z1197 87),(R u87 Z1197 87)⟩,Z2083,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨Z512,Z5049,Z512,Z512⟩,⟨Z1410,(R Z7340 u16 16),Z1410,Z1410⟩,(R u45 Z2309 45),Z3176⟩,⟨⟨(R Z747 u16 16),(R (R Z5776 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1664,(R Z7642 u64 64),Z1664,Z1664⟩,(R u113 Z2515 113),Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z6764 u16 16),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,Z1943,Z2751⟩,⟨⟨(R u8 Z309 8),(R (R Z4504 u60 60) u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1254,(R Z7065 u16 16),Z1254,Z1254⟩,(R u109 (R u107 Z2141 107) 109),Z2882⟩,⟨⟨Z579,Z5275,Z579,Z579⟩,⟨(R u29 Z1467 29),(R Z7372 u16 16),(R u29 Z1467 29),(R u29 Z1467 29)⟩,(R u45 Z2331 45),(R u127 Z3246 127)⟩,⟨⟨(R u78 Z816 78),(R (R Z5832 u60 60) u124 124),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7686 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2532 49),Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1136,(R Z6823 u40 40),Z1136,Z1136⟩,Z1984,Z2779⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R Z4710 u60 60) u124 124),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u90 Z1344 90),(R (R Z7182 u16 16) u40 40),(R u90 Z1344 90),(R u90 Z1344 90)⟩,(R u43 Z2218 43),Z2942⟩,⟨⟨Z614,(R (R (R Z5470 u22 22) u60 60) u124 124),Z614,Z614⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z7428 u40 40),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,(R u45 (R u43 Z2393 43) 45),Z3310⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z6050,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1780,(R Z7775 u64 64),Z1780,Z1780⟩,(R u49 Z2588 49),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,Z6430,Z982,Z982⟩,⟨Z1864,(R (R Z7807 u40 40) u64 64),Z1864,Z1864⟩,(R u84 Z2661 84)⟩,⟨⟨(R u1 Z206 1),Z4074,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1185 87),(R Z6885 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2032,(R u127 (R u87 Z2828 87) 127)⟩,⟨⟨(R u78 Z486 78),Z5016,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1369,(R Z7321 u16 16),Z1369,Z1369⟩,(R u43 Z2249 43),(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u78 Z712 78),(R (R Z5690 u60 60) u124 124),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u127 Z1617 127),(R Z7587 u64 64),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u49 Z2499 49),Z3392⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1031 84),Z6610,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1889,(R Z7847 u64 64),Z1889,Z1889⟩,(R u113 Z2714 113)⟩,⟨⟨(R u78 Z281 78),(R Z4348 u22 22),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u8 Z1221 8),Z7005,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2092,Z2868⟩,⟨⟨(R u43 Z531 43),(R Z5218 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1419,(R Z7345 u16 16),Z1419,Z1419⟩,(R u109 Z2315 109),Z3186⟩,⟨⟨Z755,(R (R Z5786 u60 60) u124 124),Z755,Z755⟩,⟨Z1670,(R Z7659 u64 64),Z1670,Z1670⟩,(R u113 Z2519 113),Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1122,(R Z6770 u16 16),Z1122,Z1122⟩,Z1961,(R Z2760 u22 22)⟩,⟨⟨(R u87 Z340 87),(R (R Z4610 u60 60) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1290 90),(R Z7117 u64 64),(R u90 Z1290 90),(R u90 Z1290 90)⟩,Z2177,Z2888⟩,⟨⟨(R Z590 u16 16),Z5290,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1472 29),(R (R Z7384 u16 16) u40 40),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u45 Z2337 45),(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5847 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z7708,Z1754,Z1754⟩,(R u113 Z2552 113),Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,(R Z6842 u40 40),Z1142,Z1142⟩,Z1988,Z2783⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4922 u22 22),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u90 Z1348 90),Z7257,(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u107 Z2226 107),(R (R Z2968 u26 26) u60 60)⟩,⟨⟨Z618,(R (R (R Z5485 u22 22) u60 60) u124 124),Z618,Z618⟩,⟨(R u90 Z1563 90),(R Z7460 u64 64),(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R (R Z2457 u16 16) u40 40),Z3320⟩,⟨⟨(R u90 Z926 90),Z6182,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u43 Z1789 43),Z7779,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2603 113),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1019 84),(R Z6446 u64 64),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1874,(R Z7819 u40 40),Z1874,Z1874⟩,(R u84 Z2670 84)⟩,⟨⟨(R u65 Z225 65),(R Z4194 u22 22),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1189 87),(R Z6918 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R Z2046 u111 111),(R u87 Z2832 87)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5027,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1385,(R (R Z7331 u16 16) u64 64),Z1385,Z1385⟩,(R u107 Z2272 107),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u78 Z718 78),(R (R Z5705 u60 60) u124 124),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1627,Z7608,Z1627,Z1627⟩,(R u113 Z2507 113),Z3412⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1035 84),(R (R Z6671 u40 40) u64 64),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u45 Z1899 45),(R u113 Z2725 113)⟩,⟨⟨(R u78 Z291 78),(R (R (R Z4357 u22 22) u60 60) u124 124),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1231 87),(R (R Z7026 u40 40) u64 64),(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R Z2100 u72 72),Z2874⟩,⟨⟨(R u107 Z548 107),Z5252,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1440 90),(R (R Z7361 u16 16) u64 64),(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u109 Z2323 109),Z3206⟩,⟨⟨(R Z774 u111 111),(R (R Z5808 u60 60) u124 124),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1674,(R Z7672 u64 64),Z1674,Z1674⟩,(R u49 Z2524 49),Z3491⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨Z1128,(R Z6775 u16 16),Z1128,Z1128⟩,(R Z1967 u40 40),Z2769⟩,⟨⟨Z344,(R (R Z4640 u60 60) u124 124),Z344,Z344⟩,⟨(R u90 Z1336 90),(R Z7144 u64 64),(R u90 Z1336 90),(R u90 Z1336 90)⟩,Z2201,Z2893⟩,⟨⟨Z602,Z5301,Z602,Z602⟩,⟨(R u29 Z1477 29),(R Z7388 u16 16),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 (R u78 Z2359 78) 109),(R u127 Z3292 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5860 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1769,Z7737,Z1769,Z1769⟩,(R u113 Z2556 113),Z3547⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3849,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1146,(R Z6857 u40 40),Z1146,Z1146⟩,Z1992,Z2787⟩,⟨⟨(R u65 Z434 65),Z4935,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1353 90),(R Z7266 u40 40),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u107 Z2232 107),Z2978⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5499 u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u29 Z1573 29),(R Z7473 u64 64),(R u29 Z1573 29),(R u29 Z1573 29)⟩,Z2478,Z3325⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z6246 u16 16),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u107 Z1819 107),(R Z7784 u40 40),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2614 113),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 (R u84 Z968 84) 87),Z6402,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1851,Z7791,Z1851,Z1851⟩,Z2634⟩,⟨⟨(R u84 Z181 84),Z3873,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1178 87),(R Z6870 u40 40),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R Z2017 u40 40),(R (R Z2811 u23 23) u63 63)⟩,⟨⟨Z459,Z4992,Z459,Z459⟩,⟨(R u90 Z1358 90),(R Z7303 u16 16),(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u107 Z2240 107),(R u90 Z2991 90)⟩,⟨⟨(R u78 Z699 78),Z5665,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1604,(R Z7538 u64 64),Z1604,Z1604⟩,(R Z2483 u111 111),Z3351⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1024 84),(R Z6578 u40 40),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1879,(R Z7834 u40 40),Z1879,Z1879⟩,(R u49 Z2687 49)⟩,⟨⟨(R u65 Z233 65),Z4215,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1194 87),(R Z6945 u64 64),(R u87 Z1194 87),(R u87 Z1194 87)⟩,Z2078,Z2847⟩,⟨⟨(R u78 Z503 78),(R (R Z5039 u60 60) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1407,(R (R Z7337 u16 16) u40 40),Z1407,Z1407⟩,(R u45 Z2299 45),(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u78 Z723 78),Z5768,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7626 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2512 113),Z3433⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1040 84),(R Z6742 u40 40),(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R u109 Z1930 109),Z2742⟩,⟨⟨(R u8 Z302 8),(R (R Z4501 u60 60) u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u84 Z1240 84),(R Z7059 u16 16),(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u109 (R u107 Z2129 107) 109),Z2879⟩,⟨⟨(R u107 Z558 107),Z5271,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z7367 u16 16),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,(R (R u109 Z2328 109) u111 111),(R u127 Z3238 127)⟩,⟨⟨(R u78 Z807 78),(R (R Z5825 u60 60) u124 124),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7677 u40 40) u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2529 49),Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1133,(R Z6800 u40 40),Z1133,Z1133⟩,Z1979,Z2776⟩,⟨⟨(R u8 Z356 8),(R (R Z4684 u60 60) u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1341 90),(R Z7166 u64 64),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u43 Z2212 43),(R u113 Z2928 113)⟩,⟨⟨Z609,(R (R Z5310 u60 60) u124 124),Z609,Z609⟩,⟨(R u29 Z1523 29),(R (R Z7396 u16 16) u64 64),(R u29 Z1523 29),(R u29 Z1523 29)⟩,(R u109 (R u78 Z2364 78) 109),(R u127 Z3300 127)⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z6005 u40 40),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1774,Z7769,Z1774,Z1774⟩,(R u49 Z2576 49),Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z979 87),Z6418,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1860 u40 40),(R Z7796 u64 64),(R Z1860 u40 40),(R Z1860 u40 40)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z194,Z3879,Z194,Z194⟩,⟨(R u87 Z1182 87),(R Z6877 u64 64),(R u87 Z1182 87),(R u87 Z1182 87)⟩,Z2025,(R u127 Z2821 127)⟩,⟨⟨(R Z481 u14 14),Z5000,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1362,(R Z7316 u16 16),Z1362,Z1362⟩,(R u43 Z2244 43),(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u78 Z709 78),(R (R Z5677 u60 60) u124 124),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u127 Z1608 127),(R Z7572 u40 40),(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R u49 Z2491 49),Z3378⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1028 84),(R Z6598 u64 64),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1886,(R (R Z7841 u40 40) u64 64),Z1886,Z1886⟩,(R u113 Z2708 113)⟩,⟨⟨(R u8 Z251 8),Z4246,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u87 Z1198 87),(R Z6981 u64 64),(R u87 Z1198 87),(R u87 Z1198 87)⟩,Z2086,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R u43 Z519 43),(R (R Z5051 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1411,(R Z7341 u16 16),Z1411,Z1411⟩,(R u45 Z2310 45),(R Z3179 u64 64)⟩,⟨⟨(R Z748 u16 16),Z5777,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1667,(R Z7651 u64 64),Z1667,Z1667⟩,(R u113 Z2516 113),Z3462⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1071 87),(R Z6765 u16 16),(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z1949,(R Z2756 u22 22)⟩,⟨⟨Z315,(R (R Z4578 u60 60) u124 124),Z315,Z315⟩,⟨(R Z1278 u26 26),(R (R Z7067 u16 16) u64 64),(R Z1278 u26 26),(R Z1278 u26 26)⟩,Z2155,Z2883⟩,⟨⟨(R Z586 u16 16),(R (R Z5282 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z7377 u16 16) u40 40),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2332 45),(R u127 Z3250 127)⟩,⟨⟨(R u78 Z819 78),(R (R Z5835 u60 60) u124 124),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1731,(R Z7687 u64 64),Z1731,Z1731⟩,(R u113 Z2549 113),Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,(R Z6828 u64 64),Z1137,Z1137⟩,Z1985,Z2780⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R (R Z4712 u60 60) u124 124),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R u90 Z1345 90),(R (R Z7187 u16 16) u64 64),(R u90 Z1345 90),(R u90 Z1345 90)⟩,(R u43 Z2222 43),Z2946⟩,⟨⟨Z615,(R Z5473 u22 22),Z615,Z615⟩,⟨(R u78 Z1559 78),(R Z7433 u64 64),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u45 (R u43 Z2395 43) 45),(R Z3316 u124 124)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z6098 u64 64),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1781,(R Z7776 u40 40),Z1781,Z1781⟩,(R u49 Z2590 49),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3660,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1016 84),Z6434,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1866,(R Z7811 u64 64),Z1866,Z1866⟩,(R u84 Z2664 84)⟩,⟨⟨(R u1 Z211 1),(R (R Z4110 u60 60) u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1186 87),(R Z6895 u40 40),(R u87 Z1186 87),(R u87 Z1186 87)⟩,Z2038,(R u87 Z2829 87)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5018 u60 60) u124 124),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1371,(R Z7323 u16 16),Z1371,Z1371⟩,(R u43 Z2251 43),(R u107 Z3045 107)⟩,⟨⟨(R u78 Z714 78),(R (R Z5695 u60 60) u124 124),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u127 (R u87 Z1618 87) 127),Z7601,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,(R u49 Z2500 49),Z3395⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1032 84),Z6637,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1890,(R Z7848 u64 64),Z1890,Z1890⟩,(R u113 Z2718 113)⟩,⟨⟨(R u78 Z282 78),(R Z4350 u22 22),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z7008 u64 64),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,(R Z2097 u72 72),Z2869⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5219 u22 22) u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1435 u20 20) u26 26) u60 60),(R (R Z7347 u16 16) u40 40),(R (R (R Z1435 u20 20) u26 26) u60 60),(R (R (R Z1435 u20 20) u26 26) u60 60)⟩,(R u109 Z2316 109),Z3189⟩,⟨⟨Z758,(R (R Z5793 u60 60) u124 124),Z758,Z758⟩,⟨Z1671,(R Z7661 u40 40),Z1671,Z1671⟩,(R u113 Z2520 113),Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R Z6771 u16 16),Z1124,Z1124⟩,Z1962,Z2762⟩,⟨⟨Z341,(R (R Z4612 u60 60) u124 124),Z341,Z341⟩,⟨(R Z1306 u93 93),(R Z7127 u64 64),(R Z1306 u93 93),(R Z1306 u93 93)⟩,Z2178,Z2889⟩,⟨⟨(R Z591 u16 16),(R (R Z5295 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z7385 u16 16) u40 40),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2356 109),(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5850 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R Z7711 u64 64),Z1755,Z1755⟩,(R u113 Z2553 113),Z3525⟩⟩,⟨⟨⟨Z139,Z3845,Z139,Z139⟩,⟨Z1143,(R Z6850 u40 40),Z1143,Z1143⟩,Z1989,Z2784⟩,⟨⟨Z406,Z4927,Z406,Z406⟩,⟨(R u90 Z1349 90),Z7260,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u107 Z2228 107),(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5491 u22 22) u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z7462 u40 40),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,(R (R Z2458 u16 16) u64 64),Z3321⟩,⟨⟨(R u90 Z927 90),(R Z6234 u16 16),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u43 Z1792 43),(R Z7781 u64 64),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2604 113),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1020 84),(R Z6469 u40 40),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1875,(R (R Z7822 u40 40) u64 64),Z1875,Z1875⟩,(R u84 Z2673 84)⟩,⟨⟨(R u65 Z226 65),(R Z4196 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1190 87),(R Z6920 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R Z2047 u111 111),(R u127 (R u87 Z2833 87) 127)⟩,⟨⟨(R u78 Z498 78),Z5031,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1387,(R Z7332 u16 16),Z1387,Z1387⟩,(R u107 Z2273 107),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u78 Z719 78),(R (R Z5758 u60 60) u124 124),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1630,(R Z7611 u64 64),Z1630,Z1630⟩,(R u113 Z2508 113),Z3413⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1036 84),(R Z6715 u16 16),(R u84 Z1036 84),(R u84 Z1036 84)⟩,Z1913,(R u113 Z2726 113)⟩,⟨⟨Z292,(R (R (R Z4358 u22 22) u60 60) u124 124),Z292,Z292⟩,⟨(R u87 (R u84 Z1232 84) 87),(R Z7030 u64 64),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,(R Z2101 u72 72),Z2875⟩,⟨⟨(R u107 Z551 107),(R (R Z5255 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z7362 u16 16),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,(R u109 Z2324 109),Z3207⟩,⟨⟨(R Z775 u111 111),(R (R Z5811 u60 60) u124 124),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1675,(R Z7673 u40 40),Z1675,Z1675⟩,(R u49 Z2525 49),Z3493⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1129,(R Z6776 u16 16),Z1129,Z1129⟩,(R Z1969 u40 40),Z2770⟩,⟨⟨(R u87 Z345 87),(R (R Z4661 u60 60) u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1337 90),(R Z7146 u40 40),(R u90 Z1337 90),(R u90 Z1337 90)⟩,Z2202,(R u49 Z2902 49)⟩,⟨⟨Z603,Z5303,Z603,Z603⟩,⟨(R u29 Z1489 29),(R Z7389 u16 16),(R u29 Z1489 29),(R u29 Z1489 29)⟩,(R u109 Z2360 109),(R u127 Z3293 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5863 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,(R Z7740 u64 64),Z1770,Z1770⟩,(R u113 Z2557 113),Z3553⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3854,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1147,(R Z6862 u64 64),Z1147,Z1147⟩,Z1993,Z2790⟩,⟨⟨(R u65 Z440 65),(R Z4960 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1354 90),(R Z7272 u40 40),(R u90 Z1354 90),(R u90 Z1354 90)⟩,(R u107 Z2233 107),(R u90 Z2979 90)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z5500 u22 22) u60 60) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u29 Z1575 29),(R (R Z7478 u40 40) u64 64),(R u29 Z1575 29),(R u29 Z1575 29)⟩,Z2479,Z3326⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z6266 u16 16),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u107 Z1827 107),(R (R Z7786 u40 40) u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2616 113),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 (R u84 Z969 84) 87),Z6406,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1853,Z7792,Z1853,Z1853⟩,Z2640⟩,⟨⟨Z182,Z3874,Z182,Z182⟩,⟨(R u87 Z1179 87),(R Z6871 u40 40),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R Z2018 u40 40),(R (R Z2812 u23 23) u63 63)⟩,⟨⟨Z463,Z4994,Z463,Z463⟩,⟨(R u90 Z1359 90),(R (R Z7306 u16 16) u64 64),(R u90 Z1359 90),(R u90 Z1359 90)⟩,(R (R u107 Z2241 107) u111 111),(R u90 Z2992 90)⟩,⟨⟨(R u78 Z702 78),Z5666,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u127 Z1605 127),(R Z7540 u40 40),(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R Z2484 u111 111),Z3357⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1025 84),Z6582,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1882,(R (R Z7836 u40 40) u64 64),Z1882,Z1882⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z239 65),Z4216,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1195 87),(R Z6958 u64 64),(R u87 Z1195 87),(R u87 Z1195 87)⟩,Z2080,Z2853⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5044 u60 60) u124 124),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1408,(R Z7338 u16 16),Z1408,Z1408⟩,(R u45 Z2300 45),(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z724,(R (R Z5771 u60 60) u124 124),Z724,Z724⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z7631 u64 64),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u113 Z2513 113),Z3434⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1041 84),(R Z6747 u64 64),(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u109 Z1931 109),Z2746⟩,⟨⟨(R u8 Z305 8),(R (R Z4502 u60 60) u124 124),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1242,(R Z7060 u16 16),Z1242,Z1242⟩,(R u109 (R u107 Z2139 107) 109),Z2880⟩,⟨⟨Z559,Z5272,Z559,Z559⟩,⟨(R u90 Z1451 90),(R (R Z7369 u16 16) u64 64),(R u90 Z1451 90),(R u90 Z1451 90)⟩,Z2329,(R u127 Z3239 127)⟩,⟨⟨Z813,Z5828,Z813,Z813⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7681 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2530 49),Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1134,(R Z6812 u40 40),Z1134,Z1134⟩,Z1981,Z2777⟩,⟨⟨(R u8 Z359 8),(R (R Z4698 u60 60) u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1342 90),(R Z7176 u16 16),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u43 Z2214 43),(R u113 Z2934 113)⟩,⟨⟨Z612,(R (R (R Z5451 u22 22) u60 60) u124 124),Z612,Z612⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z7397 u16 16) u64 64),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u109 (R u78 Z2365 78) 109),Z3304⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z6006 u40 40),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1778,Z7772,Z1778,Z1778⟩,(R u49 Z2579 49),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z980 87),Z6422,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1862 u40 40),(R Z7803 u40 40),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R (R Z2653 u20 20) u60 60)⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1183 87),(R Z6880 u64 64),(R u87 Z1183 87),(R u87 Z1183 87)⟩,Z2028,(R u127 (R u87 Z2822 87) 127)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5013,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1365,(R (R Z7319 u16 16) u64 64),Z1365,Z1365⟩,(R u43 Z2246 43),(R u107 Z3041 107)⟩,⟨⟨(R u78 Z710 78),Z5682,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u87 Z1615 87),(R Z7577 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u49 Z2495 49),Z3380⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨(R u84 Z1029 84),(R Z6599 u64 64),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1887,(R (R Z7842 u40 40) u64 64),Z1887,Z1887⟩,(R u113 Z2712 113)⟩,⟨⟨(R u8 Z260 8),Z4248,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u87 Z1199 87),(R Z6991 u64 64),(R u87 Z1199 87),(R u87 Z1199 87)⟩,Z2087,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R u43 Z522 43),(R (R Z5054 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1412,(R (R Z7342 u16 16) u64 64),Z1412,Z1412⟩,(R u45 Z2312 45),(R Z3181 u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R Z5780 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1668,(R Z7654 u40 40),Z1668,Z1668⟩,(R u113 Z2517 113),Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1072 87),(R Z6767 u16 16),(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z1950,(R Z2757 u22 22)⟩,⟨⟨Z318,(R (R Z4580 u60 60) u124 124),Z318,Z318⟩,⟨(R u90 Z1283 90),(R Z7081 u64 64),(R u90 Z1283 90),(R u90 Z1283 90)⟩,Z2175,Z2885⟩,⟨⟨(R Z587 u16 16),Z5283,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z7382 u16 16) u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2334 45),(R u127 Z3252 127)⟩,⟨⟨(R Z828 u72 72),(R (R Z5840 u60 60) u124 124),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1742,Z7701,Z1742,Z1742⟩,(R u113 Z2550 113),Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3833,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,(R Z6833 u40 40),Z1140,Z1140⟩,Z1986,Z2781⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R Z4722 u60 60) u124 124),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u90 Z1346 90),(R Z7232 u40 40),(R u90 Z1346 90),(R u90 Z1346 90)⟩,(R u43 Z2223 43),Z2952⟩,⟨⟨Z616,(R (R (R Z5478 u22 22) u60 60) u124 124),Z616,Z616⟩,⟨(R u78 Z1561 78),Z7453,(R u78 Z1561 78),(R u78 Z1561 78)⟩,Z2435,Z3317⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z6118,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1782,Z7777,Z1782,Z1782⟩,(R u49 Z2591 49),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),Z6438,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1867,(R Z7814 u64 64),Z1867,Z1867⟩,Z2666⟩,⟨⟨(R u1 Z213 1),(R (R Z4112 u60 60) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1187 87),(R Z6900 u64 64),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R Z2043 u111 111),(R u127 Z2830 127)⟩,⟨⟨(R u78 Z492 78),Z5019,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1377,(R Z7324 u16 16),Z1377,Z1377⟩,(R u107 Z2269 107),Z3105⟩,⟨⟨(R u78 Z715 78),(R (R Z5699 u60 60) u124 124),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1625,(R Z7604 u64 64),Z1625,Z1625⟩,(R u49 Z2505 49),Z3397⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1033 84),(R Z6658 u40 40),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u45 Z1892 45),(R Z7850 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2719 113)⟩,⟨⟨Z283,(R Z4352 u22 22),Z283,Z283⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z7015 u64 64),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,(R Z2098 u72 72),Z2870⟩,⟨⟨(R u107 Z545 107),Z5248,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1437 u20 20) u26 26) u60 60),(R (R Z7356 u16 16) u40 40),(R (R (R Z1437 u20 20) u26 26) u60 60),(R (R (R Z1437 u20 20) u26 26) u60 60)⟩,(R u109 Z2317 109),Z3195⟩,⟨⟨(R Z772 u111 111),(R (R Z5799 u60 60) u124 124),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1672,(R Z7666 u64 64),Z1672,Z1672⟩,(R u113 Z2521 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,(R Z6772 u16 16),Z1125,Z1125⟩,(R Z1964 u40 40),Z2764⟩,⟨⟨(R u87 Z342 87),Z4616,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1334 90),(R Z7139 u40 40),(R u90 Z1334 90),(R u90 Z1334 90)⟩,Z2195,Z2891⟩,⟨⟨Z592,Z5298,Z592,Z592⟩,⟨(R u29 Z1474 29),(R (R Z7386 u16 16) u40 40),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2357 109),(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5854 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R (R Z7722 u40 40) u64 64),Z1756,Z1756⟩,(R u113 Z2554 113),Z3545⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨Z1144,Z6852,Z1144,Z1144⟩,Z1990,Z2785⟩,⟨⟨(R u1 Z408 1),Z4928,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1350 90),Z7261,(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u107 Z2229 107),(R Z2971 u26 26)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5494 u22 22),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u78 Z1565 78),(R Z7467 u64 64),(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3322⟩,⟨⟨Z936,(R Z6238 u16 16),Z936,Z936⟩,⟨(R u107 Z1815 107),(R Z7782 u40 40),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2605 113),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1021 84),(R Z6470 u40 40),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1876,(R Z7829 u64 64),Z1876,Z1876⟩,(R Z2675 u124 124)⟩,⟨⟨(R u65 Z227 65),Z4206,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1191 87),(R (R Z6926 u16 16) u40 40),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R Z2048 u111 111),Z2840⟩,⟨⟨(R u90 Z499 90),Z5032,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1388,(R Z7334 u16 16),Z1388,Z1388⟩,(R u107 Z2275 107),(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u78 Z720 78),Z5763,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1636,(R Z7612 u40 40),Z1636,Z1636⟩,(R u113 Z2509 113),Z3417⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1037 84),(R Z6725 u40 40),(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R u109 Z1918 109),Z2734⟩,⟨⟨(R u78 Z293 78),(R (R (R Z4359 u22 22) u60 60) u124 124),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R Z7053 u16 16),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,(R u45 (R u43 Z2103 43) 45),Z2876⟩,⟨⟨(R u107 Z554 107),Z5256,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1442 90),(R Z7363 u16 16),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u109 Z2325 109),Z3208⟩,⟨⟨(R Z776 u111 111),(R (R Z5814 u60 60) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1677,(R Z7674 u40 40),Z1677,Z1677⟩,(R u49 Z2526 49),Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,(R (R Z6778 u16 16) u64 64),Z1130,Z1130⟩,Z1973,Z2771⟩,⟨⟨(R u87 Z346 87),(R (R Z4662 u60 60) u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1338 90),(R Z7151 u64 64),(R u90 Z1338 90),(R u90 Z1338 90)⟩,Z2203,Z2916⟩,⟨⟨Z604,(R (R Z5304 u60 60) u124 124),Z604,Z604⟩,⟨(R u29 Z1490 29),(R (R Z7391 u16 16) u64 64),(R u29 Z1490 29),(R u29 Z1490 29)⟩,(R u109 Z2361 109),(R u127 Z3294 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5866 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R Z7755 u40 40),Z1771,Z1771⟩,(R u113 Z2558 113),Z3555⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3861,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1175 87),(R Z6863 u40 40),(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z1994,Z2793⟩,⟨⟨(R u65 Z446 65),(R Z4961 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1355 90),(R Z7295 u16 16),(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u107 Z2234 107),(R u90 Z2982 90)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5503 u22 22) u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1578,(R Z7506 u40 40),Z1578,Z1578⟩,Z2480,Z3328⟩,⟨⟨(R Z960 u20 20),(R Z6282 u16 16),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u107 Z1828 107),Z7787,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2617 113),Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25587 ok25587)
