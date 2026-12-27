import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s32251 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408159) (lf 9003056040948131495986) (lf 90117)) (node (lf 999903581552459926) (lf 837748703581650960) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705567) (lf 13825409102) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056395) (lf 6493884492663606050824) (lf 2056395) (lf 2056395))) (node (node (lf 110511187370119) (lf 3408215) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055131685) (lf 7527136356769936703512) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 954863184614424630) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 8560027917512914272268) (lf 15638241477) (lf 15638241477))) (node (node (lf 927828394321764490) (lf 900827138058944536) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8929043885775664726162) (lf 918839882200645660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 1044951121154342920) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983758) (lf 114360215797796) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136283269) (lf 1008913531397734458) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543159) (lf 113261241024556) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 950367284521107492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007731) (lf 6494001601647080685604) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1597587) (lf 3162419) (lf 8781713156148537688168) (lf 1597587)) (node (lf 125906229502117) (lf 1008889885857382424) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 7379535397975390371892) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 134149546344456) (lf 15101305037) (lf 15101305037))) (node (node (lf 10403029131) (lf 3342691) (lf 10403029131) (lf 10403029131)) (node (lf 3020201997) (lf 954849988058529820) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 918836586618650682) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 8560117989505461846028) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750796) (lf 123158389325852) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7852171285) (lf 123153356161052) (lf 7852171285) (lf 7852171285)) (node (lf 53331750412365) (lf 1098994316951322636) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385143260479536) (lf 97867943788586) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10671546515) (lf 6346364587667236257808) (lf 10671546515) (lf 10671546515)) (node (lf 106115288719541) (lf 9371864818334892130348) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728711) (lf 1062965521677123622) (lf 1728711) (lf 1728711)) (node (lf 14093884494345342271550) (lf 6789203550022498926628) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 7046750245) (lf 100065759117336) (lf 7046750245) (lf 7046750245)) (node (lf 46734412161093) (lf 9371846808334429126708) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 6789194527430081380360) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707655931444491223180) (lf 14227767324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 9371864833728054919240) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 8560054940210190172174) (lf 1925227) (lf 1925227))) (node (node (lf 936845489248256140) (lf 13087801408) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1499191) (lf 7600869293167915466782) (lf 1499191) (lf 1499191)) (node (lf 114912858316945) (lf 950360686377500692) (lf 114912858316945) (lf 114912858316945)) (node (lf 66528305913909) (lf 134152230699056) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 101715094462601) (lf 86871082516496) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001528610987) (lf 113261912113206) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288921) (lf 1062965522482430002) (lf 6510288921) (lf 6510288921)) (node (lf 3227907) (lf 8707691956389057855526) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3457353) (lf 10134610055) (lf 10134610055)) (node (lf 7046897673) (lf 6863008534118911098904) (lf 7046897673) (lf 7046897673)) (node (lf 8412670170696942895236) (lf 7527109351664846848054) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 93467883945996) (lf 1892515) (lf 1892515))) (node (node (lf 17043571204107) (lf 89619861569552) (lf 17043571204107) (lf 17043571204107)) (node (lf 105564995944592) (lf 900819985864507420) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724082829) (lf 950336496316022792) (lf 114912724082829) (lf 114912724082829)) (node (lf 893029) (lf 127553281785876) (lf 893029) (lf 893029))) (node (node (lf 46731190542357) (lf 954870335466537012) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 7822320294045380313118) (lf 135802102669479) (lf 135802102669479)) (node (lf 1745107) (lf 14161526846) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 114361960628286) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579275) (lf 116557896908816) (lf 10671579275) (lf 10671579275)) (node (lf 483357) (lf 116561118134336) (lf 483357) (lf 483357)) (node (lf 679963) (lf 1044951125180874820) (lf 679963) (lf 679963)) (node (lf 3457297) (lf 8560118009296671146032) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 8707746009480191049784) (lf 1106053)) (node (lf 303139) (lf 900799098364952592) (lf 303139) (lf 303139)) (node (lf 106115691405471) (lf 15033368672) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 81372987424776) (lf 1810525) (lf 1810525))) (node (node (lf 110511187435657) (lf 3391835) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020251173) (lf 900803496411463704) (lf 3020251173) (lf 3020251173)) (node (lf 99135754527527676485877768) (lf 7379562422871689527354) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 8560036924712169029644) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 1144021517937393688) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639475) (lf 954873077803057180) (lf 3825639475) (lf 3825639475)) (node (lf 100948774286038799349235726) (lf 950340894631034892) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017630414) (lf 134151425392676) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 954862087049461892) (lf 900827140743299136) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120639543) (lf 139649520484396) (lf 8120639543) (lf 8120639543)) (node (lf 680007) (lf 1062965521542905892) (lf 680007) (lf 680007)) (node (lf 17114816755) (lf 8707610890496253411364) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682161262724) (lf 6641539518842936737816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187619047669808) (lf 8264979113515059462196) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778319) (lf 6789140484234552836104) (lf 778319) (lf 778319))) (node (node (lf 11476787339) (lf 3441009) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292645) (lf 810742494416699420) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906121) (lf 927843785873408058) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 8707800028486463782924) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015053) (lf 13087522846) (lf 97316511015053) (lf 97316511015053)) (node (lf 99517816152213) (lf 98966650126366) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223439) (lf 950350790370050062) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 127554758180906) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 684626316250775568) (lf 12282159239) (lf 12282159239)) (node (lf 105565532897460) (lf 105565196386356) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826967) (lf 950360688256548912) (lf 1826967) (lf 1826967)) (node (lf 17114783983) (lf 8560145024297365651492) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 13221798021) (lf 13221798021)) (node (lf 3825524745) (lf 112160387203096) (lf 3825524745) (lf 3825524745)) (node (lf 97926681115941660810297348) (lf 918833288083767348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 8560145008904202862600) (lf 876645) (lf 876645))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 819754091852234780) (lf 1450033) (lf 1450033)) (node (lf 59928551710789) (lf 9371900862525073948744) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 7674701296663068655630) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 13691805772) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930791) (lf 9371756724247253647390) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556937) (lf 1044951121959649300) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706416615636) (lf 127555295051826) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 972861642219094152) (lf 8264852992934283558928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998078634) (lf 139650191573046) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272277) (lf 950367285863284792) (lf 15101272277) (lf 15101272277)) (node (lf 3293443) (lf 9003056034351061729318) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3457357) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380184383522) (lf 7822239225953552613400) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 98531217785703672605851654) (lf 837769594302578742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 107761535320076) (lf 1990851) (lf 1990851))) (node (node (lf 43432789794827) (lf 837748699420712976) (lf 43432789794827) (lf 43432789794827)) (node (lf 92484965266054652776169490) (lf 1008906378532012060) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912724033677) (lf 14161084424) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 6567779561946705330196) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801187861) (lf 864791194952532022) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 7822347315643144585246) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 14966980688) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 114362363281476) (lf 16577781943) (lf 16577781943))) (node (node (lf 837756402512576650) (lf 8264952072126085890064) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 3557138461) (lf 112163608428616) (lf 3557138461) (lf 3557138461)) (node (lf 104576584825608356753915930) (lf 1062965524495695952) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3277077) (lf 8560172052492199690288) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 9003056044246666379320) (lf 1597573)) (node (lf 1351843) (lf 10200776728) (lf 1351843) (lf 1351843)) (node (lf 140200686117023) (lf 7084369478396991160372) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321693) (lf 96766150443016) (lf 6510321693) (lf 6510321693))) (node (node (lf 900803497552822404) (lf 3408225) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7315234859) (lf 8265096191712208519192) (lf 7315234859) (lf 7315234859)) (node (lf 110514274869385) (lf 864793391090106426) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 7674611223571009454092) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898505) (lf 100066497314844) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852171315) (lf 954875276826345500) (lf 7852171315) (lf 7852171315)) (node (lf 131405666967695) (lf 950357387305697292) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449944145) (lf 101166210285606) (lf 7449944145) (lf 7449944145))) (node (node (lf 3691192343) (lf 1008916280780783688) (lf 3691192343) (lf 3691192343)) (node (lf 3825639449) (lf 9371756731943835041836) (lf 3825639449) (lf 3825639449)) (node (lf 581655) (lf 1004399485067329574) (lf 581655) (lf 581655)) (node (lf 16846250171) (lf 8707628904894762926116) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 2483200005) (lf 2483200005)) (node (lf 100066766635142) (lf 8264852997332330070040) (lf 100066766635142) (lf 100066766635142)) (node (lf 106115624272048) (lf 7527136372163099492404) (lf 106115624272048) (lf 106115624272048)) (node (lf 1827023) (lf 8781388844198808289288) (lf 1827023) (lf 1827023))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 94566053412892) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 1144016568390189114) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 991337) (lf 93468018163726) (lf 991337) (lf 991337))) (node (node (lf 114910844559503) (lf 13087703092) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702591025317) (lf 112160789856286) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 1004403881503293454) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 97868346441776) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 810727101253779472) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 116560312827956) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 1044957720908464176) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2080992) (lf 9003056033251550101540) (lf 2080992) (lf 2080992)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 3288637449) (lf 10201530392) (lf 3288637449) (lf 3288637449)) (node (lf 125908377215173) (lf 9371873829932193398836) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 9003056017858387312648) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477585) (lf 918833285130780700) (lf 4362477585) (lf 4362477585)) (node (lf 59928820162573) (lf 954875279242330188) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 9003056021156922195982) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 7822239229252087496734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229322191048) (lf 14161313828) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1103514964915290292) (lf 104465953177656) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 972878684850651272) (lf 6641602564839673528336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9224227823600260169882) (lf 113262180548666) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272217) (lf 1062965522885083192) (lf 15101272217) (lf 15101272217)) (node (lf 3547567) (lf 8560118005998136262698) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209157) (lf 3457359) (lf 40133852209157) (lf 40133852209157)) (node (lf 102815948431499) (lf 7084387477402337886232) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503843527) (lf 864791192066850870) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 130851279847436) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365063) (lf 900827137522073616) (lf 87420906365063) (lf 87420906365063)) (node (lf 100617462112403) (lf 900822184887795740) (lf 100617462112403) (lf 100617462112403)) (node (lf 121509793800333) (lf 1004393985495842824) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307833233580) (lf 9002839851673342902292) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 83418980840616371454885892) (lf 954870335600754742) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076626847213796245654) (lf 9371900839435329765406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 16376291444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496543863466164312) (lf 134154378182736) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164980977407000588) (lf 8264961079325340647440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11658630516849915559964) (lf 13422755912) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 2056413) (lf 1062977070374420584) (lf 2056413) (lf 2056413)) (node (lf 3424537) (lf 8707908134668730171440) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 9003056047545201262654) (lf 1597575)) (node (lf 1351717) (lf 900803493189877784) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 8264961099116549947444) (lf 140200551833759) (lf 140200551833759)) (node (lf 761933) (lf 114358336749576) (lf 761933) (lf 761933))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 10603446300) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013061) (lf 900822188109135930) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 8560081960708442816524) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398541) (lf 107214866432028) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852204085) (lf 113257751363612) (lf 7852204085) (lf 7852204085)) (node (lf 8781650092566125297806) (lf 950367282910494732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315726385) (lf 129753513033766) (lf 7315726385) (lf 7315726385))) (node (node (lf 10268893331) (lf 1008919579315667022) (lf 10268893331) (lf 10268893331)) (node (lf 8120705081) (lf 837764096744439852) (lf 8120705081) (lf 8120705081)) (node (lf 1827033) (lf 950367284655325222) (lf 1827033) (lf 1827033)) (node (lf 1711434936395595868) (lf 7674638258362913259556) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 10000343173) (lf 3309885) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 6715389545532692463640) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 7527172400960118521908) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 8560036922513145774088) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 12885426204) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 7600977398250670227520) (lf 5302231115) (lf 5302231115)) (node (lf 15638249700) (lf 127552879132686) (lf 15638249700) (lf 15638249700))) (node (node (lf 114910844559497) (lf 12482723875) (lf 114910844559497) (lf 114910844559497)) (node (lf 1098979476296319140) (lf 10604183582) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5436416017) (lf 950349691261059092) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 114361021104176) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988168) (lf 927820693310242832) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8254873651) (lf 102266795671606) (lf 8254873651) (lf 8254873651)) (node (lf 8120901717) (lf 950360688390766642) (lf 8120901717) (lf 8120901717)) (node (lf 1835200) (lf 7674638259462424887334) (lf 1835200) (lf 1835200)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 9597689991) (lf 9597689991)) (node (lf 7046733833) (lf 7822230218754297856024) (lf 7046733833) (lf 7046733833)) (node (lf 125908377182341) (lf 1008905280631341108) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 6051198665889813790732) (lf 1876131) (lf 1876131))) (node (node (lf 918828891648401546) (lf 3506559) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 106114751766673) (lf 98964099989532) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114947084) (lf 1144027563506466894) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 97866467393556) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944596496403) (lf 17046986878) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015777091751) (lf 7379535385880762466334) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229187940496) (lf 14966718512) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523817079) (lf 129754720993336) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080595987) (lf 102264245534736) (lf 2080595987) (lf 2080595987)) (node (lf 3959857181) (lf 139650460008506) (lf 3959857181) (lf 3959857181)) (node (lf 1007709) (lf 1044951124778221630) (lf 1007709) (lf 1007709)) (node (lf 3260685) (lf 8781695107665167712298) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4899151881) (lf 3424597) (lf 4899151881) (lf 4899151881)) (node (lf 1053936882281627786) (lf 8264979098121896673304) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 40136939708425) (lf 9371864823832450269238) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 6493992581253686394892) (lf 7852564517) (lf 7852564517))) (node (node (lf 113810124955783) (lf 878300893584719896) (lf 113810124955783) (lf 113810124955783)) (node (lf 102816619585683) (lf 1008908577555300380) (lf 102816619585683) (lf 102816619585683)) (node (lf 8117504253868195217548) (lf 950360685572194312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 97867541135396) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 864793393975787578) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 102266124582956) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406084) (lf 1004399484933111844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543862660726840) (lf 130857722298476) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960982613777399822) (lf 7527109330774125920272) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956087) (lf 13691191372) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826971) (lf 1099008065611399276) (lf 1826971) (lf 1826971)) (node (lf 3375389) (lf 9003074054247129382960) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155655) (lf 3440927) (lf 8560145035292481929272) (lf 155655)) (node (lf 999903581552459918) (lf 7379562399781945344016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216672799) (lf 123159530176596) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 6789032397843495747592) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288703019) (lf 7600923333064909127704) (lf 3288703019) (lf 3288703019)) (node (lf 99135754527527676485877828) (lf 9371900852629469298742) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 8707601870102859120652) (lf 15638241445) (lf 15638241445))) (node (node (lf 927828394321764486) (lf 918841536568459288) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8929061900174174208146) (lf 927847081589604380) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 61028331806735) (lf 1062965519663857672) (lf 61028331806735) (lf 61028331806735)) (node (lf 139654017663206) (lf 127554355527716) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 810731505810817156) (lf 102265521111098) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558553) (lf 116559775957036) (lf 35737953558553) (lf 35737953558553)) (node (lf 729159) (lf 950373881590972452) (lf 729159) (lf 729159)) (node (lf 1007723) (lf 6789149506826970382372) (lf 1007723) (lf 1007723)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 9003074085033454960744) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 83570937004056) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592313) (lf 7527109350565335220276) (lf 4362592313) (lf 4362592313)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 7315234853) (lf 1008893184392282140) (lf 7315234853) (lf 7315234853)) (node (lf 128107668971721) (lf 9371864826031473524794) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 8707691942095406694412) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750792) (lf 10939727900) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101716973740197) (lf 139646433427484) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465229) (lf 950340894765252622) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260282928) (lf 101166478721066) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12282159251) (lf 83572547584016) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974297) (lf 954857687056285740) (lf 101717107974297) (lf 101717107974297)) (node (lf 2023635) (lf 1071972720931880998) (lf 2023635) (lf 2023635)) (node (lf 17114816759) (lf 9002812838871671652388) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 3825606695) (lf 102264782405656) (lf 3825606695) (lf 3825606695)) (node (lf 55531042054213) (lf 7600977391653600460852) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305041) (lf 8560081958509419560968) (lf 15101305041) (lf 15101305041))) (node (node (lf 81000834017453136398098436) (lf 3219847) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1062946280693907596) (lf 15033171996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893197963) (lf 7822347338732888768584) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 8781415869095107444750) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256136) (lf 13422362659) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 34638441930803) (lf 7822230222052832739358) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573321) (lf 950363984912433172) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852433461) (lf 101167015591986) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094446217) (lf 6641539514444890226704) (lf 101715094446217) (lf 101715094446217)) (node (lf 102816351084699) (lf 116560447045686) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901705) (lf 1071972721737187378) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 8560226090190170095654) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786848202760) (lf 7084369463003828371480) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 8412670172895966150788) (lf 7600896327959819272246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 96766418878476) (lf 1990891) (lf 1990891))) (node (node (lf 17043571204103) (lf 13087408144) (lf 17043571204103) (lf 17043571204103)) (node (lf 12886352016) (lf 918834384642424860) (lf 12886352016) (lf 12886352016)) (node (lf 130305886871749) (lf 1004379691844468744) (lf 130305886871749) (lf 130305886871749)) (node (lf 893005) (lf 129752305074196) (lf 893005) (lf 893005))) (node (node (lf 46730922074117) (lf 1008913530995081268) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015642841255) (lf 900806794946347038) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728707) (lf 14966833214) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 127556100358206) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550660251) (lf 123154966773776) (lf 12550660251) (lf 12550660251)) (node (lf 532533) (lf 123158187999296) (lf 532533) (lf 532533)) (node (lf 1007691) (lf 1062965523690389572) (lf 1007691) (lf 1007691)) (node (lf 3522833) (lf 8707691961886615994416) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 8560226100085774745656) (lf 1138821)) (node (lf 319523) (lf 954842293893496848) (lf 319523) (lf 319523)) (node (lf 140200686117051) (lf 139653010145376) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321749) (lf 90169080578056) (lf 6510321749) (lf 6510321749))) (node (node (lf 684626317392527492) (lf 3440987) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 24741897609229) (lf 918817894920978456) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 7527136375461634375738) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 6494019602851450667020) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854093) (lf 94562496643100) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638579221) (lf 109959216431132) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929465358) (lf 14161117196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976937) (lf 93469628776486) (lf 7449976937) (lf 7449976937))) (node (node (lf 954862087250813060) (lf 954870336271843392) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524279136281) (lf 7527082324569524437036) (lf 66524279136281) (lf 66524279136281)) (node (lf 974931) (lf 1071972720797663268) (lf 974931) (lf 974931)) (node (lf 17114816747) (lf 8781397866791225835556) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 6715326495137909162008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575609) (lf 837768494790950964) (lf 12953575609) (lf 12953575609)) (node (lf 1040479) (lf 7010501413119470108680) (lf 1040479) (lf 1040479))) (node (node (lf 11476885643) (lf 3457393) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292621) (lf 900814488306286620) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 8265096210403906191418) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8121032807) (lf 8707908114877520871436) (lf 8121032807) (lf 8121032807))) (node (node (lf 114908697059469) (lf 837759151492251678) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573477) (lf 100066161770526) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412305) (lf 950356287928270862) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332403) (lf 129753781469226) (lf 8255332403) (lf 8255332403))) (node (node (lf 6715326495144419672198) (lf 711647907975233552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717040857240) (lf 109963242962996) (lf 101717040857240) (lf 101717040857240)) (node (lf 2023623) (lf 950367285326413872) (lf 2023623) (lf 2023623)) (node (lf 17114718399) (lf 8560226089090658467876) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046897703) (lf 113259898847256) (lf 7046897703) (lf 7046897703)) (node (lf 97926681115943859833552900) (lf 9371864822732938641460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 8560226073697495678984) (lf 942181) (lf 942181))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 837768490630152220) (lf 3288702993) (lf 3288702993)) (node (lf 42336231399437) (lf 1144024264971583560) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 8560145012202737745934) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 13826023502) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 7084369466302363254814) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912724066449) (lf 1062965520469164052) (lf 114912724066449) (lf 114912724066449)) (node (lf 134706416615604) (lf 129754318340146) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 972878684850667668) (lf 711647914015047696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1126004372998078618) (lf 105565599039546) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368585) (lf 950373882933149752) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 7674638261661448142890) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736873683535806474) (lf 8264961083723387158552) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893181639) (lf 9371783759039157452854) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 114358605185036) (lf 1990819) (lf 1990819))) (node (node (lf 43432789794823) (lf 837759150552727568) (lf 43432789794823) (lf 43432789794823)) (node (lf 92487031319406406334308386) (lf 100063611633692) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130306960662733) (lf 950349690455752712) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 7231862348601457147924) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83417800140907063963435012) (lf 878307492667850806) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 927828392710619166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 15570985064) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144050111280365750) (lf 127557308317776) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1946378261) (lf 810727105817378832) (lf 1946378261) (lf 1946378261)) (node (lf 434221) (lf 113263120072776) (lf 434221) (lf 434221)) (node (lf 1827037) (lf 1071972723750453328) (lf 1827037) (lf 1827037)) (node (lf 3293461) (lf 8560226095687728234544) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 8781713129760258621496) (lf 1138823)) (node (lf 1368227) (lf 810731499300290584) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 7527091336166825705524) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 97865662087176) (lf 6241820749) (lf 6241820749))) (node (node (lf 900803498022609030) (lf 3440993) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926403964941) (lf 954846691940007960) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 7600959380553625829434) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 8560054939110678544396) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398543) (lf 107214597963804) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987412501) (lf 112158239719452) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405532684431) (lf 950360685840629772) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449944113) (lf 104464745218086) (lf 7449944113) (lf 7449944113))) (node (node (lf 2080563219) (lf 1144024269602144328) (lf 2080563219) (lf 2080563219)) (node (lf 8120639541) (lf 6863008545114027376684) (lf 8120639541) (lf 8120639541)) (node (lf 974871) (lf 950357389050527782) (lf 974871) (lf 974871)) (node (lf 1144052310303654074) (lf 6567833613938326896676) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 4630683653) (lf 3178813) (lf 4630683653) (lf 4630683653)) (node (lf 126456052375714) (lf 9371657641756916432920) (lf 126456052375714) (lf 126456052375714)) (node (lf 1597507) (lf 7600923348458071916596) (lf 1597507) (lf 1597507)) (node (lf 2089183) (lf 6272640657369000624136) (lf 2089183) (lf 2089183))) (node (node (lf 15944059559941) (lf 3375481) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125901) (lf 12080021532) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769480) (lf 7527172407557188288576) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 860233) (lf 96766553096206) (lf 860233) (lf 860233))) (node (node (lf 97316510998665) (lf 12214255651) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025301) (lf 113260301500446) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395921) (lf 1044951121556996110) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 101166881374256) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573011789929414664) (lf 819734300642738192) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228341811) (lf 123157382692916) (lf 4228341811) (lf 4228341811)) (node (lf 1777753) (lf 1062965522348212272) (lf 1777753) (lf 1777753)) (node (lf 2080960) (lf 6494019617145101828134) (lf 2080960) (lf 2080960)))) (node (node (node (lf 1543626759) (lf 3293509) (lf 1543626759) (lf 1543626759)) (node (lf 7046832165) (lf 139648178307096) (lf 7046832165) (lf 7046832165)) (node (lf 117111478853765) (lf 8265096207105371308084) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 78074720927756) (lf 1925349) (lf 1925349))) (node (node (lf 774698310208405636) (lf 3408255) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 532529) (lf 927840484519739420) (lf 532529) (lf 532529)) (node (lf 59928551661581) (lf 1144026463994839116) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 90169885884436) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 819742001653530654) (lf 105015777091763) (lf 105015777091763)) (node (lf 941365585509941392) (lf 14161330214) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 134705476960436) (lf 107764488110136) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1269787) (lf 774698308798349328) (lf 1269787) (lf 1269787)) (node (lf 4362559533) (lf 116560715481146) (lf 4362559533) (lf 4362559533)) (node (lf 14564270233) (lf 1071972722139840568) (lf 14564270233) (lf 14564270233)) (node (lf 3227913) (lf 8707718980185845383210) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1677860873) (lf 3490127) (lf 1677860873) (lf 1677860873)) (node (lf 129205167038635) (lf 7379535382582227583000) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893165191) (lf 7822320307239519846454) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 134149814779916) (lf 7315693637) (lf 7315693637))) (node (node (lf 113809185431687) (lf 918841536031588368) (lf 113809185431687) (lf 113809185431687)) (node (lf 133602945179827) (lf 918836583665713180) (lf 133602945179827) (lf 133602945179827)) (node (lf 130305886822541) (lf 950356287525617672) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 91270471270436) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840616371656237060) (lf 1008913531129298998) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361651826838) (lf 1144001175227400222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 950350791846445092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872496543863466164280) (lf 129757942218856) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1302559) (lf 9371765723749927010320) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 139651399532616) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 1071984268823871592) (lf 1810587) (lf 1810587)) (node (lf 3473689) (lf 8781695110963702595632) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204363) (lf 3260715) (lf 8707908152260916215888) (lf 1204363)) (node (lf 3557138469) (lf 918817891967795224) (lf 3557138469) (lf 3557138469)) (node (lf 1144019871287689374) (lf 819754096281436212) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6241755165) (lf 127552476479496) (lf 6241755165) (lf 6241755165))) (node (node (lf 2885787659) (lf 3539297) (lf 2885787659) (lf 2885787659)) (node (lf 3288702989) (lf 810734797835190300) (lf 3288702989) (lf 3288702989)) (node (lf 128107132035269) (lf 9371846811632964010042) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 8707655913298387664908) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398537) (lf 105564055535644) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864357) (lf 1144027563506122780) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092016033906830) (lf 1044951121422778380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315529777) (lf 130853024677926) (lf 7315529777) (lf 7315529777))) (node (node (lf 10671562903) (lf 1008922877850550356) (lf 10671562903) (lf 10671562903)) (node (lf 66524816023577) (lf 900814491527741484) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777863) (lf 950373881725190182) (lf 1777863) (lf 1777863)) (node (lf 2089087) (lf 8560081973902582349860) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3162431) (lf 11074084997) (lf 11074084997)) (node (lf 3288653861) (lf 774702706844860440) (lf 3288653861) (lf 3288653861)) (node (lf 1630403) (lf 7600959377255090946100) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 8781397851398063046664) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 13422362652) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214667) (lf 954868682172563520) (lf 5302214667) (lf 5302214667)) (node (lf 128108541542600) (lf 130851414065166) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 792713258540826760) (lf 12483584058) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1098979476296319124) (lf 139648580960286) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510223377) (lf 950350790772703252) (lf 6510223377) (lf 6510223377)) (node (lf 8121131109) (lf 127555160834096) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330573028832560971784) (lf 954842291477118992) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638576115755) (lf 105565330604086) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385241) (lf 950367285460631602) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 8560081975002093977638) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3375433) (lf 10134560903) (lf 10134560903)) (node (lf 3825606665) (lf 8264952076524132401176) (lf 3825606665) (lf 3825606665)) (node (lf 8412670172896167502018) (lf 1144013269855305780) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 7231790286609372577804) (lf 1925351) (lf 1925351))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105564995944592) (lf 1144013269854748700) (lf 105564995944592) (lf 105564995944592)) (node (lf 100344827939109294114897932) (lf 1008922872817385556) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 101165002326036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46730922074131) (lf 17047249022) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015777091735) (lf 837756400163045406) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728595) (lf 14161428530) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 130854232637496) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595979) (lf 105562780467216) (lf 2080595979) (lf 2080595979)) (node (lf 483381) (lf 109964048269376) (lf 483381) (lf 483381)) (node (lf 761883) (lf 1071972722542493758) (lf 761883) (lf 761883)) (node (lf 3293453) (lf 9003056036550084984874) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760533807327459983364) (lf 3473749) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633913990596238000266) (lf 837753101628162072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874309) (lf 7822347328837284118582) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 6789140486433576091660) (lf 6778560549) (lf 6778560549))) (node (node (lf 711647915559436422) (lf 878301993096364056) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 133603213631667) (lf 102262634922012) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707800064226900869260) (lf 950363984107126792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 101166076067876) (lf 8523735119) (lf 8523735119))) (node (node (lf 99516071190661) (lf 878307492936286266) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655861) (lf 105564659515436) (lf 3825655861) (lf 3825655861)) (node (lf 8117540287063797563540) (lf 950357388916310052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872496542763149099064) (lf 134156257230956) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551960982613777367054) (lf 7600896307069098344464) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 139651667968076) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 76974940848136) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 7674674294856513683506) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155659) (lf 3473695) (lf 8707718987882426777656) (lf 155659)) (node (lf 999903581552427150) (lf 7527136352371890192400) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11732696719620923932726) (lf 14228062292) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 2056347) (lf 8559919828922833928200) (lf 2056347) (lf 2056347))) (node (node (lf 110510650499205) (lf 3490135) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131661) (lf 864774699392434200) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135164195684672269221896) (lf 1008906380142968886) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 6494001588452941152268) (lf 16443613413) (lf 16443613413))) (node (node (lf 927828394254614662) (lf 954870333587488792) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929061901273685835922) (lf 954868679756480540) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 61028197556239) (lf 1071972718918615048) (lf 61028197556239) (lf 61028197556239)) (node (lf 131407344877774) (lf 129753378816036) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 954846693886673028) (lf 107214866939962) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524816023607) (lf 123156845821996) (lf 66524816023607) (lf 66524816023607)) (node (lf 974937) (lf 1044951123033391140) (lf 974937) (lf 974937)) (node (lf 1007675) (lf 7674593222366639472676) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1089541) (lf 3277107) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049378) (lf 1143997876691763224) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362592305) (lf 7600896326860307644468) (lf 4362592305) (lf 4362592305)) (node (lf 123160135106764) (lf 6272631650169745866760) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 86869471903772) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013001) (lf 7822347331036307374138) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 8707718963693170966540) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605734408) (lf 13087211548) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101716973740181) (lf 94568603549726) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465225) (lf 14161133582) (lf 5436465225) (lf 5436465225)) (node (lf 1657385142991847472) (lf 104465013653546) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10671546503) (lf 6715299469142098378768) (lf 10671546503) (lf 10671546503)) (node (lf 106115288719513) (lf 100067638165556) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728663) (lf 1098994318696153126) (lf 1728663) (lf 1728663)) (node (lf 17114816751) (lf 8560118002699601379364) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 3288653833) (lf 105563317338136) (lf 3288653833) (lf 3288653833)) (node (lf 46734143692805) (lf 7822338320538517733428) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101272273) (lf 8560117987306438590472) (lf 15101272273) (lf 15101272273))) (node (node (lf 95117487743115) (lf 3375485) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062944631225090188) (lf 983068) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8634004080183119200394) (lf 8265069196502723313736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 6789194530728616263694) (lf 7315742763) (lf 7315742763))) (node (node (lf 936845489248239752) (lf 13423108168) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339772796967) (lf 8264952079822667284510) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858284177) (lf 950367283447365652) (lf 114912858284177) (lf 114912858284177)) (node (lf 134706483601589) (lf 104465550524466) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119309428007049) (lf 6715326490739862650896) (lf 119309428007049) (lf 119309428007049)) (node (lf 138001260109995) (lf 123157516910646) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973286937) (lf 1098994319501459506) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 8707908129171172032550) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 7379517368183718068248) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 7822257256844736544822) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 101164465455116) (lf 1925315) (lf 1925315))) (node (node (lf 43431850270727) (lf 878300893047848976) (lf 43431850270727) (lf 43431850270727)) (node (lf 1466419) (lf 927841584031383580) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 950337595827666952) (lf 130305886871693) (lf 130305886871693)) (node (lf 892973) (lf 134150351650836) (lf 892973) (lf 892973))) (node (node (lf 46732801155093) (lf 837769597188259894) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 918821193455861790) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990867) (lf 14161576004) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 129755123646526) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627475) (lf 9664659472) (lf 12550627475) (lf 12550627475)) (node (lf 532525) (lf 12885884992) (lf 532525) (lf 532525)) (node (lf 614427) (lf 1098994320709419076) (lf 614427) (lf 614427)) (node (lf 3178773) (lf 9002839867066505691184) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 8707800052675719594040) (lf 1204357)) (node (lf 352291) (lf 711652306021744664) (lf 352291) (lf 352291)) (node (lf 106115691372703) (lf 17046683768) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 91268592222216) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 9371864807339775852568) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 7600923351756606799930) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 6789167508031340363788) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898509) (lf 1335324) (lf 44531361898509) (lf 44531361898509)) (node (lf 3557187621) (lf 1144024264971190300) (lf 3557187621) (lf 3557187621)) (node (lf 100949364644900102929432590) (lf 950350790235832332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976913) (lf 96768163708966) (lf 7449976913) (lf 7449976913))) (node (node (lf 1237015) (lf 1144021520621748288) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 7600869300864496861228) (lf 35737953542169) (lf 35737953542169)) (node (lf 679959) (lf 1098994318561935396) (lf 679959) (lf 679959)) (node (lf 17114816699) (lf 6494019616045590200356) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 6862900447727854010392) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 9371783757939645825076) (lf 12953575601) (lf 12953575601)) (node (lf 778271) (lf 8560027915313891016712) (lf 778271) (lf 778271))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577771) (lf 918828887084204060) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 954865383637680186) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8121032805) (lf 8781695091172493295628) (lf 8121032805) (lf 8121032805))) (node (node (lf 97316511015049) (lf 918841537910636588) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702322573461) (lf 102265185058846) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465169) (lf 950357387439915022) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 130853293113386) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 774698303697944592) (lf 1253401) (lf 1253401)) (node (lf 105565532897432) (lf 112162266251316) (lf 105565532897432) (lf 105565532897432)) (node (lf 1630359) (lf 950373882396278832) (lf 1630359) (lf 1630359)) (node (lf 9408965512754617893054) (lf 8707908128071660404772) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 7046750217) (lf 116558433779736) (lf 7046750217) (lf 7046750217)) (node (lf 117111747322053) (lf 7822347327737772490804) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 8707908112678497615880) (lf 942187) (lf 942187))) (node (node (lf 112709673787525) (lf 3506557) (lf 112709673787525) (lf 112709673787525)) (node (lf 401453) (lf 864790088797028380) (lf 401453) (lf 401453)) (node (lf 59928820162629) (lf 8265069198701746569292) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 8781587005880947834894) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403094675) (lf 14228414548) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 7527091324072197799966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556881) (lf 1071972719723921428) (lf 123709085556881) (lf 123709085556881)) (node (lf 134706416484532) (lf 130853829984306) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 7969822186296669536392) (lf 9371657637358869921808) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372998013082) (lf 109963645616186) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368537) (lf 1044936275599712312) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 8560081977201117233194) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3408207) (lf 1122313) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 819738703118647320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503794375) (lf 7379562420672666271798) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 127552744914956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365067) (lf 837748700024881168) (lf 87420906365067) (lf 87420906365067)) (node (lf 92487031319405306755432466) (lf 1144014369366392860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130306155323533) (lf 1004392885984198664) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 9002749779680795328532) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980732527781374738436) (lf 900827140072210486) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 8265096195010743402526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995510293) (lf 15839420524) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393785) (lf 129756331606096) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1946378253) (lf 6863008529720864587792) (lf 1946378253) (lf 1946378253)) (node (lf 434205) (lf 116561655005256) (lf 434205) (lf 434205)) (node (lf 1810643) (lf 1098994321514725456) (lf 1810643) (lf 1810643)) (node (lf 3375385) (lf 8707800048277673082928) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 9003074058645175894072) (lf 1204359)) (node (lf 1400995) (lf 819738698689249304) (lf 1400995) (lf 1400995)) (node (lf 140200551866551) (lf 7600878312461798129716) (lf 140200551866551) (lf 140200551866551)) (node (lf 761941) (lf 101164197019656) (lf 761941) (lf 761941))) (node (node (lf 900803498022609028) (lf 3473761) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288703013) (lf 9371900836136794882072) (lf 3288703013) (lf 3288703013)) (node (lf 114912455614601) (lf 7822320309438543102010) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 8707628891700623392780) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175837705) (lf 102258473984028) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825639461) (lf 1144026463994478620) (lf 3825639461) (lf 3825639461)) (node (lf 8781650092566125297862) (lf 950363984375562252) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449747505) (lf 114360350015526) (lf 7449747505) (lf 7449747505))) (node (node (lf 2080563207) (lf 954875284275494988) (lf 2080563207) (lf 2080563207)) (node (lf 66524279119897) (lf 7822239236948668891180) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511432038938879508502) (lf 950360687585460262) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1007733) (lf 6789194542823244169252) (lf 1007733) (lf 1007733)))) (node (node (node (lf 4630814725) (lf 3244349) (lf 4630814725) (lf 4630814725)) (node (lf 126455045701766) (lf 94568200896536) (lf 126455045701766) (lf 126455045701766)) (node (lf 565315) (lf 7822284277342989189172) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 6494001586253917896712) (lf 1826975) (lf 1826975))) (node (node (lf 42333143965709) (lf 3408249) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390243469) (lf 12214255644) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443753096) (lf 7600959383852160712768) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8121032777) (lf 101164599672846) (lf 8121032777) (lf 8121032777))) (node (node (lf 114908697043081) (lf 12215148598) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322458773) (lf 116558836432926) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448785) (lf 1098994317085540366) (lf 5436448785) (lf 5436448785)) (node (lf 16846315699) (lf 104465416306736) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988180) (lf 837748699420655632) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228341803) (lf 12080578612) (lf 4228341803) (lf 4228341803)) (node (lf 6510288981) (lf 1071972721602969648) (lf 6510288981) (lf 6510288981)) (node (lf 17047486656) (lf 8560054953404329705510) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 2617368583) (lf 2617368583)) (node (lf 3825508361) (lf 6862999526919656341528) (lf 3825508361) (lf 3825508361)) (node (lf 125908377247941) (lf 954862085102796852) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 8559928838321111941132) (lf 1990885) (lf 1990885))) (node (node (lf 918813498284261508) (lf 3441023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 401425) (lf 954862082686615580) (lf 401425) (lf 401425)) (node (lf 100344827939109294114947140) (lf 954876378753957966) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 91269397528596) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 1335416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 9371765731446508404766) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322190992) (lf 14161362986) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 114361557975096) (lf 2023543) (lf 2023543))) (node (node (lf 2080612379) (lf 98965710602256) (lf 2080612379) (lf 2080612379)) (node (lf 4362559517) (lf 123157785346106) (lf 4362559517) (lf 4362559517)) (node (lf 1008925627771322520) (lf 1098994319904112696) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3178765) (lf 8560226092389193351210) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852274697) (lf 3375445) (lf 40133852274697) (lf 40133852274697)) (node (lf 837764100167843978) (lf 7527109335172172431384) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8486430125394151096454) (lf 900819989085880374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 6125057699778824273932) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124972175) (lf 1144021517400522768) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816485367955) (lf 927843783054671900) (lf 102816485367955) (lf 102816485367955)) (node (lf 130306960629901) (lf 1004399483054063624) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307833036972) (lf 93469494558756) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 99516071190675) (lf 100066497855542) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 98967589650476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 1004393987374891044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496543863466033208) (lf 130857453863016) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960965571011592206) (lf 7084387473004291375120) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956091) (lf 116561923440716) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827027) (lf 1099005866588143720) (lf 1827027) (lf 1827027)) (node (lf 3490073) (lf 9003056039848619868208) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335435) (lf 3309867) (lf 8781695128555888640080) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 927825091356753944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1144019871287656606) (lf 9371765743541136310324) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 761885) (lf 129751499767816) (lf 761885) (lf 761885))) (node (node (lf 2885804043) (lf 3228003) (lf 2885804043) (lf 2885804043)) (node (lf 7315267629) (lf 819741997224149020) (lf 7315267629) (lf 7315267629)) (node (lf 114912455598217) (lf 7600977394952135344186) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 7231952416195958210572) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035244958226898321416) (lf 107215269134364) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3557072917) (lf 116556286296092) (lf 3557072917) (lf 3557072917)) (node (lf 1712209) (lf 1062965519932293132) (lf 1712209) (lf 1712209)) (node (lf 7047094321) (lf 134151559610406) (lf 7047094321) (lf 7047094321))) (node (node (lf 10268893319) (lf 1144030866671910996) (lf 10268893319) (lf 10268893319)) (node (lf 8120639513) (lf 7822338316140471222316) (lf 8120639513) (lf 8120639513)) (node (lf 2023641) (lf 1044951123167608870) (lf 2023641) (lf 2023641)) (node (lf 14093884496544902529118) (lf 8707655926492527198244) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221568645) (lf 3244351) (lf 13221568645) (lf 13221568645)) (node (lf 3825524773) (lf 9371720692151699734552) (lf 3825524773) (lf 3825524773)) (node (lf 1663171) (lf 7822320306140008218676) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 6789167505832317108232) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 13690830876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893214411) (lf 7600977402648716738632) (lf 13893214411) (lf 13893214411)) (node (lf 15638249672) (lf 6493992582353198022670) (lf 15638249672) (lf 15638249672))) (node (node (lf 936828446616682632) (lf 13087752250) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1098977826827436180) (lf 6862999530218191224862) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912858317001) (lf 950356288330924052) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121131093) (lf 129754184122416) (lf 8121131093) (lf 8121131093))) (node (node (lf 84122774184073) (lf 1008885487810871312) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276715) (lf 109963377180726) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 950373882530496562) (lf 6510288969) (lf 6510288969)) (node (lf 3187075) (lf 6789203551122010554406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3408201) (lf 11208302727) (lf 11208302727)) (node (lf 7046897713) (lf 810731503863889944) (lf 7046897713) (lf 7046897713)) (node (lf 7822338331541218279556) (lf 7084387493895012302902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 90169349013516) (lf 1990887) (lf 1990887))) (node (node (lf 918828891648401540) (lf 107214597963811) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12886352044) (lf 837769590141796380) (lf 12886352044) (lf 12886352044)) (node (lf 114912724082885) (lf 1144030862041350228) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 104463537258516) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509587) (lf 878301994975412276) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505339063) (lf 9371783745845017919518) (lf 135802505339063) (lf 135802505339063)) (node (lf 696403) (lf 14966734898) (lf 696403) (lf 696403)) (node (lf 8121147447) (lf 134152767569976) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959676955) (lf 109960827043856) (lf 3959676955) (lf 3959676955)) (node (lf 3959791645) (lf 112163071557696) (lf 3959791645) (lf 3959791645)) (node (lf 680011) (lf 1098994320306765886) (lf 680011) (lf 680011)) (node (lf 3326221) (lf 6789203556619568693296) (lf 3326221) (lf 3326221)))) (node (node (node (lf 84122371432583) (lf 3490133) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944578863022218) (lf 9371783742546483036184) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535120437257) (lf 927841586850152502) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 7231862344203410636812) (lf 15906709733) (lf 15906709733))) (node (node (lf 7600770206283894702214) (lf 878304192119652376) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 6863008549520194945170) (lf 1144016568389681180) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8707854109071898132620) (lf 950367282642059272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485263) (lf 104464611000356) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108257235077) (lf 927843788759089210) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813337) (lf 109962706092076) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406036) (lf 950360687451242532) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 134156391448686) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572064459407374) (lf 7822257235954015617040) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 116562057658446) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 6051162634893771505672) (lf 2056403) (lf 2056403)) (node (lf 3440925) (lf 8707691962986127622194) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 7674728341350577111096) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 7822320286348798918672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405495) (lf 139652204838996) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 78074452492296) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370117) (lf 3359067) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416811) (lf 7822320290746845429784) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527523827993837576) (lf 1144014369366933558) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676933) (lf 6789149493632830849036) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 1008913529116033048) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 105561169854492) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 1098994316682887176) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139654017663182) (lf 130852890460196) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 954862087250813074) (lf 1144021520219095098) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825655833) (lf 11543707692) (lf 3825655833) (lf 3825655833)) (node (lf 729111) (lf 1044957720103157796) (lf 729111) (lf 729111)) (node (lf 8523833403) (lf 8560036937906308562980) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 872488965) (lf 3309875) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 86871619387416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362543153) (lf 7822257255745224917044) (lf 4362543153) (lf 4362543153)) (node (lf 794719) (lf 6493992579054663139336) (lf 794719) (lf 794719))) (node (node (lf 10403045515) (lf 3408241) (lf 10403045515) (lf 10403045515)) (node (lf 7315234829) (lf 11543085084) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035209) (lf 8265069188806141919290) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 8560226075896518934540) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724190736521) (lf 139648916504604) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025331) (lf 9371720695450234617886) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523123217) (lf 950349690858405902) (lf 44535523123217) (lf 44535523123217)) (node (lf 1657384043480219696) (lf 114360618450986) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 12282224791) (lf 7822104113566684741648) (lf 12282224791) (lf 12282224791)) (node (lf 106115288703129) (lf 102266661453876) (lf 106115288703129) (lf 106115288703129)) (node (lf 2023647) (lf 950357389721616432) (lf 2023647) (lf 2023647)) (node (lf 17114816703) (lf 8707691955289546227748) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 13221666949) (lf 13221666949)) (node (lf 7046832167) (lf 109961363914776) (lf 7046832167) (lf 7046832167)) (node (lf 97926681079912863791333380) (lf 8265060178308352278580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 8707691939896383438856) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112709673787531) (lf 3391869) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062946280693858444) (lf 17046683676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679437) (lf 954873080219074632) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 8560081961807954444302) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (node (lf 65424767508531) (lf 810734802398773278) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085573265) (lf 950373880517230612) (lf 123709085573265) (lf 123709085573265)) (node (lf 134705544077493) (lf 114361155321906) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 828746454143238280) (lf 6862900443329807499280) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855786745484361882) (lf 12214796342) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901657) (lf 950363987328352312) (lf 8120901657) (lf 8120901657)) (node (lf 3285391) (lf 8781695105466144456742) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3440973) (lf 11208417415) (lf 11208417415)) (node (lf 10994520700901422022666) (lf 7527091320773662916632) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5302198343) (lf 8264979114614571089974) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 104463000387596) (lf 1925283) (lf 1925283))) (node (node (lf 43432789811215) (lf 878301992559493136) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439284441139) (lf 954863182198259740) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306155323589) (lf 950340894362599432) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 6493992585651732906004) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190509573) (lf 878304194132918326) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642742935) (lf 9371864810638310735902) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 14161674320) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 134153170223166) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550627467) (lf 139647641436176) (lf 12550627467) (lf 12550627467)) (node (lf 532509) (lf 139650862661696) (lf 532509) (lf 532509)) (node (lf 1007643) (lf 1044951125986181200) (lf 1007643) (lf 1007643)) (node (lf 3227925) (lf 8560145030894435418160) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 8707908139066776682552) (lf 1335429)) (node (lf 417827) (lf 774702701744455704) (lf 417827) (lf 417827)) (node (lf 140200686117047) (lf 6863008549512073887796) (lf 140200686117047) (lf 140200686117047)) (node (lf 794717) (lf 93467615510536) (lf 794717) (lf 794717))) (node (node (lf 900799099506311300) (lf 3375457) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3020251149) (lf 7822347312344609701912) (lf 3020251149) (lf 3020251149)) (node (lf 128106595147973) (lf 7822284280641524072506) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 7010528436916257636364) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854089) (lf 1597468) (lf 26939175854089) (lf 26939175854089)) (node (lf 3557187605) (lf 927853678659469340) (lf 3557187605) (lf 3557187605)) (node (lf 131405666967751) (lf 950356287794053132) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976881) (lf 97867675353126) (lf 7449976881) (lf 7449976881))) (node (node (lf 2080579607) (lf 954873085252239432) (lf 2080579607) (lf 2080579607)) (node (lf 66524816023605) (lf 810742498980167724) (lf 66524816023605) (lf 66524816023605)) (node (lf 974919) (lf 950356289538883622) (lf 974919) (lf 974919)) (node (lf 16846315707) (lf 8560054952304818077732) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298439) (lf 7822131139562495524888) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953526449) (lf 7379562419573154644020) (lf 12953526449) (lf 12953526449)) (node (lf 1843423) (lf 8707601867903835865096) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 954857684640038940) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 1008908579166224442) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121032777) (lf 91268994875406) (lf 8121032777) (lf 8121032777))) (node (node (lf 114908697059465) (lf 12080930868) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973625493) (lf 105563719991326) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 950360685974847502) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 134151828045866) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 9663905808) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532881048) (lf 113261777895476) (lf 105565532881048) (lf 105565532881048)) (node (lf 2023575) (lf 1044951123838697520) (lf 2023575) (lf 2023575)) (node (lf 17114603713) (lf 8781695104366632828964) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 3825606693) (lf 123155503644696) (lf 3825606693) (lf 3825606693)) (node (lf 112713432342661) (lf 927840487338524724) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 8781695088973470040072) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 900818886352863260) (lf 3288702993) (lf 3288702993)) (node (lf 44535388872717) (lf 9371873843126332932172) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 8707908115977032499214) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 14228676692) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 7600878300367170224158) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085524113) (lf 1098994317488193556) (lf 123709085524113) (lf 123709085524113)) (node (lf 1103514964915290292) (lf 134152364916786) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 972878684850667656) (lf 94567664025616) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126002723126591642) (lf 112162668904506) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272265) (lf 1044951124375568440) (lf 15101272265) (lf 15101272265)) (node (lf 3514795) (lf 8707655929791062081578) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852209159) (lf 3440975) (lf 40133852209159) (lf 40133852209159)) (node (lf 10994736881380117200906) (lf 9371765728147973521432) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13490512007) (lf 7527136373262611120182) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069))) (node (node (lf 113809185431691) (lf 878307490117713936) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816619602099) (lf 864793387331960860) (lf 102816619602099) (lf 102816619602099)) (node (lf 130306960629957) (lf 950350789967396872) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307833233612) (lf 9002812830075578630164) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 83418980840616371656237074) (lf 918841538581725238) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9076653869361651925142) (lf 954849990474891294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 15973638254) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 130855843250256) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946329101) (lf 7379517363785671557136) (lf 1946329101) (lf 1946329101)) (node (lf 368669) (lf 123158724870216) (lf 368669) (lf 368669)) (node (lf 1810635) (lf 1062977069569114216) (lf 1810635) (lf 1810635)) (node (lf 3408153) (lf 8781587024572645507120) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 8707908142365311565886) (lf 1335431)) (node (lf 1466531) (lf 837753097467166744) (lf 1466531) (lf 1466531)) (node (lf 140200551866527) (lf 7822239241346715402292) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820701) (lf 104462731952136) (lf 6241820701) (lf 6241820701))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1143997876692516888) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 8265042167208377647162) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 7674638245168773726220) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 102265520603164) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639445) (lf 954876376337989660) (lf 3825639445) (lf 3825639445)) (node (lf 8191291231262545068174) (lf 1004407179904008204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315726417) (lf 127554489745446) (lf 7315726417) (lf 7315726417))) (node (node (lf 3691241495) (lf 1144026468625399884) (lf 3691241495) (lf 3691241495)) (node (lf 4362543129) (lf 7379535393577343860780) (lf 4362543129) (lf 4362543129)) (node (lf 1777875) (lf 950363986120392742) (lf 1777875) (lf 1777875)) (node (lf 958573) (lf 7231916400593078714404) (lf 958573) (lf 958573)))) (node (node (node (lf 9463472261) (lf 3277117) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 6641602569237720039448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 864790092555223092) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 6789149491433807593480) (lf 1843297) (lf 1843297))) (node (node (lf 42334217707533) (lf 3424633) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577765) (lf 12482723868) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 7822320312737077985344) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 114358739402766) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114910844559501) (lf 13087719478) (lf 114910844559501) (lf 114910844559501)) (node (lf 828761849185206420) (lf 123155906297886) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510223433) (lf 14161182740) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 107763951239216) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252196339615170568) (lf 900799095143366672) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3959840811) (lf 139650057355316) (lf 3959840811) (lf 3959840811)) (node (lf 5973385289) (lf 1098994319367241776) (lf 5973385289) (lf 5973385289)) (node (lf 17047486656) (lf 6789194543922755797030) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 4764852231) (lf 4764852231)) (node (lf 7046897701) (lf 7084360455804573614104) (lf 7046897701) (lf 7046897701)) (node (lf 117111747289221) (lf 9371900851529957670964) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 81373255860236) (lf 1876163) (lf 1876163))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 1008905279020367900) (lf 4362477585) (lf 4362477585)) (node (lf 100344827885064449117683724) (lf 9371900865823608832078) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250155) (lf 96766955749396) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 1597560) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 7084387480700872769566) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229322158224) (lf 14161412144) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147507) (lf 127555697705016) (lf 8121147507) (lf 8121147507))) (node (node (lf 3959660571) (lf 100065222246416) (lf 3959660571) (lf 3959660571)) (node (lf 532539) (lf 12483231802) (lf 532539) (lf 532539)) (node (lf 761931) (lf 950367286265937982) (lf 761931) (lf 761931)) (node (lf 3244301) (lf 8707908131370195288106) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899086345) (lf 3391829) (lf 4899086345) (lf 4899086345)) (node (lf 1053944578930204834) (lf 7822257240352062128152) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1646665) (lf 918834387595395126) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 6272631652368769122316) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124955787) (lf 13087473688) (lf 113810124955787) (lf 113810124955787)) (node (lf 133603213615283) (lf 954865381221548060) (lf 133603213615283) (lf 133603213615283)) (node (lf 8707854109071898132676) (lf 950357387037261832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307430383788) (lf 96768029491236) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 117108257235091) (lf 107214598504502) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 100067101294636) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 950356289404665892) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643491687329514818043960) (lf 134155988795496) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10551960982613777399830) (lf 7379535378184181071888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356211743) (lf 123158993305676) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 1071986467847127148) (lf 2056415) (lf 2056415)) (node (lf 3522841) (lf 8781713125362212110384) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597579) (lf 3326251) (lf 8781713142954398154832) (lf 1597579)) (node (lf 99517413499013) (lf 954846689523630104) (lf 99517413499013) (lf 99517413499013)) (node (lf 1144019321196298398) (lf 7084387492795500675124) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15101305045) (lf 130851011411976) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 837756396002066460) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906181) (lf 7822338323837052616762) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 7674674273965792755724) (lf 16040911047) (lf 16040911047))) (node (node (lf 82209907429028706310520840) (lf 123156241842204) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 7852171301) (lf 1144030862041055260) (lf 7852171301) (lf 7852171301)) (node (lf 44535523156041) (lf 1071972719187050508) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385143260479568) (lf 96768432144426) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12282175639) (lf 684626310076760080) (lf 12282175639) (lf 12282175639)) (node (lf 94300641436780481776877592) (lf 8265060173910305767468) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1777815) (lf 1044957720237375526) (lf 1777815) (lf 1777815)) (node (lf 14093884496544902398014) (lf 9002803831672416895012) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10000375941) (lf 3277119) (lf 10000375941) (lf 10000375941)) (node (lf 2617548809) (lf 98966247473176) (lf 2617548809) (lf 2617548809)) (node (lf 1613893) (lf 900818889574252596) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 8560054936911655288840) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 81000834017453136398098442) (lf 3539321) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693907620) (lf 13825064988) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772262603) (lf 8265060189303468556360) (lf 15772262603) (lf 15772262603)) (node (lf 15638233288) (lf 7674611224670521081870) (lf 15638233288) (lf 15638233288))) (node (node (lf 7674638247921714299016) (lf 12886237248) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1098979476296204436) (lf 7527082316872943042590) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709085573325) (lf 950357387842568212) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121131061) (lf 130853695766576) (lf 8121131061) (lf 8121131061))) (node (node (lf 101715094462613) (lf 79172890492944) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911211163) (lf 112162400469046) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967257) (lf 1044951123972915250) (lf 8120967257) (lf 8120967257)) (node (lf 3195139) (lf 8560118003799113007142) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 13355786375) (lf 13355786375)) (node (lf 7046832137) (lf 9371756720948718764056) (lf 7046832137) (lf 7046832137)) (node (lf 8412634141899923931268) (lf 7379535399074901999670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 91268860657676) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 878285499884830736) (lf 1171471) (lf 1171471)) (node (lf 11879678096) (lf 864791188308672540) (lf 11879678096) (lf 11879678096)) (node (lf 130306155323595) (lf 116010288668720) (lf 130306155323595) (lf 130306155323595)) (node (lf 893035) (lf 114359142055956) (lf 893035) (lf 893035))) (node (node (lf 29139004497941) (lf 837768497676632116) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 7822284265248361283614) (lf 101717107859607) (lf 101717107859607)) (node (lf 679955) (lf 14161477688) (lf 679955) (lf 679955)) (node (lf 8523800631) (lf 107764890763326) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 113259361976336) (lf 10671579283) (lf 10671579283)) (node (lf 483373) (lf 113262583201856) (lf 483373) (lf 483373)) (node (lf 1007699) (lf 950373883738456132) (lf 1007699) (lf 1007699)) (node (lf 3440913) (lf 8560090987698906873904) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110510650499207) (lf 3359063) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 7379562404179991855128) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 8265096208204882935862) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 7674584201973245181964) (lf 16443580645) (lf 16443580645))) (node (node (lf 927820697673220230) (lf 878307490654584856) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8929061901273753084066) (lf 900825483422728220) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8707854107422429315212) (lf 950373879711924232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452495) (lf 107763145932836) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136316053) (lf 954870335869190202) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524279136309) (lf 112161729380396) (lf 66524279136309) (lf 66524279136309)) (node (lf 9002984002601856041108) (lf 950363985986175012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040507) (lf 6272640672762163413028) (lf 1040507) (lf 1040507))) (node (node (lf 999886538786652302) (lf 8264979093723850162192) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216705591) (lf 123159127523406) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728667) (lf 6124949611188743929864) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 8707908135768241799218) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p32251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ae03a81b8a2d305840da41d18c5a100c0e85167816a39ba8b2c3a7038d458e2df86110c794586313875d0f0e0ffc8afc79f222e18f28aec635082e40ca2bec17f0af9456e2e191598d5e1de28abc2ef067518e62de85370c7145562c78488a2a71dfc88851518b2206ca8a7c6830449452e31a914aa29b18d4206914d00b208128a6c635081a447c87681df004507463bf81d1205d169e2d385af2297102481951498c224432863c561218d451e886818f113607dc404c84b10114516310854d0c8d450e1a6882b917220aa8a0c6110b8244340da913f9126448645c87f083a3074488847ffa2421ffa89ec5110e091e263c587890cd944ee2b287890e6d44e6319878d082e1eb289bc5610c4615f289ac5610af944ce2268578a26319f4378512f9ea2109c79a512d8ac215e2895c899112d44a60a782fc8fdf1fec3f7503da07a06d204ac1a508de16c2049c09300120252893c2ef078d449617783caa2470df41a650fd8c5643f2890c8d1111d447e31a840d223b069c10050fd8c7a223c46887ff119e43f288dc1e101da07fa87fc5bb0aba43fa417c84b105d44068808876a23306640ce8022a22f223c88ac8d1119d444e177836e87f318ac3af83f90f3d4446315875f08061e7a887c413034e40ca886c5c10c79442e23584b2a213232446351078916441643b885d91922172881c55d0b6a15d4826838ca203232446950ff8aea06d443b88c90fdd43f60fb85930f3d43ee43b88c9100143e60cf81ca900f226440347fb91921fea87bc897113222f287ac7ff11a2210a879c19f0ece0dba878c3f7070a3d42877c7ff11a21fe237bc62f0ded43b60f08200a1d7188c226857aa1d30e6c2e381b88987130c82150e7814641ba872c6a50d4616c2871c6d50e0508de10986a5046d431610983a906c216c435290c4a1c3199c32d805d0469437e45e90dd91321fd286dc7f71015436633f86b8a1af04a406950d58d9e028c159827a81bb02ac30340d981b2002c06e483f907e228c40d45018d421b542808238a1a71b3c13b50cd842e4332868c68b0e95432e36390caa19f1a748494837914620da866c14f065a41ca865c09d04d543263f488a3101d431e30f857ca18b01a411a50c3815209e2225c43509a6112a429c217064e1cc418044f5911a214a272c0db09ca13d430350c18d0a1d2a85fc2ab04f542f62378022a177026c06050b98cba195435c50b7886a15bc22450b5842e196c3318239002a0c12814c6c7205142ce10b8013003608e432e8304a163053c0c450af8132042c05d50ad8b9616c2855c67d0d7108de03482368da7011c36950a98d921bc2853c1e703ca008a852c20d076a1094841404d809a008a851c8d111651eee3dd8006a14307bc553509f83ca0f2a84ec20b068a0baa3dfc7bf000d426e34486f088c710e42798462904313bc27186068fef230441047d183721f443fb5095a12a208284cc43908c5425e03485b0a12b2304419509380c608d2848c2310466004c32d827ca11f0844024868f0451423634b86b89143207c3e6c64f0f9a2282289c43b00ca144c34f84748d971bbc36586cd0c0d08be3368023045e19b4011876903520dca845c2110d1a1cc4115800d06014226398874aa0ef084484482270ca2194c83b50898012002c11a865b04f1421e34e86b8a10b1b3c13c482582920ba23e3c7c7104941fe108907ea10707bc04d828f07e2099c40b8832a1030844113507f8082089a83ec8170fa941ee21c80490d1e117a3f5c43900921a3c23047cb8f961faa83cc65b0d71205e4608816844708441115077846a1406009827889f714042f784fa8fb722343ed47bd805607bc21c809b041a0edc0a4826d102e1ef43ea87e5018205c4263856908c541d63eb884f9162213a839c731060541c610880490d1e089a406c8b11019227633a803104391f0e3e1889d0c9d41be36a82788def187c2e486468deb1bd432986f6820723443ff41018202004c081506d8e62298e195874e94170e241ce8a6293d727ac3a18a0aa0d714bc357901a97371acc5cd5069815a181a833c7310cfe1d22832c0a90d9e09f2831c429116e22e442250618d661ac45b1505f9176417645688608d7f18bc2e7854f0c8d1af635f86510d79416e31785610b9216c282cc247047638b282bc62f0a7e12f428b449f841608241068f7e891f127c24785b09a2f1b543824d159a2a345c2d850558dae09e2829c3cf0f231e443c7866ca06f40dc10384b583c2008a257c4b50b3612ba369c4390aee1a2c23146d18da61b4430350518ba60732827c5d3039d4136448904b919221da43cc1f10ffb21e445c87fca09318440f8863b208f1fec464889090e7130c28d47a38c6616c43d186068f9f1f3c43950458c6211ac25e853d0a2d410e235862f0a86145a820ce351c82092c72147098daa09f2383c7090cb61c1a81fc1b9207b1ffc46887eca07718b40ee878703f20f263cf81d1900e226446c41c783a2167c0e343c7879218141e35039844e002c13c50378342077c10350358cfe1ada819c1e3040140c62e3838b0ee929761fb902e871b189c2da860b0c790de61bc838d18e20df461b4379950a29b41bc8a5c871b0e341c18c1aa05f065c0fb502d8c4e14ec2e08640a057170431c40a5814202943035029841a0ed41345027829e0c02812c03f01a9) (ReplayFast.packedGroup 6 0x22720fcc62d03f11906313864085d7083c17542ed841e0bb2174c20f05d109ae106826a84cf0834133426d841a09b2134c20d04d109be106826e888f10d42234449886a112210ec2090439142631485088aeb15742ba45718aba15c231fc6270c7d1e7e315879e83fb18b40fe41f58c5a07d20fdc62d03f51e76315879c8a1b18a428645078c52141a285c6290a15216644c88588f8322c43e047e791621f9a3e9c8b10fa51efe46187be90d322b443447e1915a1f8240ac8ad1029165645c8594910722e445b488191922202432c8c910c9215646888829083210442a4469911a11a23f4c8a30fd11eee46087ba9077230441d464f913e193a2f4c88b0bd1220e44385e8910322242f445959106165242cc8850b29215e440859488d3216423447c590ae11a2003c7c5000d1f063e08006a4531d648d5c78703ba46aa31cc6270c71489e0cb81f78c5a07da31dc6270c750546193873102a20d5c18051338b96188c8995225833608023d0c62b0f4140c63ae903094bb18b452e51458c5e45128f8c5d323e143b631a90eca253085c89450cb841a432a861c2152185424e1099092a1cf08548735065842a4192836c68d20d941ce10b9072a1170cac84552238d42345a82ac21520a921ce31888728e130854384422b842208aa114c2110451116e21c845a88c310e423047378aca1cda0aac56702a9089610882248473084c11c4275842a09d2323c62f0c8d08d610982348467084c1194231842608c22c0c5610b0115ee2b0857a8aff15842bf44c5887a131222ec43908b9117e21c845e8a2f18c428b4475887611d213ec21504f909de10a827684f7085413d4279842a09e228cc6310a31145631885148a3718c428d47ad8c661eb2181c21706050c1610b83048603085c18042fd842e0bf217fc21705fd409e10b9026840b18d410241ff8c6a07fa819c6352065080631a8200840718d4101510d8b9e44328d1c413234544ee3b0913aa1ab085486a50cf8426433a83bc2a920ed48860cc81c8840f18d4103521f83ea1794284521d832240ae2e08627037244fc815521b897a13f23e8c7d1113548668bb8774a42f00dc0455215883217aa909c54b0959484633f87490cba1ae2243c6b5090d4816318846b0b6147460e581cf02ee45fa88dc635223546c61c3819121fd45262b78db6a21b18bc31085490c8d233631383872361225e16a872490c307540e8485fa3a2217a425c84b1199217642e88648feb441424147f18c4e443444b8893113222e445e87f123e515e63139148890f158403c85c7073a48142c9858f03721fcc3fa88ad1132218445e84870ef610fc39c8578a41f171c39e91890eef46043bb520d81da03c401151898b8e18748c451f38b8e0e7403c86b523e5482e0cd915c8c7b189c31e52098b5a12ca903c3890eba1dd2902c5610b8e0e7435a92030ef2164445d88bd115a226443087f5090e06c421f81570af5480e2e3839d00f21ad4900c1b921be1de28ffc6210a7e13da8fec3a302fe46428fdc62d031e07da8a7c211229d47e60ab9134a3ef22e442f51f58b8a06e28f9d1d9037147c60cd8089039147be3bc88b3119f234431588cf0f3d208e4588822a3db43dc3bc51eb8f0e18ac1ff875f0f3d43f687e85870b0a0f228f4c0b51cd5479e2b385b0a3cb0e248f1c75d0ef1216e435885aa3c3033401145738aba15ca8efc15f0c2e1d0487f51dd8c2e476e0b090fea1eb18b487a51d98b261de23efc85f11721f7a8ebc4670911467e30d919ea3ab1c9c8e9c8b723a322e445451cf84220ce2113c339044e0cea3e4c007111a1f228d7c415235d473630881d5228f18b48a351cb83ce41be10a906ea39319f433651c7831e06d28e2c23b1e65470e03981b8a3830bbc19c502f8c5a100c81751bf8aba055c2ba4227808a089a8dec5d3011205140a1809f01b6010c01f84ad237716b40e451b9a0ba1fca8d9c1ef1cd921f63bc86fb236622ea425c89910f91f8e42587e29c7744843ef4e319c9e38c41208e3a90d723444355085806e034a0ddc215210906c60dd8587036146de88a88a4a36b15742dc81690e82185c2ba51338ac244ca875c56121d546ce39288ab915a22aa8d8c191228146be1779196a2d316ec8b451ad833618d40ff81cf039603b48d650419f76098482051ad82ea45fa8cbc3a321e515f62b0857c918f465c46351ab88020f2631583c8a337171c8cd51a98b8e18742ae81610e7a15d48d3d1810ee946262ae8161231146960c081790045468e31a81a703c6081a8d0c5ad0b560dba8cfc0b503e1467625e8606a2bf189c307877f22bd21de30a8876a33706d48ccd0df0ee9465e46488b486db0b7c218436b86d616bc1b648778efe1d642ae85b90e7a21da8cac61702c2063c87f5193a2aa1dc21e4c3c903ed46460cf918f8b9a072a8c6c5f10be60f2a8c5c55d23131cf42ba510f8c6a443a87ac1f721ea10a288ec6af0dc63dca2f5c5f30bd644728c3c41522254616044904e90ef15d443b887d1192226445a88d3119a1dc43ce91838e161e628c0d04b116945fe041807d004545f6371906aa2f715742208570a147428c1a6482991a220a28bcc8b50ee9428e8518828a2ef4454459487f91a221fc2ca51758ec21d9433651738bce44428b8c30d1df521264258848a2df235c438c8ad10e145b60b0873d21fd)) (q (ReplayFast.packedGroup 6 0x4dfe3ac9366a56316e43a0861325614df62208572a6f7100c5e152198e7e1e7e3bf92190f3d4de63ac875d19054dde3ba9375a1ee18ea9b9c5c7110644843bc8593036941561e59055078d4dc60058278a6df0274133536d856606ea9b5c5db0bb20f229b4c03f058d20be41788daa6cf16e439e861525614d960c8919aa6c740c49b0d17723d54d7e39e8c1aa6bb0fb49adc3db15ed450e3af914311a94d663ae91a8a6af1d7490c91eaa6ab394c70381151d654d4e29d863ea6a316fc4585331a66212aa9a7c15f11814ce60af9338a09b101c177918c919f233c44741b1a09a46d20c5c39d0361061e0c5800d030d4d3629980b511614d2e0b088c0a6931cf43ba52598b6e49629a3c15f072a23029a2c04101a547661ce838d11261ac48ec5343a0d2008a9a0c0a9004506c603981b0a67b058499e51cb85de1e3498c8767078e472c3d6533f8d9e426a99ec38b21fd4cee3419080a6730df40da51c3873a470a99bc0a304f14cd6817888ea6670d3441487eca66300f484c52b58e7e4ad2997c68d0e914cb644d87e302454cae305863aa6531ffc1c653278e7a49e2992c0750d5e4a22991c6970cfe19b2990c6d9015a09e2889c59f0b3a101c88950fd83ba10043c390fca63f1a1498ec6c90cd94c6e039839d2055193e32784f5088d4c6617793178f1a0f2a98ac07326220e7445e90dd03714c4e83a8446a6230e74358877aa583039c960850aa61f039c0fa530d8dc62ab285fc073217d204e42088128dfb1bfc37e866ca617078407b81fea6131abc2e187590c5612e423386fb0a0e21bc43892f111ae177c3ce530790d61422982c1d503ed4c0e23a85b0a48b065c9224a0b8dc6142450584d8a60315c497fd1810ee14bc644191f70b2a1de4244818d06ee4bc297ec85911794b1e96381f4a06b19fc81a92fb8cba1d2a97cc809117d411e823863c8e5f1cbc3a552f7833a023a97ac37f0ee94bce3c687aca5e301b40e752ef833e073a976c46b0a294bae31191370af61ce421f922ca5d3178c26c52e7910647dc91652a38dc64a8c26a52e589722152971c59d0b5e0722970c5af03954b7e30184fca5bb119c90e52db81e6008a92dd25b0ae94b66230868709f94b5e3b78f58a5ab1ad48f2519380ee464a969c59b0b5a0732968c75f249949ae8fb888324d54b3e3479098a0cf0cdc833833ea59b16bc0e752cb90e22252964c19b039d4b1e2c88508a58b0ff40ee9226a5871bec286850b0b224b062f281f4a57f12b421f8572a57b10fc39c912ca57701b408e52b983220e2c8b452b78832080295ac3950ee94ace43888d70f41441e2208613220e15ca958d1a70ae948ce03a9232a55f1be43ce52ad8086117a425c84b0f314aae283916f0f394aa60c780e703664a9e890927aa54b119c073927b23ee12228a8c48b091215bc8a852a38bc61e6293bc5c50e72160421f848b24ee1212950c60109fd4a7e3b384190f5949160ee9244a53b1dfc949c75925254a6e00a8182a37f1ce48df52998efe1e7294bc395036a4a562c98774a5271bec3ce529189ee010c230528fa36a1d048d347378ec60bcc39b51738bc61e72817c103222a45cc817528d8efe4a2e3ac879ca22344448bb903090af157425984af08ca10fc42b904b0ae14a2693690df23c54a1e0f18206a50b006c0c152838cfe40d4940c65d0e9149fe882857085e3068c178527d815241ba93dc80310de234293cd26d21be40c293bc5910ede06e2919c6af0916122421f85910b1e06cc3b8815724651c8e36e8722a4eb1e1c939c7590f3d47e639c91f8a3c70e2c8f1527188d6145a937c4c109f149b60c8838b0371457e3ac915ea4d71cf48c9c6af232549a62c78770a4cf1a143785265897e181a81bc1a9206d498e0c781d503e94986305873d071a41342b8525f8c2218f40ea925d911e040c0fa50efa1de07d292dd04b112218f292cc4410ae61354434887aa4af182c3a0923e8feb184c22087f50ae54956283871f0f9f1f3c457485d8906217426a5253829a07fa924d2490f5949460d08022a49f1d64926c77f0f3d492e3718722a4931be428642f185e20552923c68b08bd45e68c085708ea712f428a474d8ea619543a650ff8b761cf430a857521fe412c2c99178a48b1e1c1fe83c888f31d742dd855d0e7a185481888b3116a21fc82584790ae1490e2f28508a483182c39e923f8c7641342ba523d8342055291dc6a1047148e62c0907b067d48de3e4864ea46b1a0422f51d9a242220c2e391d922d146868d084aca45b48b43b8522b8dc61c7a90fc883243e48ac21f92338e7216023ddc7bb0fc948c6024868f045548be87b8640a45b163c241522b8d5e1dea90fd1f711061abc241858f0ef1487625c8506a3a30bbc1b55163808e117a8b0c4bd0a2d453626f8606a2831bec28351038d02116a869c7c10fad42fe1c3921ca1231ce43cc5083807200f42bd50598352412602f85b0a0771ce40ab857ea07301142bf50378346008a505c86b10c51ef618787bc91a318a490f48c98b9a4742461c1a72299230631391409173083484148b78c6a40da458c627209122b616c90389147182c881489f8b7e458244ec401207522663139162812b18d404a488d842a4242445c21521a5222610a90be889719cc2254501842a1402443c399141522161229058904b083c41242098412) (ReplayFast.packedGroup 6 0x273aa60c5d90bce451a9b0c5c726c2478aa5fc5c70eba06448f1838b116620a41a7446380861a1c23154bd801252ee0058104a973028c02094afa95e09e2a5bc329079552d613a8277001652baa59c217042a0f3a9b6c0a326d91b6e36d866ca1b7436c17654b180ba022aa53c65b04f117e62fc85f70c6618d4a5383ca933301044cc54af8ca64202a56c0a304e952ae341907ea95301ac01154a786b21072a52c69d0465528e39482eca94300b4a41549f802609e2a4ec683293700ec840549985de1072a4bc65b0de5519e21094669af319e46bc54958d3a42aaa49c02d0132520ea41821ca07b0e1c81e54918d3a480602e82389b23063c9004d79805a08726bac6a1046520e63ed883899eb2b1c37d8abe99e3018c1184ced99da364467a823f1af133b6678823b048a33b2678ccf104a235d2a47c401153152361f08ac6a9170f845ea51258bf217dc89254898072023aa43c05d0469521602e82309b6301746cfc69d0469361e6d88d871aea094c6cf4d87848e08ec6c34db19af236c41208d90a48b1d7c9225483a73a02eaa40c235003219b2a3fc05d28fb1a8411a547b8e520baaa3cc09d04d551de0838100a8eb016408254738d8e09aaa38c10701a951be319862f0f6151b602e8022a8d70e8c0e754698dd619b2384c0a90e11519e319862f0f694cae0ea861103e13ea62da932a9c931a848494e2b9c56095c12a8e489c573ea41308e2aa8cb094c12c8e40a8c70ce42bb8336a8c301a40318516a8bf1b3c15690c2a27b1b24350913ca8bb17448a2545b8ba2072aa2cc731060132f62988cbc997f148c2928cbe997b14a429b8cbca8af1b2437754558a2a146c0978558837b016c0de942ea8a7119437c851aa8a31284340803d08c11ff62ba87fd233d029e0a680a70045513e0319364a89b069c2068204a5cf170c35792e6a89714a437d94490f3a16142c7863b2596141aa24c8d711b221c489585070b0618eaa23c5cd010605f40e4544584ee09f405182c6a13b1ca484e5443807a1a04250845ea8831b3c34482b10de550fe7bc8f3f0e323dd2a1ec2af0082036a9efc75927bd50eea1d8fa51f0e0924716543ba87608f412a8e38a877391411f8fbea87322ac44a543788ee1adaa0dc1c3030538d671a8253048e097c7114e35a83609641208e34a837506c7135435a86a0a0c14a8f8ea86b3e6c1448fcca86750cc74c82951d0150ce150829b1f3550c670d8f17047e3c0a5cdc6b1173550be01c80909fa73f4c14782a11f213f4e74a82891d053a96004801503093a3e2df853126ed396e72d8fd3051e3a9272dc291054e3a3a4ccc689210100c60188035005a396a4c8c9910a4a266291fc5b5247d50b63588c1aa85702d4092542987125062a13c611283150963468224a84739841448e5ca8430104111541f98560ff45a35375a6ea1de2a0ec6d504ed506e1268f80a83316fc35891ed0c79505e05293d901a5505689681888eef1ac43bb541381ea1c12a08c7410eed503e3448224a81b1a643b5540b8b7e18f2a04c50b0bae18eaa03c60d0c755016208920ca8070f846105401814603529ffc0450b014ff602280490af54fee32f86650e094fe634b86b726d7194c382536584721d9435087ac95a714a45695335832e1d742df840326d648be99a863ca3f3220c89091f8a2b316fc29b922f22b143ae2e5913321d61ce40ab9364a7ef082c107834ea7eb1b943718b8aa70b4e1444853f3900a21c4401862d27e546e62e386af00ea06e48dc848aa7e7039c23385950bba14229f8c5c703694fbe2e39324a3f3171c8fc9030a7d718649f553ed8bc6141a8fcd1f903694fae3bf86e30b92187c37b851d09724a7446988652212135495e8798a6cb1d749b253e5a25a4f9489a53e98e961a2c2bd53e7a26a44b40a793e5808e060a9f1c5f10be60f329f0c77f27bf1dd48bb879ca7bb439411c53db8b9643aa9ecc03f008615ea906d3c3241a12d69e182050406069425a538380824e0a9ebc09f01fd02de3cc80b725d14f562e0863c85ff195417f53d38f0e233a9e8cf31076e3c7a9e7c1e304054f362cf85ad09614ca69949226a79740c487b8578a793063c9a553c788e603cc28b53a1a78e0c3c9d053c79db20c7477c53c5a3d62dc29e1c1df034208029e0c7431145496e305925a9027204c223523d83be48f29dfc40904054ef60d0914aa777064446053b9806e03529dbc521276b12e4285528f8b724a3a9d9c1e506014ec639a8300a4a3069492851418a5e12e42339140a07b05842dd81d520794ebe2dc85c3150d4eb60c8818f15392bb63ae875915d94bf697e8778a757173c2a784b2a34f1cf48d3520f8eba483a9d4c6af18811dde2dc87770ae9476e30b819123b54e9e0ea91faa74b1d648d451a7a34e15c29d1c4c50c0d4e861868ed2a07b065c81e9226a553119c954539f8eba4d9a3c5c78b0f594e7640687d6a0cb0af483282c6a7371cfc39e8c52a7334e6414a828905423a2a9ccd3991cf20a3c7c6539985060a6c73b422b808a1a341155397a72e2cac2008bb8a72f0ffc2018b2ca72b2f1c5eb83fd16714e362df938ca727063c81e91faa723011c84c538fa2ee1de2954c07525514e362dc85c715214e2e34d86990b614e262979106a70f46042ba538590ca1362467c8cf0c754e0e34482bb04554e063ac875d13e5))) (q (q (ReplayFast.packedGroup 6 0x428aae4c05901f5571e1b9836b0ec60c0aa31c21128c5269e03b89a6ab8b1ac46c852cf80924b3a53bc44114ed17a62ca85e8ab871d643c3840123dd41e63299078ab830cbcadfc045045156f635895bb80e63642adcc4a70d7956de04f80faab6b1ac47ab538f829e0c0a8ccc75924e61ac49c741b78b8e46640db55b3a9d656c6396874b0ca21daaad7c2310466019c87255ada46a40d4a7555ab8b92431c92394c6ab5308d4033836ea02b1274841845e9fcb40547f28719202106de2e3818f036d569e056827c8baf11bc85644db8422085415e44d789ae175c26d55a5a22a49caac1c39d2b05568e03986b125115686218840b0f61567e218840f0f6148d624d9234ab3b053c1928300ab37053c1e555998b72462aacbc883262156563c294c8ab2719f4ac390aaab231a1c36686eeab1f291ca878a4a94df29bc52f838b183929be1ca837f14dd56363448228ab171b3c37755898cfe4bec35c55878cb61bbaac2c6cf04f9560e1c48a68ab0316742cf836ea337063c8cd557f8ca6198c3a5557da8924302abdc059011553be3bf94ee9dc73b8c7ac55798ca6198c3a455778d1a55d615a907e9c8f403c7d382591c8d3b8e77181af1c39425684a83f0aae7093c7f8557186c60c12ab7c2b70de9404eab782be9fc73f8c8078713202555be3299444aadb010c84c5557a892555aab5c18f261d53bea77924eaad30ae437a45998b32181aab3c7312a8d512632a86630ddd1e86a2487a0a52f1cfc94b55658eba0e2c0cb919aaac703cc0a15561918e1dd206bc0a301ad4b6e07792daaabf09c41e6555da11e12baaadc68d04515566605840117a948663ac9218aaaf1a143a4555587161d74441882b20620d3439c82e5067546ae3ac91aa890306e42408f54aaa718c423590acaaa31ad4309844122f1553e37c93e0aa9b1d347785275880249d205bc73d016d4a5e2df863d1126220c8909296840703d4101554b88c612ba97ac75d25e9552601b843106e604cc02e808eaa8f1a343a5478ba8ae1e2c37750698c661e3483483cca9ab0e747ac46e98dd244d291cc68529a91ba62e59238816f442443286190dd202daaa2c211066d4ba635484b2a27f471c89f93d4a4f3420c0e448479156211a8d5c18f2355442e2e785432215210e8ea8778905b0fdc0c7839b24f240c445988bf020621249744807831e0e6c416882921ba201c42190e925d307ec08784288bb31764974554386060dd26c8c5c71b2155067a883b51e4554fe2e1861308821d0498048c7918e1e62a9ec4b908ce5442a9dc73f0e7a30d26fbcdb31bde1c4c6fb55398876158c2d855378c1a18e2a9ac0c50196008a910c5cd02ee48828bcc5b922f154ce855867d292d54c617a952caa5f165c2d281c8aa5b06640aa552b8b2e16940e552e18b3a4b82a94c19d00d5549e10b821306e146ee2cd91baaa4b11bc03554df811253cca6f5523896612b4a90c6812131547e02c8037011d34c66988d2f0b6154762ae8613110151ae9da87cf0e4921f63ac887ca4ff49fc2414773833e51aa2c2c7730b0a1deaa8dc52f0d5e441aa8cc7592a2f1bec3d0916f276945e68bc877aa99316e4a645515867e0cdc3988304aa27067404081c8a4e3151493855118eb21e1c37d92aaa4ab1b8c357852f0972119c92a550f8b9e150c323550d840a080c2cf85f30c8d542e2cd8646a0bf44d4a638739087e1dec82f8482aa13151c323859b0b3e145c30181fea6fb184c9be548184265202a83c611245d50a63ae9428a7c31d649f0533983224ce28e1c5c723854e262db9388a4f3171c93c53118b8e4c42944c5c72511495e2df9256a20f16dc88347f58b6e1fd2456c21511591bce36786f2997f14a465f54658cfe423298cc25728c948fe305923ea4c316d4930526d882a4c628f1c5c723c51f162e3926c886f10dc3e24469886e11a21fcc77f07f1541634b90aaa87b028ca1e53af8076088a95bc5c7275d09d60548274a2270e848894735834e4ada225c02f08951cce39986630cba1c1439a87ac90ef18ac43b55038336452aa63c5c9298d08ae19a822aa2770bdc89d516d8c3a45b2a80c3a5033e516aa7fc6390a6e22544558726a15b158485651878ece461aa7ec33f066e1cc43a448698a66136c4348fa8a9f7078c0ff54f98336073c88d917ea9ef1e1ca25512fa25e108c2128f329c9f10e421d865f0cae172c72754f58e7e1cf44b054f38cbe195c35c492d8dc61b9449654f1874e10c2a77c8d322121e628ffc439087a47faa76c3f3086153ae2e4861f2259538e21e86650876197c2a394e2a9d310e421e86210a9a13da7c5c4390876197c32b85cf0a9e393e35c84aa9c63393c718824d04b23e2aa73c4390cd2195c2e6857b225a05fc3a554c98e7a5322a72d01b1fd61c3c80e54e38e061452a70c7030a353f1e37d895a9c9f393c7e3823f1f5d3a3e3068e8ea99f182c46748859c6a533c4428f8704a238e2a6fc439087653762e984b0a9b74f3482754d980e640aaa6bc21905463f4a1dfc3bf0c0d5356a2282be90d321a444a54d3887210eca68c0890ba612b2a67ce351c863e6c11f8fbaa99b069c1b946f3855a1bca444c0a31111532e29291d710bf217c39354c98c2a212c2ba524b8a6a492aa63c61f0af5530ea618b80a48316fc92051178af2445c8f554c58c7e1ffc0fc54c381ce) (ReplayFast.packedGroup 6 0xf940b781cb033a43c410b946282df06b4183885306621af435896251e923b847818149041243240b741d382c65814210861f29ce1ecc18381ad076205fc37b861f0ba2531c89a868b202a071c8fe922110a60f9c0e4819d031a0cc41bb856128ce1e3401286bf08a60f94b16844321ea074ca599343079d110e47089ad214e008c13883ce804b56ac35e86b1004a3d247708f0302e60f940a487e50fd21fdc40782ed0c9608720edc79b105507668b68ac682c7076421087b3221a1f3c95b84790bca141c1eb882d0e7a18540c7910d02c622fc5e64163873643fc0ad81630e7a18542ae83d7031e18b428e853f10921abc0ed887b0ef623a447689fb088622d445e888308ce442442c927b0eb61d5c07580e9246e1e0c36f8798909344345e6482da21a32544fe86af0a7232922f2c47907ce44343e792b70a0e0f5c0c7854d221a2bdc30a873d117e2bc2283c3e7234a11e61f3910d0f9e4adcb028a111092141c2f2873d031e18b441689b308f226da416c18f0736076c4168ae08bcb2c244dd932515cd141e0c7839b0c4244343b38415230e4bcc2cf86f90c8e147429f90630e7a2aec35781db0ef626e44598467020621acb0885070bca47ea831cb0913764a9c58b4849ac0a063c1cd910d0a9a45142cf91871092185439e88bf15c21d741fb932720c601b41f282c92c362aaa45fc39b0d5e45e43bd88bd21ba43a423e91b89093063c1cd8b0915ce1abc1fb95f1251222cc45f806d020621240fd842901be0b240a1518787360ec4183834105de461c35886bd1e922b0430a873d21fe57e48bc8163104a0cc43fb8f0310160f94941c67b0439329695395e30a7e32928dccf7125063daa3e7c7cf07ce1bdc886854d031e0e6c28e91b88f9f1bdc29f854d0a3a44341f387cf234b0f5c50b47cf943a28644cf80e708ce0b5c357960b0f9e285437c95e6a1e3079c85391a508ae420cb1341d983b220ae21087b283b307642a9c3e7157907661f381d907ae2ada0ecd62307360f5c2e3861907ce154cab086e32bbe11dc8788ab50eba07644dd873d105640c2878c3e72c465584aef854f0d7e17bc55a839b084243c43d592ed075a3d542918abea1e310841d690f0ac5b0fdc55a55df8736108435e95deabe31d74aed915b0e7a2c22aefc3ad2b695586b0284210ece105417792f30dc649b48c683c70c065584aef950f1a2e561c7b282e3084a3cf2aefc4210d7a0b8c35895f1135d558637184150ece4bcc17786bf2ac2151c37f95df0c8e167c11a8374ac4b1af43588f728aa71bdc28e85530dc6589455a562ba7b20352b12c61f0b92063c1cd861923f2200c43388cb14ba17942f395dd89aa57743cc45538dee147430f85c9031e0e6cb028767082a0bbc979926d078e079c37196250aa6150c8dcc9af23722aea2a9c2150aa6488c9fd8375206e0604b14c45321064f64b13d3fd0095589637b85470a9e558635e86b11ee6561c68b482b90565582b11c3e714214b7628f92dcac430bbc93683c7042a429ab0fc5bf2c1d566630a9598a20b1cf430a84670b86587c2c283770396073c0ab806d2b324414244561f8c2a170c45a88bb20964174acc91d702ae01b40e4561d819e13eab0dc0cf0289542e310853f2a161d4ab0cc39b147d585e29f8646ac2b153c37b56138ba2191ab08c8bb11561094392560f8c1e18f2b06c60f26ef16fc9bb47cf8e4a1f3c286560b81ce170c3ae83f7032e4fcc0fd52a7831e4a9ab04c70525e54a562c39294ac0f0f9c1eb8acaa1a315ec8689134ac0b0f8cb01c3e71565580621087b8abff18dc3da55fda5f655fc38255fb8d5e170c44184830b1e456aaf7c52f2bdd57e635e95f78d623ddaafacab302c228faaf9c393220557c616b8f3aab2b055caca55ed85a61ac4af655ef8c261104357887aabdb47543bd50a3a146181aaf5cdcb1b52044c69740d7855e035aaf4c3891085579e3b3841525e521ee2e1887aabcb11ac2a29522a66302c415e53018b724c02916c6e71cdd21ee2b8887b2096417445a922ca2071ac42c25063a0c61dd2851c78d20d20f34422c6d9098920ae2f388b302062972403c44122051fb6233885c8d271cf4a7741d98736428c0ec45e18d5e478a23cc479264d11a639f873d17610d462e490c6869b173c235854309590766416839b031e171c316875d07ee20ac422880710060d441a68a5d03f6015439485e103b2039c08782ed21d24a2441387ed0d2611a443f50bd887642f295ec5c927b256aa885c54308d6173c998910a8907220c8fb877b257a120a422c39b031e2112af1c6bd1ed521163ae83f71056211421452a780ea039c23392a721d1440e7b491031ed516262c48880abc322d443284d4abbf151c9e351b9a372076caeec43f0e7253aa0edc5c700ea1abc0dc90df0b09001e02b81d903b6001c3f4816aabb71d741c28774a1eb0b5c87a54fd8cfa1ada415c39b1106448441591e321d209341a85499864a0f3a9f8c33f0d0a53f2999c3cf29320f328cdc7650f59428e1fb875d031e428c190831126664fc2851c75d031e40c4851919aa3a716148e9871eabb31964335874aabaf0514288813aabab0104aad52fb8ca24beaae9c6570cd21d2aac3c6512b0d574632f86690ed654e2ae7c6570cbe1adaa70c65f0876199421e94e0ab9b196433086b8ab970ab437a50a3861e)) (q (ReplayFast.packedGroup 6 0x32cc29b8893004a487a960d2e90a564b0297ec0e725f94c061ce9418a5ff12f429e92d509fa1c8e37c8722a5fb4b04974c5910a19460e8c18770a5b31cf43b852d5897a14f497652cd8a56183431d888f020621ac95fc4b9257b039c96352b3900a040c438888f281146063a091b523021612953c2f902a94a8e1c98f569c97392c7d5823f1f8549ee35794fea08f1844823932a8aeb4bfc2ba52478b26506291bc75d0b721574358838922c24bf445a846520964afa0d8c1b10719481637d92b3243947ee9c586b8a3df16b4a918047095947b62df860b0e824e1caf951dfa1ee57ca8dcc59d259946961db8f28a317224c8c3c8830ef545e61ee8b7aa2c31ac48f25147833205d40e44e8f8e723a3a89fc1610ae944160c7839523bd431e30894288bbf063c2ef506383de135a265c4cb2a39177e1ce934a8b2b14bc8a086fb0972119c43792ab0bbe165282fd1350b02172c83d4cb98d0e426252bc39d0726295a65bc045031132d6573844115c532ce29b8640992b166c28b4c938af6491c89a4c6d8eb247ba619c045044529de53b8a74871f0e3cb0c447982ea11e2618c13b028a15140824c2f8ba605f4b144a7f8ece159c0a6814f240a29fa608c21704260dd257fc13b028a037c28e850895eb50e43924adf8d623cea541c7151ea925a63d58f6090cf037c82248578d620b4c39247ed842e08541e347738a96586a34fcaf50a422bca26ec06d02ae071a0fbc1f7192651743dc4443a78e429a0fbc00717ba07dc3dc800719261a7c3b988670e7a174430c86bf0a9e02242f885f30fda2b7c37184dd23764ba422144dd92d2055ca64878518ba30441f784dd16f5110e8dd81c7095a0ddc22147ed8112153c2dc855d0ba218b40cb875d10ae1fb4354913e90cf1dcc0fb86e30e7a1af43588f772aae3dca3b9c00703ee2f8234fc773101e324c0fb8007160a1a7c3d991af22091dce3dc8c93000e1dcc3d985b90e7a17440cf861910ce02248c281c906ee055c8c5904b116a440a53fc767082a4bcc1ba922307a1219e39e8aff0dc6219c61791b5230257ca433d1af0852565464447738f72324c2e881f7000e2c1465b80890ee61a7a3f6c0890eea1dc41bb86a9230a16b49d5469f87da30d2242c4670a3e12120fbc7b903ee001c34f8a810fda30c41f68b008fdb1bdc2a78cb30a8e32e423385c30d5e147430f85c923fa05fc637838920bd1a7e3dc86f70a9e001c34f85c317b51a7e00381f70f721ecc52286f70a3a153c2a387ed15061a7c43390630dc61abc619817d2b5a29fa619c5c9218e40d453f48678dee151c2a7851d02fe531c21f8c3325ce219c46587ce986718646368cb50dc612e4af092068d3f1bdc2a3854f0a3a17242b0862f23fa067c3b3905b20c61b8c3578c95082a4bcc37c869f23a611d41bb9059039d29fe53f8f769507291437b851d0a9e151c30c8aff16061b8c35784b908ce217421f94eb298e05f40bf95ad14ff55f47b947ed8c32172439c873f218e53ac21f8a7f02fe30bc3f68c3294ff186453f8a830fdb1b8c2e186af09721fb289fd301116610fc43f8465095944161f08c8ea20318ec87cc6b10eba0e248f64c1187da3042864c6870d0a44b2831c3ed185d324e0fb8c9294bb00fc0c241f7873a001c0c78a5d20c607dc8a285c9219107de52e818f03ee0e748b641f7873a07da87ac4152c4136461f08c8a83ef29740038c9517c2297483180070f661bdc2a7851d0c3e17240ea85c7031e43d45ed86af2bf6200c45481f503ee1c7c39380df07e61be416492f30eaa1de46c888bd00da437409d81b502ae4af287ac6e317b943c62e3838b0eba4bf2874d3db066644ca864d16d17c1418e0038be3207f18dc3dc4ca58a82458264ac3e11795324e0038a4494bb001c55c49fd87fa21624fdc65b0de126ee29b85291925238647088bc93732354476c8830ee123a692791012b312386895961e917f199c378487b831e40fc0fa47378e8a1cda42cc60f228d214e1d0959e90930b6421848478c1e44fa416c059004520ae2dc9348901f1cf4af747cf8c324a8a3bdc5c325a9179637c950a8a0f02d4732447983ca54c222ad2d909f10fde2a686f6870b010405182af295d076e32b802283a71d1c22a858082df0f845214007800e58020b1c671043900960ab9372800f076c1f3816f02c606b4b028307004a001c2f285d10ee6067c214815707ae074c579910d0c4251745788647136a1abc29c853f220a2bd20e9c73d07ae01b42dc86e32a362bc40448479136900961eb81d302c6174431086470a7e1474886960502de0f9c283802515ba2bd44da960b15e1074e0b783e70ef60f5c0b783e72c0a058c2838add07ee0e1428e8af30dc6074a012c0250ef71bdc325c3d715ed00962a783d715ee51742e881ad060e187c0bf95ab226a00349fe8745060a00922f2c3d715b9141e8fe8ac082df058c0d69605060e05bc1f38007156a46bc56340078e7a18542dc855d0c5a1d741c283f7032e576c8d39367116610d40198103105221fc52e81fb27ee001a23cc53508f113760ba817b2a4616b485e81cf04e2526223cc3992bd9110e21f917888530e8c87c416f82de0f9c56041d385a61ac421488470e4d05beb0281630ba2519c21085610dee187c0bf91fd03a615243d994e7298e44d43c684e909ba139c30381e507ce) (q (ReplayFast.packedGroup 6 0x224443286e309b158e60449221298a58e4a9a563b8c224cac3fd88910c7d58e685a817f158a0fb45da56378c6a562607895af2a515316044922105b21dcc2e9813b298a0e9cac4951d015242f4b1a82c70d9e1bbc2289587215612c2b1ad08f04521a0c258563387da2eca880c5bf0c1e4402b18c88322c1562604485d308a6511c0be857f2b124f32a62c08905b205142a7813b038e05fca62562f8e7e5832b16cbd507b62ecab14c5bf24bd5316ad09064a7270754a625165811245929c2c4b90a421b8c9c2863ea57b4af49c95627ab1a0b0c11156258eb21d7460e562387c22acab10c5bf0d5e18e487bd0f70ee1029e0e781cb00b200e405341db8422076c114561b807656fe3418228ab5b159c2b08188a27b13e427f913d0f5a1ec293cc5cd02fa49e2ad4d16f0a19513e0cd911b03fe050c0ef917ea6cb0cd4adf5065a0ca0114ac682290586194c972c0a904f94b1602c808d001603fa8b3d2e525893aee20b81e30f1a18cc8514b7f8b0e16442444207a6ca513c0d282068afb17342be4b778b9658a2592c79b0f66459c51a8b7716fe2c925bbd5ad139e3aec5bb8b7ca9870ffc6364ebb8dee44342a195a896ef4fbc5bb910f154e0f845bc4b7f8efe569c30f95ad0dee273c28e8ebb2a1e530c29f8b7d0df22dfc94586e311ae22ac9d54ebb83e61e6c38381011d7558660f78170869f2e145bb8b87069e2c927dec2e706f63ef2320c5bf0c81584643591150a154fa62e6862327d244daaf7c6a105b25786837953d802608d2775c02b03de02ea73ec3312ab5396604c80bc806300c47758e59006639f2775c02b005e3baaa84cf951f4a091c7c153939dee3bec12e8f02a61307bc55652e5852a0a8c1508e9aa58b4b1414e82a71cf14b167ce829b1d054af695e8253049e3d5a95ecf3b04ae3cca77fcf091da615bc77f47bba1ca4c0a36bc6d704ed05b63dd816ca3b7066c82751ad90d6040c95e51738c5218349725159829a060a5c0c7670f59142e286850b0b1e45ca403c0f52a1217bc2f985170b5a07fa2cac3a52309120e0cd820487f3120c5c485950c3e2e0c1fc8aa710ee2dec0b09167146916562418b8916fe1afc5be852f0d5e456451a85951702151c40345958b8614bc3ac862b2a7a119c2ca8b79240a06340c783f320662c928acc6bf16fa174498486470a8e2e02241cb7f0dc61bd48ac8b830dee172430f851d0a8e153c3d78b8116fa2dec0fb95df08ce170c3578b25146a0e6c24188a90e4e0f5c2128b79082e3d928accb7f0e7a57bc5be86bf0f5e17cc5538b7b03ee577c5928a350e6a0e6c8ed8b7687f31cf42dc800707ae2c945bc910f07f22dda403cb7d16fe1bdc4038b82905346b40ef94f885c310845bf89cf0dea0b8437182d71e790d3e962834e8fff05849c9434f96ea2a9c3ae961f1122412caf08a35071646245c1834f0b9645645be434f954e587c448904b16ea578451a91891706224c890819707161f1444191e30ffe2de499a8b890816223c414875d23f24634172824d069d5786553961f1126220c1d395e1170617340bf96110e720cfc838857eac2316fc90352c587da2a9a3ffd2c50ffe587aaf0d6112bc22ddab08c3a5033e0f841f68b7916ea101c17791132c170dacb00c36f2bf31da4af655f182ae4cbe997833aabdb521c0e755e18e7a57845c295e38f5e459c5c455e18b720e344498883240d576e308863ca4ef055c0d7927687f3576c8bb83f8abbf2dec0038b250f66482c1eb8b78a2cf2e1c3bf862b0ba21d64aef8b830dee14748b3910d0a7e2df45c086af25e31bec94e846711aa4aac2eec5dd25e1459eaef8b832b5a2dfc3718aa70dea2dfc8b389ceabbf18542e8873d10ee16e40ab950116ee577c592950303362de40e5837726ad577e3ac840322a653bc46a86e311062dfc3b8910d0d5e2df2ad6c6f707ee151cad4cb7f27d62e02ad3cb8310ee058455354c3820e542c5bf86f50dc62a9c8b3c0d922cd3aeea618b810df63aeaacac36b0cba1d8cad4559183520dba959c86b02064bf22c1c805256621c42c1850caac3183c31f534983ca4d228cec5b52339547e2719590a6fb16dc9be5513824e547a85ac5d32a251b6636c95a6a1670d8c1de90b3216a09f2978c5c325e14bae2e192eaa3f30e2c8fc53098a464c228a8c5c522a11ff630b87fca82f1584a0b53158b8e4c528c9c5c3232549ae2db926a8f7b0a3c3de50eb871643aa9f9c52727e54abe16a86b30246122406f84650b1e4abc28d4cad8e8632b2aa2c0e7180152ce0cb94b2a05f33648178c7ca583039c29595450c7e0fcc44787ad020621ac37c92c083f314ac0fc55458a5618fc0fc888e8ea31a343a855318d6653faa8ec2c32b1a0af2a8dc43d087213faa60c5670aca0c02921c073248542fe29d90be8bb717040c784030ebe48bca6085db079152ce3af83c8908f17044235243870e06e20fdc019003e10ec07d851683f321ac08180e703f607e42c8924281af010406b54af8ba64f340e654998b3e0dd2a33c5a325e5518e26080aea8131fc45e6532fa65e0cda9fbc53b0c814eae357871ea70f15943a7534985f254b29a1c2172a894c9e0409050a64b12f428c52c78e824bd28cec60b0ae118c6318919c8bcf14ac07385e390d6040c2f385e3258d4ba622b857aa587039c961521f8d7a2212012c5bf0d5e) (ReplayFast.packedGroup 6 0x21b60cd81cf29f204bc2c5c1df03fd13661d082ef23a20dbc351909283db1b8c25c861d0df61dfc315846722824aac436858b10ca22040f684d8967f21ac08181d5257d201e2a3880695a702242e98623089a4f6c2a58c2f095a05dc85e80c724dd22c60e592f7038d1e860e390150ded178e291951682d705240b544c588da12c2249c32d204d0b060058492829b0b040a687a129be0e9c88088b105b210ac2f183c704e209cc23784c50196429c1e5878d0f6111be0048015031242d2160c7a129be0e941d391011162022416c87730ba60b0423790b50392066418086550cba198ca62908f21320af400584c488df022416c88b122021e841d394df058205142a2813b029a540c1d287730ba6053c81386550cba1ae49c884b108de52ec0c445e38112153c35f8145231a0b0606590b115a505363d094df029a4404458808905b21dcc16080cb15a6055c2f194df074a0e9c1bb842b241a2cfc5a08c1918b24e7c6294b418112174caf2854f0f5e050ca9180df08ca2d0460b8c1d10ee306a5a0cb4118b6313ca0f875f0a4648125a0d62526ce2d0c6138c57189a0ff42919518967f02242e98ad1188e2cfc6248c13188a185c2a7862d032e48da2f1d1010f42537c1608ad302ae0b640448773116205341d283770bc62d0457183d918c12d061ed8ca1273e327a569c0890ba642d40e481992a69178e1d383a506ee2b4c5a08b4d2736184c35885e2969b32bc1ec8b2096830f6c6554ad38f5e4d745a083ed15a52d0695887590eba2bb4599c3e118d50b0604482d9028a04ec3d094df074a0e9c88087730ba62ccc8f890b5237607240cc82c12c6a002c61842c1858208c444242c18936564c025934105812cce04482d902761e841d3906495ff0af4ac282c68f47564c16347a185b20224827819922020674a6f95350276476c0e388b10ee630c400580a903120af416182211972561c91045e38b7215d43ae8c1907b6319a0a6d1011162022416c877329be05340c6819b03320674a9a869f0bc62b1459c81450a3a04ec06f858c8bc7022416c877311624404a6f814d033a0664a9a869f028a15140cf819b031a178a34fc60b0c1a184458845e38b7e0b640a2851d0c761a7c0a2851d0b7e18ec4498883111e21ac8b086b1169e2d442f18b4c8d3f16fc16c813b01be58a44498883111e21ac16c90f915ca2b8c57386b10bc712e439e926915fd16360ea925d0c7d053604482d90ba607240a680cb008a0b1c04485d303920534004804505b2032c00582bd0d9e13160448c312a0609f2249c0a92a3905362c684931666194c04482d90ee6174c45895e50392055c8c283a5074e062400d8567029a1e8c262837705b21dcc34f87a1280e178c588925715a1178e3cd860d0bc51e865758b1316322a94201875f0c1a12e429886fb0f411a7e31b862523da18cc303878d16821a7c9ad8ad48d3f1a7c9204b4195b22b4e1ed8afa8b1b022445891850ba607241d38b330ca6124c0c487a305b21dccaf2801b098a19441d28015047205342b3815706ee18dc2c68633110a423c25786250a3a181c3c6956316811e8e0a682d9277a07fc56990650256552a2c6cb330ca246141d283a70112174c0e488b10312005411c861109260b640ab83770b1a221484784af0a3a178e35893508b1b2ccc3289185074a0e9c04485d3039222c40c480150472053430884930caa409c16c87732bca055c2c680df028604ec28e80b12c762dcc5b28b6b097222149c2944b287a1df41e7458d8c2202242e995e50392055c8c283a50f4643bc0ea80b1028a147431f888f020640bc2f181f50b1a065c8b98c7695a7053400d82d9277a07fc832827d0256557415f47a3874e174c5b28b6b16de12e429088851f5258d44478465260d124e8c283a70112174c0e48b330caa194c16c877311625794a6f86372202062400a801b0ace05342628ced0f46124c0a18cd115a54d469ba93512c494e165b98b5b16ca2dac25c94f6a6a34dd492b9378a3db2c7c59191ed15b543be823858721dd2b4e0a184c50c6e18943038793280a041234fc69f07b62b4a668d50302092d065a0861126a233449c28cd48f47174c0e4814d0ace0e942d8940d0ace18dc31287a299db18cc3d84b33a30a0e9c04485d3039222c416c8773272208a4599846d09621a740c4856719da4e2aab1c0b118612cce8c283a70112174c0e488b103120e9400a823904522cca9a8c5b5208e2d6c1ed8b469667022416c8b32968318445a081d526a1531604486b92799488604486b929b522c6458910181120b6410882130cc21964599c6b9110922c6a6f808924425314a9a819d230a0e9485a815701625854b1c8b332ac622c45618089244253140589535216a055c0bf819d230a0e94b1c8b332ac622c4b0a9632916316fc88081d5116144068808ab4a6eb16fc9ba560d8e7e1d74b065563966658e404482d924425314a9a9377216a05fc0ab80b12c2a1dcc5a285bf208e501e55f8521157943be0ea90ef26552d16b198ac2966758e404482d924425314a9a93770ba642d40bf80cb018a42f40ce9185074a02c4b0a85610ee658dc5a28b37166614845984b4581124ddc0ce918506ee2d129bbc5452ac52d169bb8aa307da2d129bbc60f16832d0459f937716992d06a0384b9169e2d049bbc75d0e7e4ddaa03c5bf280e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f5460188c915860e9c1ec8bb290db11dc21584758c6a1044206819b0ba2574440381cf00fa1f34330866b129a11d43b5905a8f9b066ca2d85d124a6066c2e881cf0106516ca2e840910da20a409390650dea0fe411191668d2b082c34a87cc97d72ffca0f819b17d5507e28e819b082203d40ff860303be145c28c859b087611c4a7c86670e052ffe28e8bff100e03d44a88953085a513a5ffc19b230a507c5f7852517fd507e28e819b230a104437b945d28b6055ca0f8bfb17f221dc5fa4beba30a14a429b8bea85ff0bfc114565387122ad282ad05504f2198c180565187f2183ca148b86ac9b1ac4b26564f8eba0e249ba564d8a524dd2436c86d24a6513ab25c6fb23d920be3af882f23d559260c69286a7db4164841808aa517119c29286fb27da4a2a440c0750d5e14e48ad88bb117a417486e8880ac0308f47f05123a89a392430250eb875e39241b9482f905e448a75dc56121d63aea891c19105ce448a955c17f0afd38ae7159002a3df0e9497751cb85de58048e851bd8816472a2c4c77f0eb2148c25c929d0df6162495548d3ac2a44342e8854f237a022421781cf23de071a2c4c58911a54e160b08876a54b0e849c2527f83aa1fe63fc919ea12f01d495247bba12e1eea7eec5b70882147c233927e9f433e8411d8fdca47f05a491f44938e62124ab23cf1704ae3bca8b8d1711e850c0e32e876906060dba3f7c7ef22d106ae00c8021035654e22c3cfbf04a63eda0fac1f5111e161c31d4ffb85ce0dec7fd51f580f247d2b22cef304a63c5ab21c2511de559061ac8d748fff07542dd87feac7f170499c52438b820644921563d846633c4118865f001212d2883c07902c2441aa08c1690c2e5042b1dd42527fe088ab1cc4e924694f762d8836127b901ee0d6807aac6f17348965633a08a5896aa28b389e5f0a4479750b7806642dab0bc27f20e13cbeb0b8ef52c4a1b74ac295770f2e3cbab12c29d1e3d585e36e95deabcb016c0e0808a81a7004c06954a38292528a86bc09f21ad5616ac28e61052239baaf1cef505223c12aefc2a305123caaaddc1c3075d56a614782a11de9569e13f86f4ab4b0a3c79452d79ef64b5c7b95585854e0a3c795556d8e7e26c2ab1c27f01b1557eaaf829f05263c7aaafcf2b050a3cf29bece631cde0a1c730488196fe220287fc16121fd47e60bf8350900b06448fc450b9012236c402887101ce1bec285487590ea4df29ffc04927fd181639a8605253d55761d2876706e5552e23385270a1911a62348bb4a7a71d7c9e9553b8b721e7e39e87590f3d363e6d48da7068a363aa8cd4f71b65545e38787191be553de3cb8db68ae705842b952dd8e7a496a43ac87510d64b7294bc61d02be4a5a89fc617227d537e00980d4a98b185c0b081f0967f17441d3817f202a071a3fccb3f0ff14a560c6929506ee072aa5dd5a510e9522624786b8889f180c2f9854b089e033427c54838a221c1a844c68d078e0cac84450ef833643ba8fdc68323f54d963469364a8f3085c109836aa897078c3c684170799507e297852317d5392ea0f8f85049a392aa0fc21904b2392a43dc1d501ce21ea8cdc2331aea466aa06c67d0ddd501ea6086068eef1d041ca8776a70b0bbc20391d1078e0ce49aed0770861225e3588896a6b704240d952758a5a21f2656ccad18552e1693a8b84a6a3085c10a83d0a5ef159418152bf833e0dcc0e781cb00ba5222958cb4724eb1cfc3a18b6e9977398c0848e10986f56bc4424b89a0ea03025c2c73d16852e0e0ce904896fb0a9433a9482964b0a4c7c649fb8ca227ea51ad57924cd27ae4f5873d13c1121ea9d8cbb0e8630da1ddc3bb06962ee21fcc2e117090e6e358839d2b750b865c382e1221a2df43109275146a0fe43d78b7b07362e0c2e48486873749d451a839b05c244345be86af0b8a1cf430a8585116a412c89f8aa687f349d45928a3485c349d451a8b8707f20b845bd87af164b2e2459295a6a4eb578caef8b86891f1a6424786bca4d303d4a2652538336073ca7c812d24a549960f081fea4bb1d644dc9274a46f020404392218046429caaf4c9f993e56ba90ec19b29f5481637d95a9253947b64359115243a163c3ce51db833e0dba8bcc6212c2d45ce01c8188a2d70e2c8ad515f8076022a8a0c6530d7144062df915ea1f3499433650ef8ba243168628482a1b701a411a50c5814e0802457c5bd0a6e1c9c457912b196542d60ce8081209d06d60c8838b036942c63e4881ca05f420c64950158c3e420cad54fd3819203440114fa397021d9c72483748c9f10d432743d587aa45e2777c26704d2000400286490c9a436c10e4eed8f561c1a36dc5630aca17ec2fe86da940f281c76d83191dc9281e18b83211eb9269e4d3807900e6281a4d3c9a7150d3ba636294789ac7126c22d41518d7a19fc0a883270e621ae49c585cb0e9d33b621782dc99a3167c1af8c309957358c6b085b0993f0d7c8624c778d0255b2104c2a3041131361d983b71e49311e04d8c458d8a09b2618c2370472019c2d84c2f851a0822613c0130016023a60ec2b129392dae5b58ed71da608ec76a4b6b96d607bc72e4b6b83de398c11d8e5e96cb2d9418e831f061a3bba5b2cb65061e0c847d14b659dd20c447764b4f821a398a5a6c0130016022a5a0cfd3054e0a4473b44a389461af2440c5c522d5) (ReplayFast.packedGroup 6 0x1ce448e91770f3e466447e839d12ad247637d93e091df1ebc4bd479fa7a624a4887892903c6007c00c879f265e23ba47fc73d27c123be3cf91b512ae24a48cc88ff12d62474477875d071646a49f7898b1312187c75d87b28f3f252c4ab89290f3e16bc7c593fb22723f1cae786b11ee94cbe07f93be931b531c19994ea8f3f24a48ae8929233218d44ab95d10b6617248da914b206623fc4b5898b131a0fcc3cf5199925218d40cd9199265e4f4c2e8910f2ba14f4e9638952a65f24a4905919992524b1c8bb898122ee255c997897ba33225ea437c86f11aa4a2a997c19b0c6a1744a9c86690cbe1ebc4c3876b17fe54044bf815710ed4b1e494903f22ee4b1c49e52dda25a0cd42bd52d986520cac2c052c78812169c31b92b38cca197cb0487b0a55710e421d84ab025e12c292dc4390cca007c2bf912d27c6463413c83251091494e21c80110042060cae9857ea49b058492d5209a36a250281dc73d131d18ee447863aa06340c481d81b4a30f0bbc1d0932ea2b753a48ad9186a3af14b428551cf9e5e3cf2713c25d04ae389a8dac3e7121d3b367e38ecca3330f9c48c518fa2ee24f28c5c6b323ad461e21c843d0a9a188427c458383c64efa0fac61103aa14ac0738583256607d28bbc3e1121d25461ce895093371cf44cd515b819e1bc2895c411244944a639e8f76a237039c23f88f0a1e317c43d650bd832243c2832c95703ee24a27fdc62329cd3ef66268f449683535c5a04fa18b9a15ea707d3fb2bcd31b62df92dc981700440109501254a06225ffc61f29cd2fce2e692aa97d7197c00c8234948f577caf145f78bfa17dc2d8483f8f8220f2137c405107e09ba4acc7670f6d255682785d32411254630894190b26230249ac2a92935236627480d4919f0b9c20887b085cf0b9c4a88935119e103420883f311b210ac523948d0dee150c4ac8955177e4fac5e04a478dee173c31a819b259220a424a849d2b6642b24acca4927d6292a4aad24f11aa187c2e7880491b3233c3c28951126a103420888d91792301c5fd85b90c2a1cf437187992c62232a46cc935119e25441f988d90c2a0f8439e94ef129b1b8c55e42e785ce25344674951919e0b9c886894d87c22aea173c41105ce523446742e785ce10341f9894d178e493c3ac91771289253646791eb11aa220c3af82e7128a24d649a88ce928b16dc35792d885cf0b9c46788d987c22b02173c8cf05ce1034208842b11b22f244f38c0d128a4fbc52949458822066ca2d817f07b62eda46cc8cf0f0e10ac173840d07e6236449ac3e11589236637b851d0b92493c2e187590d5e2354636888323ee1dc439c94eb087e122c03692c90712290403a89d6919f1024206841107e62ee45ec875f08562f5c92688d51106233c5e686af22b6170c8f1837f0ee2290c5d3873d033620a45e948cfa21a2f3c371861929de1cf45e986f727d6150c5e848cd821637ea42dcabb157a110456045099c1e0edc709448588ce110425c848510b614223cfc38b0f3d20be0398077148d20a60bf918e88eb0f6c55942e788ea102417387cd97aa0f8456142e7881210343e682e7081210441f98829105e23261f08bd6905f20bc436c3e117b120be1c585c707e61dfc8cc4829958e1d7c96888d511062b142e3838b22b61e7c55d961515810b9e173840910d911d641482e7081211d45218a3f07b20b9c5088475905211d4204841111922acc208840908ea20a44648ac70822102423a882911920fcc4178ab6919315e444f8893222e4484b1f8ba6913f2f641ec8bb690db290c1f08a10905310ac204847505ce10441f9882914a22f5c6069117158920a63ae882914a62b1c1c59426905316fc1c4882910da055c0c8955511aa224c8f58579156d20a62df838910da233455b8829158d21b65218a5310531e1c8cc4227a39e089a23ac40d08ea2f1a3e6cbb907c22ad223ac2e7081a29042088bc908122ee43c383f324e62364895857915690b9e204840d08220fcc1738475074e2fac44f87cd17722f245e389370f0e1d642dc88290ba2533c5e247cd88ea0e9c5f5819b230a0b9c204841107e61f3430585b510da233c9e988c917ad233e1f984110812066c23a83a7230a2fac3e682e70c1616d44368c0d1193462c7d4486d97e64f4c5e647cd833611d41d39185081210443e68c0b17aa2fbc3e6886d18111f3644f8475074e066c20684110c6a1744ae887cc913f11d41d3819b230a1024206841112b224d449d894512aa21b68f5918711a911d62048475174e0fb455b447585ce103420883f308ea2f245e38ba50f0e2ad4a5d91b488eb11d45da83d9158911d643682e708220fcc2dc8475176e24c444f8bb30f9a0ddc3cf489f85ce11d455986170822227c5db447588220f64563847505cd21b61738409081a10444ac8935127624bc4aa84758b7247ac8bb92c685cf10ac23a819b22361024206841107e62fac43685bd05ce2f0c6038bd30ebe1e1c467861115810b9e5f5819b2236102420686350ac2511c2e681cb039e56bc0bf8177225201f40ed894d119224d449d892f1ff63ef4173837b02723e824a6c93d121e0f64498486da30a25144a388c917d911d60cd886d0856461423a486d90da066c88d840d0c6a25444a98bef180647c42e980890ac2511c0bb90bd2b12008a436c19b22361024436895112a6)) (q (ReplayFast.packedGroup 6 0x19a432b894f0e921cf4935810f1da11c8e4a988e311ba10ec037843d0032007c07d851b0df22254455853b0c834eac4ab412191c60b544ab895311c614ec03784390c82226c44a87e31156243c4c380df024202c405a89490a7a4b5439184fa930f01bc21e843b0a36411437c924b1291215e42b89569303255c037843b087a145432f865728ae25244c08f8b0d6e41ac4a349819292243c008801f11c6035429a80b51d5125fe03785410dc625224b9c51d0b8e01bc37189490a7a188c919894685af250416b88e292e316bc668496f805a2df24b6c02b2c310b0604f82c08b1b18442c648ef8c2a23ba0acc28302b125ae2da924c836b171c0da49638c263f72293c5c50a4d25860cf955c8ae716ec2b9495d8b9240524a5c07f26ed24c61438ee8925b0ac499f43138626528a48ec6c9226124662dd913e84130c7410449098cee42da0fdc43d03f5241ea70806e920b538c0374903807639f2480c2b52955211615d8998815b02b442248fda3fe01ba47dd0930cb6430a240c5c5090123e60c89554845f51e411748f5829629fa479c52d258515d62dc857491e3148ca3548698c1a21a2477c5b9234d23b62e392b491cb079c83448df8c2649620fdc1fb00dd23762de8cb2871f0e3c52b48d18f3a45bcaa5483d8336511c90647f98d8a026c4268841102e1f7413683e101811e7e022832f04451dd62e887b88edb1eaca4146c39f4a09347c145918c464ba22c4c5890b223e641238faa8b23090411d8fea8b133f0c7dc82531f09161e7fe834b2009157e2af85872082097412d8e388b0f157c71b8fb704be3efa2afc55f0b0e09141238e448b0f157c720824d1fc1157e121824b0492390a2abc55f0aae5424121824b1f35157e2af8587049e095c7dd455f9f063e0412e8f868aaf08ec1209600896b18d430385a5040110ce10a800b003e02a425a43bb9eda134c7b4426fa87e07d60fa870f0e263dca0facf3d0e163cea043c5d3010e07220f8c1a72b8d06ae3cb8f7c82cf3d947a58f2b07763c620acc6c7076e09a2075c611272503a68ae85af227102ce20480f5279d01c630b80b302ce07c2037d1b51282243c038806f01d21e7c48781d503a2256a037d18f00de03ac2c4897312ae03a4477879e81d70e9c33286690cbe195c203948123a103a603785890842463c3cf81f312ae45dc4a58665003e197c32b80190f36102c0ac80eb074e568416c8beb0d721ac4082870504f21bc47ba8f171d723d5c7b98f631e5203a41a486c304dd03ae0378957121e03ac44c88931106223c08185bf231e102c3cf81d50cd20084ae988fd060206ac91381f529ea4634a7341f58eba3d3c1a1877483570fb44ae415992ae243c0758899111e040c308918f0f1a01bc3cf81d5129605641f688e525824c3c3b3819712b9056644c889311062244884888f020618442df878d03aa46bc0ac81f5259a4b0498785e70eaa065c4b791831ff61cf44b84159a852239a075c58912a501c61f6893080df16243cf890f231e255c0088669004201bc0c28071230e03ac4cd86110e7a50a44b840eb8cd2195c3a486570cbe1ae4afb4071a71a53d403880eb07da2582075d24d220a258a038c907120a06c447c406f8b1201bc03894f30b9610e4008843b0032022c25840718f3e07cc00c801f01fa252c21c8011011a573c2ab80711c323dac75b911b1ed101c64a58529132101bea79918f0ff2164420586330b121e7c0f98957087210ec03785cb1c9e12c42a581390862214c1bb81ab0eaa496c4a98e8f129101be8c7859108161e6c2c489570f3e243c210917712961ac495988df0ece254c2948899112647dc44786110b7e07540759375071221ac0818629086625b447d88dd08ce12240c7885910fe2344038806f080a157c074883e81d722644499121111e040c30885bf0866164c3ae876d2c524c1420288fb11ba40ac8e380eb01d220f401481590f81237e4ab890f231e4acc3aa89530b7e43dc44c47f9a31e1644205858924a6167495945918f6216264a586650cd2197c32b89010e921624b0a897b0f5e573c3808fc70cae19943778f79287e0b6449645898cd2195c48084390e92531c0ab8bff0e721e7c0f9894b0cca007c32f801901fa1ebc380858911c6039c2968ecc8b13243c3cf81d512ae252c28e85890a92164447888f50b861abc437875911d9164628589931212170c293450b81ce48142858591261d162628e890f0f3e07544ab894b0ff2063c2c4930f24fe202448c899711b64a322c4c62911e623d430e85888ff3075446f87f9120524063d7895712961e7c8c7890f1202247439e86650cbe195c380910d1efa246437786e31ef524767c5843929d607544f0852d123a25c43d78c0b133a2414285956a923b07544b54901887253ac3cf890f03aa463c4ab894b1202302c48e897112d707443d7899c923b255c39e87af1296199432f87011f8e3df2480c43929d600440108185123a240481d898f02c23b9248ec43929d624744b592b70d5e149439e8995120a063c4bd909713c125ee332865722b525aeae786af1eed247626386650cae1bbcae7911c92331bec4cb45278a4e4aa247ece0f231d23be49b933512b51e7e3cf917712ae4664963898111de261c48c88fd123a4e144bf491da2ee1e7c4a5895723324b1c4c088ef130e23f42e3843929d6) (ReplayFast.packedGroup 6 0x35bc0f7802b084e0a1404d8265059202c42b09473103a1f6c06084c7127a0c8c19592cf1baa112c6e4493d857a2a9a45cc8dd050a026c1838d3f1a9a3504a398323064e206469c8d4f101a35e2135c679043901ee46e807b0d3a09ac49e8d4c84d70c1c85288b90762254c13587131b7d255e1ac8cf092a715942b3895691730c1c45c407b91ba0c1c03d8953076222e24abcdc32ae2376a4a9c285013609ac6e19473103a1f6c7758115290e33da135c1ef060e42940158285013609942b285610ace0c141aa83631b8e376ca39881d0fb6093c77580c10e2635fc08a84c71bb20cac67d92cf1bba09ac6eb407b91ba15942b38d3f12a60c1403d8363076a350a4a9c8dd1a7e0bbc119407b9a9a237469f8265060e15942b08567060a0d546a0824f0e2634e46a4832b1a9e01ec00194511a89250612e8d48927b1c4c6a4483990720fc246ec3b7050a026c1838267103a1f6c69b88b905a23baa450c6a104a25904a438cf88fa715942b1931e8f8724f46cc4691848e36122ccc3130f8e206c133407b884e096c45c8ce6800709ac21f80b10d0635542fd85610bda0b24142800309fe01ec68184d30b3242045ce80450ade339a2ccc0b1058501ee0588d55050a0b2416180b10bda10fc2fd84ff0ac24204022825b1a8223746e8400384221c8c6aa828504d619dc017843501360c1c341820d0ac2159c2cc88a119f235046e98115008a0ca436394731b7220641db872910461f4c3e182ed0d22000c35d847700f60612450c26b0d06096c121908719dd166639c856f0b2e16940ab81cd050a026c1838561067607bc8528a1f0b3233e46e9811528e641f477545998ac2096c2cc8243070e33bc1b18ae684d709ac225c56f0ac207bc560426b8422112c391949d056e09fc33b84351aaa026c106826b099e25046da8d3d1b5a1b1c19484a71b4e53f41db87290d22228413649419282527413f8953065256e46a349539aaa026c6d894731032207c363820d12a61ca46dc82431b25254e3e186950d22366c25394fc9283084439195b91bd509ae108844b0e46527415b827f007619dc017843f1aaa026c05883070bf617b41358329128213e425394fd0d3a254c3eb87d51046205ca398dd31b86368c1db909c92a702f4083808f00b2355c4a7c10b1a4909ae017809b1a9a34f4363826b1032207442787db088e02f423b81070216023c02c8d22928308442258723293a35542ff85fd06520f3c4a083b71ab5250613f8677005e026c2fd85a10d7a11dc25384470a2a21344208c9d102e1f7413680bd0d8e14b46f5444ba93a09fc01d80b11aaa0b0c225894109a609fc33b802f0ff22526223894788ee1af24a0c0b10bda10fc2fd84ff1aaa17fc2fe85610b4616946a58dd106520f3c6d88dc106e236841db834518ca318422084cf18be129c6f4444b8bda02c421f85fb09fe15842cb81570ade112c0f78b11099e37a409c84a71162024a225c56f005e134c3fc844a927b131c9674937a12a2092494c5610ace0612487c5610ace32da47bc3530799238e01e8cb88e471a5c39148dd8ade134c5ce485786b25212416c7430e7e2e8a391c5650ac619f498e47038d921c1235bcea5046911562fd85610bda115422e46658f561eca32fc0370ac6159c04f882c8b33350c0d78cfa853f34f40d78cf28533165c2cc4287850e0a5c14f82851f210a1e1438e8305023a52143c287053239da16dc27f05b5195e83d9365225919262698dde8c83194432987028ab313446f1443b8032007c07d43c18b6e45ea1dfc5ef0a290b5e441912123e507ee74f8ea3099a3a720b3c67f0e9d0486324826c81d70f041df408d829e061203ac1e3262d00860378439087a199432f8657004201d404689490a7e23f431084f9221a251c35b87af12ae1abc4bd86f105ae0ae479d408d92ae1b8c32b8665098e1bbc010806f0022007c32f890f1302151c2a188e301aa251c35b80b50d5e3aaa03ac06f004210ec21e86650cbe1c0c28a8543128e241447180eb11ee01d400c8011011a195c4ab86b70d5e386a075c021120a006400f890701f646d44a082e700de10ec21e86650cbe1c0c28a8543128e14fc4a492250be6539c4ab880f129d0086037812101d603d4010906481d70484010894112a610f4037843b0a2e147428d86f924e2251c46e88951156215a010c12112a601bc21e8021125203ac2a2927129a6037c47b85c1031e497c48740eb804224a4090865f0cca254c037843d0876251c29b85bd01d61c0c483895b0a2a037c09885411292183491790fd126e24f4203890f086216341d2818f11ed03ae4a989470a6e0084494812100de10f421d81670a82145c48780df0b1a03ac0c7819707e623dc49b8beb12c1059e4a381210cae1994037843d08761bbc0b385150a3604c4ae7826e82cf1be44a989492a6e225445585370dc61902010c12100de10f43328669004210ec00f865f0cae006407a944d119e146c28b93cf04720c142a0827d28ae25fc0b34121a41207ec467865f0cae19944a98121128e237444991211106007c4ab86b70d5e1564a818f6304fa24f41da8f288ab3251c8f988f683f7197c32b895311c604844a388dd112a22ac449912123ee220c29d806f087a10ec00f801901f607ec28d85590df21c8c4ab86b70d5e1c944c389731ff623da4c3c9570d5e))) (q (q (ReplayFast.packedGroup 6 0x1db408a806d059202c42b087c30ade04ec4f047c38f2e378a3b6c5fb0ac217b496787eb093613f2280c5011be51a4610a85650ac61b3c344866c8433056c03d80031aaa158434e821904b6097c6e78df3066237d414d81ef0a020ac48388aaf0ade3782280c70f1bdd086634e815b00f6000c6aa82191a0a340412e8cf9053607bc1988d0707aa0ac43858d0287ab15848388aaf0ade33f210cc69d0ca201ec0018d55059200ec84082b11bee1a7403d951682b701ec0018d55060e35340ad82190ca21a746a4825f19ce00ec84082b10e16352a10cc307000635540ad82150aca158ca438ce704b6097c6a08d4906621a0c6a7866d0d9e1db20adc2150aca158c2b088b91a720a5c12982511a92339c867869d28a2348c6a28099021619ec10e88110fb602f410c86cf239101ee0ad807b1a7208ec1288d3b28fe339a03dc0031aaa08540ad807b24fa0b2405882c70e460f54225c23b0d210f56724850080f7056c14d81ef00f60f546938d2904a21a84a438ce487ab056c45c80031aaa0b2405883070132042c85787d7101a112c16383d51ae625bc6d0444b842a1c8c22587d30d4214066b982531b39112e183833d067e22846b983551ae901ee0ad80031aaa1b5410a823b0d221c8c03d8d890f2e36321eac6a12bc1056e3ec815b0006355410a86d50f860a6c1ea88391a92140493e82b10895140610a86d50f863524691850102160ac44e7871d2882351c2a08eec90730a6c19882150daa1f0c0f78839154e0ac412387971bdd20e61238df487ab056c3ec96410006355419883231b4a34ec1ea883924f90f560f7829b07aa0ec40158da51b2634a418990af0fb6209a1eac3d5283a369441cc2b10f2e36823ecc15b0646000c6aa82150daa1f0c18385ff0bfa168c2d283cb0e120f541ba829b0fb2365c69d8d931a52109401581ef076620e485747d9853617f42ff83cb11ba1f642808d3f05620ecc1a58b9291bb091c6ec47d983de1f64696883787660d2c56e47d9884a07bc015829b215e1f6441b83f10766091c6df43d58daa08542b285630d4219b4110941c82b7000c6aa82150daa1f0c0ad8dcf1a8215942b1829b03de2a9c11083d50cd91f0e2b285630d2e1a0c336415b82b60ddc0018d550daa08542b285630f861a8433682210d1a35d48ab941c8f87056c0018d550daa08542b285630f8619b4341804c8f871a5c02645019a92112e38c8d4a82b70ddc0018d550daa085416480b102b60cfc163807b0fa61a842ab42199a96134c6a2415b86ee000c6aa86d5042a0b2419b833f283a0bbc280855700f715942b1932280070864225821700f6000c0ad832b0f861c8c4a047c39a9e1db63cb8d4a82b708641278d388007000c0ad42858d92499a0adc2c90162099415e895a800702c410c844b042e01ec13282c90aca158c001822105861b24391866d0d42013612e87c28007112c1958219000601ec183828506ee085c04d8265041a158485281ef155e01346ee856f20e2375a026c56103de2abc485802b059202c42ff85fb0ac6159c3b6894f2a5602bc77589ad141e1f5c09d815b007601343e042198896085c03d8265059202c42b2856304320af411082c306461b24391866d1b9e0f563508267848e365210cc28508960864133800300f60c1c2b083d51afa42940f7832b1b8e2abc3b689531a5e4b3c3f5810b0a9626b21eac28501360c1c2b2856706460b5477590a50faa35fc40b83530eda0c1469383b126dd099e69c83231a810866001844b00f60a1404d8307005a08641ea8d41064e0b546a78679043a202c40888170fb6099c05d43d5805a085c142809b060e0f5419388dd0e460b5477587d7101a30bc10e86791bf123761298d6a9143058c10e86791be90f56142802d01360c1c85281ef1b8e1db4697810b215e25bc3eb8dd1101a058c450421984320994164933084cf112c142809b0aca159c13383b1060a07bc1ea83a11a8122e6016802b1a71000e225821700f6000c6a388b90e461c746a448b99a8e1c6c6a5400383de0a1405885ed04ca0b2445c82c30bf613f4556844b060e158446e893d06460cac96785591bce37b40018dde8ab3133c2ac493d8136158449e84cf09a236246f18def28a20944681493d8ac2379c6f48d8312de134c08a8ddf28a233fa46ec307050a02c42f68265059222e416185fb09fa2ab422588dd04ba24f419389731bd21e5c6f6497380560a1404d811909a23bac6c487d7101a058a49ecdd109a2372a46ec6a9155a158455785a10b2e0c8c19592cf0956254c5588aab0ede11046f248b99ace112c03d80b1060e429445c871d1143085c39186c91bb2426c6c2824f047622846ce48b9842e1c8c3648265059215942b182bd04420c8c33686a10e3a373c3e1c2431b39112e46e8d5a80f723746ad893d050a026c2b08323065601ec45c8dd31baa00ac0f79473103a1f6c06084c708964b3c6e4407b80f61f0c1218da28f8701ec49e832b06460a1404d82650ac251cc40e87db0e26090c69d8da51b3a00ac0f780030f8603024adc2852141254e6ea856f1b9124f61428265059202c415e893d214234e249ec2c90162099403d88dd12a60af41428561127a0ddc19388b90476094c1288da51b3a33bc0f79451155e15bc6cc49539b2608ec6bd493d849e08ec6ca407b91ba01ec21388b91ab6) (ReplayFast.packedGroup 6 0x1a34844832b210220b4456918d1ec655e45bb8b9a88f7102c218840b1e6a0c6c7b287971ece240c3468e17105a097c7b1431b88160c6c23d8efd05621a2415b82bb078e4f8c2188e670646559c7b395c12b1a423c76e93ff1ebe07bc190856f15a911ee205847b1ec619f4416c40b0d7242343b292f288f7102c23d842f1027094c79a447b84ae3d4218dcceb081635843c686330dea131c67d8efd06361b3c9b689890de244c49338e670c4613ac277866f1ec63d9c016882d1ec23d7c0b1847b10250c6e2058cfb1dfa33b448e82851ec60c6c1208f128637102c675878d23364a9418d8355078d0c6e7b38f5111f20c6c5c74ced99d61ebc6764cfb99d61ebc34486f10d9233b6af380e9069d33ae2058ceb1eca33b44968ced081633ac7b28f25108a0a3c7334ced88163bf467682891e4933b62058efd19d63d949b682a11ccd33ae2058ceb05463bf2675c40b1e5e09fc15394b91ccd30be34e9487185d2586207896099cb3394b238f1099cf0e1c5e34ce599ca3d5c11e8f0299cb09041258efa99a3382c1208e0c99670e743ff4c9f83960664a8a4c9d8a764cb48164c65a226067c8e54c4d8c42584a617c19f209e1af2605c7971eb129fe53f836a97ff4744af382ef14ff1a8453f4ba38ece069c5d1837297d317f45c04ba38c0a39241024b9d8a761c9a5bec17f038d2c4602c810101fe07849128b4c94af4394a4348f99ea23d8c3b78f6690e7190484687070c82442a00cc8f911a9004687785d10032004403792c91622191a188c30906222aac8668aac8623295c184c311061221cc18a83191df24d947a743119e8645c418783111db64d947ae48739e860c5c76c40f781ee21ca588c543011d2abe1e393b107992ab65568efb063a3b6a556c315062e3b4a555caab063e0c6477d4aab9eba0c547844a7f846608d43b3959094af295c5039073001a25ca52bc045271e28d632a822886073ef462683b51e4107c69e181a7040a07c4181909293fb0e9c04949cf8106071a4cec19d264d266e4cd825504b63e6a4cdcfe104a23e9248cd04b123126661ec8bae932f14c491549958ade1e624c9d299236e1c7a4c8c78d07a1263e1438f9d1f9e0a2c74d48f9a24223e40ab81b493171c3438a8f3c811b061c0468338931309e4990827703ce181a4c3d55f26f925fe1cc897e930309dc472827892ff0e5c1c08a6c8b1f1d542c7924892f753ac8b1835080eb105c03a49738656556a4adc673005e111a494c0a901fd044608881130236381a088ce1102223aca45ccf391c320454735447d8b62256c23e85b10bda04c4323812d12f622e40238929039e33b416c87b8917304c409485fb0bda13f445c82b720e122e62f68129026217ec27e945f1aaa131c096810712e6433c45c8d6b04b2354245cc8b9013633ac6738d01051602f43eb880d063a058a4b9c12d12e633a24bdc5b108fa04c40968561259e33a44bd845b0ca2424c4b9497b8ac24b3c25990cf12e7354c11f8d5088fb04c42d8847d1acd25be328949688fb16c44ad8129026217ec2f684f9025a12b46748d6508fa133c5f4495b8252342a4a9c6230c610d6e1ad85b0929f429c81b92a692931a0c35c43bb877639aa101c411040525063a39134927b1ebc52749378a6e49dc012490ba7e64c3a46ec0092535228635e826e9073002c94247d9833e1eec1ba476d8eda0f843c68ba707da1db623a876c8fa716fc39f88e125e91db63c68ab683bb07744fe46a7872a05943a08ef08d23327c1ba467f8d0219fc8964649801a023a2cac19f0b29158e2e490d08ab3423c89645018ace4bda225c53f097a4a4490d43d586320c5c45142978ab219246f44219874607320adc6811ac5026632d909280f7352c6fc856f1bc5000e03d80031aaa15842d085a30132056c122829b04320a5c34882b10d4e527467381ef146a0f54683429782b6112c11d824519d601ec6c595b90e2a360a10cc29b02b6091411d82c9016217ec2b085ed043234e42258ceb1b12514427f8d8109a60b1c984421982b6091c12180b10bf617b410c8d411ba2373c0f7876d09fe20e46e4421982b6091c122807b066214043e980b10bda17ec3b684ff0ac208646a58df91bc607bc2b78b110ab256e46f4421984321c3c6a6421983de1e5c41c8de482b702640ad8da100f61c3c6d1415b82b6000c4968d5482b702642b08d73052e094c1288d9d19de51446cc815b099e56e46cd415b860e35cc69d802b0cf6087440884f51291026604c815b060e0a6c10c869d03de158ca4283411142361412e8d7d06aa0d646bd87d91afd22861a0824f04a6373c1aa83591b7e37643ecc3b3084a24da2b1c56304a60944680456399d6097c6c242198132056c0018d55290e08cc0f7856304320d6485983368ac710942b18ceb04b62ae41d08d7c8ac7093c1288cf907422ae210ccd7f04a233ea04cc0031aaa0864348815b00f6085405885fb0bda07bc04c87d9066254f42b18d0319f20974680876d09fe33f441cc4d315791f6634882152a7a158c3e9cd030f871e5c68345638ac6159c01d946c841f1e5c6fa40998d22096c12f87c303de0a6c01580b106560cc46dc8dcf041e0524867876d1a5e02646e447c383de0a6c01580b10f8637546fa8323219e1db46e28d351bca083c0a480998132013c857843521a51f0e0588501219e)) (q (ReplayFast.packedGroup 6 0xec42098c5318ae29640f88b9b168522064f083db0826314c62b8a59221a30f462a8759073a22025cdc18f245231525c8d3c516a1104e2098ac0971b18449a94b3f8be2180427c4a3da90e071a3dad2431901104e1f08ac117a6104c1f38be08827104c3da83a5080e319446247b59786431c6024657a8523012209cac117a628f432b8637167e069c8d18413118a1ed45c5c2ef0f1a3e8a59fcbe1166a001c6024b27a386164c9804b0f8a52584251eca3d17a52a3644895da947b195c462897b0742101c5ff8c0692f71e6c465c6370f6123161f68bb0818f031c8f0465797862b0452685791126220c2e09161180913a627482c68bb7176c32b8b508f77560ca0c45db8bb62cd232bd37b23990fde28e9374836f58542e4861f07ee06dc51e8656836f585435e86f707ee06dc2178139026e0b6437a87bb118a230e46182a3054e3a02462c6bd118a0a8c77d82611c152316723826104ae38ba461ceab05423eb23ddc6bd17361e4e70d8f5704aa3c0a1b3c2411c6d0a1e35e8ce4836f585430f81b70dee151c28e87af07ee17242b0862f06ce420c9ec813b0f260da437a828722ce232c1d095ae86d30b1c1b482bc850f1af437a88fb050e2e6c4cd8e431c8a093c71647938c3e17241b390832c2a487a1b4d0c92b150d9eb0a83f72b560da435e88c50f5e0d9c3c981bd0122017402f905b0f7656c23c9d61506ce1af42e485610c5e30da397c0ad01d50d9eb0a83f72b560da4462861f0dee151c2b0862f0f260d9cabf872e86cf58541fb95ab06d21af437b85470b921584317833308620d9c2ab48ada95a459a3ddc3330aad1e4eb0a83f72b560da446287470f264a6c04847938dee151c3d7861f0ca2194c1b487470caa58541fb95ab0d7a23142e485610c5e22b43c9840711851c06206920c86d3172437b85470f5e187c1fb961512f61944329870121925854450436786ce0da43dd4a3da0f64b72397c72f1159232e5c58b9110c62e32462c5c90dee187c3d7961507ee2cfc6008d4d036e151c32b88c506ee10bc6938a3d18b6232c6254a3d9802187c6a686f70a3a2a3451e8c48951b172430f86570dee147454693eb253a30e4afd88d4951b310c465c6e31af12316b0a83f70f5e187c37b8547036e2cfc6a68c010b92195c462862b0a3a232c62486b11872310c3ac877f25e1232eb0a83f70f5e187c37b8547036e2cfc6a68c010b92195c462851d119628f64318c4e919758541fb87af0c3e1bdc2a381b7167e353460085c90cae231435893eb0dc6403c1c48c150dc647bc7d681392ae5231662d8c512752312c62086e30b86403c7d6824f04aa532a461c431110a25c43dd83611a4506de0db88c507260fdc51e81b7118a1cfc37b85470a3a232c35891d30df6230a465c73f0efe18643cc88cb110657ca51ec1b7118a0fdc37b85470d620e4c371873f0efe161445991152526230e1f68b0e836f0fdc30f9615060e353437b85470a3a1ebc2e48d730e7e06dc3718ba1199e330432b95f3117641742e28d61151906deb0a85c90c3e1bdc1fb87af060e35346008d73186235ec39f8d51120a151c2b0862f0cae35f44ae81352106230c0db83931fca3f8cabf92fb0e0106de0ab806d06ee0e94a1782c722ce416451e8b270eaa06da6bed6150b92187c1fb83070cae1bdc6a68c011ae635e46bdc307085e04dc16c865707263e9c8078ea305422e6a618cd730e7e58541fb861f060e30046a686f70f5e17242b0862f0cae0e4c6bd8c3102720b645d08e469af758542e4861f07ee0c1c32b8c010ac218bc21783ab1a4e30da6bcc6b11fe239341288fac97431b943718ba098630e4c7f2830725f656c461885569ae71ebc6064c018c3e172481a867f12f5231646283f70dee14744318bf8918b1bdc2a38c0090c71bec3bf86190dc612e48f68863118a57722e2c5c500f2462a6b7c70704dd358e05686069ac3585435e86f70b92158431782d9058e04d48f78c368caf4ff432b955b20bd354632c95d912f535362e4957d219225ea0f8d11f0c0610342f581a7100e01bc8a2854d0b3a304490680cd09f200f40a2842f03e125e62e8819b0391246e48d891707ce25e248dc3d707c2246a60fd607183d351e1808b649a870104adf4c1f983e0f8456644d189a207ea1c7d3c7097a036a1bcc38f06f134be2f983ce9a533b9c1908f9e9a4f17340e1902e9a471cb43b54d0599e2521409d42398472036e004801301b534062f785f3015d2b965728289052a3c7a572cef705063bd2570c2f5213d09ee051827a92c72b8c5708ae512c62b9a309d37121010f0630983c094ef29dc5394cff9efe0a0c7c04cfb852a0a247d947ef83aa063c3f794c499db556459b4ceb99d6091c1228e0499d737fc12f8e8896ef3804742824d1d311da632e87692a852c9600a80090311263e037920c85033cbc15282811e790a967978f2a85030a04782428dabea2ec2143c287131e0a341528b24851b39e41468e8a89cb14ec9ba4153801a054c27249898af2502c53d491d8b4a168c1b748df8972237a47cc651250122b641c9159274511ee3ae96208637102c18d8efd115a3cd411d825304a211ea456c40b06363bf42178f5104ae08f412a847b9ec63c4c6d88e168637102c18d8f6508f622b415490890f2e3d9a456c47b08160c6c7b28ceb05be1e5c7b394250456) (q (ReplayFast.packedGroup 6 0x148431f93b69743114c2bf46cb8ac24324365463fa59618fa2c3c5871f812e6e918903888a311442bf4b9589ce0b1a4f0c59f03fd16de4f08646890b16dc28f848496d32da419c491d85de449c1b59581123a09cc872948083af07540eb8b5a972305ec10f8336971721845204a5b87da296a5b8c02100452dbe0ce807d039d2db685a80228897188422547df8a6a16dc03b86b3088250ac3ef848a96d346fc19b4b618b62439486d4b518366037cb244b438a9a587259ac3e116b52c7e3599388962f1bb4a3447f588ce147c3fa4a9388322a4a54ac5690e86553229fc6210a7e486a549c1a71716468a4c7c0f5131d2a4634b8948951f1d9c20c94cc950f1a5c9b5908c94d33c3479d824d1c21296601b8c2701a9293615f8d43058528be00a81992605287e8739166918b15a4462490b8cba242a4f0c5f303fd26ee09c84fa934f05a49e049939376325c4dd8525194d242e331870491a703d465245c58a4a1712462c1690519220620a8bfe8ebf1b8c39040f9a61603e401145e38ebe178a3b1d15d0b3e4512315c3e70a172f8400cc019158112d612f91e483e31d8c1b74019918a142c00c8bf50c5607c425a850b10df18dc8d787b08a17220443784b503e2540c28548d1a8020afa44ecd1727c5220625a81f1074a067c203886f08261ec431785d12a0247bc01c81892b5a0be41b590e52bd921be3d78c028f77008490647b582f6273a2eec14d11a5176e1d290f2896b12d4560450b8bba2cd226cc00929bd12d6526801917ea13644f08535016a1eec0f884b5081240cc0d285ad0b061ebc28585db0f6a17bc32193e323d2145415590e326da1a5c79c8f6d0e323daa3dac1f1096a1eec2c187af081240cc0d284d900322fd44f080b50bb6443ca878bc314b230122edc7b50e0e4f5c738450b93c22fd405a85da89b3293425a801903e21eec3d781e3100e1ed44828409206616b42cf858301be443c5fa88810be2190c9a8920d180e142c04284ad0086011c9f1814505b210bcae584d90dce3b8a285c86f18f6330c66a86e30ebe14bc285486f8a4621ba440c4b5003207c43dd87af100e1ed420490330b3e160c06f8bf50d7e191c603851d17fa21be9da887111ae07b49468cc68f7729343dd89e1096a1ebc6038b35180a1f663ac839a8f772cd425a81f10f761f64603886117da2f0c35f83ed209a2ec23ecc7af09691eee25a87af03e200645fa8c070f76151c59a8bf50a5e21843718f6d17862314aab92a48f7707b45fe47b5980e1bec5fe41ed8a4607b22f2c03b0579176e37a80d9245a0b82285c6af132512d656084b514991366b288b94896b006428585db09b2300c31287b100322fd430d8579112644843c6944b096a278429987b50f76164c98d44b58812078c05980ad0969136628585db118a069c8d1840909b1176e52687d90bca300c2ed8c068fb3231459a850b080e0bbc1d08c03031e3014aca839d230e055c46046578c02180c1e545e58a16006460185e517ea18ae30d8657178517961f68bb10a4f102c1d08bfe85cf0b64173450b958207c61f08bd28033220431080190f5e4434285852728ba1744a8189e10c8e07c45b88b610a7214fc357862b0eb21dfc9788b688a4f142c44080190a4e07c688686210f5e33745b78cc70efe443c8a585831902167c06f875f228a191c4f0853f03e23352293c50b1102443400c86210f5e149c2f2914b0b06167c06f91450c8e278429f87d926f21dfc4378a872b4631ca437c1f1151e4fbc63d47d995222a522f2d379221a28bc5b88b6116a245ac4598883222a21bc94685e516d1149e2858019221e2cd2285c881221a006431087af0a4e51742e889e10c8e14fc2858b1d163e2c2458b89a70efe1d6407388d08a1727843ec8a93113a075448581d510c2142c63d490b8b864de46418cd7032e242a3ecc5d10c5e54041d2819f080e47bc01c8413031256b417c87d92bf20daa293c881221a00643d78527143e2c7458f8b090b8e1abc3ac89a7251a235444188ed23c61dc456a8ae70e724a924d3c6f90df6542c58b4527980a22043d78527134e149c44087af26f2063c88692031525149e52681d51102443400c86210f5e29a48a2864713c214fc2938cc90a16330a293c8c513c2101c89383a105de10c48e89077066e055c2938bfc94d3444c46249a7934e29a2549ccc910c231ca548cc8327de332252cd3ef17d9269e4308a94913b33744308c808bbb075460381d11785142e296850a803300645e94413874e101c63242e7881a0e8421840199582006444083dd05c107c637d88d08033006444086210ba21ebc323910d0a3a14fc1f08b1f163a2c2458b862b0eb21abc43784670bba544200cc0190f5e220200ccc07113a104c52c910d00320ddc0f88787152629a435892b7298507c61f089a6803307c444e82e700322a424d3cb1d15ce2c24357936085cf104c44e8a59221a269c16c82e708612a46517924514d1006600c9245031e48a4640401996a22e445b783ff003129665488cdb18fe1ac49b0489d980e07c41d08b4305b2104c218840d019e2db42a6814101be2cd452c859311392db65488cdb23562db25a1c881221a269e04989a70d7a386c3588c0494b348a460248818826300a0f8c1f107b6104c6298c1718ae29648f5875f11aa220c8868c3d22d631520f8c88107b6) (ReplayFast.packedGroup 6 0x18441f0897513ca33ac3f6944b00ea09c417a94290af2224c441889120961844473930112a20b5c98891890eaa055c4f787390c56172c5d08561012a494445b4975952627622d3c5791126448420882d9151e21241f089752786224482591890c56169c51c4975882221241bb8a8f17fe4f0c16c8975032245a43158bd70b4f1fb4a258075016603a48ae93cf0b4e09c4191806f1a2e167c03092510ca21644a9a878b058d25d62088849151e0b644ba8c6912ee01d4a028323064a032c5b54ceba85227b253dc2e70c2229ec6758cfb2852275a67dc3ef13a533ae1738a7b119646f41d08ceb19f62802675cceb19f715e4449912111061704308930112a20e74988859302ae05840dc8739067e18ac838857f0b9620ba675c3df13a529ee4658411151e33141f08bd7147315e444988830c222544a1482d72622055c0b0896512ce317c39c862b17425012173ca3913460b9c5284a39919618445478a3908223314530942914f528e64658a8f0c220f7451c4cc581d2351ca254a8f8742448c5474c718a46592a146c56905190e3e1cb8c7081a70e3c0694aa180322a8264fc127198925c62d48970985f13cc6a641538036054a214c429193d1f7e16a87de945f159c51747f9985e5292306c2930ff11486306852096ef33ac5bb4a3b99f633fa188c3070621158e30f8562947328eca148a389d1f2c5c1634e8b885e3cea545c51d0a6205040678a8a85cf18441738c529d0b0f845dc4e8399e208c40d292869cf3066c8624e71a4d22afa734c56f1e6d22de10a9341116d399e03c85370d66454250fca1f05011e26010878883a705fc0e94c738e721cf463980189caf58844fb4e4f84ba090c78b4e4b83022e862e58ba091a703d446985ad040911462e5845083a7188c0e94937926e06bc8aa9620994f1d746534ad195b22b444078ace9aff33840018cf290b700a46bf457190b615c2544c61515113906a93946d018538e61f38ab696bf18bca63895d092242b2550cb5f07ce2a82501c9f507ce26d24dbca0307ce26da353cadb144a061c3534941a0ae2c6a3d0c5d10c3e05fc4a087a08edf3d043b78f3a9c6f17449774e17a9921e1457e4c71835a221c1c38c709c1f17449644ccf999e2f9a6f9ce111e76096477b4d7987fa3d4254acad91446059454a4d47a4fa4f3a65fd3db1575171697d870486bb30fc2e28c4e86b70d741ad4a898c322fd2504c3e715890fee1fd8a98935326a40398077151126a65048079135132f61f38aba918b1b3c1568df30de11aee0c785c124bd00fe006803f1a8d162e1af8d78851b0a3446281651421123e65e8cbe834306842c54455801a0bf20dec4a1007a1aec22a81bd091d381e2d281cc9c031a0c8434df7855e52b26f9c6510ca6527c11a40d38012034a6f5c27f04f137a605182af2689144634b85109bcf276c6efc3e7135d377602d90489bb700ecaad4dd7aa5a45fa6e3c2250446194c9b84dc38be24a826dac5f325bd36b65f183e71585277625e9460905f20bc4ee89a2971308cc118865100124202397c2310466004ca5340dd89a62e22056c0ad0e5e03726d1d6350ba60eaa6cbc03b2961362e1989546818740dc1b840bf9a462a62000c0bf0002030a6b9c05d006e04d46b9445f88ee117a6c4c10701f535fe0d7816a85170a2c6bf4d8581360a4c0604d838daa35f26bfc02d217535f615593369af7126c83d4d7986c216c26b9d5e5011e125425293dc9ac31a2415b949a9aa300bc08c84cf2626030a5c4c02f1712111a6a6c687255902ee83e80ba9a4f1e3485145118a22345a666cabd157e147c55d4cc5806e55ea1facab9156e0fd45634cbf997e33142978ccc83ef07dc51149dd80f22772691c9af01ce2afa66ec6fb16311b6658a8441161909f636786d901bb037413e4b07960e1cf45824cdb8dca4c325cfc6e50dc62e7a66bce571cd215bc73946638caa198c37846318ba218c25cdcc8f0e7a32423d0d4c70b92187c3d046318336072a0c1c18322b2566a2a0d3af044601140e342cba84a2e6c111421b84360b2c77b44438a8212f4221863099ab0e9416c88f29947100ca594c9b874a067c2e884072c1523ce203843091af326c4078ca290e3475c37d930f11e6164c43888d72531333e37d8bde9993058400c4cc7919e2122431c52310c5330e9ed808e9983429c55740a78b9a539c0534ba987ce2ea265dca3f07b2290a653c37f251d32961f38a44992f43ac8d14c838e721cf42be862a99031cf47a04c7f87c2303a63dc06f01ea241a06cc0d90c46505a639c6230af9319633f86b898af44dc83d4b0f8df62c3a62ac61118a750a45204a6594ca11045334c518c2e186c5fa4c3d8a4a1abc61e4c438a7249aa61ec6fb0e4a229443591152515236602188d8970b2e149584c3787c6581a5d1c419174530c621787b892e316944b845db881e176a3dac3a70f69256e269895a982f0cacab345738c2e15ca582c01916092f862e68be0980f010cb1c4c058b8e40c2601c7ed246d23d63c688f498030e2c9074bff842658f25fec06d1c951dde0b28776919b4d5465d810f11991e3e30f85c9058e0afc051962a8e6f1e3c39b4219833e08622c8c1810b212fb60bb93488d231a441b74be182fa16424c8d0a7004609c44c84bd3878e4ecc1e64bc387da2ca25d8c56127d918fe3c890f88a43)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c42efc2d90a0b019431b850483c317540f08019071a223c08181d500ca18dc5e3922707e610c416c850587de0d3a25bc1df12f6184425b9429096e17540f080190bbe290225bc1e10032175425b819714a20e1c9a544b7871a22544558893224247dc447810303aa16d42ae86110c4e29b40b0818f12d6498c8e387950366399c3cb80df10aa096c1308c750e4212dc282927118f9175631b85c58a4e1ec20f0c1e100ca0d0c8638b2a83c300641d0841300ca22040f0452180ca2caa289c759222a4a343bf89ee86ff4d946ed81c683bf00641f081df06fd13761f68ba683bf0f8428681df13b2006426e838d112607541d3861107de144c636815722ca071c036942918be14dc935451398d22e6499482d929d9137600c838d11260e9c31b859510a60b641f78b99172e31b429b84dd24d514361f08019071a22448258a4323122f5a240c06516510dfe5eb81b1174d0d0e0328b3883c32dcc8ec8a3283bf019459641239076101207cc6110c7a224c4418891221225da032c065207d029e46882c6812b18e429b86b315e901961f088cb06860254a81861106fe048c240850d0032019447589650a76144a032c19b225617cc93c94e70b9a104410281e103be17fca8186350c6e029c07c802306ee2c4403285b10eaa1d9463285210d624dd2290c51d0966264a286c169194e495c29d89ec89030f8404a9503033612044af83a710520d22240c12307c202541a195030c221204a148c0e8903048c1bf83e1012a066c4658411040a037c89581df0be60d0ca8183a710520064240850d1cf2174c3ae83a708620b243088c831cae587c636889b02ae07bc3f192bb038d143633483052be231b2240c095119610441d3812306fe0f8489585f30686540c4f68967171a14ec6418e791126174c44191f72326317a091c37f07c2025446584112a0628045c6853b11361f8c2299503130a260c0cd820501be0e9c2188e790592174c091807719310dfe1f080950336232c20882052a06184407a806f0a1a14843ae84810b8a329c1bf8019107a25f4294962e8b8b540c4af85c489030e9c24045c58336081407a806f2a06115c41e8c25003214a4920873d02ae58848f88c208a4302540cd88cb0822081407a806f07c2540c4c18ca908ae20f42948c2b003232b491f450d812a066c4658411040a03d403783e10686540c634896518c6115c41e8529181e00640b4925687b30f64b114481833620a41a48457833608143da898e88a70fb4615444f8d7a174c8fd43798e163fba1aec885271642ac80986b886974d94847804528290d2610b8659042219ac3a483388687025446583a5174502561f6809482bf16743b090d0812b057c65880950c2215e44499121164e2ed218dc271155d057e0af809513a90bf61f689d4836b15844a9415f85fa06d404a863b07ce0d0c1bc831b02be0f649a793bb031a457462e4343836a025431d876d034e10643b3929f192e0bf40da83e706360f6494b8c90863706d465242fd812a2ea40dac63b1962113c0da85c10af233fc449915d2242063499c9347178d06d604a844f0c7610441d58cb127861db431a86370af2223c449886b110644840da81e301d2457405993cf06364d4410386f90b3e06342d2806f01be501417e845706860d248f1838b180a114c24785510a1a120461d43499826148460a4343989e148462442fd8032061c4b5816126963b541a4935e836b0254227863b082232c40da820301ea17cc102859f0af2224482588930baa462400c880518fd06d61ae844f012a18ec65883ab0b8a14a420893c305fa15e444991211122412c3b6863718fe0d0c2a885d523124f2c0da838b00321ce40ab8f431ea2172c89a834b0be6081c78845d587c230aa1a1cf611e8e0d0c7aa435d8c760254658844f0756104446993c305fa1714294835d0a963d847a38f55068631fa1aec5791126220c63f835d0bc2500a1aec41111a6224c8fb835c889f025431d84110eda18dc3b38735242a1814887944d24d21be422780df07da171429083e118451436290850d08ce30e22e2c3e11849144e1bf960c88af188c36885c527c9113e934806f034e3044380944d01e2180c2ff910f278618d4063844f0a2616c42ea845709fe44f43648769282518eeaff8b0f012a18ec525889f0af2224c89085c119f60f6499c8bb8961f025431d8c551497078c20493bd155e10cc5d083ab1091266629b86af26e918ee04a910f289a49a406f863b113e15e44478b0f13322f4231dd44d01be49a43088a53149629442948b0f0b7e18ea67fc579112644842e0933907b24a5c6344cfb974a445c5d34cb1812a32761f68a3e98ab025465d4ba1a0aa2aba5bcc3e71b212d461f383e118b92a3e21c925108b21bf253dc57f087e418a51cc3ad0675025604a903e85e7033c74741f185e607c23e2d07125b112d63e2806d23c61aa425a8a6893df587c4498883112244242df861112ef1cf48c1497587c232c2473cbff14d112d625a87c4916f0fbc5bc45a78a6650aa173c3e113b104963a38181067d02561738095119610442d382d50a76558444d87e31126448403985c10a76049464e81ef16a1169e1f082e7012a14ecab08893224218445938bd685cf0b9c52883a118a90b9e528861111962e8c62942d791264484593409591960b9c53d85a70822) (ReplayFast.packedGroup 6 0x449c139827105de1cdc0ae8337067206040bc8747045d05768938271224a1fb410f8221206e2472081c4f726da13e2073c5d5004b0f840328b2d07c213741f081b3032a01c42e681d5004a18440c98bd72c3e223c44881030ff60fbc0ae8ceb0a6602d48cf86e3221221942ec909101cd05761d3807102fe17343089165105210a40c6907b260a2fcc1f9873929e20b640ae41d382fe173410c819f0ac218cc3b3896120b2439411a41b3832a47f4038419587c2290c0ca819317ae01c4449888311221b8c29886110fe24c444a88bcd0e72172c07341958c2226220c9c025179d05a6298899728725582073c86502ae29ea012c3ed01ce00945d340e787b2009601280e707c22f5c44c889300e217340bf86230afa4f6c2bd843f0e7214ec9738bcc82bb2e4c23d8b9681cf0f840ae80250c22290c2e0818f24be037c0738169208a2f420b4d40917ad057603280250c2228b42bc889322420572012c8c902d20f8401289d909ba16fcaed88931106223c081807117c217340e98c73074e05fc214929521024c1416c83f329e105a61f088c9004a01944e3806500e224ac5698b590b9a184431c86af0a6e224c44191f725d605fc0b4412383c21ec2012c34311920f8444c88931106232c038816f252e00940ca8c7f024617840c941958eda2264447810324c6037c8e683f30c222e040ca87f10325065689990452bf900960b788c907c2009430881230fe21844a148c5e804b0d0c0b788c907c2232c308802502461fc44fb412383f201c2012c3a1239a0fcc0c788c91132224c89085bf00e200940ca8bcc804b47341a08899111e040c931818f112644848fb88910ff61e6c2df84c707ce009499581b307de009c091402580e2188c30880248687232403283e1145a01c40fc80650c221fc45ac41958b964f6c22691330a96055c0ca41f9a7b6055c4a840258a6e1abc01285bf126d07c61f68a5483c318cc0cf896103bf1d9c5b0419583660cb403691a083270fb4610416987da2cf20aecb2716b503e600a864881c32bd431e40718032269c07080f902ba00640b481d5032a14ec03881df0b6a184431e88951156224c4418bb5175a064c5d281970686497c4338baa83272ed4af386f9112d057607c80e100e205a400c81d5032a14ec2da86110c7a226c3f1889323ee223c88a8bb7175a1dfc25e83d503e22eaa07cc0190b6a18440b481df00e218f407081d5111e21ac081815d08161e345d7852b25fa039c2f3858f01f22ed20aecbaf10e22eda070c48100e310140ea81df03c2232c8d7878d081611e41d38169003216d403286370a760fbc0ca8fa91126220c0c9819724be00841a78071180607e406f963317f101c60b480190b6a065c92f80e101c614ec7d4888f0206075498788910ff601c444988830aba189c25d8c6d0e7a49843ae834302ba10d43b8887f12861efc3558436897700642da819724be037c03281690c22075429d8fa9112647dc0ca8bf117f25894244c4bd0a760b54244419382d2006420281d50a763ea444887fb00e2223c0ca81df03c2232c8d7878d08161e6c23c83a707ce12ec2828bc718da49840ab8435087e174c1d8802112662efc601819325a612b429e8bc0897700640b48bc70e7a14ec7d4889323ee220c8c98bbc880b00642da861100ca077c465863d1126220c0f091af080a14820fccc6d0e7a49843ae8157087e07e43b844058b6a458459c43438eba25120fcc6a9295d065629d85b50c2218f444888650685064e08181f9235a4c3c25d8405032a064c41f4343816a1b8c2ec8342891301dc359809528a612221ead2d5208a1be406f83d50f390d0e2da86110c7a224488480b50dc621a44ca934c83e301dc95741df87c22e9c00c85b50c2218f4449888303be0f842da8bd722c22ee20efc1df03c200641f0834317b207c400c816907c20b242da86110c7a22443fd81d500e22254455889323ee220c29d85b517ae24e439e92610d62464c3b887270eb61d5c37186e10dbe193a0f8c01902d20e9c0cf83e1116e103c0f885db0a26067c3198bd718da1cf40ab850c8a2755e43a4906d247114365eb833f05aa1ac46db844f1fe90d0e2da86110c7a223c2898bd683c300642da816903c20e341a1850d147e184400c85b502d20e341a18891209612dc449888314a21cf49038a4087ab164c92f43439126448444887fb111e040c0ea8161031e498c9ad94c483c3184400c85b500ca18f4448904b144e46241a141df80ca06c61f08b2c82d300640b481df036227920efc16903c227520b4c169134e00620b4c63b03c205a400c838d1126220c2da9161174905a600c816903be19a40d883e907aa4f245288cd5170d19a60ef801902d207842da866919aa16541d285410d92411c35e8bb50d623c0c1508b748d93101c1d28595033e00640ab81c7139e072c97095492b020dcc17d94870ca211843a781ef19ad19a60f08a3f02d200649e4839d0c7707845da4635819603144a795348247396409187d482d30784240801902d201944518741167118166069507178d078631a90c703be078400c860513ad18d60f089e48c0b21bc302838d1122224c825912113ca18d495c89a28c6b46244d246058b6a184425b904b151912de177840707424744893935d16d107864bd81df096e0e9c0f0861128520e9c2ea8bc90816)) (q (ReplayFast.packedGroup 6 0x14341d58ac501ce2ce2286c7610b5616bc2ce842f08161fb43c683a717a609c413991750b7a0354346850481ab148406a850c8b7b2f849f48177038652a22bec6bd0b9615f22d3c0711589163677f83d59be6094c1288e1a85e71ac4a5f416982d20bcc2c68377074e0e84205878d233600642bd86a90912164c1ea90ff14d50f562dc91e5117a437495c83d48b272ba451095a31379163e561941117651636205878d02d216341d2919b085e1d3400c837706861aa4416868309124e6c7a08f0904763c722c6c74d06ee12043548187003212249cd828d1dc9122600c838d1126220c39e858485e705a424483a70b1a102c3c68ae105b21fb4319921121721af4a79882d0d06194433e82f3057e0b1c3128a5d2a6a0cf44a583c3150e519c693458d88161e341d0919b003215ee3588e8b1e2e08ec7818331225112260b484890756053435e8480891305a41d281870902579c16c840b0fda1af4a79882d0d062a1ca82894b0911120600c83438d621d347bb874108d105a620587ed0f1a05a4a818075289609c488783ab15c20bdc1938325064602ce059840b22964f3c074859f034a15fc54789288167512c139840b0fda0b64059914b01d201bc382859f034a194489b9535036506463078073066d05a60c883a1074a579c37c8377168a16fc0b48a111566583c39f9597112505a62df86b12bb6224c44191210b0a1ce41f68a3f02d20d0c8998bac880b1e34205836b105a1a0ca829369030506460c885cd0afa10142bd84808afb102c85c836b105a56748c6867e8af7102c3c6919b0322053435e86b1073510160c883a70af22d121cdc3a71e2e3a2c122823b1c363c0c0418e7d0a0906460c883ab06ee10141cd853d138a0b542aec6b11d1514f63ae855d0af2568c4e4439b873612063588e8b087b0b544eb439b8eba120421e839b13c510f63ae853d073626ba1eac579149d06461d5840b0f1a466c1ea8b2b0eba0ddc2ae8191087915e630794288abb28c4a138a0c87ab15745e283d51569101620584050d790f561d58579031e102c1bb8611118258a419b815701be01b41b583d48af329ac0738a148abb0eac205878d233612040cb843d8eba10f43079300887b1d7416c840b24061ac45f79289087a101453482451e2d14f630893008903293c2408611142114ce30c87988a573b940f78e728a4358ac1b440d58c4646349f1945904e2003406a80a70d0a06ca289d08f26ca556c2bd800d28b24632286c5cd0c46463422c857f02fa409ca2480a688b3143422c80430365143606a80a70d0e06ca282c5cd211e58dc2bf918d02fa28d481344bb80e20494091c637024510ee21d8906824717342b0812285f70becaca44b5a8c251f2244c635058d08be2cf81a324a610da092c02511961e34205812500e2184431b84892b420d9446e8183008a00e41178219090108beaf3947d19ca519455595e72a0a08ba1b2c78d08160dac1b2919b19ca074c25a43658c661d9caf38a7f0a0a4becabf81d30e0a2ab4672836528fe554c25d45058ac2281c25a8ce506ca2d84a3f85cb097710e43c944b5a11e0aa49f1858089130094465840b109110e635886b3187d0d0e5da91f3175508be1178a3f00e627520e9c2a9211107365e388611819065623c817f0b9a15f45f9833f067617c421c821f032a267421b412581ce01c409288cb03a61412092c0e7004a232c0e681252c3e224c44185bf05b245841a1412588161e3403881d305b22f1c0cb919b05920e9c3c6847900ca184401089e5171a14ec449889b0b1a47dc3f180df2c4a04940368c030b4e2fc45fc85bd0911073607380250c6e0e9cad041258f1a05fc9a184790b9a4b4c0e695290b5e10dc9798b91043e049417b86fc8687587c44a88ab1126220c03881d306850dae35e882d0ca20daa1a1c6b10b7e102c4eb82d50a761c945ce86f90dc64bcc5df875518e61dc2073c0e70686184424043438b820d0c1bb819301ce0754012861110b24f5419b83f31126220c89084bb00e62794217878d233612d44eb44bb8c220cdc2e0860500e64e04a0c434381ce1844240819301ce08660ea83430b82009430886370f624f543c6919b1126220c10c83371e2201cc12689e523ca275a1a1c3f310b108be71087971c39064e07381d5004a064c11780e7068618441bb806d066e12066298a50889b3dac78a82471e7110f63c68ae10b9601fc0428405086e10f403792ab24e110de3f692208687039c282802501ce08bc1bb87ed00e2184416c834303021e34570843723361af4442832f06620c8c10f83c7231a0abc496905f226a546c2cd859f0b66264403580df24be491c5284437a8de15842e595af05b218dc3d88773080a2214214c32f06620c8c8c6905e880b172c41686510cfe0dac192918c86870094073822f0c6e1aec1a180df0d7a0f5616c87b102761e348cd80cf110a0c8ca1e83c6868701c41bb80250c6e1aec423815706850dae41690d908a10d0e06f946f0ac2172cad782d90fda1ec40a1813b0f1a151406580c515c201bc01195250b5e4bcc5438343066222121a1d135231a0c8c44243378b82063c3e893d483270fcc2058192845f039c2ef80250c6e568210cc39d19cd07e60358b7083670af416382730ddd06561948c570afd064e42c81819716294a0bcc74522750576177836b17d6) (ReplayFast.packedGroup 6 0x3ee4d1816107aa3b4a07cccf1046208b456380f9119a136488680fb141a418454e94bf154903ee0b48ab481f3267c4d982f3137d021e01880b3002a00fc04385c906a2531c06a832708b209c41e3408781660054018803f0f5e0e9c1bb8019010e0c8c96783c7055e03e407d88cd02020d3435e8b77016a2fec2ea81ef26fd03ee4d181611dae38241228ed481f32b144d788cd02020d3435e857a810f38d444295930d7a029c163804301620d3404380f901f606cc59c87590b721de445e90dd144e05840c541b3946630346008b5481f71fbc0c040f9934605843f789cd10ee272a043ce35158a2b1c4d785b905aa49d455f403fa21a188435e888506620c8c10f822106a2195c1e3846105620abc27f4031816600541d389fd169a44342e7803101aa03ea018c015074e02cc3d789fd084200645a685cf2b920ddc01883230cae46341e390430c8e0ac4adc8d6e80632d3488693b90b9e521418383b104fe0b1c15e81b316d61b7447195570cde2b145638031067a0f141e1803f0c860c6c1f88835101a08746c08d390ade363201fc6470c12060a00ac42f010e02cc1d5801503b608bc01f8b2501f2409446682fd135d08be1d581c3007d076e04385d1036a03ee30f8520810f079c064403f802a02cc1d585d10c5e021ca9795af007e06d430f86f7298e0da46038884807f0eac05985d1010e07240ce80f9002a1ebc01f88cd066d00fe1d585d1039206640ce862f2a5e56bc21d87ed007e1af444282af0082330207cc2c101f500fe1d585d10c5e54bcad791bb007e01046d1403f8e9a2214ac990b9014e00fc5598bb7165221845d24087802a02cc04386f712ba1274a6340878756070400a80b30f5e1744317874d010e309c52c822f01f209cc01d822903b6194432a805f0ed60c045c185f70bfe0f2a139c2c716ca5124180408787560704a42801501661ebc21d87ed0c5e11bc04390a701924ee4011951d0ace54b41e2831b2b9217bc821870704e6113cac6826e87371b8c58a43378e9a0cda139d51d04e6006400a82c716d650341a18ac4863718bca878d628193006c18d40158166443435e8621075617448bc87af0c5e00540df81c3019222141198231046e1a8c82d8b2481930eac1a595c10ca219543b58a2e802b02cc1d585d10c42191c0648015036a2e54a634015819202cc1d585d122f204043a68015119a0cde4f5852b135d00563a680b3075617443108647221a18bc11780150bca547200ac0150cae2d9484782b109fd00561e283c32982181c26f82c70076023c11480150caa0c02064c0b3075617443d7843b0fda034406483372232072219bc0b3075617443108647221a032446c94c70e9a13b427080d10c5e023c00a822f066e0f1c15f8a3506010cde1578b65078a0f0ca03422f8e9a1af421c84691eed06468e190df032106a611982310cba0054180419395d642fc4df41918eb223b20c1c7590efe1cf4463882a82d3065c201914322a5057e2018ab4816702cc3d84105937e2a940c88a2281cf0fb44f440d5865e0cc4191918d226902ce205878d003e1fb406a950300ea512c88793bd07560c9c192832305ee02cc28640d581aa0e84af3842f074a05a407384050ece1e34205863302be30240828e4928fa019c02e8355027623742eb83c7055e0f549d084391e0504161bb8ac5020a064c44295d7055e010406795d527c6060c82f4193958a184400f87ed00da0d5c0c981a9045e2dac2f7908f0076376c048857f278e16cc28e863d112647dc528833720562d8c8308b7e835301b464f8135089a06a419b8a8a835314dc5b141938b96494c0c94105803e06a42148623019e0e6c442813b211e0414a5e88dd1cfa16021cdc357073510a62a8848f08990e6e31180cf045d0d5e01c8182845f2dac8478ddb0b0106a603787ed0b96064c442908f279a13141ba8c17113a44b20c9c08500fe40dc01182f906e9057e0b480d507420e94af3842f0816039c20295e70ece18cc0af947d00ce01741aa88dd0bae26a470d8e091c260c3c21c415fabce1d9c3c6801f0c6617542e5815f0326554c0d48357045e46349fe85208327172c2b085550bb2423c257905922bd057e2e587670c66188c9ed8bb111ea144a073c5a701cd035606a81691812057c1d58b3903262b120afc40b02d21e348cd8c090a1a15f42b080d5085e007c3f686330b9a0e9c0a681b5110a070c04181c102be10a464985ef08861ea42d8850f0b1211441cd83ed087111462988b1288874bcc2d59454885315843118ffb0885057e442807d010601bc8bf90a72a5a1ccc9f48551091e1622073cb2107da316206ac50d0afa10bc205878d003e05a48cd80e701aa0eac2ea90e9085243a42e588850a424ee48c681b3064e0c9422840d58afa10bc205878d003e17341d3815f01a914360b485058b4e302200fc01f0b7906d62e6850482bf17343c686330c4606d4286815f03ca070c289c34b1109039e0b4840b0f1a466c60485a70afa10bc03780e70f5216f428983ab0baa43a42aa84290bb3172c290845927c612ac2368d168bab024c4d48a691c3617061238e0c8a2715f4217840b0c6617341d3850d01ab0354282c5130a0916f6009800b003610da286cbe10a1a2214aad85048a1b2f842e6856103862e0c66140e7820201bc0b4840b0f1a466c60485a725e6))) (q (q (ReplayFast.packedGroup 6 0x2b743588af115e61d74a9f42ff88aa0bfa101c01504060c6e012948a84e72f141fe8b3684071ec418d8273014e005410182d91242247c1e142038c1e029c16c827306360e8400a83690406244c48883c286d30b6449289230785080e1bb80a70eba080cb268abe8407104407a8203040a180c2d685170d620fda18dc27306d22b0c1d083a714220c6c55a43c388224834005821f01962bfa1b4c015156d0d764709102814f10bc0534343843e002c2e4861f0b221482053c343002a029c1d083c2814f0da41a180a7002a0d721ead39717b10d761e183a707c227641ae8c6914c231ac21e93850d6201cc7458e11003256e437b435d86ba27621e1c3e109b90da63d780a686bb2f5cad18a42868710bc13980a7002a0d0a1a6c40107fe2a721a1c7af08560e8407d8ac706862b141bb953b0d6200647f386f7131a126c35e4273802a09ca1a1c1811569029e21780a681c31ac407042f385ae40b2160c75d0d621392053c015014e0d0c17983a105810d0e00a80a715860bce1d082f2866f0f844ff431b83ba2a62179c02504e711d455b4181956e0ffc56340a7802a029c13982f3085606041d583271e6a3cc41d981be85e7029c1d392fb21b20d0c139c7b1002a009407d80a704e60bcc2088bff07560c9c79a8f0d106e3cc2179c37705e509ce1d392fb21b2009407d8adf158906fe53c89ff18ce568c65740a78f6210ac053410595f20f6c56b40a7802a04140df83ab063609cc19b80a7068730240c0855c814f158431986bd2b26392c2e580a723f60cbc54885af21e2417a19bc065032603ec7a087971e7a564c56f431b86ee0bcc0c08f410f2e3cf4ac98f3b0d623022179c025142226bc9d6853b0c1e53620dfc015074e06fcb1642c187da0f8461441bf804a2acc56280fb0e7e3d02082c015037e0eac082827322661af44fe82c10302239a160c10504e6019416086b10327183c0c942c180ca44cc35e82c084e70064139818119023022139c01906ee019430582730327064c511427380321cf413980fb0d623fd2139c6a9091104161d5837704e644cc35e89fd020a06047088f3b0d6226a2082c6bd004a041435882c181f63cea139c019058230242c9873d04e50b062d386b1091106fe00a8633074e1db48cd81bf05810b9630185f309f20aec27b42c180320ddc28282c100e20b94354834285cb46042c7875d18310b0655982c107b62be2160c377058212020dfc5610b9a188c89b81770696070c0df835c85831aa435e913309110a3614688a282cf42e40b34273949e465459b422f9be60f54705825f1e05076e197905e83030b544f1411d9daa091c77040fb85aa26ba06ac64104dd02ce52f83ed144900fe2dc88fe802b10bc00a95030166443c20483ab229606942cf93bd0fda3a0c2c187af007e201c63d9535228a483410f82c72b2622140978085007216245b58ccc807f03ec00a95030166443c20483ab229606940c6859f0b06037c74181e306ee00fc0c080d50032076456289e517f202d403982d5023a38ec8b440d58c3e03520ecc01915124e944a68182830302cc3d78c0d01660054a8184090b06443c741914b0b3e06941d5803f01f616b40c687af06ee07642f7861f0c864f8c00c89290e7a060428a955123ba1904586908d2215076607d80b3002a540c2048583221e3a0c8a5859f034a0eac01f818d0f5e078c1bb80d503b200620c0cb1526b231e207dc0152a0602cc88784090756452c0d2859f277a1fb43d7837701f606040db8c7b2a6a451490680191512087c16386dd030629420c0c0152a06294407d8015081202cc8a581a50b5a160c1bb81810bde187c32193e3003224a439e85b92a9e14520c0c0b3002a540c2048583221e3a0c8a5859f034a0eac01f80fb03c60ddc06a80191512060c3718a4881ab18bc06a86cb0f1d00fe8bc910d12524b141e38325007d03ee05980150f5e540c529401581f602cc00a87af036e00641bb8181074206cc00c83ed03b64e945da41dba1fe316a0d9cac7158a18543ac8777156506060598015036e006407d87af06ee06040d981db274a2ce20edc18f0ffe45b42018bc68367062c5aa935916e5062e0c7916d181906065638a99036e0064562877f0e7a444455a40fb816600543d780fb03020e841d28c9c830302cc00a81b70302289c1d3814d0e9a2e1483086bd1eed060605980150f5e03ec0db801903160e9c0c0418b816606dc1d5874d029a1af41f6843922522ed20b4cc411896203c62d40fb81f60e9450840fb836e00641bb8a11074e0534a2e8ad10e862b1430a85b9010e22d48258570802b005407d8169031606cc1d08bc2836702cc03987af07420ddc1f68bb7176a1d64ae2418b82d2062c00a419187da270a0c5c3a105f905a607d801501661ebc1d089af1532063c5638ab303222b1207dc01507420e9464e8a1081f30fb4514408795da20aa033c4e709d100c60108990802b10ac2178015074e02cc0188325065e46341e38271010e03e44428233046208dc3518ea500ce416a07cc6bd221a40943d14087865e0e9c05989fd007244342e7808b0a423a92018c03101661ebc00a83a706ee021c1198d75294a08c411b86a300ce416c00c80f906460f1c158826e81f308cc1188067046e1a8c82d88f90012194467894a5067a0b9407c80fb119a136488684610b19) (ReplayFast.packedGroup 6 0x51f45f481e0820b01bc55b802517a9005e08285d10c5e06040cd87af2ba2233c00a86311c1e00e40cd922521de120c87685f3002e03fca87808e830301bc0c081b1020a174400a818103662a944928923039d06ce08285d1002a18bc03781cd03361ebcae881b31222073e4678e788367066c2e8862f0f5e5744467838921de245c49395cd07fe06ca0e6c181153106d61c48ac30c1e0b020c0c06f020a06040da81cd07c231a20e6c1d503e61ebc9ca92271012236c8a98974836b2b140c0c105002a01bc0c081f30f5e107c0da86b1039a05f47b19397166507360f9801907c231ac9cb81f4836b1ebc1c481f3083e35e40f9841f07aa3d420c0c015020a01bc55a81f307121ebc20f815f030200640be81b38d62400a082c06f020a065e562802518110416037831b032e2ad2037c01500de15842e68105033e47f45f6919125de07843d8862f0c3e05f41a58a5719c905de55986b1254504160bb806f0b9a158400a87b10c5e05f4ad78195085a041467241958c3e17340ca855706fe15620cac5cd02fe1e841a193db116105f630f86f70b9a42e435e95b9093619fc5be874b225905de037801508161e340ec919b0fda10c40828ce506d653cc35e817702fa2db2082c1d3032a06d2070c57913c501be00a806f082603843d88e371936540417c917281c3104caf3896101a351fca3e8b25038d01bea8180d11672034403780192a06038454c8617020a2cec0d9910d03e106ce35e90610eb2185c39e91b30ae904160828a9881c300643d7861501c204160388b3681c326ac54e8aa30d6214ecb2740d181a204140e68ac481a303440378019002a06cc16480e10f62057c00a81cf03ea07541e18403177e1f7c43880b50a6a2ef45e085431cd5073e39e81d50b722fec0e789f307da1b8c05a8ba50ffa39bc0ab82b727e1073e1c4850713cd057e563815f03e906ce00c843107e6102c0d981cf03eb16e408041cf83aa16e439e8bc9240e4be491341b38b722b1c080c6b102c90346a81801501a204143d8862f221a174435e917902022794aa28eb91d6a349412595af1d5d04163d7850481a301bc00c9503002a034416480e1003204143d8910d0d7a06cc3588e6d03de21dc5e441b3871256d2082c7b1221a174421686bd0d6245e40808d231d96057c56340e1803201bc00a840b0f5e03840388bc50eba0e2473281ef26cd038608280e1032f15e456140e18c2a16e45748c6d02ae4b84979853b0df20382082c61503650346a8184312b420fcc205910d0ba245e408086bd01a20414474815707560634a2d41058d62348c07d8ec681a316e456381f5032e2f22037c0192a06005403780d1039e07641018b392a06041430b81f196562cc41c481f081a301bca81801501a22ce400c9503020a185c038828716761d6459b910d0ba2418445881570e7a15d2143d5030f5e2cda082d503153103263c690a7079901be08280c900de10b43f640c9820a00540e780c9158a0764606842d03aa007c3be8ca3178d032600a8105056a136411881cf016200641438015085a079c1a680c88787100c4eb434d869a055c8338ce4850f16e40ec842d003e1df4563815f24e6235444186b123ca2ad20ecc40b0f1a007a0e7d0252772071a037c105056a0aac15c801501a201bc88688fd0ba210b435e88b1078e053c7e9819d039e5214672406f8f62041415a82ab2a060054205878d23360f340f2806f050e42d4adb9044836726cca1489bc80df01bc7e990b5050d041600a843108160fcc00c9503020a136411881d904062ce42dc953b036605921b4c24b1e19080e5b38b7316aa273435882d50dc614d42dc875d2bd107660ec8015020a136411895032b6e0064101836907862794b128eaf1d66090c75a4369802a136411895032b6e0da41e1c3c3038e409426186bd0abd0f0e52c84c327710da600a843107e60da40ab88e886d3005421884d92a0656dc1f9945b031a0da41d5c1d50eb21dfc1e443699a4603ecb298ec484070054218840b181a00540ec8431081602c400c820302ae2b1c1a6c1d50c2e21e4acc42038b720054218840b07e6516c0c68ac703eb4c1440196311791076600a95a08367092c12e8f0c82cb1d6439e89b9249d041600a84310816568488685d122f2188432384ed0e0e2282053c6b124b900fe08283db15f61f4c56e4015802a0f8401f40878a9e21cc976403f958a00fc1d083a7002a029c101837702ca1ebc57681b70032185439e8785010e23bc45a843f22121e6436e81b30d622d0c1cd953b26c60d344038962836705940db910d03b20e6a0b2ca15036e006439e85b926ae1ebc512403f802a029c101803f07b205941ed8ad882cb0eac3d781b700320ddc0b287af036e06cc00c41658b72284c3a08a250f0e1ac4ae193df141a1bec738403f802a029c10181b700320534a2e83d907b62b4200ac0a7040606dc00c801502ca2adc01f801517ad00fe1d083a705b200541bb87af06d21af41e1861714fa00fc0c186dd03e90da630b910d06d20f0e99e938518d50da653e8a7503e31b8c0c14165814e080c0db8019002a0ddc0b283690f5e114c0db81f100320fb49d28c2c86d306dc00a814d0d7a1d3422986b1225105960538203036e006400a837715962bec1b48a170f5e05949bf8afc86d3005457d80a7036e00641d2814d28ba)) (q (ReplayFast.packedGroup 6 0x101c08685b902020414529410d80220b6400a80f9086203ec20380a7036e00641f980b5029a5174a80815707c223a446b410587c232cc5ae40fb81f6004407c81b705b2005421883f3014e02d400c81f500320414519933d16a9041600c8cb314a503ee00880f9036e006416c8015086200fc05a80a7083e004400a85d116de06dc1a489050f6a517416c8479214e008ca9a8271057a0b0c11095572b0e414c19480fa814f2b1405a801105b2005407c843107e604340928105002206dc00c873d014e00641ce953b158d029e2dc8a17144a029c5064105802206dc00c945d2a02055c474839b02090496086801105b2005421880b5083d043600882d9002a03e421881b7003202d4203815f153103e63d880b5821a03e43d7948b016904363d7815c81f31ebc05a801500220b64ad08024816b2b1456180b501f200fc508961f112a22ac4498883081e183c00a839d26221fc435893730e7a055c00c8cbf26221ce435886e90be22e0437c8997157903e63079429156902d601f8ac51586183c00882d910a6053455a875d0712266455d40b395ba11ec578403f80220b6400a803f0f5e10c407c80b318b62d1c56c81d507c230ac20381d1016902ce01f87af002206dc00c82d9002a10c41f980f9021a0f8409280b3080e32ec9c28c2c8167004401f81b70f5e006416c801508620fcc07c81250e7a043430b85b90e9a02cc0b294ef0e323d02092c5b900220534a2e810102d104362dc810115b503e600882d9002a00fc21887af01f20fb400881b700320054591877f0e8604340c38a23152a0f6c1be8afb080e2baa086c011036e006430a814d28ba2c2c58986e310960f0207cc3ed002206dc00c85b905b2005421883f30e9a043407c9219062e23a2086c011036e00643a080150e9a053435886bd021900fe092803e82df0f6c39f8a17072a0d72092c12517662acc00a84bb1651049609283ed158a587c44988830e7e57ca01fc15d007e58b4008802515b22a6c5648acb0c1e1d740ee8a13029a2b3c1c48998807f0574b168025007d0576008801505b25682092c3ed1585037633980dc823f43644a4833e821b0e4c80841059c2e2c8a059c01918b602cc5a48a6f0315040e32b8103078d03ee39e852a81f31a9c59140e7867e053c19c40e184e62f5205ac3ed1835024e1bd8bb480df100455b4017937a26fc2df806e8023005c0088015012602d4887840d034e0814173816f00e605f41ce88c8816b024c05a801101c2039c436816f03621f6446440e7802202d407089e7134627044ec91ab13c9038600b8093016a004407080e701f20fb464e8b290fb22ed207cc3ed176d039e0498011002e0bf4070c015080e0bec0ae92a523a2461c47c86b6812702d400b8011002a0384049840d034e17ac88f90ed040a17fc30180e70b3a191c28e8ac50eaa26bc06f8a1100e60e742e38ac701f61ac443e8779108622ec37187e11156047c0588abd020a4bfc55f40e78c5e0dcc724806321262d8407f84710c8a1452049c9af14222b14039839d1c2a024c5a695c9221a3ad49dc8e65021a2a647aa85431a4503863d880b58022005c3d787670c660384073802501f20cdc0128015181201cc1ce8e1502fa02d207cc0251279039e00a8017081e1ebc0708011174623cc29380f901ce01cc092839d07222d1c25d8c58824b1e3400a8e1506ae3b6c1b28cc881cf005407384bb032103e600b852700221ebc52d8011002e00545d18527097603e2070c017002a2e8c3b38633002228444d78ac500e60e7470a8b4d2b9202d675a95b50126357c25495b920b23d5490b810d1cc901be4de89bf1362583cab691de802f005c07080b51d09005e070806f002a005c00880b5024a275c03981770b0605f41ce8bc682fb3854abd8c9f007239940f78eda82ef2f2459587d9178d02d600a8011002e01bc0708125070e05dc0398e1501262d3488693b91cca02d4ad18bf882ef0054008801700de0384092838713ce27942e386b122c23004082877f1166006488a86f72526150c4ef4125948218745298a5107121ac40828477221a292409286e303060062092c61f10c6563a082c093105e1af472240e180222ad450889af2b462b12037c7af002f01bc0088017004a0f840df406f8f6201bc00a80112b420384a25914b00ca0ab40c6810514d627c4642839d18164c52082c9e3149e568c60440e1802201bc0708105178a187400a8125171a2d4c16b8a2a820b00544e2812513e10386008801500de03840828a511672086460441058eba0e240828a4f2b7a2cda082c015024a14f2070c0e113c901be0088017802e26bc0da8ab4802f064c590401180de00444648ac48023005c082801500de00440bb801902fa0f84008840f07e654040ab88e917b105f6008840f2a020fcc0ab88e9158d05de00b8015020a38dc2e8862f033e15840be8a57085a0652008c01107c21ebca80815717b20c445d391fd10ee0062008c01102ee2ada008d4790bd600420bbca992a02055c0c0840111d200640be817f02ed06063d78ac6820b04140378196820b005c00a810517461ec2082c01700de041418d83f3081e0604561840f1532183c87e8ac683032bf48808af8820b06041f0810483031ec400b80150ece060495f85b30b9a006456189af15764fdc03b8c43112506064b090b50ba6) (q (ReplayFast.packedGroup 6 0x2cc3d786bd0202230ca4d86411ee6036c3868f7482030224008806501c30fbc0a340b38022019402a813301f2008402a801129361944a43868d20e24ebc5f981330ca601bc216808304224834044807d059202cca5a90a70f6218943c68981296e54aa06dc2a71d4d02ce00880650166396a011cced004a008a059c7b102de02cc064c021019102ce00c801100ca038434f802507be040439e80b280df04cc4dd40558022036c35e808900aa0354a99854b02890156008805500de0e9c06d914f00ca459c051907904f1036e02a806f074e00446e3806f074e0044032816d01b608bc044815303160a541518ff083173eb414e8f9a82db015403783a700220194a19816d110a23ec09d416d8112054e21c83e9028f1ac43598b0a81b7008402a806f074e06c41d2801121aa028c06d807d010645fc853856703c20f140a38d8702a5051e1d2801113f6480206dc011110a23ec0a184ed12de08e202ac06f0022019402a83a501b50156008806500de0e9c0c8939903660354a1a8a3b048e015206ad0ab2a661af423684f309da534202ac06f074e00440c880651476127c0d99399074a06b4a1a8885048202240e1818b2a263e341f48c2f1dce34a475e8f97061e00cc3428055013a10d47c994590e62051c3a7856902d901be008806500de15043da90810d1202dc03780110a821ed484086830d12194c218827708160352037c431002201940f981b322ce028c13c86530cb61ae42ab8233080e01ba0f9c01113f61bd4a2e81f30aae567c11941f393f642aa06dd48501b507c600881e587de01920f0c0210386375a091c3ef024501be008806f00c907762d6859f2425076615182a71cf5075e0088a4700c9074e6d591491a7907461538e6a839f3f3414d8e92839b3cbc7b641b1836206fe1f3890c836306c449f41b5842a084426d939900c906ce15f828100c906c6008806507d624ba0cbc215042e0f1c49d4195804208549a0419397522aca0c8d40f044601040c340db846234145c4806301b60a042768142831702249d784390d7a50d205ac0b51001061e4c38181858601920becc8f191211046454177858a2d04032416f92c21ec2032caa700ca2a9c0b782e107ce0d3c5bd416f954e0f9c5bd801507f1019603283f8829b0b240a6815c82d31d9c319819f0b9a15843484165821a0594718406980d2162a0b2c7110e1a3eb47e2823f1c99057e0af8feb1fe21c347f9415f82be1c5c3888ff682bf0de47f6415da9ca1c5438d9020829b1c4c38e901e821b2ff470c40f981f20a8c1508e6e81f339741538f0481a339dc74682571d2502de8e782830549025604a829505463cf204acef7053a3c1200bce63052a397200ac015016e0054038810d1196005400891bd00e200640a6828d1196103c04a8015003201c43078011074a1654879896101f210c407d82c902021af4358873d01a205747ed83df0522005a0aec8f9065a28f2068c76d01a22e0207cc8cb12c20e9400a8011237a0344af34095802a01c40088095154d02de03880f8812b005400c85b500e2183c04a838d1122412c25b815d02be1cf41c6889511562244884904b0c1e228c8ce803307be2454372853b059e1e645ce80b724f61e043c186ab0d5a193a0afc3df136905761ef8afa829b1cf43a18ad8812b005403880948047008c56341259e66097c70a412387d6053200ac0110c6e00540ae80150c6e049207dd41d0dae2e02037c8ad0501005ea7f8af0802b004407d8aa701f6048c00a80fb1196579c37c860f0022005c2e5806e802f101c00b812311961fb4af3842f0022057a00bc0fb0246005c00ac015029b0f7c565401781f6183c00880170b96232caf386f900df0fac0374017880e51e400b812300220b2c0a688cb2bce059452395ef20de20e41b58ce482cb579c008840728f2057e0a682cb143d053637a862324a6198c4fd90c121924f9c9f2866d0f22079436783d0802f004431b8017029a05762e28025154d053600b81230c1e00440a68ab1135a0bcc507414d802e0044091860f029a0fb45c782f3146d05364e989a1252e274200bc637002e04962e28025021b0f7c55b40d980220b7a00bc8cb07de103c3b68b810c660044086842f002e088c112940f001601043298279130d005e37c860f0c6e03642e5806f0436005a06cc0d92732459c36a86f50de2188c864410d881e00441b64105ab52508a080c60f16161b94a9840fb87de00441f68b7481f30044553409587d62aca037caa9159e0b3404a402380de523c54f401587b605bc57d4011802200546638022816b412c3fd94c5099615ca053c52318e21bec452871e807f14bc35991068047029c07c88c9016a00440118019036e1ec2011c02301f2029c05a801105b2005421888f307e62ce401f80fb207a2f1a07dc1d503a229b2043c6bf0bde021a01fcb73152e40f4643402381f2029c05a803f002200540a687b1036e517400c802301f6540471b815700da0f8464c8b1f194103ee0eb8b3512ea0f840e88c688047004400a87b10ba22dbc0db8349120a517416c843107e61ed40a6840708f2429c011953504e20af416182212b0e414c37783290d9a516c0e380af031a01b406f92db01f62ce40ea81fd1012236c9688bc681f7334c665848519b103e605380b500220b6400a80f9036e10c400c83f301f6) (ReplayFast.packedGroup 6 0x34ba1cacd5507270a0c1488db2871b0f9c1c64391a11e0c4415584fa871f25fc443838e86db36843cb8da4841f17f42fd820f06d90e3e1c78a84832b01640ca410b82160e4472981191d650e460898b4e8223044479c8eb7021e38621c6c399072e288a1c4c3e707f62b1a0fbc1f714190dfe79c8f3d099a3cda1bec3af05de0eb200bc37d0536005a1bec01705423bda1bdce0d1c2208ec70542e9902e1fdc17482eb000a19341364379813e018c5b8437381c20f3a1b7cce119c6181a1b6cdf11bde181a1b5c59d29310d962cb8e06814f1a5c05342fd882e0bf21aec2bd09f906f634081bc86af39ac1508f00869f11dc048434d849e390a0d4c35503510ce64cd833904b23e521a5c4eb22990d263b383748687159c5b8433984be266a085cf391cd6042c75b41938022064a196c3ef06590cde344831a82bf13ec27c8689097e079a0aec0870f6105360af814d0e320572196c3e507be2bba13fc32f064648f20e3c27f038d09ee13f827a863709fc854405584fe0152188c27f28410b9613f963a80cb0b94032430984fe1f12033c06700c9007e00f80648043008403240118022019217ec27f19890bee13f89fa85f309fc6e342f384fe41fa173c27f17110b8613f872e85bf09fc5cf4031806201920b7c16f00c906ee13f81ba85bb09fc30942d9949a0192069c27f01a50b5e13f9130859f09fca56428584fe0a12165c27f11f50b1e13f879e858b09fc86b42c384fe526a160c27f229d0afe13f86d6857b09fc99042bb84fe499a15cc27f111504060808064856f09fca9942b584fe5272159c27f29550ac613f94b4855f09fc83742ad84fe4eba155c27f281d09d613f8274845709fc115422784fe089a154c27f21850a9613f908a851b1bac032428785760192140c2b700c9087e10f806484f30abc0324277856a0192139c2b900c909c6159806484730ac4032422585520192111c2ad00c908861558064843709fc840421984fe0b72102c27f05bd080e163806483fb1bb403241f5844201920f9c2bd00c9079e13f86f0818b031403240cb819601920f2c27100c9033e067806483c349945b841d98c562c743578b08838f04cc84241b79cc60a747374191880e0e84893935d23a1029e36a80a68043008421b418b80423902061c0210185060e010863e82df008458b40c78042031a0b6c02121dd054e0109250828f008487a4101804254d207dc021206d038601090a681ab00848ba40d18042414a053c0210cd9021e00881e50022021c05380d10a8e1af466d86f515762b148358abc81a3021c06a80d105920382053c08701aa034416481b70022029c070cabb158a30f455f40a7aa161904854844a810f035406881b70032008c008854f0d7e4434217860919b61bd4043870701c2288c50d8a1d0efe1ac405340e181c2403480f839d19b90386070839d0305035606881b70046004451280d50a9e44342178b1507361bd45918087073a2c6c291900c81ab06dc00c8023144a16ec06882c90022019458680790d66035458a86d90a5e1b9c42f848a81ab034458686b30046289403c91450a9a166c59186bd085e0e748058e450a4a04b44a040d183e22b1c0f881b701a20ddc00c801100ca03542a786bf221a021c3048cdb0dea0b347f6818301c32c4c2918b1881ab07c40a386bd1e760044166806481a307c421881b700322b1c1f9801100ca1b9456280b38c2a1a4a049c3091556124c55640558cb222fa011c0b300aa004404987b5074e2df40e3817500461af4ae687f90ba6461485a85ad01c24cec06890790022019406a8255049239d415391311f11035683c801100ca035415082a7226238ba06acdfd047a37fa068c01100ca076406a80d11c0503860108137018e548a06ac01100ca07640688e7b047e3a1a068d0790022019415091311f4d008e04983a701660044032802301a2035407082591df50386714828905420a8c71e8e0326da391a06ac0d1004602cc13082571c15034601180b301260e9c008806520e2536c070402381260e9c3da80b300aa0044032802328764204329868901a20354124900f054e0a447508d7d1fa1035672682a7052238146be8e3e81a33f1415382911d1235f47da402380aa10b40598093074e071c8dc801100ca034401182330e5e194432d86f101a9008e0598093074e004402a91b9038e10b40688e2b0426115c5be819f1c6e104c1b7832d002a10b400c8011004603ec794801100ca0a24604873d1f61035606a8fad05123f5a06ac2a305223e3a068c32923b62e22049c0d501a202cc02a801100ca040421781530166071c008859529b625542a586d3155650b437a93f50d62024c7234101802201948388c33237653740a940d581aa1af42ca85dd20f242e402a8011229e02cc032842f085a071c8c290270b4a16a40808b4121864c8413b8279027a49c40f3918d0a96349c3d84101802244c206ad07900aa00448a780d51afa075a068c0b300aa0344059805500220194217854102020a24151816d04aa391c9b68fd082db39349b68e3e8203015421780110a823c0a068c01100ca10bc2a088c301a20a3c1508f8f1c5a3e9446282491f0d02ce02a842f00aa02cc08080890d7904066b08ce5002227eca4340d19d023a84144823d01a2231474440db80221bd2059c055011204e4099801100ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1040af8d07009e0c8c12d8dd4809f35542b38dc50292013c69a8379048a3692027c20d013a24c402790b082bf05640398de5000a03646aa8db705060a1c6fc86731a9e00cc23b82110cbe34d44988819109e111c2668ded094e1c646fa4159800a024c2d08597120209dc25881332ac501ce00280d900e60564422839482b30a1c3cb8db281cf08442b385a10b2e12b425582b501a501ce00280d91aaa0a0c03940d9812650f2039c005050e01ca069c07f020101ce3cb8d6c800b02ac0498477042215942b385a10b4616942cb80d90962034c0738d7f03a600146848d191a1e057c48487232882213468f8d55102e1b1c1228159018e09a46868d1120520ec418283631a2900160e983070ac2000c0138d3d1b5624240f7885110822c140f887e90fba2bdc4b6817307a600140398eea83a734840018db681cf024c2b080d317ea165c2d080d909621a0c0738de51a42134c0eb8df881cf165c2d080d90962024c0e980e70d06075a0e9c15f056e0a020afc7971a39034e2cb85a101b212c434180ab012611dc0af80d3012602ac2cb85a101b212c434181d503a6075c073c0f9044a039a0afc1d503a634840eb80f902be01ea0ebc6f305020a3c6aa41d58592075206cc0ab08ee03646b081d70402074c0eac1d500063482100c561160a192c2b085ff160a3584344803b0bfa07c400184271a260c8c10d8239079d07c61d88561160a0c1c6878db71a7a36ac484802b109a21443fb87e9062605cc6d3832305de36a41c18ae683bb000c689825d0486346ca488d0c83af02ac06c8d61019a07542b0862a83ab074c00180d282ff34740f78d4a81b302ac04980f9002215840bf8bf5039e3474001829701b236ca0e7c19109a606ee3cb8de483231e5c690417f815601ec23b80f90f2e057e6f28d21005e256c26980030c1a074c1128d5481f30fbc0af807b01f20a9c690415f8ac20f9458240f980f60a9c069cd090ade3462055c15f1bb6057c01d958d015503366a781ef1a4102ae487815f2c36033405580d301f21c646b6415f82be00442cb85a109621a0c2b285610e9e243ca9783af0ac20574b0183fb1869057e2cb85a1058212c20aec15d1a9e0c5c6ea415d86320c846a0412385a62ae2082c62b05a62c1207cc5611a7a343c0e98db7064207bc56a40d38ac2159c65b80ab0b42165c06984b10582089414080e79aaa037623b8d0b1ada359469b809b03de037206cc13905c5034e15685a10b2e586c25581390193004417140ab8b42165c055890104ee0ab425840ab81560c4400840ab808216842cb96352c364e0caea95192706575406680c90ac202aa066c5ed0bfe083a064c7191bf102ae1698486812702ac049854b0bf617b406684ff01921a240638d550d9e0b72066c09309da02ac2a580c9070a0e52064c01505b5031e14782831a1d02ae00880930a921ee2049c5fb0b4217b42cb84f709f212b425582b5050d0246685829b05b6355a043c28f039d01c61e28e9280df0a847cc405582fe3e82011c2611c4d006e00d815d01b1006e06c8087002a10b4217801100aa006c83c8d7d05ae03e200dc0110036008c9b68f0305463dca011c3f70021006e008801b059e075200dc633004600443c6806f01f206ec367945f2b4e004c005801b01560aec5558071012210e409e833f069615840c2406f8f1a0af410a8133026e04a46c1936d07b2146403795e70b3a16bc2d582e1012612cc035848f08722b84063405581b200540088055026e041202ac015002201540eb82fb0e0642ac1ea83c90021015600a8011020a0044217842d002a036409480d3148e55a402a9325019a031c14280c901ce048a046cec31d821c4475f40718022041436781bb03ce0aec00586872266006404683f880df1eb497982be804b1a341614015802208140119617032210b4164807103e2009400a86e50c1e54c450c854b02be01bc27d8901095d0056216819103e2009400a8071085e07741c38ab483bb004400a82e7004a585c10282c9156a1b9430795311576152c1c8815f00de161c1948ee282bf08142a59617108a0cdc6b0868902be4b540ee813d043617cc10094bc83e30044102808703e22b0a038c011040a021c0118191085e569c15286e5056100960088071004a4f8c17283c685635614480957725ae2942152c0112b4e0a9400a82e71e5e0f7a152c0112b4e0b7ca6a8c08832300442178191288241dc37283de8323004415e9077085a585c1c2892d05620be427f8dc3032217cc8c694b7054a004415e84ff0c460064217801119ae0a9c1ef43fda06610cc0a943fb9aca34dc2b78d7087bf3d6478c83df07d208f415a8f0487f33bfc1508cd685133c9c1448f0087ef3c0c1508e6c87d737441258da087bf0f7c7ac43e99eb23c641248e1c87bf3c641258f7287b33c041518f6c83f316942d0856703f10f561ea82891e0e1c4478043d59e5a1c4479343d18d12011410d43c9ab4a3ca47368289108a3c0a1e2c2831d310ae6b018acc83ab0ae407c40b583aa02d49d343c381f6479c5b843c1872e47d2043c7af010d064e0c983ef156502fe08380be87130e2455c43abac4e07ca1d3d44503650e9621686648613147c46f42e586120b92185c30b10b50e8601a928286f3084c1bc40a7842a029a1cdcdeb002107ce9cc81f28407459c10143998be2) (ReplayFast.packedGroup 6 0x64647404d8bfe158400287eb0bfa09941e78561051e34646848d211a2215bc026404f8bda17fc2b080050fd617f42fd84ff01f208946aa83cf009e073c3cb80cd1b8a024e1db8af2809f15840bf8dc100f601361db8af6800b00142b092cf2c2e004488687b8804b34841538df8800b02ac0028335009e0094a7b80ab000a0cbc19a8025009a1b742ff85ed04ba096c121820f06da1a74a4387c2809b1e5c6ea4025809e02ac012800506520cbc2d185a5009a0dc40498d55047236cc6e8825d04b637bc6d88d02812702ac002832f065201341a0804f004a07d419a83070126030c04e8d5e818736dc6d38db30e520edc14382eb1a1e1f1c04d881b014f09b436086ee813b17f42ff80ab000a0ca413283cf065e01340128335060e168c2d28371068201140538dc1050e027412e8dbe813b09942d185a506e217fc2fd85670d3a424c057818b0139029e21380110ac2159c1db825d191e0ba44188185035a0e7c39e8df5292a37e2026c04f01560094008800506520cd419785ff0bfa15840538d55079e01341438df91b6637446e08427076e2e6a053c04f01560094002832f047236cc6e880a704863682053c5a10b2e5294a4284b0809b084404980ab000a0cbc19a8329004a013c0268265030216842cb94a50962561c900409d84b633da026c011013a029c02680c2814f36a41338dce813b09940c080110e46027425380a71a2637246ea8db91b2a374c04d84350cee1ca43638695103e51ca053c0c30486029c68640c38bfa17fc13283cf1b4e363c1db8b5115b9029e2fe85ff04ca0f3c21382431b2636646cd83b7099e322a04ec09d1b5236541228cf8813b004404e85fd0bfe09941e783b7014e0f9c2138d8f15b9029e62e8d8f068a096c677409d9b4e33dc1228d92809f02ac01281f5000a0ca419a832f008a024c23b82110bfe17f42d185a504ee08941408d55079e013c04e8371010237446e08d1d1b420edc1a28c61052e09242538d02813b15842b385970d3a1b6ca3f94a525de0612040c7971bca01cc690404f8b42165c25584b102720324012c0ab000a0ca419a832f0b42165c02780a70962358404082a70156001419783350652013c0538025013a014c83b8d54814f1a0c113409d8156001419783eb1bdd020601286e51a39013e012800507a2013c68e829d1a1d013e14d82a71b65009604985a10b2e0094027839501ae039c09a82b30961013e04985a10b2e240425884ab026a558a012c3d1000b0014346802505e6009402780930102343c06382a71aaa51046d94081804a001434680931a160a9c0eb8d6c80a70a441478d1c804b02ac0088005066216940129051009e0cac18385ff0bfa014c06c95771aaa0f3c6d48d3d1b4e33cc14f83b714e20f9c1c080810615014e0558005066216940129051009e024c0298225047236a469e8dab1b66343c14f84d303de286a029c5ff0156001419885a5004a4144027832b0bfa35541e7805305020372029cda91a7a369c687829f076e07bc50b4025809e02ac002833106560c1c2ff85fd00a635846d48d3d1b56369c019802504720a1c6aa83cf1a1e015e1db81ef012d0096012800480a7001434682c3009e02ac002833106560c1c04984770022014c6aa822501b236a469e8dab1b4e36cc68781ef0056134c4ad8b0110a20e5c3f4816a80a711dc0558005009e0cc41958307042217fc2fe855b041a09941e780dd2aee197c6d48d3d19be36ac6d38db31a5605240198435076e19cc04e8c451032208c42787c1104a0bb4224844700ae014c1a3872b0ada15ac26485e903d6025e0088aef072e0e040b5808185d21f92039c02f09a618344ad404f81560014198832b060e08442ff85fd0ace0b2402780731aaa0f3c040865f014e0e4c0698097094e02ac6aa82c907260044198832b0126030c1db8dbb1b8234b46de8db9099a044c2138a04818702ac6aa82c9072600442fe85ff06560f3c19880931796109c6e48dcb2bd6374426689f8812f0b240538393012e352412e8d40812f084432f80970186036c6df40c38b42168c2d28597018634cc12e8d3081870edc9b7881910462094061825d04cd030e6e783451b39025e00882110cbe00ec2b385a100ba365c5b881ad018637846e78dbf1a6610d40198427076e025c4fa40c38186036e38c8dc0818700442d085a30b4a165c1db8a0304ba372469884350066025e0a48097002208349b7881910461f9c3e0882502d6038c072834107ce2d5c646923b01ed029e1418286810317f42ff80ab000a0cac03983cf1aaa013c00182c90662024c2b085a30b4a34446898d09030e0edc21380db191e2bbc0b081dd04ba29c41b88d1b0102367a039c04f0156000c002868d01b201cc68e82c3047101ce2b285a10b2e01cc25580a70e1e347a039c4a70e32346a027c0ab0006001419885ff0bfa17ec2f6804f01b201ca027c5fd0bfe02ac0028331000617ec2f6804f00e7344c12d836e809f02ac6aa8283043e0044002832b0662169482882110ace168c027809f06f2030c039838f048a3652039ccf9048633ba027c0ab000a165c2d084b1095a0cac6aa8283009e355414180110bfa17fc1e78d2519d2356c08783b71405013e10885670b421694080812b1c0201aa002c15900e6001406c8d551b6e02ac14182871bf2379421a8d4f0066)) (q (ReplayFast.packedGroup 6 0x54b451c4041a862096402041a585ee0f1a0c8c09d17bd00162b080050fd5005e9b68016811302240b5418b861221d438587f481931964108866b0e920322071ca0901c50626886816a81a702743d9910d01a50616976816a82fb02743d940d3813a05f455c83e101a505f61eb80d3813a034c5e58e3901a7034c0c28ddf01a606140be80d3030a28241f3920b02d628449f78ab4830b038c0b5809d13b6482c0898a4507da4fbc0c98a931775038e04e8be481a705fc0c0809d1b5a027490584170fda01d4a2581e30f1a201c3b1910f05fa45749e780e90f764f0c10380cb034a038c68b890b01a6561c101812d075a00ca0c0c09d1c722f2a0bfc09d207d048e04e812282fb2a4cb024173813a379a0b5ccbd02d502d631693a7016a20043ca891882d702745ed415f9e8239a476b415d806e00ec1014159813a2eea095c09d1b5904a604e87b68227027455c4101813a0cb207cd007201a134c0fd40b7908a02da064c217019100460bb8011019e0b8a07bc4a10d79006e00d82e281cf0c8c0d440e5856609e2071c0f527f1013e0278295053639fa06ec09d0f71009660f8c37004902ee00d8218812739440498fb0806700cc05d407b867201ea05dd43b01760d9c71440bb84b21b0a013c09b004e02ec623409f82a653ea00cc037013e006206dc5470a8626da02bc6590cce1bbc02b40d9a73a087206bc6cf03cd034e182830103ca087c5b840cd85ea2dc2043cfcb051e3a5a038c08700e1032619e81b0813b0334064801b0022027406680c90022028c1cd865305e5033600d8011016e03244228ae48193006c00880c9017302e414d828f1e3d0326008801b018e24b400b40c7818e3cf414d8e6e818f0a9c0db40c3a59e44343f540b99cc20a0c73140ab87de2afa04ed36d0129025e051926e812708fc7e4409183f6133c2689008806750ec12b803280f7391498c8e2880f310640d3834880df006c1d4406b81f60d2202bc211042a06ca029cb010a462c0a027c06f1d2d01361268f7e808b01147da823f1c7d011612c82411c6501061268ef28067092c1308e22804b0f6c1f68aee803301645b84015802a001400c856103b235aa00cc0050d7900560208015004a0a0404880250b2e16842d185a50bea11f46b085ff03fe00cc00c83651a1634dc6748d5f03de06bc0fb4041804a1a24aba4033804a0f4414040258ac2159c0128033008a009400c8561000a1fac2fd85ed009a0cac02084ff01f2013c3cb8d21019a02046f2404f8022158400287eb06560bbc3cb8d211baa03346f284d300f101060228211008209dc1488d5520ee028c02782c303f204a46f4404f814641dc13b80410422194c15481c703f101362b08019009a1a349c3404d82ba064a022c0250ac200143f58565008a01ec3468a62808b15842b38033808a0ca40c440259ada17ec2f68561000a1fac02684ff004a41dc6aa805300664d940c881bb26ca17f42ff9077079e015c6aa4033a0ee355402985fd0bfe0f3c2fd85ed0ac200143f584ff0032013c03580331a3101ae0088561000a1fac03580811a8a36ec6e4802b012d020600884d316020f5c579406b8ac200143f583e703de351469f83b702f9013e027868d0ac21594183874e80af00bc2698092804b015c2fd85ed0ac200143f5804d09fe4d940358797004901ae03593650ac200143f585ff0bfa08946aa83cf0102111422081910127026c0088b791b0a1f5440b8c45076e1e5c6e2406ba6ca158400287eb0375015e2fd85ed0ac200143f5804d09fe00642ff85fd00d6013c3468ddb058624d41838d55079e024c68c8d451b7637240158056812f0edc04b4093802200cc26985a30b4a0dc404e8d411b7207bc049409d80f20f9c0f78c6f1a760d1469f407996020e045714033802215846898d091a2200cc1db817d07ce025a035c5fb0bda158400287eb009a13fc00c85ff0bfa0d9403582251aaa0f3c03c8d191a263424688836f076e06bc53b4079809a17ec2f68561000a1fac27f806b009e1ce400c85a30b4a0dc404e80791a8a33f40d78dc880f308946aa80110032134c039856101562c045718079070233e2055c3e718a205848d88c6e813b17b400883650bf6158400287eb09fe02742698a1b07ce2a0204eccfd1b3209246e4406b80320d942d185a506e217fc2fe85fb0bda01ac04e80ab068a02e41538d09035e0dba05cc561000a1fac50a8a6714ca02e468c40ab854e344a04ec2a71a2101ae1538d0c809b013413b8041042217fc2fe85670b4216941e7809d20ee028c3298b7105860b14035404d84ee01346aa80ab04560a440268d5504ee15846e08df9076e0f9400a8b9a815701346aa89010032158400287eb01560d940618de31ba2352c6e08def1a0611fc0d783b714e5030e1488276815709dcabb833b0559013613b8041042241dc051888904ea194c16181f88033013413b83110646010410d8653013a2114abb82c70ac200143f580ab00f6006419640ab809a09dc020821b0ca60c44191809d04f60a446aa409d8bfe17f46be83ce809b01342b08567015632dc04e40ab8aca15843a8409d8ac200143f5804d013a17fc2fe85650ace013c07c85010602089447b409d85560a02026c561000a1fac2ff85fd065e0c8c198804f050224b46aa83cf009a03341f38561051e0f7468c8d090ade) (q (ReplayFast.packedGroup 6 0x3ca47a4809b076e16620b1cf0f1cbe3c2c3948149013607bc1db82ed104e1fdc3ed88331dd60b441f840e78056038419180e7024a240c01d81712b1a058a0b8cf1d048e3dda0b1c0e1064600ac0d4815f82be1e5c7b9414f829e506a0afc2470e323c62092c12504be1702092cf17048a386a015c0e11e7604945348f0d04823bdc4818f410076076405b8f1f02c62114344958d1cc65704183832301363b5c79893d1029200ac0f78313104e1f6c3e580c102e2131c2b488e302bd058e1208ef71206058c7a0425d8646060417f83b506a63cd20ecc9031e8224b40b1c7971e7904966ab8d591e7603840808f31024a0d041ac835f06063cd41d98181206607641178ef700ba51f4af38253002e0c341d982711cc6081401681ef02c6064c76b880b06661fdca3d8f4084a7080c6b9814c83b324b41c28f3d03b204ec48182518f2e3d020ecce4904dd0496a428d7519e208bc09d884504dd0406070835501ce521411740e1a57a094c0708f3b1e660984708803b03b2094442286892b1a398c16183070472521478f809b00760d04080897326ca3cc49e88ed705d21f5477541019e661dbc07140e184a64af40708845024a109c12e825b1cda386c14d803b04725634a42811303de3b841948101110205f2092c2531eae049402e8f5728fa1c4c7ad425384a6393c7ab82471e21094e79d83691e65076616a92bd00760174045808f00f6355ca42819f03b109460708f3b1e660984708824b04a23c32070c0e10e323d5c12d82431c363c5c128c05d046a1a8413740e19eb209747b940af84260a1c09d805d240200ec1d5837301c218040578b7108f2022c1a78141057e561a080c303021e0d640c093d102020edc791825d04b63ca46d88508821f33c40808181021e0edc758410f820206049e883090a12043c12d825f04a20edc7948ef504a63c8a184c181292246946ba83090e263cb2184c3b703010c0e18182e5878e0602129c69d0d0657044b881b1286e0b92080c0991e6206041818101290e08cc709835904b63d0a080c6a10d3a3d343898f488133040404c92e482030604798825306123d240808f4504ba215c7a143099b62094a182c2030cfa50da129cf311c2604ec1288df71df104061f98303076204041d98253044608947a58ef9060a09647094305a8fe1c2c7a6425387663cc412e8f4307e60c0c1d8888d07663cc46ae8d5b07e60c0c1d8836106be2d8412f82531c263be402e90e1038a00ec1c292e5069e022c153814086033d8c4098efc85fb0d841aa835906be17dc65581e70b1617fc6ad82fb87960bea0f3c1e71aba0bee1d9818085f3089c15e82c6853f086414f864685ef1d9c31983c282e708640b942f185260bc2179c2a30ded0ae66ee85b1011e0ae2178c0cf02890bae1498c4c834303b40d042e781da2dc2172c07b011207220b9c2a30c8d041e0b59521058d023e083808e8117041c04540fd820e03f207fc10701fd006e083801a828b05140b9413d827a05ca0a0c14102e5050e0a18172857f0afc0b942bd857a05ca042c08502e501fe03f8172811302240b940cf819e05ca149c54d02e505a62a38172826304c40b94137826e05ca097c12f02e504e609c8172826704cc0b94135826a05ca093c12702e503c6078817281e703cc0b940f581ea05ca076c0ed02e5031606281728197032c0b9407d80fa05ca041c08302e503be0778172825b04b40b9409d844e0272020c06d0081009e14980268173465c0b440b7816e02e2171c21507f90b8634195c0811f11dc04742df88ee116a16ec47708c10b6e23b845c82d712cc0b542cf895605aa163c4ad02d50b1624d816a858312740b542bf8a9605aa15ec54502d50216042816a857712540b542b9892205aa15bc48d02d50ace24b816a856312a40b542ad894205aa155c4a702d50aa624c816a854f12940b5407f80fe05aa0eec46d02d506fe0df81dc80631fb40184103a31a040a152c2f507310a8e0b5854f02e50a86340908c853f15240b5413f827e05ca14ec6330eca16c2141c0e3073a0e340e34087810e0a6c1418e90822f384445c81171cc50a5e05d8094852b139c65c42918a4a09b2126c4af049906be0d782ef03a901ee2e9816a804701ec011899b069a38b20ddca9d07ce06ea142cf6d1ede1c3c79c427ba98e037213ac50304db2afc1f3819084d71ac4071426999ea0f9c10041db8662076a133c2030d0a08aa085c141021605ca09dc13b119a05ca05bc0b715c9066e0cd81a083c31ad407141a183420782132c31f04d5030e37b80c2849b11fc0b5422b8406562c0f94229850213ea113c46b02d502760b5809d077e543a10dc3ed032508662e7816a842f085c10a87ed0606245a0ecd46f14ad03e650d83e703b1024604880f882f7154c0e940db92f2451c0bd8b70813b027406d4053813a014a107c09d0571083604e838e840f02741be4169813a05a2102c09d0711080604e8cce83ff027458341fb813a0fd20fcc09d1235009604e802483ef02743ba41f5813a25620f8c09d2b7507ae04e933283cf02742fc41e3813a0ea20eec09d127d076604e8a8083af02741d741d5813a106a0e9c09d17b9073e04e8be2838f027452241bb813a2d2a0dbc09d165d06c604e83ac835f027420e41ad813a2f9a010cae10041069e04e95c1001a08a473e832305e2) (ReplayFast.packedGroup 6 0x3c54a3f870b1edd009e00182771cd638640288eb7004e3d5403b82611ed501de86782491e29009e70c800305023db413b8e6b00523c9c01d8f6909f600ac03982e11dbe07bc03b80810762009a01dc00300523c9c1408f6d0d8a09dc73580490d1e423cae083231dbe1ef47a3402b9ed638641268f68805300a401583570076088c001403b80563c04014803b1c3239ac034c0511d6e017611f82591e2a433c7b54059847e3c52028c0df021204f201dc02b0052080c7b68e6b1e0200b41ab801b025a3adc01d88110fb61b8c72c403b80563c0433a80291cd600b41ab821d04120c1c01cc30d062a3b7c7a38f550072053a015c02b044a000a015c02903a224b47b640298006360c7b7822126da3db41ec89010e163daa00bcf27076e3d1a001c05d000601b401d8029002e091478a811b028a211404c40178052005c001803b00b201b4073884500a2350a014c017000600ec02c802b016e01a401482d900a33cf41988250805301a405781810006005c01d805905c23b5c014805d1e1a0144105802b1e3e02dc42284a31cc6026c0f780c11e620e641878149041e087c1988f41226a0c4c14a88271e6e10d43e440c1802e000c01d805905c23b5c6ab8d590646054410783211e8102be0158f1f00b2000c01d83b104ba4f42034c017000600ec02c82e100ba091476a80691e32211472f81ef024501a602e8017000600ec02c802b016e1b7416c83310f2e3c7202cc00300ba0164122825b1e210166001805d1e1a092479940038056000c0d980af002e2a44adc828513163cfc38d8f788007005c4a38003005602dc02c82d5018a02bc01b805d002e01fcae6834305aa04d433e95050d72035ca37806880b3000c4228059015e00dc00b867d005602dc6ac8d571e6656e479c80c105621ae434c938b00d237740e0808a80d3022403f82b10cc24e2c03481b08183000c01580b70a7214bc067817a8007005c0578003128e00ac78f8e630136005c0f980b7055a0aac79b8f39099e0304a3995051e7d0306017802b1e3e026c05b8819103a213c3ed8447018219dc0f78f4126ca3b5a001c01705aa000ca82805d002e02bcadc80d781ae090c78d87151e29035e5418f5a8007005c057802b03e6586c170832300060c0ca37894705620acc044835b036102be02e8017015e384470682d3048638541708e0901ae21146fd81ef0225035e708805d002e02bc3418e1d0e1e423470f40c7abce0602015c05d002e00ac05780e50276031c7088dfb053608e470e80d70a221c3c70f40d79bf638440a281191c31031e015801700ba02bc072813b018e3c3472f829b022a08e40a28f190a221c3c78d40c7802e017401580af01ca1a0c12482451e6603ec06b80c681f700ac00b805d015e08e479e90b90f2e362c7a040e7822e0512057c37b007700ec11f82451ded00ee02e96431e1900ae01d802b002e02bc07395b901f63bdc79c80fd128e0ab479b80350cf60e8440884f5088e0dfc26782711cc503f6183831d03ae070c76b40fb802e00ec05795b904763c0438a871b1e0e541478240e780b2471477d40e1814651c2057c05d002e02bcadc8f14815f005c02e8f0d015e541438a8f1a815f017478680998e363c6202cc05d00b23c341278ef280b3090c11e8ef68077017402c80990076354c6ab82431abd026600b8947056100ee00b80e50076586c02c868328de03840578099032a56e408540af802e0d3c02d80ae81c3005ca3780e500760aac085819501c2052c8fd40e1802e586c02c803b01ca0aac085819501320ab415a8c1d01ce068c07040e7802e586ca37938b023d03861068f331eb23d4c76d8e651eaa19cc0f78d50813305d40cc81ca80b3005cb0d803b01ca1a0c17080990006039c07082b30556042c02c8195015209fc0d881a7011211e430180fd0e121452070c03b01c2070402d834e81cf07140d840e1a8de1a0c057d38b286d000e6ab80031a15026600b95b9002e586c1d1832305c200ec0728215021601640ca80a9069e068c0aa82b1056617cc17b86470251017600b8e01002e1a7404c8ef700ba3ccc12a94871c2101a601b819f01f6022c062405d8132355c6ac80170d3a433ca529487046a017425180688133005c04c94950365026600b869d219e026409d810b060a0aaa04cc099005609c400b869d22820e9a04cc017219e1a74a52948700ba0b540be95e72446251c15e405d8222050a015c017012a1b3c16b401781c200ac057822f0132591400b8857060204040ae805d042606cc10180a316e2159c0f3947d04a5005e01580af0132591400b80af045e00ac04c964501c2215c057802b0132591408083028133091c11d8f02802f02bc11780e100ba005c138810110ae0c0407380991c9202a467890930cae443c35294751b1204bc28a40e7820202bc117805d00da00ac07083770602109404c93cf0cae5214a43947d2bce1a9410282fd0a3616cc0e2826d036e071c43d818f037205043f9851d054e41748c5409983020ecc04c4017802e02be07080e7023a04944228689015e02dc16582c3027502be11c830306b2255c057810e824b047407380e1024a09bc35096411c920c0c13c948702750496166802a823b038401580e7023a0494481815f02e10476092890302e200ec42286892b1a57041618307023a08e40b182471cda)))) (q (q (ReplayFast.packedGroup 6 0x4b3c30f80c303b635ecada404985e6037201dcff10f2e3fd2002c005005700ac0c040058006006c00280b5019e017c09e4005800a04c4001400580be033c0028db505020512013c0d502f9001602f80bf28de012400282111042009c01d807f079a0dcc17a82e7035d00eea37868f000a03c403080f303d60894a44803a804f017c06780bf0182018c03b946f000a20841e683cf06460cac01340c1a4da51bc00280bf1042017c024821100fe0f341b98323065608c4013c3e9004e1c343d581aa80ff033c03bc2250289017e02f812d0005017ea378005017e05f406780c1018a208407b80490d1e084402f8077126a07940a68b710f562b8203bc37328c6033202fd46f000a0124347821100fe016c02f82dd0c4605e40c18077053903160678db505020502060c139000502fe3c6817c817b10540c040b78fae1f5440688170242087205ac29301b902ce39f80e28017002ca5040af8016524a053c00b042d027e0058cb4813b002c09140538016014a04cc00b03fd0246005828a8003002c000408780162b02040c00b15310156005805480ef0374034c2190b920b7202ec00b041e01561f18112809f002c0fd9477017e0754764403f8226002e10d80030036002a01dc707029900e6027892d010d008625e921b03fa13e401e82dc803b086417c400b8076007414983e703a600ec00e851d054605a4371861d001600ec1f381b704da020425c846701c6203c2e186af24aa142c42e86f90c3e10fc02a94c729d6071c0ab873907c20604af3956502b10076005803b07ce1bdc00e81b703a6142c01c83ef007e05cc042808900fe17c40e380b507c20fcc01081808073002c00e80e300720fbc06583e700761bdc28581d3101e0864083822704da148c008403f8a5e004201cc14501c61ac409e80df05920f9c01d86f70a16074c40786e3043200e413694bd0972148c083872708ca4c1c45240398076086417c809d044e0a840b5401d801600ec37b86210c8e18ac071859b053e0bac1f381b7038e0044292826d20ae037c93190fb2311002e01d80d300a20264005807707de00ec1f3801d019606fc0a9803f038e058402e94fb007101761f381d307de032c05880770c2e00ec37b80df01ea049c13685230972062c10c810708ca282a01fc5d10b6e03c409380da803b0144034809900ee00ec37b83ef00ba0f9c0e9801d0282061c101814501be03d410f92cf00da0654136827f090a0244044820c803b0f9c0e981bf00a201a404c800b07de017401f83e1030200740bb82a5043e2dc4078809e807f01dc01d83e72c2600fc0b9401d87de08941f381d302b2002c03b801d001208c4053813d243a021401fc03f038d029e16483e703a6037c07a812d04da148c08686a911e21be40748200803b06fc1f3809f02a60b8c06f80f522ba0fcc13685e30359002e1f7803b0026002c00e80ed018a06842cf86471a02079401c409980a200ec14982a302d20f9c0e9826d0102038c92a86f901d200e2040c26d07ce07b40d6406980a200ec03482a301c6170c35781690526147436e805d07ce05640e9826d0c3618a425c846710ba10fc220850b0b92187c02a90c9131a071c1c590bd2b0e50dc6e6406980d201de01d86f70c5501a603480e280e7191c2f780f50a2e16b42db406980a201a41f7803b00ba0f9c03993c32a1a037c07a80f101da06fc0e9826d16e2032c10f8077028a01b4242808480ef04b45ff95930a460432039c6dd07ce0fcc05981ad082e00e2034c0d3007501761f0910f03010166294826c80a3006c001403b87ce05fc0e7403987c2060201ac52d04d900ae1eb803a80531a5ca1b4017a86e1a6c34b87528023005c0088f54802f00e44058817005600a401382891e023c9c12b823d1ed63c54a3f90cf1ede432c75b40118072204427a80271e0200447b4867b006a038c3588f6b128e112400b873d1ee1005e0138f0100223da401a8039102213d433d8947089215a4405881700520a247938d671ad205440b380171e8e0c1c77740398056009c78080111ed200a414483a1060e0c7401c402b804e3c040088f69006a00a41448f271c3200ac11f805d1e2a3adc34e90ab21b23db47b882651016205c774403b87c2044a008c0270052014400881b309e607ca008c029004e00ec1448f0100222064406805904e63db410487971dbe3dc42bb921080b3004440e87db00a2131c01d80271e0200a47938d691cd60a2c0f78edf037a01a470c4011804e3c04028801109e639ac01680291e4e026c263803b0512006c05e94730fae3dbc406826528ca3dc2008c029004e0a24008405180761a040138f012886386484380588077000c0138f011ed619c401482891e4e078401d81771cd61a1c04d802d010201cc10e880b1022205c3ed80a7076a01dc84c939111c600240058edf1c323bac0288eb701fe089c0b58219025225a4a398f6e810300ec013802902ee3dac0f084ef010100ee7b581e1007613c4040c29f01b900ee0148027051209cc7b6803b0086426403bc6f701b901ce0138f01063e0c747b886d31dbd00ee34587971ee1009e0148f270006009c0e6828f1ac239ac480802b09e655ba013c00304ee0a04013803b1ed603dc27d83bb02f500ee00182811eda09dc73580291e4e00ec7b486b300e500ee001802705023db401d8f550496) (ReplayFast.packedGroup 6 0x6741578b7100c604dc0254035805e005c39c837701c61ac42c288b5221200b4006817d0c6600d444280dd0f4e0e9400c80bd03c602ec199952f009e55e4070816502d2190c09b80ad02ed013e4c6803780ce1bda01ac33126ca423c13d874c805f00bc00b800d06b2078c199946f046e07dca978076805f005c0be802f07460d5405c874c805f05f4319801701c61ac40f18237064e004c0fb8076802f1ce41bb80e30d62161445a910903ae06c419380dd002e00bc1ac801902fa031c00780970c8a12d4911402f86d605f400c80bc802f003407181b103ae0cc403f83270e720ddc3588585117a437445d88ab116a44240be8017110a0b2400c80bd018e0dd437c818d0b5a1c943af851d019a03441e0816a80331e141eb80cd0dc614ca00bc0e30d6206c40eb946f064e01fc1af835916c2004e2fe85ff1b7e0bec6ec400d8e720ddc00b800d003200b4017801300fe06c2017c72d0e9a078c2b181f4805b0b5407e4019866607c200bc377038a075c0d8832700da1ce407186b10b0a22ec45e881521ba03742e4821901c205f4322917d00310036a37800d002e06c40eb832700da1ce41bb80e30d62161445a88bb117a442440a90dd02fa006437186190f3200b43c28685017a039a016cdef1ffe37741dc80cf010a057409c906a80331ac406680d105a6171c131822d00f203140c781b8802f070c0e080130e9a03b406e4013920602240e081c300fa020c193801301e204e406e81e10c8e1bdc2f980e1019205540bb88c300e22dc2009c1330005003600d802f006e240c00680e50115003602b80130382070c017803712060c9c0798ddd057216c4047800d0576089c0ee815500322dc40cd80a303661a14070802d131a00d400b804e81e71584070808b8366028c0794013805e00dc045801301e503f607180c10d621614371853523a900be481801b01e1000606184cf005e111c83a8000816b089c05a40fb8d0e547c06d818481f31cf404340a18dc60302006c00d0141010e006804280bf003402f40f7801a31da079c00d28e103c60068266813f003404f4057801a015a029c00d00a503be00695a681db00345af40ad801a02b2075c00d2b2503a6006958681cf00343c540e5801a55f2070c00d2aad037e006956881b70034a2b40d9801a4e4206ac00d0ddd034e0068bf481a3003407c40cd801a074a065c00d17ed03160068b30818714d406040978042025a058c3a301610306006817a816f3ffc1d99016816b086416740178762005a027c3b1009d02c68e081808157081c0c040a986e60602018c031030102965708180803f007c0c040978cae0602012c3b100490246a25818080cb23940c0403d88f2060201cd2f3030100ce8c68180805b03440c0402b8f1a0602014c3bd030100861778180802f06040fc87cd07ae1e2430781b725820642006c051016a032c4a3803f001a032c14880170042032c06284c70176033411186b31f563f54753802d0122026c1f183d7016d005e0658021001a005c062803f0d6602ec06684c70522406c7538fab0dc200041f1802d01b1005e4a380ca801b003406580c5005213ec340801680530034065867d002d008eb0b8004801b003406e400fa24e0602006c0210c42031425e84f90a7e1a1c01180d305d602c409e80c302fa191ca85945f01de1bfc3d28069074a0c6c14c800f001a05bc0f481a528fa075c0194023807a01a4323402182fa008406980dc8043031406580390182008409f802b036a02940fe828d01aa1e3497980970206008c03282390799008e0f98029110a008c91189dd06aa48ea04bc1b5014a07f414680d525e600140148e491109008606280c1007200840f9800500ca2cfc1e6802a80e307940154021818a032c06080a50dba01c40a086210196031405486f7004251d2038c09d0d6622bc09540398f561e9c06580e30d5e18cc06280dd0c42025c01c84bd0ea613e42d084710d0e036ca1b81f300e2001204bc18706ba029201cc0cb018a025c01c85250155025e06e8621018a025c0f9800509f21304070409783fa037431087a70c66031406f809701c30bc4a3a814081bf032c06284e301b6158416e803d297a04fa06dc0eb04f9035e20b802a819f051c0c0405980b204aa066c0050451032e0c480dc818b033c060c3e5007d01ee03d8089058d02fe4a489470d36086416340a5814a13ea058c47301e6145a052c00504050286050947080ff1d9c0be406780ce0374151862f058a0adc16082a9000a0b5400d888500fe008a026c1b308c607ca022c0451c4a01347c7407f80ee36bc6bb825919e50106a18804119a101de2c595ae80cf018c06e4043840606cc02180e080c7018c033801b0525019e03182c90a3a001421f80670086011c03b816902621acc0bd86e30c321c9c4538865221213543e784b90e7206441a883e305be056c337868700e901de00d806280cf018c00d800508be1a1c033803f07c61a2c337923500c604c435980750f2e3dda03aceab1f5a02bc767406785b6187c2b08063059218bc28e843f016204dca3880a500ce074c37184d710ca229c0f0872680cf0f5c05f818080c70014033805f0d0e1a0410181b30086028ca388169026a2214911826e80bf117c021822a800b423c00292cf00be037430f81db0f41018603a818080bf0a0c00280e301ba)) (q (ReplayFast.packedGroup 5 0x4410f8323002a08948fd80bf00b602a2008c94720f2038c0288011064a018400981b11d4a031c06786970e0a021400e401382ae0ddc058800703764e7c550401185460cf40558089237601ea002d0792b9a05f4340800501ee009c84680d902ee00e4014833c801f002c6188009001a53ac8fc8005001e06c2005c0dd00120034005803729d5002e05080e30002003404e80f91ff100260018001001a0f9437282cd017602547fc82e101ba0d4404c400380060004011829700020034004826b013a00ea004c26b0002000c00580a1004603740068fad204637bc33c831f03260044726823f1f8a00241aa8359016e003a004c62f046256bc11980090ca201a2008c12d026601d2007c067001a00840be833d0056031c05e8047003e065c0528097001e00c403594612445002e011801b0085000e001800d0002038c39e86b10142408a001c00d010e53ac06e4001807e0144000851d00061a2406d80ef000a0a0449680eb00261b7400680e30e7e064c19186b105a63fa47e68fdf0e4e03740be83b7115253ac15180c711061dec04f4001800603bc14080eb000a0a1c009800d01c6037439e873b0d6253ac285810500023faa001c0ef00061be4008809d0d0e0354367806704d603ac009800d0016013402f8f9b1fd603ec18f805300b209a40c983d723f2031c0d8400b80221a1c06a86cf01de000ca8f806704d603ac00980e901be005c781831f00361be433c800b0032395428c8274803304b48498e05047e3a22005c0af0016026c046812d2126011200bc0ef0022006c06f868701aa1b3c033826b01d6004c7d58fd51d4e015433c80188007004c05980110d0e036c00180df01de088c075801301c61cec00b80c30d623f647d780191d59005e077868701b6019c358901c8023014401f80eb005a0044060852f0a4614c400b826c805b000c077822301d603a409c9605008208cc1ac83d7001d006604d800a800300b400c82d31d3200047f4402d85a63a642678fe8803314dc06594eb01a61cf40714017816a04aa009c0c101d6027400680ef06ee004c00b819302fa038c0d891030d6222d47fa91090446006405e800e802f0c1c0eb4013802603bc36e800d06ee038c01691030d6222ec7fa88ab05021c9c049852f0111004e074800d12e2037431780130ba2038c3588df502fa077c119401381de038c0eb81b10d620d641aa8ff52032400411183b3001d00361bb8739001a00b490889470091003600b800d06ee1ce4016802f006a017439c837701c61ac42c288b522120ccc1988327110a004c06e817d03ee00640cb802b00660b9401e92e3039201940b986470f5a) (q (ReplayFast.packedGroup 2 0x35c89780a7044605b45d18091041a5502001c0f50006180c0b48c9500e5000e0b480f513c201ca000c001000a033437180250326000c00582c90d5201bc0be80e3018e1cfcaf986f9117622ac3904005ac0a000601f83d7007e014400580031862251c15182192b9a05f4004946f00020034015800f000a) (ReplayFast.packedGroup 1 0x1f80010102001c0714001818200fc37180dd000a01440008f590006108c7b280d71dda09a47bc400582fa00fc06e800107ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32251 : (runProg 6 (evenMask 217) (s32251,get4 s32251 0) p32251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h23 h30 h56 h62 h64 h78 h80 h84 h87 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32251 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,Z7725,(R u1 Z4 1)⟩,⟨(R Z773 u80 80),(R Z4856 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1588,(R (R (R Z5569 u23 23) u87 87) u124 124),Z1588,Z1588⟩,⟨(R u109 Z2325 109),Z6719,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z176,Z3718,Z176,Z176⟩,⟨Z1096,Z5013,Z1096,Z1096⟩,⟨Z1856,(R Z5695 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6941,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4088,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1304,(R Z5149 u78 78),Z1304,Z1304⟩,⟨Z1995,Z6010,Z1995,Z1995⟩,⟨(R Z2834 u120 120),(R (R Z7301 u16 16) u80 80),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z505,Z4536,Z505,Z505⟩,⟨(R u20 Z1418 20),(R (R Z5424 u23 23) u87 87),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2206,Z6322,Z2206,Z2206⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7399,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,Z7843,(R u65 Z32 65)⟩,⟨Z927,(R Z4916 u78 78),Z927,Z927⟩,⟨Z1625,Z5599,Z1625,Z1625⟩,⟨(R u109 Z2357 109),(R (R Z6777 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3774,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1112 30),(R Z5067 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1879,(R Z5729 u124 124),Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z6996,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4172 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 Z1326 30),(R (R Z5184 u78 78) u124 124),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2051,Z6094,Z2051,Z2051⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7321 u16 16) u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4736,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1440,Z5487,Z1440,Z1440⟩,⟨(R u107 Z2232 107),Z6386,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3236 u64 64),Z7434,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z993 20),(R (R Z4967 u23 23) u87 87),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1742,Z5624,Z1742,Z1742⟩,⟨(R (R Z2460 u16 16) u64 64),Z6819,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z272,Z3866,Z272,Z272⟩,⟨Z1144,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1144,Z1144⟩,⟨(R u109 Z1925 109),Z5795,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,Z7102,Z2681,Z2681⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4384 u23 23) u87 87),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1360,Z5240,Z1360,Z1360⟩,⟨Z2079,Z6194,Z2079,Z2079⟩,⟨Z2962,(R (R Z7341 u16 16) u80 80),Z2962,Z2962⟩⟩,⟨⟨Z599,(R (R Z4770 u23 23) u87 87),Z599,Z599⟩,⟨Z1507,(R (R Z5525 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u43 Z2249 43),Z6518,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3321,Z7527,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1009 20),Z4991,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1781,Z5655,Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z302,(R Z3978 u78 78),Z302,Z302⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5129 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1973,Z5954,Z1973,Z1973⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7183 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z472,Z4448,Z472,Z472⟩,⟨Z1395,Z5279,Z1395,Z1395⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6262 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),(R (R Z7371 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4820 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u62 (R u30 Z1529 30) 62),(R (R Z5545 u23 23) u87 87),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u45 Z2308 45),Z6634,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3395,Z7647,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,Z7750,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4873 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1601,(R (R (R Z5578 u23 23) u87 87) u124 124),Z1601,Z1601⟩,⟨Z2329,(R (R Z6748 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z185,Z3735,Z185,Z185⟩,⟨(R u30 Z1100 30),(R Z5026 u124 124),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1862,Z5708,Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z6954,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,Z4120,Z354,Z354⟩,⟨(R u30 Z1308 30),(R Z5159 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2018,Z6034,Z2018,Z2018⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7305 u16 16) u80 80),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4556,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u20 Z1422 20),(R (R Z5430 u23 23) u87 87),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u43 Z2216 43),Z6334,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3143 109),Z7407,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z933 u84 84),Z4924,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5603,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6783,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1122,(R Z5089 u78 78),Z1122,Z1122⟩,⟨Z1883,(R Z5735 u124 124),Z1883,Z1883⟩,⟨Z2628,Z7023,Z2628,Z2628⟩⟩,⟨⟨Z382,(R (R Z4200 u23 23) u87 87),Z382,Z382⟩,⟨Z1341,(R (R Z5222 u23 23) u87 87),Z1341,Z1341⟩,⟨(R u56 Z2057 56),Z6114,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u49 Z2902 49),(R (R Z7327 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4748 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5511 u23 23) u87 87),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u107 Z2237 107),Z6454,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z3242 128),Z7463,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z997 20),(R (R Z4971 u23 23) u87 87),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1755,(R Z5629 u124 124),Z1755,Z1755⟩,⟨(R u49 Z2491 49),Z6858,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z283,Z3875,Z283,Z283⟩,⟨Z1201,(R Z5115 u78 78),Z1201,Z1201⟩,⟨Z1949,Z5806,Z1949,Z1949⟩,⟨(R u113 Z2708 113),Z7146,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4392 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1365,Z5246,Z1365,Z1365⟩,⟨Z2086,Z6214,Z2086,Z2086⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7348 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4779,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1514 u94 94),(R (R Z5531 u23 23) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2269 107),Z6542,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3325,Z7559,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1064 u23 23),Z4996,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1807,(R Z5660 u124 124),Z1807,Z1807⟩,⟨(R u113 Z2518 113),(R (R Z6925 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z315,Z4005,Z315,Z315⟩,⟨Z1275,(R Z5133 u78 78),Z1275,Z1275⟩,⟨Z1982,(R (R Z5966 u16 16) u80 80),Z1982,Z1982⟩,⟨(R u62 Z2754 62),Z7191,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z478,Z4474,Z478,Z478⟩,⟨Z1404,Z5292,Z1404,Z1404⟩,⟨Z2155,(R (R Z6272 u16 16) u80 80),Z2155,Z2155⟩,⟨(R u107 Z3045 107),(R (R Z7377 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z665 u78 78),Z4833,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1536 30),(R (R Z5551 u23 23) u87 87),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2312 45),Z6658,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3417,Z7668,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,Z7761,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1608,Z5588,Z1608,Z1608⟩,⟨(R u45 Z2333 45),(R (R Z6767 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3759,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u30 Z1104 30),Z5042,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1867,(R Z5714 u124 124),Z1867,Z1867⟩,⟨Z2575,Z6965,Z2575,Z2575⟩⟩,⟨⟨Z360,(R Z4142 u78 78),Z360,Z360⟩,⟨(R u30 Z1314 30),(R Z5166 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2032,Z6058,Z2032,Z2032⟩,⟨(R u56 Z2846 56),(R (R Z7310 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4604,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u20 Z1427 20),Z5442,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u43 Z2223 43),Z6356,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3151 109),Z7419,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z4932,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5609,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6790,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1128,(R (R Z5099 u78 78) u124 124),Z1128,Z1128⟩,⟨Z1887,(R Z5751 u124 124),Z1887,Z1887⟩,⟨(R u56 (R u20 Z2646 20) 56),(R (R Z7055 u16 16) u80 80),(R u56 (R u20 Z2646 20) 56),(R u56 (R u20 Z2646 20) 56)⟩⟩,⟨⟨Z389,(R (R Z4372 u23 23) u87 87),Z389,Z389⟩,⟨Z1348,(R (R Z5227 u23 23) u87 87),Z1348,Z1348⟩,⟨(R u56 Z2063 56),Z6132,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2928 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4755 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1466,(R (R Z5515 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u107 Z2241 107),Z6476,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),Z7481,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1001 20),(R (R (R Z4976 u23 23) u87 87) u124 124),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1771,Z5637,Z1771,Z1771⟩,⟨(R u113 Z2506 113),Z6876,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨(R u20 Z1218 20),(R Z5119 u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1959,(R Z5825 u124 124),Z1959,Z1959⟩,⟨(R u113 Z2718 113),Z7165,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4402 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,Z5252,Z1385,Z1385⟩,⟨(R Z2096 u120 120),(R (R Z6234 u16 16) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2997 u126 126),(R (R Z7354 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z617 u80 80),Z4800,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1518,(R (R Z5535 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u107 Z2275 107),Z6554,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3339,Z7592,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z156,Z3684,Z156,Z156⟩,⟨Z1076,Z5002,Z1076,Z1076⟩,⟨(R u107 Z1827 107),(R Z5669 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R (R Z6929 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z331,Z4016,Z331,Z331⟩,⟨Z1283,(R Z5139 u78 78),Z1283,Z1283⟩,⟨Z1987,Z5976,Z1987,Z1987⟩,⟨(R (R Z2782 u120 120) u126 126),Z7255,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z484,Z4492,Z484,Z484⟩,⟨Z1410,Z5302,Z1410,Z1410⟩,⟨Z2176,(R (R Z6286 u16 16) u80 80),Z2176,Z2176⟩,⟨(R Z3073 u64 64),(R (R Z7386 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4844,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1540 30),(R (R (R Z5556 u23 23) u87 87) u124 124),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2316 109),Z6676,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3434,Z7678,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,Z7810,(R u65 Z27 65)⟩,⟨Z883,(R Z4912 u78 78),Z883,Z883⟩,⟨Z1617,Z5593,Z1617,Z1617⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6773 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1108,Z1108⟩,⟨Z1874,(R Z5722 u124 124),Z1874,Z1874⟩,⟨(R u113 Z2603 113),Z6977,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z369,(R Z4148 u78 78),Z369,Z369⟩,⟨(R u30 Z1320 30),(R (R Z5175 u78 78) u124 124),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2046,Z6074,Z2046,Z2046⟩,⟨(R u56 Z2853 56),(R (R Z7316 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4656,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u20 Z1431 20),(R Z5461 u124 124),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u107 Z2227 107),Z6374,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7428,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3603,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z988 u87 87),Z4954,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5617,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2456 u64 64),Z6801,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨Z1137,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1137,Z1137⟩,⟨(R u45 Z1892 45),Z5761,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7063 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z398,(R (R Z4377 u23 23) u87 87),Z398,Z398⟩,⟨(R Z1355 u94 94),(R (R (R Z5232 u23 23) u87 87) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u56 Z2068 56),Z6174,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2946,(R (R Z7337 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z590 u16 16),(R Z4761 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1473 30),(R (R Z5521 u23 23) u87 87),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u43 Z2245 43),Z6494,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128),Z7506,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128),(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1005 20),Z4985,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1777,(R Z5644 u124 124),Z1777,Z1777⟩,⟨(R u113 Z2510 113),Z6902,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3885,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1241,(R (R Z5124 u78 78) u124 124),Z1241,Z1241⟩,⟨Z1967,(R Z5851 u124 124),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z460,(R (R Z4418 u23 23) u87 87),Z460,Z460⟩,⟨Z1391,Z5259,Z1391,Z1391⟩,⟨(R Z2101 u120 120),(R (R Z6248 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u43 Z3005 43),(R (R Z7358 u16 16) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4815 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 Z1525 30),(R (R Z5541 u23 23) u87 87),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2300 45),Z6610,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3376,Z7624,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3710,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1091 u87 87),Z5007,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1841,Z5686,Z1841,Z1841⟩,⟨(R u49 Z2531 49),Z6934,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z344,Z4072,Z344,Z344⟩,⟨Z1292,(R Z5143 u78 78),Z1292,Z1292⟩,⟨Z1991,Z5990,Z1991,Z1991⟩,⟨Z2787,(R (R Z7296 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z495,Z4514,Z495,Z495⟩,⟨Z1414,(R (R Z5420 u23 23) u87 87),Z1414,Z1414⟩,⟨Z2202,Z6304,Z2202,Z2202⟩,⟨(R Z3077 u64 64),(R (R Z7392 u16 16) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4851,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1579,(R (R (R Z5563 u23 23) u87 87) u124 124),Z1579,Z1579⟩,⟨(R u109 Z2321 109),Z6694,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3451,Z7683,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3463,Z7743,(R u1 Z9 1)⟩,⟨(R Z774 u80 80),Z4859,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1591,(R (R Z5572 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u109 Z2326 109),Z6721,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z178,Z3719,Z178,Z178⟩,⟨(R u30 Z1097 30),Z5014,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1858,Z5697,Z1858,Z1858⟩,⟨(R u113 Z2552 113),Z6942,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4092,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1305,(R Z5150 u78 78),Z1305,Z1305⟩,⟨Z2006,Z6014,Z2006,Z2006⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7302 u16 16) u80 80),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4542 u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1419,(R (R Z5425 u23 23) u87 87),Z1419,Z1419⟩,⟨(R u43 Z2212 43),Z6326,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7401,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,Z7844,(R u65 Z34 65)⟩,⟨(R Z930 u84 84),(R (R Z4918 u78 78) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u30 Z1626 30),Z5600,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2360 109),Z6779,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1113 30),(R Z5068 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1880,Z5731,Z1880,Z1880⟩,⟨(R u113 Z2616 113),Z6997,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4178 u78 78) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1335,(R (R Z5191 u78 78) u124 124),Z1335,Z1335⟩,⟨(R u56 Z2052 56),Z6102,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7322 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4737 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1442,(R Z5496 u124 124),Z1442,Z1442⟩,⟨(R u107 Z2233 107),Z6390,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 Z3238 128),Z7442,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z994 20),(R (R Z4968 u23 23) u87 87),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1745,Z5625,Z1745,Z1745⟩,⟨(R u128 Z2475 128),Z6824,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z273,Z3868,Z273,Z273⟩,⟨(R Z1145 u94 94),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1931 109),Z5796,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z7104,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4385 u23 23) u87 87),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1361,Z5241,Z1361,Z1361⟩,⟨Z2080,Z6202,Z2080,Z2080⟩,⟨(R u62 Z2965 62),(R (R Z7343 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z605,Z4771,Z605,Z605⟩,⟨Z1509,(R (R Z5526 u23 23) u87 87),Z1509,Z1509⟩,⟨(R u43 Z2250 43),Z6522,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3322,Z7552,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1014 20),Z4992,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1782,Z5656,Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z305,(R (R Z3996 u23 23) u87 87),Z305,Z305⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z5130 u78 78),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z1975,Z5956,Z1975,Z1975⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7184 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z474,Z4452,Z474,Z474⟩,⟨Z1397,(R Z5282 u124 124),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6264 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),(R (R Z7372 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4821 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u62 (R u30 Z1532 30) 62),(R (R Z5546 u23 23) u87 87),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u45 Z2309 45),Z6638,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3399,Z7648,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,Z7754,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4891 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1602,(R (R Z5580 u23 23) u87 87),Z1602,Z1602⟩,⟨(R u45 Z2330 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3737,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1101,(R Z5033 u124 124),Z1101,Z1101⟩,⟨Z1863,Z5709,Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z6959,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z356,(R Z4131 u78 78),Z356,Z356⟩,⟨Z1310,(R (R Z5162 u78 78) u124 124),Z1310,Z1310⟩,⟨Z2020,(R (R Z6038 u16 16) u80 80),Z2020,Z2020⟩,⟨(R u56 Z2841 56),(R (R Z7307 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z511 u78 78),Z4568,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1423,Z5435,Z1423,Z1423⟩,⟨(R u43 Z2217 43),Z6338,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3145 109),Z7408,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,Z4925,Z934,Z934⟩,⟨(R u128 Z1658 128),(R Z5605 u124 124),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6785,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1124,(R Z5093 u78 78),Z1124,Z1124⟩,⟨Z1884,Z5738,Z1884,Z1884⟩,⟨(R u56 Z2633 56),Z7027,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z383,Z4210,Z383,Z383⟩,⟨Z1342,(R (R Z5223 u23 23) u87 87),Z1342,Z1342⟩,⟨Z2058,Z6122,Z2058,Z2058⟩,⟨(R u49 Z2911 49),(R (R Z7328 u16 16) u80 80),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z559,(R Z4751 u78 78),Z559,Z559⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5512 u23 23) u87 87),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u107 Z2238 107),Z6466,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z3246 128),Z7474,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z87,Z3620,Z87,Z87⟩,⟨(R u20 Z998 20),(R (R Z4972 u23 23) u87 87),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1756,Z5631,Z1756,Z1756⟩,⟨(R u49 Z2492 49),Z6869,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨(R u20 Z1213 20),(R Z5116 u78 78),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1950,(R Z5815 u124 124),Z1950,Z1950⟩,⟨(R u113 Z2712 113),Z7147,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4396 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5248,Z1371,Z1371⟩,⟨Z2088,Z6218,Z2088,Z2088⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7349 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4781 u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1515 u94 94),(R (R Z5532 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2270 107),Z6546,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3326,Z7572,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3680,Z139,Z139⟩,⟨(R Z1065 u23 23),Z4997,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1815 107),Z5662,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),(R (R Z6926 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z318,Z4006,Z318,Z318⟩,⟨Z1276,(R (R Z5135 u78 78) u124 124),Z1276,Z1276⟩,⟨Z1983,Z5970,Z1983,Z1983⟩,⟨Z2770,Z7195,Z2770,Z2770⟩⟩,⟨⟨Z480,Z4476,Z480,Z480⟩,⟨Z1407,(R Z5295 u124 124),Z1407,Z1407⟩,⟨Z2170,(R (R Z6274 u16 16) u80 80),Z2170,Z2170⟩,⟨(R Z3047 u124 124),(R (R Z7383 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4835 u124 124),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u62 (R u30 Z1537 30) 62),(R (R Z5552 u23 23) u87 87),(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R u109 Z2313 109),Z6662,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3418,Z7673,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,Z7763,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4908 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,Z5590,Z1610,Z1610⟩,⟨(R u45 Z2334 45),(R (R Z6768 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3760,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1105,(R Z5044 u124 124),Z1105,Z1105⟩,⟨Z1869,Z5718,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z6966,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z363,(R Z4144 u78 78),Z363,Z363⟩,⟨Z1317,(R (R Z5169 u78 78) u124 124),Z1317,Z1317⟩,⟨Z2041,Z6062,Z2041,Z2041⟩,⟨(R u56 Z2847 56),(R (R Z7312 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u43 Z525 43),Z4620,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u20 Z1428 20),Z5443,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u43 Z2224 43),Z6358,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3153 u126 126),Z7423,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z4936,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1678,Z5610,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6793,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z258,Z3858,Z258,Z258⟩,⟨Z1131,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1131,Z1131⟩,⟨Z1888,Z5753,Z1888,Z1888⟩,⟨(R u56 (R u20 Z2647 20) 56),(R (R Z7056 u16 16) u80 80),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z391,(R (R Z4373 u23 23) u87 87),Z391,Z391⟩,⟨Z1349,(R (R Z5228 u23 23) u87 87),Z1349,Z1349⟩,⟨Z2064,Z6150,Z2064,Z2064⟩,⟨(R u113 Z2934 113),(R (R Z7333 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4756 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1467 30),(R (R Z5516 u23 23) u87 87),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2242,Z6478,Z2242,Z2242⟩,⟨(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128),Z7489,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128),(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1002 20),(R (R Z4978 u23 23) u87 87),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1772,Z5638,Z1772,Z1772⟩,⟨(R u113 Z2507 113),(R (R Z6885 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3882,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z5120 u78 78),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z1962,(R Z5836 u124 124),Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4404 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,(R Z5255 u124 124),Z1387,Z1387⟩,⟨(R Z2098 u120 120),(R (R Z6238 u16 16) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7355 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z618,(R Z4810 u124 124),Z618,Z618⟩,⟨(R u30 Z1521 30),(R (R Z5536 u23 23) u87 87),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2277 107),Z6558,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3353,Z7608,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3686,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1077,Z5003,Z1077,Z1077⟩,⟨(R u107 Z1828 107),Z5674,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R (R Z6930 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z333,Z4020,Z333,Z333⟩,⟨Z1284,(R Z5140 u78 78),Z1284,Z1284⟩,⟨Z1988,Z5982,Z1988,Z1988⟩,⟨(R Z2783 u120 120),(R (R Z7293 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z485,Z4496,Z485,Z485⟩,⟨Z1411,(R Z5311 u124 124),Z1411,Z1411⟩,⟨Z2177,Z6294,Z2177,Z2177⟩,⟨(R Z3074 u64 64),(R (R Z7388 u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z724,Z4848,Z724,Z724⟩,⟨Z1572,(R (R Z5558 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u109 Z2317 109),Z6678,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3436,Z7679,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3522,Z7833,(R u65 Z28 65)⟩,⟨(R u20 Z894 20),(R Z4913 u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1622 u87 87),(R Z5595 u124 124),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2338 45),(R (R Z6774 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3764,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1109 30),(R Z5060 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1875,Z5724,Z1875,Z1875⟩,⟨(R u113 Z2604 113),Z6978,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z372,(R Z4150 u78 78),Z372,Z372⟩,⟨Z1322,(R Z5177 u78 78),Z1322,Z1322⟩,⟨Z2048,Z6082,Z2048,Z2048⟩,⟨(R u56 Z2856 56),(R (R Z7317 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4676,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1432,(R Z5478 u124 124),Z1432,Z1432⟩,⟨(R u107 Z2228 107),Z6378,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3211,Z7429,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3606,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z990 20),(R Z4963 u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5618,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),Z6803,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z268,Z3862,Z268,Z268⟩,⟨Z1140,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1140,Z1140⟩,⟨(R u45 Z1905 45),(R Z5776 u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7065 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4378 u23 23) u87 87),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1356 u94 94),(R (R Z5234 u23 23) u87 87),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u56 Z2069 56),Z6178,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u62 Z2957 62),(R (R Z7338 u16 16) u80 80),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4762 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1477,(R (R Z5522 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u43 Z2246 43),Z6506,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3317,Z7507,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1006 20),Z4986,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1778,(R Z5651 u124 124),Z1778,Z1778⟩,⟨(R u113 Z2511 113),Z6910,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3886,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5126 u78 78),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z1969,(R Z5854 u124 124),Z1969,Z1969⟩,⟨Z2731,(R (R Z7178 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z463,(R (R Z4420 u23 23) u87 87),Z463,Z463⟩,⟨Z1392,(R Z5265 u124 124),Z1392,Z1392⟩,⟨Z2102,(R (R Z6250 u16 16) u80 80),Z2102,Z2102⟩,⟨(R u43 Z3007 43),(R (R Z7359 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4816 u23 23) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u62 (R u30 Z1526 30) 62),(R (R Z5542 u23 23) u87 87),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u45 Z2301 45),Z6618,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3378,Z7625,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z163,Z3712,Z163,Z163⟩,⟨Z1093,(R Z5009 u124 124),Z1093,Z1093⟩,⟨Z1849,Z5687,Z1849,Z1849⟩,⟨(R u49 Z2532 49),Z6936,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z347 u87 87),Z4076,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1293,(R (R Z5145 u78 78) u124 124),Z1293,Z1293⟩,⟨Z1992,Z5998,Z1992,Z1992⟩,⟨(R u56 Z2795 56),(R (R Z7297 u16 16) u80 80),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z499,Z4516,Z499,Z499⟩,⟨(R u20 Z1415 20),(R (R Z5421 u23 23) u87 87),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2203,Z6306,Z2203,Z2203⟩,⟨(R Z3078 u64 64),(R (R Z7393 u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4852,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,(R (R Z5565 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u109 Z2322 109),(R (R Z6715 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,Z7691,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3464,Z7744,(R u1 Z12 1)⟩,⟨(R Z775 u80 80),Z4860,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1594 u23 23),(R (R (R Z5574 u23 23) u87 87) u124 124),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2327 109),Z6726,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z180,Z3722,Z180,Z180⟩,⟨Z1098,(R Z5018 u124 124),Z1098,Z1098⟩,⟨Z1859,(R Z5699 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2553 113),Z6947,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4100,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1306,(R Z5151 u78 78),Z1306,Z1306⟩,⟨Z2012,Z6018,Z2012,Z2012⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7303 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4544 u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1420,(R (R Z5426 u23 23) u87 87),Z1420,Z1420⟩,⟨(R u43 Z2213 43),Z6330,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7405,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨Z35,Z3559,Z35,Z35⟩,⟨(R Z931 u84 84),(R Z4920 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u30 Z1627 30),Z5601,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6780,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,(R (R Z5070 u78 78) u124 124),Z1114,Z1114⟩,⟨Z1881,Z5732,Z1881,Z1881⟩,⟨(R u113 Z2617 113),Z7012,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4180 u78 78) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1336,(R (R Z5208 u23 23) u87 87),Z1336,Z1336⟩,⟨(R u56 Z2055 56),(R (R Z6106 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7324 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4739,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1445,(R (R Z5509 u23 23) u87 87),Z1445,Z1445⟩,⟨(R u107 Z2234 107),Z6394,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z3239 128),Z7448,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z995 20),(R (R Z4969 u23 23) u87 87),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1746,Z5626,Z1746,Z1746⟩,⟨(R u128 Z2478 128),Z6843,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z276,Z3873,Z276,Z276⟩,⟨(R Z1146 u94 94),(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1939,Z5797,Z1939,Z1939⟩,⟨(R u49 Z2688 49),Z7108,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4386 u23 23) u87 87),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1362,Z5242,Z1362,Z1362⟩,⟨Z2082,Z6206,Z2082,Z2082⟩,⟨Z2982,(R (R Z7345 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z611,Z4772,Z611,Z611⟩,⟨Z1510,(R (R Z5527 u23 23) u87 87),Z1510,Z1510⟩,⟨(R u43 Z2251 43),Z6526,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3323,Z7557,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z4993,Z1042,Z1042⟩,⟨Z1784,Z5657,Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R (R Z6922 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z307,Z4000,Z307,Z307⟩,⟨Z1254,(R Z5131 u78 78),Z1254,Z1254⟩,⟨Z1979,Z5958,Z1979,Z1979⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7186 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z475,Z4470,Z475,Z475⟩,⟨Z1400,(R Z5289 u124 124),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6266 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),(R (R Z7373 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4823 u23 23) u87 87) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u62 (R u30 Z1534 30) 62),(R (R (R Z5548 u23 23) u87 87) u124 124),(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u45 Z2310 45),Z6646,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3412,Z7650,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,Z7755,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,(R (R (R Z5585 u23 23) u87 87) u124 124),Z1604,Z1604⟩,⟨(R u45 Z2331 45),(R (R Z6765 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z189,Z3756,Z189,Z189⟩,⟨Z1102,Z5035,Z1102,Z1102⟩,⟨Z1864,Z5710,Z1864,Z1864⟩,⟨(R u113 Z2557 113),Z6961,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z357,(R (R (R Z4134 u23 23) u78 78) u87 87),Z357,Z357⟩,⟨(R u30 Z1312 30),(R Z5164 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2021,Z6046,Z2021,Z2021⟩,⟨(R u56 Z2843 56),(R (R Z7308 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z512,Z4588,Z512,Z512⟩,⟨Z1425,Z5436,Z1425,Z1425⟩,⟨(R u43 Z2218 43),Z6342,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3147 109),Z7411,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,Z4926,Z936,Z936⟩,⟨(R u128 Z1660 128),Z5607,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6788,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1125,(R Z5094 u78 78),Z1125,Z1125⟩,⟨Z1885,(R Z5740 u124 124),Z1885,Z1885⟩,⟨(R u56 Z2639 56),Z7028,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z385,Z4340,Z385,Z385⟩,⟨Z1343,(R (R Z5224 u23 23) u87 87),Z1343,Z1343⟩,⟨(R u56 Z2059 56),Z6126,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u113 Z2921 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,(R Z4753 u78 78),Z565,Z565⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5513 u23 23) u87 87),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2239 107),Z6470,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3263,Z7479,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨(R u20 Z999 20),(R (R Z4973 u23 23) u87 87),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1768,Z5632,Z1768,Z1768⟩,⟨(R u49 Z2499 49),Z6874,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z286,Z3878,Z286,Z286⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5117 u78 78),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z1955,Z5818,Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z7160,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4398 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1383,Z5250,Z1383,Z1383⟩,⟨Z2090,Z6222,Z2090,Z2090⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7350 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z615,Z4783,Z615,Z615⟩,⟨(R Z1516 u94 94),(R (R Z5533 u23 23) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2272 107),Z6549,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3328,Z7573,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3682,Z141,Z141⟩,⟨Z1067,(R Z4999 u124 124),Z1067,Z1067⟩,⟨(R u107 Z1818 107),Z5663,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z328,Z4007,Z328,Z328⟩,⟨Z1279,(R Z5137 u78 78),Z1279,Z1279⟩,⟨Z1985,Z5972,Z1985,Z1985⟩,⟨Z2779,Z7200,Z2779,Z2779⟩⟩,⟨⟨Z481,Z4480,Z481,Z481⟩,⟨Z1408,Z5298,Z1408,Z1408⟩,⟨Z2173,(R (R Z6278 u16 16) u80 80),Z2173,Z2173⟩,⟨Z3056,(R (R Z7384 u16 16) u80 80),Z3056,Z3056⟩⟩,⟨⟨(R u30 Z679 30),Z4838,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u62 (R u30 Z1538 30) 62),(R (R Z5553 u23 23) u87 87),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u109 Z2314 109),Z6666,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3432,Z7674,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,Z7764,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4909 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1611,Z5591,Z1611,Z1611⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6769 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R Z193 u84 84),Z3761,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u30 Z1106 30),Z5046,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1870,Z5719,Z1870,Z1870⟩,⟨(R u49 Z2588 49),Z6967,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z365,(R Z4145 u78 78),Z365,Z365⟩,⟨(R u30 Z1318 30),(R Z5171 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2043,Z6070,Z2043,Z2043⟩,⟨(R u56 Z2850 56),(R (R Z7314 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u43 Z530 43),Z4628,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1429,Z5448,Z1429,Z1429⟩,⟨(R u43 Z2225 43),Z6362,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 (R u30 Z3165 30) 62),Z7424,(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3601,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z4952 u23 23) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5611,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6794,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z262,Z3859,Z262,Z262⟩,⟨Z1133,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1133,Z1133⟩,⟨Z1889,Z5754,Z1889,Z1889⟩,⟨(R u20 Z2648 20),(R (R Z7058 u16 16) u80 80),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z392,(R (R Z4374 u23 23) u87 87),Z392,Z392⟩,⟨Z1353,(R (R Z5229 u23 23) u87 87),Z1353,Z1353⟩,⟨(R u56 Z2065 56),Z6162,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u113 Z2937 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4757 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1468 30),(R (R (R Z5518 u23 23) u87 87) u124 124),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2243 43),Z6482,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),Z7496,(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1003 20),Z4980,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1774,(R Z5640 u124 124),Z1774,Z1774⟩,⟨(R u113 Z2508 113),Z6896,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3883,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u56 (R u20 Z1220 20) 56),(R Z5121 u78 78),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z1964,(R Z5840 u124 124),Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,(R (R (R Z4410 u23 23) u87 87) u124 124),Z455,Z455⟩,⟨Z1388,Z5257,Z1388,Z1388⟩,⟨(R Z2099 u120 120),(R (R Z6242 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2999,(R (R Z7356 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4813 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1522 30),(R (R Z5537 u23 23) u87 87),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R Z2294 u124 124),Z6562,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3372,Z7618,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z159,Z3707,Z159,Z159⟩,⟨(R Z1089 u87 87),Z5004,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1833,(R Z5677 u124 124),Z1833,Z1833⟩,⟨(R u49 Z2529 49),Z6932,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z335,Z4048,Z335,Z335⟩,⟨Z1286,(R Z5141 u78 78),Z1286,Z1286⟩,⟨Z1989,Z5984,Z1989,Z1989⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7294 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z488,(R Z4502 u124 124),Z488,Z488⟩,⟨Z1412,(R (R Z5418 u23 23) u87 87),Z1412,Z1412⟩,⟨Z2178,Z6296,Z2178,Z2178⟩,⟨(R Z3075 u64 64),(R (R Z7389 u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4849,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1576,(R (R Z5560 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u109 Z2318 109),Z6682,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3437,Z7680,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3524,Z7834,(R u65 Z29 65)⟩,⟨Z908,(R Z4914 u78 78),Z908,Z908⟩,⟨(R Z1623 u87 87),Z5597,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6775 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u1 Z206 1),Z3769,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1110 30),(R Z5061 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1876,Z5725,Z1876,Z1876⟩,⟨(R u113 Z2605 113),Z6994,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4152 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u30 Z1324 30),(R (R Z5180 u78 78) u124 124),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2049,Z6086,Z2049,Z2049⟩,⟨(R u56 Z2859 56),(R (R Z7318 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4692,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u20 Z1433 20),Z5482,(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u107 Z2229 107),Z6382,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3232 u64 64),Z7430,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3609,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z991 20),Z4965,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5619,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6808,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z270,Z3863,Z270,Z270⟩,⟨(R Z1142 u94 94),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1918 109),Z5789,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7070,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4380 u23 23) u87 87),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1358 u94 94),Z5236,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2076,Z6186,Z2076,Z2076⟩,⟨(R u62 Z2958 62),(R (R Z7339 u16 16) u80 80),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z593,(R Z4763 u78 78),Z593,Z593⟩,⟨Z1503,(R (R Z5523 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u43 Z2247 43),Z6510,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3318,Z7512,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1007 20),(R Z4988 u124 124),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1779,Z5653,Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3926,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z5127 u78 78),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z1970,(R Z5861 u124 124),Z1970,Z1970⟩,⟨Z2734,(R (R Z7180 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z466,Z4424,Z466,Z466⟩,⟨Z1393,Z5267,Z1393,Z1393⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6252 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3009 43),(R (R Z7360 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4817 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1527 30),(R (R Z5543 u23 23) u87 87),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2306 45),Z6622,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3380,Z7633,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z172,Z3713,Z172,Z172⟩,⟨(R Z1094 u87 87),Z5011,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1850,(R Z5690 u124 124),Z1850,Z1850⟩,⟨(R u113 Z2549 113),Z6939,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z348,Z4080,Z348,Z348⟩,⟨Z1301,(R Z5147 u78 78),Z1301,Z1301⟩,⟨Z1993,Z6002,Z1993,Z1993⟩,⟨Z2827,(R (R Z7299 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z500,Z4526,Z500,Z500⟩,⟨Z1416,(R (R Z5422 u23 23) u87 87),Z1416,Z1416⟩,⟨Z2204,Z6310,Z2204,Z2204⟩,⟨Z3105,(R (R Z7395 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z750,Z4853,Z750,Z750⟩,⟨Z1584,(R (R Z5566 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u109 Z2323 109),Z6716,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3454,Z7693,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3465,Z7748,(R u1 Z18 1)⟩,⟨Z776,Z4870,Z776,Z776⟩,⟨Z1599,(R (R Z5576 u23 23) u87 87),Z1599,Z1599⟩,⟨(R u109 Z2328 109),(R (R Z6732 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z182,Z3733,Z182,Z182⟩,⟨Z1099,Z5023,Z1099,Z1099⟩,⟨Z1861,(R Z5706 u124 124),Z1861,Z1861⟩,⟨(R u113 Z2554 113),Z6949,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z353,Z4104,Z353,Z353⟩,⟨Z1307,(R (R Z5154 u78 78) u124 124),Z1307,Z1307⟩,⟨Z2017,Z6022,Z2017,Z2017⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7304 u16 16) u80 80),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z508 u78 78),Z4552,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u20 Z1421 20),(R (R (R Z5428 u23 23) u87 87) u124 124),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u43 Z2214 43),Z6332,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3121 45),Z7406,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z932 u84 84),(R (R Z4923 u23 23) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u30 Z1636 30),Z5602,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6781,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3827,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1115 30),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1882,Z5733,Z1882,Z1882⟩,⟨Z2626,Z7022,Z2626,Z2626⟩⟩,⟨⟨Z380,(R Z4186 u78 78),Z380,Z380⟩,⟨Z1337,Z5221,Z1337,Z1337⟩,⟨Z2056,Z6110,Z2056,Z2056⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7326 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4745,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1451,(R (R Z5510 u23 23) u87 87),Z1451,Z1451⟩,⟨(R u107 Z2236 107),Z6450,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3241 128),Z7449,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z996 20),(R (R Z4970 u23 23) u87 87),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1754,Z5627,Z1754,Z1754⟩,⟨(R Z2483 u80 80),Z6844,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨(R Z1147 u94 94),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1943,(R Z5804 u124 124),Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z7113,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z406,(R (R Z4388 u23 23) u87 87),Z406,Z406⟩,⟨Z1364,(R Z5244 u124 124),Z1364,Z1364⟩,⟨Z2084,Z6210,Z2084,Z2084⟩,⟨Z2992,(R (R Z7347 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z612 u80 80),Z4773,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1513 u94 94),(R (R (R Z5529 u23 23) u87 87) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2252 43),Z6538,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3324,Z7558,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3674,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1063 u23 23),Z4994,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u43 Z1789 43),Z5658,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R (R Z6924 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z309,Z4004,Z309,Z309⟩,⟨Z1255,(R Z5132 u78 78),Z1255,Z1255⟩,⟨Z1981,Z5962,Z1981,Z1981⟩,⟨(R u56 Z2750 56),Z7190,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z477,Z4472,Z477,Z477⟩,⟨Z1403,Z5291,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6270 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),(R (R Z7375 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4825 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u62 (R u30 Z1535 30) 62),(R (R Z5550 u23 23) u87 87),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u45 Z2311 45),Z6654,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3415,Z7662,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,Z7759,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4906 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1605,Z5587,Z1605,Z1605⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6766 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R Z190 u84 84),Z3758,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1103 30),Z5036,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1866,Z5711,Z1866,Z1866⟩,⟨(R u113 Z2558 113),Z6963,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z359,(R (R (R Z4136 u23 23) u78 78) u87 87),Z359,Z359⟩,⟨(R u30 Z1313 30),(R Z5165 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2028,Z6054,Z2028,Z2028⟩,⟨(R u56 Z2844 56),(R (R Z7309 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4600,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1426,(R Z5440 u124 124),Z1426,Z1426⟩,⟨(R u43 Z2222 43),Z6354,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3150 109),Z7418,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,Z4931,Z982,Z982⟩,⟨(R u128 Z1669 128),Z5608,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6789,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z244,Z3831,Z244,Z244⟩,⟨Z1127,(R Z5096 u78 78),Z1127,Z1127⟩,⟨Z1886,(R Z5744 u124 124),Z1886,Z1886⟩,⟨(R u56 Z2645 56),(R (R Z7054 u16 16) u80 80),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z386,(R (R Z4370 u23 23) u87 87),Z386,Z386⟩,⟨Z1347,(R (R Z5225 u23 23) u87 87),Z1347,Z1347⟩,⟨(R u56 Z2061 56),Z6130,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2924 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z579,(R (R (R Z4754 u23 23) u78 78) u87 87),Z579,Z579⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5514 u23 23) u87 87),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2240 107),Z6474,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3300 128),Z7480,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1000 20),(R (R Z4974 u23 23) u87 87),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1770,(R Z5635 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z6875,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,⟨(R u56 Z1217 56),(R Z5118 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1956,Z5822,Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z7163,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4400 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,Z5251,Z1384,Z1384⟩,⟨Z2093,Z6226,Z2093,Z2093⟩,⟨(R Z2996 u124 124),(R (R Z7351 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4799 u23 23) u87 87),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1517 u94 94),(R (R Z5534 u23 23) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2273 107),Z6550,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3337,Z7574,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z150,Z3683,Z150,Z150⟩,⟨(R Z1068 u23 23),Z5001,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z1819 107),Z5664,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,(R (R Z6928 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z330,Z4012,Z330,Z330⟩,⟨Z1281,(R Z5138 u78 78),Z1281,Z1281⟩,⟨Z1986,Z5974,Z1986,Z1986⟩,⟨(R (R Z2781 u120 120) u126 126),Z7246,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z482,Z4484,Z482,Z482⟩,⟨Z1409,(R Z5300 u124 124),Z1409,Z1409⟩,⟨Z2175,(R (R Z6282 u16 16) u80 80),Z2175,Z2175⟩,⟨Z3067,(R (R Z7385 u16 16) u80 80),Z3067,Z3067⟩⟩,⟨⟨(R u30 Z688 30),Z4840,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u62 (R u30 Z1539 30) 62),(R (R Z5554 u23 23) u87 87),(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u109 Z2315 109),Z6674,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3433,Z7675,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,Z7808,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4910 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,Z5592,Z1614,Z1614⟩,⟨(R u45 Z2336 45),(R (R Z6771 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z194,Z3762,Z194,Z194⟩,⟨Z1107,(R Z5055 u124 124),Z1107,Z1107⟩,⟨Z1873,Z5720,Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z6976,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,(R Z4146 u78 78),Z366,Z366⟩,⟨(R u30 Z1319 30),(R Z5172 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2044,Z6072,Z2044,Z2044⟩,⟨(R u56 Z2852 56),(R (R Z7315 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4648,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u20 Z1430 20),Z5455,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u107 Z2226 107),Z6370,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u30 Z3176 30) 62),Z7427,(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z986 u84 84),Z4953,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5614 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2435,Z6796,Z2435,Z2435⟩⟩,⟨⟨Z263,Z3860,Z263,Z263⟩,⟨Z1134,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1134,Z1134⟩,⟨Z1890,Z5755,Z1890,Z1890⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7062 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z395,(R (R Z4376 u23 23) u87 87),Z395,Z395⟩,⟨(R Z1354 u94 94),(R (R Z5230 u23 23) u87 87),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u56 Z2066 56),(R (R Z6170 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2942,(R (R Z7336 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z589,(R Z4759 u78 78),Z589,Z589⟩,⟨(R u30 Z1471 30),(R (R Z5520 u23 23) u87 87),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2244 43),Z6486,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7502,(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1004 20),Z4981,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1775,Z5642,Z1775,Z1775⟩,⟨(R u113 Z2509 113),(R (R Z6901 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨(R u56 Z1221 56),(R Z5122 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1966,Z5842,Z1966,Z1966⟩,⟨(R u113 Z2725 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z459,(R (R (R Z4412 u23 23) u87 87) u124 124),Z459,Z459⟩,⟨Z1389,Z5258,Z1389,Z1389⟩,⟨(R Z2100 u120 120),(R (R Z6246 u16 16) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3002 43),(R (R Z7357 u16 16) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4814 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u62 (R u30 Z1523 30) 62),(R (R (R Z5539 u23 23) u87 87) u124 124),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u45 Z2299 45),Z6602,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3375,Z7623,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3708,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1090 u87 87),Z5006,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1837,(R Z5684 u124 124),Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z6933,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z341,(R (R Z4068 u23 23) u87 87),Z341,Z341⟩,⟨Z1287,(R Z5142 u78 78),Z1287,Z1287⟩,⟨Z1990,Z5986,Z1990,Z1990⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7295 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z489,(R Z4504 u124 124),Z489,Z489⟩,⟨Z1413,(R (R Z5419 u23 23) u87 87),Z1413,Z1413⟩,⟨Z2201,Z6302,Z2201,Z2201⟩,⟨Z3076,(R (R Z7390 u16 16) u80 80),Z3076,Z3076⟩⟩,⟨⟨(R Z747 u16 16),Z4850,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1578,(R (R Z5561 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u109 Z2320 109),Z6690,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3439,Z7682,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3525,Z7837,(R u65 Z30 65)⟩,⟨Z926,(R Z4915 u78 78),Z926,Z926⟩,⟨(R Z1624 u87 87),Z5598,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2356 109),(R (R Z6776 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,(R Z5062 u78 78),Z1111,Z1111⟩,⟨Z1877,Z5726,Z1877,Z1877⟩,⟨(R u113 Z2613 113),Z6995,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z376,(R Z4170 u78 78),Z376,Z376⟩,⟨(R u30 Z1325 30),(R Z5182 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2050,Z6090,Z2050,Z2050⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7320 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4733 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1436,Z5483,Z1436,Z1436⟩,⟨(R u107 Z2230 107),Z6384,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3234 u64 64),Z7432,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3610,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z992 20),(R (R Z4966 u23 23) u87 87),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1731,(R Z5622 u124 124),Z1731,Z1731⟩,⟨(R (R Z2459 u16 16) u64 64),Z6813,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z271,Z3864,Z271,Z271⟩,⟨(R Z1143 u94 94),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1924 109),Z5791,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7101,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z402,(R (R Z4382 u23 23) u87 87),Z402,Z402⟩,⟨(R Z1359 u94 94),Z5239,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2077,Z6190,Z2077,Z2077⟩,⟨(R u62 Z2959 62),(R (R Z7340 u16 16) u80 80),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z594,(R (R Z4765 u78 78) u124 124),Z594,Z594⟩,⟨Z1506,(R (R Z5524 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u43 Z2248 43),Z6514,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3319,Z7526,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1008 20),Z4990,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1780,Z5654,Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3976,Z300,Z300⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5128 u78 78),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z1972,Z5907,Z1972,Z1972⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7182 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z471,Z4426,Z471,Z471⟩,⟨Z1394,Z5271,Z1394,Z1394⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6254 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3018 43),(R (R Z7370 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4819 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u62 (R u30 Z1528 30) 62),(R (R Z5544 u23 23) u87 87),(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u45 Z2307 45),Z6630,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3394,Z7638,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z174,Z3716,Z174,Z174⟩,⟨Z1095,Z5012,Z1095,Z1095⟩,⟨Z1853,Z5693,Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6940,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4084,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1302,(R Z5148 u78 78),Z1302,Z1302⟩,⟨Z1994,Z6006,Z1994,Z1994⟩,⟨Z2830,(R (R Z7300 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z501,Z4532,Z501,Z501⟩,⟨Z1417,(R (R Z5423 u23 23) u87 87),Z1417,Z1417⟩,⟨Z2205,Z6318,Z2205,Z2205⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7398,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z772 u80 80),Z4854,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1585,(R (R Z5567 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u109 Z2324 109),Z6717,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,Z7723,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32251 ok32251)
